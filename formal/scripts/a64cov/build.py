import argparse, json, os, re, struct, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import gen

FLAG = {'-': [], 'ssp': ['-fstack-protector-strong'], 'bti': ['-mbranch-protection=standard'], 'pic': ['-fPIC'], 'noat': ['-mno-outline-atomics'], 'v82': ['-march=armv8.2-a+crc']}
ANY = 'any value; touches nothing the caller can see'
EXTERN = {
    'ext_get': (['u32'], 'u32', ANY),
    'ext_put': (['u32'], 'void', ANY),
    'ext_read': ([{'ptr': 'u8', 'len': 1}, 'u64'], 'i64', 'result r in -1 .. n; for r > 0 the first r bytes are written, nothing else'),
    'ext_sum': ([{'ptr': 'u8', 'len': 1}, 'u64'], 'u32', 'reads n bytes; any value'),
    'ext_log': ([{'ptr': 'u8', 'zero': True}, '...'], 'void', 'reads the text, and one text for each %s'),
    'ext_fail': ([], 'void', 'never returns'),
}


def contract(name):
    if name in EXTERN:
        return dict(zip(('args', 'ret', 'contract'), EXTERN[name]))
    if m := re.fullmatch(r'__aarch64_(cas|swp|ldadd|ldclr|ldset|ldeor)([1248])_(relax|acq|rel|acq_rel|sync)', name):
        t = f'u{8 * int(m[2])}'
        return {'args': [t] * (1 + (m[1] == 'cas')) + [{'ptr': t, 'count': 1}], 'ret': t, 'contract': 'reads and writes the element at once, gives the old value; keeps every register except x0, x1, x2, x16, x17 and the flags'}
    return {'contract': 'the C or compiler library'}


def base(p):
    inst, cc, level, flag = p
    return '.'.join([inst, cc, level] + [flag] * (flag != '-'))


def plan(d):
    with open(os.path.join(d, 'plan.tsv')) as f:
        return [tuple(l.rstrip('\n').split('\t')) for l in f]


def compile_all(a):
    os.makedirs(os.path.join(a.dir, 'obj'), exist_ok=True)
    cc = {'gcc': ['gcc'], 'clang': ['clang', '--target=aarch64-linux-gnu']}[a.cc]

    def one(p):
        out = f'obj/{base(p)}.o'
        cmd = [*cc, '-w', '-g', '-' + p[2], *FLAG[p[3]], '-c', f'src/{p[0]}.c', '-o', out]
        r = subprocess.run(cmd, cwd=a.dir, capture_output=True, text=True, timeout=120)
        return (base(p), r.stderr) if r.returncode else None
    rows = [p for p in plan(a.dir) if p[1] == a.cc and (not a.only or p[0] in a.only)]
    with ThreadPoolExecutor(a.jobs) as pool:
        bad = [x for x in pool.map(one, rows) if x]
    for n, e in bad[:a.show]:
        print(n, '\n'.join(e.splitlines()[:6]))
    print(f'{a.cc}: {len(rows) - len(bad)} of {len(rows)} objects')
    return 1 if bad else 0


def symbols(path):
    with open(path, 'rb') as f:
        b = f.read()
    shoff, = struct.unpack_from('<Q', b, 40)
    size, count = struct.unpack_from('<HH', b, 58)
    heads = [struct.unpack_from('<IIQQQQIIQQ', b, shoff + i * size) for i in range(count)]
    out = []
    for h in heads:
        if h[1] == 2:
            names = heads[h[6]][4]
            for at in range(h[4] + 24, h[4] + h[5], 24):
                n, info, _, sec, value, length = struct.unpack_from('<IBBHQQ', b, at)
                end = b.index(b'\0', names + n)
                out.append((b[names + n:end].decode(), info & 15, info >> 4, sec, value, length))
    return out


def index(a):
    with open(os.path.join(a.dir, 'meta.json')) as f:
        meta = json.load(f)
    funs, rows, undefined, lost = [], [], set(), []
    for p in plan(a.dir):
        o = base(p) + '.o'
        path = os.path.join(a.dir, 'obj', o)
        if not os.path.exists(path):
            lost.append(o)
            continue
        m = meta[p[0]]
        said = {f['name']: f for f in m['funs']}
        for name, kind, _, sec, _, _ in sorted(symbols(path)):
            if sec == 0 and name:
                undefined.add(name)
            if kind != 2 or sec == 0:
                continue
            f = said.get(name)
            whole = said.get(name.split('.')[0]) or {'twin': '-', 'mistake': '-'}
            if f:
                funs.append({'name': name, 'object': o, 'args': f['args'], 'ret': f['ret']})
            g = f or whole
            rows.append([o, name, m['family'], p[0], g['twin'], f['role'] if f else 'clone', g['mistake'], *p[1:], *(m['axes'][k] for k in gen.AXES), f'src/{p[0]}.c'])
    with open(os.path.join(a.dir, 'functions.json'), 'w') as f:
        f.write('{"functions": [\n' + ',\n'.join(json.dumps(x) for x in funs) + '\n]}\n')
    with open(os.path.join(a.dir, 'manifest.tsv'), 'w') as f:
        f.writelines('\t'.join(r) + '\n' for r in [gen.HEAD, *rows])
    with open(os.path.join(a.dir, 'externs.json'), 'w') as f:
        table = {n: contract(n) for n in sorted(undefined)}
        json.dump(table, f, indent=1)
    kinds = {}
    for r in rows:
        kinds[r[5] + ' ' + r[4]] = kinds.get(r[5] + ' ' + r[4], 0) + 1
    print(f'{len(rows)} functions in {len({r[0] for r in rows})} objects, {len(lost)} objects missing', kinds)
    print('undefined:', ' '.join(sorted(undefined)))
    return 1 if lost else 0


def link(a):
    out = os.path.join(a.dir, 'linked')
    os.makedirs(out, exist_ok=True)
    rt = os.path.join(out, 'rt.o')
    subprocess.run(['clang', '--target=aarch64-linux-gnu', '-O1', '-w', '-ffreestanding', '-fno-builtin', '-c', os.path.join(HERE, 'build_rt.c'), '-o', rt], check=True)
    sets, bad = {}, 0
    for p in plan(a.dir):
        if p[3] == '-':
            sets.setdefault(p[1:3], []).append(os.path.join(a.dir, 'obj', base(p) + '.o'))
    for (cc, level), objects in sorted(sets.items()):
        elf = os.path.join(out, f'{cc}.{level}.elf')
        r = subprocess.run(['aarch64-linux-gnu-ld', '-static', '-e', '_start', '-o', elf, rt, *objects], capture_output=True, text=True)
        if r.returncode:
            bad = 1
            print(cc, level, '\n'.join([l for l in r.stderr.splitlines() if 'warning' not in l][:8]))
            continue
        rows = sorted((v, n, s) for n, k, _, sec, v, s in symbols(elf) if k == 2 and sec)
        with open(elf[:-4] + '.map.tsv', 'w') as f:
            f.writelines(f'{v:#x}\t{s}\t{n}\n' for v, n, s in rows)
        subprocess.run(['aarch64-linux-gnu-strip', '-s', elf], check=True)
        print(cc, level, len(rows), 'functions', os.path.getsize(elf), 'bytes')
    os.remove(rt)
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('step', choices=['compile', 'index', 'link'])
    ap.add_argument('dir')
    ap.add_argument('--cc', choices=gen.COMPILERS)
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--show', type=int, default=20)
    ap.add_argument('--only', nargs='*', default=[])
    a = ap.parse_args()
    return {'compile': compile_all, 'index': index, 'link': link}[a.step](a)


if __name__ == '__main__':
    sys.exit(main())
