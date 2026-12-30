import argparse
import collections
import concurrent.futures
import json
import os
import random
import re
import struct
import subprocess
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import ub_core as core

START = '''
.text
.globl _start
_start:
  mov x0, #0x4000000000
  mov x1, #0x3000000
  mov x2, #3
  mov x3, #0x11
  mov x4, #9
  mov x5, #0
  mov x8, #222
  svc #0
  brk #0x7777
.globl u_ret
.type u_ret, %function
u_ret:
  nop
  nop
.size u_ret, 8
.globl u_stubs
u_stubs:
'''
PAD = ''.join(f'.section {s}\n.balign 1\n.type u_pad{i}, %object\nu_pad{i}:\n.zero 128\n.size u_pad{i}, 128\n' for i, s in enumerate(('.rodata,"a"', '.data,"aw"', '.bss,"aw",%nobits', '.data.rel.ro,"aw"')))
CLANG = 'add_overflow unreachable cfi divrem dynamic float_cast function implicit builtin objc bool_enum return mul_overflow neg_overflow nullability nullability_ret nonnull nonnull_ret bounds pointer shift sub_overflow type align_assume vla local_bounds'.split()
SOFT = {'align': 'merged', 'shift': 'cut', 'float_int': 'ahead', 'unwritten': 'ahead', 'heap_unwritten': 'ahead'}
BITS = {'u8': 8, 'i8': 8, 'bool': 8, 'u16': 16, 'i16': 16, 'u32': 32, 'i32': 32, 'u64': 64, 'i64': 64, 'f32': 132, 'f64': 164, 'void': 0}


def bits(v, t):
    if t == 'f64':
        return struct.unpack('<Q', struct.pack('<d', float(v)))[0]
    if t == 'f32':
        return struct.unpack('<I', struct.pack('<f', float(v)))[0]
    return int(v) & ((1 << 8 * core.SIZE[t]) - 1)


class Input:
    def __init__(self, q, text, r):
        self.q, self.r = q, r
        self.consts = sorted({int(x, 0) for x in re.findall(r'\b(?:0x[0-9a-f]+|\d+)\b', text)})

    def scalar(self, t, small):
        r = self.r
        if t[0] == 'f':
            top = 3e38 if t == 'f32' else 1e308
            return r.choice([0.0, 1.0, -1.0, 0.5, -0.5, 1e10, -1e10, 5e9, 2147483648.0, 4294967296.0, 1e20, top, -top, float('inf'), float('nan'), r.uniform(-1e5, 1e5), r.uniform(-1e5, 1e5)])
        if small:
            return r.choice([0, 1, 2, 3, 5, 8, 9, 16, 17, 31, 33, 40])
        if r.random() < 0.3 and self.consts:
            return r.choice(self.consts) + r.choice([-1, 0, 0, 1])
        w = 8 * core.SIZE[t]
        return r.choice([0, 1, 2, 3, 7, 8, 31, 32, 63, 64, 255, 256, -1, -2, 1 << (w - 1), (1 << (w - 1)) - 1, r.randrange(0, 40), r.randrange(0, 40), r.getrandbits(w), r.getrandbits(w)])

    def area(self, size, flags, data):
        size = max(0, min(size, 65536))
        self.out.append(f'A {size} {self.off} {flags or "-"} {data[:size].hex()}')
        self.off = 0
        self.n += 1
        return self.n - 1

    def content(self, t, n):
        r, z = self.r, core.SIZE.get(t, 8)
        n = min(n, 65536 // z)
        k = r.randrange(5)
        if t[0] == 'f':
            return b''.join(bits(self.scalar(t, 0), t).to_bytes(z, 'little') for _ in range(n))
        if k == 0:
            return bytes(n * z)
        if k == 1:
            return b''.join(r.randrange(0, 9).to_bytes(z, 'little') for _ in range(n))
        if k == 2:
            return b''.join(bits(self.scalar(t, 0), t).to_bytes(z, 'little') for _ in range(n))
        if k == 3:
            return r.randbytes(n * z)
        return b''.join(r.choice([1, 32, 48, 65, 97, 44, 10]).to_bytes(z, 'little') for _ in range(n))

    def pointer(self, a, want, vals, fields=None):
        r = self.r
        t = a['ptr'] if isinstance(a['ptr'], str) else 'u64'
        z = core.SIZE.get(t, 8)
        given = want is not ...
        if want is None or (not given and a.get('null') and r.random() < 0.25):
            return None
        data = None
        if given:
            data = b''.join(bits(v, t).to_bytes(z, 'little') for v in want)
        if 'len' in a:
            n = max(0, vals[a['len']])
        elif 'size' in a:
            n = a['size'].get('mul', 1)
            for i in a['size']['args']:
                n *= max(0, vals[i])
            n += a['size'].get('add', 0)
        elif 'end' in a:
            n = r.choice([0, 1, 5, 16, 30])
        elif a.get('zero'):
            if data is None:
                data = b''.join(r.choice([65, 97, 48, 32, 122]).to_bytes(z, 'little') for _ in range(r.choice([0, 1, 5, 7, 8, 9, 15, 16, 17, 40, 200]))) + bytes(z)
            n = len(data) // z
        else:
            n = a.get('count', 1)
        if data is None:
            data = self.content('u32', n * z // 4) if a.get('type') and z == 8 and r.random() < 0.5 else self.content(t, n)
        elif len(data) < n * z:
            data += self.content(t, n - len(data) // z)
        flags = ('h' if a.get('heap') else '') + ('o' if a.get('out') else '')
        if a.get('align') == 1:
            self.off = r.randrange(0, 8)
        me = self.area(n * z, flags, data)
        if 'link' in a:
            left = r.randrange(0, 4) if a.get('deep') is None else a['deep']
            for o in a['link']:
                if left:
                    k = self.pointer(dict(a, null=False, deep=left - 1), ..., vals)
                    self.out.append(f'P {me} {o} {k[0]} 0')
                else:
                    self.out.append(f'P {me} {o} {me} 0')
                    self.zero.append((me, o))
        for i, f in enumerate(a.get('fields', [])):
            if 'fn' in f:
                if f.get('null') and (fields == i or (fields is None and r.random() < 0.25)):
                    self.zero.append((me, f['at']))
                else:
                    self.out.append(f'Y {me} {f["at"]} ext_get')
        return me, n * z

    def make(self, tries):
        r, q = self.r, self.q
        self.out, self.n, self.off, self.zero = [], 0, 0, []
        lens = {a[k] for a in q['args'] if isinstance(a, dict) for k in ('len',) if k in a} | {i for a in q['args'] if isinstance(a, dict) for i in a.get('size', {}).get('args', [])}
        vals = {i: tries.get(i, self.scalar(a, i in lens)) for i, a in enumerate(q['args']) if isinstance(a, str)}
        for i, a in enumerate(q['args']):
            if isinstance(a, str) and a[0] != 'f':
                w = 8 * core.SIZE[a]
                vals[i] = vals[i] & ((1 << w) - 1)
                if a[0] == 'i' and vals[i] >> (w - 1):
                    vals[i] -= 1 << w
        regs, x, d, at, shown = [], 0, 0, {}, []
        for i, a in enumerate(q['args']):
            if isinstance(a, str):
                if a[0] == 'f':
                    regs.append(f'D {d} {bits(vals[i], a):x}')
                    d += 1
                else:
                    regs.append(f'{"R" if core.SIZE[a] == 8 else "W"} {x} {bits(vals[i], a):x}')
                    x += 1
                shown.append(str(vals[i]))
                continue
            if 'fn' in a:
                null = i in tries and tries[i] is None or (a.get('null') and i not in tries and r.random() < 0.25)
                regs.append(f'R {x} 0' if null else f'G {x} ext_get')
                shown.append('null' if null else 'ext_get')
            elif 'end_of' in a:
                k = at[a['end_of']]
                regs.append(f'Q {x} {k[0]} {k[1]}')
                shown.append(f'end of a{a["end_of"]}')
            else:
                k = self.pointer(a, tries.get(i, ...), vals, tries.get('fields'))
                at[i] = k
                regs.append(f'Q {x} {k[0]} 0' if k else f'R {x} 0')
                if k:
                    m = re.match(r'A \d+ \d+ \S+ ?(\w*)', [l for l in self.out if l[0] == 'A'][k[0]])
                    shown.append(f'{k[1]} bytes {m[1][:32]}{".." if len(m[1]) > 32 else ""}')
                else:
                    shown.append('null')
            x += 1
        mask = tries['M'] if 'M' in tries else r.choice([0, 0, 0, 0, 1, 2]) if not tries else 0
        lines = [f'I {mask:x}'] + self.out + [f'Z {a} {b}' for a, b in self.zero] + regs + ['E']
        return lines, ', '.join(shown) + (f'; malloc number {bin(mask).count("0") } gives null' if mask else '')


def inputs(index, src, seed, count):
    text, shown = {}, {}
    for x in index:
        t = open(f'{src}/{x["prefix"]}.c').read()
        for q in x['funcs']:
            r = random.Random(f'{seed}:{q["name"]}')
            g = Input(q, t, r)
            jobs = [{(int(k) if k.isdigit() else k): v for k, v in y.items()} for y in x['tries']] if q['role'] == 'main' else []
            jobs = jobs * 2 + [{}] * count
            ret = q['ret'] if isinstance(q['ret'], str) else 'u64'
            out, sh = [f'F {q["name"]} {BITS[ret]} {x["limit"]}'], []
            for j in jobs:
                a, b = g.make(j)
                out += a
                sh.append(b)
            text[q['name']], shown[q['name']] = '\n'.join(out) + '\n', sh
    return text, shown


def run(job):
    nr, a, key, objs, index, text = job
    d = f'{a.out}/run/{".".join(key)}'
    os.makedirs(d, exist_ok=True)
    img = f'{d}/img'
    und = sorted({s[0] for o in objs for s in core.symbols(o) if s[3] == 0 and s[0]} - {s[0] for o in objs for s in core.symbols(o) if s[3] and s[2]})
    open(d + '/start.S', 'w').write(START + ''.join(f'.globl {u}\n.type {u}, %function\n{u}:\n  nop\n.size {u}, 4\n' for u in sorted({*und, 'ext_get'})) + '.globl u_stubs_end\nu_stubs_end:\n  nop\n')
    open(d + '/pad.S', 'w').write(PAD)
    subprocess.run(['gcc', '-c', d + '/start.S', '-o', d + '/start.o'], check=True)
    subprocess.run(['gcc', '-c', d + '/pad.S', '-o', d + '/pad.o'], check=True)
    files = [d + '/start.o', d + '/pad.o'] + [y for o in objs for y in (o, d + '/pad.o')]
    open(d + '/link', 'w').write('\n'.join(files))
    subprocess.run(['gcc', '-nostdlib', '-static', '-no-pie', '-Wl,--build-id=none,-z,norelro,--no-warn-rwx-segments', '-o', img, '@' + d + '/link'], check=True)
    names = [q['name'] for x in index for q in x['funcs']]
    open(d + '/in', 'w').write(''.join(text[n] for n in names))
    r = subprocess.run([a.out + '/run/ub_run', img, d + '/in', str(nr % a.cpus)], capture_output=True, text=True, timeout=3000)
    if r.returncode:
        raise SystemExit(f'{key}: {r.stderr[-400:]}\n{r.stdout[-300:]}')
    res, fn = {}, None
    pcs = set()
    for l in r.stdout.splitlines():
        t = l.split(' ', 5)
        if t[0] == 'F':
            fn = res[t[1]] = dict(here=t[2] == '1', runs=0, ev={}, ends=collections.Counter())
            last = None
        elif t[0] == 'I':
            no, g = int(t[1]), int(t[2])
            fn['runs'] += 1
        elif t[0] == 'E':
            fn['ev'].setdefault((t[1], t[2]), (no, t[3], t[4], t[5] if len(t) > 5 else ''))
            pcs.add(t[2])
        elif t[0] == 'Z':
            fn['ends'][t[1]] += 1
            if g == 0:
                last = t
            elif last and last[1] in ('ret', 'exit') and t[1] in ('ret', 'exit') and (last[1], last[4 if 0 else 5]) != (t[1], t[5]):
                fn['ev'].setdefault(('differs', '0'), (no, '-', '0', f'result {last[4]} or {t[4]} by what registers and memory held before'))
    pcs = sorted(pcs)
    lines = subprocess.run(['addr2line', '-e', img] + ['0x' + p for p in pcs], capture_output=True, text=True).stdout.splitlines() if pcs else []
    where = {p: int(m[1]) if (m := re.search(r':(\d+)', l)) else 0 for p, l in zip(pcs, lines)}
    return key, res, where


def judge(x, q, key, got, where):
    ev = got['ev']
    out = []
    for (k, pc), (no, fn, off, text) in ev.items():
        line = where.get(pc, 0)
        note = ''
        if k == 'brk':
            num = int(re.search(r'number (\w+)', text)[1], 16)
            note = CLANG[num & 255] if num >> 8 == 0x55 and (num & 255) < len(CLANG) else f'brk{num:x}'
            k = x['kind'] if q['twin'] == 'bad' else 'brk'
        elif k in ('trap', 'fault'):
            note = k
            k = x['kind'] if q['twin'] == 'bad' else k
        elif k == 'differs':
            k = 'format' if x['kind'] == 'format' else 'heap_unwritten' if x['kind'] == 'heap_unwritten' else 'unwritten'
            note = 'differs'
        out.append((k, note, no, fn, off, line, text))
    return out


def main():
    p = argparse.ArgumentParser()
    p.add_argument('out')
    p.add_argument('--seed', default='1')
    p.add_argument('--count', type=int, default=24)
    p.add_argument('--jobs', type=int, default=4)
    p.add_argument('--conf', default='')
    p.add_argument('--cpus', type=int, default=os.cpu_count())
    a = p.parse_args()
    index = json.load(open(a.out + '/index.json'))
    man = [l.rstrip('\n').split('\t') for l in open(a.out + '/manifest.tsv')]
    head = man.pop(0)
    man = [dict(zip(head, m)) for m in man]
    os.makedirs(a.out + '/run', exist_ok=True)
    subprocess.run(['gcc', '-O2', '-Wall', '-o', a.out + '/run/ub_run', here + '/ub_run.c', '-lm'], check=True)
    text, shown = inputs(index, a.out + '/src', a.seed, a.count)
    by = {q['name']: (x, q) for x in index for q in x['funcs']}
    objs = collections.defaultdict(dict)
    for m in man:
        objs[m['build'], m['compiler'], m['level']][m['object']] = 1
    jobs = [(i, a, k, [f'{a.out}/obj/{o}' for o in v], index, text) for i, (k, v) in enumerate(objs.items()) if not a.conf or '.'.join(k) in a.conf.split(',')]
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        res = {k: (r, w) for k, r, w in ex.map(run, jobs)}
    rows, wrong = [], []
    for m in man:
        key = m['build'], m['compiler'], m['level']
        if key not in res or m['function'] not in by:
            continue
        x, q = by[m['function']]
        got = res[key][0][m['function']]
        ev = judge(x, q, key, got, res[key][1])
        plain = [e for e in ev if e[0] in SOFT and not e[1]]
        soft = [e for e in plain if q['twin'] == 'ok' or (e[0] != x['kind'] and SOFT[e[0]] != 'ahead')]
        if any(e[1] == 'differs' for e in ev):
            soft = [e for e in soft if not e[0].endswith('unwritten')]
        hard = [e for e in ev if e not in soft]
        note = ','.join(sorted({SOFT[e[0]] for e in soft}))
        basis, truth = 'machine', 'bad' if hard else 'clean'
        kinds = sorted({e[0] + (':' + e[1] if e[1] else '') for e in hard})
        first = next((e for e in hard if e[0] == x['kind']), hard[0] if hard else None)
        if x['basis'] and q['twin'] == 'bad' and q['role'] == 'main' and not hard:
            basis = 'text'
            first = (x['kind'], '', 0, m['function'], '0', q['line'], x['basis'])
        if q['twin'] == 'ok' and truth == 'bad':
            wrong.append((m['object'], m['function'], kinds, first))
        c_text = 'bad' if q['twin'] == 'bad' and q['role'] == 'main' else 'clean'
        only = ','.join(sorted({e[0] for e in soft}))
        row = [m['object'], m['function'], truth, '', '', '', '', basis, c_text, only, ','.join(filter(None, [note, *kinds])), got['runs']]
        if first:
            k, _, no, fn, off, line, text_ = first
            row[3:7] = k, '+0x' + off if fn == m['function'] else f'{fn}+0x{off}', f'src/{x["prefix"]}.c:{line}' if line else '', f'({shown[m["function"]][no]}): {text_}'[:300].replace('\t', ' ')
        rows.append(row)
    shown_bad = {r[1] for r in rows if r[2] == 'bad'}
    for r in rows:
        if r[8] == 'bad' and r[1] not in shown_bad:
            r[8] = ''
    with open(a.out + '/truth.tsv', 'w') as f:
        f.write('object\tfunction\tverdict\tkind\tplace\tsource\tinput\tbasis\tc_text\tmachine_only\tnote\truns\n' + ''.join('\t'.join(map(str, r)) + '\n' for r in rows))
    c = collections.Counter(r[2] for r in rows)
    print(len(rows), 'functions', dict(c), sum(r[11] for r in rows), 'runs;', len(wrong), 'right functions that go wrong')
    for w in sorted({(w[1], str(w[2]), w[0].split('.', 1)[1]) for w in wrong})[:80]:
        print('RIGHT GOES WRONG', *w)


if __name__ == '__main__':
    main()
