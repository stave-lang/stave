import argparse, json, os, re, shlex, subprocess, sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from threading import Semaphore

import given, leanrun, objects, outside, safety, silent, verdict

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, '..', '.lake', 'build', 'bin')
CLANG = ['-fsanitize=undefined,float-cast-overflow,local-bounds', '-fsanitize-trap=all', '-fstrict-flex-arrays=3']
GCC = ['-fsanitize=undefined,float-cast-overflow', '-fsanitize-trap=all', '-fstrict-flex-arrays=3']
KINDS = {0: 'signed_overflow', 1: 'unreachable', 2: 'control_flow', 3: 'div', 4: 'dynamic_type', 5: 'float_cast', 6: 'function_type', 7: 'conversion', 8: 'builtin_zero',
         9: 'cast', 10: 'bool_enum', 11: 'missing_return', 12: 'signed_overflow', 13: 'signed_overflow', 14: 'nonnull', 15: 'nonnull', 16: 'nonnull', 17: 'nonnull',
         18: 'bounds', 19: 'pointer', 20: 'shift', 21: 'signed_overflow', 22: 'object', 23: 'align', 24: 'vla', 25: 'local_bounds'}
SAID = 'no run reaches this brk, unless it did another error before'
COLUMNS = ['function', 'object', 'address', 'ub', 'line', 'verdict', 'basis', 'theorem', 'assumes', 'detail']
TOP = 2 ** 52
OPEN = {'open': 'proved', 'reach': 'input'}
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def kind(n):
    if 0x5500 <= n < 0x5600:
        return KINDS.get(n - 0x5500, f'trap_{n - 0x5500}')
    return 'trap'


def commands(path):
    with open(path) as f:
        text = f.read()
    if path.endswith('.json'):
        return [(c.get('directory', '.'), c.get('arguments') or shlex.split(c['command']), c.get('checked_output')) for c in json.loads(text)]
    return [('.', shlex.split(l), None) for l in text.splitlines() if l.strip() and not l.startswith('#')]


def parts(argv):
    cc, rest, src, out, skip = argv[0], [], None, None, False
    for i, a in enumerate(argv[1:], 1):
        if skip:
            skip = False
        elif a == '-o':
            out, skip = argv[i + 1], True
        elif a == '-c' or a.startswith('-O') or a.startswith('-fsanitize') or a.startswith('-g'):
            pass
        elif a.endswith(('.c', '.i', '.cc', '.cpp', '.cxx', '.C')) and src is None and not a.startswith('-'):
            src = a
        else:
            rest.append(a)
    return cc, rest, src, out


def tool(argv, cwd, limit):
    r = subprocess.run(argv, cwd=cwd, capture_output=True, text=True, timeout=limit)
    if r.returncode:
        raise objects.Refused(f'{os.path.basename(argv[0])} stopped with exit {r.returncode}: {(r.stderr.strip().splitlines() or [""])[0]}')
    return r


def is_clang(cc, cwd):
    return 'clang' in subprocess.run([cc, '--version'], cwd=cwd, capture_output=True, text=True, timeout=60).stdout


def build(a, k, job):
    cwd, argv, ready = job
    cc, flags, src, out = parts(argv)
    if src is None:
        return None
    name = f'{k}_' + re.sub(r'\W', '_', os.path.splitext(os.path.basename(out or src))[0])
    plain, made = os.path.join(a.out, 'plain', name + '.o'), os.path.join(a.out, 'checked', name + '.o')
    level = next((x for x in reversed(argv) if x.startswith('-O')), '-O0')
    warn = tool([cc, *flags, '-g', level, '-Wunsequenced' if is_clang(cc, cwd) else '-Wsequence-point', '-c', src, '-o', plain], cwd, a.limit).stderr
    if ready and os.path.exists(os.path.join(cwd, ready)):
        made = os.path.abspath(os.path.join(cwd, ready))
    elif is_clang(cc, cwd):
        ir = made[:-2] + '.ll'
        tool([cc, *flags, *CLANG, '-g', '-O1', '-Xclang', '-disable-llvm-passes', '-S', '-emit-llvm', src, '-o', ir], cwd, a.limit)
        with open(ir) as f:
            text = f.read()
        with open(ir, 'w') as f:
            f.write(re.sub(r'(call void @llvm\.ubsantrap\(i8 \d+\))', r'\1 nomerge', text))
        target = [x for x in flags if x.startswith(('--target', '-m', '-f')) and not x.startswith('-fsanitize')]
        tool([cc, *target, '-w', '-O1', '-x', 'ir', '-c', ir, '-o', made], cwd, a.limit)
        os.remove(ir)
    else:
        tool([cc, *flags, *GCC, '-g', '-O1', '-c', src, '-o', made], cwd, a.limit)
    seen = [(m[1], m[2]) for l in warn.splitlines() if (m := re.match(r'(\S+?:\d+):\d+: warning: (.*(?:unsequenced|may be undefined).*)', l))]
    return made, seen


def theorems(text):
    return {m[1]: {w.strip() for w in m[2].split(',')} for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)} | \
        {m[1]: set() for m in re.finditer(r"'([^']+)' does not depend on any axioms", text)}


def lean(a, path):
    if not os.path.exists(path):
        return set(), 'no file'
    try:
        with a.turn:
            r = leanrun.lean([os.path.abspath(path)], a.lean_limit, a.lean_memory)
    except OSError as e:
        return set(), str(e)
    if r.late:
        return set(), 'Lean: ' + leanrun.why(r, a.lean_limit, a.lean_memory)
    good = {n for n, ax in theorems(r.stdout).items() if ax <= AXIOMS}
    bad = next((l for l in r.stdout.splitlines() if 'error' in l), '')
    return (set() if bad else good), bad and f'Lean: {os.path.basename(bad)[:120]}'


def size_of(t):
    p = t.get('ptr')
    return outside.SIZE.get(p, 0) if isinstance(p, str) else 8 if isinstance(p, dict) and 'ptr' in p else 0


def start(program, d, line):
    args = program.said[objects.place(d)][1]
    rows, facts, used = [[0, 2 ** 64 - 1] for _ in args], [], set()
    for i, t in enumerate(args):
        if t == 'bool':
            rows[i] = [0, 1]
        elif t == 'u8':
            rows[i] = [0, 255]
        elif t == 'u16':
            rows[i] = [0, 65535]
        elif objects.lifted(t) and objects.KIND[t] == 'w':
            rows[i][1] = 2 ** 32 - 1
        if objects.lifted(t) or isinstance(t, str):
            continue
        size = size_of(t)
        low = 0 if t.get('null') else 1
        rows[i] = [low, TOP - max(size, 1) * (t.get('count') or 1)]
        used |= {'buffers', 'addresses'}
        align = t.get('align') or size or 1
        for k in range(1, align.bit_length()):
            facts += [f'f:x:0:{2 ** (64 - k)}*{i}:0:0', f'f:w:0:{2 ** (32 - k)}*{i}:0:0']
        if isinstance(t.get('len'), int) and t['len'] < len(args) and args[t['len']] in ('u64', 'i64', 'u32', 'i32'):
            n, most = t['len'], TOP // max(size, 1)
            if args[n] in ('u64', 'u32'):
                rows[n][1] = min(rows[n][1], most)
                facts.append(f'f:x:0:1*{i},{size}*{n}:{low}:{TOP}' if i < n else f'f:x:0:{size}*{n},1*{i}:{low}:{TOP}')
            elif args[n] == 'i64':
                facts.append(f'f:x:{2 ** 63}:1*{n}:0:{2 ** 63 + most}')
            elif most < 2 ** 31:
                facts.append(f'f:w:{2 ** 31}:1*{n}:0:{2 ** 31 + most}')
        if isinstance(t.get('size'), dict):
            sz_spec = t['size']
            s_args = sz_spec.get('args', ())
            mul = sz_spec.get('mul', 1)
            add = sz_spec.get('add', 0)
            if len(s_args) == 1 and isinstance(s_args[0], int) and s_args[0] < len(args) and isinstance(mul, int) and mul >= 1 and isinstance(add, int) and add >= 0:
                n = s_args[0]
                byte_most = max(0, TOP - add)
                step_sz = max(size * mul, 1)
                most = byte_most // step_sz
                if args[n] in ('u64', 'u32'):
                    rows[n][1] = min(rows[n][1], most)
                    if add == 0:
                        facts.append(f'f:x:0:1*{i},{step_sz}*{n}:{low}:{TOP}' if i < n else f'f:x:0:{step_sz}*{n},1*{i}:{low}:{TOP}')
                elif args[n] == 'i64':
                    facts.append(f'f:x:{2 ** 63}:1*{n}:0:{2 ** 63 + most}')
                elif args[n] == 'i32' and most < 2 ** 31:
                    facts.append(f'f:w:{2 ** 31}:1*{n}:0:{2 ** 31 + most}')
        if isinstance(t.get('end'), int):
            e = t['end']
            low, high = sorted([(i, 2 ** 64 - 1), (e, 1)])
            facts.append(f'f:x:0:{low[1]}*{low[0]},{high[1]}*{high[0]}:0:{TOP}')
    words = line.split(' ')
    for size in [int(w[1:]) for w in words if w[0] == '$'] + [len(w) // 2 for w in words if w[0] == '*']:
        rows.append([1, TOP - size])
        used |= {'globals', 'addresses'}
    return 'pre ' + ' '.join([f'r:{lo}:{hi}' for lo, hi in rows] + facts), sorted(used)


HEAP = {'malloc', 'calloc', 'realloc', 'aligned_alloc', 'reallocarray'}


def parted(line):
    words = line.split(' ')
    n = int(words[3])
    count = int(words[4 + n])
    return words[5 + n:5 + n + count], [w for w in words[5 + n + count:] if w[0] not in '$#^&=*~?' and not (w[0] == '@' and ':' in w)]


def brks(line):
    code = [int(w, 16) if re.fullmatch(r'[0-9a-f]+', w) else 0 for w in parted(line)[1]]
    return [(f'+0x{4 * pc:x}', f'brk:{w >> 5 & 0xffff}') for pc, w in enumerate(code) if w & 0xffe0001f == 0xd4200000]


def asked(program, d):
    line = outside.request(program, d)
    if not line:
        return line
    words = line.split(' ')
    if all(re.fullmatch(r'[wxdf]|[tp]\d\S*', w) for w in words[4:4 + int(words[3])]) and not any(w[0] == '~' for w in words[4:]):
        return line
    args = program.said[objects.place(d)][1]
    return outside.spoken(program, d, [outside.argument(t if isinstance(t, str) else 'u64') for t in args], outside.answer(program, d), *outside.slots(program, d)) or line


def wants(program, d, line):
    names, code = parted(line)
    out, used, reach = [], set(), []
    for pc, w in enumerate(code):
        if w.startswith('@'):
            name = names[int(w[1:])].lstrip('!')
            if name in HEAP:
                out.append((pc, 0, TOP, 4))
                used.add(f'contract:{name}')
                continue
            ret = next((r[2] for q, r in ((q, program.said.get(objects.place(q))) for q in program.named.get(name, {}).values()) if r), None)
            if isinstance(ret, dict) and 'ptr' in ret:
                out.append((pc, 0 if ret.get('null') else 1, TOP, (ret.get('align') or size_of(ret) or 1).bit_length() - 1))
                used.add(f'returns:{name}')
        elif re.fullmatch(r'[0-9a-f]+', w):
            v = int(w, 16)
            if v >> 27 & 1 and not v >> 25 & 1 and v >> 28 != 1 and v >> 5 & 31 != 31:
                reach.append(pc)
    return ''.join(f' w:{pc}:{lo}:{hi}:{g}' for pc, lo, hi, g in out) + ''.join(f' a:{pc}:1:{TOP}' for pc in reach), used | ({'addresses'} if reach else set())


def study(a, work, name, line):
    folder = os.path.join(work, safety.old_name(name))
    os.makedirs(folder, exist_ok=True)
    with open(os.path.join(folder, 'request'), 'w') as f:
        f.write(line + '\n')
    try:
        r = subprocess.run([os.path.join(BIN, 'a64checked'), folder], input=line + '\n', capture_output=True, text=True, timeout=a.block_limit)
    except subprocess.TimeoutExpired:
        return [['', 'trap', 'unknown', '', f'no answer of the search in {a.block_limit} s', []]]
    if r.returncode:
        return [['', 'trap', 'unknown', '', f'a64checked stopped with exit {r.returncode}', []]]
    rows = [l.split('\t')[1:] for l in r.stdout.splitlines() if '\t' in l]
    if not rows:
        return [[at, brk, 'unknown', '', 'a64checked does not read the signature', []] for at, brk in brks(line.splitlines()[-1]) or [('', 'trap')]]
    good, why = (set(), 'not checked by Lean') if a.no_lean else lean(a, os.path.join(folder, safety.old_name(name) + '.lean'))
    for t in rows:
        t.append(verdict.names_of(t[4]))
        if t[2] in OPEN:
            t[2], t[4] = (OPEN[t[2]], SAID) if t[3] in good else ('unknown', why or 'no theorem')
    return rows


def joined(table, paths):
    shown = {}
    for path in paths:
        with open(path) as f:
            head = f.readline().rstrip('\n').split('\t')
            for l in f:
                r = dict(zip(head, l.rstrip('\n').split('\t')))
                if r['kind'] == 'brk' and r['verdict'] == 'input':
                    shown[r['function'], r['address']] = r['detail']
    twice = {k for k, n in Counter((r[0], r[2]) for r in table).items() if n > 1}
    for r in table:
        said = shown.get((r[0], r[2])) if r[2] and (r[0], r[2]) not in twice else None
        if said and r[5] == 'proved':
            r[5:] = ['unknown', '', '', '', f'CONTRADICTION: {r[7]} against the input of a64safe: {said}']
        elif said:
            r[5:] = ['input', 'search', '', 'sanitizer', said]


def beside(table):
    clang = {}
    for r in table:
        if r[4] and r[3] != 'trap' and not r[3].startswith('trap_'):
            clang.setdefault((r[0], r[4]), set()).add(r[3])
    for r in table:
        if r[3] == 'trap' and r[4]:
            kinds = clang.get((r[0], r[4]))
            r[9] = f'{r[9]}; kind not in the code of this compiler' + (f', clang has here: {" ".join(sorted(kinds))}' if kinds else '')


def requests(a, path):
    program, wanted, order, refused = objects.collect([path], [], [], True, a.sigs, None, None)
    work = os.path.join(a.out, 'lean', os.path.basename(path)[:-2])
    out, jobs = [], []
    for n, d in wanted.items():
        try:
            line = d and asked(program, d)
        except objects.Refused as e:
            line, refused[n] = None, str(e)
        if line:
            pre, used = start(program, d, line)
            more, named = wants(program, d, line)
            jobs.append((program, path, work, n, d, pre + more + '\n' + line, sorted({*used, *named})))
        else:
            out.append([n, path, '', 'trap', '', 'unknown', '', '', '', refused.get(n, 'the signature has a type that is not lifted')])
    return out, jobs


def _wit_brk(a, program, path, work, n, d):
    if a.no_lean or not d:
        return None
    said = program.said.get(objects.place(d))
    if not said:
        return None
    obj = program.objects.get(d.path)
    if obj is None:
        return None
    sig = (said[1], said[2])
    externs = getattr(a, 'externs', None)
    own = {x.name for x in obj.defs}
    found = silent.find_witness(obj, d, sig, 'brk', allow_malloc_zero=True, externs=externs, own=own, with_callees=True)
    if found is None:
        return None
    code, segs, ptr_bufs, x0, d0, details, hit, extra_code = found
    tag = safety.old_name(n)
    thm = f'{tag}.brk_witness'
    src = silent._wit_lean_src(thm, code, segs, ptr_bufs, x0, d0, 'brk', hit, extra_code=extra_code)
    if src is None:
        return None
    folder = os.path.join(work, tag)
    os.makedirs(folder, exist_ok=True)
    wpath = os.path.join(folder, f'{tag}.wit.lean')
    with open(wpath, 'w') as f:
        f.write(src)
    good, _ = lean(a, wpath)
    if thm not in good:
        return None
    if len(hit) == 9:
        _, _, pc, imm, _, split, hit_fn, hit_base, call_events = hit
        at = f'{hit_fn}+0x{pc - hit_base:x}' if hit_fn and hit_fn != n else f'+0x{pc - hit_base:x}'
        ub = kind(imm)
        where = program.line(d, pc - hit_base) if not hit_fn or hit_fn == n else ''
        assumes = silent._call_assumes(call_events, ('sanitizer', 'addresses'))
    else:
        _, _, pc, imm, _, split = hit
        at = f'+0x{pc - silent.WIT_BASE:x}'
        ub = kind(imm)
        where = program.line(d, pc - silent.WIT_BASE)
        assumes = ['sanitizer', 'addresses']
        if split is not None:
            assumes.append('contract:malloc')
    return [n, path, at, ub, where, 'input', 'theorem', thm, ' '.join(assumes), f'the old code traps at brk #0x{imm:x}; {details}']


def rows(a, paths):
    out, jobs, missed = [], [], []
    for o, j in map(lambda path: requests(a, path), paths):
        out += o
        jobs += j
    with ThreadPoolExecutor(a.jobs) as pool:
        for (program, path, work, n, d, _, used), got in zip(jobs, pool.map(lambda j: study(a, j[2], j[3], j[5]), jobs)):
            fn_rows = []
            for at, brk, said, theorem, why, more in got:
                where = program.line(d, int(at, 16)) if at else ''
                ub = kind(int(brk[4:])) if brk.startswith('brk:') else brk
                fn_rows.append([n, path, at, ub, where, said, 'theorem' if theorem and said != 'unknown' else '', theorem if said != 'unknown' else '', ' '.join(['sanitizer', *sorted({*used, *more})]) if said == 'proved' else '', why or (SAID if said == 'proved' and at else '')])
            if any(r[5] == 'unknown' for r in fn_rows) and not any(r[5] == 'input' for r in fn_rows):
                missed.append((program, path, work, n, d))
            out += fn_rows
    for r in out:
        if r[5] == 'unknown' and not r[2] and r[3] == 'trap':
            for path in paths:
                if path == r[1]:
                    program, wanted, _, _ = objects.collect([path], [], [], True, a.sigs, None, None)
                    d = wanted.get(r[0])
                    if d:
                        work = os.path.join(a.out, 'lean', os.path.basename(path)[:-2])
                        missed.append((program, path, work, r[0], d))
                    break
    if missed:
        seen, todo = set(), []
        for item in missed:
            k = (item[1], item[3])
            if k not in seen:
                seen.add(k)
                todo.append(item)
        with ThreadPoolExecutor(a.jobs) as pool:
            for item, hit in zip(todo, pool.map(lambda x: _wit_brk(a, *x), todo)):
                if hit is not None:
                    out = [r for r in out if not (r[1] == item[1] and r[0] == item[3] and r[5] == 'unknown' and (r[2] == hit[2] or not r[2]))]
                    out.append(hit)
    return out


def main():
    ap = argparse.ArgumentParser(description='errors of C that only a build with checks shows: one row per check of the undefined sanitizer')
    ap.add_argument('commands', nargs='?', help='compile_commands.json, or a file with one compile command in each line')
    ap.add_argument('--objects', nargs='+', default=[], help='objects that were built with checks in trap mode')
    ap.add_argument('--out', required=True)
    ap.add_argument('--sigs')
    ap.add_argument('--safety', nargs='+', default=[], help='NAME.safety.tsv of chain.py for the same objects: its inputs that reach a brk are shown too')
    ap.add_argument('--build-only', action='store_true')
    ap.add_argument('--no-lean', action='store_true')
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--limit', type=int, default=120)
    ap.add_argument('--block-limit', type=int, default=120)
    ap.add_argument('--lean-limit', type=int, default=300)
    ap.add_argument('--lean-jobs', type=int, default=1, help='how many Lean run at one time')
    ap.add_argument('--lean-memory', type=int, default=3300, help='MB for one Lean')
    ap.add_argument('--given', nargs='+', action='extend', default=[], metavar='FILE')
    a = ap.parse_args()
    stated = given.Given()
    stated.read(a.given)
    a.externs = silent.said_of({}, stated)
    a.out = os.path.abspath(a.out)
    a.turn = Semaphore(a.lean_jobs)
    os.environ[leanrun.LIMIT] = str(a.block_limit)
    for d in ('plain', 'checked', 'lean'):
        os.makedirs(os.path.join(a.out, d), exist_ok=True)
    made, extra = [os.path.abspath(o) for o in a.objects], []
    for k, job in enumerate(commands(a.commands) if a.commands else []):
        try:
            if got := build(a, k, job):
                made.append(got[0])
                extra += [['', got[0], '', 'unsequenced', l, 'input', 'compiler', '', '', w] for l, w in got[1]]
        except (objects.Refused, subprocess.TimeoutExpired) as e:
            extra.append(['', ' '.join(job[1])[:80], '', 'build', '', 'unknown', '', '', '', str(e)[:200]])
    table = extra + ([] if a.build_only else rows(a, made))
    joined(table, a.safety)
    beside(table)
    with open(os.path.join(a.out, 'checked.tsv'), 'w') as f:
        for r in [COLUMNS, *table]:
            f.write('\t'.join(map(str, r)) + '\n')
    count = {}
    for r in table:
        count.setdefault(r[3], {}).setdefault(r[5], []).append(r)
    for k, v in sorted(count.items()):
        print(k, *(f'{x}={len(y)}' for x, y in sorted(v.items())), file=sys.stderr)
    return 0


if __name__ == '__main__':
    sys.exit(main())
