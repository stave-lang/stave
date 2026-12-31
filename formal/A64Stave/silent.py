import argparse, collections, glob, json, os, re, struct, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import given, leanrun, objects

LIFT = objects.lifter()
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KINDS = ('align', 'float_int', 'const_write', 'dangling', 'heap_unwritten', 'falls', 'stack', 'format')
SIZE = {'bool': 1, 'u8': 1, 'i8': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'f32': 4, 'u64': 8, 'i64': 8, 'f64': 8}
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
CALL26, JUMP26, ABS64 = 283, 282, 257
COMMON = 0xfff2
PAGES = {275: 'page', 276: 'page', 277: 'addlo', 274: 'adr', 273: 'lit', 278: 'memlo', 284: 'memlo', 285: 'memlo', 286: 'memlo', 299: 'ldrq'}
GOT_PAGE, GOT_LO12 = 311, 312
NAMED = 'strlen strcmp strncmp memcmp strchr printf puts memcpy memmove memset strcpy strncpy snprintf sprintf fprintf strcat free malloc calloc realloc'.split()
NEVER = {'abort', 'exit', '_exit', '_Exit', 'quick_exit', '__stack_chk_fail', '__assert_fail', '__assert_perror_fail'}


def at_sym(k):
    return 0x200000 + 0x10000 * k


def argument(t):
    if isinstance(t, str):
        n = SIZE.get(t)
        return None if n is None else 'd' if t == 'f64' else 's' if t == 'f32' else 'x' if n == 8 else 'w'
    if not isinstance(t, dict) or 'ptr' not in t:
        return None
    size = SIZE.get(t['ptr'], 8) if isinstance(t['ptr'], str) else 8
    kind = ('lit', t['count']) if 'count' in t else ('arg', t['len']) if 'len' in t else ('zero', 0) if t.get('zero') else ('lit', 1)
    if not isinstance(kind[1], int):
        return None
    return f'p:{size}:{t.get("align", size)}:{kind[0]}:{kind[1]}:{int(bool(t.get("null")))}'


def result(t):
    if t in (None, 'void'):
        return 'v'
    a = argument(t)
    return None if a is None else a[0]


class Data:
    def __init__(self, obj):
        self.o, self.keys, self.out, self.uses, self.texts, self.far = obj, {}, {}, {}, {}, {}

    def block(self, section, at):
        s = self.o.elf.sec[section]
        start = s[3] if self.o.elf.kind != 1 else 0
        return self.o.elf.slice_bounds(section, at)[:2] if start <= at <= start + s[5] else (at, at)

    def fixed(self, section):
        s = self.o.elf.sec[section]
        name = self.o.elf.section(section)
        return not s[2] & 1 or name.startswith('.data.rel.ro')

    def key(self, sym, add):
        elf = self.o.elf
        name, _, section, value, _ = elf.syms[sym]
        if not 0 < section < 0xff00:
            k = self.keys.setdefault((name, add), 2 * len(self.keys))
            self.uses[k] = []
            self.out[k] = f'&{k}:{"w" if section == COMMON else "r"}:1:1:0:-'
            if section != COMMON:
                self.far[k] = name
            return k
        return self.place(section, value + add)

    def slot(self, sym):
        name, _, section, value, _ = self.o.elf.syms[sym]
        k = self.key(sym, 0)
        spot = ('got', section, value) if 0 < section < 0xff00 else ('got', name)
        if spot not in self.keys:
            g = self.keys[spot] = 2 * len(self.keys)
            off = value - self.block(section, value)[0] if 0 < section < 0xff00 else 0
            self.uses[g] = [k]
            self.out[g] = f'&{g}:r:8:8:0:{struct.pack("<Q", at_sym(k) + off).hex()}'
        return self.keys[spot], k

    def place(self, section, at):
        if (section, at) in self.keys:
            return self.keys[section, at]
        k = self.keys[section, at] = 2 * len(self.keys)
        self.uses[k] = []
        elf = self.o.elf
        s = elf.sec[section]
        lo, hi = self.block(section, at)
        al = max(1, s[8])
        if lo:
            al = min(al, lo & -lo)
        head = f'&{k}:{"r" if self.fixed(section) else "w"}:{hi - lo}:{al}:{at - lo}:'
        body = '-'
        if s[1] != 8 and hi - lo <= 4096 and not s[2] & 4:
            body = bytearray(elf.data(section, lo, hi - lo))
            for off, (kind, sym, add) in sorted(elf.relocs.get(section, {}).items()):
                if lo <= off < hi:
                    name, _, to, value, _ = elf.syms[sym]
                    if kind != ABS64 or not 0 < to < 0xff00 or elf.sec[to][2] & 4:
                        body = None
                        break
                    q = self.place(to, value + add)
                    self.uses[k].append(q)
                    a, _ = self.block(to, value + add)
                    body[off - lo:off - lo + 8] = struct.pack('<Q', at_sym(q) + value + add - a)
            body = '-' if body is None or not body or body[-1] or not self.fixed(section) else body.hex()
        if body != '-':
            self.texts[k] = 'table:fixed:' + LIFT.clean_name(elf.section(section))
        self.out[k] = head + body
        return k

    def below(self, keys):
        todo, seen = list(keys), set()
        while todo:
            k = todo.pop()
            if k not in seen:
                seen.add(k)
                todo += self.uses[k]
        return sorted(seen)


def code(obj, data, d):
    elf, used, calls, out = obj.elf, set(), [], []
    text, rel = elf.data(d.section, d.value, d.size), elf.relocs.get(d.section, {})

    def call(name):
        if name not in calls:
            calls.append(name)
        return calls.index(name)
    for i in range(0, d.size - 3, 4):
        w, = struct.unpack_from('<I', text, i)
        r, op = rel.get(d.value + i), w >> 26
        if r is None:
            if op in (0b100101, 0b000101):
                to = d.value + i + 4 * LIFT.sext(w & 0x3ffffff, 26)
                if op == 0b000101 and d.value <= to < d.value + d.size:
                    out.append(f'{w:x}')
                    continue
                t = None if op == 0b000101 and to == d.value + d.size else obj.local_at(d.section, to)
                out.append('!jump' if t is None else (f'@{call(t.name)}' if op == 0b100101 else f'%tail:{call(t.name)}'))
            else:
                out.append(f'{w:x}')
            continue
        kind, sym, add = r
        name, _, section, value, _ = elf.syms[sym]
        if kind in (CALL26, JUMP26):
            if 0 < section < 0xff00:
                t = obj.local_at(section, value + add)
                name = t.name if t else ''
            if not name:
                out.append('!call')
            else:
                out.append(f'@{call(name)}' if op == 0b100101 else f'%tail:{call(name)}')
            continue
        if kind in (GOT_PAGE, GOT_LO12) and name and not add and (w & 0x9f000000 == 0x90000000 if kind == GOT_PAGE else w & 0xffc00000 == 0xf9400000):
            g, k = data.slot(sym)
            used |= {g, k}
            out.append(f'%page:{w & 31}:{g}' if kind == GOT_PAGE else f'%gotlo:{w & 31}:{(w >> 5) & 31}:{g}:{k}')
            continue
        use = PAGES.get(kind)
        info = LIFT.decode_memlo(w) if use == 'memlo' else LIFT.decode_lit(w, 0) if use == 'lit' else (None,)
        if use is None or info is None or use == 'ldrq' and w & 0xffc00000 != 0x3dc00000 or info[0] == 'q':
            out.append(f'!data{kind}')
            continue
        k = data.key(sym, add)
        used.add(k)
        out.append(LIFT.slot_for_use({'kind': use, 'w': w, 'mkind': info[0]}, k, True))
    return out, calls, data.below(used)


def said_of(externs, stated):
    return {**externs, **{n: c.words for n, c in stated.names.items()}}


def request(obj, data, d, name, sig, known, externs):
    args, ret = [argument(t) for t in sig[0]], result(sig[1])
    if None in args or ret is None:
        return None
    words, calls, used = code(obj, data, d)
    own = {x.name for x in obj.defs}

    def flags(c):
        said = '' if c in own else externs.get(c, '')
        f = 'g' if 'never returns' in said or c in NEVER else 'b' if c not in own and (said or c in NAMED) else ''
        if c not in own and (said.startswith('reads') or 'touches nothing' in said):
            f += 'c'
        if (known.get(c) or (0, 0))[1] == 'p':
            f += 'p'
        return f'{c}:{f}'
    return ' '.join(['ub', name, ret, str(len(args)), *args, str(len(calls)), *map(flags, calls), *words, *(data.out[k] for k in used)]), [{t[k] for k in used if k in t} for t in (data.texts, data.far)]


def check(path, limit, memory=0):
    r = leanrun.lean([os.path.abspath(path)], limit, memory)
    if r.late:
        return set(), leanrun.why(r, limit, memory)
    good = {m[1] for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", r.stdout) if set(re.split(r',\s*', m[2])) <= AXIOMS}
    good |= set(re.findall(r"'([^']+)' does not depend on any axioms", r.stdout))
    bad = next((l for l in r.stdout.splitlines() if ' error' in l), '')
    return good, bad


def told(base, limit, memory=0):
    good, bad = check(base + '.ub.lean', limit, memory)
    if os.path.exists(base + '.heap.ub.lean'):
        more, worse = check(base + '.heap.ub.lean', 5 * limit, memory)
        good, bad = good | more, bad or worse
    return good, bad


def settle(folder, rows, jobs, limit, memory=0):
    names = sorted({r[0] for r in rows if r[4]})
    with ThreadPoolExecutor(jobs) as pool:
        said = dict(zip(names, pool.map(lambda n: told(os.path.join(folder, re.sub(r'\W', '_', n)), limit, memory), names)))
    out = []
    for r in rows:
        if r[4]:
            good, bad = said[r[0]]
            if r[4] not in good:
                r = [*r[:3], 'unknown', '', f'Lean: {bad or "no theorem"}; {r[5]}']
        out.append(r)
    return out


def rest_on(rows, own):
    rows = [list(r) for r in rows]
    while True:
        have = collections.defaultdict(set)
        for r in rows:
            have[r[0], r[2]].add(r[3])
        lost = 0
        for r in rows:
            if r[3] != 'proved':
                continue
            for c in re.findall(r'callee:([^\s\]]+)', r[5]):
                v = have.get((c, r[2]))
                if c in own and (v != {'proved'} if v else r[2] not in ('format', 'heap_unwritten')):
                    r[3:] = ['unknown', '', f'it calls {c}, and there is no proof of this kind for {c}']
                    lost += 1
                    break
        if not lost:
            return rows


def lent(rows, own, stated):
    fit = {n for n, c in stated.names.items() if n not in own and {'tidy', 'gone'} & set(c.form.split(';'))}

    def tag(m):
        return '[assume ' + ' '.join(given.MARK + n[7:] if n.startswith('callee:') and n[7:] in fit else n for n in m[1].split()) + ']'
    out = []
    for r in rows:
        text = re.sub(r'\[assume ([^\]]*)\]', tag, r[5]) if r[3] == 'proved' and r[2] != 'stack' else r[5]
        out.append([*r[:5], text + stated.tell(re.findall(given.MARK + r'[^\s\]]+', text)) if text != r[5] else text])
    return out


def signed(path, sigs):
    program = objects.Program([path], objects.Types(None))
    program.types.rows = {n: [(None, tuple(args), ret)] for n, (args, ret) in sigs.items()}
    out = {}
    for d in program.objects[os.path.realpath(path)].defs:
        if d.name in sigs:
            args, ret = sigs[d.name]
            why = program.changed(d, args)
            try:
                out[d.name] = (program.cut(d, args, why) if why else args), ret
            except objects.Refused:
                pass
    return program.objects[os.path.realpath(path)], out


def lines_of(path, sigs, externs):
    obj, sigs = signed(path, sigs)
    base = os.path.basename(path)
    data = Data(obj)
    known = {n: ([argument(t) for t in s[0]], result(s[1])) for n, s in sigs.items()}
    out, notes = {}, {}
    for d in obj.defs:
        if d.name in sigs:
            l = request(obj, data, d, d.name, sigs[d.name], known, externs)
            if l:
                out[d.name], notes[d.name] = l
    return base, out, {d.name for d in obj.defs}, notes


def noted(rows, notes):
    out = []
    for r in rows:
        texts, far = notes.get(r[0], ((), ()))
        if r[2:4] == ['format', 'proved'] and texts:
            r = [*r[:5], f'{r[5]}; the text is read from a section that nobody writes [assume {" ".join(sorted(texts))}]']
        if r[2:4] == ['const_write', 'unknown'] and far:
            r = [*r[:5], f'{r[5]}; this object does not say whether {", ".join(sorted(far))} of another object may be written']
        out.append(r)
    return out


def main():
    p = argparse.ArgumentParser()
    p.add_argument('corpus')
    p.add_argument('--tool', default=os.path.join(HERE, '.lake/build/bin/a64ub'))
    p.add_argument('--out', required=True)
    p.add_argument('--only', default='')
    p.add_argument('--lines', action='store_true')
    p.add_argument('--no-lean', action='store_true')
    p.add_argument('--jobs', type=int, default=2)
    p.add_argument('--limit', type=int, default=120)
    p.add_argument('--lean-memory', type=int, default=8000, help='MB for one Lean, 0 for no limit')
    p.add_argument('--given', nargs='+', action='extend', default=[], metavar='FILE')
    a = p.parse_args()
    os.environ[leanrun.LIMIT] = str(a.limit)
    with open(os.path.join(a.corpus, 'functions.json')) as f:
        funcs = json.load(f)
    funcs = funcs['functions'] if isinstance(funcs, dict) else funcs
    ext = os.path.join(a.corpus, 'externs.json')
    externs = json.load(open(ext)) if os.path.exists(ext) else {}
    externs = {k: v if isinstance(v, str) else json.dumps(v) for k, v in (externs.items() if isinstance(externs, dict) else [])}
    stated = given.Given()
    stated.read(a.given)
    externs = said_of(externs, stated)
    sigs = collections.defaultdict(dict)
    for f in funcs:
        sigs[os.path.basename(f['object'])][f['name']] = f['args'], f['ret']
    found = {}
    for folder in ('obj', 'chk'):
        root = os.path.join(a.corpus, folder)
        for n in sorted(os.listdir(root)) if os.path.isdir(root) else ():
            if n.endswith('.o') and re.search(a.only, n):
                found[n] = os.path.join(root, n)
    os.makedirs(a.out, exist_ok=True)

    def one(n):
        said = sigs.get(n) or sigs.get(n[:-2]) or {}
        base, l, own, notes = lines_of(found[n], said, externs)
        if a.lines:
            return ['\n'.join(l.values())]
        lost = [[n[:-2], f, '', k, 'unknown', '', 'the signature has a type that is not read, or the compiler may have changed the arguments'] for f in sorted(own & set(said) - set(l)) for k in KINDS]
        work = os.path.join(a.out, n[:-2])
        os.makedirs(work, exist_ok=True)
        for old in glob.glob(os.path.join(glob.escape(work), '*.ub.lean')):
            os.remove(old)
        try:
            r = subprocess.run([a.tool, work], input='\n'.join(l.values()) + '\n', capture_output=True, text=True, timeout=a.limit)
        except subprocess.TimeoutExpired:
            return lost + [[n[:-2], f, '', k, 'unknown', '', f'no answer in {a.limit} s'] for f in l for k in KINDS]
        if r.returncode:
            return lost + [[n[:-2], f, '', k, 'unknown', '', f'a64ub stopped with exit {r.returncode}: {r.stderr.strip()[-200:]}'] for f in l for k in KINDS]
        rows = [x.split('\t') for x in r.stdout.splitlines() if x.count('\t') == 5]
        return lost + [[n[:-2], *r] for r in noted(lent(rest_on(rows if a.no_lean else settle(work, rows, 1, a.limit, a.lean_memory), own), own, stated), notes)]
    with ThreadPoolExecutor(a.jobs) as pool:
        rows = [r for l in pool.map(one, found) for r in l]
    if a.lines:
        print('\n'.join(rows))
        return
    with open(os.path.join(a.out, 'rows.tsv'), 'w') as f:
        f.write('object\tfunction\taddress\tkind\tverdict\ttheorem\tdetail\n' + ''.join('\t'.join(r) + '\n' for r in rows))
    print(len(found), 'objects,', len(rows), 'rows', dict(collections.Counter((r[3], r[4]) for r in rows)))


if __name__ == '__main__':
    main()
