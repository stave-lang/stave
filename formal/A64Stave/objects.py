import importlib.util, json, os, re, struct
from collections import namedtuple

import border, dwarf, reads

HERE = os.path.dirname(os.path.abspath(__file__))
LOCAL, WEAK = 0, 2
NOTYPE, FUNC, SECTION = 0, 2, 3
EXEC = 4
CALL26 = 283

CLONE = re.compile(r'(.+?)(?:\.(?:isra|part|constprop|cold|lto_priv)(?:\.\d+)?)+')

Def = namedtuple('Def', 'path name section value size bind')


class Refused(Exception):
    pass


class Untyped(Refused):
    pass


def lifter():
    spec = importlib.util.spec_from_file_location('a64run_lift', os.path.join(HERE, '..', 'A64Run', 'lift.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


LIFT = lifter()
KIND = LIFT.KIND


def lifted(t):
    return isinstance(t, str) and t in KIND


def shown(t):
    if isinstance(t, dict):
        return f'pointer to {shown(t["ptr"])}' if 'ptr' in t else json.dumps(t)
    return str(t)


def place(d):
    return d.path, d.section, d.value


def untyped(name):
    return f'{name}: a global label in a code section that is not marked as a function (.type {name}, %function)'


def said(d):
    return f'{os.path.basename(d.path)} at section {d.section} +{d.value:#x}'


class Object:
    def __init__(self, path, root=None):
        self.path, self.root = path, root
        self.elf = o = LIFT.Obj(path)
        self.bind = []
        for s in o.sec:
            if s[1] == 2 or (s[1] == 11 and not any(t[1] == 2 for t in o.sec)):
                self.bind += [o.b[at + 4] >> 4 for at in range(s[4], s[4] + s[5], 24)]
        self.defs, self.at, self.at_va = [], {}, {}
        for (name, kind, section, value, size), bind in zip(o.syms, self.bind):
            if kind == FUNC and 0 < section < 0xff00:
                d = Def(path, name, section, value, size, bind)
                self.defs.append(d)
                self.at.setdefault((section, value), []).append(d)
                if o.kind != 1:
                    self.at_va.setdefault(value, []).append(d)
        self.labels = [Def(path, name, section, value, size, bind) for (name, kind, section, value, size), bind in zip(o.syms, self.bind) if self.label(name, kind, section, value, bind)]
        self.told = None

    def label(self, name, kind, section, value, bind):
        if kind != NOTYPE or bind == LOCAL or not name or not 0 < section < 0xff00 or (section, value) in self.at:
            return False
        _, _, flags, start, _, size, *_ = self.elf.sec[section]
        return bool(flags & EXEC) and 0 <= value - (0 if self.elf.kind == 1 else start) < size

    @property
    def debug(self):
        if self.told is None:
            self.told = dwarf.Debug(self.elf, self.root)
        return self.told

    def local_at(self, section, value):
        ds = self.at.get((section, value), [])
        return max(ds, key=lambda d: d.bind != LOCAL) if ds else None

    def local_at_va(self, value):
        ds = self.at_va.get(value, [])
        return max(ds, key=lambda d: d.bind != LOCAL) if ds else None


class Types:
    def __init__(self, path):
        self.rows, self.given = {}, {}
        if path:
            with open(path) as f:
                d = json.load(f)
            for x in d['functions'] if isinstance(d, dict) else d:
                self.rows.setdefault(x['name'], []).append((x.get('object'), tuple(x['args']), x['ret']))

    def give(self, d, args, ret):
        self.given[place(d)] = (tuple(args), ret)

    def of(self, d, same):
        if place(d) in self.given:
            return self.given[place(d)]
        rows = self.rows.get(d.name, [])
        exact = [r for r in rows if r[0] == os.path.basename(d.path)]
        found = []
        for r in exact or rows:
            if r[1:] not in found:
                found.append(r[1:])
        if not found:
            raise Untyped(f'{d.name}: no signature')
        if len(found) > 1 or len([x for x in same if x.path == d.path]) > 1 or (len(same) > 1 and not exact):
            raise Refused(f'{d.name}: the list of types does not say which function of this name it means')
        return found[0]


class Program:
    def __init__(self, paths, types, root=None):
        self.types, self.objects, self.named, self.notes = types, {}, {}, {}
        self.keys, self.taken, self.said, self.weak = {}, set(), {}, {}
        for p in paths:
            p = os.path.realpath(p)
            if p not in self.objects:
                self.objects[p] = o = Object(p, root)
                for d in o.defs:
                    self.named.setdefault(d.name, {})[place(d)] = d

    def key(self, d):
        at = place(d)
        if at not in self.keys:
            stem = re.sub(r'\W', '_', os.path.splitext(os.path.basename(d.path))[0])
            name, k = d.name, 0
            while name.replace('.', '_') in self.taken:
                name, k = f'{d.name}.{stem}' + (f'.{k}' if k else ''), k + 1
            self.taken.add(name.replace('.', '_'))
            self.keys[at] = name
            if name != d.name:
                self.notes[name] = f'{d.name} of {os.path.basename(d.path)}; another function has this name'
        return self.keys[at]

    def note(self, d, text):
        old = self.notes.get(self.key(d))
        self.notes[self.key(d)] = text if old in (None, text) or old.endswith('; ' + text) else f'{old}; {text}'

    def one(self, name, ds):
        if len({place(d) for d in ds}) > 1:
            raise Refused(f'{name}: more than one function of this name, {" and ".join(sorted(said(d) for d in ds))}')
        return ds[0]

    def linked(self, name):
        ds = [d for d in self.named.get(name, {}).values() if d.bind != LOCAL]
        if not ds:
            raise Refused(f'{name}: no such function in the given objects')
        return self.one(name, [d for d in ds if d.bind != WEAK] or ds)

    def loose(self, order):
        out = {}
        for n, (d, _, _, calls, _) in order.items():
            out[n] = set().union(self.weak.get(place(d), ()), *(out[c] for c in calls))
        return {n: sorted(l) for n, l in out.items() if l}

    def pick(self, name, path):
        ds = list(self.named.get(name, {}).values())
        near = [d for d in ds if d.path == os.path.realpath(path)]
        if not ds and any(name == d.name for o in self.objects.values() for d in o.labels):
            raise Refused(untyped(name))
        if not ds:
            raise Refused(f'{name}: no such function in the given objects')
        return self.one(name, near or ds)

    def slots(self, d, allow_writable=False):
        o = self.objects[d.path]
        code = o.elf.data(d.section, d.value, d.size)
        rel = o.elf.relocs.get(d.section, {})
        out, calls = [], []
        known, vals = LIFT.constants(o.elf, code, d.value, rel, allow_writable, d.section)
        for i in range(0, d.size, 4):
            w, = struct.unpack_from('<I', code, i)
            if i in known:
                out.append(known[i])
                continue
            r = rel.get(d.value + i)
            target, tail = None, False
            if r is not None:
                kind, sym, add = r
                name, what, section, value, _ = o.elf.syms[sym]
                tail = kind == LIFT.JUMP26 and w >> 26 == 0b000101
                if kind != CALL26 and not tail:
                    out.append(LIFT.odd(kind, name or (o.elf.at.get((section, value + add)) or f'section_{section}+{value + add:#x}')))
                    continue
                if o.bind[sym] == LOCAL:
                    target = o.local_at(section, value + add)
                elif add == 0:
                    target = self.linked(name)
                    if target.bind == WEAK:
                        self.weak.setdefault(place(d), set()).add(name)
            elif w >> 26 == 0b100101:
                at = d.value + i + 4 * LIFT.sext(w & 0x3ffffff, 26)
                if o.elf.kind != 1 and at in o.elf.plt_info:
                    sym, stub_va, stub_len = o.elf.plt_info[at]
                    try:
                        target = self.linked(sym)
                    except Refused:
                        out.append(f'!call:{LIFT.clean_name(sym)}')
                        continue
                    if not target.path:
                        target = Def('', sym, stub_va, stub_len, 0, 0)
                else:
                    target = o.local_at(d.section, at)
                    if target is None and o.elf.kind != 1:
                        target = o.local_at_va(at)
            elif LIFT.leaves(w, i, d.size):
                at = d.value + i + 4 * LIFT.sext(w & 0x3ffffff, 26)
                if o.elf.kind != 1 and at in o.elf.plt_info:
                    sym, stub_va, stub_len = o.elf.plt_info[at]
                    try:
                        target = self.linked(sym)
                    except Refused:
                        out.append(f'!tail:{LIFT.clean_name(sym)}')
                        continue
                    if not target.path:
                        target = Def('', sym, stub_va, stub_len, 0, 0)
                    tail = True
                else:
                    cand = o.local_at(d.section, at)
                    if cand is None and o.elf.kind != 1:
                        cand = o.local_at_va(at)
                    if cand is not None:
                        target, tail = cand, True
                    else:
                        out.append(f'{w:x}')
                        continue
            else:
                out.append(f'{w:x}')
                continue
            if target is None or tail and target == d:
                out.append(LIFT.odd(LIFT.JUMP26, d.name if target else 'code_without_a_symbol') if tail else '!call')
                continue
            if target not in calls:
                calls.append(target)
            out.append(f'%tail:{calls.index(target)}' if tail else f'@{calls.index(target)}')
        return out + vals + border.tokens(o.debug, d.section, d.value, code), calls

    def typed(self, d):
        try:
            args, ret = self.types.of(d, list(self.named[d.name].values()))
        except Untyped:
            args, ret = self.guess(d)
        self.said[place(d)] = d, args, ret
        bad = sorted({shown(t) for t in args if not lifted(t)}) + ([] if lifted(ret) else [f'result {shown(ret)}'])
        if bad:
            raise Refused(f'{d.name}: the signature has a type that is not lifted: {", ".join(bad)}')
        return tuple(args), ret

    def guess(self, d):
        debug = self.objects[d.path].debug
        names, args, ret = debug.functions.get((d.section, d.value), ((), (), ''))
        if d.name in names:
            self.note(d, 'signature from the debug information')
            return args, ret
        clone = CLONE.fullmatch(d.name)
        if not clone:
            raise Untyped(f'{d.name}: no signature' + (f', {debug.trouble}' if debug.trouble else ''))
        base = [x for x in self.named.get(clone[1], {}).values() if x.path == d.path]
        try:
            ret = self.types.of(base[0] if len(base) == 1 else d._replace(name=clone[1]), base)[1]
        except Untyped:
            if clone[1] not in names:
                raise Untyped(f'{d.name}: no signature, and none for {clone[1]}, from which the compiler made it')
        args = self.arguments(d)
        self.note(d, f'made by the compiler from {clone[1]}: result type from there, arguments from the registers that the code reads')
        return args, ret

    def arguments(self, d):
        code, calls = self.objects[d.path].elf.data(d.section, d.value, d.size), {}
        words, callees = self.slots(d)
        for i, s in enumerate(words):
            call = re.fullmatch(r'(?:@|%tail:)(\d+)', s)
            if call:
                kinds = [KIND[t] for t in self.typed(callees[int(call[1])])[0]]
                ints = [k for k in kinds if k != 'd']
                calls[i] = [(reads.GP, k, 64 if t == 'x' else 32) for k, t in enumerate(ints)] + [(reads.FP, k, 64) for k in range(len(kinds) - len(ints))]
            elif s == '!call' or s.startswith('!call:') or s.startswith('!tail:'):
                raise Untyped(f'{d.name}: no signature, and the code calls a function that is not known')
        found = reads.entry_reads(code, calls, self.objects[d.path].elf.jumps.get((d.section, d.value), {}))
        if found is None:
            raise Untyped(f'{d.name}: no signature, and an instruction without a rule hides which arguments the code reads')
        odd = sorted(r for k, r in found if k == reads.GP and 8 <= r < 19)
        if odd:
            raise Untyped(f'{d.name}: no signature, and the code reads x{odd[0]}, which is no argument register')
        ints = max((r + 1 for k, r in found if k == reads.GP and r < 8), default=0)
        reals = max((r + 1 for k, r in found if k == reads.FP and r < 8), default=0)
        return ['u64' if found.get((reads.GP, r)) == 64 else 'u32' for r in range(ints)] + ['f64'] * reals

    def line(self, d, at):
        return self.objects[d.path].debug.line(d.section, d.value + at)

    def closure(self, d, order):
        order = dict(order)
        self.add(d, order, [])
        return order

    def add(self, d, order, above):
        if self.key(d) in order:
            return
        if place(d) in above:
            raise Refused(f'{d.name}: recursive calls are not supported')
        args, ret = self.typed(d)
        types = [KIND[t] for t in args], KIND[ret]
        words, calls = self.slots(d)
        for c in calls:
            self.add(c, order, [*above, place(d)])
        order[self.key(d)] = (d, types, words, [self.key(c) for c in calls], (args, ret))


def number(path):
    return [int(x) if x.isdigit() else x for x in re.split(r'(\d+)', os.path.basename(path))]


def files(path):
    if not os.path.isdir(path):
        return [path]
    found = sorted((os.path.join(path, f) for f in os.listdir(path) if f.endswith('.o')), key=number)
    if not found:
        raise SystemExit(f'{path}: no .o file in this folder')
    return found


def collect(first, more, symbols, every, sigs, args, ret, root=None):
    types = Types(sigs)
    program = Program([*first, *more], types, root)
    wanted, order, refused = {}, {}, {}
    asked = [(s, None) for s in dict.fromkeys(symbols)]
    if every:
        asked += [(d.name, d) for p in first for ds in program.objects[os.path.realpath(p)].at.values() for d in ds]
    for name, d in asked:
        try:
            d = d or program.pick(name, first[0])
            name = program.key(d)
            if name in wanted:
                continue
            wanted[name] = d
            if ret is not None:
                types.give(d, [t for t in (args or '').split(',') if t], ret)
            order = program.closure(d, order)
        except Refused as e:
            wanted.setdefault(name, d)
            refused[name] = str(e)
    for d in [d for p in first if every for d in program.objects[os.path.realpath(p)].labels]:
        name = program.key(d)
        wanted[name], refused[name] = d, untyped(d.name)
    return program, wanted, order, refused


def request(order):
    return [' '.join(['fn', n, ret, str(len(args)), *args, str(len(calls)), *calls, *words])
            for n, (_, (args, ret), words, calls, _) in order.items()]
