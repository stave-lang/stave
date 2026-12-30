import collections, re

import known, objects, reads as decode, variadic
from variadic import bits, called, for_flags, returns

GONE = {'abort', 'exit', '_exit', '__stack_chk_fail', '__assert_fail'}
VOID = GONE | {'free', 'bzero', 'explicit_bzero', 'qsort', 'srand', 'perror', 'rewind', 'setbuf'}
FLOATS = {'f16', 'f32', 'f64'}
SCALAR = re.compile(r'(?:[iu](?:8|16|32|64)|bool|\*|&|ptr)')
SHOWN = re.compile(r'\((.*)\) -> (.*)')
Call = collections.namedtuple('Call', 'name takes kind leaves gone')
BLIND = Call('', None, None, frozenset(), False)
V, FLAGS, ENTRY = 32, 64, 'the entry'
MANY = {7: 1, 10: 2, 6: 3, 2: 4, 0: 4, 4: 3, 8: 2}
KEPT = {*range(18, 30), *range(V + 8, V + 16)}
LOST = {*range(18), *range(V, V + 8), *range(V + 16, V + 32)}


def step(w):
    top, rd, rn, ra, rm = bits(w, 28, 25), w & 31, bits(w, 9, 5), bits(w, 14, 10), bits(w, 20, 16)
    vector, kind = bits(w, 26, 26), bits(w, 29, 27)
    load = bits(w, 23, 22) != 0 if kind == 7 and not vector else bits(w, 22, 22)
    if w >> 20 in (0xd51, 0xd53):
        return ((), (rd,), ()) if w >> 20 == 0xd51 else ((), (), (rd,))
    if w >> 24 == 0x54:
        return (), (FLAGS,), ()
    if top in (4, 6, 12, 14):
        if kind == 1 and vector:
            n = bits(w, 13, 13) * 2 + bits(w, 21, 21) + 1 if bits(w, 24, 24) else MANY.get(bits(w, 15, 12), 4)
            regs = tuple(V + (rd + k) % 32 for k in range(n))
            at = (rn, *[rm] * bits(w, 23, 23))
            return (at, (), regs) if load else (at, regs, ())
        if kind == 1:
            if bits(w, 21, 21) and (bits(w, 23, 23) or not w >> 31):
                more = () if bits(w, 23, 23) else (rd + 1, rm + 1)
                return (rn,), (rd, rm, *more), (rm, *more[1:])
            pair = (rd, ra) if bits(w, 21, 21) else (rd,)
            return ((rn,), (), pair) if load else ((rn,), pair, (rm,))
        if kind == 7 and not vector and not bits(w, 24, 24) and bits(w, 21, 21) and bits(w, 11, 10) == 0:
            return (rn,), (rm,), (rd,)
        if kind == 7 and not vector and w >> 30 == 3 and bits(w, 23, 22) == 2:
            return (rn,), (), ()
    both = decode.step(w)
    if both is not None:
        use, made = ([V * (k == decode.FP) + r for k, r, *_ in l] for l in both)
        if top in (4, 6, 12, 14):
            at = () if kind == 3 else (rn, *[rm] * (kind == 7 and not bits(w, 24, 24) and bits(w, 21, 21) and bits(w, 11, 10) == 2))
            value = [r for r in use if r not in at] if load else [V * vector + rd, *[V * vector + ra] * (kind == 5)]
            if load or kind == 3 or vector and kind == 7 and bits(w, 23, 22) not in (0, 2):
                value = []
            return at, tuple(value), tuple(made)
        if for_flags(w) or w & 0x5f203c00 == 0x1e202000 or w & 0x5f200c00 == 0x1e200400:
            made.append(FLAGS)
        if bits(w, 28, 21) in (0xd0, 0xd2, 0xd4) or w & 0x5f200400 == 0x1e200400 and bits(w, 11, 10) in (1, 3):
            use.append(FLAGS)
        return (), tuple(use), tuple(made)
    if top in (7, 15):
        if w & 0x8fe08400 == 0x0e000400:
            if bits(w, 28, 28) or bits(w, 29, 29) or bits(w, 14, 11) == 0:
                return (), (V + rn,), (V + rd,)
            return ((), (V + rn,), (rd,)) if bits(w, 14, 11) in (5, 7) else ((), (rn,), (V + rd,))
        if bits(w, 27, 24) == 15:
            three, rm = not bits(w, 10, 10), rm & 15 if bits(w, 23, 22) < 2 else rm
        else:
            three = bits(w, 10, 10) or bits(w, 11, 10) == 0 or not bits(w, 21, 21)
        return (), (V + rn, *[V + rm] * bool(three)), (V + rd,)
    return (), tuple(variadic.reads(w)), tuple(variadic.changes(w))


def written(w):
    out = {r for r in step(w)[2] if r not in (31, FLAGS)}
    if bits(w, 28, 25) in (4, 6, 12, 14):
        kind, vector = bits(w, 29, 27), bits(w, 26, 26)
        if bits(w, 23, 23) and (kind == 5 or kind == 1 and vector) or kind == 7 and not bits(w, 24, 24) and not bits(w, 21, 21) and bits(w, 10, 10):
            out.add(bits(w, 9, 5))
    return out


def real_(t):
    return isinstance(t, str) and t in FLOATS


def after(code, i, jumps, calls):
    if code[i] & 0xffe0001f == 0xd4200000 or code[i] >> 16 == 0:
        return [], False
    return ([], False) if calls.get(i, BLIND).gone else variadic.nexts(code, i, jumps)


def foreign(name):
    c = known.files.names.get(name)
    m = c and SHOWN.fullmatch(c.shown)
    if m:
        return Call(name, [t for t in m[1].split(', ') if t], m[2], frozenset(), 'gone' in c.form.split(';'))
    return Call(name, None, 'void' if name in VOID else None, frozenset(), name in GONE)


class Look:
    def __init__(self, program, whole):
        self.program, self.at, self.ends, self.left = program, {}, {}, {}
        for d in whole.values():
            self.at.setdefault(d.name, d)
            self.at[objects.place(d)] = d
        own, down = {}, {}
        for d in whole.values():
            k, code, jumps, near = objects.place(d), variadic.words(program, d), variadic.jumps_of(program, d), self.near(d)
            blind = any((called(w) or w >> 25 == 0x6b and not returns(w) and i not in jumps) and not hasattr(near.get(i), 'path') for i, w in enumerate(code)) or any(not hasattr(c, 'path') for c in near.values())
            own[k] = frozenset() if blind else frozenset(LOST - {16, 17} - {r for i, w in enumerate(code) if i not in near for r in written(w)})
            down[k] = {objects.place(c) for c in near.values() if hasattr(c, 'path')}
        self.left = own
        while more := {k: l for k, old in self.left.items() if (l := old.intersection(*(self.left.get(c, frozenset()) for c in down[k]))) != old}:
            self.left = {**self.left, **more}

    def one(self, d):
        k = objects.place(d)
        _, args, ret = self.program.said.get(k, (d, None, None))
        if k not in self.ends:
            self.ends[k] = False
            code, jumps, calls = variadic.words(self.program, d), variadic.jumps_of(self.program, d), self.calls(d)
            seen, todo, back = set(), [0] * bool(code), not code
            while todo:
                i = todo.pop()
                if i in seen or not 0 <= i < len(code):
                    continue
                seen.add(i)
                on, ends = after(code, i, jumps, calls)
                back = back or ends or returns(code[i])
                todo += on
            self.ends[k] = not back
        return Call(d.name, args, ret, self.left.get(k, frozenset()), self.ends[k])

    def calls(self, d):
        return {i: self.one(c) if hasattr(c, 'path') else c for i, c in self.near(d).items()}

    def near(self, d):
        elf, out = self.program.objects[d.path].elf, {}
        rel = elf.relocs.get(d.section, {})
        for i, w in enumerate(variadic.words(self.program, d)):
            pc = d.value + 4 * i
            if bits(w, 30, 26) != 5:
                continue
            name, _, section, value, _ = elf.syms[rel[pc][1]] if pc in rel else ('', 0, d.section, pc + 4 * variadic.signed(bits(w, 25, 0), 26), 0)
            c = self.at.get((d.path, section, value + (rel[pc][2] if pc in rel else 0))) if section else self.at.get(name)
            if c and not called(w) and objects.place(c) == objects.place(d):
                continue
            if c:
                out[i] = c
            elif not section:
                out[i] = foreign(name)
        return out


def slots(types):
    out, n = [], [0, 0]
    for t in types:
        real = real_(t)
        if n[real] < 8:
            out.append(V * real + n[real])
        n[real] += 1
    return out


def given(args):
    if args is None or '...' in args:
        return {*range(9), *range(V, V + 8)}
    return set(slots(args))


def results(kind):
    if kind == 'void':
        return ()
    if real_(kind):
        return (V,)
    if isinstance(kind, dict):
        return (0, 1)
    return (0,) if isinstance(kind, str) and SCALAR.match(kind) else (0, 1, *range(V, V + 4))


def garbage(code, args, ret, calls, jumps={}):
    start = {r: (ENTRY, r) for r in {*LOST, *KEPT, FLAGS} - given(args)}
    states, todo, said = {0: start}, [0] * bool(code), {}

    def flag(i, r, how):
        who, _ = states[i][r]
        said.setdefault(i, f'{how} a value that nothing has set: the register was left so by ' + (who if who == ENTRY else f'the call of {who}' if who else 'a call'))

    while todo:
        i = todo.pop()
        w, old, c = code[i], states[i], calls.get(i, BLIND)
        new = dict(old)
        if called(w) or i in calls:
            if w >> 25 == 0x6b and bits(w, 9, 5) in old:
                flag(i, bits(w, 9, 5), 'calls')
            takes = list(c.takes or [])
            for r in slots(takes[:takes.index('...')] if '...' in takes else takes):
                if r in old:
                    flag(i, r, f'gives {c.name}')
            if called(w):
                new.update({r: old.get(r, (c.name, r)) for r in LOST - c.leaves})
                for r in results(c.kind):
                    new.pop(r, None)
            elif ret not in (None, 'void') and c.kind == 'void' and not c.gone:
                said.setdefault(i, f'ends in {c.name}, which gives no result')
        elif returns(w):
            if ret not in (None, 'void') and (r := V * real_(ret)) in old:
                flag(i, r, 'returns')
        else:
            at, use, made = step(w)
            for r in at:
                if r in old:
                    flag(i, r, 'follows')
            bad = next((r for r in use if r in old), None)
            if bad is not None and (at or not made):
                wide = w >> 30 == 3 or bits(w, 29, 27) == 5 and w >> 30 == 2 or bits(w, 26, 26) and w >> 30
                for r in use:
                    if r in old and not (r in KEPT and old[r] == (ENTRY, r) and wide and set(at) <= {29, 31}):
                        flag(i, r, 'stores' if at else 'decides by')
            for r in made:
                if bad is None or at:
                    new.pop(r, None)
                else:
                    new[r] = old[bad] if w & 0xffe0ffe0 == 0xaa0003e0 or w & 0xfffffc00 == 0x1e604000 else (old[bad][0], None)
        for j in after(code, i, jumps, calls)[0]:
            if 0 <= j < len(code):
                have = states.get(j)
                if have is None:
                    states[j] = dict(new)
                    todo.append(j)
                elif new.keys() - have.keys():
                    states[j] = {**new, **have}
                    todo.append(j)
    return f'+0x{4 * min(said):x}: {said[min(said)]}' if said else ''


def open_(program, whole, names):
    look, out = Look(program, whole), {}
    for n in names:
        d = whole[n]
        _, args, ret = program.said.get(objects.place(d), (d, None, None))
        if why := garbage(variadic.words(program, d), args, ret, look.calls(d), variadic.jumps_of(program, d)):
            out[n] = why
    return out
