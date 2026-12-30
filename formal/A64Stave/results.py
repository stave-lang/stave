import collections, re

import known, objects, variadic
from variadic import bits, called, returns

GONE = {'abort', 'exit', '_exit', '__stack_chk_fail', '__assert_fail'}
VOID = GONE | {'free', 'bzero', 'explicit_bzero', 'qsort', 'srand', 'perror', 'rewind', 'setbuf'}
FLOATS = {'f16', 'f32', 'f64'}
SHOWN = re.compile(r'\((.*)\) -> (.*)')
Call = collections.namedtuple('Call', 'name takes kind keeps gone')
BLIND = Call('', None, None, (), False)


def reads(w):
    top, rn, rm, vector, kind = bits(w, 28, 25), bits(w, 9, 5), bits(w, 20, 16), bits(w, 26, 26), bits(w, 29, 27)
    if top not in (4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15):
        return set()
    if top in (4, 6, 12, 14) and kind == 1:
        if vector:
            return {rn, *[rm] * bits(w, 23, 23)} - {31}
        if bits(w, 22, 22) and not (bits(w, 23, 23) and bits(w, 21, 21)):
            return {rn} - {31}
    if top in (4, 6, 12, 14) and kind == 7 and not vector and not bits(w, 24, 24) and bits(w, 21, 21) and bits(w, 11, 10) == 0:
        return {rn, rm} - {31}
    if w >> 25 == 0x6b:
        return {rn} - {31}
    if top in (7, 15) and w & 0x9fe08400 == 0x0e000400 and (bits(w, 29, 29) or bits(w, 14, 11) not in (1, 3)):
        return set()
    return variadic.reads(w)


def gives(w, real):
    if called(w):
        return True
    top, rd, kind = bits(w, 28, 25), w & 31, bits(w, 29, 27)
    if not real:
        still = top in (4, 6, 12, 14) and bits(w, 26, 26) and kind in (1, 5) and not bits(w, 23, 23)
        return not still and 0 in variadic.changes(w)
    if top in (7, 15):
        return rd == 0 and not variadic.writes(w) and w & 0x5f203c00 != 0x1e202000 and w & 0x5f200c00 != 0x1e200400
    if top in (6, 14) and bits(w, 26, 26):
        return kind == 3 and rd == 0 or bool(bits(w, 22, 22)) and (rd == 0 or kind == 5 and bits(w, 14, 10) == 0)
    return False


def real_(t):
    return isinstance(t, str) and t in FLOATS


def sources(code, back, i, real, calls):
    out, seen, todo, entry = set(), set(), [i], False
    while todo:
        k = todo.pop()
        entry = entry or k == 0
        for j in back.get(k, []):
            if j not in seen:
                seen.add(j)
                if gives(code[j], real) and not (called(code[j]) and real in calls.get(j, BLIND).keeps):
                    out.add(j)
                else:
                    todo.append(j)
    return out, entry


def after(code, i, jumps, calls):
    return ([], False) if calls.get(i, BLIND).gone else variadic.nexts(code, i, jumps)


def foreign(name):
    c = known.files.names.get(name)
    m = c and SHOWN.fullmatch(c.shown)
    if m:
        return Call(name, [t for t in m[1].split(', ') if t], m[2], (), 'gone' in c.form.split(';'))
    return Call(name, None, 'void' if name in VOID else None, (), name in GONE)


class Look:
    def __init__(self, program, whole):
        self.program, self.at, self.memo = program, {}, {}
        for d in whole.values():
            self.at.setdefault(d.name, d)
            self.at[objects.place(d)] = d

    def one(self, d):
        k = objects.place(d)
        if k in self.memo:
            return self.memo[k]
        _, args, ret = self.program.said.get(k, (d, None, None))
        self.memo[k] = Call(d.name, args, ret, (), False)
        code, jumps, calls = variadic.words(self.program, d), variadic.jumps_of(self.program, d), self.calls(d)
        keeps = tuple(real for real in (False, True) if not any(real not in calls.get(i, BLIND).keeps if called(w) else gives(w, real) for i, w in enumerate(code)))
        seen, todo, back = set(), [0] * bool(code), not code
        while todo:
            i = todo.pop()
            if i in seen or not 0 <= i < len(code):
                continue
            seen.add(i)
            on, leaves = after(code, i, jumps, calls)
            back = back or leaves or returns(code[i])
            todo += on
        out = any(variadic.leads(w)[0] is not None and not called(w) and i in calls for i, w in enumerate(code))
        self.memo[k] = Call(d.name, args, ret, () if out else keeps, not back)
        return self.memo[k]

    def calls(self, d):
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
                out[i] = self.one(c)
            elif not section:
                out[i] = foreign(name)
        return out


def garbage(code, args, ret, calls, jumps={}):
    back = {}
    for k in range(len(code)):
        for j in after(code, k, jumps, calls)[0]:
            back.setdefault(j, []).append(k)
    live, todo = set(), [0]
    while todo:
        k = todo.pop()
        if k not in live and 0 <= k < len(code):
            live.add(k)
            todo += after(code, k, jumps, calls)[0]

    def empty(i, real):
        got, entry = sources(code, back, i, real, calls)
        for j in sorted(got & live):
            c = calls.get(j, BLIND)
            if called(code[j]) and c.kind is not None and (c.kind == 'void' or real_(c.kind) != real):
                return c.name
        return '' if entry and args is not None and not any(real_(t) == real for t in args) else None

    for i, w in enumerate(code):
        if i not in live:
            continue
        c = calls.get(i, BLIND)
        if ret not in (None, 'void'):
            if returns(w):
                who = empty(i, real_(ret))
                if who is not None:
                    return f'+0x{4 * i:x}: returns what the register held after a call of {who}, which gives no such result' if who else f'+0x{4 * i:x}: returns a register that nothing has written since the entry'
            elif i in calls and not called(w) and c.kind == 'void' and not c.gone:
                return f'+0x{4 * i:x}: ends in {c.name}, which gives no result'
        used = any(not real_(t) for t in c.takes or []) if i in calls else 0 in reads(w) and not called(w)
        if used and (who := empty(i, False)):
            return f'+0x{4 * i:x}: uses what a register held after a call of {who}, which gives no such result'
    return ''


def open_(program, whole, names):
    look, out = Look(program, whole), {}
    for n in names:
        d = whole[n]
        _, args, ret = program.said.get(objects.place(d), (d, None, None))
        if why := garbage(variadic.words(program, d), args, ret, look.calls(d), variadic.jumps_of(program, d)):
            out[n] = why
    return out
