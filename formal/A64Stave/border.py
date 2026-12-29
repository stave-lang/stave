import re, struct

import aims, source

LOCATION, BASE_, UPPER, COUNT = 0x02, 0x40, 0x2f, 0x37
SIZE, TYPE = 0x0b, 0x49
VARIABLE, PARAM, BLOCK, INLINED, SUBRANGE, ARRAY = 0x34, 0x05, 0x0b, 0x1d, 0x21, 0x01
SAME = {0x16, 0x26, 0x35, 0x37, 0x47}
CFA, SP, FP = 'c', 's', 'f'
TOLD, READ, GIVEN = 0, 1, 2


def sleb(b, at=0):
    v = shift = 0
    while at < len(b):
        x = b[at]
        at += 1
        v |= (x & 0x7f) << shift
        shift += 7
        if not x & 0x80:
            return (v - (1 << shift) if x & 0x40 else v), at
    return None, at


def size_of(debug, at):
    for _ in range(32):
        d = debug.dies.get(at)
        if d is None:
            return None
        if d['tag'] not in SAME:
            break
        at = d.get(TYPE)
    else:
        return None
    n = debug.get(d, SIZE)
    if isinstance(n, int):
        return n
    if d['tag'] != ARRAY:
        return 8 if d['tag'] in (0x0f, 0x10, 0x42) else None
    n = size_of(debug, d.get(TYPE))
    for k in d['kids']:
        k = debug.dies[k]
        if k['tag'] != SUBRANGE or n is None:
            continue
        c = k.get(COUNT, k[UPPER] + 1 if isinstance(k.get(UPPER), int) else None)
        if not isinstance(c, int):
            return None
        n *= c
    return n


def has_array(debug, at, deep=0):
    for _ in range(32):
        d = debug.dies.get(at)
        if d is None or deep > 8:
            return False
        if d['tag'] == ARRAY:
            return True
        if d['tag'] in (0x13, 0x17, 0x02):
            return any(has_array(debug, debug.dies[k].get(TYPE), deep + 1) for k in d['kids'] if debug.dies[k]['tag'] == 0x0d)
        if d['tag'] not in SAME:
            return False
        at = d.get(TYPE)
    return False


def scalar(debug, at):
    for _ in range(32):
        d = debug.dies.get(at)
        if d is None:
            return False
        if d['tag'] not in SAME:
            return d['tag'] in (0x24, 0x0f, 0x10, 0x42, 0x04)
        at = d.get(TYPE)
    return False


def points(debug, at):
    for _ in range(32):
        d = debug.dies.get(at)
        if d is None or d['tag'] not in SAME:
            return d is not None and d['tag'] == 0x0f
        at = d.get(TYPE)
    return False


def base_of(b):
    if not isinstance(b, bytes) or not b:
        return None
    if b == b'\x9c':
        return CFA, 0
    if b in (b'\x6f', b'\x6d'):
        return SP if b == b'\x6f' else FP, 0
    if b[0] in (0x8f, 0x8d):
        v, at = sleb(b, 1)
        return (SP if b[0] == 0x8f else FP, v) if at == len(b) else None
    return None


def place_of(b, base):
    if not isinstance(b, bytes) or not b:
        return None
    if b[0] == 0x91 and base:
        v, at = sleb(b, 1)
        return (base[0], base[1] + v) if at == len(b) else None
    return base_of(b) if b[0] in (0x8f, 0x8d) else None


def shape(debug, at, deep=0):
    for _ in range(32):
        d = debug.dies.get(at)
        if d is None or deep > 12:
            return None
        if d['tag'] not in SAME:
            break
        at = d.get(TYPE)
    else:
        return None
    n = size_of(debug, at)
    if d['tag'] == ARRAY:
        inner = shape(debug, d.get(TYPE), deep + 1)
        for k in reversed([debug.dies[k] for k in d['kids'] if debug.dies[k]['tag'] == SUBRANGE]):
            c = k.get(COUNT, k[UPPER] + 1 if isinstance(k.get(UPPER), int) else None)
            inner = ('array', c, inner) if isinstance(c, int) and inner else None
        return inner
    if d['tag'] in (0x13, 0x17):
        out = {}
        for k in (debug.dies[k] for k in d['kids']):
            off, inner = (0 if d['tag'] == 0x17 else k.get(0x38)), shape(debug, k.get(TYPE), deep + 1) if k['tag'] == 0x0d else None
            if inner is None or not isinstance(off, int) or 0x0d in k:
                continue
            if name := debug.get(k, 0x03):
                out[name] = off, inner
            elif inner[0] == 'struct':
                out.update({m: (off + o, t) for m, (o, t) in inner[2].items()})
        return ('struct', n, out) if isinstance(n, int) else None
    return ('scalar', n) if isinstance(n, int) else None


def firm(debug, at):
    for _ in range(32):
        d = debug.dies.get(at)
        if d is None or d['tag'] not in SAME:
            return False
        if d['tag'] == 0x26:
            return True
        at = d.get(TYPE)
    return False


class Var:
    def __init__(self, debug, d, base):
        at = debug.get(d, TYPE)
        self.name, self.line, self.type, self.array = debug.get(d, 0x03), debug.get(d, 0x3b), shape(debug, at), d['tag'] == VARIABLE and has_array(debug, at)
        self.homes = {p for b in debug.places(d) if (p := place_of(b, base))}
        self.home, self.size, self.one, self.firm, self.place = min(self.homes) if len(self.homes) == 1 else None, size_of(debug, at), scalar(debug, at), firm(debug, at), None
        self.own, self.param, self.points = True, False, points(debug, at)


class Frame:
    def __init__(self, debug, d):
        self.vars, self.name = [], debug.get(d, 0x03)
        self.said = [(self.name, debug.get(d, 0x3b))]
        base, said, inner = base_of(debug.get(d, BASE_)), debug.producer(d), False

        def walk(d, own):
            nonlocal inner
            for k in d['kids']:
                k = debug.dies[k]
                if k['tag'] in (BLOCK, INLINED):
                    inner = inner or k['tag'] == INLINED
                    walk(k, own and k['tag'] == BLOCK)
                elif k['tag'] in (VARIABLE, PARAM):
                    self.vars.append(Var(debug, k, base))
                    self.vars[-1].own, self.vars[-1].param = own, own and k['tag'] == PARAM
                    if own and self.vars[-1].name:
                        self.said.append((self.vars[-1].name, self.vars[-1].line))
        walk(d, True)
        self.arrays = any(v.array for v in self.vars)
        if said.startswith('GNU C'):
            self.plain = not re.search(r'(^| )-O(?!0)', said)
        else:
            self.plain = 'clang version' in said and not (d.keys() & {0x7a, 0x2117, 0x3fe1}) and all(v.home or not v.size for v in self.vars)
        self.plain = self.plain and not inner


def frame(debug, d):
    return Frame(debug, d)


def signed(v, n):
    return v - (1 << n) if v >> n - 1 & 1 else v


def fixed(w):
    rn, rt, vec = w >> 5 & 31, w & 31, w >> 26 & 1
    far = w & 0x3b000000 == 0x39000000
    if far or w & 0x3b200000 == 0x38000000 and w >> 10 & 3 != 2:
        how = w >> 22 & 3
        if not vec and w >> 30 == 3 and how > 1:
            return None
        n = 16 if vec and w >> 30 == 0 and how > 1 else 1 << (w >> 30)
        at = (w >> 10 & 0xfff) * n if far else 0 if w >> 10 & 3 == 1 else signed(w >> 12 & 0x1ff, 9)
        step = signed(w >> 12 & 0x1ff, 9) if not far and w >> 10 & 1 else 0
        return rn, at, n, [rt], bool(how & 1 if vec else how), vec, w >> 30 == 3, step
    if w & 0x3a000000 == 0x28000000:
        n = 4 << (w >> 30) if vec else 8 if w >> 31 else 4
        at = signed(w >> 15 & 0x7f, 7) * n
        return rn, 0 if w >> 23 & 3 == 1 else at, 2 * n, [rt, w >> 10 & 31], bool(w >> 22 & 1), vec, n == 8, at if w >> 23 & 1 else 0
    return None


def steps(code):
    down, fp, first, last, cuts = 0, None, None, None, []
    for i, (w,) in enumerate(struct.iter_unpack('<I', code[:len(code) // 4 * 4])):
        n = 0
        if w & 0xff8003ff == 0xd10003ff:
            n = (w >> 10 & 0xfff) << (12 if w & 0x400000 else 0)
        elif w & 0x3be003e0 == 0x29a003e0:
            n = (4 << (w >> 30) if w >> 26 & 1 else 8 if w >> 31 else 4) * (128 - (w >> 15 & 0x7f))
        elif w & 0x3b300fe0 == 0x38100fe0:
            n = 512 - (w >> 12 & 0x1ff)
        elif w & 0xff20001f == 0xcb20001f or w & 0xff80001f == 0x9100001f and w >> 5 & 31 not in (29, 31):
            return None, None, -1
        elif w & 0xff8003ff == 0x910003fd and fp is None:
            fp = down - ((w >> 10 & 0xfff) << (12 if w & 0x400000 else 0))
        elif w >> 26 in (0b000101, 0b100101) or w >> 24 in (0x54, 0x34, 0xb4, 0x35, 0xb5, 0x36, 0xb6, 0x37, 0xb7) or w >> 25 == 0b1101011:
            cuts.append(i)
        if n:
            down += n
            first, last = i if first is None else first, i
    if first is not None and any(first < c < last for c in cuts):
        return None, None, -1
    return down, fp, -1 if last is None else last


def goes(w, i):
    if w >> 26 == 0b000101:
        return [i + signed(w & 0x3ffffff, 26)], False
    if w >> 24 == 0x54 or w >> 25 & 0x3f == 0b011010:
        return [i + signed(w >> 5 & 0x7ffff, 19)], True
    if w >> 25 & 0x3f == 0b011011:
        return [i + signed(w >> 5 & 0x3fff, 14)], True
    if w >> 25 == 0b1101011 and w >> 21 & 15 != 1:
        return [], False
    return None


KEPT = range(19, 31), range(8, 16)
CALLED, VEILED = 1 << 30 | (1 << 19) - 1, 1 << 30 | 3 << 16


def ones(w):
    v, r = (1 << (w >> 10 & 63) + 1) - 1, w >> 16 & 63
    return (v >> r | v << 64 - r) & (1 << 64) - 1


def writes(w):
    if w >> 26 == 0b100101 or w >> 25 == 0b1101011 and w >> 21 & 15 == 1:
        return CALLED
    if goes(w, 0):
        return 0
    if f := fixed(w):
        return sum(1 << r for r in {*(f[3] if f[4] else ()), *([f[0]] if f[7] else ())})
    if w & 0x3fe00000 == 0x3a400000:
        return 0
    if w & 0x3b200c00 == 0x38200800:
        return 1 << (w & 31) if w >> 22 & 3 else 0
    if w & 0xbfbf0000 == 0x0c000000 and w >> 12 & 15 in ROWS:
        return 0
    if w >> 27 & 1 and not w >> 25 & 1:
        return sum(1 << r for r in {*((w + k & 31) for k in range(4)), w >> 5 & 31, w >> 10 & 31, w >> 16 & 31})
    return 1 << (w & 31)


FAR = 'far', None
ROWS = {7: 1, 10: 2, 6: 3, 2: 4}


def sites(form):
    return form if isinstance(form, frozenset) else frozenset([form])


class State:
    def __init__(self, regs, cells):
        self.regs, self.cells = regs, cells

    def copy(self):
        return State(dict(self.regs), dict(self.cells))

    def meet(self, other):
        def both(a, b):
            out = {}
            for k in a.keys() & b.keys():
                if a[k] == b[k]:
                    out[k] = a[k]
                elif a[k][0] == b[k][0] and a[k][0] != 'sp':
                    out[k] = a[k][0], None
                elif not {a[k][0], b[k][0]} & {'sp', 'far'}:
                    out[k] = sites(a[k][0]) | sites(b[k][0]), None
            return out
        return State(both(self.regs, other.regs), both(self.cells, other.cells))

    def same(self, other):
        return self.regs == other.regs and self.cells == other.cells


class Walk:
    def __init__(self, code, lent, jumps, span, calls={}, back=frozenset(), leak=False):
        self.calls, self.back = calls, back
        self.ws = [w for w, in struct.iter_unpack('<I', code[:len(code) // 4 * 4])]
        self.lent, self.jumps, self.span, self.leak, self.lost = lent, jumps, span, leak, False
        self.made, self.seen = {}, {}
        self.run()
        if self.leak and not leak:
            self.made, self.seen = {}, {}
            self.run()

    def run(self):
        n, before = len(self.ws), {}
        aims = {i for i, w in enumerate(self.ws) if w & 0xfffffc1f == 0xd61f0000}
        self.lost = not aims <= self.jumps.keys()
        aims = {0} | {t for l in self.jumps.values() for t in l} | {t for i, w in enumerate(self.ws) if (g := goes(w, i)) for t in g[0]}
        todo = [(0, State({**{r: FAR for r in range(31)}, 31: ('sp', 0)}, {}))]
        while todo and not self.lost:
            i, st = todo.pop()
            while 0 <= i < n:
                if i in aims:
                    old = before.get(i)
                    st = st if old is None else old.meet(st)
                    if old is not None and st.same(old):
                        break
                    before[i], st = st, st.copy()
                g = goes(self.ws[i], i)
                if g is None:
                    self.step(i, st)
                    i += 1
                    continue
                todo += [(t, st.copy()) for t in (*g[0], *self.jumps.get(i, ()))]
                if not g[1]:
                    break
                i += 1

    def note(self, i, st, rn, off, n, load, regs, vec, wide):
        v = st.regs.get(rn)
        row = None if v is None else (v[0], v[1], None if v[1] is None or off is None else v[1] + off, n, load, tuple(regs), bool(vec), wide)
        self.seen.setdefault(i, set()).add(row)

    def wipe(self, st, at, n):
        for a in [a for a in st.cells if at is None or a < at + n and at < a + 8]:
            del st.cells[a]

    def wipe_from(self, st, v):
        aims = [None] if v is None else [v[1]] if v[0] == 'sp' else [a for s in sites(v[0]) for a in self.made.get(s, [None])]
        for r in [None] if None in aims else [self.span(a) for a in aims]:
            self.wipe(st, *(r or (None, 0)))

    def put(self, st, r, v):
        if r != 31:
            st.regs.pop(r, None)
            if v is not None:
                st.regs[r] = v

    def among(self, st, *rs):
        return FAR if all(r == 31 or st.regs.get(r) == FAR for r in rs) else None

    def step(self, i, st):
        w, regs = self.ws[i], st.regs
        rd, rn, rm, ra, top = w & 31, w >> 5 & 31, w >> 16 & 31, w >> 10 & 31, w >> 25 & 15
        if w >> 26 == 0b100101 or w >> 25 == 0b1101011:
            self.leak = self.leak or any(regs.get(r) != FAR for r in range(8))
            first = regs.get(0)
            for r in range(31):
                if self.calls.get(i, CALLED) >> r & 1:
                    self.put(st, r, None if self.leak else FAR)
            if i in self.back:
                self.put(st, 0, first)
        elif w & 0x1f800000 == 0x11000000:
            k = (w >> 10 & 0xfff) << (12 if w >> 22 & 1 else 0)
            v = self.moved(i, regs.get(rn), -k if w >> 30 & 1 else k, rd) if w >> 31 and not (w >> 29 & 1 and rd == 31) else self.among(st, rn) if rn != 31 else FAR
            if rd != 31:
                self.put(st, rd, v)
            elif not w >> 29 & 1:
                regs.pop(31, None)
                if v is not None and v[0] == 'sp':
                    regs[31] = v
        elif w & 0xffc00000 == 0xb2400000 and rd != 31 and regs.get(rn, FAR) != FAR and regs[rn][1] is not None and (k := ones(w)) < 16 and not regs[rn][1] & k:
            self.put(st, rd, self.moved(i, regs[rn], k, rd))
        elif w & 0xffe0ffe0 == 0xaa0003e0:
            self.put(st, rd, FAR if rm == 31 else regs.get(rm))
        elif w & 0xbfe00000 == 0x8b200000 or w & 0xbf200000 == 0x8b000000 or w & 0xff200000 == 0xaa000000:
            ext = w >> 21 & 1 and w >> 24 & 31 == 0b01011
            a, b = FAR if rn == 31 and not ext else regs.get(rn), FAR if rm == 31 else regs.get(rm)
            if ext and rd == 31:
                regs.pop(31, None)
            elif a is None or b is None or 'sp' in (a[0], b[0]) or FAR not in (a, b):
                own = [v for v in (a, b) if v and v[0] not in ('sp', 'far')]
                self.put(st, rd, (own[0][0], None) if len(own) == 1 and None in (a, b) and not w >> 30 & 1 else None)
            else:
                self.put(st, rd, FAR if a == b else ((a if b == FAR else b)[0], None))
        elif w & 0x3fe00800 == 0x1a800000:
            a, b = (FAR if r == 31 else regs.get(r) for r in (rn, rm))
            self.put(st, rd, a if a == b else (a[0], None) if a and b and a[0] == b[0] != 'sp' else None)
        elif w >> 27 & 1 and not w >> 25 & 1:
            self.memory(i, w, st, rn, rm)
        elif w >> 12 == 0xd5032 or w & 0x3fe00000 == 0x3a400000:
            pass
        elif top in (8, 9):
            if w & 0x1f800000 == 0x12000000 and rd == 31 and w >> 29 & 3 != 3:
                regs.pop(31, None)
            self.put(st, rd, FAR if w >> 23 & 7 in (0, 1, 5) else self.among(st, rn, rm if w >> 23 & 7 == 7 else rn))
        elif top in (7, 15):
            if w & 0x7f36fc00 == 0x1e260000 or w & 0xbfe0fc00 in (0x0e000c00, 0x0e001c00):
                self.leak = self.leak or self.among(st, rn) is None
            self.put(st, rd, None if self.leak else FAR)
        else:
            self.put(st, rd, self.among(st, rn, rm, *([ra] if w >> 24 & 31 == 0b11011 else [])))

    def moved(self, i, v, k, rd):
        if v is None or v == FAR:
            return v
        at = None if v[1] is None else v[1] + k
        if v[0] != 'sp' or rd in (31, 29) and at is not None:
            return v[0], at
        self.made.setdefault(i, set()).add(at)
        return i, at

    def loaded(self, st, v, at):
        if v == FAR:
            return None if self.leak else FAR
        return None if at is None else st.cells.get(at)

    def memory(self, i, w, st, rn, rm):
        v = st.regs.get(rn)
        if f := fixed(w):
            _, off, n, rts, load, vec, wide, step = f
            self.note(i, st, rn, off, n, load, rts, vec, wide)
            at, size = None if v is None or v[1] is None else v[1] + off, n // len(rts)
            if load and vec:
                self.leak = self.leak or v != FAR and (at is None or any(c != FAR for a, c in st.cells.items() if a < at + n and at < a + 8))
            elif load:
                for k, r in enumerate(rts):
                    self.put(st, r, self.loaded(st, v, at if at is None else at + size * k) if size == 8 and wide else FAR)
            else:
                held = [FAR if vec or r == 31 else st.regs.get(r) for r in rts]
                if v != FAR and at is None:
                    self.wipe_from(st, v)
                elif v != FAR:
                    self.wipe(st, at, n)
                for k, h in enumerate(held):
                    if size == 8 and wide and not vec and v is not None and v != FAR and at is not None and not self.lent(at + 8 * k) and h is not None and h[0] != 'sp':
                        st.cells[at + 8 * k] = h
                    elif h != FAR and v in (None, FAR):
                        self.leak = True
            if step and rn == 31:
                st.regs.pop(31, None)
                if v is not None and v[1] is not None:
                    st.regs[31] = v[0], v[1] + step
            elif step and not (load and not vec and rn in rts):
                self.put(st, rn, v if v is None or v == FAR else None if v[0] == 'sp' else (v[0], None if v[1] is None else v[1] + step))
            return
        if w & 0x3b200c00 == 0x38200800:
            vec, how = w >> 26 & 1, w >> 22 & 3
            n = 16 if vec and w >> 30 == 0 and how > 1 else 1 << (w >> 30)
            self.note(i, st, rn, None, n, bool(how), [w & 31], vec, False)
            if how and not vec:
                self.put(st, w & 31, self.loaded(st, v, None) if n == 8 else FAR)
            elif not how:
                if v != FAR:
                    self.wipe_from(st, v)
                if n == 8 and not vec and w & 31 != 31 and st.regs.get(w & 31) != FAR and v in (None, FAR):
                    self.leak = True
            return
        if w >> 27 & 7 == 0b111 and w >> 30 == 3 and w >> 26 & 1 == 0 and w >> 22 & 3 == 2 or w & 0xbf000000 == 0x18000000:
            if w >> 27 & 7 == 0b011:
                self.put(st, w & 31, FAR)
            return
        if w & 0xbfbf0000 == 0x0c000000 and w >> 12 & 15 in ROWS:
            load, n = bool(w >> 22 & 1), (16 if w >> 30 & 1 else 8) * ROWS[w >> 12 & 15]
            self.note(i, st, rn, 0, n, load, [], True, False)
            at = None if v is None else v[1]
            if load:
                self.leak = self.leak or v != FAR and (at is None or any(c != FAR for a, c in st.cells.items() if a < at + n and at < a + 8))
            elif v != FAR and at is None:
                self.wipe_from(st, v)
            elif v != FAR:
                self.wipe(st, at, n)
            return
        self.note(i, st, rn, None, 1, False, [], False, False)
        self.leak = self.leak or any(st.regs.get(r) != FAR for r in (w & 31, w >> 10 & 31, rm) if r != 31)
        for r in (w & 31, w >> 10 & 31, rm):
            self.put(st, r, None if self.leak or v != FAR else FAR)
        if w & 0xbe800000 == 0x0c800000:
            if rn == 31:
                st.regs.pop(31, None)
            else:
                self.put(st, rn, v if v is None or v == FAR else (v[0], None))
        if v != FAR:
            self.wipe(st, None, 0)


class World:
    def __init__(self, debug, f, down, fp, text):
        base = {CFA: 0, SP: -down, FP: None if fp is None else -fp}
        self.vars, self.arrays, self.fixed, self.made, self.values, self.known = set(), {}, set(), {}, debug.values, debug.known
        self.places = []
        for v in f.vars:
            v.place = None if not v.home or base[v.home[0]] is None else base[v.home[0]] + v.home[1]
            if v.place is not None and v.size and v.place < 0:
                self.places.append(v)
            if v.name:
                self.vars.add(v.name)
            if v.name and v.firm:
                self.fixed.add(v.name)
            if v.array:
                self.arrays.setdefault(v.name, []).append(v)
                if text and v.name and (t := source.made(text, v.name, v.line)):
                    self.made.setdefault(v.name, set()).add(t)
        self.whole = all(n and v.type for n, l in self.arrays.items() for v in l)
        self.plain = {own: {v.name for v in f.vars if v.own == own and not v.array} for own in (True, False)}
        self.points = {own: {v.name for v in f.vars if v.own == own and v.points} - {v.name for v in f.vars if v.own == own and not v.points} for own in (True, False)}
        self.mixed, self.outer = self.arrays.keys() & (self.plain[True] | self.plain[False]), {}
        self.body = text and text.body(*f.said[0])

    def holding(self, a, b):
        return [v for v in self.places if v.place <= a and b <= v.place + v.size]

    def span(self, a):
        l = [v for v in self.places if v.place <= a < v.place + v.size + v.array]
        return (min(v.place for v in l), max(v.place + v.size for v in l) - min(v.place for v in l)) if l else None

    def free(self, a, b):
        return not any(v.place < b and a < v.place + v.size for v in self.places)


class Proof:
    def __init__(self, debug, section, value, code, f, down, fp):
        self.debug, self.section, self.value, self.f = debug, section, value, f
        self.path = debug.position(section, value)[0]
        self.text = debug.source(self.path) if self.path else None
        self.by, self.how = GIVEN if self.path in debug.given else READ, set()
        if self.text and self.by == GIVEN and not self.text.fits(f.said):
            self.text = None
        self.world = World(debug, f, down, fp, self.text)
        self.aims = aims.Aims(self.text, self.world) if self.text else None
        jumps, calls = debug.elf.jumps.get((section, value), {}), debug.touched(section, value, len(code) // 4)
        own = {t[0] for t in getattr(debug.elf, 'syms', ()) if t[1] == 2 and t[4]}
        back = {i for i, name in debug.calls(section, value, len(code) // 4) if name not in own and name in ('memcpy', 'memmove', 'memset', 'strcpy', 'strcat', 'strncpy')}
        self.walk = Walk(code, lambda at: True, jumps, self.world.span, calls, back)
        out = {v for l in self.walk.made.values() for x in l for v in ([] if x is None else self.world.holding(x, x + 1))}
        lost = any(x is None for l in self.walk.made.values() for x in l)
        self.walk = Walk(code, lambda at: lost or any(v in out for v in self.world.holding(at, at + 8)) or not self.world.holding(at, at + 8) and not self.world.free(at, at + 8), jumps, self.world.span, calls, back)
        self.count, self.parts, self.said = {}, {}, {}
        for i in range(len(self.walk.ws)):
            self.parts[i] = self.around(i)
        self.past, self.vague = self.over()
        for (at, name) in debug.calls(section, value, len(self.walk.ws)):
            for n, _ in self.parts[at] or ():
                self.count.setdefault(n, {})
                self.count[n][name] = self.count[n].get(name, 0) + 1

    def over(self):
        if not self.text or not self.world.body or not self.world.whole:
            return [], True
        lo, hi = self.world.body
        said = [source.read(self.text, [(n, self.text.toks[a:b])], self.aims.of_part, {}) for n, (a, b) in enumerate(self.text.parts) if lo <= a and b <= hi]
        return [r for s in said for r in s.past], any(s.wild for s in said)

    def around(self, i):
        path, line, col = self.debug.position(self.section, self.value + 4 * i)
        return self.text.around(line, col) if self.text and path == self.path and line > 0 else None

    def read(self, i):
        segs = self.parts[i]
        if not segs or not self.world.whole:
            return None
        key = tuple(n for n, _ in segs)
        if key not in self.said:
            calls = {}
            for n in key:
                for name, k in self.count.get(n, {}).items():
                    calls[name] = calls.get(name, 0) + k
            self.said[key] = source.read(self.text, segs, self.aims.of_part, calls)
        return self.said[key]

    def sure(self, i, a, b, vs, store=False):
        if all(v in vs for v in self.f.vars if v.array):
            self.how.add(TOLD)
            return True
        self.how.add(self.by)
        said = self.read(i)
        if said is None or said.wild or any(x < b and a < y for x, y in [*said.bad, *self.past]):
            return False
        names = {v.name for v in vs if not self.twin(i, v)}
        rest = said.names - names
        if self.f.plain or not said.through and (not rest or not rest & said.loose and (said.names & names or not any(v.array for v in vs))):
            return True
        return self.named(i, store) in names

    def twin(self, i, v):
        if self.f.plain or not any(x.array and x.name == v.name and (x.place, x.size) != (v.place, v.size) for x in self.f.vars):
            return False
        views = [self.aims.of_part(n) for n, _ in self.parts[i]] if self.aims and self.aims.main else [None]
        return not all(w and [x.place for x in w.arrays.get(v.name, ())] == [v.place] and not any(v.name in l for l in w.outer.values()) for w in views)

    def named(self, i, store):
        _, line, col = self.debug.position(self.section, self.value + 4 * i)
        n = self.parts[i][0][0]
        name = self.text.named_at(line, col, store, self.aims.of_part(n))
        if name is None and not store and (right := self.text.right(line, col)) is not None:
            said = source.read(self.text, [(n, right)], self.aims.of_part, {})
            name = min(said.names) if len(said.names) == 1 and not (said.wild or said.through or said.past) else None
        return name

    def stores(self, i):
        rows = self.walk.seen.get(i, {None})
        return None not in rows and not any(r[4] for r in rows)

    def start(self, i, at, use):
        vs = self.world.holding(at, at + 1)
        if len({(v.place, v.size) for v in vs}) > 1:
            said = self.read(i)
            self.how.add(self.by)
            vs = [v for v in vs if said and v.name in said.names]
        if not vs or len({(v.place, v.size) for v in vs}) > 1 or not (self.sure(i, at, at + 1, vs) or not self.f.plain and self.sure(use, at, at + 1, vs, self.stores(use))):
            return None
        return vs[0].place, vs[0].size

    def walked(self, base, i):
        said = self.read(i)
        if said is None or said.wild or said.through or said.past:
            return None
        self.how.add(self.by)
        name = min(said.names) if len(said.names) == 1 else self.named(i, self.stores(i))
        vs = [v for v in self.f.vars if v.array and v.name == name]
        if len(vs) != 1 or name not in said.loose or vs[0].place is None or not vs[0].place <= base <= vs[0].place + vs[0].size:
            return None
        return vs[0].place, vs[0].size

    def home(self, i, row, saves):
        if row is None:
            return None
        form, base, at, n, load, regs, vec, wide = row
        if row[:2] == FAR:
            return None
        if form != 'sp':
            found = set()
            for s in sites(form):
                made = self.walk.made.get(s, {None})
                found.add(None if len(made) != 1 or None in made else self.start(s, *made, i) or self.walked(*made, i))
            r = found.pop() if len(found) == 1 else None
            return r if r and (at is None or r[0] <= at and at + n <= r[0] + r[1]) else None
        if base is None:
            return None
        if at is None:
            return self.start(i, base, i)
        kept, slots, first = saves
        if i in kept or load and wide and all(slots.get(at + 8 * k) == {(r, vec)} for k, r in enumerate(regs)):
            return at, n
        if self.f.plain and (i in first and any(v.param and v.one and (v.place, v.size) == (at, n) for v in self.world.places) or self.slot(i, at, n)):
            return at, n
        vs = self.world.holding(at, at + n)
        if not vs:
            return (at, n) if self.world.free(at, at + n) and self.sure(i, at, at + n, [], not load) else None
        if not load and any(v.one and v.size != n for v in vs) or not self.sure(i, at, at + n, vs, not load):
            return None
        v = min(vs, key=lambda v: v.size)
        return v.place, v.size

    def slot(self, i, at, n):
        if self.debug.position(self.section, self.value + 4 * i)[1] != 0 or not self.world.free(at, at + n) or any(x < at + n and at < y for x, y in self.past):
            return False
        stores = []
        for j, rows in self.walk.seen.items():
            for r in rows:
                if r and r[0] == 'sp' and r[2] is not None and r[2] < at + n and at < r[2] + r[3]:
                    if (r[2], r[3]) != (at, n):
                        return False
                    stores += [j] * (not r[4])
        return bool(stores) and all(self.sure(j, at, at + n, [], True) if self.debug.position(self.section, self.value + 4 * j)[1] else not self.vague for j in stores)

    def saves(self):
        ws, n = self.walk.ws, len(self.walk.ws)
        may, todo = {0: 0}, [0]
        while todo:
            i = todo.pop()
            out, g = may[i] | writes(ws[i]), goes(ws[i], i)
            for t in [*g[0], *self.walk.jumps.get(i, ()), *([i + 1] if g[1] else [])] if g else [i + 1]:
                if 0 <= t < n and (t not in may or may[t] | out != may[t]):
                    may[t] = may.get(t, 0) | out
                    todo.append(t)
        kept, slots, first = set(), {}, set()
        for i, rows in self.walk.seen.items():
            f, row = fixed(ws[i]), next(iter(rows))
            if f and not f[4] and not f[5] and i in may and len(f[3]) == 1 and f[3][0] < 8 and not may[i] >> f[3][0] & 1:
                first.add(i)
            if f is None or f[4] or not f[6] or len(rows) != 1 or row is None or row[0] != 'sp' or row[2] is None or i not in may:
                continue
            if all(r in KEPT[bool(f[5])] and not may[i] >> r & 1 for r in f[3]):
                kept.add(i)
                for k, r in enumerate(f[3]):
                    slots.setdefault(row[2] + 8 * k, set()).add((r, bool(f[5])))
        return kept, slots, first

    def all(self):
        good, odd, saves = {}, [], self.saves()
        self.leans = set()
        if self.walk.lost:
            return {}, [i for i, w in enumerate(self.walk.ws) if w >> 27 & 1 and not w >> 25 & 1]
        for i, rows in sorted(self.walk.seen.items()):
            self.how = set()
            l = {self.home(i, r, saves) for r in rows}
            if len(l) == 1 and None not in l:
                (at, n), = l
                good[i] = -at, n, max(self.how, default=TOLD)
                self.leans |= self.how
            elif any(r is None or r[0] != 'far' and not (r[0] == 'sp' and r[2] is not None and r[2] >= 0) for r in rows):
                odd.append(i)
        return good, odd


def tokens(debug, section, value, code):
    f = getattr(debug, 'frames', {}).get((section, value))
    if f is None or not f.vars:
        return []
    down, fp, _ = steps(code)
    out = set()
    for v in f.vars:
        if v.home and v.size:
            base = {CFA: 0, SP: down, FP: fp}[v.home[0]]
            if base is not None and base - v.home[1] > 0:
                out.add((base - v.home[1], v.size))
    head = [f'&{a}:{n}' for a, n in sorted(out)]
    if not f.arrays:
        return head
    if not down:
        return head + ['&*']
    proof = Proof(debug, section, value, code, f, down, fp)
    good, odd = proof.all()
    debug.leans[section, value] = proof.leans
    return head + ['&*'] + [f'&={i}:{a}:{n}' + f':{by}' * (by != TOLD) for i, (a, n, by) in good.items()] + [f'&-:{i}' for i in odd]


def told(debug, section, value):
    leans = getattr(debug, 'leans', {}).get((section, value))
    if not leans:
        return ''
    says = {TOLD: 'by the debug information', READ: 'by the C text that the line table names', GIVEN: 'by the C text in the folder that --source-root names'}
    names = {TOLD: ['border:debug'], READ: ['border:source'], GIVEN: ['border:source', 'source:given']}
    return f'accesses to the own frame start from their variables {" and ".join(says[k] for k in sorted(leans))}; [assume {" ".join(dict.fromkeys(n for k in sorted(leans) for n in names[k]))}]'
