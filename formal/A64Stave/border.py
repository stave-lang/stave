import re, struct, types

import aims, source

LOCATION, BASE_, UPPER, COUNT = 0x02, 0x40, 0x2f, 0x37
SIZE, TYPE, ENCODING, FLOAT = 0x0b, 0x49, 0x3e, (0x03, 0x04)
VARIABLE, PARAM, BLOCK, INLINED, SUBRANGE, ARRAY = 0x34, 0x05, 0x0b, 0x1d, 0x21, 0x01
SAME = {0x16, 0x26, 0x35, 0x37, 0x47}
UNIT, LANGUAGE, C = 0x11, 0x13, {0x01, 0x02, 0x0c, 0x1d, 0x2c, 0x3e}
CFA, SP, FP = 'c', 's', 'f'
TOLD, READ, GIVEN = 0, 1, 2
EXACT = re.compile(r'__builtin_(?:add|sub|mul)_overflow|__atomic_[a-z_]+|__sync_[a-z_]+')
QUIET = re.compile(r'__builtin_(?:expect|unreachable|trap|constant_p|abs|labs|llabs)')
HIDDEN = re.compile(r'(?:__builtin_)?alloca\w*|__builtin_(?:frame_address|apply\w*|stack_\w+|dwarf_\w+|setjmp|longjmp)|setjmp|_setjmp|sigsetjmp')
BEFORE = {'=', ',', '(', 'return', '?', ':', '', ';', '{', '[', '!', '==', '!=', '<', '>', '<=', '>=', '&&', '||'}
AFTER = {',', ')', ';', '', ':', '?', ']', '}', '==', '!=', '<', '>', '<=', '>=', '&&', '||'}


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


def narrow(debug, at):
    n = size_of(debug, at)
    for _ in range(32):
        d = debug.dies.get(at)
        if d is None or d['tag'] not in SAME:
            return isinstance(n, int) and 0 < n <= 8 and d is not None and d['tag'] not in (0x13, 0x17, ARRAY) and debug.get(d, ENCODING) not in FLOAT
        at = d.get(TYPE)
    return False


def points(debug, at):
    for _ in range(32):
        d = debug.dies.get(at)
        if d is None or d['tag'] not in SAME:
            return d is not None and d['tag'] == 0x0f
        at = d.get(TYPE)
    return False


def aimed(debug, at):
    memo, first = debug.__dict__.setdefault('aimed', {}), at
    if first not in memo:
        for _ in range(32):
            d = debug.dies.get(at)
            if d is None or d['tag'] not in SAME:
                break
            at = d.get(TYPE)
        else:
            d = None
        memo[first] = shape(debug, d.get(TYPE)) if d is not None and d['tag'] == 0x0f else None
    return memo[first]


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


def grain(debug, at, deep=0):
    memo, hard = debug.__dict__.setdefault('grains', {}), False
    if (at, deep) in memo:
        return memo[at, deep]
    first, out = at, None
    for _ in range(32):
        d = debug.dies.get(at)
        if d is None or d['tag'] not in SAME:
            break
        at, hard = d.get(TYPE), hard or d['tag'] == 0x26
    else:
        d = None
    if d is None or deep > 4:
        pass
    elif d['tag'] == 0x24:
        kind, n = debug.get(d, ENCODING), debug.get(d, SIZE)
        out = 1 if kind == 2 else min((1 << 31) - 1, (1 << 8 * n - 1) - 1) if kind in (5, 6, 7, 8, 0x10) and isinstance(n, int) and n > 0 else None
    elif d['tag'] == 0x04:
        out = 1
    elif d['tag'] in (0x0f, ARRAY):
        at, held = d.get(TYPE), False
        while (k := debug.dies.get(at)) is not None and k['tag'] in SAME:
            at, held = k.get(TYPE), held or k['tag'] == 0x26
        more = d['tag'] == ARRAY and sum(debug.dies[k]['tag'] == SUBRANGE for k in d['kids'])
        out = grain(debug, d.get(TYPE), deep + 1)
        for _ in range(more or 1):
            out = 'to', out, hard or held
    elif d['tag'] in (0x13, 0x17):
        rows = {debug.get(k, 0x03): 1 if {0x0d, 0x6b, 0x0c} & k.keys() else grain(debug, k.get(TYPE), deep + 1) for k in (debug.dies[k] for k in d['kids']) if k['tag'] == 0x0d}
        out = 'in', {k: v for k, v in rows.items() if k}
    memo[first, deep] = out
    return out


class Var:
    def __init__(self, debug, d, base):
        at = debug.get(d, TYPE)
        self.name, self.line, self.type, self.array = debug.get(d, 0x03), debug.get(d, 0x3b), shape(debug, at), has_array(debug, at)
        said = debug.places(d)
        self.homes, self.stays = {p for b in said if (p := place_of(b, base))}, all(isinstance(b, bytes) and (not b or b[-1] == 0x9f or b[0] != 0x91 and not 0x70 <= b[0] <= 0x8f) for b in said)
        self.home, self.size, self.one, self.firm, self.place = min(self.homes) if len(self.homes) == 1 else None, size_of(debug, at), scalar(debug, at), firm(debug, at), None
        self.own, self.param, self.points, self.lent = True, False, points(debug, at), d['tag'] == PARAM
        self.aim = aimed(debug, at)
        self.grain, self.fast = grain(debug, at), any(b[:1] in (b'\x03', b'\xa1') for b in said if isinstance(b, bytes))


class Frame:
    def __init__(self, debug, d):
        self.vars, self.name, self.flat, self.inside, self.times = [], debug.get(d, 0x03), True, set(), {}
        self.said = [(self.name, debug.get(d, 0x3b))]
        self.c = next((debug.get(u, LANGUAGE) in C for u in debug.dies.values() if u['u'] is d['u'] and u['tag'] == UNIT), False)
        base, said, inner = base_of(debug.get(d, BASE_)), debug.producer(d), False

        def walk(d, own):
            nonlocal inner
            for k in d['kids']:
                k = debug.dies[k]
                if k['tag'] in (BLOCK, INLINED):
                    inner = inner or k['tag'] == INLINED
                    if k['tag'] == INLINED:
                        name = debug.get(k, 0x03)
                        self.inside, self.times[name] = self.inside | {name}, self.times.get(name, 0) + 1
                    walk(k, own and k['tag'] == BLOCK)
                elif k['tag'] in (VARIABLE, PARAM):
                    self.vars.append(Var(debug, k, base))
                    self.vars[-1].own, self.vars[-1].param = own, own and k['tag'] == PARAM
                    self.flat = self.flat and (not self.vars[-1].param or narrow(debug, debug.get(k, TYPE)))
                    if own and self.vars[-1].name:
                        self.said.append((self.vars[-1].name, self.vars[-1].line))
        walk(d, True)
        self.arrays = any(v.array for v in self.vars)
        self.slow = not re.search(r'(^| )-O(?!0)', said) if said.startswith('GNU C') else 'clang version' in said and not d.keys() & {0x7a, 0x2117, 0x3fe1}
        if said.startswith('GNU C'):
            self.plain = not re.search(r'(^| )-O(?!0)', said) and all(v.home or v.fast or not v.size for v in self.vars)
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
        self.made, self.seen, self.given = {}, {}, {}
        self.run()
        if self.leak and not leak:
            self.made, self.seen, self.given = {}, {}, {}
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
        if w >> 26 == 0b100101:
            for r, l in enumerate(self.given.setdefault(i, [set() for _ in range(8)])):
                l.add(regs.get(r))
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
            back = FAR if rm == 31 else st.regs.get(rm)
            if v == FAR and back != FAR:
                v, rn = (back, rm) if back is not None and w >> 12 & 15 == 6 else (None, None)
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


def tokens_at(toks, k):
    return toks[k][1] if 0 <= k < len(toks) else ''


def opened(toks, k):
    deep = 0
    for j in range(k, -1, -1):
        if toks[j][0] == 'op':
            deep += (toks[j][1] in source.CLOSES) - (toks[j][1] in source.OPENS)
            if deep == 0:
                return j
    return 0


def heads(toks, j):
    return j > 0 and toks[j - 1][0] == 'name' and toks[j - 1][1] not in ('return', 'else', 'do')


def taken(toks, k, world):
    if toks[k][1] != '&' or not source.unary(toks, k, world):
        return None
    j = k + 1
    while tokens_at(toks, j) == '(':
        j += 1
    if j >= len(toks) or toks[j][0] != 'name':
        return None
    end, open_ = j + 1, j - k - 1
    while end < len(toks):
        if toks[end][1] == ')' and open_:
            end, open_ = end + 1, open_ - 1
        elif toks[end][1] == '.' and end + 1 < len(toks):
            end += 2
        else:
            break
    return None if tokens_at(toks, end) in ('->', '[') else (j, end)


def strange(toks, world, text):
    for k, t in enumerate(toks):
        if t[0] == 'name' and tokens_at(toks, k - 1) not in ('.', '->', 'goto') and tokens_at(toks, k + 1) != ':' and not (
                t[1] in source.KEYWORDS or t[1] in source.ORDERS or t[1] in world.vars or t[1] in world.known or t[1] in text.types or t[1] in text.tops or t[1] in world.values or t[1] in ('sizeof', '__attribute__', 'noinline') or
                tokens_at(toks, k + 1) == '(' and source.INLINE.match(t[1])):
            return True
    return False


def nameless(toks, text):
    if any(t[0] == 'name' and HIDDEN.fullmatch(t[1]) for t in toks):
        return True
    for k, t in enumerate(toks[:-1]):
        if t[1] != ')' or toks[k + 1][1] not in ('{', '.'):
            continue
        call = heads(toks, opened(toks, k))
        if toks[k + 1][1] == '{' and not call:
            return True
        if toks[k + 1][1] == '.' and call:
            name, last = tokens_at(toks, k + 2), False
            for p, q, r in zip(text.toks, text.toks[1:], text.toks[2:]):
                if q[1] == name and r[1] in ('[', ':'):
                    return True
                last = last or q[1] == name and p[0] == 'name' and r[1] in (';', ',')
            if not last:
                return True
    return False


def about(toks, k, end, view):
    left, casts = k - 1, []
    while left >= 0:
        if toks[left][1] == '(' and tokens_at(toks, end) == ')' and not heads(toks, left):
            left, end = left - 1, end + 1
        elif toks[left][1] == ')' and source.typed(toks, left, view):
            open_ = opened(toks, left)
            casts.append(toks[open_ + 1:left])
            left = open_ - 1
        else:
            break
    return left, end, casts


def called(toks, left):
    deep, j = 0, left
    while j >= 0 and deep >= 0:
        deep += (toks[j][1] in source.CLOSES) - (toks[j][1] in source.OPENS) if toks[j][0] == 'op' else 0
        j -= deep >= 0
    return toks[j - 1][1] if j > 0 and toks[j][1] == '(' and toks[j - 1][0] == 'name' and tokens_at(toks, j - 2) not in ('.', '->') else ''


def firmly(text, name):
    says = False
    for n, (a, b) in enumerate(text.parts):
        for k in range(a + 1, min(b, len(text.toks) - 1)):
            if text.toks[k][:2] == ('name', name) and text.toks[k + 1][1] == '(':
                before = text.toks[k - 1]
                if before[1] == '*' or any(t[1] == 'static' for t in text.toks[a:k]):
                    return False
                says = says or before[1] == 'void' or 0 < (text.sizes.get(before[1]) or before[1] in source.KEYWORDS and source.basic([before[1]]) or 0) <= 4
    return says


def member(kind, toks):
    off = 0
    for k in range(0, len(toks) - 1, 2):
        hit = kind[2].get(toks[k + 1][1]) if kind and kind[0] == 'struct' and toks[k][1] == '.' else None
        if hit is None:
            return None
        off, kind = off + hit[0], hit[1]
    return off


def pointee(cast, text):
    names = [t[1] for t in cast if t[1] != '*' and t[1] not in ('const', 'volatile')]
    stars = sum(t[1] == '*' for t in cast)
    if stars != 1:
        return 8 if stars else None
    if len(names) == 1 and names[0] in text.sizes:
        return text.sizes[names[0]] if sum(b > a and text.toks[a][1] == 'typedef' and text.toks[b - 1][1] == names[0] for a, b in text.parts) == 1 else None
    return source.basic(names) if names and set(names) <= source.KEYWORDS else None


def settled(toks, view, text):
    toks, k, sizes = [('name', '_exact', *t[2:]) if t[0] == 'name' and QUIET.fullmatch(t[1]) else t for t in toks], 0, {}
    while k < len(toks):
        hit = taken(toks, k, view)
        vs = view.arrays.get(toks[hit[0]][1], []) if hit else []
        if not vs or any(v.array for v in vs):
            k += 1
            continue
        at, end = hit
        name, chain = toks[at], [t for t in toks[at + 1:end] if t[1] != ')']
        left, end, casts = about(toks, k, end, view)
        first, last = tokens_at(toks, left), tokens_at(toks, end)
        if first == '*' and source.unary(toks, left, view):
            off, n = member(vs[0].type, chain), pointee(casts[-1], text) if casts else 0
            if off is None or n is None or any(not v.size or off + n > v.size for v in vs) or last in ('[', '.', '->', '(', '++', '--'):
                return None
            if casts:
                sizes.setdefault(name[1], set()).add((off, n))
                toks, k = [*toks[:left], name, *toks[end:]], left + 1
            else:
                toks, k = [*toks[:left], name, *chain, *toks[end:]], left + 1
            continue
        if first not in BEFORE or last not in AFTER:
            return None
        if casts and EXACT.fullmatch(called(toks, left)):
            return None
        k = end
    out = []
    for k, t in enumerate(toks):
        vs = view.arrays.get(t[1], []) if t[0] == 'name' and tokens_at(toks, k - 1) not in ('.', '->') else []
        if vs and all(v.points and not v.array for v in vs) and (tokens_at(toks, k + 1) in ('->', '[') or tokens_at(toks, k - 1) == '*' and source.unary(toks, k - 1, view)):
            out += [('name', '_exact', *t[2:]), ('op', '(', *t[2:]), t, ('op', ')', *t[2:])]
        else:
            out.append(('name', '_exact', *t[2:]) if t[0] == 'name' and EXACT.fullmatch(t[1]) else t)
    return out, sizes


class World:
    def __init__(self, debug, f, down, fp, text, more=()):
        base = {CFA: 0, SP: -down, FP: None if fp is None else -fp}
        self.vars, self.arrays, self.fixed, self.made, self.known, self.more = set(), {}, set(), {}, debug.known, more
        self.own, self.grains, self.still = {}, {}, f.plain
        self.sizes = {n: z for n, z in text.sizes.items() if n not in text.flags} if text else {}
        self.places = []
        for v in f.vars:
            v.place = None if not v.home or base[v.home[0]] is None else base[v.home[0]] + v.home[1]
            if v.place is not None and v.size and v.place < 0:
                self.places.append(v)
            if v.name:
                self.vars.add(v.name)
            if v.name and v.firm:
                self.fixed.add(v.name)
            if v.name:
                self.own.setdefault(v.name, []).append(v)
                self.grains[v.name] = v.grain if v.name not in self.grains or self.grains[v.name] == v.grain else None
            if self.wide(v):
                self.arrays.setdefault(v.name, []).append(v)
                if text and v.name and (t := source.made(text, v.name, v.line)):
                    self.made.setdefault(v.name, set()).add(t)
        self.values = {n: x for n, x in debug.values.items() if x is not None and n not in self.vars}
        self.whole = all(n and v.type for n, l in self.arrays.items() for v in l)
        self.plain = {own: {v.name for v in f.vars if v.own == own and not self.wide(v)} for own in (True, False)}
        self.points = {own: {v.name for v in f.vars if v.own == own and v.points} - {v.name for v in f.vars if v.own == own and not v.points} for own in (True, False)}
        self.mixed, self.outer = self.arrays.keys() & (self.plain[True] | self.plain[False]), {}
        self.body = text and text.body(*f.said[0])

    def wide(self, v):
        return v.array or v in self.more

    def holding(self, a, b):
        return [v for v in self.places if v.place <= a and b <= v.place + v.size]

    def span(self, a):
        l = [v for v in self.places if v.place <= a < v.place + v.size + self.wide(v)]
        return (min(v.place for v in l), max(v.place + v.size for v in l) - min(v.place for v in l)) if l else None

    def free(self, a, b):
        return not any(v.place < b and a < v.place + v.size for v in self.places)


class Proof:
    def __init__(self, debug, section, value, code, f, down, fp):
        self.debug, self.section, self.value, self.f = debug, section, value, f
        self.path = debug.position(section, value)[0]
        self.text = debug.source(self.path) if self.path else None
        self.by, self.how = GIVEN if self.path in debug.given else READ, set()
        self.text = self.text.of_c() if self.text and f.c else None
        if self.text and (self.text.torn or self.by == GIVEN and not self.text.fits(f.said)):
            self.text = None
        f.plain = f.plain and not (self.text and self.text.tuned)
        self.world = World(debug, f, down, fp, self.text)
        self.aims = aims.Aims(self.text, self.world) if self.text else None
        self.lent_only, self.ws = False, [w for w, in struct.iter_unpack('<I', code[:len(code) // 4 * 4])]
        named = self.addressed()
        more = [v for v in f.vars if not v.array and (v.name in named if named is not None else not (v.one and v.stays))]
        self.sole, self.wide, self.sight, self.told = named is not None and not more, self.world, self.aims, {}
        if more and self.text:
            self.wide = World(debug, f, down, fp, self.text, more)
            self.wide.known = {*self.wide.known, '_exact'}
            self.sight = aims.Aims(self.text, self.wide)
        jumps, calls = debug.elf.jumps.get((section, value), {}), debug.touched(section, value, len(code) // 4)
        own = {t[0] for t in getattr(debug.elf, 'syms', ()) if t[1] == 2 and t[4]}
        back = {i for i, name in debug.calls(section, value, len(code) // 4) if name not in own and name in ('memcpy', 'memmove', 'memset', 'strcpy', 'strcat', 'strncpy')}
        self.walk = Walk(code, lambda at: True, jumps, self.world.span, calls, back)
        out = {v for l in self.walk.made.values() for x in l for v in ([] if x is None else self.world.holding(x, x + 1))}
        lost = any(x is None for l in self.walk.made.values() for x in l)
        self.walk = Walk(code, lambda at: lost or any(v in out for v in self.world.holding(at, at + 8)) or not self.world.holding(at, at + 8) and not self.world.free(at, at + 8), jumps, self.world.span, calls, back)
        self.count, self.parts, self.said, self.lent, self.strays = {}, {}, {}, None, ...
        for i in range(len(self.walk.ws)):
            self.parts[i] = self.around(i)
        self.past, self.vague = self.over()
        for (at, name) in debug.calls(section, value, len(self.walk.ws)):
            for n, _ in self.parts[at] or ():
                self.count.setdefault(n, {})
                self.count[n][name] = self.count[n].get(name, 0) + 1

    def addressed(self):
        if not self.aims or not self.aims.main:
            return None
        fns = [g for g in self.aims.reached if g == self.aims.main or g.name in self.f.inside]
        if not self.f.inside <= {g.name for g in fns} or any(nameless(self.aims.body(g), self.text) or strange(self.aims.body(g), self.world, self.text) for g in fns):
            return None
        if any(self.debug.position(self.section, self.value + 4 * i)[0] not in ('', self.path) for i in range(len(self.ws))):
            return None
        to = [callee(self.debug, self.section, self.value + 4 * i)[0] for i, w in enumerate(self.ws) if w >> 26 == 0b100101]
        names, self.lent_only = set(), all(l and not any('.' in n for n in l) for l in to)
        for g in fns:
            toks = self.aims.body(g)
            for k in range(len(toks)):
                if hit := taken(toks, k, self.world):
                    names.add(toks[hit[0]][1])
                    left, end, casts = about(toks, k, hit[1], self.world)
                    to = called(toks, left)
                    self.lent_only = self.lent_only and tokens_at(toks, left) in ('(', ',') and tokens_at(toks, end) in (')', ',') and (
                        not casts if EXACT.fullmatch(to) else bool(to) and not source.INLINE.match(to) and to not in self.f.inside and firmly(self.text, to))
        return names

    def heard(self, i):
        segs = self.parts[i]
        if not segs or not self.wide.whole:
            return None
        key = tuple(n for n, _ in segs)
        if key not in self.told:
            self.told[key], out, sizes, calls = None, [], {}, {}
            for n, seg in segs:
                toks = self.text.expand(seg)
                got = None if toks is None or nameless(toks, self.text) else settled(toks, self.sight.of_part(n), self.text)
                if got is None:
                    return None
                out.append((n, got[0]))
                for name, l in got[1].items():
                    sizes.setdefault(name, set()).update(l)
                for name, k in self.count.get(n, {}).items():
                    calls[name] = calls.get(name, 0) + k
            said = source.read(self.text, out, self.sight.of_part, calls)
            names = {t[1] for _, l in out for p, t in zip([('op', ''), *l], l) if t[0] == 'name' and p[1] not in ('.', '->')}
            self.told[key] = said, names | said.names, sizes, not any(l for _, l in out)
        return self.told[key]

    def clear(self, i, a, b, vs, store=False):
        if self.text is None:
            self.how.add(TOLD)
            return bool(vs) and all(v in vs or v.one and v.stays for v in self.f.vars)
        self.how.add(self.by)
        if self.sole or self.lent_only and not self.f.arrays:
            return True
        row = self.heard(i)
        if row is None or row[0].wild or any(x < b and a < y for x, y in row[0].bad):
            return False
        said, names, _, bare = row
        if bare:
            return self.f.plain or all(v.param for v in vs)
        mine = {v.name for v in vs if not self.double(i, v)}
        if vs and not mine & names:
            return False
        rest = said.names - mine
        return self.f.plain or not said.through and not rest & said.loose or self.named(i, store, self.sight) in mine

    def double(self, i, v):
        if self.f.plain or not any(x is not v and x.name == v.name and (x.place, x.size) != (v.place, v.size) for x in self.f.vars):
            return False
        views = [self.sight.of_part(n) for n, _ in self.parts[i]] if self.sight and self.sight.main else [None]
        return not all(w and [x.place for x in w.arrays.get(v.name, ())] == [v.place] and v.name not in w.mixed and not any(v.name in l for l in w.outer.values()) for w in views)

    def part(self, i, v, at, n):
        row = None if self.text is None or self.sole else self.heard(i)
        return row is not None and (at - v.place, n) in row[2].get(v.name, ())

    def over(self):
        if not self.text or not self.world.body or not self.world.whole:
            return [], True
        lo, hi = self.world.body
        said = [source.read(self.text, [(n, self.text.toks[a:b])], self.aims.of_part, {}) for n, (a, b) in enumerate(self.text.parts) if lo <= a and b <= hi]
        return [r for s in said for r in s.past], any(s.wild for s in said)

    def hears(self, n):
        if self.sole:
            return source.read(self.text, [(n, self.text.toks[slice(*self.text.parts[n])])], self.aims.of_part, self.count.get(n, {}))
        toks = self.text.expand(self.text.toks[slice(*self.text.parts[n])])
        got = None if toks is None or nameless(toks, self.text) else settled(toks, self.sight.of_part(n), self.text)
        return got and source.read(self.text, [(n, got[0])], self.sight.of_part, self.count.get(n, {}))

    def lands(self):
        out = {}
        for i, rows in self.walk.seen.items():
            if not self.parts[i] or len(self.parts[i]) != 1:
                continue
            spots = set()
            for r in rows:
                at = {None} if r is None or r[0] == 'far' else {r[2]} if r[0] == 'sp' else {x for s in sites(r[0]) for x in self.walk.made.get(s, {None})}
                spots |= {v.name for x in at for v in ([] if x is None else self.world.holding(x, x + 1) or self.behind(x, i))}
            out.setdefault(self.parts[i][0][0], []).append((frozenset(spots), self.named(i, self.stores(i), self.sight) in spots))
        return out

    def loosened(self):
        if not self.text or not self.aims or not self.aims.main or not self.world.body or not self.sight.main:
            return None
        fns = [g for g in self.aims.reached if g == self.aims.main or g.name in self.f.inside]
        if not self.f.inside <= {g.name for g in fns}:
            return None
        out, lands = [], self.lands()
        for g in fns:
            times = 1 if g == self.aims.main else self.f.times.get(g.name, 1)
            for n, (a, b) in enumerate(self.text.parts):
                if g.lo <= a and b <= g.hi and a < b:
                    said, here = self.hears(n), lands.get(n, [])
                    if said is None or said.wild:
                        return None
                    met, says = [lambda names, rows=rows: sum(bool(names & l) for l in rows) for rows in ([l for l, _ in here], said.every)]
                    out += [names for names in set(said.hits) if met(names) < times * says(names) or any(l and not told and not l & names for l, told in here)]
                    out += [None] * (said.through and not here)
        return out

    def steady(self, vs):
        if self.strays is ...:
            self.strays = self.loosened()
        names = {v.name for v in vs}
        return self.strays is not None and all(l is not None and l <= names for l in self.strays)

    def exact(self, i, a, b):
        said = self.hears(self.parts[i][0][0]) if self.parts[i] and len(self.parts[i]) == 1 and self.sight else None
        if said is None or said.wild:
            return False
        same = [j for j, rows in self.walk.seen.items() if self.parts[j] == self.parts[i] and any(r and r[0] == 'sp' and r[2] is not None and r[2] < b and a < r[2] + r[3] for r in rows)]
        return len(same) <= sum(x <= a and b <= y for x, y in said.exact)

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

    def quiet(self, v):
        if self.lent is None:
            self.lent, view = {None}, self.aims.main if self.aims else None
            if view and view in self.aims.reached and all(source.familiar(self.aims.body(f), self.world, self.text) for f in self.aims.reached):
                self.lent = {t for f in self.aims.reached for t in source.lent_out(self.aims.body(f))}
        return v.stays or None not in self.lent and v.own and v.name and v.name not in self.lent

    def shown(self, i, a, b, vs, said):
        if not vs:
            return True
        if any(n in self.text.heads for n, _ in self.parts[i]) and any(v.param for v in vs):
            return True
        if any(r and r[0] == 'sp' and r[2] is not None for r in self.walk.seen.get(i, ())):
            return any(x <= a and b <= y for x, y in said.exact)
        return any(v.name in said.marks for v in vs)

    def sure(self, i, a, b, vs, store=False):
        rest = [v for v in self.f.vars if v not in vs]
        if vs and not any(v.array for v in rest) and all(self.quiet(v) for v in rest):
            self.how |= {TOLD} if all(v.stays for v in rest) else {TOLD, self.by}
            return True
        self.how.add(self.by)
        said = self.read(i)
        if said is None or said.wild or any(x < b and a < y for x, y in [*said.bad, *self.past]):
            return False
        names = {v.name for v in vs if not self.twin(i, v)}
        rest = said.names - names
        if self.f.plain:
            return self.shown(i, a, b, vs, said)
        if not said.through and (not rest or not rest & said.loose and (said.names & names or not any(v.array for v in vs))):
            return True
        return self.named(i, store) in names

    def twin(self, i, v):
        if self.f.plain or not any(x.array and x.name == v.name and (x.place, x.size) != (v.place, v.size) for x in self.f.vars):
            return False
        views = [self.aims.of_part(n) for n, _ in self.parts[i]] if self.aims and self.aims.main else [None]
        return not all(w and [x.place for x in w.arrays.get(v.name, ())] == [v.place] and not any(v.name in l for l in w.outer.values()) for w in views)

    def named(self, i, store, sight=None):
        _, line, col = self.debug.position(self.section, self.value + 4 * i)
        n, sight = self.parts[i][0][0], sight or self.aims
        name = self.text.named_at(line, col, store, sight.of_part(n))
        if name is None and not store and (right := self.text.right(line, col)) is not None:
            said = source.read(self.text, [(n, right)], sight.of_part, {})
            name = min(said.names) if len(said.names) == 1 and not (said.wild or said.through or said.past) else None
        return name

    def stores(self, i):
        rows = self.walk.seen.get(i, {None})
        return None not in rows and not any(r[4] for r in rows)

    def fits(self, i, a, b, vs, store=False):
        return self.sure(i, a, b, vs, store) and self.clear(i, a, b, vs, store)

    def start(self, i, at, use):
        vs = self.world.holding(at, at + 1)
        near = [v for v in self.world.places if any(v.place < w.place + w.size and w.place < v.place + v.size for w in vs)]
        shared = len({(v.place, v.size) for v in near}) > 1
        if shared:
            i = i if self.f.plain else use
            said = self.read(i)
            self.how.add(self.by)
            more = None if self.text is None or self.sole else self.heard(i)
            vs = [v for v in near if said and v.name in said.names or more and v.name in more[0].names]
        if not vs or len({(v.place, v.size) for v in vs}) > 1 or not vs[0].place <= at < vs[0].place + vs[0].size:
            return None
        if not (self.fits(i, at, at + 1, vs, shared and self.stores(i)) or not self.f.plain and self.fits(use, at, at + 1, vs, self.stores(use))):
            return None
        return (vs[0].place, vs[0].size) if self.f.plain or self.alone(vs) or self.steady(vs) else None

    def alone(self, vs):
        return not any(self.wide.wide(v) and v not in vs for v in self.f.vars)

    def behind(self, base, i):
        said = self.read(i)
        if said is None or said.wild or said.through or said.past:
            return []
        name = min(said.names) if len(said.names) == 1 else self.named(i, self.stores(i))
        vs = [v for v in self.f.vars if v.array and v.name == name]
        return vs if len(vs) == 1 and name in said.loose and vs[0].place is not None and vs[0].place <= base <= vs[0].place + vs[0].size else []

    def walked(self, base, i):
        vs = self.behind(base, i)
        if not vs:
            return None
        self.how.add(self.by)
        return (vs[0].place, vs[0].size) if self.f.plain or self.alone(vs) or self.steady(vs) else None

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
        if i in first and vs and all(v.param for v in vs) and self.parts[i] and self.text and self.parts[i][0][0] in self.text.heads:
            return at, n
        if not vs and len(regs) == 2 and not self.world.free(at, at + n):
            two = [self.home(i, (form, base, at + k * n // 2, n // 2, load, (r,), vec, wide), saves) for k, r in enumerate(regs)]
            return None if None in two else (at, n)
        if not vs:
            return (at, n) if self.world.free(at, at + n) and self.fits(i, at, at + n, [], not load) and (self.f.plain or self.alone([]) or self.steady([])) else None
        if not load and any(v.one and v.size != n and not self.part(i, v, at, n) for v in vs) or not self.fits(i, at, at + n, vs, not load):
            return None
        if not (self.f.plain or self.alone(vs) or self.exact(i, at, at + n) or self.steady(vs)):
            return None
        v = min(vs, key=lambda v: v.size)
        return v.place, v.size

    def passed(self, i):
        names, spot = callee(self.debug, self.section, self.value + 4 * i)
        there = getattr(self.debug, 'frames', {}).get(spot)
        path, line, col = self.debug.position(self.section, self.value + 4 * i)
        if not self.text or not names or path != self.path or line < 1:
            return None, None
        toks = self.text.toks
        hit = [k for k, t in enumerate(toks[:-1]) if t[0] == 'name' and t[2] == line and t[1].removeprefix('__builtin_') in names and toks[k + 1][1] == '(']
        same = [k for k in hit if toks[k][3] == col] or hit * (len(hit) == 1 and not any(b[1] in names for _, l in self.text.macros.values() for b in l))
        end = source.close(toks, same[0] + 1) if same else None
        if end is None:
            return None, None
        if there and not there.flat:
            return [], None
        return [self.text.expand(a) for a in source.parts(toks[same[0] + 2:end])], self.aims.of_part(self.text.part[same[0]])

    def meant(self, toks, view, at):
        toks = aims.bare(toks, view) if toks else []
        taken = bool(toks) and toks[0][1] == '&'
        toks = toks[taken:]
        if not toks or toks[0][0] != 'name':
            return None
        name, lent = toks[0][1], view.outer.get(toks[0][1]) if len(toks) == 1 and not taken else None
        lent = lent if lent is not None and len(lent) == 1 else None
        vs = [v for v in self.f.vars if v.name == (min(lent) if lent else name)]
        if not vs or len({(v.place, v.size) for v in vs}) > 1 or vs[0].place is None or not vs[0].size or not vs[0].type:
            return None
        kind, off, area, j = vs[0].type, vs[0].place, (vs[0].place, vs[0].size), 1
        while j < len(toks) and toks[j][1] in ('[', '.'):
            if toks[j][1] == '[':
                end = source.close(toks, j)
                if end is None or kind[0] != 'array':
                    return None
                v = source.number(toks[j + 1:end], view)
                kind, off, j = kind[2], None if v is None or off is None else off + v * source.width(kind[2]), end + 1
                continue
            hit = kind[2].get(toks[j + 1][1]) if kind[0] == 'struct' and j + 1 < len(toks) else None
            if hit is None:
                return None
            kind, off, j = hit[1], None if off is None else off + hit[0], j + 2
            if kind[0] == 'array' and off is not None:
                area = off, source.width(kind)
        if not lent and not taken and kind[0] != 'array' or j < len(toks) and (toks[j][1] not in ('+', '-') or source.number(toks[j + 1:], view) is None):
            return None
        return area if area[0] <= at < area[0] + area[1] else None

    def handed(self, i, v, toks, view):
        if v in (None, FAR) or v[1] is None:
            return None
        if toks is not None:
            area = self.meant(toks, view, v[1])
            return area and (*area, frozenset([TOLD, self.by]))
        vs = self.world.holding(v[1], v[1] + 1)
        if len({(x.place, x.size) for x in vs}) == 1 and all(x in vs or x.one and x.stays for x in self.f.vars):
            return vs[0].place, vs[0].size, frozenset([TOLD])
        if v[0] == 'sp' or not any(x.array for x in vs):
            return None
        self.how, found = set(), set()
        for s in sites(v[0]):
            made = self.walk.made.get(s, {None})
            found.add(self.start(s, *made, i) if len(made) == 1 and None not in made else None)
        area = found.pop() if len(found) == 1 else None
        return (*area, frozenset(self.how | {TOLD})) if area and area[0] <= v[1] < area[0] + area[1] else None

    def lends(self):
        good = {}
        for i, regs in sorted(self.walk.given.items()) if not self.walk.lost else ():
            args, view = self.passed(i)
            out = {}
            for r, l in enumerate(regs if args is None else regs[:len(args)]):
                if l - {None, FAR}:
                    areas = {self.handed(i, v, None if args is None else args[r] or [], view) for v in l}
                    out[r] = areas.pop() if len(areas) == 1 else None
            if args is None or None not in out.values():
                good.update({(i, r): x for r, x in out.items() if x})
        return good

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
        return bool(stores) and all(self.fits(j, at, at + n, [], True) if self.debug.position(self.section, self.value + 4 * j)[1] else not self.vague for j in stores)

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
            if f and not f[4] and i in may and all(r < 8 and not may[i] >> r & 1 for r in f[3]):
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
        self.leans, self.blind = set(), False
        if self.walk.lost:
            return {}, [i for i, w in enumerate(self.walk.ws) if w >> 27 & 1 and not w >> 25 & 1]
        for i, rows in sorted(self.walk.seen.items()):
            self.how = set()
            l = {self.home(i, r, saves) for r in rows}
            if len(l) == 1 and None not in l:
                (at, n), = l
                good[i] = -at, n, max(self.how, default=TOLD)
                self.leans |= self.how
            elif not self.f.arrays and all(r is None or r[0] == 'far' for r in rows):
                self.blind = self.blind or None in rows
            elif any(r is None or r[0] != 'far' and not (r[0] == 'sp' and r[2] is not None and r[2] >= 0) for r in rows):
                odd.append(i)
        return good, odd


def callee(debug, section, at):
    elf = debug.elf
    r = elf.relocs.get(section, {}).get(at)
    if r:
        name, _, sec, value, *_ = elf.syms[r[1]]
        if r[0] != 283 or not sec:
            return ({name} if r[0] == 283 and name and not r[2] else set()), None
        spot = sec, value + r[2]
    else:
        spot = section, at + 4 * signed(int.from_bytes(elf.data(section, at, 4), 'little') & 0x3ffffff, 26)
    return {t[0] for t in elf.syms if t[1] == 2 and t[2:4] == spot}, spot


def busy(code, jumps):
    walk = Walk(code, lambda at: True, jumps, lambda at: None)
    if walk.lost:
        return steps(code)[0] != 0
    kept, slots, _ = Proof.saves(types.SimpleNamespace(walk=walk))

    def used(i, r):
        if r is None or r[0] != 'sp' or r[2] is not None and r[2] >= 0:
            return r is None and steps(code)[0] != 0
        return i not in kept and not (r[2] is not None and r[4] and r[7] and all(slots.get(r[2] + 8 * k) == {(x, r[6])} for k, x in enumerate(r[5])))
    return bool(walk.made) or any(used(i, r) for i, rows in walk.seen.items() for r in rows)


def tokens(debug, section, value, code):
    f = getattr(debug, 'frames', {}).get((section, value))
    if f is None or not f.vars:
        return []
    known = vars(debug).setdefault('edges', {})
    if (section, value) not in known:
        known[section, value] = edges(debug, section, value, code, f)
    return known[section, value][0]


def edges(debug, section, value, code, f):
    down, fp, _ = steps(code)
    out = set()
    for v in f.vars:
        if v.home and v.size:
            base = {CFA: 0, SP: down, FP: fp}[v.home[0]]
            if base is not None and base - v.home[1] > 0:
                out.add((base - v.home[1], v.size))
    head = [f'&{a}:{n}' for a, n in sorted(out)]
    if not down or not f.arrays and not busy(code, debug.elf.jumps.get((section, value), {})):
        lost = down is None and busy(code, debug.elf.jumps.get((section, value), {}))
        return head + ['&*'] * bool(f.arrays or lost), lost, lost
    proof = Proof(debug, section, value, code, f, down, fp)
    lent = proof.lends()
    said = [f'&@{i}:{r}:{-at}:{n}' + f':{max(how)}' * (max(how) != TOLD) for (i, r), (at, n, how) in lent.items()]
    leans, over = {k for _, _, how in lent.values() for k in how}, any(l - {None, FAR} for regs in proof.walk.given.values() for l in regs)
    if proof.sole and not f.arrays:
        debug.leans[section, value] = leans | {TOLD, proof.by}
        return head + said, False, over
    good, odd = proof.all()
    debug.leans[section, value] = proof.leans | leans
    return head + ['&*'] + said + [f'&={i}:{a}:{n}' + f':{by}' * (by != TOLD) for i, (a, n, by) in good.items()] + [f'&-:{i}' for i in odd], bool(odd), over or proof.blind


def unsure(debug, section, value):
    return getattr(debug, 'edges', {}).get((section, value), (0, False, False))[1]


def hands(debug, section, value):
    return getattr(debug, 'edges', {}).get((section, value), (0, False, False))[2]


def told(debug, section, value):
    leans = getattr(debug, 'leans', {}).get((section, value))
    if not leans:
        return ''
    says = {TOLD: 'by the debug information', READ: 'by the C text that the line table names', GIVEN: 'by the C text in the folder that --source-root names'}
    names = {TOLD: ['border:debug'], READ: ['border:source'], GIVEN: ['border:source', 'source:given']}
    return f'accesses to the own frame start from their variables {" and ".join(says[k] for k in sorted(leans))}; [assume {" ".join(dict.fromkeys(n for k in sorted(leans) for n in names[k]))}]'
