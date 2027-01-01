import re, struct

import border

NAME, OPEN = 'aligned:atomic', 'aligned:offset'
SIZE = {'bool': 1, 'u8': 1, 'i8': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'f32': 4, 'u64': 8, 'i64': 8, 'f64': 8}
OUTLINE = re.compile(r'__aarch64_(cas|swp|ldadd|ldclr|ldeor|ldset)(1|2|4|8|16)_(?:relax|acq|rel|acq_rel|sync)')
BLOCKS = {'malloc', 'calloc', 'realloc', 'aligned_alloc', 'reallocarray'}
STRUCT, MEMBER, HELD, NAMED, TYPE, ALIGN = (0x13, 0x17), 0x0d, 0x0b, 0x03, 0x49, 0x88
ANY, FULL, STACK, GOT = (0, 0, None), 64, 4, 312


def cut(k, r, s=None):
    return k, r % (1 << k), s


def low(v, wide):
    k, r, s = v
    return v if wide else cut(FULL if k >= 32 else k, r % (1 << 32) if k >= 32 else r)


def meet(a, b):
    k = min(a[0], b[0])
    while (a[1] - b[1]) % (1 << k):
        k -= 1
    return cut(k, a[1], a[2] if a[2] == b[2] else None)


def twos(k, r):
    return k if r == 0 else (r & -r).bit_length() - 1


def times(a, b):
    k = min(a[0] + twos(*b[:2]), b[0] + twos(*a[:2]), FULL)
    return cut(k, a[1] * b[1])


def plus(a, b, sign=1):
    s = a[2] + sign * border.signed(b[1], FULL) if a[2] is not None and b[0] == FULL and b[2] is None else None
    return cut(min(a[0], b[0]), a[1] + sign * b[1], s)


def bitwise(a, b, op):
    k = 0
    while k < FULL:
        x, y = a[1] >> k & 1 if k < a[0] else None, b[1] >> k & 1 if k < b[0] else None
        if (x is None or y is None) and not (op == '&' and 0 in (x, y) or op == '|' and 1 in (x, y)):
            break
        k += 1
    return cut(k, {'&': a[1] & b[1], '|': a[1] | b[1], '^': a[1] ^ b[1]}[op])


def shifted(v, n):
    return cut(min(v[0] + n, FULL), v[1] << n)


def number(v):
    return cut(FULL, v)


def mask(w, wide):
    n, r, s = w >> 22 & 1, w >> 16 & 63, w >> 10 & 63
    top = (n << 6 | s ^ 63).bit_length() - 1
    size = 1 << top
    run, turn = (s & size - 1) + 1, r & size - 1
    one = (1 << run) - 1
    one = (one >> turn | one << size - turn) & (1 << size) - 1
    out = sum(one << k for k in range(0, 64, size))
    return out if wide else out & (1 << 32) - 1


def field(w, d, v, wide):
    size, r, s, how = 64 if wide else 32, w >> 16 & 63, w >> 10 & 63, w >> 29 & 3
    k, x, _ = v
    if s >= r:
        width, at, k, x = s - r + 1, 0, max(0, k - r), x >> r
    else:
        width, at = s + 1, size - r
    full = k >= width
    if how == 1:
        head = cut(min(d[0], at), d[1])
        if head[0] < at:
            return head
        if not full:
            return cut(at + k, head[1] | x % (1 << k) << at)
        keep = ~((1 << width) - 1 << at)
        return cut(max(d[0], at + width) if d[0] >= at + width else at + width, d[1] & keep | x % (1 << width) << at)
    x %= 1 << min(k, width)
    if full and how == 0 and x >> width - 1 & 1:
        return cut(FULL, x - (1 << width) << at)
    return cut(FULL if full else k + at, x << at)


def pointed(debug, t):
    if not isinstance(t, dict) or 'ptr' not in t:
        return None
    if isinstance(t.get('align'), int):
        return t['align']
    if isinstance(t['ptr'], dict):
        return 8
    return SIZE.get(t['ptr']) or grown(debug, t['ptr'].removeprefix('struct ').removeprefix('union ')) if isinstance(t['ptr'], str) else 1


def grown(debug, name):
    if not debug:
        return 1
    aligns = getattr(debug, 'aligns', None)
    if aligns is not None:
        return aligns.get(name, 1)
    dies = getattr(debug, 'dies', {})
    said = {most(debug, at) for at, d in dies.items() if d['tag'] in (*STRUCT, 0x16) and debug.get(d, NAMED) == name and (d['tag'] == 0x16 or d['kids'])}
    return min(said) if said else 1


def most(debug, at, deep=0):
    for _ in range(32):
        d = debug.dies.get(at)
        if d is None or deep > 8:
            return 1
        if isinstance(d.get(ALIGN), int):
            return d[ALIGN]
        if d['tag'] in (0x0f, 0x10, 0x42):
            return 8
        if d['tag'] == 0x24 or d['tag'] == 0x04:
            n = debug.get(d, HELD)
            return n if n in (1, 2, 4, 8, 16) else 1
        if d['tag'] in STRUCT:
            kids = [debug.dies[k] for k in d['kids'] if debug.dies[k]['tag'] == MEMBER]
            n = max((most(debug, k.get(TYPE), deep + 1) for k in kids), default=1)
            size = debug.get(d, HELD)
            return n if isinstance(size, int) and size % n == 0 and all(isinstance(k.get(0x38, 0), int) and k.get(0x38, 0) % most(debug, k.get(TYPE), deep + 1) == 0 for k in kids) else 1
        at = d.get(TYPE)
    return 1


def entry(debug, args):
    regs, x = {}, 0
    for t in args or []:
        if isinstance(t, dict) and 'ptr' in t:
            n = pointed(debug, t)
            regs[x] = cut((n & -n).bit_length() - 1, 0)
        elif t == 'f32' or t == 'f64':
            continue
        elif not isinstance(t, str) or t not in SIZE:
            return {}
        x += 1
    return {r: v for r, v in regs.items() if r < 8}


class Walk:
    def __init__(self, program, d, args):
        o = program.objects[d.path]
        self.elf, self.d, self.rel = o.elf, d, o.elf.relocs.get(d.section, {})
        code = o.elf.data(d.section, d.value, d.size)
        self.ws = [w for w, in struct.iter_unpack('<I', code[:len(code) // 4 * 4])]
        self.jumps, self.before, self.leak = getattr(o.elf, 'jumps', {}).get((d.section, d.value), {}), {}, False
        self.first = entry(getattr(o, 'debug', None), args)
        self.run()
        if self.leak:
            self.before = {}
            self.run()

    def run(self):
        todo = [(0, ({**self.first, 31: (STACK, 0, 0)}, {}))]
        while todo:
            i, st = todo.pop()
            while 0 <= i < len(self.ws):
                old = self.before.get(i)
                if old is not None:
                    new = tuple({k: v for k in a.keys() & b.keys() if (v := meet(a[k], b[k])) != ANY} for a, b in zip(old, st))
                    if new == old:
                        break
                    st = new
                self.before[i], st = st, (dict(st[0]), dict(st[1]))
                w, go = self.ws[i], border.goes(self.ws[i], i)
                if go is None:
                    self.step(i, w, *st)
                    i += 1
                    continue
                todo += [(t, st) for t in (*go[0], *self.jumps.get(i, ()))]
                if not go[1]:
                    break
                i += 1

    def symbol(self, i):
        kind, sym, add = self.rel[self.d.value + 4 * i]
        _, _, section, value, _ = self.elf.syms[sym]
        if section == 0xfff2:
            return cut(max(0, value.bit_length() - 1), add)
        if not 0 < section < 0xff00:
            return ANY
        n = max(1, self.elf.sec[section][8])
        return cut(min(12, (n & -n).bit_length() - 1), value + add)

    def called(self, i):
        at = self.d.value + 4 * i
        if at in self.rel:
            return self.elf.syms[self.rel[at][1]][0]
        return ''

    def step(self, i, w, regs, cells):
        rd, rn, rm, ra, wide = w & 31, w >> 5 & 31, w >> 16 & 31, w >> 10 & 31, bool(w >> 31)

        def get(r, sp=False):
            return regs.get(r, ANY) if sp or r != 31 else number(0)

        def put(v, sp=False):
            if rd != 31 or sp:
                regs[rd] = low(v, wide)
        if w >> 26 == 0b100101 or w >> 25 == 0b1101011:
            self.leak = self.leak or any(regs.get(r, ANY)[2] is not None for r in range(8))
            for r in (*range(19), 30):
                regs.pop(r, None)
            if self.leak:
                cells.clear()
            if self.called(i) in BLOCKS:
                regs[0] = cut(4, 0)
            return
        kind = self.rel.get(self.d.value + 4 * i)
        if w & 0x1f000000 == 0x10000000:
            put(cut(12, 0) if w >> 31 and kind else self.symbol(i) if kind else ANY)
        elif kind and w & 0x7fc00000 == 0x11000000:
            put(self.symbol(i))
        elif kind and not w >> 27 & 1:
            put(ANY)
        elif w & 0x1f800000 == 0x11000000:
            k = (w >> 10 & 0xfff) << (12 if w >> 22 & 1 else 0)
            put(plus(get(rn, True), number(k), -1 if w >> 30 & 1 else 1), not w >> 29 & 1)
        elif w & 0x1f800000 == 0x12000000:
            put(bitwise(get(rn), number(mask(w, wide)), '&|^&'[w >> 29 & 3]), w >> 29 & 3 != 3)
        elif w & 0x1f800000 == 0x12800000:
            at, k = 16 * (w >> 21 & 3), w >> 5 & 0xffff
            put(number(k << at) if w >> 29 & 3 == 2 else number(~(k << at)) if w >> 29 & 3 == 0 else cut(FULL if get(rd)[0] == FULL else min(get(rd)[0], at), get(rd)[1] & ~(0xffff << at) | k << at))
        elif w & 0x1f800000 == 0x13000000:
            put(field(w, get(rd), get(rn), wide))
        elif w & 0x1f200000 in (0x0a000000, 0x0a200000):
            v = get(rm) if w >> 22 & 3 == 0 and not ra else shifted(get(rm), ra) if w >> 22 & 3 == 0 else ANY
            v = cut(v[0], ~v[1]) if w >> 21 & 1 else v
            put(get(rm) if w & 0xffe0ffe0 == 0xaa0003e0 else bitwise(get(rn), v, '&|^&'[w >> 29 & 3]))
        elif w & 0x1f200000 == 0x0b000000:
            v = shifted(get(rm), ra) if w >> 22 & 3 == 0 else ANY
            put(plus(get(rn), v, -1 if w >> 30 & 1 else 1))
        elif w & 0x1fe00000 == 0x0b200000:
            v, how, at = get(rm), w >> 13 & 7, w >> 10 & 7
            v = v if how & 3 == 3 else cut(min(v[0], 8 << (how & 3)), v[1])
            put(plus(get(rn, True), shifted(v, at), -1 if w >> 30 & 1 else 1), not w >> 29 & 1)
        elif w & 0x1f000000 == 0x1b000000 and w >> 21 & 7 in (0, 1, 5):
            a, b = get(rn), get(rm)
            if w >> 21 & 7:
                a, b = (cut(min(v[0], 32), v[1]) for v in (a, b))
            put(plus(get(ra), times(a, b), -1 if w >> 15 & 1 else 1))
        elif w & 0x1fe00000 == 0x1a800000:
            b = get(rm)
            b = cut(b[0], ~b[1]) if w >> 30 & 1 else b
            put(meet(get(rn), plus(b, number(1)) if w >> 10 & 1 else b))
        elif w >> 27 & 1 and not w >> 25 & 1:
            self.memory(i, w, regs, cells, rn)
        else:
            for r in range(31):
                if border.writes(w) >> r & 1:
                    regs.pop(r, None)

    def memory(self, i, w, regs, cells, rn):
        f, base = border.fixed(w), regs.get(rn, ANY)
        if self.rel.get(self.d.value + 4 * i, (0,))[0] == GOT and f and f[4] and w & 31 != 31:
            regs[w & 31] = self.symbol(i)
            return
        if f is None:
            if border.writes(w):
                for r in range(31):
                    if border.writes(w) >> r & 1 and r != rn:
                        regs.pop(r, None)
                if w & 0xbe800000 == 0x0c800000:
                    regs.pop(rn, None)
            self.wipe(cells, base, None, 1)
            return
        _, off, n, rts, load, vec, wide, step = f
        size = n // len(rts)
        at = None if base[2] is None else base[2] + off
        if load and not vec:
            got = [ANY if at is None else cells.get((at + size * k, size), ANY) for k in range(len(rts))]
            signs = w >> 22 & 3 > 1 and w & 0x3a000000 != 0x28000000 or w & 0x7fc00000 == 0x69400000
            for r, v in zip(rts, got):
                if r != 31:
                    regs[r] = cut(min(v[0], 8 * size), v[1]) if signs or size < 4 else v
        elif not load:
            self.wipe(cells, base, at, n)
            for k, r in enumerate(rts if not vec else ()):
                v = regs.get(r, ANY) if r != 31 else number(0)
                self.leak = self.leak or v[2] is not None
                if at is not None:
                    cells[at + size * k, size] = low(v, size == 8)
        if step:
            regs[rn] = plus(base, number(step))

    def wipe(self, cells, base, at, n):
        if at is None and (self.leak or base[2] is not None):
            cells.clear()
        elif at is not None:
            for a, k in [c for c in cells if c[0] < at + n and at < c[0] + c[1]]:
                del cells[a, k]

    def shown(self, i, r, n, off=0):
        st = self.before.get(i)
        if st is None:
            return False
        k, v, _ = plus(st[0].get(r, ANY), number(off))
        return k >= twos(FULL, n) and v % n == 0


def sites(walk):
    for i, w in enumerate(walk.ws):
        if w & 0x3f000000 == 0x08000000:
            pair = w >> 21 & 1 and not w >> 23 & 1
            yield i, w >> 5 & 31, 16 if pair and not w >> 31 else (1 << (w >> 30)) << pair, 0
        elif w & 0x3b200c00 == 0x38200000:
            yield i, w >> 5 & 31, 1 << (w >> 30), 0
        elif w & 0x3f200c00 == 0x19000000:
            yield i, w >> 5 & 31, 1 << (w >> 30), border.signed(w >> 12 & 0x1ff, 9)
        elif w >> 26 & 31 == 5 and (m := OUTLINE.fullmatch(walk.called(i))):
            yield i, 2 if m[1] == 'cas' else 1, int(m[2]), 0


def callees(program, d, at):
    elf, out = program.objects[d.path].elf, {}
    rel, code = elf.relocs.get(d.section, {}), elf.data(d.section, d.value, d.size)
    for i, (w,) in enumerate(struct.iter_unpack('<I', code[:len(code) // 4 * 4])):
        pc = d.value + 4 * i
        if w >> 26 & 31 != 5:
            continue
        name, _, section, value, _ = elf.syms[rel[pc][1]] if pc in rel else ('', 0, d.section, pc + 4 * border.signed(w & 0x3ffffff, 26), 0)
        c = at.get((d.path, section, value + (rel[pc][2] if pc in rel else 0))) if section else at.get(name)
        if c:
            out.setdefault(c, []).append(i)
    return out


def odd(program, d, args, calls):
    walk = Walk(program, d, args)
    for i, r, n, off in sites(walk):
        if not walk.shown(i, r, n, off):
            return f'+0x{4 * i:x}'
    for c, said, at in calls:
        need = entry(getattr(program.objects[c.path], 'debug', None), said)
        if not at or said is None or not need and any(isinstance(t, dict) for t in said):
            return f'the call of {c.name}'
        for i in at:
            for r, v in need.items():
                if not walk.shown(i, r, 1 << v[0]):
                    return f'+0x{4 * i:x}'
    return ''


def open_(program, whole, under, names, signature):
    bears = {n for n, l in names.items() if NAME in l and n in whole}
    bears |= {n for n in names if n in whole and bears & set(under(n))}
    at = {}
    for n in bears:
        at.setdefault(whole[n].name, whole[n])
        at[whole[n].path, whole[n].section, whole[n].value] = whole[n]
    return {n for n in bears if odd(program, whole[n], signature(program, whole[n]), [(c, signature(program, c), l) for c, l in callees(program, whole[n], at).items()])}
