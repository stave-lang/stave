import struct
from itertools import groupby

LOADS = {
    0x38600800: ('b', 1, False), 0x78600800: ('h', 2, False), 0xb8600800: ('w', 4, False), 0xf8600800: ('x', 8, False),
    0x38a00800: ('b', 1, True), 0x38e00800: ('b', 1, True), 0x78a00800: ('h', 2, True), 0x78e00800: ('h', 2, True), 0xb8a00800: ('w', 4, True),
}
PREL32 = 261
HI, HS = 8, 2


def sext(v, bits):
    return v - (1 << bits) if v >> (bits - 1) & 1 else v


def extended(v, option, shift):
    bits = 8 << (option & 3)
    v &= (1 << bits) - 1
    return (sext(v, bits) if option & 4 else v) << shift


def shifted(v, kind, amount):
    v &= (1 << 64) - 1
    if kind == 0:
        return v << amount
    if kind == 1:
        return v >> amount
    return sext(v, 64) >> amount if kind == 2 else None


def ends(w):
    return w >> 26 == 0b000101 or w & 0xfe000000 == 0xd6000000


def flags(w):
    return (w & 0x3f000000 in (0x31000000, 0x2b000000) or w & 0x7f800000 == 0x72000000 or w & 0x7f000000 == 0x6a000000
            or w & 0x3fe00000 in (0x3a400000, 0x3a000000) or w & 0xff200c00 in (0x1e200000, 0x1e200400) and w & 0x3c00 in (0x2000, 0x400, 0x2400))


class Code:
    def __init__(self, code, start, targets, clobbers):
        self.words = [w for w, in struct.iter_unpack('<I', code)]
        self.start, self.size, self.targets, self.clobbers = start, len(code), {t // 4 for t in targets}, clobbers

    def define(self, p, r):
        for i in range(p - 1, -1, -1):
            w = self.words[i]
            if ends(w):
                return None
            if w >> 26 == 0b100101:
                if r < 19 or r == 30:
                    return None
                continue
            if w & 0xff000010 == 0x54000000 or w & 0x7c000000 == 0x34000000:
                continue
            if self.clobbers(w, r):
                return i
        return None

    def base(self, p, r):
        def at(i):
            w = self.words[i]
            return self.start + 4 * i + sext((w >> 5 & 0x7ffff) << 2 | w >> 29 & 3, 21) if w & 0x9f00001f == 0x10000000 | r else None
        i = self.define(p, r)
        if i is not None:
            return at(i)
        found = {at(i) for i in range(len(self.words))} - {None}
        return found.pop() if len(found) == 1 else None

    def table(self, p, r, adds):
        i = self.define(p, r)
        if i is not None:
            return adds.get(i, (None, None))[1]
        found = {key for rd, key in adds.values() if rd == r}
        if len(found) == 1:
            return found.pop()
        before = [i for i, (rd, _) in adds.items() if rd == r and i < p]
        return adds[max(before)][1] if before else None

    def load(self, p, r):
        i = self.define(p, r)
        if i is None:
            return None
        w = self.words[i]
        kind = LOADS.get(w & 0xffe00c00)
        return kind and (i, *kind, w >> 5 & 31, w >> 16 & 31)

    def guard(self, p, r):
        last = None
        for i in range(p - 1, -1, -1):
            w = self.words[i]
            if ends(w) or w >> 26 == 0b100101 or i + 1 in self.targets:
                return None
            if last is not None and flags(w):
                if w & 0x7f80001f == 0x7100001f and w >> 5 & 31 == r:
                    return (w >> 10 & 0xfff) + (last == HI)
                last = None
            if w & 0xff000010 == 0x54000000:
                last = w & 15 if w & 15 in (HI, HS) else None
            elif self.clobbers(w, r):
                return None
        return None


def pack(values):
    return ','.join(f'{v}x{n}' if n > 1 else str(v) for v, n in ((v, len(list(g))) for v, g in groupby(values)))


class Table:
    def __init__(self, key, kind, wide, count, raw, targets, rel, br):
        self.key, self.kind, self.wide, self.count, self.raw, self.targets, self.rel, self.br = key, kind, wide, count, raw, targets, rel, br

    @property
    def span(self):
        return self.key[1], self.key[1] + self.wide * self.count

    def slot(self, w, k, here):
        values = [t - here & (1 << 64) - 1 for t in self.targets] if self.rel else self.raw
        return f'%tablo:{w & 31}:{w >> 5 & 31}:{k}:{"r" if self.rel else self.kind}:{pack(values)}'


def edges(obj, section, groups):
    out = {at for s, at in (k for k in groups if len(k) == 2) if s == section} | {v for v, z, _, n in obj.sec_syms.get(section, ()) if not n.startswith('$')}
    for rows in (obj.relocs.values() if obj.kind == 1 else ()):
        for kind, sym, add in rows.values():
            _, _, s, value, _ = obj.syms[sym]
            if s == section and kind != PREL32:
                out.add(value + add)
    return out


def rows(obj, code, key, section, how):
    at_, sec = key[1], obj.sec[key[0]]
    low = sec[3] if obj.kind != 1 else 0
    kind, wide, signed, base, far, limit = how
    moved = obj.relocs.get(key[0], {}) if obj.kind == 1 else {}
    n = 0
    while (limit is None or n < limit) and n < 65535:
        at = at_ + n * wide
        if at + wide > low + sec[5] or n and at in how.edges:
            return
        raw = int.from_bytes(obj.data(key[0], at, wide), 'little')
        if base is None:
            r = moved.get(at)
            if r is not None:
                _, _, s, value, _ = obj.syms[r[1]]
                if r[0] != PREL32 or s != section:
                    return
                to = value + r[2] - n * wide
            elif obj.kind == 1:
                return
            else:
                to = at_ + sext(raw, 32)
        else:
            if any(at - 8 < o < at + wide for o in (moved if obj.kind == 1 else obj.dyn_relocs)):
                return
            step = far(sext(raw, 8 * wide) if signed else raw)
            if step is None:
                return
            to = base + sext(step & (1 << 64) - 1, 64)
        if to % 4 or not code.start <= to < code.start + code.size:
            return
        yield raw, to
        n += 1


class How(tuple):
    edges = frozenset()


def find(obj, words, start, section, groups, targets, clobbers):
    code = Code(words, start, targets, clobbers)
    adds = {u['i'] // 4: (u['w'] & 31, key) for key, uses in groups.items() for u in uses if u['kind'] == 'addlo'}
    out = {}
    for p, w in enumerate(code.words):
        if w & 0xfffffc1f != 0xd61f0000:
            continue
        i = code.define(p, w >> 5 & 31)
        if i is None:
            continue
        w = code.words[i]
        a, b = w >> 5 & 31, w >> 16 & 31
        if w & 0xffe00000 == 0x8b200000:
            option, amount = w >> 13 & 7, w >> 10 & 7
            pairs = [(a, b, lambda v: extended(v, option, amount), False)]
        elif w & 0xff200000 == 0x8b000000:
            way, amount = w >> 22 & 3, w >> 10 & 63
            pairs = [(a, b, lambda v: shifted(v, way, amount), not way and not amount)]
            if not way and not amount:
                pairs.append((b, a, lambda v: v, True))
        else:
            continue
        for other, entry, far, flat in pairs:
            got = code.load(i, entry)
            if not got:
                continue
            at, kind, wide, signed, rb, idx = got
            key = code.table(at, rb, adds)
            if key is None or len(key) != 2 or not 0 < key[0] < len(obj.sec) or not obj.is_fixed(key[0]) or any(u['kind'] not in ('page', 'addlo') for u in groups[key]) or key in out:
                continue
            base = code.base(i, other)
            if base is None and not (flat and kind == 'w' and signed and code.table(i, other, adds) == key):
                continue
            limit = code.guard(at, idx)
            how = How((kind, wide, signed, base, far, limit))
            how.edges = edges(obj, key[0], groups)
            found = list(rows(obj, code, key, section, how))
            if not found or limit is not None and len(found) < limit:
                continue
            out[key] = Table(key, kind, wide, len(found), [r for r, _ in found], [t for _, t in found], base is None, p)
            break
    return out


def room(tables, section, at, lo, hi):
    for t in tables.values():
        if t.key[0] == section:
            a, b = t.span
            if b <= at:
                lo = max(lo, b)
            elif a > at:
                hi = min(hi, a)
    return lo, hi
