import struct

GP, FP = 'x', 'd'


def sext(v, bits):
    return v - (1 << bits) if v >> (bits - 1) & 1 else v


def step(w):
    d, n, a, m = w & 31, w >> 5 & 31, w >> 10 & 31, w >> 16 & 31
    sf = 64 if w >> 31 else 32
    top, use, dfn = w >> 25 & 15, [], []

    def gp(r, bits=sf):
        if r != 31:
            use.append((GP, r, bits))

    def fp(*rs):
        use.extend((FP, r, 64) for r in rs)

    def to(r):
        if r != 31:
            dfn.append((GP, r))

    if top in (8, 9):
        op = w >> 23 & 7
        if op == 5:
            if w >> 29 & 3 == 3:
                gp(d)
        elif op == 6:
            bits = 32 if a < 32 else 64
            gp(n, bits)
            if w >> 29 & 3 == 1:
                gp(d)
        elif op == 7:
            gp(n)
            gp(m)
        elif op > 1:
            gp(n)
        to(d)
    elif top in (10, 11):
        if w >> 25 & 63 in (0x1a, 0x1b):
            gp(d)
        elif w >> 25 == 0x6b and w >> 21 & 15 < 2:
            gp(n, 64)
    elif top in (4, 6, 12, 14):
        size, v, kind = w >> 30, w >> 26 & 1, w >> 28 & 3
        if kind == 1:
            dfn.append((FP, d)) if v else to(d)
        elif kind == 2:
            gp(n, 64)
            for r in (d, a):
                if w >> 22 & 1:
                    dfn.append((FP, r)) if v else to(r)
                elif v:
                    fp(r)
                else:
                    gp(r, 64 if size == 2 else 32)
        elif kind == 3:
            gp(n, 64)
            if w >> 21 & 1 and w >> 10 & 3 == 2 and not w >> 24 & 1:
                gp(m, 64 if w >> 13 & 3 == 3 else 32)
            store = w >> 22 & 3 in ((0, 2) if v else (0,))
            if store and v:
                fp(d)
            elif store:
                gp(d, 64 if size == 3 else 32)
            elif v:
                dfn.append((FP, d))
            else:
                to(d)
        else:
            return None
    elif top in (5, 13):
        op = w >> 21 & 15
        if not w >> 28 & 1:
            gp(n)
            gp(m, sf if not (w >> 24 & 1 and w >> 21 & 1) or w >> 13 & 3 == 3 else 32)
        elif op >= 8:
            half = w >> 21 & 7 in (1, 5)
            gp(n, 32 if half else sf)
            gp(m, 32 if half else sf)
            gp(a)
        elif op == 2:
            gp(n)
            if not w >> 11 & 1:
                gp(m)
            return use, dfn
        else:
            gp(n)
            if not (op == 6 and w >> 30 & 1):
                gp(m)
        to(d)
    elif top in (7, 15):
        if w >> 24 & 31 == 0x1f:
            fp(n, m, a)
            dfn.append((FP, d))
        elif w >> 24 & 31 == 0x1e and not w >> 30 & 1:
            low, op = w >> 10 & 63, w >> 16 & 7
            if not w >> 21 & 1 or low == 0:
                if op in (2, 3) or op == 7 and low == 0 and w >> 21 & 1:
                    gp(n)
                    dfn.append((FP, d))
                else:
                    fp(n)
                    to(d)
            elif low & 31 == 16:
                fp(n)
                dfn.append((FP, d))
            elif low & 15 == 8:
                fp(n, *([] if w >> 3 & 1 else [m]))
            elif low & 7 == 4:
                dfn.append((FP, d))
            elif low & 3 == 1:
                fp(n, m)
            else:
                fp(n, m)
                dfn.append((FP, d))
        elif w & 0x9ff80400 == 0x0f000400:
            dfn.append((FP, d))
        else:
            return None
    else:
        return None
    return use, dfn


def follow(code, i, w, jumps):
    n = len(code) // 4
    if i in jumps:
        return jumps[i]
    if w >> 26 == 5:
        return [i + sext(w & 0x3ffffff, 26)]
    if w >> 24 == 0x54 or w >> 25 & 63 == 0x1a:
        return [i + 1, i + sext(w >> 5 & 0x7ffff, 19)]
    if w >> 25 & 63 == 0x1b:
        return [i + 1, i + sext(w >> 5 & 0x3fff, 14)]
    if w >> 25 == 0x6b and w >> 21 & 15 != 1 or w >> 24 == 0xd4:
        return []
    return [i + 1] if i + 1 < n else []


def entry_reads(code, calls, jumps={}):
    n, found = len(code) // 4, {}
    every = frozenset((k, r) for k in (GP, FP) for r in range(32))
    seen, work = {}, [(0, every)]
    while work:
        i, old = work.pop()
        if not 0 <= i < n or old <= seen.get(i, frozenset()):
            continue
        seen[i] = old = old | seen.get(i, frozenset())
        w, = struct.unpack_from('<I', code, 4 * i)
        if w & 0xfffffc1f == 0xd61f0000 and i not in jumps:
            return None
        if i in calls:
            use, dfn = calls[i], [(GP, 0), (FP, 0), (GP, 30)]
        else:
            both = step(w)
            if both is None:
                return None
            use, dfn = both
        for k, r, bits in use:
            if (k, r) in old:
                found[k, r] = max(bits, found.get((k, r), 0))
        for to in follow(code, i, w, jumps) if i not in calls else [] if w >> 26 == 0b000101 else [i + 1]:
            work.append((to, old - set(dfn)))
    return found
