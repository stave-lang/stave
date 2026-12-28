import sys

M64 = (1 << 64) - 1
LOW, CODE, DATA, STACK = 0x20000000, 0x510000000, 0x510010000, 0x510020000
NAMES = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
         "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]


class Rng:
    def __init__(self, seed):
        self.s = seed & M64

    def next(self):
        self.s = (self.s + 0x9E3779B97F4A7C15) & M64
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
        return z ^ (z >> 31)

    def below(self, n):
        return self.next() % n

    def pick(self, xs):
        return xs[self.below(len(xs))]

    def chance(self, percent):
        return self.below(100) < percent


def edges(w):
    top = 1 << (w - 1)
    return [0, 1, (1 << w) - 1, top - 1, top]


def signed(v, w):
    v &= (1 << w) - 1
    return v - (1 << w) if v >> (w - 1) else v


class Reg:
    def __init__(self, n, high=False):
        self.n, self.high = n, high


class Mem:
    def __init__(self, base=None, index=None, scale=1, disp=0, dsize=0, rip=False):
        self.base, self.index, self.scale = base, index, scale
        self.disp, self.dsize, self.rip = disp, dsize, rip


class Case:
    def __init__(self, rng, name, group):
        self.rng, self.name, self.group = rng, name, group
        self.gpr, self.xmm, self.mem = {}, {}, {}
        self.windows = []
        self.rip = CODE + 0x200 + rng.below(0xC00)
        self.flags = rng.below(64)
        self.code = b""
        self.undef = ""
        self.locked = set()
        self.fs = None

    def value(self, w):
        r = self.rng
        k = r.below(100)
        if k < 35:
            return r.pick(edges(w))
        if k < 45:
            return r.below(20)
        if k < 60:
            return ((1 << r.below(w)) + r.below(3) - 1) & ((1 << w) - 1)
        if k < 65:
            return r.pick(edges(r.pick([8, 16, 32]))) & ((1 << w) - 1)
        return r.next() & ((1 << w) - 1)

    def full(self, reg):
        return self.gpr.get(reg, (0x0123456789ABCDEF * (2 * reg + 1)) & M64)

    def set(self, reg, w, v):
        high = w == 8 and reg.high
        n = reg.n - 4 if high else reg.n
        if n in self.locked:
            return
        if n not in self.gpr:
            self.gpr[n] = self.rng.next()
        mask = 0xFF00 if high else (1 << w) - 1
        self.gpr[n] = self.gpr[n] & ~mask & M64 | (v << 8 if high else v)

    def get(self, reg, w):
        if w == 8 and reg.high:
            return self.full(reg.n - 4) >> 8 & 0xFF
        return self.full(reg.n) & ((1 << w) - 1)

    def store(self, addr, w, v):
        for i in range(w // 8):
            a = (addr + i) & M64
            if any(p <= a < p + 4096 for p in (LOW, DATA, STACK)):
                self.mem[a] = v >> (8 * i) & 0xFF

    def load(self, addr, w):
        v = 0
        for i in range(w // 8):
            a = (addr + i) & M64
            d = ((a & 0xFFF) * 0x9D + 0x35 + (a >> 16)) & 0xFF
            v |= self.mem.get(a, d) << (8 * i)
        return v

    def window(self, addr, n):
        lo, hi = addr - 16, addr + n + 16
        for p in (LOW, DATA, STACK):
            if lo < p + 4096 and hi > p:
                a, b = max(lo, p), min(hi, p + 4096)
                self.windows.append((a, b - a))

    def line(self):
        out = [self.name, self.code.hex(), "g=" + self.group, "rip=%x" % self.rip,
               "f=" + "".join(str(self.flags >> i & 1) for i in range(6))]
        if self.undef:
            out.append("u=" + self.undef)
        if self.fs is not None:
            out.append("fs=%x" % self.fs)
        for n in sorted(self.gpr):
            out.append("%s=%x" % (NAMES[n], self.gpr[n] & M64))
        for n in sorted(self.xmm):
            out.append("x%d=%032x" % (n, self.xmm[n]))
        addrs = sorted(self.mem)
        i = 0
        while i < len(addrs):
            j = i
            while j + 1 < len(addrs) and addrs[j + 1] == addrs[j] + 1:
                j += 1
            out.append("m=%x:%s" % (addrs[i], bytes(self.mem[a] for a in addrs[i:j + 1]).hex()))
            i = j + 1
        for a, n in self.windows:
            out.append("w=%x:%d" % (a, n))
        return " ".join(out)


def le(v, n):
    return (v & ((1 << (8 * n)) - 1)).to_bytes(n, "little")


def modrm(c, field, rm, prefix_len, imm_len):
    f = (field & 7) << 3
    if isinstance(rm, Reg):
        return bytes([0xC0 | f | (rm.n & 7)])
    if rm.rip:
        end = c.rip + prefix_len + 5 + imm_len
        rm.disp = signed(rm.target - end, 64)
        return bytes([f | 5]) + le(rm.disp, 4)
    mod = {0: 0, 1: 0x40, 4: 0x80}[rm.dsize]
    if rm.base is None:
        idx = 4 if rm.index is None else rm.index & 7
        ss = {1: 0, 2: 1, 4: 2, 8: 3}[rm.scale]
        return bytes([f | 4, ss << 6 | idx << 3 | 5]) + le(rm.disp, 4)
    d = le(rm.disp, rm.dsize) if rm.dsize else b""
    if rm.index is None and rm.base & 7 != 4 and not getattr(rm, "force_sib", False):
        return bytes([mod | f | (rm.base & 7)]) + d
    idx = 4 if rm.index is None else rm.index & 7
    ss = {1: 0, 2: 1, 4: 2, 8: 3}[rm.scale]
    return bytes([mod | f | 4, ss << 6 | idx << 3 | (rm.base & 7)]) + d


def rex_bits(reg, rm):
    r = (reg.n >> 3 if isinstance(reg, Reg) else 0) << 2
    if isinstance(rm, Reg):
        return r | rm.n >> 3
    x = (rm.index or 0) >> 3 if rm is not None else 0
    b = (rm.base or 0) >> 3 if rm is not None else 0
    return r | x << 1 | b


def encode(c, opcode, reg, rm, w=32, imm=b"", pre=b"", rexw=None, bytes_regs=(), p66=None):
    field = reg.n if isinstance(reg, Reg) else reg
    rex = rex_bits(reg, rm)
    if rexw if rexw is not None else w == 64:
        rex |= 8
    need = any(not b.high and b.n in (4, 5, 6, 7) for b in bytes_regs)
    ban = any(b.high for b in bytes_regs)
    if ban and (rex or need):
        return False
    prefix = (b"\x66" if (w == 16 if p66 is None else p66) else b"") + pre
    if rex or need or (not ban and c.rng.chance(6)):
        prefix += bytes([0x40 | rex])
    prefix += opcode
    c.code = prefix + modrm(c, field, rm, len(prefix), len(imm)) + imm
    return True


def vex(c, pp, mm, opcode, reg, vvvv, rm, w, imm=b""):
    r = 0 if reg.n >> 3 else 0x80
    x = 0 if not isinstance(rm, Reg) and (rm.index or 0) >> 3 else 0x40
    b = 0 if (rm.n if isinstance(rm, Reg) else rm.base or 0) >> 3 else 0x20
    prefix = bytes([0xC4, r | x | b | mm,
                    (0x80 if w == 64 else 0) | (~vvvv & 15) << 3 | pp]) + opcode
    c.code = prefix + modrm(c, reg.n, rm, len(prefix), len(imm)) + imm


def pick_reg(c, w, avoid=()):
    while True:
        n = c.rng.below(16)
        if n in avoid:
            continue
        if w == 8 and 4 <= n < 8 and c.rng.chance(50):
            return Reg(n, True)
        return Reg(n)


def pick_target(c, size, align=1):
    r = c.rng
    k = r.below(100)
    if k < 8:
        return DATA + 4096 - size
    if k < 11 and size > 1:
        return DATA + 4096 - 1 - r.below(size - 1)
    if k < 13:
        return DATA + 0x5000 + r.below(64)
    if k < 14:
        return 0x8000000000000000 + r.below(1 << 40)
    if k < 16:
        return DATA
    page = DATA if r.chance(80) else STACK
    t = page + 32 + r.below(4096 - 64 - size)
    return t - t % align


def pick_mem(c, size, avoid=(), align=1, target=None):
    r = c.rng
    k = r.below(100)
    given = target is not None
    t = target if given else pick_target(c, size, align)
    if k < 10 and t >> 32 == DATA >> 32:
        m = Mem(rip=True)
        m.target = t
        return m, t
    if k < 16 and not given:
        t = LOW + 32 + r.below(4000)
        t -= t % align
        return Mem(disp=t, dsize=4), t
    dsize = r.pick([0, 1, 1, 4])
    disp = 0
    if dsize == 1:
        disp = signed(r.pick([0, 1, 0x7F, 0x80, 0xFF, 0x10, 0xF8, r.below(256)]), 8)
    elif dsize == 4:
        disp = signed(r.pick([0, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, r.next() & 0xFFFFFFFF, 0x200]), 32)
    if 16 <= k < 26:
        index = r.pick([i for i in range(16) if i != 4 and i not in avoid])
        scale = r.pick([1, 2, 4, 8])
        disp = signed(r.next() & 0xFFFFFFFF, 32)
        disp += (t - disp) % scale
        if disp >= 1 << 31:
            disp -= scale
        c.gpr[index] = ((t - disp) // scale + r.below(scale) * ((1 << 64) // scale)) & M64
        c.locked.add(index)
        return Mem(index=index, scale=scale, disp=disp, dsize=4), t
    base = r.pick([i for i in range(16) if i not in avoid])
    if base & 7 == 5 and dsize == 0:
        dsize = 1
    if k < 60:
        c.gpr[base] = (t - disp) & M64
        c.locked.add(base)
        m = Mem(base=base, disp=disp, dsize=dsize)
        m.force_sib = r.chance(5)
        return m, t
    index = r.pick([i for i in range(16) if i != 4 and i not in avoid])
    scale = r.pick([1, 2, 4, 8])
    if index == base:
        if scale == 1:
            if (t - disp) & 1:
                scale = 2
            else:
                c.gpr[base] = ((t - disp) & M64) // 2 + (r.below(2) << 63)
        if scale != 1:
            c.gpr[base] = (t - disp) * pow(1 + scale, -1, 1 << 64) & M64
    else:
        c.gpr[index] = r.pick([r.next(), r.below(64), -r.below(64) & M64])
        c.gpr[base] = (t - disp - c.gpr[index] * scale) & M64
    c.locked.update((base, index))
    return Mem(base=base, index=index, scale=scale, disp=disp, dsize=dsize), t


def pick_rm(c, w, mem, avoid=(), align=1):
    if mem:
        m, t = pick_mem(c, w // 8, avoid, align)
        c.window(t, w // 8)
        return m, t
    return pick_reg(c, w, avoid), None


def put(c, rm, t, w, v):
    if isinstance(rm, Reg):
        c.set(rm, w, v)
    else:
        c.store(t, w, v)


def read(c, rm, t, w):
    return c.get(rm, w) if isinstance(rm, Reg) else c.load(t, w)


def byte_regs(w, *regs):
    return [r for r in regs if w == 8 and isinstance(r, Reg)]


def count_undef(name, w, n):
    n &= 63 if w == 64 else 31
    if n == 0:
        return ""
    if name in ("rol", "ror"):
        return "" if n == 1 else "o"
    if name in ("shld", "shrd"):
        return "cpazsoR" if n > w else "a" if n == 1 else "ao"
    u = "a" if n == 1 else "ao"
    return "c" + u if name in ("shl", "shr") and n >= w else u


class Gen:
    def __init__(self, seed, scale):
        self.rng, self.scale, self.cases = Rng(seed), scale, []

    def many(self, name, n, build, group="1"):
        done = k = 0
        want = max(1, n * self.scale // 100)
        while done < want:
            c = Case(self.rng, name, group)
            k += 1
            if k > 50 * want + 1000:
                raise RuntimeError(name)
            if build(c, done) is False:
                continue
            self.cases.append(c)
            done += 1

    def pair(self, c, k, w):
        e = edges(w)
        if k < 25:
            return e[k % 5], e[k // 5]
        if k < 32:
            v = c.value(w)
            return v, v
        return c.value(w), c.value(w)

    def binary(self, name, base, group="1", undef=""):
        for w in (8, 16, 32, 64):
            low = 0 if w == 8 else 1
            for mem in (0, 1):
                for d in (0, 2):
                    if name == "test" and d:
                        continue
                    if name == "xchg" and d:
                        continue

                    def build(c, k, w=w, mem=mem, d=d, low=low):
                        rm, t = pick_rm(c, w, mem)
                        reg = pick_reg(c, w)
                        a, b = self.pair(c, k, w)
                        c.set(reg, w, b)
                        put(c, rm, t, w, a)
                        c.undef = undef
                        return encode(c, bytes([base + d + low]), reg, rm, w,
                                      bytes_regs=byte_regs(w, reg, rm))
                    self.many("%s.%d.%s%s" % (name, w, "rm"[mem] + "r", ".load" if d else ""),
                              90, build, group)

    def imm_forms(self, name, w, op, field, imm, group="1", undef="", n=60, mems=(0, 1), rexw=None):
        for mem in mems:
            def build(c, k, mem=mem):
                rm, t = pick_rm(c, w, mem)
                a, b = self.pair(c, k, imm * 8)
                v = self.pair(c, k, w)[0]
                put(c, rm, t, w, v)
                c.undef = undef
                return encode(c, op, field, rm, w, le(b, imm), bytes_regs=byte_regs(w, rm))
            self.many("%s.%d.%si%d" % (name, w, "rm"[mem], imm * 8), n, build, group)

    def acc_imm(self, name, w, op, imm, group="1", undef=""):
        def build(c, k):
            a, b = self.pair(c, k, imm * 8)
            c.set(Reg(0), w, self.pair(c, k, w)[0])
            c.undef = undef
            c.code = (b"\x66" if w == 16 else b"\x48" if w == 64 else b"") + bytes([op]) + le(b, imm)
        self.many("%s.%d.ai%d" % (name, w, imm * 8), 40, build, group)

    def alu(self):
        for i, name in enumerate(["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"]):
            g = "2" if name in ("adc", "sbb") else "1"
            u = "a" if name in ("or", "and", "xor") else ""
            self.binary(name, 8 * i, g, u)
            for w in (8, 16, 32, 64):
                n = min(w // 8, 4)
                self.imm_forms(name, w, b"\x80" if w == 8 else b"\x81", i, n, g, u)
                if w > 8:
                    self.imm_forms(name, w, b"\x83", i, 1, g, u)
                self.acc_imm(name, w, 8 * i + (4 if w == 8 else 5), n, g, u)
        self.binary("test", 0x84, undef="a")
        self.binary("xchg", 0x86, "2")
        for w in (8, 16, 32, 64):
            n = min(w // 8, 4)
            self.imm_forms("test", w, b"\xf6" if w == 8 else b"\xf7", 0, n, undef="a")
            self.acc_imm("test", w, 0xA8 if w == 8 else 0xA9, n, undef="a")
        for name, op, field, g in (("not", 0xF6, 2, "1"), ("neg", 0xF6, 3, "1"),
                                   ("inc", 0xFE, 0, "2"), ("dec", 0xFE, 1, "2")):
            for w in (8, 16, 32, 64):
                for mem in (0, 1):
                    def build(c, k, w=w, mem=mem, op=op, field=field):
                        rm, t = pick_rm(c, w, mem)
                        put(c, rm, t, w, self.pair(c, k, w)[0])
                        return encode(c, bytes([op + (w > 8)]), field, rm, w,
                                      bytes_regs=byte_regs(w, rm))
                    self.many("%s.%d.%s" % (name, w, "rm"[mem]), 50, build, g)
        for w, r in ((16, 0x66), (32, 0), (64, 0x48)):
            def build(c, k, w=w, r=r):
                n = 1 + c.rng.below(15 if w == 64 else 7)
                c.set(Reg(0), w, c.value(w))
                c.set(Reg(n), w, c.value(w))
                rex = (8 if w == 64 else 0) | n >> 3
                c.code = (b"\x66" if w == 16 else b"") + (bytes([0x40 | rex]) if rex else b"") + bytes([0x90 | n & 7])
            self.many("xchg.%d.a" % w, 20, build, "2")

    def moves(self):
        for w in (8, 16, 32, 64):
            low = 0 if w == 8 else 1
            for mem in (0, 1):
                for d in (0, 2):
                    def build(c, k, w=w, mem=mem, d=d, low=low):
                        rm, t = pick_rm(c, w, mem)
                        reg = pick_reg(c, w)
                        c.set(reg, w, c.value(w))
                        put(c, rm, t, w, c.value(w))
                        return encode(c, bytes([0x88 + d + low]), reg, rm, w,
                                      bytes_regs=byte_regs(w, reg, rm))
                    self.many("mov.%d.%s%s" % (w, "rm"[mem] + "r", ".load" if d else ""), 90, build)
            self.imm_forms("mov", w, b"\xc6" if w == 8 else b"\xc7", 0, min(w // 8, 4))

            def build(c, k, w=w):
                reg = pick_reg(c, w)
                c.set(reg, w, c.value(w))
                rex = (8 if w == 64 else 0) | reg.n >> 3
                need = w == 8 and 4 <= reg.n < 8 and not reg.high
                if reg.high and rex:
                    return False
                c.code = ((b"\x66" if w == 16 else b"") + (bytes([0x40 | rex]) if rex or need else b"")
                          + bytes([(0xB0 if w == 8 else 0xB8) | reg.n & 7]) + le(c.value(w), w // 8))
            self.many("mov.%d.oi" % w, 50, build)
        for name, op, src, ws in (("movzx", 0xB6, 8, (16, 32, 64)), ("movzx", 0xB7, 16, (32, 64)),
                                  ("movsx", 0xBE, 8, (16, 32, 64)), ("movsx", 0xBF, 16, (32, 64)),
                                  ("movsxd", 0x63, 32, (64,)), ("movsxd", 0x63, 32, (32,))):
            for w in ws:
                for mem in (0, 1):
                    def build(c, k, w=w, mem=mem, op=op, src=src, name=name):
                        rm, t = pick_rm(c, src, mem)
                        reg = pick_reg(c, 64)
                        c.set(reg, 64, c.rng.next())
                        put(c, rm, t, src, self.pair(c, k, src)[0])
                        return encode(c, bytes([op]) if op == 0x63 else bytes([0x0F, op]), reg, rm, w,
                                      bytes_regs=byte_regs(src, rm))
                    self.many("%s.%d.%d.%s" % (name, w, src, "rm"[mem]), 60, build,
                              "x" if name == "movsxd" and w == 32 else "1")
        for w in (16, 32, 64):
            def build(c, k, w=w):
                m, t = pick_mem(c, 1, target=c.value(64) if c.rng.chance(60) else None)
                reg = pick_reg(c, 64)
                if not isinstance(m, Mem):
                    return False
                c.set(reg, 64, c.rng.next())
                return encode(c, b"\x8d", reg, m, w)
            self.many("lea.%d.m" % w, 120, build, "x" if w == 16 else "1")

    def cond(self):
        ccs = ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"]
        for i, cc in enumerate(ccs):
            for mem in (0, 1):
                def build(c, k, i=i, mem=mem):
                    rm, t = pick_rm(c, 8, mem)
                    put(c, rm, t, 8, c.rng.below(256))
                    c.flags = k if k < 64 else c.rng.below(64)
                    return encode(c, bytes([0x0F, 0x90 + i]), 0, rm, 8, bytes_regs=byte_regs(8, rm))
                self.many("set%s.8.%s" % (cc, "rm"[mem]), 64, build)
            for w in (16, 32, 64):
                for mem in (0, 1):
                    def build(c, k, i=i, mem=mem, w=w):
                        rm, t = pick_rm(c, w, mem)
                        reg = pick_reg(c, 64)
                        c.set(reg, 64, c.rng.next())
                        put(c, rm, t, w, c.value(w))
                        c.flags = k if k < 64 else c.rng.below(64)
                        return encode(c, bytes([0x0F, 0x40 + i]), reg, rm, w)
                    self.many("cmov%s.%d.%s" % (cc, w, "rm"[mem]), 64 if w > 16 else 20, build)

            def build(c, k, i=i):
                c.flags = k if k < 64 else c.rng.below(64)
                c.code = bytes([0x70 + i, c.rng.pick([0, 0x7F, 0x80, 0xFF, c.rng.below(256)])])
            self.many("j%s.rel8" % cc, 64, build)

            def build(c, k, i=i):
                c.flags = k if k < 64 else c.rng.below(64)
                c.code = bytes([0x0F, 0x80 + i]) + le(rel32(c), 4)
            self.many("j%s.rel32" % cc, 64, build)

    def shifts(self):
        counts = [0, 1, 2, 7, 8, 9, 15, 16, 17, 24, 31, 32, 33, 47, 63, 64, 65, 127, 128, 129, 255]
        for name, field, g in (("rol", 0, "2"), ("ror", 1, "2"), ("shl", 4, "1"), ("shr", 5, "1"),
                               ("sar", 7, "1"), ("sal6", 6, "x"), ("rcl", 2, "x"), ("rcr", 3, "x")):
            for w in (8, 16, 32, 64):
                for form in ("1", "cl", "i8"):
                    for mem in (0, 1):
                        def build(c, k, w=w, form=form, mem=mem, field=field, name=name):
                            count = 1 if form == "1" else counts[k % len(counts)]
                            e = edges(w)
                            v = e[k // len(counts) % 5] if k < 5 * len(counts) else c.value(w)
                            if form == "1":
                                v = e[k % 5] if k < 10 else c.value(w)
                            rm, t = pick_rm(c, w, mem, (1,) if form == "cl" else ())
                            put(c, rm, t, w, v)
                            if form == "cl":
                                c.set(Reg(1), 8, count)
                            base = {"1": 0xD0, "cl": 0xD2, "i8": 0xC0}[form]
                            c.undef = count_undef("shl" if name == "sal6" else name, w, count)
                            return encode(c, bytes([base + (w > 8)]), field, rm, w,
                                          bytes([count]) if form == "i8" else b"",
                                          bytes_regs=byte_regs(w, rm))
                        n = 30 if form == "1" else 130 if g != "x" else 20
                        self.many("%s.%d.%s.%s" % (name, w, form, "rm"[mem]), n, build, g)
        for name, op in (("shld", 0xA4), ("shrd", 0xAC)):
            for w in (16, 32, 64):
                for form in ("cl", "i8"):
                    for mem in (0, 1):
                        def build(c, k, w=w, form=form, mem=mem, op=op, name=name):
                            count = counts[k % len(counts)]
                            avoid = (1,) if form == "cl" else ()
                            rm, t = pick_rm(c, w, mem, avoid)
                            reg = pick_reg(c, w, avoid)
                            c.set(reg, w, c.value(w))
                            put(c, rm, t, w, c.value(w))
                            if form == "cl":
                                c.set(Reg(1), 8, count)
                            c.undef = count_undef(name, w, count)
                            return encode(c, bytes([0x0F, op + (form == "cl")]), reg, rm, w,
                                          bytes([count]) if form == "i8" else b"")
                        self.many("%s.%d.%s.%s" % (name, w, form, "rm"[mem]), 84, build, "2")

    def muldiv(self):
        for name, field in (("mul", 4), ("imul", 5), ("div", 6), ("idiv", 7)):
            for w in (8, 16, 32, 64):
                for mem in (0, 1):
                    def build(c, k, w=w, mem=mem, field=field, name=name):
                        divide = field >= 6
                        rm, t = pick_rm(c, w, mem, (0, 2) if divide or mem else ())
                        a, b = self.pair(c, k, w)
                        mask = (1 << w) - 1
                        hi, lo = c.rng.next() & mask, a
                        if divide and k >= 25:
                            mode = c.rng.below(10)
                            if name == "div" and mode < 7:
                                b = b or 1
                                hi = c.rng.below(b)
                                if mode < 3:
                                    hi = 0
                                if mode == 6:
                                    hi, lo = b - 1, mask
                            elif name == "idiv" and mode < 8:
                                sb = signed(b, w) or 1
                                b = sb & mask
                                q = signed(c.value(w), w)
                                rem = c.rng.below(abs(sb))
                                v = q * sb
                                v += rem if v > 0 or (v == 0 and mode < 4) else -rem
                                if mode == 7:
                                    v = (1 << (w - 1)) * sb
                                if mode == 6:
                                    v = signed(c.value(w), w)
                                v &= (1 << (2 * w)) - 1
                                hi, lo = v >> w, v & mask
                        elif divide:
                            hi = -(a >> (w - 1)) & mask if name == "idiv" else 0
                        put(c, rm, t, w, b)
                        if w == 8:
                            c.set(Reg(0), 16, hi << 8 | lo if divide else lo | (c.rng.below(256) << 8))
                        else:
                            c.set(Reg(0), w, lo)
                            c.set(Reg(2), w, hi)
                        c.undef = "cpazso" if divide else "pazs"
                        return encode(c, bytes([0xF6 + (w > 8)]), field, rm, w,
                                      bytes_regs=byte_regs(w, rm))
                    self.many("%s.%d.%s" % (name, w, "rm"[mem]), 160 if field >= 6 else 90, build)
        for w in (16, 32, 64):
            for mem in (0, 1):
                def build(c, k, w=w, mem=mem):
                    rm, t = pick_rm(c, w, mem)
                    reg = pick_reg(c, w)
                    a, b = self.pair(c, k, w)
                    c.set(reg, w, a)
                    put(c, rm, t, w, b)
                    c.undef = "pazs"
                    return encode(c, b"\x0f\xaf", reg, rm, w)
                self.many("imul.%d.r%s" % (w, "rm"[mem]), 90, build)
                for op, n in ((b"\x69", min(w // 8, 4)), (b"\x6b", 1)):
                    def build(c, k, w=w, mem=mem, op=op, n=n):
                        rm, t = pick_rm(c, w, mem)
                        reg = pick_reg(c, w)
                        c.set(reg, w, c.value(w))
                        put(c, rm, t, w, self.pair(c, k, w)[0])
                        c.undef = "pazs"
                        return encode(c, op, reg, rm, w, le(self.pair(c, k, 8 * n)[1], n))
                    self.many("imul.%d.r%si%d" % (w, "rm"[mem], 8 * n), 60, build)
        for name, code, w, g in (("cwd", b"\x66\x99", 16, "x"), ("cdq", b"\x99", 32, "1"),
                                 ("cqo", b"\x48\x99", 64, "1"), ("cbw", b"\x66\x98", 16, "x"),
                                 ("cwde", b"\x98", 32, "x"), ("cdqe", b"\x48\x98", 64, "x")):
            def build(c, k, code=code, w=w):
                c.set(Reg(0), w, self.pair(c, k, w)[0])
                c.set(Reg(2), 64, c.rng.next())
                c.code = code
            self.many(name, 25, build, g)

    def scans(self):
        for name, op, pre, g in (("bsf", 0xBC, b"", "1"), ("bsr", 0xBD, b"", "1"),
                                 ("tzcnt", 0xBC, b"\xf3", "2"), ("lzcnt", 0xBD, b"\xf3", "2"),
                                 ("popcnt", 0xB8, b"\xf3", "2")):
            for w in (16, 32, 64):
                for mem in (0, 1):
                    def build(c, k, w=w, mem=mem, op=op, pre=pre, name=name):
                        rm, t = pick_rm(c, w, mem)
                        reg = pick_reg(c, 64)
                        c.set(reg, 64, c.rng.next())
                        v = 0 if k < 6 else 1 << (k - 6) if k < 6 + w else c.value(w)
                        if c.rng.chance(30):
                            v |= c.rng.next() & c.rng.next() & ((1 << w) - 1)
                        put(c, rm, t, w, v)
                        if name in ("bsf", "bsr"):
                            c.undef = "cpaso" + ("R" if read(c, rm, t, w) == 0 else "")
                        elif name != "popcnt":
                            c.undef = "paso"
                        return encode(c, bytes([0x0F, op]), reg, rm, w, pre=pre)
                    self.many("%s.%d.%s" % (name, w, "rm"[mem]), 100, build, g)
        for w in (32, 64):
            def build(c, k, w=w):
                reg = pick_reg(c, 64)
                c.set(reg, 64, c.value(64) if k < 20 else c.rng.next())
                rex = (8 if w == 64 else 0) | reg.n >> 3
                c.code = (bytes([0x40 | rex]) if rex else b"") + bytes([0x0F, 0xC8 | reg.n & 7])
            self.many("bswap.%d" % w, 60, build, "2")

    def bmi(self):
        for name, pp, mm, op in (("andn", 0, 2, 0xF2), ("bextr", 0, 2, 0xF7), ("shlx", 1, 2, 0xF7),
                                 ("shrx", 3, 2, 0xF7), ("sarx", 2, 2, 0xF7), ("rorx", 3, 3, 0xF0),
                                 ("mulx", 3, 2, 0xF6)):
            for w in (32, 64):
                for mem in (0, 1):
                    def build(c, k, w=w, mem=mem, name=name, pp=pp, mm=mm, op=op):
                        rm, t = pick_rm(c, w, mem, (2,) if name == "mulx" else ())
                        reg, third = pick_reg(c, 64), pick_reg(c, 64)
                        a, b = self.pair(c, k, w)
                        c.set(reg, 64, c.rng.next())
                        if name == "mulx":
                            c.set(Reg(2), w, a)
                        elif name == "bextr":
                            start = c.rng.pick([0, 1, w - 1, w, 63, 64, 255, c.rng.below(w)])
                            length = c.rng.pick([0, 1, w - 1, w, 63, 64, 255, c.rng.below(w)])
                            c.set(third, 16, start | length << 8)
                        elif name == "andn":
                            c.set(third, w, a)
                        else:
                            c.set(third, 8, c.rng.pick([0, 1, w - 1, w, 63, 64, 255, c.rng.below(w)]))
                        put(c, rm, t, w, b)
                        imm = b""
                        vv = third.n
                        if name == "rorx":
                            imm, vv = bytes([c.rng.pick([0, 1, w - 1, w, 63, 64, 255, c.rng.below(w)])]), 0
                        c.undef = {"andn": "pa", "bextr": "pas"}.get(name, "")
                        vex(c, pp, mm, bytes([op]), reg, vv, rm, w, imm)
                    self.many("%s.%d.%s" % (name, w, "rm"[mem]), 90, build, "2")

        for w in (32, 64):
            def build(c, k, w=w):
                rm, reg = pick_reg(c, w), pick_reg(c, 64)
                c.set(rm, w, c.value(w))
                c.set(Reg(2), w, c.value(w))
                vex(c, 3, 2, b"\xf6", reg, reg.n, rm, w)
            self.many("mulx.%d.r.same" % w, 30, build, "2")

    def stack(self):
        def top(c, n=8):
            r = c.rng
            k = r.below(100)
            if k < 70:
                t = STACK + 64 + r.below(3900)
            elif k < 80:
                t = STACK + r.below(17)
            elif k < 90:
                t = STACK + 4096 - r.below(17)
            elif k < 95:
                t = STACK + 0x3000
            else:
                t = DATA + 64 + r.below(3900)
            c.gpr[4] = t
            c.locked.add(4)
            c.window(t - 8, 32)
            return t

        def build(c, k):
            top(c)
            reg = pick_reg(c, 64)
            c.set(reg, 64, c.value(64))
            c.code = (b"\x41" if reg.n > 7 else b"") + bytes([0x50 | reg.n & 7])
        self.many("push.64.r", 120, build)

        def build(c, k):
            t = top(c)
            c.store(t, 64, c.value(64))
            reg = pick_reg(c, 64)
            c.code = (b"\x41" if reg.n > 7 else b"") + bytes([0x58 | reg.n & 7])
        self.many("pop.64.r", 120, build)

        for op, n in ((b"\x6a", 1), (b"\x68", 4)):
            def build(c, k, op=op, n=n):
                top(c)
                c.code = op + le(self.pair(c, k, 8 * n)[0], n)
            self.many("push.64.i%d" % (8 * n), 50, build)

        def stack_mem(c, after):
            t = c.gpr[4]
            if c.rng.chance(40):
                d = c.rng.pick([0, 8, 16, -8, -16, 5])
                c.window(t + d + after, 8)
                return Mem(base=4, disp=d, dsize=1), (t + d + after) & M64
            m, a = pick_mem(c, 8, (4,))
            c.window(a, 8)
            return m, a

        def build(c, k):
            top(c)
            m, a = stack_mem(c, 0)
            c.store(a, 64, c.value(64))
            return encode(c, b"\xff", 6, m, 32)
        self.many("push.64.m", 90, build)

        def build(c, k):
            t = top(c)
            m, a = stack_mem(c, 8)
            c.store(t, 64, c.value(64))
            return encode(c, b"\x8f", 0, m, 32)
        self.many("pop.64.m", 90, build)

        for name, op, field, after in (("push", 0xFF, 6, 0), ("pop", 0x8F, 0, 8)):
            def build(c, k, op=op, field=field, after=after):
                t = STACK + 64 + 8 * c.rng.below(480)
                c.gpr[4] = t
                c.locked.add(4)
                d = 8 * (c.rng.below(6) - 3)
                index = c.rng.pick([None, 0, 5, 9, 13])
                if index is not None:
                    c.gpr[index] = c.rng.below(3)
                c.window(t - 40, 88)
                for i in range(-5, 6):
                    c.store(t + 8 * i, 64, c.rng.next())
                return encode(c, bytes([op]), field, Mem(base=4, index=index, scale=8, disp=d, dsize=1), 32)
            self.many(name + ".64.m.sp", 60, build)
        for name, code in (("push", b"\x54"), ("pop", b"\x5c")):
            def build(c, k, code=code):
                c.store(top(c), 64, c.value(64))
                c.code = code
            self.many(name + ".64.r.sp", 20, build)

        def build(c, k):
            t = top(c)
            c.gpr[5], c.gpr[4] = t, c.rng.pick([c.rng.next(), t - c.rng.below(500)])
            c.store(t, 64, c.value(64))
            c.code = b"\xc9"
        self.many("leave.64", 60, build)

        def build(c, k):
            t = top(c)
            c.store(t, 64, CODE + c.rng.below(4096))
            c.code = b"\xc3"
        self.many("ret.64", 60, build)

        def build(c, k):
            t = top(c)
            c.store(t, 64, CODE + c.rng.below(4096))
            c.code = b"\xc2" + le(c.rng.pick([0, 8, 16, 0x7FFF, 0x8000, 0xFFFF]), 2)
        self.many("ret.64.i16", 40, build)

        def build(c, k):
            top(c)
            c.code = b"\xe8" + le(rel32(c), 4)
        self.many("call.rel32", 60, build)

        for name, field in (("call", 2), ("jmp", 4)):
            def build(c, k, field=field):
                top(c)
                reg = pick_reg(c, 64, (4,))
                c.set(reg, 64, CODE + c.rng.below(4096))
                return encode(c, b"\xff", field, reg, 32)
            self.many(name + ".r", 50, build)

            def build(c, k, field=field):
                top(c)
                m, a = stack_mem(c, 0)
                c.store(a, 64, CODE + c.rng.below(4096))
                return encode(c, b"\xff", field, m, 32)
            self.many(name + ".m", 60, build)

        def build(c, k):
            c.code = b"\xe9" + le(rel32(c), 4)
        self.many("jmp.rel32", 40, build)

        def build(c, k):
            c.code = b"\xeb" + bytes([c.rng.pick([0, 0x7F, 0x80, 0xFF, c.rng.below(256)])])
        self.many("jmp.rel8", 40, build)

        for name, code in (("int3", b"\xcc"), ("ud2", b"\x0f\x0b")):
            def build(c, k, code=code):
                c.code = code
            self.many(name, 5, build)

        nops = ["90", "6690", "0f1f00", "0f1f4000", "0f1f440000", "660f1f440000", "0f1f8000000000",
                "0f1f840000000000", "660f1f840000000000", "662e0f1f840000000000",
                "66662e0f1f840000000000", "6666662e0f1f840000000000", "666666662e0f1f840000000000",
                "66666666662e0f1f840000000000", "6666666666662e0f1f840000000000", "2e0f1f840000000000",
                "f30f1efa", "410f1f00", "430f1f440500", "480f1f00", "0f1fc0", "0f1f0500000000"]

        def build(c, k):
            c.code = bytes.fromhex(nops[k % len(nops)])
        self.many("nop", 66, build, "2")

    def vectors(self):
        table = [("movdqu", b"\xf3", 0x6F, 0x7F, 1, "1"), ("movdqa", b"\x66", 0x6F, 0x7F, 16, "2"),
                 ("movaps", b"", 0x28, 0x29, 16, "2")]
        for name, pre, load, store, align, g in table:
            for op, tag in ((load, "load"), (store, "store")):
                for mem in (0, 1):
                    def build(c, k, pre=pre, op=op, mem=mem, align=align):
                        x = Reg(c.rng.below(16))
                        c.xmm[x.n] = c.rng.next() << 64 | c.rng.next()
                        a = align if c.rng.chance(85) else 1
                        rm, t = pick_rm(c, 128, 1, (), a) if mem else (Reg(c.rng.below(16)), None)
                        if mem:
                            c.store(t, 128, c.rng.next() << 64 | c.rng.next())
                        else:
                            c.xmm[rm.n] = c.rng.next() << 64 | c.rng.next()
                        return encode(c, bytes([0x0F, op]), x, rm, 128, pre=pre)
                    self.many("%s.128.%s.%s" % (name, "rm"[mem], tag), 90, build, g)
        for mem in (0, 1):
            def build(c, k, mem=mem):
                x = Reg(c.rng.below(16))
                c.xmm[x.n] = c.rng.next() << 64 | c.rng.next()
                rm, t = pick_rm(c, 128, 1, (), 16 if c.rng.chance(85) else 1) if mem else \
                    (x if c.rng.chance(30) else Reg(c.rng.below(16)), None)
                if mem:
                    c.store(t, 128, c.rng.next() << 64 | c.rng.next())
                else:
                    c.xmm[rm.n] = c.rng.next() << 64 | c.rng.next()
                return encode(c, b"\x0f\xef", x, rm, 128, pre=b"\x66")
            self.many("pxor.128.%s" % "rm"[mem], 90, build)
        for w in (32, 64):
            for op, tag in ((0x6E, "load"), (0x7E, "store")):
                for mem in (0, 1):
                    def build(c, k, w=w, op=op, mem=mem):
                        x = Reg(c.rng.below(16))
                        c.xmm[x.n] = c.rng.next() << 64 | c.rng.next()
                        rm, t = pick_rm(c, w, mem)
                        put(c, rm, t, w, c.value(w))
                        return encode(c, bytes([0x0F, op]), x, rm, w, pre=b"\x66")
                    self.many("%s.%d.%s.%s" % ("movd" if w == 32 else "movq", w, "rm"[mem], tag), 60, build, "2")
        for pre, op, tag in ((b"\xf3", 0x7E, "load"), (b"\x66", 0xD6, "store")):
            for mem in (0, 1):
                def build(c, k, pre=pre, op=op, mem=mem):
                    x = Reg(c.rng.below(16))
                    c.xmm[x.n] = c.rng.next() << 64 | c.rng.next()
                    rm, t = pick_rm(c, 64, 1) if mem else (Reg(c.rng.below(16)), None)
                    if mem:
                        c.store(t, 64, c.value(64))
                    else:
                        c.xmm[rm.n] = c.rng.next() << 64 | c.rng.next()
                    return encode(c, bytes([0x0F, op]), x, rm, 32, pre=pre)
                self.many("movq.x.%s.%s" % ("rm"[mem], tag), 60, build, "2")

    def probes(self):
        plain = {
            "rex_before_66": "486601c8", "rex_twice": "4841ffc0", "double_66": "666601c8",
            "66_rexw": "664801c8", "f3_add": "f301c8", "f2_add": "f201c8", "cs_add": "2e01c8",
            "ds_add": "3e01c8", "f3_ret": "f3c3", "f2_ret": "f2c3", "66_push": "6650",
            "66_pop": "6658", "rexw_push": "4850", "rexw_pop": "4858", "rex_nop": "4090",
            "rexb_nop": "4190", "rexw_nop": "4890", "pause": "f390", "f2_nop": "f290",
            "66_movdqu": "66f30f6fc1", "f3_66_movdqu": "f3660f6fc1", "f2_movdqa": "f2660f6fc1",
            "f3_f2": "f3f20f6fc1", "xmm_rex": "66440f6fc1", "66_popcnt": "66f30fb8c1",
            "popcnt_66": "f3660fb8c1", "setcc_reg": "0f94fa", "test_f6_1": "f6c855",
            "test_f7_1": "f7c855555555", "66_imul3": "6669c13412", "f2_bsf": "f20fbcc1",
            "66_jmp8": "eb00", "f2_jmp": "f2eb00", "ds_jcc": "3e7400", "cs_jcc": "2e7400",
            "movabs_66": "6648b88877665544332211", "ff_push_rex": "48fff0", "pop_8f": "8fc0",
            "bswap16": "660fc8", "mov_88_rex": "4088e0", "xchg_same": "4887c0", "xchg_eax": "87c0",
            "67_mov": "6789c8", "leave_rexw": "48c9", "ret_rexw": "48c3", "sib_none": "488d0424",
            "66_push_i8": "666a80", "66_push_i": "666844332211", "66_leave": "66c9", "66_pop_m": "668f0424",
            "66_movq": "66f30f7ec1", "vex_l_andn": "c4e274f2c1", "vex_l_rorx": "c4e37ff0c105",
            "vex_v_rorx": "c4e373f0c105", "vex_l_mulx": "c4e277f6c1", "vex_66": "66c4e270f2c1",
            "vex_rex": "40c4e270f2c1", "long_15": "66" * 14 + "90", "long_16": "66" * 15 + "90",
        }

        for name, code in plain.items():
            def build(c, k, code=code):
                c.gpr[4], c.gpr[5] = STACK + 512, STACK + 528
                c.window(STACK + 496, 48)
                if code[-2:] == "c3":
                    c.store(STACK + 512, 64, CODE + 64)
                if name == "bswap16":
                    c.undef = "R"
                if name in ("test_f6_1", "test_f7_1"):
                    c.undef = "a"
                if name in ("66_imul3",):
                    c.undef = "pazs"
                if name == "f2_bsf":
                    c.undef = "cpaso"
                c.code = bytes.fromhex(code)
            self.many("probe." + name, 4, build, "x")

    def fuzz(self):
        base = {
            "add": "01c8", "add8": "00c8", "or_i": "81c855555555", "and_i8": "83e055", "test": "85c8",
            "test_i": "a955555555", "xchg": "87c8", "mov": "89c8", "mov8": "8ac8", "mov_i": "b844332211",
            "mov_i8": "b044", "mov_ci": "c7c044332211", "lea": "8d4808", "movsxd": "63c8", "push": "50", "pop": "59",
            "push_i8": "6a80", "push_i": "6844332211", "push_m": "ff3424", "pop_m": "8f0424", "leave": "c9",
            "ret": "c3", "jmp8": "eb10", "jmp": "e910000000", "call": "e810000000", "je8": "7410",
            "je": "0f8410000000", "ud2": "0f0b", "int3": "cc", "nop": "90", "xchg_a": "91", "cdq": "99",
            "nop_m": "0f1f00", "nop_r": "0f1fc8", "endbr": "0f1efa", "hint": "0f1ec8", "not": "f7d0", "neg8": "f6d8",
            "mul": "f7e1", "idiv": "f7f9", "inc": "ffc0", "dec8": "fec8", "shl_i": "c1e003", "shr_1": "d1e8",
            "sar_cl": "d3f8", "rol_i8": "c0c003", "imul2": "0fafc1", "imul3": "69c144332211", "imul3b": "6bc144",
            "sete": "0f94c0", "cmove": "0f44c1", "movzx8": "0fb6c1", "movzx16": "0fb7c1", "movsx8": "0fbec1",
            "bsf": "0fbcc1", "bsr": "0fbdc1", "popcnt": "0fb8c1", "bswap": "0fc9", "shld_i": "0fa4c803",
            "shrd_cl": "0fadc8", "x28": "0f28c1", "x29": "0f29c1", "x6f": "0f6fc1", "x7f": "0f7fc1",
            "x6e": "0f6ec1", "x7e": "0f7ec1", "xd6": "0fd6c1", "xef": "0fefc1",
        }
        prefixes = ["", "66", "f3", "f2", "6666", "66f3", "f366", "66f2", "f266", "f3f2", "f2f3", "f3f3", "2e", "3e", "26",
                    "36", "64", "65", "67", "662e", "2e66", "f0", "6666666666", "66" * 12, "66" * 14]
        rexes = ["", "40", "48", "4d", "4048", "4866"]
        zf = 1 << 3
        for name, code in base.items():
            memory = name in ("push_m", "pop_m")
            forms = [p + r + code for p in prefixes for r in rexes
                     if len(p + r + code) <= 30 and not (memory and p in ("64", "65"))]
            forms.append("66" * 14 + code)

            def build(c, k, forms=forms, name=name):
                c.code = bytes.fromhex(forms[k])
                c.gpr[0], c.gpr[1] = c.value(64), c.value(64) or 1
                c.gpr[2] = c.rng.pick([0, c.rng.next()])
                c.gpr[4], c.gpr[5] = STACK + 512, STACK + 640
                c.flags = c.rng.pick([zf, c.rng.below(64)])
                if name in ("push", "pop", "push_i8", "push_i", "push_m", "pop_m", "leave", "ret", "call"):
                    c.store(STACK + 512, 64, CODE + 64)
                    c.store(STACK + 640, 64, c.rng.next())
                    c.window(STACK + 512, 8)
                c.undef = "?"
            self.many("fuzz." + name, (100 * len(forms) + self.scale - 1) // self.scale, build, "x")

        def build(c, k):
            rm, reg = pick_reg(c, 64), pick_reg(c, 64)
            op, mm = [(0xF2, 2), (0xF3, 2), (0xF5, 2), (0xF6, 2), (0xF7, 2), (0xF0, 3)][k % 6]
            third = c.rng.pick([0, c.rng.below(16)])
            vex(c, k // 6 % 4, mm, bytes([op]), reg, third, rm, c.rng.pick([32, 64]), b"\x05" if mm == 3 else b"")
            if c.rng.chance(50):
                c.code = c.code[:2] + bytes([c.code[2] | 4]) + c.code[3:]
            if c.rng.chance(20):
                c.code = c.rng.pick([b"\x66", b"\xf3", b"\xf2", b"\x40", b"\x48", b"\x2e"]) + c.code
            c.gpr[4] = STACK + 512
            c.undef = "?"
        self.many("fuzz.vex", 960, build, "x")

        def build(c, k):
            op, ext = [0xFE, 0xFF, 0xF6, 0xF7, 0x8F, 0xD1, 0xC1, 0xD3][k % 8], k // 8 % 8
            c.gpr[0], c.gpr[2] = c.value(64), c.rng.pick([0, c.rng.next()])
            c.gpr[1] = CODE + c.rng.below(4096) if op == 0xFF and ext in (2, 4) else c.value(64)
            c.gpr[4] = STACK + 512
            c.window(STACK + 512, 8)
            tail = b"\x44" if op in (0xF6, 0xC1) else b"\x44\x33\x22\x11" if op == 0xF7 else b""
            if op in (0xF6, 0xF7) and ext > 1:
                tail = b""
            c.code = c.rng.pick([b"", b"\x48", b"\x66"] if ext in (0, 1) and op != 0xF7 or op == 0xD1 else [b"", b"\x48"]) + \
                bytes([op, 0xC1 | ext << 3]) + tail
            c.undef = "?"
        self.many("fuzz.group", 256, build, "x")

    def segments(self):
        def build(c, k):
            r = c.rng
            at = r.pick([DATA + r.below(4089), DATA + 8 * r.below(512), LOW + r.below(4089), STACK + r.below(4089),
                         DATA + 4096 - r.below(8), DATA + 0x3000])
            disp = r.pick([0, 0, 8, 16, (1 << 32) - 8, 0x7FFFFFFF, 0x80000000, r.below(1 << 32)])
            c.fs = at - signed(disp, 32)
            if c.fs < 0:
                return False
            c.store(at, 64, c.value(64))
            c.window(at, 8)
            reg = pick_reg(c, 64)
            c.code = bytes([0x64, 0x4C if reg.n > 7 else 0x48, 0x8B, (reg.n & 7) << 3 | 4, 0x25]) + le(disp, 4)
        self.many("segment.mov.64", 120, build)

    def all(self):
        self.alu()
        self.moves()
        self.cond()
        self.shifts()
        self.muldiv()
        self.scans()
        self.bmi()
        self.stack()
        self.vectors()
        self.probes()
        self.fuzz()
        self.segments()


def rel32(c):
    return c.rng.pick([0, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, c.rng.below(512), -c.rng.below(512), c.rng.next()])


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    scale = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    only = sys.argv[3].split(",") if len(sys.argv) > 3 else ["all"]
    g = Gen(seed, scale)
    g.all()
    by_name = {}
    for c in g.cases:
        by_name.setdefault(c.name, []).append(c)
    for rank, (name, cases) in enumerate(by_name.items()):
        if only == ["sample"]:
            take = {"fuzz.vex": 24, "fuzz.group": 24}.get(name, 4 if name.startswith("fuzz") else 1)
            cases = [cases[(rank * 7 + 5 + i * (len(cases) // take + 1)) % len(cases)] for i in range(take)]
        elif only != ["all"] and name.split(".")[0] not in only:
            continue
        for c in cases:
            print(c.line())


if __name__ == "__main__":
    main()
