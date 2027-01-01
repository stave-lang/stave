import argparse, collections, glob, json, math, os, re, struct, subprocess, sys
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
STANDARD = set('memcpy memmove memset memcmp memchr strlen strnlen strcpy strncpy strcat strncat strcmp strncmp strchr strrchr strstr malloc calloc realloc aligned_alloc reallocarray free abort exit printf fprintf sprintf snprintf vsnprintf puts __stack_chk_fail'.split())
NEVER = {'abort', 'exit', '_exit', '_Exit', 'quick_exit', '__stack_chk_fail', '__assert_fail', '__assert_perror_fail'}
RO_SECTION = re.compile(r'\.(?:rodata|data\.rel\.ro)(?:\.\S+)?')
WIT_BASE = 0x100000
WIT_DATA = 0x200000
WIT_PTR = 0x300000
WIT_HEAP = 0x400000
WIT_HEAP_STRIDE = 0x10000
WIT_HEAP_MAX = 16
WIT_MAX_ALLOC = 0x1000
WIT_SP = 0x7fff0000
WIT_CALLEE_SAVED = 0x3ff80000
WIT_FP_REGS = (0, 1, 2, 3, 4, 5, 6, 7)
WIT_SCALE = {278: 0, 284: 1, 285: 2, 286: 3, 299: 4}
WIT_PRINTER_FMT = {'printf': 0, 'fprintf': 1, 'dprintf': 1, 'sprintf': 1, 'snprintf': 2}
WIT_SCALARS = {
    'bool': [0, 1],
    'u8': [0, 1, 2, 5, 255],
    'i8': [0, 1, 0xff, 0x7f, 0x80],
    'u16': [0, 1, 2, 5, 0xffff],
    'i16': [0, 1, 0xffff, 0x7fff, 0x8000],
    'u32': [0, 1, 2, 4, 5, 8, 32, 0xffffffff, 0x7fffffff, 0x80000000],
    'i32': [0, 1, 0xffffffff, 0x80000000, 0x7fffffff, 2, 4, 5],
    'u64': [0, 1, 2, 4, 5, 8, 32, 0xffffffffffffffff],
    'i64': [0, 1, 0xffffffffffffffff, 0x8000000000000000, 0x7fffffffffffffff],
    'f32': [0, 0x3f800000, 0xbf800000, 0x7149f2ca, 0x4f800000, 0x5f800000, 0xcf000000, 0x7f800000, 0x7fc00000],
    'f64': [0, 0x3ff0000000000000, 0xbff0000000000000, 0x7e37e43c8800759c, 0xc21bf08eb0000000, 0x7ff0000000000000, 0x7ff8000000000000],
}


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
            body = '-' if body is None or not body or (body[-1] and not re.search(r'\.cst(?:4|8|16)$', elf.section(section))) or not self.fixed(section) else body.hex()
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


def _fix_callees(rows, own):
    def swap(m):
        return '[assume ' + ' '.join('contract:' + n[7:] if n.startswith('callee:') and n[7:] not in own and n[7:] in STANDARD else n for n in m[1].split()) + ']'
    return [[*r[:5], re.sub(r'\[assume ([^\]]*)\]', swap, r[5]) if r[3] == 'proved' else r[5]] for r in rows]


def _wit_sext(v, bits):
    s = 1 << (bits - 1)
    return (v & (s - 1)) - (v & s)


def _wit_mask(v, sf):
    return v & (0xffffffffffffffff if sf else 0xffffffff)


def _wit_nzcv_add(a, b, cin, sf):
    bits = 64 if sf else 32
    m = (1 << bits) - 1
    s = 1 << (bits - 1)
    a, b = a & m, b & m
    u = a + b + cin
    r = u & m
    n = bool(r & s)
    z = r == 0
    c = u > m
    v = bool((~(a ^ b) & (a ^ r)) & s)
    return r, (n, z, c, v)


def _wit_cond(cc, nzcv):
    n, z, c, v = nzcv
    base = {0: z, 1: c, 2: n, 3: v, 4: c and not z, 5: n == v, 6: n == v and not z, 7: True}[cc >> 1]
    return (not base) if (cc & 1) and cc < 14 else base


def _wit_bitmask(sf, N, immr, imms):
    bits = 64 if sf else 32
    l = ((N << 6) | (~imms & 0x3f)).bit_length() - 1
    if l < 1:
        return None
    esize = 1 << l
    if esize > bits:
        return None
    levels = esize - 1
    s = imms & levels
    r = immr & levels
    welem = (1 << (s + 1)) - 1
    elem = ((welem >> r) | (welem << (esize - r))) & ((1 << esize) - 1)
    out = 0
    for i in range(0, bits, esize):
        out |= elem << i
    return out


def _wit_f64_bits(x):
    return struct.unpack('<d', struct.pack('<Q', x & 0xffffffffffffffff))[0]


def _wit_f32_bits(x):
    return struct.unpack('<f', struct.pack('<I', x & 0xffffffff))[0]


def _wit_f64_to_u(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def _wit_f32_to_u(x):
    try:
        return struct.unpack('<I', struct.pack('<f', x))[0]
    except OverflowError:
        return 0xff800000 if x < 0 else 0x7f800000


def _wit_fimm(p, imm8):
    sign = (imm8 >> 7) & 1
    exp_hi = (~imm8 >> 6) & 1
    exp_lo = (imm8 >> 4) & 3
    frac = imm8 & 0xf
    if p == 64:
        exp = (exp_hi << 10) | ((0x7f if (imm8 >> 6) & 1 else 0) << 2) | exp_lo
        return (sign << 63) | (exp << 52) | (frac << 48)
    exp = (exp_hi << 7) | ((0x1f if (imm8 >> 6) & 1 else 0) << 2) | exp_lo
    return (sign << 31) | (exp << 23) | (frac << 19)


def _wit_fcmp(a, b, is_f64):
    fa = _wit_f64_bits(a) if is_f64 else _wit_f32_bits(a)
    fb = _wit_f64_bits(b) if is_f64 else _wit_f32_bits(b)
    if fa != fa or fb != fb:
        return (False, False, True, True)
    if fa < fb:
        return (True, False, False, False)
    if fa == fb:
        return (False, True, True, False)
    return (False, False, True, False)


def _wit_fmt_needs(text):
    out, gi, fi, i, n = [], 0, 0, 0, len(text)
    while i < n:
        if text[i] != '%':
            i += 1
            continue
        i += 1
        if i < n and text[i] == '%':
            i += 1
            continue
        while i < n and text[i] in '-+ #0':
            i += 1
        if i < n and text[i] == '*':
            i += 1
            out.append(('g', gi))
            gi += 1
        else:
            while i < n and text[i].isdigit():
                i += 1
        if i < n and text[i] == '.':
            i += 1
            if i < n and text[i] == '*':
                i += 1
                out.append(('g', gi))
                gi += 1
            else:
                while i < n and text[i].isdigit():
                    i += 1
        while i < n and text[i] in 'hlztj':
            i += 1
        if i >= n:
            return None
        c = text[i]
        i += 1
        if c in 'fFeEgGaA':
            out.append(('f', fi))
            fi += 1
        elif c == 's':
            out.append(('s', gi))
            gi += 1
        elif c in 'diuxXopSc':
            out.append(('g', gi))
            gi += 1
        else:
            return None
    return out


def _patch_func(obj, d):
    elf = obj.elf
    raw = bytearray(elf.data(d.section, d.value, d.size))
    rel = elf.relocs.get(d.section, {})
    segs, calls, ro_ranges = {}, {}, []
    data_map = {}

    def place_sym(sym, add):
        name, _, section, value, _ = elf.syms[sym]
        if not 0 < section < 0xff00:
            return None, None, None
        at = value + add
        s = elf.sec[section]
        start = s[3] if elf.kind != 1 else 0
        lo, hi = elf.slice_bounds(section, at)[:2] if start <= at <= start + s[5] else (at, at)
        key = (section, lo)
        if key not in data_map:
            idx = len(data_map)
            base = WIT_DATA + 0x10000 * idx
            sec_name = elf.section(section)
            wr = bool(s[2] & 1) and not sec_name.startswith('.data.rel.ro')
            body = bytearray(elf.data(section, lo, hi - lo)) if s[1] != 8 and hi - lo <= 4096 and not (s[2] & 4) else bytearray(max(hi - lo, 1))
            data_map[key] = (base, body, wr, sec_name)
            if not wr and RO_SECTION.fullmatch(sec_name):
                ro_ranges.append((base, base + len(body), sec_name))
            segs[base] = body
            if s[1] != 8 and hi - lo <= 4096 and not (s[2] & 4):
                for roff, (rkind, rsym, radd) in sorted(elf.relocs.get(section, {}).items()):
                    if lo <= roff < hi and rkind == ABS64 and roff - lo + 8 <= len(body):
                        _, _, rsec, _, _ = elf.syms[rsym]
                        if 0 < rsec < 0xff00 and not (elf.sec[rsec][2] & 4):
                            taddr, _, _ = place_sym(rsym, radd)
                            if taddr is not None:
                                struct.pack_into('<Q', body, roff - lo, taddr)
        base, body, wr, sec_name = data_map[key]
        return base + (at - lo), wr, sec_name

    for off in range(0, d.size - 3, 4):
        r = rel.get(d.value + off)
        if r is None:
            continue
        kind, sym, add = r
        w, = struct.unpack_from('<I', raw, off)
        pc = WIT_BASE + off
        if kind in (CALL26, JUMP26):
            name, _, section, value, _ = elf.syms[sym]
            if 0 < section < 0xff00:
                t = obj.local_at(section, value + add)
                name = t.name if t else ''
            if name:
                calls[pc] = (name, w)
            continue
        addr, _, _ = place_sym(sym, add)
        if addr is None:
            return None
        if kind in (275, 276):
            imm = (addr >> 12) - (pc >> 12)
            w = (w & 0x9f00001f) | ((imm & 3) << 29) | (((imm >> 2) & 0x7ffff) << 5)
            struct.pack_into('<I', raw, off, w)
        elif kind == 277:
            w = (w & 0xffc003ff) | ((addr & 0xfff) << 10)
            struct.pack_into('<I', raw, off, w)
        elif kind in WIT_SCALE:
            imm12 = (addr & 0xfff) >> WIT_SCALE[kind]
            w = (w & 0xffc003ff) | (imm12 << 10)
            struct.pack_into('<I', raw, off, w)
        else:
            return None
    return bytes(raw), calls, segs, ro_ranges


def _wit_read_cstr(mem, addr, limit=256):
    out = bytearray()
    for k in range(limit):
        b = mem.get(addr + k)
        if b is None:
            return None
        if b == 0:
            return out.decode('ascii', errors='strict') if all(9 <= x <= 126 for x in out) else None
        out.append(b)
    return None


def _is_quiet_extern(cname, own, externs):
    if not externs or cname in own or cname in STANDARD or cname in NEVER:
        return False
    said = externs.get(cname, '')
    if not isinstance(said, str):
        return False
    s = said.strip()
    sl = s.lower()
    if sl.startswith('reads') or 'touches nothing' in sl:
        return True
    if s.startswith('{'):
        try:
            d = json.loads(s)
            c = d.get('contract', '') if isinstance(d, dict) else ''
            cl = c.strip().lower() if isinstance(c, str) else ''
            return cl.startswith('reads') or 'touches nothing' in cl
        except Exception:
            return False
    return False


def _arg_int_val(val, t):
    if not isinstance(val, int) or t not in SIZE or t[0] not in 'uib':
        return None
    n = 8 * SIZE[t]
    v = val & ((1 << n) - 1)
    return v - (1 << n) if t[0] == 'i' and (v >> (n - 1)) else v


def _patch_func_with_callees(obj, d, max_callees=4):
    elf = obj.elf
    segs, calls, ro_ranges = {}, {}, []
    data_map = {}
    placed_fns = {}
    code_ranges = []
    defs = {x.name: x for x in obj.defs}

    def place_sym(sym, add):
        name, _, section, value, _ = elf.syms[sym]
        if not 0 < section < 0xff00:
            return None, None, None
        at = value + add
        s = elf.sec[section]
        start = s[3] if elf.kind != 1 else 0
        lo, hi = elf.slice_bounds(section, at)[:2] if start <= at <= start + s[5] else (at, at)
        key = (section, lo)
        if key not in data_map:
            idx = len(data_map)
            base = WIT_DATA + 0x10000 * idx
            sec_name = elf.section(section)
            wr = bool(s[2] & 1) and not sec_name.startswith('.data.rel.ro')
            body = bytearray(elf.data(section, lo, hi - lo)) if s[1] != 8 and hi - lo <= 4096 and not (s[2] & 4) else bytearray(max(hi - lo, 1))
            data_map[key] = (base, body, wr, sec_name)
            if not wr and RO_SECTION.fullmatch(sec_name):
                ro_ranges.append((base, base + len(body), sec_name))
            segs[base] = body
            if s[1] != 8 and hi - lo <= 4096 and not (s[2] & 4):
                for roff, (rkind, rsym, radd) in sorted(elf.relocs.get(section, {}).items()):
                    if lo <= roff < hi and rkind == ABS64 and roff - lo + 8 <= len(body):
                        _, _, rsec, _, _ = elf.syms[rsym]
                        if 0 < rsec < 0xff00 and not (elf.sec[rsec][2] & 4):
                            taddr, _, _ = place_sym(rsym, radd)
                            if taddr is not None:
                                struct.pack_into('<Q', body, roff - lo, taddr)
        base, body, wr, sec_name = data_map[key]
        return base + (at - lo), wr, sec_name

    def place_fn(fn_def):
        if fn_def.name in placed_fns:
            return placed_fns[fn_def.name]
        if len(placed_fns) > max_callees or fn_def.size > 0x1000:
            return None
        base = WIT_BASE + 0x1000 * len(placed_fns)
        placed_fns[fn_def.name] = base
        raw = bytearray(elf.data(fn_def.section, fn_def.value, fn_def.size))
        rel = elf.relocs.get(fn_def.section, {})
        for off in range(0, fn_def.size - 3, 4):
            r = rel.get(fn_def.value + off)
            if r is None:
                continue
            kind, sym, add = r
            w, = struct.unpack_from('<I', raw, off)
            pc = base + off
            if kind in (CALL26, JUMP26):
                name, _, section, value, _ = elf.syms[sym]
                target_def = None
                if 0 < section < 0xff00:
                    target_def = obj.local_at(section, value + add)
                    name = target_def.name if target_def else ''
                elif name in defs:
                    target_def = defs[name]
                if target_def is not None and (target_def.name == fn_def.name or len(placed_fns) <= max_callees):
                    tbase = place_fn(target_def)
                    if tbase is not None:
                        imm26 = ((tbase - pc) >> 2) & 0x3ffffff
                        w = (w & 0xfc000000) | imm26
                        struct.pack_into('<I', raw, off, w)
                        continue
                if name:
                    calls[pc] = (name, w)
                continue
            addr, _, _ = place_sym(sym, add)
            if addr is None:
                return None
            if kind in (275, 276):
                imm = (addr >> 12) - (pc >> 12)
                w = (w & 0x9f00001f) | ((imm & 3) << 29) | (((imm >> 2) & 0x7ffff) << 5)
                struct.pack_into('<I', raw, off, w)
            elif kind == 277:
                w = (w & 0xffc003ff) | ((addr & 0xfff) << 10)
                struct.pack_into('<I', raw, off, w)
            elif kind in WIT_SCALE:
                imm12 = (addr & 0xfff) >> WIT_SCALE[kind]
                w = (w & 0xffc003ff) | (imm12 << 10)
                struct.pack_into('<I', raw, off, w)
            else:
                return None
        code_ranges.append((base, bytes(raw), fn_def.name))
        return base

    if place_fn(d) is None:
        return None
    main_code = next(body for base, body, _ in code_ranges if base == WIT_BASE)
    extra_code = [(base, body, name) for base, body, name in code_ranges if base != WIT_BASE]
    return main_code, calls, segs, ro_ranges, extra_code


def _wit_sim(code, calls, segs, ro_ranges, x0_args, d0_args, ptr_bufs, want, allow_malloc_zero=False, max_steps=260, entry_fp_mask=0, entry_gp_mask=0, extra_code=None, externs=None, own=None, main_name='', allow_null_entry=False):
    x = [0] * 31
    v = [0] * 32
    for i, val in enumerate(x0_args[:8]):
        x[i] = val & 0xffffffffffffffff
    for i, val in enumerate(d0_args[:8]):
        v[i] = val & 0xffffffffffffffff
    sp = WIT_SP
    pc = WIT_BASE
    nzcv = (False, False, False, False)
    mem = {}
    code_list = [(WIT_BASE, code, main_name)] + list(extra_code or ())
    code_starts = {base for base, _, _ in code_list}
    code_ends = {base + len(body): (base, name) for base, body, name in code_list}
    for base, body, _ in code_list:
        for off, b in enumerate(body):
            mem[base + off] = b
    for base, body in segs.items():
        for off, b in enumerate(body):
            mem[base + off] = b
    for base, body in ptr_bufs:
        for off, b in enumerate(body):
            mem[base + off] = b
    m = entry_gp_mask | (entry_fp_mask << 32)
    dgp = entry_gp_mask
    dfp = entry_fp_mask
    dnzcv = False
    undef_mem = set()
    allow_quiet_ext = want in ('freed', 'freed_twice', 'heap_unwritten', 'falls', 'brk', 'align', 'dangling')
    strict_def = want in ('freed_twice', 'null', 'freed', 'heap_unwritten', 'align', 'falls', 'dangling') or allow_quiet_ext or bool(extra_code)
    own_set = set(own or ())
    saved_mask = WIT_CALLEE_SAVED
    malloc_split = None
    heap_blocks = {}
    next_alloc = 0
    call_events = []
    call_stack = []
    had_malloc_null = False
    had_ext_quiet = False

    def is_gp_def(r, allow_sp=False):
        return True if r == 31 else bool((dgp >> r) & 1)

    def is_fp_def(r):
        return bool((dfp >> r) & 1)

    def set_gp_def(r, ok, allow_sp=False):
        nonlocal dgp
        if r == 31:
            return
        if ok:
            dgp |= 1 << r
        else:
            dgp &= ~(1 << r)

    def set_fp_def(r, ok):
        nonlocal dfp
        if ok:
            dfp |= 1 << r
        else:
            dfp &= ~(1 << r)

    def is_mem_def(addr, n):
        return not any(((addr + k) & 0xffffffffffffffff) in undef_mem for k in range(n))

    def mark_mem_def(addr, n, ok):
        for k in range(n):
            a = (addr + k) & 0xffffffffffffffff
            if ok:
                undef_mem.discard(a)
            else:
                undef_mem.add(a)

    def clobber_call(ret0_def=False):
        nonlocal dgp, dfp, dnzcv, m
        dgp &= saved_mask
        if ret0_def:
            dgp |= 1
        dfp = 0
        dnzcv = False
        m = (m & saved_mask) | (1 if ret0_def else 0)

    def rd_r(r, sf, allow_sp=False):
        val = sp if (r == 31 and allow_sp) else (0 if r == 31 else x[r])
        return _wit_mask(val, sf)

    def wr_r(r, val, sf, allow_sp=False, val_def=True):
        nonlocal sp, m
        val = _wit_mask(val, sf)
        if r == 31:
            if allow_sp:
                sp = val
        else:
            x[r] = val
            m |= 1 << r
            set_gp_def(r, val_def)

    def wr_f(r, val, val_def=True, set_m=True):
        nonlocal m
        v[r] = val & 0xffffffffffffffff
        if set_m:
            m |= 1 << (32 + r)
        set_fp_def(r, val_def)

    def use_m(*regs):
        nonlocal m
        if want != 'format':
            return
        for r in regs:
            if r < 31:
                m &= ~(1 << r)

    def rd_mem(addr, n):
        out = 0
        for k in range(n):
            b = mem.get((addr + k) & 0xffffffffffffffff)
            if b is None:
                return None
            out |= b << (8 * k)
        return out

    def wr_mem(addr, val, n, val_def=True):
        for k in range(n):
            mem[(addr + k) & 0xffffffffffffffff] = (val >> (8 * k)) & 0xff
        mark_mem_def(addr, n, val_def)

    def mark_heap_write(addr, n):
        if not heap_blocks or n <= 0:
            return
        for base, blk in heap_blocks.items():
            bsize, bfreed, wrmask = blk
            if bfreed:
                continue
            for k in range(n):
                a = (addr + k) & 0xffffffffffffffff
                if base <= a < base + bsize:
                    wrmask |= 1 << (a - base)
            blk[2] = wrmask

    def in_ro(addr, n):
        for lo, hi, sec in ro_ranges:
            if lo < addr + n and addr < hi:
                return (lo, hi, sec)
        return None

    def find_code(addr):
        for base, body, name in code_list:
            if base <= addr and addr + 4 <= base + len(body) and (addr - base) % 4 == 0:
                return base, body, name
        return None

    def check_mem(is_store, addr, elem_sz, total_len, rn, step, cur_pc, base_def, extra_def=True, store_regs=()):
        if strict_def and not (base_def and extra_def):
            return 'BAIL'
        if is_store and want == 'const_write':
            if ro := in_ro(addr, total_len):
                if extra_code:
                    loc_cur = find_code(cur_pc)
                    return ('const_write', step, cur_pc, ro[0], ro[1], ro[2], loc_cur[2] if loc_cur else main_name, loc_cur[0] if loc_cur else WIT_BASE)
                return ('const_write', step, cur_pc, ro[0], ro[1], ro[2])
        if want == 'null' and rn != 31 and (had_malloc_null or allow_null_entry) and addr < 4096:
            return ('null', step, cur_pc, elem_sz, addr, list(call_events))
        if want == 'align' and rn != 31 and elem_sz in (2, 4, 8) and (addr % elem_sz) != 0:
            return ('align', step, cur_pc, elem_sz, addr, list(call_events))
        if want == 'dangling':
            if is_store and elem_sz == 8 and (addr < WIT_SP - 0x4000 or addr >= WIT_SP):
                for sreg, sval, sdef in store_regs:
                    if sdef and sreg < 31 and (WIT_SP - 0x4000) <= sval < WIT_SP:
                        return ('dangling_store', step, cur_pc, addr, sval, sp, sreg, list(call_events))
            if rn != 31 and (WIT_SP - 0x4000) <= addr < sp:
                return ('dangling_below', step, cur_pc, addr, sp, list(call_events))
        if want == 'freed' and rn != 31:
            for base, (bsize, bfreed, _) in heap_blocks.items():
                if bfreed and addr < base + bsize and base < addr + total_len:
                    return ('freed', step, cur_pc, elem_sz, addr, base, bsize, list(call_events))
        if want == 'heap_unwritten' and not is_store and rn != 31:
            for base, (bsize, bfreed, wrmask) in heap_blocks.items():
                if not bfreed:
                    for k in range(total_len):
                        a = (addr + k) & 0xffffffffffffffff
                        if base <= a < base + bsize and not ((wrmask >> (a - base)) & 1):
                            return ('heap_unwritten', step, cur_pc, total_len, addr, base, bsize, wrmask, list(call_events))
        if is_store:
            mark_heap_write(addr, total_len)
        return None

    for step in range(max_steps):
        if want == 'falls' and pc in code_ends:
            ebase, ename = code_ends[pc]
            return ('falls', step, pc, ename, ebase, list(call_events))
        loc = find_code(pc)
        if loc is None:
            return None
        cbase, cbody, cname_fn = loc
        w, = struct.unpack_from('<I', cbody, pc - cbase)
        if (w & 0xffe0001f) == 0xd4200000:
            imm = (w >> 5) & 0xffff
            if want == 'brk':
                if extra_code or had_ext_quiet or any(ev[0] != 'malloc_null' for ev in call_events):
                    return ('brk', step, pc, imm, w, malloc_split, cname_fn, cbase, list(call_events))
                return ('brk', step, pc, imm, w, malloc_split)
            return None
        if pc in calls:
            cname, cw = calls[pc]
            if want == 'format' and cname in WIT_PRINTER_FMT:
                fx = WIT_PRINTER_FMT[cname]
                fmt_addr = x[fx]
                fmt_str = _wit_read_cstr(mem, fmt_addr)
                ro = in_ro(fmt_addr, 1)
                if fmt_str is not None and ro is not None:
                    needs = _wit_fmt_needs(fmt_str)
                    if needs is not None:
                        for kind, idx in needs:
                            if kind == 'f' and idx < 8:
                                bit = 32 + idx
                                if not ((m >> bit) & 1):
                                    return ('format', step, pc, fx, fmt_addr, bit, cname, ro[2])
                            elif kind in ('g', 's'):
                                reg = fx + 1 + idx
                                if reg < 8:
                                    if not ((m >> reg) & 1):
                                        return ('format', step, pc, fx, fmt_addr, reg, cname, ro[2])
                                    if kind == 's' and is_gp_def(reg) and x[reg] == 0:
                                        return ('format_null', step, pc, fx, fmt_addr, reg, cname, ro[2])
                return None
            if want == 'brk' and allow_malloc_zero and cname == 'malloc' and malloc_split is None:
                call_events.append(('malloc_null', step, pc, cw, pc + 4))
                malloc_split = (step, pc, cw, pc + 4)
                x[0] = 0
                clobber_call(ret0_def=True)
                if not (extra_code or had_ext_quiet):
                    m |= 0x100000001
                pc += 4
                continue
            if want == 'null' and cname == 'malloc':
                if not is_gp_def(0):
                    return None
                size = x[0]
                if not (size <= WIT_MAX_ALLOC and (size > 0 or allow_malloc_zero)):
                    return None
                call_events.append(('malloc_null', step, pc, cw, pc + 4))
                had_malloc_null = True
                x[0] = 0
                clobber_call(ret0_def=True)
                pc += 4
                continue
            if want in ('freed_twice', 'freed', 'heap_unwritten') and cname == 'malloc':
                if not is_gp_def(0):
                    return None
                size = x[0]
                if not (0 < size <= WIT_MAX_ALLOC) or next_alloc >= WIT_HEAP_MAX:
                    return None
                base = WIT_HEAP + WIT_HEAP_STRIDE * next_alloc
                next_alloc += 1
                heap_blocks[base] = [size, False, 0]
                for k in range(size):
                    mem[base + k] = 0
                    undef_mem.add(base + k)
                call_events.append(('malloc_ok', step, pc, cw, pc + 4, base, size))
                x[0] = base
                clobber_call(ret0_def=True)
                pc += 4
                continue
            if want == 'heap_unwritten' and cname == 'calloc':
                if not (is_gp_def(0) and is_gp_def(1)):
                    return None
                total = x[0] * x[1]
                if not (0 < total <= WIT_MAX_ALLOC) or next_alloc >= WIT_HEAP_MAX:
                    return None
                base = WIT_HEAP + WIT_HEAP_STRIDE * next_alloc
                next_alloc += 1
                heap_blocks[base] = [total, False, (1 << total) - 1]
                for k in range(total):
                    mem[base + k] = 0
                    undef_mem.discard(base + k)
                call_events.append(('calloc_ok', step, pc, cw, pc + 4, base, total))
                x[0] = base
                clobber_call(ret0_def=True)
                pc += 4
                continue
            if want == 'heap_unwritten' and cname == 'memset':
                if not (is_gp_def(0) and is_gp_def(1) and is_gp_def(2)):
                    return None
                dst, val, n = x[0], x[1] & 0xff, x[2]
                if n > WIT_MAX_ALLOC:
                    return None
                inside = any(not blk[1] and base <= dst and dst + n <= base + blk[0] for base, blk in heap_blocks.items())
                if not inside:
                    return None
                for k in range(n):
                    mem[dst + k] = val
                    undef_mem.discard(dst + k)
                mark_heap_write(dst, n)
                call_events.append(('memset', step, pc, cw, pc + 4, dst, val, n))
                x[0] = dst
                clobber_call(ret0_def=True)
                pc += 4
                continue
            if want in ('freed_twice', 'freed', 'heap_unwritten') and cname == 'realloc':
                if not (is_gp_def(0) and is_gp_def(1)):
                    return None
                old_ptr, new_size = x[0], x[1]
                if not (0 < new_size <= WIT_MAX_ALLOC) or next_alloc >= WIT_HEAP_MAX:
                    return None
                if old_ptr == 0:
                    new_base = WIT_HEAP + WIT_HEAP_STRIDE * next_alloc
                    next_alloc += 1
                    heap_blocks[new_base] = [new_size, False, 0]
                    for k in range(new_size):
                        mem[new_base + k] = 0
                        undef_mem.add(new_base + k)
                    call_events.append(('malloc_ok', step, pc, cw, pc + 4, new_base, new_size))
                    x[0] = new_base
                    clobber_call(ret0_def=True)
                    pc += 4
                    continue
                if old_ptr not in heap_blocks or heap_blocks[old_ptr][1]:
                    return None
                old_size, _, old_wrmask = heap_blocks[old_ptr]
                copy_n = min(old_size, new_size)
                new_base = WIT_HEAP + WIT_HEAP_STRIDE * next_alloc
                next_alloc += 1
                new_wrmask = old_wrmask & ((1 << copy_n) - 1)
                heap_blocks[new_base] = [new_size, False, new_wrmask]
                for k in range(new_size):
                    if k < copy_n:
                        mem[new_base + k] = mem.get(old_ptr + k, 0)
                        if (old_ptr + k) in undef_mem:
                            undef_mem.add(new_base + k)
                        else:
                            undef_mem.discard(new_base + k)
                    else:
                        mem[new_base + k] = 0
                        undef_mem.add(new_base + k)
                heap_blocks[old_ptr][1] = True
                call_events.append(('realloc_ok', step, pc, cw, pc + 4, old_ptr, new_base, new_size, copy_n))
                x[0] = new_base
                clobber_call(ret0_def=True)
                pc += 4
                continue
            if want == 'heap_unwritten' and cname == 'strlen':
                if not is_gp_def(0):
                    return None
                p = x[0]
                matched = False
                for base, (bsize, bfreed, wrmask) in heap_blocks.items():
                    if not bfreed and base <= p < base + bsize:
                        matched = True
                        a = p
                        while a < base + bsize:
                            if not ((wrmask >> (a - base)) & 1):
                                return ('heap_unwritten', step, pc, 0, a, base, bsize, wrmask, list(call_events))
                            if mem.get(a) == 0:
                                x[0] = a - p
                                clobber_call(ret0_def=True)
                                pc += 4
                                break
                            a += 1
                        else:
                            return None
                        break
                if matched:
                    continue
                return None
            if want == 'brk' and cname in ('memset', 'memcpy'):
                if not (is_gp_def(0) and is_gp_def(1) and is_gp_def(2)):
                    return None
                dst, arg1, n = x[0], x[1], x[2]
                if n > WIT_MAX_ALLOC or dst + n > (1 << 64) or in_ro(dst, n):
                    return None
                if cname == 'memset':
                    val = arg1 & 0xff
                    for k in range(n):
                        mem[dst + k] = val
                        undef_mem.discard(dst + k)
                    mark_heap_write(dst, n)
                    call_events.append(('memset', step, pc, cw, pc + 4, dst, val, n))
                else:
                    src = arg1
                    if src + n > (1 << 64) or (n > 0 and dst < src + n and src < dst + n):
                        return None
                    if any((src + k) not in mem for k in range(n)):
                        return None
                    buf = [mem[src + k] for k in range(n)]
                    ud = [(src + k) in undef_mem for k in range(n)]
                    for k in range(n):
                        mem[dst + k] = buf[k]
                        if ud[k]:
                            undef_mem.add(dst + k)
                        else:
                            undef_mem.discard(dst + k)
                    mark_heap_write(dst, n)
                    call_events.append(('memcpy', step, pc, cw, pc + 4, dst, src, n))
                x[0] = dst
                clobber_call(ret0_def=True)
                pc += 4
                continue
            if want in ('freed_twice', 'freed', 'heap_unwritten') and cname == 'free':
                if not is_gp_def(0):
                    return None
                base = x[0]
                if base == 0:
                    call_events.append(('free', step, pc, cw, pc + 4, 0))
                    clobber_call(ret0_def=False)
                    pc += 4
                    continue
                if want == 'freed_twice':
                    if sp <= base < WIT_SP:
                        return ('freed_twice', step, pc, cw, base, list(call_events), 'stack', 0)
                    for hbase, (hsize, _, _) in heap_blocks.items():
                        if hbase < base < hbase + hsize:
                            return ('freed_twice', step, pc, cw, hbase, list(call_events), 'interior', hsize)
                if base not in heap_blocks:
                    return None
                blk = heap_blocks[base]
                if blk[1]:
                    if want == 'freed_twice':
                        return ('freed_twice', step, pc, cw, base, list(call_events))
                    return None
                blk[1] = True
                call_events.append(('free', step, pc, cw, pc + 4, base))
                clobber_call(ret0_def=False)
                pc += 4
                continue
            if allow_quiet_ext and _is_quiet_extern(cname, own_set, externs):
                had_ext_quiet = True
                call_events.append(('ext_quiet', step, pc, cw, pc + 4, cname))
                clobber_call(ret0_def=False)
                pc += 4
                continue
            return None
        if w == 0xd65f03c0:
            if call_stack:
                ret_pc = call_stack.pop()
                if is_gp_def(30) and x[30] == ret_pc:
                    pc = ret_pc
                    continue
                return None
            if want == 'dangling' and is_gp_def(0) and (WIT_SP - 0x4000) <= x[0] < WIT_SP:
                return ('dangling_ret', step, pc, x[0], sp, list(call_events))
            return None
        if (w & 0xfffffc1f) == 0xd63f0000:
            rn = (w >> 5) & 31
            if strict_def and not is_gp_def(rn):
                return None
            target = rd_r(rn, 1)
            if target in code_starts:
                call_stack.append((pc + 4) & 0xffffffffffffffff)
                wr_r(30, (pc + 4) & 0xffffffffffffffff, 1, val_def=True)
                pc = target
                continue
            return None
        if (w >> 26) == 0b100101:
            target = (pc + 4 * _wit_sext(w & 0x3ffffff, 26)) & 0xffffffffffffffff
            if target in code_starts:
                call_stack.append((pc + 4) & 0xffffffffffffffff)
                wr_r(30, (pc + 4) & 0xffffffffffffffff, 1, val_def=True)
                pc = target
                continue
            return None
        if (w >> 26) == 0b000101:
            pc = (pc + 4 * _wit_sext(w & 0x3ffffff, 26)) & 0xffffffffffffffff
            continue
        if (w & 0xff000010) == 0x54000000:
            if strict_def and not dnzcv:
                return None
            if _wit_cond(w & 0xf, nzcv):
                pc = (pc + 4 * _wit_sext((w >> 5) & 0x7ffff, 19)) & 0xffffffffffffffff
            else:
                pc += 4
            continue
        if (w & 0x7e000000) == 0x34000000:
            sf, op, rt = (w >> 31) & 1, (w >> 24) & 1, w & 31
            if strict_def and not is_gp_def(rt):
                return None
            zero = rd_r(rt, sf) == 0
            use_m(rt)
            if (zero if op == 0 else not zero):
                pc = (pc + 4 * _wit_sext((w >> 5) & 0x7ffff, 19)) & 0xffffffffffffffff
            else:
                pc += 4
            continue
        if (w & 0x7e000000) == 0x36000000:
            op = (w >> 24) & 1
            bit = (((w >> 31) & 1) << 5) | ((w >> 19) & 0x1f)
            rt = w & 31
            if strict_def and not is_gp_def(rt):
                return None
            bval = (rd_r(rt, 1) >> bit) & 1
            use_m(rt)
            if bval == op:
                pc = (pc + 4 * _wit_sext((w >> 5) & 0x3fff, 14)) & 0xffffffffffffffff
            else:
                pc += 4
            continue
        if (w & 0x1f000000) == 0x10000000:
            op, rd = (w >> 31) & 1, w & 31
            imm = _wit_sext((((w >> 5) & 0x7ffff) << 2) | ((w >> 29) & 3), 21)
            val = ((pc & ~0xfff) + (imm << 12)) if op else (pc + imm)
            wr_r(rd, val, 1, val_def=True)
            pc += 4
            continue
        if (w & 0x1f800000) == 0x11000000:
            sf, op, sflag, sh = (w >> 31) & 1, (w >> 30) & 1, (w >> 29) & 1, (w >> 22) & 1
            imm = ((w >> 10) & 0xfff) << (12 if sh else 0)
            rn, rd = (w >> 5) & 31, w & 31
            ok = is_gp_def(rn, allow_sp=True)
            a = rd_r(rn, sf, allow_sp=True)
            b = (~imm if op else imm)
            r, f = _wit_nzcv_add(a, b, op, sf)
            use_m(rn)
            if sflag:
                nzcv = f
                dnzcv = ok
                wr_r(rd, r, sf, allow_sp=False, val_def=ok)
            else:
                wr_r(rd, r, sf, allow_sp=True, val_def=ok)
            pc += 4
            continue
        if (w & 0x1f200000) == 0x0b000000:
            sf, op, sflag = (w >> 31) & 1, (w >> 30) & 1, (w >> 29) & 1
            shift, rm, imm6, rn, rd = (w >> 22) & 3, (w >> 16) & 31, (w >> 10) & 0x3f, (w >> 5) & 31, w & 31
            ok = is_gp_def(rn) and is_gp_def(rm)
            a, b = rd_r(rn, sf), rd_r(rm, sf)
            if shift == 0:
                b = _wit_mask(b << imm6, sf)
            elif shift == 1:
                b = b >> imm6
            elif shift == 2:
                b = _wit_mask(_wit_sext(b, 64 if sf else 32) >> imm6, sf)
            else:
                return None
            r, f = _wit_nzcv_add(a, (~b if op else b), op, sf)
            use_m(rn, rm)
            if sflag:
                nzcv = f
                dnzcv = ok
            wr_r(rd, r, sf, val_def=ok)
            pc += 4
            continue
        if (w & 0x1fe00000) == 0x0b200000:
            sf, op, sflag = (w >> 31) & 1, (w >> 30) & 1, (w >> 29) & 1
            rm, opt, imm3, rn, rd = (w >> 16) & 31, (w >> 13) & 7, (w >> 10) & 7, (w >> 5) & 31, w & 31
            ok = is_gp_def(rn, allow_sp=True) and is_gp_def(rm)
            a = rd_r(rn, sf, allow_sp=True)
            b = rd_r(rm, 1 if opt in (3, 7) else 0)
            if opt == 0:
                b &= 0xff
            elif opt == 1:
                b &= 0xffff
            elif opt == 2:
                b &= 0xffffffff
            elif opt == 4:
                b = _wit_mask(_wit_sext(b & 0xff, 8), sf)
            elif opt == 5:
                b = _wit_mask(_wit_sext(b & 0xffff, 16), sf)
            elif opt == 6:
                b = _wit_mask(_wit_sext(b & 0xffffffff, 32), sf)
            b = _wit_mask(b << imm3, sf)
            r, f = _wit_nzcv_add(a, (~b if op else b), op, sf)
            use_m(rn, rm)
            if sflag:
                nzcv = f
                dnzcv = ok
                wr_r(rd, r, sf, allow_sp=False, val_def=ok)
            else:
                wr_r(rd, r, sf, allow_sp=True, val_def=ok)
            pc += 4
            continue
        if (w & 0x1f800000) == 0x12000000:
            sf, opc, N = (w >> 31) & 1, (w >> 29) & 3, (w >> 22) & 1
            immr, imms, rn, rd = (w >> 16) & 0x3f, (w >> 10) & 0x3f, (w >> 5) & 31, w & 31
            imm = _wit_bitmask(sf, N, immr, imms)
            if imm is None:
                return None
            ok = is_gp_def(rn)
            a = rd_r(rn, sf)
            if opc == 0:
                r = a & imm
            elif opc == 1:
                r = a | imm
            elif opc == 2:
                r = a ^ imm
            else:
                r = a & imm
                bits = 64 if sf else 32
                nzcv = (bool(r & (1 << (bits - 1))), r == 0, False, False)
                dnzcv = ok
            use_m(rn)
            wr_r(rd, r, sf, allow_sp=(opc != 3), val_def=ok)
            pc += 4
            continue
        if (w & 0x1f800000) == 0x12800000:
            sf, opc, hw, imm16, rd = (w >> 31) & 1, (w >> 29) & 3, (w >> 21) & 3, (w >> 5) & 0xffff, w & 31
            sh = hw * 16
            if opc == 0:
                r = _wit_mask(~(imm16 << sh), sf)
                ok = True
            elif opc == 2:
                r = _wit_mask(imm16 << sh, sf)
                ok = True
            elif opc == 3:
                r = _wit_mask((rd_r(rd, sf) & ~(0xffff << sh)) | (imm16 << sh), sf)
                ok = is_gp_def(rd)
            else:
                return None
            wr_r(rd, r, sf, val_def=ok)
            pc += 4
            continue
        if (w & 0x1f800000) == 0x13000000:
            sf, opc, N = (w >> 31) & 1, (w >> 29) & 3, (w >> 22) & 1
            immr, imms, rn, rd = (w >> 16) & 0x3f, (w >> 10) & 0x3f, (w >> 5) & 31, w & 31
            bits = 64 if sf else 32
            ok = is_gp_def(rn)
            src = rd_r(rn, sf)
            if opc == 2:
                if imms >= immr:
                    r = (src >> immr) & ((1 << (imms - immr + 1)) - 1)
                else:
                    r = (src & ((1 << (imms + 1)) - 1)) << (bits - immr)
                use_m(rn)
                wr_r(rd, r, sf, val_def=ok)
                pc += 4
                continue
            if opc == 0:
                if imms >= immr:
                    r = _wit_sext((src >> immr) & ((1 << (imms - immr + 1)) - 1), imms - immr + 1)
                else:
                    r = _wit_sext(src & ((1 << (imms + 1)) - 1), imms + 1) << (bits - immr)
                use_m(rn)
                wr_r(rd, r, sf, val_def=ok)
                pc += 4
                continue
            return None
        if (w & 0x1f000000) == 0x0a000000:
            sf, opc, shift, N = (w >> 31) & 1, (w >> 29) & 3, (w >> 22) & 3, (w >> 21) & 1
            rm, imm6, rn, rd = (w >> 16) & 31, (w >> 10) & 0x3f, (w >> 5) & 31, w & 31
            ok = is_gp_def(rn) and is_gp_def(rm)
            a, b = rd_r(rn, sf), rd_r(rm, sf)
            if shift == 0:
                b = _wit_mask(b << imm6, sf)
            elif shift == 1:
                b = b >> imm6
            elif shift == 2:
                b = _wit_mask(_wit_sext(b, 64 if sf else 32) >> imm6, sf)
            else:
                return None
            if N:
                b = _wit_mask(~b, sf)
            if opc == 0:
                r = a & b
            elif opc == 1:
                r = a | b
            elif opc == 2:
                r = a ^ b
            else:
                r = a & b
                bits = 64 if sf else 32
                nzcv = (bool(r & (1 << (bits - 1))), r == 0, False, False)
                dnzcv = ok
            use_m(rn, rm)
            wr_r(rd, r, sf, val_def=ok)
            pc += 4
            continue
        if (w & 0x3fe00410) == 0x3a400000:
            sf, is_sub = (w >> 31) & 1, (w >> 30) & 1
            op2, cc, is_imm, rn, nz = (w >> 16) & 31, (w >> 12) & 0xf, (w >> 11) & 1, (w >> 5) & 31, w & 0xf
            if _wit_cond(cc, nzcv):
                a = rd_r(rn, sf)
                b = op2 if is_imm else rd_r(op2, sf)
                _, nzcv = _wit_nzcv_add(a, (~b if is_sub else b), is_sub, sf)
                dnzcv = dnzcv and is_gp_def(rn) and (True if is_imm else is_gp_def(op2))
            else:
                nzcv = (bool(nz & 8), bool(nz & 4), bool(nz & 2), bool(nz & 1))
            if is_imm:
                use_m(rn)
            else:
                use_m(rn, op2)
            pc += 4
            continue
        if (w & 0x1fe00000) == 0x1a800000:
            sf, op, op2 = (w >> 31) & 1, (w >> 30) & 1, (w >> 10) & 3
            rm, cc, rn, rd = (w >> 16) & 31, (w >> 12) & 0xf, (w >> 5) & 31, w & 31
            if _wit_cond(cc, nzcv):
                r = rd_r(rn, sf)
                ok = dnzcv and is_gp_def(rn)
            else:
                r = rd_r(rm, sf)
                ok = dnzcv and is_gp_def(rm)
                if op == 0 and op2 == 1:
                    r = _wit_mask(r + 1, sf)
                elif op == 1 and op2 == 0:
                    r = _wit_mask(~r, sf)
                elif op == 1 and op2 == 1:
                    r = _wit_mask(-r, sf)
            use_m(rn, rm)
            wr_r(rd, r, sf, val_def=ok)
            pc += 4
            continue
        if (w & 0x7fff0000) == 0x5ac00000:
            sf, opc, rn, rd = (w >> 31) & 1, (w >> 10) & 0x3f, (w >> 5) & 31, w & 31
            bits = 64 if sf else 32
            ok = is_gp_def(rn)
            a = rd_r(rn, sf)
            if opc == 4:
                r = bits - a.bit_length()
            elif opc == 0:
                r = 0
                for bi in range(bits):
                    if (a >> bi) & 1:
                        r |= 1 << (bits - 1 - bi)
            else:
                return None
            use_m(rn)
            wr_r(rd, r, sf, val_def=ok)
            pc += 4
            continue
        if (w & 0x5fe00000) == 0x1ac00000:
            sf, rm, opc, rn, rd = (w >> 31) & 1, (w >> 16) & 31, (w >> 10) & 0x3f, (w >> 5) & 31, w & 31
            bits = 64 if sf else 32
            ok = is_gp_def(rn) and is_gp_def(rm)
            a, b = rd_r(rn, sf), rd_r(rm, sf)
            if opc == 8:
                r = _wit_mask(a << (b & (bits - 1)), sf)
            elif opc == 9:
                r = a >> (b & (bits - 1))
            elif opc == 10:
                r = _wit_mask(_wit_sext(a, bits) >> (b & (bits - 1)), sf)
            elif opc == 11:
                sh = b & (bits - 1)
                r = a if sh == 0 else _wit_mask((a >> sh) | (a << (bits - sh)), sf)
            elif opc == 2:
                r = 0 if b == 0 else a // b
            elif opc == 3:
                sa, sb = _wit_sext(a, bits), _wit_sext(b, bits)
                if sb == 0:
                    r = 0
                elif sa == -(1 << (bits - 1)) and sb == -1:
                    r = a
                else:
                    q = abs(sa) // abs(sb)
                    r = _wit_mask(-q if (sa < 0) ^ (sb < 0) else q, sf)
            else:
                return None
            use_m(rn, rm)
            wr_r(rd, r, sf, val_def=ok)
            pc += 4
            continue
        if (w & 0x7f800000) == 0x1b000000:
            sf, op31, o0 = (w >> 31) & 1, (w >> 21) & 7, (w >> 15) & 1
            rm, ra, rn, rd = (w >> 16) & 31, (w >> 10) & 31, (w >> 5) & 31, w & 31
            if op31 == 0:
                ok = is_gp_def(rn) and is_gp_def(rm) and is_gp_def(ra)
                p = rd_r(rn, sf) * rd_r(rm, sf)
                r = rd_r(ra, sf) - p if o0 else rd_r(ra, sf) + p
                use_m(rn, rm, ra)
                wr_r(rd, r, sf, val_def=ok)
                pc += 4
                continue
            if sf and op31 == 1:
                ok = is_gp_def(rn) and is_gp_def(rm) and is_gp_def(ra)
                p = _wit_sext(rd_r(rn, 0), 32) * _wit_sext(rd_r(rm, 0), 32)
                r = rd_r(ra, 1) - p if o0 else rd_r(ra, 1) + p
                use_m(rn, rm, ra)
                wr_r(rd, r, 1, val_def=ok)
                pc += 4
                continue
            if sf and op31 == 5:
                ok = is_gp_def(rn) and is_gp_def(rm) and is_gp_def(ra)
                p = rd_r(rn, 0) * rd_r(rm, 0)
                r = rd_r(ra, 1) - p if o0 else rd_r(ra, 1) + p
                use_m(rn, rm, ra)
                wr_r(rd, r, 1, val_def=ok)
                pc += 4
                continue
            if sf and op31 == 2 and o0 == 0:
                ok = is_gp_def(rn) and is_gp_def(rm)
                p = _wit_sext(rd_r(rn, 1), 64) * _wit_sext(rd_r(rm, 1), 64)
                use_m(rn, rm)
                wr_r(rd, (p >> 64) & 0xffffffffffffffff, 1, val_def=ok)
                pc += 4
                continue
            return None
        if (w & 0x3e000000) == 0x28000000:
            opc, L, mode = (w >> 30) & 3, (w >> 22) & 1, (w >> 23) & 3
            if opc not in (0, 2) or mode not in (1, 2, 3):
                return None
            sz = 8 if opc == 2 else 4
            imm = _wit_sext((w >> 15) & 0x7f, 7) * sz
            rt2, rn, rt = (w >> 10) & 31, (w >> 5) & 31, w & 31
            bdef = is_gp_def(rn, allow_sp=True)
            base = rd_r(rn, 1, allow_sp=True)
            addr = (base + imm) & 0xffffffffffffffff if mode in (2, 3) else base
            sregs = () if L else ((rt, rd_r(rt, opc == 2), is_gp_def(rt)), (rt2, rd_r(rt2, opc == 2), is_gp_def(rt2)))
            hit = check_mem(not L, addr, sz, 2 * sz, rn, step, pc, bdef, store_regs=sregs)
            if hit == 'BAIL':
                return None
            if hit is not None:
                return hit
            if L:
                a = rd_mem(addr, sz)
                b = rd_mem(addr + sz, sz)
                if a is None or b is None:
                    return None
                wr_r(rt, a, opc == 2, val_def=is_mem_def(addr, sz))
                wr_r(rt2, b, opc == 2, val_def=is_mem_def(addr + sz, sz))
            else:
                wr_mem(addr, rd_r(rt, opc == 2), sz, val_def=is_gp_def(rt))
                wr_mem(addr + sz, rd_r(rt2, opc == 2), sz, val_def=is_gp_def(rt2))
            if mode in (1, 3):
                wr_r(rn, (base + imm) & 0xffffffffffffffff, 1, allow_sp=True, val_def=bdef)
            pc += 4
            continue
        if (w & 0x3b000000) == 0x39000000:
            size, opc = (w >> 30) & 3, (w >> 22) & 3
            sz = 1 << size
            imm = ((w >> 10) & 0xfff) << size
            rn, rt = (w >> 5) & 31, w & 31
            bdef = is_gp_def(rn, allow_sp=True)
            addr = (rd_r(rn, 1, allow_sp=True) + imm) & 0xffffffffffffffff
            sregs = ((rt, rd_r(rt, size == 3), is_gp_def(rt)),) if opc == 0 else ()
            hit = check_mem(opc == 0, addr, sz, sz, rn, step, pc, bdef, store_regs=sregs)
            if hit == 'BAIL':
                return None
            if hit is not None:
                return hit
            if opc == 0:
                wr_mem(addr, rd_r(rt, size == 3), sz, val_def=is_gp_def(rt))
            elif opc == 1:
                val = rd_mem(addr, sz)
                if val is None:
                    return None
                wr_r(rt, val, size == 3, val_def=is_mem_def(addr, sz))
            elif opc in (2, 3):
                val = rd_mem(addr, sz)
                if val is None:
                    return None
                wr_r(rt, _wit_sext(val, 8 * sz), opc == 2, val_def=is_mem_def(addr, sz))
            pc += 4
            continue
        if (w & 0x3b200000) == 0x38000000:
            size, opc, mode = (w >> 30) & 3, (w >> 22) & 3, (w >> 10) & 3
            if mode not in (0, 1, 3):
                return None
            sz = 1 << size
            imm = _wit_sext((w >> 12) & 0x1ff, 9)
            rn, rt = (w >> 5) & 31, w & 31
            bdef = is_gp_def(rn, allow_sp=True)
            base = rd_r(rn, 1, allow_sp=True)
            addr = (base + imm) & 0xffffffffffffffff if mode in (0, 3) else base
            sregs = ((rt, rd_r(rt, size == 3), is_gp_def(rt)),) if opc == 0 else ()
            hit = check_mem(opc == 0, addr, sz, sz, rn, step, pc, bdef, store_regs=sregs)
            if hit == 'BAIL':
                return None
            if hit is not None:
                return hit
            if opc == 0:
                wr_mem(addr, rd_r(rt, size == 3), sz, val_def=is_gp_def(rt))
            elif opc == 1:
                val = rd_mem(addr, sz)
                if val is None:
                    return None
                wr_r(rt, val, size == 3, val_def=is_mem_def(addr, sz))
            elif opc in (2, 3):
                val = rd_mem(addr, sz)
                if val is None:
                    return None
                wr_r(rt, _wit_sext(val, 8 * sz), opc == 2, val_def=is_mem_def(addr, sz))
            if mode in (1, 3):
                wr_r(rn, (base + imm) & 0xffffffffffffffff, 1, allow_sp=True, val_def=bdef)
            pc += 4
            continue
        if (w & 0x3b200c00) == 0x38200800:
            size, opc = (w >> 30) & 3, (w >> 22) & 3
            rm, opt, S, rn, rt = (w >> 16) & 31, (w >> 13) & 7, (w >> 12) & 1, (w >> 5) & 31, w & 31
            sz = 1 << size
            bdef = is_gp_def(rn, allow_sp=True)
            edef = is_gp_def(rm)
            off = rd_r(rm, 1 if opt == 3 else 0)
            if opt == 2:
                off &= 0xffffffff
            elif opt == 6:
                off = _wit_sext(off & 0xffffffff, 32)
            elif opt != 3:
                return None
            if S:
                off <<= size
            addr = (rd_r(rn, 1, allow_sp=True) + off) & 0xffffffffffffffff
            sregs = ((rt, rd_r(rt, size == 3), is_gp_def(rt)),) if opc == 0 else ()
            hit = check_mem(opc == 0, addr, sz, sz, rn, step, pc, bdef, edef, store_regs=sregs)
            if hit == 'BAIL':
                return None
            if hit is not None:
                return hit
            if opc == 0:
                wr_mem(addr, rd_r(rt, size == 3), sz, val_def=is_gp_def(rt))
            elif opc == 1:
                val = rd_mem(addr, sz)
                if val is None:
                    return None
                wr_r(rt, val, size == 3, val_def=is_mem_def(addr, sz))
            elif opc in (2, 3):
                val = rd_mem(addr, sz)
                if val is None:
                    return None
                wr_r(rt, _wit_sext(val, 8 * sz), opc == 2, val_def=is_mem_def(addr, sz))
            pc += 4
            continue
        if (w & 0xffc00000) == 0xfd000000:
            imm = ((w >> 10) & 0xfff) * 8
            rn, rt = (w >> 5) & 31, w & 31
            bdef = is_gp_def(rn, allow_sp=True)
            addr = (rd_r(rn, 1, allow_sp=True) + imm) & 0xffffffffffffffff
            hit = check_mem(True, addr, 8, 8, rn, step, pc, bdef)
            if hit == 'BAIL':
                return None
            if hit is not None:
                return hit
            wr_mem(addr, v[rt], 8, val_def=is_fp_def(rt))
            pc += 4
            continue
        if (w & 0xffc00000) == 0xfd400000:
            imm = ((w >> 10) & 0xfff) * 8
            rn, rt = (w >> 5) & 31, w & 31
            bdef = is_gp_def(rn, allow_sp=True)
            addr = (rd_r(rn, 1, allow_sp=True) + imm) & 0xffffffffffffffff
            hit = check_mem(False, addr, 8, 8, rn, step, pc, bdef)
            if hit == 'BAIL':
                return None
            if hit is not None:
                return hit
            val = rd_mem(addr, 8)
            if val is None:
                return None
            wr_f(rt, val, val_def=is_mem_def(addr, 8))
            pc += 4
            continue
        if (w & 0xffc00000) == 0xbd000000:
            imm = ((w >> 10) & 0xfff) * 4
            rn, rt = (w >> 5) & 31, w & 31
            bdef = is_gp_def(rn, allow_sp=True)
            addr = (rd_r(rn, 1, allow_sp=True) + imm) & 0xffffffffffffffff
            hit = check_mem(True, addr, 4, 4, rn, step, pc, bdef)
            if hit == 'BAIL':
                return None
            if hit is not None:
                return hit
            wr_mem(addr, v[rt] & 0xffffffff, 4, val_def=is_fp_def(rt))
            pc += 4
            continue
        if (w & 0xffc00000) == 0xbd400000:
            imm = ((w >> 10) & 0xfff) * 4
            rn, rt = (w >> 5) & 31, w & 31
            bdef = is_gp_def(rn, allow_sp=True)
            addr = (rd_r(rn, 1, allow_sp=True) + imm) & 0xffffffffffffffff
            hit = check_mem(False, addr, 4, 4, rn, step, pc, bdef)
            if hit == 'BAIL':
                return None
            if hit is not None:
                return hit
            val = rd_mem(addr, 4)
            if val is None:
                return None
            wr_f(rt, val, val_def=is_mem_def(addr, 4))
            pc += 4
            continue
        if w == 0x2f00e402 or (w & 0xfff8fc1f) == 0x2f00e400:
            wr_f(w & 31, 0, val_def=True)
            pc += 4
            continue
        if (w & 0xfffffc00) == 0x9e670000:
            rn = (w >> 5) & 31
            wr_f(w & 31, rd_r(rn, 1), val_def=is_gp_def(rn))
            pc += 4
            continue
        if (w & 0xfffffc00) == 0x1e270000:
            rn = (w >> 5) & 31
            wr_f(w & 31, rd_r(rn, 0), val_def=is_gp_def(rn))
            pc += 4
            continue
        if (w & 0xfffffc00) == 0x1e260000:
            rn = (w >> 5) & 31
            wr_r(w & 31, v[rn] & 0xffffffff, 0, val_def=is_fp_def(rn))
            pc += 4
            continue
        if (w & 0xfffffc00) == 0x9e660000:
            rn = (w >> 5) & 31
            wr_r(w & 31, v[rn], 1, val_def=is_fp_def(rn))
            pc += 4
            continue
        if (w & 0xfffffc00) == 0x1e204000:
            rn = (w >> 5) & 31
            wr_f(w & 31, v[rn] & 0xffffffff, val_def=is_fp_def(rn))
            pc += 4
            continue
        if (w & 0xfffffc00) == 0x1e604000:
            rn = (w >> 5) & 31
            wr_f(w & 31, v[rn], val_def=is_fp_def(rn))
            pc += 4
            continue
        if (w & 0xfffffc00) == 0x1e22c000:
            rn = (w >> 5) & 31
            wr_f(w & 31, _wit_f64_to_u(_wit_f32_bits(v[rn])), val_def=is_fp_def(rn), set_m=(want != 'format'))
            pc += 4
            continue
        if (w & 0xfffffc00) == 0x1e624000:
            rn = (w >> 5) & 31
            wr_f(w & 31, _wit_f32_to_u(_wit_f64_bits(v[rn])), val_def=is_fp_def(rn), set_m=(want != 'format'))
            pc += 4
            continue
        if (w & 0x7f3ffc00) in (0x1e220000, 0x1e230000, 0x1e620000, 0x1e630000):
            sf, is_d, uns = (w >> 31) & 1, ((w >> 22) & 3) == 1, (w >> 16) & 1
            rn, rd = (w >> 5) & 31, w & 31
            raw_i = rd_r(rn, sf)
            fv = float(raw_i if uns else _wit_sext(raw_i, 64 if sf else 32))
            wr_f(rd, _wit_f64_to_u(fv) if is_d else _wit_f32_to_u(fv), val_def=is_gp_def(rn))
            pc += 4
            continue
        if (w & 0xffe01fe0) == 0x1e201000:
            wr_f(w & 31, _wit_fimm(32, (w >> 13) & 0xff), val_def=True)
            pc += 4
            continue
        if (w & 0xffe01fe0) == 0x1e601000:
            wr_f(w & 31, _wit_fimm(64, (w >> 13) & 0xff), val_def=True)
            pc += 4
            continue
        if (w & 0xff200c00) == 0x1e200800 and ((w >> 22) & 3) in (0, 1):
            is_d = ((w >> 22) & 3) == 1
            op = (w >> 12) & 0xf
            rm, rn, rd = (w >> 16) & 31, (w >> 5) & 31, w & 31
            fa = _wit_f64_bits(v[rn]) if is_d else _wit_f32_bits(v[rn])
            fb = _wit_f64_bits(v[rm]) if is_d else _wit_f32_bits(v[rm])
            if op == 2:
                fr = fa + fb
            elif op == 3:
                fr = fa - fb
            elif op == 0:
                fr = fa * fb
            elif op == 1:
                if fb == 0.0:
                    if fa == 0.0 or fa != fa or fb != fb:
                        fr = float('nan')
                    else:
                        neg = (math.copysign(1.0, fa) < 0) ^ (math.copysign(1.0, fb) < 0)
                        fr = float('-inf') if neg else float('inf')
                else:
                    fr = fa / fb
            else:
                return None
            wr_f(rd, _wit_f64_to_u(fr) if is_d else _wit_f32_to_u(fr), val_def=(is_fp_def(rn) and is_fp_def(rm)))
            pc += 4
            continue
        if (w & 0xff20fc07) == 0x1e202000 and ((w >> 22) & 3) in (0, 1):
            is_d = ((w >> 22) & 3) == 1
            rm, rn, z = (w >> 16) & 31, (w >> 5) & 31, (w >> 3) & 1
            nzcv = _wit_fcmp(v[rn], 0 if z else v[rm], is_d)
            dnzcv = is_fp_def(rn) and (True if z else is_fp_def(rm))
            pc += 4
            continue
        if (w & 0xff200c10) == 0x1e200400 and ((w >> 22) & 3) in (0, 1):
            is_d = ((w >> 22) & 3) == 1
            rm, cc, rn, nz = (w >> 16) & 31, (w >> 12) & 0xf, (w >> 5) & 31, w & 0xf
            if _wit_cond(cc, nzcv):
                nzcv = _wit_fcmp(v[rn], v[rm], is_d)
                dnzcv = dnzcv and is_fp_def(rn) and is_fp_def(rm)
            else:
                nzcv = (bool(nz & 8), bool(nz & 4), bool(nz & 2), bool(nz & 1))
            pc += 4
            continue
        if (w & 0xff200c00) == 0x1e200c00 and ((w >> 22) & 3) in (0, 1):
            rm, cc, rn, rd = (w >> 16) & 31, (w >> 12) & 0xf, (w >> 5) & 31, w & 31
            pick = rn if _wit_cond(cc, nzcv) else rm
            wr_f(rd, v[pick], val_def=(dnzcv and is_fp_def(pick)))
            pc += 4
            continue
        if (w & 0x7f3f0000) in (0x1e380000, 0x1e390000, 0x1e780000, 0x1e790000):
            sf, is_d, uns = (w >> 31) & 1, ((w >> 22) & 3) == 1, (w >> 16) & 1
            rn, rd = (w >> 5) & 31, w & 31
            fv = _wit_f64_bits(v[rn]) if is_d else _wit_f32_bits(v[rn])
            lo = 0 if uns else (-(1 << 63) if sf else -(1 << 31))
            hi = ((1 << 64) - 1 if sf else (1 << 32) - 1) if uns else ((1 << 63) - 1 if sf else (1 << 31) - 1)
            bad = (not math.isfinite(fv)) or int(fv) < lo or int(fv) > hi
            if bad and want == 'float_int':
                return ('float_int', step, pc, rd)
            val = 0 if fv != fv else (hi if (not math.isfinite(fv) and fv > 0) else lo if not math.isfinite(fv) else max(lo, min(hi, int(fv))))
            wr_r(rd, val, sf, val_def=is_fp_def(rn))
            pc += 4
            continue
        return None
    return None


def _wit_code_consts(code):
    vals, seen = [], set()
    for off in range(0, len(code) - 3, 4):
        w, = struct.unpack_from('<I', code, off)
        c = None
        if (w & 0x1f800000) == 0x11000000:
            sflag, sh = (w >> 29) & 1, (w >> 22) & 1
            rn, rd = (w >> 5) & 31, w & 31
            if sflag or rn != 31 or rd != 31:
                c = ((w >> 10) & 0xfff) << (12 if sh else 0)
        elif (w & 0x7f800000) == 0x52800000 and ((w >> 21) & 3) == 0:
            c = (w >> 5) & 0xffff
        if c is not None and 0 < c <= 0x10000:
            for d in (c, c - 1, c + 1):
                if d >= 0 and d not in seen:
                    seen.add(d)
                    vals.append(d)
                    if len(vals) >= 12:
                        return vals
    return vals


def _wit_candidates(sig, code):
    args = sig[0]
    def_vals = []
    for t in args:
        if isinstance(t, str):
            def_vals.append(0)
        elif isinstance(t, dict) and 'ptr' in t:
            def_vals.append(('ptr', 0))
        else:
            return []
    code_consts = _wit_code_consts(code)
    pools = []
    for t in args:
        if isinstance(t, str):
            base_pool = list(WIT_SCALARS.get(t, [0]))
            if t in SIZE and t[0] in 'ui':
                hi = (1 << (8 * SIZE[t])) - 1 if t[0] == 'u' else (1 << (8 * SIZE[t] - 1)) - 1
                for c in code_consts:
                    if c <= hi and c not in base_pool:
                        base_pool.append(c)
            pools.append(base_pool)
        else:
            opts = []
            if t.get('null'):
                opts.append(None)
            opts.append(('ptr', 0))
            if t.get('ptr') in ('u8', 'u32', 'i32', 'i64'):
                opts.append(('ptr', 1))
            pools.append(opts)
    seen, out = set(), []

    def fix_null_lens(lst):
        for i, t in enumerate(args):
            if isinstance(t, dict) and 'ptr' in t and lst[i] is None:
                li = t.get('len')
                if isinstance(li, int) and li < len(args):
                    lst[li] = 0
        return lst

    def add(tup):
        if tup not in seen and len(out) < 120:
            seen.add(tup)
            out.append(tup)

    add(tuple(def_vals))
    for i, t in enumerate(args):
        if isinstance(t, dict) and t.get('null'):
            cand = list(def_vals)
            cand[i] = None
            add(tuple(fix_null_lens(cand)))
    for i in range(len(args)):
        for val in pools[i][:12]:
            cand = list(def_vals)
            cand[i] = val
            add(tuple(fix_null_lens(cand)))
    if len(args) == 2:
        for a in pools[0][:6]:
            for b in pools[1][:6]:
                add(tuple(fix_null_lens([a, b])))
    elif len(args) == 3:
        for a in pools[0][:3]:
            for b in pools[1][:4]:
                for c in pools[2][:4]:
                    add(tuple(fix_null_lens([a, b, c])))
    return out


def _wit_layout(sig, tup):
    args = sig[0]
    x0, d0, ptr_bufs, details = [], [], [], []
    ptr_base, ptr_nbytes, ptr_slot = {}, {}, {}
    end_refs = []
    gp, fp = 0, 0
    for i, (t, val) in enumerate(zip(args, tup)):
        if isinstance(t, str):
            if t in ('f32', 'f64'):
                if fp >= 8:
                    return None
                d0.append(val)
                fp += 1
                details.append(f'a{i} = {val}')
            else:
                if gp >= 8:
                    return None
                x0.append(val)
                gp += 1
                details.append(f'a{i} = {val}')
        elif isinstance(t, dict) and 'ptr' in t:
            if gp >= 8:
                return None
            ref = t.get('end') if isinstance(t.get('end'), int) else (t.get('end_of') if isinstance(t.get('end_of'), int) else None)
            if ref is not None and ref < len(args):
                ptr_slot[i] = (gp, len(details), ref)
                x0.append(0)
                gp += 1
                details.append(f'a{i} = end(a{ref})')
                end_refs.append(i)
                continue
            if val is None:
                ptr_base[i] = 0
                ptr_nbytes[i] = 0
                x0.append(0)
                gp += 1
                details.append(f'a{i} = NULL')
                continue
            base = WIT_PTR + 0x10000 * i
            size = SIZE.get(t['ptr'], 8) if isinstance(t['ptr'], str) else 8
            if 'len' in t and isinstance(t['len'], int):
                li = t['len']
                if li >= len(args) or not isinstance(tup[li], int):
                    return None
                lv = _arg_int_val(tup[li], args[li])
                if lv is None or lv > 64:
                    return None
                count = max(0, lv)
            elif 'size' in t and isinstance(t['size'], dict):
                sz_spec = t['size']
                s_args = sz_spec.get('args', ())
                vals = []
                for li in s_args:
                    if not isinstance(li, int) or li >= len(args) or not isinstance(tup[li], int):
                        return None
                    lv = _arg_int_val(tup[li], args[li])
                    if lv is None:
                        return None
                    vals.append(lv)
                want = sz_spec.get('mul', 1)
                for lv in vals:
                    want *= lv
                want += sz_spec.get('add', 0)
                if want > 64:
                    return None
                count = max(0, want)
            elif 'count' in t and isinstance(t['count'], int):
                count = t['count']
            else:
                count = 1
            nbytes = count * size
            body = bytearray(nbytes)
            if val[1] == 1:
                pt = t.get('ptr')
                if pt == 'u8' and nbytes >= 1:
                    for k in range(nbytes):
                        body[k] = 0x07
                elif pt == 'u32' and count >= 1:
                    for k in range(0, nbytes - 3, 4):
                        struct.pack_into('<I', body, k, 0x4d)
                elif pt == 'i32' and count >= 1:
                    struct.pack_into('<i', body, 0, -2147483648)
                elif pt == 'i64' and count >= 1:
                    struct.pack_into('<q', body, 0, -(1 << 63))
            ptr_base[i] = base
            ptr_nbytes[i] = nbytes
            x0.append(base)
            gp += 1
            if nbytes > 0:
                ptr_bufs.append((base, bytes(body)))
            details.append(f'a{i} -> {nbytes}')
        else:
            return None
    for i in end_refs:
        gslot, dslot, ref = ptr_slot[i]
        if ref in ptr_base and ptr_base[ref] != 0:
            x0[gslot] = ptr_base[ref] + ptr_nbytes[ref]
            details[dslot] = f'a{i} = a{ref} + {ptr_nbytes[ref]}'
        else:
            x0[gslot] = 0
            details[dslot] = f'a{i} = NULL'
    return x0, d0, ptr_bufs, ', '.join(details), (1 << gp) - 1, (1 << fp) - 1


def _wit_call_lean_helpers(with_masks=False):
    s = (
        'private inductive CallEv where\n'
        '  | mallocOk (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64) (base : BitVec 64) (size : Nat)\n'
        '  | mallocNull (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64)\n'
        '  | callocOk (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64) (base : BitVec 64) (size : Nat)\n'
        '  | reallocOk (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64) (oldBase : BitVec 64) (newBase : BitVec 64) (newSize : Nat) (copyLen : Nat)\n'
        '  | freeCall (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64) (base : BitVec 64)\n'
        '  | extQuiet (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64)\n'
        '  | memsetCall (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64) (dst : BitVec 64) (val : Nat) (n : Nat)\n'
        '  | memcpyCall (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64) (dst : BitVec 64) (src : BitVec 64) (n : Nat)\n\n'
        'private def afterCall (s : State) (rpc : BitVec 64) (ret0 : Option (BitVec 64)) : State :=\n'
        '  { s with\n'
        '    gprs := fun i =>\n'
        '      if i.val == 0 then ret0.getD 0#64\n'
        '      else if 19 ≤ i.val && i.val < 30 then s.gprs i\n'
        '      else 0#64\n'
        '    vregs := fun _ => 0#128\n'
        '    nzcv := Nzcv.zero\n'
        '    pc := rpc }\n\n'
        'private def fillMem (m : BitVec 64 → Option (BitVec 8)) (dst v n : Nat) : BitVec 64 → Option (BitVec 8) :=\n'
        '  fun a => if dst ≤ a.toNat ∧ a.toNat < dst + n then some (BitVec.ofNat 8 v) else m a\n\n'
        'private def copyMem (m : BitVec 64 → Option (BitVec 8)) (dst src n : Nat) : BitVec 64 → Option (BitVec 8) :=\n'
        '  fun a => if dst ≤ a.toNat ∧ a.toNat < dst + n then m (BitVec.ofNat 64 (src + (a.toNat - dst))) else m a\n\n'
        'private def runCalls : List CallEv → State → Option State\n'
        '  | [], s => some s\n'
        '  | .mallocOk k cpc cw rpc base size :: rest, s =>\n'
        '    match runN k s with\n'
        '    | some t => if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 == BitVec.ofNat 64 size then runCalls rest (afterCall t rpc (some base)) else none\n'
        '    | none => none\n'
        '  | .mallocNull k cpc cw rpc :: rest, s =>\n'
        '    match runN k s with\n'
        '    | some t => if t.pc == cpc && t.readU32 t.pc == some cw then runCalls rest (afterCall t rpc (some 0#64)) else none\n'
        '    | none => none\n'
        '  | .callocOk k cpc cw rpc base size :: rest, s =>\n'
        '    match runN k s with\n'
        '    | some t => if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 * gpr t 1 == BitVec.ofNat 64 size then runCalls rest (afterCall t rpc (some base)) else none\n'
        '    | none => none\n'
        '  | .reallocOk k cpc cw rpc oldBase newBase newSize copyLen :: rest, s =>\n'
        '    match runN k s with\n'
        '    | some t =>\n'
        '      if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 == oldBase && gpr t 1 == BitVec.ofNat 64 newSize then\n'
        '        runCalls rest (afterCall { t with mem := copyMem t.mem newBase.toNat oldBase.toNat copyLen } rpc (some newBase))\n'
        '      else none\n'
        '    | none => none\n'
        '  | .freeCall k cpc cw rpc base :: rest, s =>\n'
        '    match runN k s with\n'
        '    | some t => if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 == base then runCalls rest (afterCall t rpc none) else none\n'
        '    | none => none\n'
        '  | .extQuiet k cpc cw rpc :: rest, s =>\n'
        '    match runN k s with\n'
        '    | some t => if t.pc == cpc && t.readU32 t.pc == some cw then runCalls rest (afterCall t rpc none) else none\n'
        '    | none => none\n'
        '  | .memsetCall k cpc cw rpc dst val n :: rest, s =>\n'
        '    match runN k s with\n'
        '    | some t =>\n'
        '      if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 == dst && gpr t 1 == BitVec.ofNat 64 val && gpr t 2 == BitVec.ofNat 64 n then\n'
        '        runCalls rest (afterCall { t with mem := fillMem t.mem dst.toNat val n } rpc (some dst))\n'
        '      else none\n'
        '    | none => none\n'
        '  | .memcpyCall k cpc cw rpc dst src n :: rest, s =>\n'
        '    match runN k s with\n'
        '    | some t =>\n'
        '      if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 == dst && gpr t 1 == src && gpr t 2 == BitVec.ofNat 64 n then\n'
        '        runCalls rest (afterCall { t with mem := copyMem t.mem dst.toNat src.toNat n } rpc (some dst))\n'
        '      else none\n'
        '    | none => none\n\n'
    )
    if with_masks:
        s += (
            'private def markBits (m base size a len : Nat) : Nat :=\n'
            '  if base ≤ a ∧ a < base + size then\n'
            '    let lo := a - base\n'
            '    let hi := min size (a + len - base)\n'
            '    m ||| (((1 <<< (hi - lo)) - 1) <<< lo)\n'
            '  else if a < base ∧ base < a + len then\n'
            '    let hi := min size (a + len - base)\n'
            '    m ||| ((1 <<< hi) - 1)\n'
            '  else m\n\n'
            'private def updMasks (bs : List (Nat × Nat × Nat)) (t : State) : List (Nat × Nat × Nat) :=\n'
            '  (touches t).foldl (fun acc x =>\n'
            '    if x.st then acc.map (fun b => (b.1, b.2.1, markBits b.2.2 b.1 b.2.1 x.a.toNat x.len))\n'
            '    else acc) bs\n\n'
            'private def runMasks : Nat → State → List (Nat × Nat × Nat) → Option (State × List (Nat × Nat × Nat))\n'
            '  | 0, s, bs => some (s, bs)\n'
            '  | n + 1, s, bs => (next1 s).bind (fun u => runMasks n u (updMasks bs s))\n\n'
            'private def runCallsM : List CallEv → State → List (Nat × Nat × Nat) → Option (State × List (Nat × Nat × Nat))\n'
            '  | [], s, bs => some (s, bs)\n'
            '  | .mallocOk k cpc cw rpc base size :: rest, s, bs =>\n'
            '    match runMasks k s bs with\n'
            '    | some (t, bs\') =>\n'
            '      if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 == BitVec.ofNat 64 size then\n'
            '        runCallsM rest (afterCall t rpc (some base)) (bs\' ++ [(base.toNat, size, 0)])\n'
            '      else none\n'
            '    | none => none\n'
            '  | .callocOk k cpc cw rpc base size :: rest, s, bs =>\n'
            '    match runMasks k s bs with\n'
            '    | some (t, bs\') =>\n'
            '      if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 * gpr t 1 == BitVec.ofNat 64 size then\n'
            '        runCallsM rest (afterCall t rpc (some base)) (bs\' ++ [(base.toNat, size, (1 <<< size) - 1)])\n'
            '      else none\n'
            '    | none => none\n'
            '  | .reallocOk k cpc cw rpc oldBase newBase newSize copyLen :: rest, s, bs =>\n'
            '    match runMasks k s bs with\n'
            '    | some (t, bs\') =>\n'
            '      if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 == oldBase && gpr t 1 == BitVec.ofNat 64 newSize then\n'
            '        let oldMask := match bs\'.find? (fun b => b.1 == oldBase.toNat) with\n'
            '          | some b => b.2.2 &&& ((1 <<< min b.2.1 newSize) - 1)\n'
            '          | none => 0\n'
            '        let bs\'\' := (bs\'.filter (fun b => b.1 != oldBase.toNat)) ++ [(newBase.toNat, newSize, oldMask)]\n'
            '        runCallsM rest (afterCall { t with mem := copyMem t.mem newBase.toNat oldBase.toNat copyLen } rpc (some newBase)) bs\'\'\n'
            '      else none\n'
            '    | none => none\n'
            '  | .freeCall k cpc cw rpc base :: rest, s, bs =>\n'
            '    match runMasks k s bs with\n'
            '    | some (t, bs\') =>\n'
            '      if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 == base then\n'
            '        runCallsM rest (afterCall t rpc none) (bs\'.filter (fun b => b.1 != base.toNat))\n'
            '      else none\n'
            '    | none => none\n'
            '  | .extQuiet k cpc cw rpc :: rest, s, bs =>\n'
            '    match runMasks k s bs with\n'
            '    | some (t, bs\') =>\n'
            '      if t.pc == cpc && t.readU32 t.pc == some cw then runCallsM rest (afterCall t rpc none) bs\' else none\n'
            '    | none => none\n'
            '  | .memsetCall k cpc cw rpc dst val n :: rest, s, bs =>\n'
            '    match runMasks k s bs with\n'
            '    | some (t, bs\') =>\n'
            '      if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 == dst && gpr t 1 == BitVec.ofNat 64 val && gpr t 2 == BitVec.ofNat 64 n then\n'
            '        let bs\'\' := bs\'.map (fun b => (b.1, b.2.1, markBits b.2.2 b.1 b.2.1 dst.toNat n))\n'
            '        runCallsM rest (afterCall { t with mem := fillMem t.mem dst.toNat val n } rpc (some dst)) bs\'\'\n'
            '      else none\n'
            '    | none => none\n'
            '  | .memcpyCall k cpc cw rpc dst src n :: rest, s, bs =>\n'
            '    match runMasks k s bs with\n'
            '    | some (t, bs\') =>\n'
            '      if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 == dst && gpr t 1 == src && gpr t 2 == BitVec.ofNat 64 n then\n'
            '        let bs\'\' := bs\'.map (fun b => (b.1, b.2.1, markBits b.2.2 b.1 b.2.1 dst.toNat n))\n'
            '        runCallsM rest (afterCall { t with mem := copyMem t.mem dst.toNat src.toNat n } rpc (some dst)) bs\'\'\n'
            '      else none\n'
            '    | none => none\n'
            '  | .mallocNull k cpc cw rpc :: rest, s, bs =>\n'
            '    match runMasks k s bs with\n'
            '    | some (t, bs\') =>\n'
            '      if t.pc == cpc && t.readU32 t.pc == some cw then runCallsM rest (afterCall t rpc (some 0#64)) bs\' else none\n'
            '    | none => none\n\n'
            'private def hasUnwritten (bs : List (Nat × Nat × Nat)) (t : State) : Bool :=\n'
            '  (touches t).any (fun x =>\n'
            '    !x.st && bs.any (fun b =>\n'
            '      (List.range x.len).any (fun k =>\n'
            '        let a := x.a.toNat + k\n'
            '        decide (b.1 ≤ a ∧ a < b.1 + b.2.1) && !b.2.2.testBit (a - b.1))))\n\n'
            'private def hasUnwrittenStrGo (bs : List (Nat × Nat × Nat)) (m : BitVec 64 → Option (BitVec 8)) : Nat → BitVec 64 → Bool\n'
            '  | 0, _ => false\n'
            '  | f + 1, a =>\n'
            '    if bs.any (fun b => decide (b.1 ≤ a.toNat ∧ a.toNat < b.1 + b.2.1) && !b.2.2.testBit (a.toNat - b.1)) then true\n'
            '    else match m a with\n'
            '      | some c => if c == 0#8 then false else hasUnwrittenStrGo bs m f (a + 1#64)\n'
            '      | none => false\n\n'
        )
    return s


def _fmt_call_evs(call_events, final_step):
    items = []
    prev = -1
    for ev in call_events:
        tag = ev[0]
        k = ev[1] - prev - 1
        prev = ev[1]
        cpc, cw, rpc = ev[2], ev[3], ev[4]
        if tag == 'malloc_ok':
            items.append(f'.mallocOk {k} 0x{cpc:x}#64 0x{cw:x}#32 0x{rpc:x}#64 0x{ev[5]:x}#64 {ev[6]}')
        elif tag == 'malloc_null':
            items.append(f'.mallocNull {k} 0x{cpc:x}#64 0x{cw:x}#32 0x{rpc:x}#64')
        elif tag == 'calloc_ok':
            items.append(f'.callocOk {k} 0x{cpc:x}#64 0x{cw:x}#32 0x{rpc:x}#64 0x{ev[5]:x}#64 {ev[6]}')
        elif tag == 'realloc_ok':
            items.append(f'.reallocOk {k} 0x{cpc:x}#64 0x{cw:x}#32 0x{rpc:x}#64 0x{ev[5]:x}#64 0x{ev[6]:x}#64 {ev[7]} {ev[8]}')
        elif tag == 'free':
            items.append(f'.freeCall {k} 0x{cpc:x}#64 0x{cw:x}#32 0x{rpc:x}#64 0x{ev[5]:x}#64')
        elif tag == 'ext_quiet':
            items.append(f'.extQuiet {k} 0x{cpc:x}#64 0x{cw:x}#32 0x{rpc:x}#64')
        elif tag == 'memset':
            items.append(f'.memsetCall {k} 0x{cpc:x}#64 0x{cw:x}#32 0x{rpc:x}#64 0x{ev[5]:x}#64 {ev[6]} {ev[7]}')
        elif tag == 'memcpy':
            items.append(f'.memcpyCall {k} 0x{cpc:x}#64 0x{cw:x}#32 0x{rpc:x}#64 0x{ev[5]:x}#64 0x{ev[6]:x}#64 {ev[7]}')
    tail_k = final_step - prev - 1
    return '[' + ', '.join(items) + ']', tail_k


def _heap_ranges_of(call_events):
    out = []
    for ev in call_events:
        if ev[0] in ('malloc_ok', 'calloc_ok'):
            out.append((ev[5], ev[6]))
        elif ev[0] == 'realloc_ok':
            out.append((ev[6], ev[7]))
    return out


def _wit_lean_src(thm_name, code, segs, ptr_bufs, x0, d0, kind, hit, extra_code=None, heap_ranges=None):
    def fmt_bytes(addr, bs):
        return ', '.join(f'(0x{addr + i:x}, 0x{b:02x})' for i, b in enumerate(bs))
    parts = [fmt_bytes(WIT_BASE, code)]
    for base, body, _ in (extra_code or ()):
        if body:
            parts.append(fmt_bytes(base, body))
    for base, body in sorted(segs.items()):
        if body:
            parts.append(fmt_bytes(base, body))
    for base, body in ptr_bufs:
        if body:
            parts.append(fmt_bytes(base, body))
    all_bytes = ', '.join(p for p in parts if p)
    glist = ', '.join(f'({i}, 0x{v:x})' for i, v in enumerate(x0) if v)
    vlist = ', '.join(f'({i}, 0x{v:x})' for i, v in enumerate(d0) if v)
    hlist = ', '.join(f'(0x{b:x}, {sz})' for b, sz in (heap_ranges or ()))
    if heap_ranges:
        mem_def = (
            'private def witMem (bs : List (Nat × Nat)) (hs : List (Nat × Nat)) (a : BitVec 64) : Option (BitVec 8) :=\n'
            f'  if 0x{WIT_SP - 0x4000:x} ≤ a.toNat ∧ a.toNat < 0x{WIT_SP:x} then some 0#8\n'
            '  else if hs.any (fun h => decide (h.1 ≤ a.toNat ∧ a.toNat < h.1 + h.2)) then some 0#8\n'
            '  else (bs.find? (fun p => p.1 == a.toNat)).map (fun p => BitVec.ofNat 8 p.2)\n\n'
        )
        mem_init = f'witMem [{all_bytes}] [{hlist}]'
    else:
        mem_def = (
            'private def witMem (bs : List (Nat × Nat)) (a : BitVec 64) : Option (BitVec 8) :=\n'
            f'  if 0x{WIT_SP - 0x4000:x} ≤ a.toNat ∧ a.toNat < 0x{WIT_SP:x} then some 0#8\n'
            '  else (bs.find? (fun p => p.1 == a.toNat)).map (fun p => BitVec.ofNat 8 p.2)\n\n'
        )
        mem_init = f'witMem [{all_bytes}]'
    head = (
        'import A64Safe.UbDrop\n\n'
        'set_option autoImplicit false\n'
        'set_option linter.unusedVariables false\n'
        'set_option maxRecDepth 100000\n'
        'set_option maxHeartbeats 8000000\n\n'
        'open A64 A64Run A64Safe.Ub\n\n'
        + mem_def
        + 'private def witGprs (rs : List (Nat × Nat)) (i : Fin 31) : BitVec 64 :=\n'
        '  match rs.find? (fun p => p.1 == i.val) with\n'
        '  | some p => BitVec.ofNat 64 p.2\n'
        '  | none => 0#64\n\n'
        'private def witVregs (rs : List (Nat × Nat)) (i : Fin 32) : BitVec 128 :=\n'
        '  match rs.find? (fun p => p.1 == i.val) with\n'
        '  | some p => BitVec.ofNat 128 p.2\n'
        '  | none => 0#128\n\n'
        f'private def witS0 : State :=\n'
        f'  {{ gprs := witGprs [{glist}]\n'
        f'    sp := 0x{WIT_SP:x}#64\n'
        f'    pc := 0x{WIT_BASE:x}#64\n'
        f'    nzcv := Nzcv.zero\n'
        f'    mem := {mem_init}\n'
        f'    sysregs := fun _ => 0#64\n'
        f'    vregs := witVregs [{vlist}] }}\n\n'
    )
    if kind == 'brk':
        if len(hit) == 9:
            _, step, pc, imm, bw, _, _, _, call_events = hit
            evs, tail_k = _fmt_call_evs(call_events, step)
            body = (
                _wit_call_lean_helpers(with_masks=False)
                + 'private def witChk (evs : List CallEv) (k : Nat) (s0 : State) (pc : BitVec 64) (w : BitVec 32) : Bool :=\n'
                '  match runCalls evs s0 with\n'
                '  | some s1 =>\n'
                '    match runN k s1 with\n'
                '    | some t => t.pc == pc && t.readU32 t.pc == some w\n'
                '    | none => false\n'
                '  | none => false\n\n'
                f'theorem {thm_name} : witChk {evs} {tail_k} witS0 0x{pc:x}#64 0x{bw:x}#32 = true := by kernel_rfl\n'
            )
        else:
            _, step, pc, imm, bw, split = hit
            if split is None:
                body = (
                    'private def witChk (k : Nat) (s0 : State) (pc : BitVec 64) (w : BitVec 32) : Bool :=\n'
                    '  match runN k s0 with\n'
                    '  | some t => t.pc == pc && t.readU32 t.pc == some w\n'
                    '  | none => false\n\n'
                    f'theorem {thm_name} : witChk {step} witS0 0x{pc:x}#64 0x{bw:x}#32 = true := by kernel_rfl\n'
                )
            else:
                s1, cpc, cw, rpc = split
                s2 = step - s1 - 1
                body = (
                    'private def witChk (k1 k2 : Nat) (s0 : State) (cpc : BitVec 64) (cw : BitVec 32) (rpc pc : BitVec 64) (w : BitVec 32) : Bool :=\n'
                    '  match runN k1 s0 with\n'
                    '  | some t1 =>\n'
                    '    t1.pc == cpc && t1.readU32 t1.pc == some cw &&\n'
                    '    match runN k2 { t1 with gprs := fun i => if i.val == 0 then 0#64 else t1.gprs i, pc := rpc } with\n'
                    '    | some t2 => t2.pc == pc && t2.readU32 t2.pc == some w\n'
                    '    | none => false\n'
                    '  | none => false\n\n'
                    f'theorem {thm_name} : witChk {s1} {s2} witS0 0x{cpc:x}#64 0x{cw:x}#32 0x{rpc:x}#64 0x{pc:x}#64 0x{bw:x}#32 = true := by kernel_rfl\n'
                )
    elif kind == 'const_write':
        step, pc, lo, hi = hit[1], hit[2], hit[3], hit[4]
        body = (
            'private def witChk (k : Nat) (s0 : State) (pc : BitVec 64) (lo hi : Nat) : Bool :=\n'
            '  match runN k s0 with\n'
            '  | some t => t.pc == pc && (touches t).any (fun x => x.st && decide (lo ≤ x.a.toNat && x.a.toNat < hi))\n'
            '  | none => false\n\n'
            f'theorem {thm_name} : witChk {step} witS0 0x{pc:x}#64 0x{lo:x} 0x{hi:x} = true := by kernel_rfl\n'
        )
    elif kind == 'align':
        step, pc = hit[1], hit[2]
        call_events = hit[5] if len(hit) >= 6 else []
        evs, tail_k = _fmt_call_evs(call_events, step)
        body = (
            _wit_call_lean_helpers(with_masks=False)
            + 'private def witChk (evs : List CallEv) (k : Nat) (s0 : State) (pc : BitVec 64) : Bool :=\n'
            '  match runCalls evs s0 with\n'
            '  | some s1 =>\n'
            '    match runN k s1 with\n'
            '    | some t => t.pc == pc && (touches t).any (fun x => decide (1 < x.n ∧ x.n ≤ 8 ∧ x.a.toNat % x.n ≠ 0))\n'
            '    | none => false\n'
            '  | none => false\n\n'
            f'theorem {thm_name} : witChk {evs} {tail_k} witS0 0x{pc:x}#64 = true := by kernel_rfl\n'
        )
    elif kind == 'freed_twice':
        _, step, pc, cw, base, call_events = hit[:6]
        reason = hit[6] if len(hit) >= 7 else 'double'
        bsize = hit[7] if len(hit) >= 8 else 0
        evs, tail_k = _fmt_call_evs(call_events, step)
        if reason == 'stack':
            cond_s = f'decide (t.sp.toNat ≤ (gpr t 0).toNat ∧ (gpr t 0).toNat < 0x{WIT_SP:x})'
            params_s = 'pc : BitVec 64) (cw : BitVec 32'
            args_s = f'0x{pc:x}#64 0x{cw:x}#32'
        elif reason == 'interior':
            cond_s = f'decide (base.toNat < (gpr t 0).toNat ∧ (gpr t 0).toNat < base.toNat + {bsize})'
            params_s = 'pc : BitVec 64) (cw : BitVec 32) (base : BitVec 64'
            args_s = f'0x{pc:x}#64 0x{cw:x}#32 0x{base:x}#64'
        else:
            cond_s = 'gpr t 0 == base'
            params_s = 'pc : BitVec 64) (cw : BitVec 32) (base : BitVec 64'
            args_s = f'0x{pc:x}#64 0x{cw:x}#32 0x{base:x}#64'
        body = (
            _wit_call_lean_helpers(with_masks=False)
            + f'private def witChk (evs : List CallEv) (k : Nat) (s0 : State) ({params_s}) : Bool :=\n'
            '  match runCalls evs s0 with\n'
            '  | some s1 =>\n'
            '    match runN k s1 with\n'
            f'    | some t => t.pc == pc && t.readU32 t.pc == some cw && {cond_s}\n'
            '    | none => false\n'
            '  | none => false\n\n'
            f'theorem {thm_name} : witChk {evs} {tail_k} witS0 {args_s} = true := by kernel_rfl\n'
        )
    elif kind == 'null':
        _, step, pc, sz, addr, call_events = hit
        evs, tail_k = _fmt_call_evs(call_events, step)
        body = (
            _wit_call_lean_helpers(with_masks=False)
            + 'private def witChk (evs : List CallEv) (k : Nat) (s0 : State) (pc : BitVec 64) : Bool :=\n'
            '  match runCalls evs s0 with\n'
            '  | some s1 =>\n'
            '    match runN k s1 with\n'
            '    | some t => t.pc == pc && (touches t).any (fun x => decide (x.a.toNat < 4096))\n'
            '    | none => false\n'
            '  | none => false\n\n'
            f'theorem {thm_name} : witChk {evs} {tail_k} witS0 0x{pc:x}#64 = true := by kernel_rfl\n'
        )
    elif kind == 'freed':
        _, step, pc, sz, addr, base, bsize, call_events = hit
        evs, tail_k = _fmt_call_evs(call_events, step)
        body = (
            _wit_call_lean_helpers(with_masks=False)
            + 'private def witChk (evs : List CallEv) (k : Nat) (s0 : State) (pc : BitVec 64) (base bsize : Nat) : Bool :=\n'
            '  match runCalls evs s0 with\n'
            '  | some s1 =>\n'
            '    match runN k s1 with\n'
            '    | some t => t.pc == pc && (touches t).any (fun x => decide (x.a.toNat < base + bsize ∧ base < x.a.toNat + x.len))\n'
            '    | none => false\n'
            '  | none => false\n\n'
            f'theorem {thm_name} : witChk {evs} {tail_k} witS0 0x{pc:x}#64 0x{base:x} {bsize} = true := by kernel_rfl\n'
        )
    elif kind == 'heap_unwritten':
        _, step, pc, length, addr, base, bsize, wrmask, call_events = hit
        evs, tail_k = _fmt_call_evs(call_events, step)
        chk_expr = 'hasUnwrittenStrGo bs t.mem 4096 (gpr t 0)' if length == 0 else 'hasUnwritten bs t'
        body = (
            _wit_call_lean_helpers(with_masks=True)
            + 'private def witChk (evs : List CallEv) (k : Nat) (s0 : State) (pc : BitVec 64) : Bool :=\n'
            '  match runCallsM evs s0 [] with\n'
            '  | some (s1, bs1) =>\n'
            '    match runMasks k s1 bs1 with\n'
            f'    | some (t, bs) => t.pc == pc && {chk_expr}\n'
            '    | none => false\n'
            '  | none => false\n\n'
            f'theorem {thm_name} : witChk {evs} {tail_k} witS0 0x{pc:x}#64 = true := by kernel_rfl\n'
        )
    elif kind == 'dangling':
        tag_d = hit[0]
        lo_s, hi_s = f'0x{WIT_SP - 0x4000:x}', f'0x{WIT_SP:x}'
        if tag_d == 'dangling_ret':
            _, step, pc, _, _, call_events = hit
            evs, tail_k = _fmt_call_evs(call_events, step)
            body = (
                _wit_call_lean_helpers(with_masks=False)
                + 'private def witChk (evs : List CallEv) (k : Nat) (s0 : State) (pc : BitVec 64) : Bool :=\n'
                '  match runCalls evs s0 with\n'
                '  | some s1 =>\n'
                '    match runN k s1 with\n'
                f'    | some t => t.pc == pc && decide ({lo_s} ≤ (gpr t 0).toNat ∧ (gpr t 0).toNat < {hi_s})\n'
                '    | none => false\n'
                '  | none => false\n\n'
                f'theorem {thm_name} : witChk {evs} {tail_k} witS0 0x{pc:x}#64 = true := by kernel_rfl\n'
            )
        elif tag_d == 'dangling_store':
            _, step, pc, _, _, _, sreg, call_events = hit
            evs, tail_k = _fmt_call_evs(call_events, step)
            body = (
                _wit_call_lean_helpers(with_masks=False)
                + 'private def witChk (evs : List CallEv) (k : Nat) (s0 : State) (pc : BitVec 64) (rt : Nat) : Bool :=\n'
                '  match runCalls evs s0 with\n'
                '  | some s1 =>\n'
                '    match runN k s1 with\n'
                f'    | some t => t.pc == pc && (touches t).any (fun x => x.st && x.n == 8 && decide (x.a.toNat < {lo_s} ∨ {hi_s} ≤ x.a.toNat)) && decide ({lo_s} ≤ (gpr t rt).toNat ∧ (gpr t rt).toNat < {hi_s})\n'
                '    | none => false\n'
                '  | none => false\n\n'
                f'theorem {thm_name} : witChk {evs} {tail_k} witS0 0x{pc:x}#64 {sreg} = true := by kernel_rfl\n'
            )
        elif tag_d == 'dangling_below':
            _, step, pc, _, _, call_events = hit
            evs, tail_k = _fmt_call_evs(call_events, step)
            body = (
                _wit_call_lean_helpers(with_masks=False)
                + 'private def witChk (evs : List CallEv) (k : Nat) (s0 : State) (pc : BitVec 64) : Bool :=\n'
                '  match runCalls evs s0 with\n'
                '  | some s1 =>\n'
                '    match runN k s1 with\n'
                f'    | some t => t.pc == pc && (touches t).any (fun x => decide ({lo_s} ≤ x.a.toNat ∧ x.a.toNat < t.sp.toNat))\n'
                '    | none => false\n'
                '  | none => false\n\n'
                f'theorem {thm_name} : witChk {evs} {tail_k} witS0 0x{pc:x}#64 = true := by kernel_rfl\n'
            )
        else:
            return None
    elif kind == 'falls':
        _, step, pc, _, _, call_events = hit
        evs, tail_k = _fmt_call_evs(call_events, step)
        body = (
            _wit_call_lean_helpers(with_masks=False)
            + 'private def witChk (evs : List CallEv) (k : Nat) (s0 : State) (pc : BitVec 64) : Bool :=\n'
            '  match runCalls evs s0 with\n'
            '  | some s1 =>\n'
            '    match runN k s1 with\n'
            '    | some t => t.pc == pc\n'
            '    | none => false\n'
            '  | none => false\n\n'
            f'theorem {thm_name} : witChk {evs} {tail_k} witS0 0x{pc:x}#64 = true := by kernel_rfl\n'
        )
    elif kind == 'float_int':
        _, step, pc, rd = hit
        body = (
            'private def runRet : Nat → State → Option State\n'
            '  | 0, _ => none\n'
            '  | k + 1, s =>\n'
            '    if s.readU32 s.pc == some 0xd65f03c0#32 then some s\n'
            '    else (next1 s).bind (runRet k)\n\n'
            'private def witChk (k1 k2 : Nat) (s0 : State) (pc : BitVec 64) (d : Reg) : Bool :=\n'
            '  match runN k1 s0 with\n'
            '  | some t1 =>\n'
            '    t1.pc == pc && misfit t1 &&\n'
            '    match next1 t1 with\n'
            '    | some u =>\n'
            '      match runRet k2 (withR u d 0#64), runRet k2 (withR u d 1#64) with\n'
            '      | some z0, some z1 => gpr z0 0 != gpr z1 0\n'
            '      | _, _ => false\n'
            '    | none => false\n'
            '  | none => false\n\n'
            f'theorem {thm_name} : witChk {step} 64 witS0 0x{pc:x}#64 {rd}#5 = true := by kernel_rfl\n'
        )
    elif kind == 'format':
        if hit[0] == 'format_null':
            _, step, pc, fx, fmt_addr, sreg, _, _ = hit
            body = (
                'private def witChk (k : Nat) (s0 : State) (pc fmtAddr : BitVec 64) (fx sreg : Nat) : Bool :=\n'
                '  match runN k s0 with\n'
                '  | some t => t.pc == pc && gpr t fx == fmtAddr && gpr t sreg == 0#64\n'
                '  | none => false\n\n'
                f'theorem {thm_name} : witChk {step} witS0 0x{pc:x}#64 0x{fmt_addr:x}#64 {fx} {sreg} = true := by kernel_rfl\n'
            )
        else:
            _, step, pc, fx, fmt_addr, bit, _, _, m0_val = hit
            body = (
                'private def witStep : Nat → State → Nat → Option (State × Nat)\n'
                '  | 0, s, m => some (s, m)\n'
                '  | n + 1, s, m => (next1 s).bind fun u => witStep n u (nextM s u m)\n\n'
                'private def witChk (k : Nat) (s0 : State) (m0 : Nat) (pc fmtAddr : BitVec 64) (fx bit : Nat) : Bool :=\n'
                '  match witStep k s0 m0 with\n'
                '  | some (t, m) => t.pc == pc && gpr t fx == fmtAddr && !m.testBit bit\n'
                '  | none => false\n\n'
                f'theorem {thm_name} : witChk {step} witS0 {m0_val} 0x{pc:x}#64 0x{fmt_addr:x}#64 {fx} {bit} = true := by kernel_rfl\n'
            )
    else:
        return None
    return head + body + f'\n#print axioms {thm_name}\n'


def _stack_lean_src(thm_name, code, frame, parity_reg, ops, lo, n_iters, dec=0):
    words = [struct.unpack_from('<I', code, i)[0] for i in range(0, len(code) - 3, 4)]
    k = len(ops)
    wlist = ', '.join(f'0x{w:x}#32' for w in words)
    countdown = dec > 0
    r_min = 1
    mode_lemmas = (
        'private theorem mod32_64 (n : Nat) : (n % 2 ^ 32) % 2 ^ 64 = n % 2 ^ 32 :=\n'
        '  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt n (by decide)) (by decide))\n\n'
        'private theorem maskWidth_toNat_eq {wd : Width} {v : BitVec 64} (h : v.toNat < 2 ^ 32) :\n'
        '    (State.maskWidth wd v).toNat = v.toNat := by\n'
        '  cases wd\n'
        '  · simp only [State.maskWidth, BitVec.toNat_setWidth, mod32_64]\n'
        '    exact Nat.mod_eq_of_lt h\n'
        '  · rfl\n\n'
        'private theorem readGpr_toNat_eq {s : State} {r : Reg} (wd : Width) (hr : r.toNat < 31)\n'
        '    (h : (gpr s r.toNat).toNat < 2 ^ 32) :\n'
        '    (s.readGpr r wd).toNat = (gpr s r.toNat).toNat := by\n'
        '  unfold gpr at h ⊢\n'
        '  rw [dite_eq_left hr] at h ⊢\n'
        '  unfold State.readGpr\n'
        '  rw [dite_eq_left hr]\n'
        '  exact maskWidth_toNat_eq h\n\n'
        'private theorem readGpr_ne_zero_pos {s : State} {r : Reg} (wd : Width) (hr : r.toNat < 31)\n'
        '    (hpos : 0 < (gpr s r.toNat).toNat) (hlt : (gpr s r.toNat).toNat < 2 ^ 32) :\n'
        '    (s.readGpr r wd == 0#64) = false := by\n'
        '  have he := readGpr_toNat_eq wd hr hlt\n'
        '  rw [beq_eq_false_iff_ne]\n'
        '  intro heq; rw [heq] at he; simp at he; omega\n\n'
        'private theorem sub_eq_nat (wd : Width) (a b : BitVec 64) (hb : b.toNat ≤ (State.maskWidth wd a).toNat) :\n'
        '    (evalAddSub .sub wd a b).1.toNat = (State.maskWidth wd a).toNat - b.toNat := by\n'
        '  have hltA := a.isLt\n'
        '  have hltB := b.isLt\n'
        '  cases wd\n'
        '  · simp only [evalAddSub, addWithCarry, State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not, ite_true, mod32_64] at hb ⊢\n'
        '    omega\n'
        '  · simp only [evalAddSub, addWithCarry, State.maskWidth, BitVec.toNat_ofNat, BitVec.toNat_not, ite_true] at hb ⊢\n'
        '    omega\n\n'
        'private theorem add_eq_nat (wd : Width) (a b : BitVec 64) (hsum : (State.maskWidth wd a).toNat + b.toNat < 2 ^ 32) :\n'
        '    (evalAddSub .add wd a b).1.toNat = (State.maskWidth wd a).toNat + b.toNat := by\n'
        '  have hltA := a.isLt\n'
        '  have hltB := b.isLt\n'
        '  cases wd\n'
        '  · simp only [evalAddSub, addWithCarry, State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Bool.false_eq_true, ite_false, mod32_64] at hsum ⊢\n'
        '    omega\n'
        '  · simp only [evalAddSub, addWithCarry, State.maskWidth, BitVec.toNat_ofNat, Bool.false_eq_true, ite_false] at hsum ⊢\n'
        '    omega\n\n'
        if countdown else
        'private theorem maskWidth_odd {wd : Width} {v : BitVec 64} (h : v.toNat % 2 = 1) :\n'
        '    (State.maskWidth wd v).toNat % 2 = 1 := by\n'
        '  cases wd\n'
        '  · show (v.setWidth 32).toNat % 2 = 1\n'
        '    rw [BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide)]\n'
        '    exact h\n'
        '  · exact h\n\n'
        'private theorem add_odd (wd : Width) (a b : BitVec 64) (ha : a.toNat % 2 = 1) (hb : b.toNat % 2 = 0) :\n'
        '    (evalAddSub .add wd a b).1.toNat % 2 = 1 := by\n'
        '  have hltA := a.isLt\n'
        '  have hltB := b.isLt\n'
        '  cases wd <;>\n'
        '    simp only [evalAddSub, addWithCarry, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Bool.false_eq_true, ite_false] <;>\n'
        '    repeat (rw [Nat.mod_mod_of_dvd _ (by decide)])\n'
        '  · omega\n'
        '  · omega\n\n'
        'private theorem sub_odd (wd : Width) (a b : BitVec 64) (ha : a.toNat % 2 = 1) (hb : b.toNat % 2 = 0) :\n'
        '    (evalAddSub .sub wd a b).1.toNat % 2 = 1 := by\n'
        '  have hltA := a.isLt\n'
        '  have hltB := b.isLt\n'
        '  cases wd <;>\n'
        '    simp only [evalAddSub, addWithCarry, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not, ite_true] <;>\n'
        '    repeat (rw [Nat.mod_mod_of_dvd _ (by decide)])\n'
        '  · omega\n'
        '  · omega\n\n'
        'private theorem readGpr_odd {s : State} {r : Reg} (wd : Width) (hr : r.toNat < 31) (h : (gpr s r.toNat).toNat % 2 = 1) :\n'
        '    (s.readGpr r wd).toNat % 2 = 1 := by\n'
        '  unfold gpr at h; rw [dite_eq_left hr] at h\n'
        '  unfold State.readGpr; rw [dite_eq_left hr]\n'
        '  exact maskWidth_odd h\n\n'
        'private theorem readGpr_ne_zero {s : State} {r : Reg} (wd : Width) (hr : r.toNat < 31) (h : (gpr s r.toNat).toNat % 2 = 1) :\n'
        '    (s.readGpr r wd == 0#64) = false := by\n'
        '  have h1 := readGpr_odd wd hr h\n'
        '  rw [beq_eq_false_iff_ne]\n'
        '  intro heq; rw [heq] at h1; simp at h1\n\n'
    )
    head = (
        'import A64Safe.UbDrop\n\n'
        'set_option autoImplicit false\n'
        'set_option linter.unusedVariables false\n'
        'set_option maxRecDepth 100000\n'
        'set_option maxHeartbeats 8000000\n\n'
        'open A64 A64Run A64Safe.Ub\n\n'
        f'private def stackWords : List (BitVec 32) := [{wlist}]\n\n'
        'private def imgOk (m : BitVec 64 → Option (BitVec 8)) : Prop :=\n'
        f'  ∀ j w, stackWords[j]? = some w → wordAt m (pcOf 0x{WIT_BASE:x}#64 j) = some w\n\n'
        'private def stkOk (lo hi : Nat) (m : BitVec 64 → Option (BitVec 8)) : Prop :=\n'
        '  ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → (m a).isSome = true\n\n'
        f'private theorem writeByte_imgOk {{lo : Nat}} (hlo : 0x{WIT_BASE:x} + 4 * stackWords.length ≤ lo)\n'
        '    {s : State} (hi : imgOk s.mem) {addr : BitVec 64} (ha : lo ≤ addr.toNat) (b : BitVec 8) :\n'
        '    imgOk (s.writeByte addr b).mem := by\n'
        '  intro j w hj\n'
        '  have hlt : j < stackWords.length := (List.getElem?_eq_some_iff.mp hj).1\n'
        '  have hw := hi j w hj\n'
        f'  have hbyte (q : Nat) (hq : q < 4) : (pcOf 0x{WIT_BASE:x}#64 j + BitVec.ofNat 64 q) ≠ addr := by\n'
        '    have := addr.isLt\n'
        '    intro heq\n'
        '    have := congrArg BitVec.toNat heq\n'
        '    unfold pcOf at this\n'
        '    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this\n'
        '    omega\n'
        '  unfold wordAt State.readU32 at hw ⊢\n'
        '  simp only [State.writeByte, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hw ⊢\n'
        '  obtain ⟨b0, e0, b1, e1, b2, e2, b3, e3, rfl⟩ := hw\n'
        '  refine ⟨b0, ?_, b1, ?_, b2, ?_, b3, ?_, rfl⟩\n'
        f'  · have h0 : pcOf 0x{WIT_BASE:x}#64 j ≠ addr := by simpa [BitVec.add_zero] using hbyte 0 (by omega)\n'
        '    simpa [h0] using e0\n'
        '  · simpa [hbyte 1 (by omega)] using e1\n'
        '  · simpa [hbyte 2 (by omega)] using e2\n'
        '  · simpa [hbyte 3 (by omega)] using e3\n\n'
        'private theorem writeByte_stkOk {lo hi : Nat} {s : State} (hs : stkOk lo hi s.mem)\n'
        '    (addr : BitVec 64) (b : BitVec 8) : stkOk lo hi (s.writeByte addr b).mem := by\n'
        '  intro a h1 h2\n'
        '  show (if a = addr then some b else s.mem a).isSome = true\n'
        '  split\n'
        '  · rfl\n'
        '  · exact hs a h1 h2\n\n'
        f'private theorem writeU32_imgOk {{lo : Nat}} (hlo : 0x{WIT_BASE:x} + 4 * stackWords.length ≤ lo)\n'
        '    {s : State} (hi : imgOk s.mem) {addr : BitVec 64} (h1 : lo ≤ addr.toNat) (h2 : addr.toNat + 4 ≤ 2 ^ 64) (v : BitVec 32) :\n'
        '    imgOk (s.writeU32 addr v).mem := by\n'
        '  have ag (q : Nat) (hq : q < 4) : lo ≤ (addr + BitVec.ofNat 64 q).toNat := by\n'
        '    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega\n'
        '  unfold State.writeU32\n'
        '  exact writeByte_imgOk hlo (writeByte_imgOk hlo (writeByte_imgOk hlo (writeByte_imgOk hlo hi h1 _) (ag 1 (by omega)) _) (ag 2 (by omega)) _) (ag 3 (by omega)) _\n\n'
        'private theorem writeU32_stkOk {lo hi : Nat} {s : State} (hs : stkOk lo hi s.mem) (addr : BitVec 64) (v : BitVec 32) :\n'
        '    stkOk lo hi (s.writeU32 addr v).mem := by\n'
        '  unfold State.writeU32\n'
        '  exact writeByte_stkOk (writeByte_stkOk (writeByte_stkOk (writeByte_stkOk hs _ _) _ _) _ _) _ _\n\n'
        f'private theorem writeU64_imgOk {{lo : Nat}} (hlo : 0x{WIT_BASE:x} + 4 * stackWords.length ≤ lo)\n'
        '    {s : State} (hi : imgOk s.mem) {addr : BitVec 64} (h1 : lo ≤ addr.toNat) (h2 : addr.toNat + 8 ≤ 2 ^ 64) (v : BitVec 64) :\n'
        '    imgOk (s.writeU64 addr v).mem := by\n'
        '  have hm : lo ≤ (addr + 4#64).toNat ∧ (addr + 4#64).toNat + 4 ≤ 2 ^ 64 := by\n'
        '    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega\n'
        '  unfold State.writeU64\n'
        '  exact writeU32_imgOk hlo (writeU32_imgOk hlo hi h1 (by omega) _) hm.1 hm.2 _\n\n'
        'private theorem writeU64_stkOk {lo hi : Nat} {s : State} (hs : stkOk lo hi s.mem) (addr : BitVec 64) (v : BitVec 64) :\n'
        '    stkOk lo hi (s.writeU64 addr v).mem := by\n'
        '  unfold State.writeU64\n'
        '  exact writeU32_stkOk (writeU32_stkOk hs _ _) _ _\n\n'
        'private theorem checkMapped_stkOk {lo hi : Nat} {s : State} (hs : stkOk lo hi s.mem)\n'
        '    (addr : BitVec 64) (n : Nat) (h1 : lo ≤ addr.toNat) (h2 : addr.toNat + n ≤ hi) (h3 : hi ≤ 2 ^ 64) :\n'
        '    checkMapped s addr n = true := by\n'
        '  induction n generalizing addr with\n'
        '  | zero => rfl\n'
        '  | succ n ih =>\n'
        '    unfold checkMapped\n'
        '    rw [Bool.and_eq_true]\n'
        '    refine ⟨hs addr h1 (by omega), ?_⟩\n'
        '    cases n with\n'
        '    | zero => rfl\n'
        '    | succ m =>\n'
        '      exact ih (addr + 1#64) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)\n\n'
        + mode_lemmas +
        'private theorem writeGpr_self {s : State} {r : Reg} (wd : Width) (hr : r.toNat < 31) (v : BitVec 64) :\n'
        '    gpr (s.writeGpr r wd v) r.toNat = State.maskWidth wd v := by\n'
        '  unfold gpr State.writeGpr\n'
        '  rw [ite_eq_left hr, dite_eq_left hr]\n'
        '  simp only [ite_true]\n\n'
        'private theorem writeGpr_other {s : State} {rd : Reg} {r : Nat} (wd : Width) (h : r ≠ rd.toNat) (v : BitVec 64) :\n'
        '    gpr (s.writeGpr rd wd v) r = gpr s r := by\n'
        '  unfold gpr State.writeGpr\n'
        '  by_cases hrd : rd.toNat < 31 <;> by_cases hr : r < 31 <;> simp [hrd, hr, h]\n\n'
        'private theorem evalPairAddr_pre_sp (s : State) (imm7 : BitVec 7) (h : isAligned s.sp 16 = true) :\n'
        '    evalPairAddr s .x (.preIdx Reg.sp imm7) = .ok (s.sp + (imm7.signExtend 64 <<< 3), some (Reg.sp, s.sp + (imm7.signExtend 64 <<< 3))) := by\n'
        '  simp [evalPairAddr, State.readGprSp, Reg.sp, State.maskWidth, h]\n\n'
        'private theorem evalPairAddr_off_sp (s : State) (imm7 : BitVec 7) (h : isAligned s.sp 16 = true) :\n'
        '    evalPairAddr s .x (.off Reg.sp imm7) = .ok (s.sp + (imm7.signExtend 64 <<< 3), none) := by\n'
        '  simp [evalPairAddr, State.readGprSp, Reg.sp, State.maskWidth, h]\n\n'
        'private theorem mov_reg_exec (s : State) (w : BitVec 32) (wd : Width) (rd rm : Reg) :\n'
        '    execInstr s w (.logicReg .orr wd rd Reg.zr rm .lsl 0#6) = .next (advance (s.writeGpr rd wd (s.readGpr rm wd))) := by\n'
        '  cases wd <;> simp [execInstr, evalLogic, LogicOp.setsFlags, applyShift, State.readGpr, Reg.zr, State.maskWidth] <;> split <;> simp [BitVec.setWidth_setWidth_of_le]\n\n'
        f'private theorem writeMem_x_imgOk {{lo : Nat}} (hlo : 0x{WIT_BASE:x} + 4 * stackWords.length ≤ lo)\n'
        '    {s : State} (hi : imgOk s.mem) {addr : BitVec 64} (h1 : lo ≤ addr.toNat) (h2 : addr.toNat + 8 ≤ 2 ^ 64) (v : BitVec 64) :\n'
        '    imgOk (writeMem s .x addr v).mem :=\n'
        '  writeU64_imgOk hlo hi h1 h2 v\n\n'
        'private theorem writeMem_x_stkOk {lo hi : Nat} {s : State} (hs : stkOk lo hi s.mem) (addr : BitVec 64) (v : BitVec 64) :\n'
        '    stkOk lo hi (writeMem s .x addr v).mem :=\n'
        '  writeU64_stkOk hs addr v\n\n'
        'private theorem stp_x_exec {s : State} {r1 r2 : Reg} {addr : PairAddrMode} {eff : BitVec 64} {wb : Option (Reg × BitVec 64)}\n'
        '    (h : evalPairAddr s .x addr = .ok (eff, wb)) (h1 : wbHasAlias r1 wb = false) (h2 : wbHasAlias r2 wb = false)\n'
        '    (m1 : checkMapped s eff 8 = true) (m2 : checkMapped s (eff + 8#64) 8 = true)\n'
        '    (raw : BitVec 32) : execInstr s raw (.stp .x r1 r2 addr) =\n'
        '      .next (advance (writeMem (writeMem (applyWb s wb) .x eff (s.readGpr r1 .x)) .x (eff + 8#64) (s.readGpr r2 .x))) :=\n'
        '  stp_exec h h1 h2 m1 m2 raw\n\n'
        'private theorem writeMem_x_sp (s : State) (addr v : BitVec 64) : (writeMem s .x addr v).sp = s.sp := by\n'
        '  unfold writeMem State.writeU64 State.writeU32 State.writeByte; rfl\n'
        'private theorem writeMem_x_pc (s : State) (addr v : BitVec 64) : (writeMem s .x addr v).pc = s.pc := by\n'
        '  unfold writeMem State.writeU64 State.writeU32 State.writeByte; rfl\n'
        'private theorem writeMem_x_gprs (s : State) (addr v : BitVec 64) : (writeMem s .x addr v).gprs = s.gprs := by\n'
        '  unfold writeMem State.writeU64 State.writeU32 State.writeByte; rfl\n\n'
        'private theorem writeGpr_pc (s : State) (r : Reg) (wd : Width) (v : BitVec 64) : (s.writeGpr r wd v).pc = s.pc := by\n'
        '  unfold State.writeGpr; split <;> rfl\n'
        'private theorem writeGpr_sp (s : State) (r : Reg) (wd : Width) (v : BitVec 64) : (s.writeGpr r wd v).sp = s.sp := by\n'
        '  unfold State.writeGpr; split <;> rfl\n'
        'private theorem writeGpr_mem (s : State) (r : Reg) (wd : Width) (v : BitVec 64) : (s.writeGpr r wd v).mem = s.mem := by\n'
        '  unfold State.writeGpr; split <;> rfl\n\n'
        'private theorem writeGprSp_eq_writeGpr (s : State) (r : Reg) (hr : r.toNat < 31) (wd : Width) (v : BitVec 64) :\n'
        '    s.writeGprSp r wd v = s.writeGpr r wd v := by\n'
        '  unfold State.writeGprSp State.writeGpr\n'
        '  rw [ite_eq_left hr, ite_eq_left hr]\n\n'
        'private theorem writeGprSp_sp_sp (s : State) (v : BitVec 64) : (s.writeGprSp Reg.sp .x v).sp = v := by\n'
        '  unfold State.writeGprSp Reg.sp State.maskWidth; simp\n'
        'private theorem writeGprSp_sp_pc (s : State) (v : BitVec 64) : (s.writeGprSp Reg.sp .x v).pc = s.pc := by\n'
        '  unfold State.writeGprSp Reg.sp; simp\n'
        'private theorem writeGprSp_sp_mem (s : State) (v : BitVec 64) : (s.writeGprSp Reg.sp .x v).mem = s.mem := by\n'
        '  unfold State.writeGprSp Reg.sp; simp\n'
        'private theorem writeGprSp_sp_gprs (s : State) (v : BitVec 64) : (s.writeGprSp Reg.sp .x v).gprs = s.gprs := by\n'
        '  unfold State.writeGprSp Reg.sp; simp\n\n'
        'private theorem setPc_pc (s : State) (p : BitVec 64) : (s.setPc p).pc = p := rfl\n'
        'private theorem setPc_sp (s : State) (p : BitVec 64) : (s.setPc p).sp = s.sp := rfl\n'
        'private theorem setPc_mem (s : State) (p : BitVec 64) : (s.setPc p).mem = s.mem := rfl\n'
        'private theorem setPc_gprs (s : State) (p : BitVec 64) : (s.setPc p).gprs = s.gprs := rfl\n\n'
        'private theorem advance_pc (s : State) : (advance s).pc = s.pc + 4#64 := rfl\n'
        'private theorem advance_sp (s : State) : (advance s).sp = s.sp := rfl\n'
        'private theorem advance_mem (s : State) : (advance s).mem = s.mem := rfl\n'
        'private theorem advance_gprs (s : State) : (advance s).gprs = s.gprs := rfl\n\n'
        'private theorem gpr_advance (s : State) (r : Nat) : gpr (advance s) r = gpr s r := rfl\n'
        'private theorem gpr_setPc (s : State) (p : BitVec 64) (r : Nat) : gpr (s.setPc p) r = gpr s r := rfl\n\n'
        'private theorem applyWb_sp_some (s : State) (v : BitVec 64) : (applyWb s (some (Reg.sp, v))).sp = v := by\n'
        '  unfold applyWb State.writeGprSp Reg.sp State.maskWidth; simp\n'
        'private theorem applyWb_sp_pc (s : State) (v : BitVec 64) : (applyWb s (some (Reg.sp, v))).pc = s.pc := by\n'
        '  unfold applyWb State.writeGprSp Reg.sp; simp\n'
        'private theorem applyWb_sp_gprs (s : State) (v : BitVec 64) : (applyWb s (some (Reg.sp, v))).gprs = s.gprs := by\n'
        '  unfold applyWb State.writeGprSp Reg.sp; simp\n'
        'private theorem applyWb_sp_mem (s : State) (v : BitVec 64) : (applyWb s (some (Reg.sp, v))).mem = s.mem := by\n'
        '  unfold applyWb State.writeGprSp Reg.sp; simp\n\n'
        f'private theorem hlo_ok : 0x{WIT_BASE:x} + 4 * stackWords.length ≤ 0x{lo:x} := by decide\n\n'
    )
    if countdown:
        lines = [
            f'private theorem step_iter (s0 : State)',
            f'    (hpc0 : s0.pc = pcOf 0x{WIT_BASE:x}#64 0)',
            f'    (himg0 : imgOk s0.mem)',
            f'    (hstk0 : stkOk 0x{lo:x} 0x{WIT_SP:x} s0.mem)',
            f'    (hloR0 : {r_min} + {dec} ≤ (gpr s0 {parity_reg}).toNat)',
            f'    (hltR0 : (gpr s0 {parity_reg}).toNat < 2 ^ 32)',
            f'    (hsp16 : s0.sp.toNat % 16 = 0)',
            f'    (hlo0 : 0x{lo:x} + {frame} ≤ s0.sp.toNat)',
            f'    (hhi0 : s0.sp.toNat ≤ 0x{WIT_SP:x}) :',
            f'    ∃ s\', runN {k} s0 = some s\' ∧',
            f'      s\'.pc = pcOf 0x{WIT_BASE:x}#64 0 ∧',
            f'      s\'.sp = s0.sp - 0x{frame:x}#64 ∧',
            f'      imgOk s\'.mem ∧',
            f'      stkOk 0x{lo:x} 0x{WIT_SP:x} s\'.mem ∧',
            f'      (gpr s\' {parity_reg}).toNat = (gpr s0 {parity_reg}).toNat - {dec} := by',
            f'  have hsp0 : s0.sp = s0.sp - 0x0#64 := by simp',
            f'  have htr_0_{parity_reg} : (gpr s0 {parity_reg}).toNat = (gpr s0 {parity_reg}).toNat - 0 := by omega',
        ]
        tracked = {parity_reg: (0, f'htr_0_{parity_reg}')}
    else:
        lines = [
            f'private theorem step_iter (s0 : State)',
            f'    (hpc0 : s0.pc = pcOf 0x{WIT_BASE:x}#64 0)',
            f'    (himg0 : imgOk s0.mem)',
            f'    (hstk0 : stkOk 0x{lo:x} 0x{WIT_SP:x} s0.mem)',
            f'    (hodd0 : (gpr s0 {parity_reg}).toNat % 2 = 1)',
            f'    (hsp16 : s0.sp.toNat % 16 = 0)',
            f'    (hlo0 : 0x{lo:x} + {frame} ≤ s0.sp.toNat)',
            f'    (hhi0 : s0.sp.toNat ≤ 0x{WIT_SP:x}) :',
            f'    ∃ s\', runN {k} s0 = some s\' ∧',
            f'      s\'.pc = pcOf 0x{WIT_BASE:x}#64 0 ∧',
            f'      s\'.sp = s0.sp - 0x{frame:x}#64 ∧',
            f'      imgOk s\'.mem ∧',
            f'      stkOk 0x{lo:x} 0x{WIT_SP:x} s\'.mem ∧',
            f'      (gpr s\' {parity_reg}).toNat % 2 = 1 := by',
            f'  have hsp0 : s0.sp = s0.sp - 0x0#64 := by simp',
        ]
        odd_var = {parity_reg: 'hodd0'}
    sp_off = 0
    for idx, op in enumerate(ops):
        kind_op = op[0]
        w = op[1]
        sv = f's{idx}'
        nv = f's{idx + 1}'
        lines.append(f'  have hrw{idx} : {sv}.readU32 {sv}.pc = some 0x{w:x}#32 := by rw [hpc{idx}]; exact himg{idx} {idx} 0x{w:x}#32 rfl')
        lines.append(f'  have ha{idx} : {sv}.pc.toNat % 4 = 0 := by rw [hpc{idx}]; exact pc_aligned (by decide) {idx}')
        if kind_op == 'stp_pre':
            _, _, r1, r2, imm7, d = op
            new_off = sp_off + d
            lines.append(f'  have hdec{idx} : decode 0x{w:x}#32 = some (.stp .x {r1}#5 {r2}#5 (.preIdx Reg.sp 0x{imm7:x}#7)) := by kernel_rfl')
            lines.append(f'  have hspn{idx} : {sv}.sp.toNat = s0.sp.toNat - 0x{sp_off:x} := by rw [hsp{idx}, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega')
            if sp_off == 0:
                lines.append(f'  have heff{idx} : {sv}.sp + (0x{imm7:x}#7).signExtend 64 <<< 3 = s0.sp - 0x{new_off:x}#64 := by')
                lines.append(f'    have himm : (0x{imm7:x}#7).signExtend 64 <<< 3 = -(0x{d:x}#64) := by decide')
                lines.append(f'    rw [himm, ← BitVec.sub_eq_add_neg]')
            else:
                lines.append(f'  have heff{idx} : {sv}.sp + (0x{imm7:x}#7).signExtend 64 <<< 3 = s0.sp - 0x{new_off:x}#64 := by')
                lines.append(f'    have himm : (0x{imm7:x}#7).signExtend 64 <<< 3 = -(0x{d:x}#64) := by decide')
                lines.append(f'    rw [himm, hsp{idx}, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-(0x{sp_off:x}#64) + -(0x{d:x}#64) : BitVec 64) = -(0x{new_off:x}#64) by decide]')
            lines.append(f'  have hal{idx} : isAligned {sv}.sp 16 = true := by unfold isAligned; rw [beq_iff_eq]; omega')
            lines.append(f'  have heva{idx} : evalPairAddr {sv} .x (.preIdx Reg.sp 0x{imm7:x}#7) = .ok (s0.sp - 0x{new_off:x}#64, some (Reg.sp, s0.sp - 0x{new_off:x}#64)) := by')
            lines.append(f'    rw [evalPairAddr_pre_sp {sv} 0x{imm7:x}#7 hal{idx}, heff{idx}]')
            lines.append(f'  have hefn{idx} : (s0.sp - 0x{new_off:x}#64).toNat = s0.sp.toNat - 0x{new_off:x} := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega')
            lines.append(f'  have hm1_{idx} : checkMapped {sv} (s0.sp - 0x{new_off:x}#64) 8 = true := checkMapped_stkOk hstk{idx} _ 8 (by omega) (by omega) (by decide)')
            lines.append(f'  have hm2_{idx} : checkMapped {sv} ((s0.sp - 0x{new_off:x}#64) + 8#64) 8 = true := checkMapped_stkOk hstk{idx} _ 8 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by decide)')
            lines.append(f'  let {nv} : State := advance (writeMem (writeMem (applyWb {sv} (some (Reg.sp, s0.sp - 0x{new_off:x}#64))) .x (s0.sp - 0x{new_off:x}#64) ({sv}.readGpr {r1}#5 .x)) .x ((s0.sp - 0x{new_off:x}#64) + 8#64) ({sv}.readGpr {r2}#5 .x))')
            lines.append(f'  have hrun{idx} : runN 1 {sv} = some {nv} := one ((next1_word ha{idx} hrw{idx} hdec{idx}).trans (stp_x_exec heva{idx} rfl rfl hm1_{idx} hm2_{idx} _))')
            lines.append(f'  have hpc{idx + 1} : {nv}.pc = pcOf 0x{WIT_BASE:x}#64 {idx + 1} := by dsimp only [{nv}]; rw [advance_pc, writeMem_x_pc, writeMem_x_pc, applyWb_sp_pc, hpc{idx}, pc_next]')
            lines.append(f'  have hsp{idx + 1} : {nv}.sp = s0.sp - 0x{new_off:x}#64 := by dsimp only [{nv}]; rw [advance_sp, writeMem_x_sp, writeMem_x_sp, applyWb_sp_some]')
            lines.append(f'  have himg{idx + 1} : imgOk {nv}.mem := by')
            lines.append(f'    dsimp only [{nv}]; rw [advance_mem]')
            lines.append(f'    have hmem0 : imgOk (applyWb {sv} (some (Reg.sp, s0.sp - 0x{new_off:x}#64))).mem := by rw [applyWb_sp_mem]; exact himg{idx}')
            lines.append(f'    exact writeMem_x_imgOk hlo_ok (writeMem_x_imgOk hlo_ok hmem0 (by omega) (by omega) _) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) _')
            lines.append(f'  have hstk{idx + 1} : stkOk 0x{lo:x} 0x{WIT_SP:x} {nv}.mem := by')
            lines.append(f'    dsimp only [{nv}]; rw [advance_mem]')
            lines.append(f'    have hmem0 : stkOk 0x{lo:x} 0x{WIT_SP:x} (applyWb {sv} (some (Reg.sp, s0.sp - 0x{new_off:x}#64))).mem := by rw [applyWb_sp_mem]; exact hstk{idx}')
            lines.append(f'    exact writeMem_x_stkOk (writeMem_x_stkOk hmem0 _ _) _ _')
            if countdown:
                for reg_k, (cum, hv) in list(tracked.items()):
                    lines.append(f'  have htr_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat = (gpr s0 {parity_reg}).toNat - {cum} := by')
                    lines.append(f'    dsimp only [{nv}]; rw [gpr_advance]; unfold gpr; rw [writeMem_x_gprs, writeMem_x_gprs, applyWb_sp_gprs]; exact {hv}')
                    tracked[reg_k] = (cum, f'htr_{idx + 1}_{reg_k}')
            else:
                for reg_k, hv in list(odd_var.items()):
                    lines.append(f'  have hodd_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat % 2 = 1 := by')
                    lines.append(f'    dsimp only [{nv}]; rw [gpr_advance]; unfold gpr; rw [writeMem_x_gprs, writeMem_x_gprs, applyWb_sp_gprs]; exact {hv}')
                    odd_var[reg_k] = f'hodd_{idx + 1}_{reg_k}'
            sp_off = new_off
        elif kind_op == 'stp_off':
            _, _, r1, r2, imm7, off = op
            lines.append(f'  have hdec{idx} : decode 0x{w:x}#32 = some (.stp .x {r1}#5 {r2}#5 (.off Reg.sp 0x{imm7:x}#7)) := by kernel_rfl')
            lines.append(f'  have hspn{idx} : {sv}.sp.toNat = s0.sp.toNat - 0x{sp_off:x} := by rw [hsp{idx}, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega')
            lines.append(f'  have heff{idx} : {sv}.sp + (0x{imm7:x}#7).signExtend 64 <<< 3 = s0.sp - 0x{sp_off - off:x}#64 := by')
            lines.append(f'    have himm : (0x{imm7:x}#7).signExtend 64 <<< 3 = 0x{off:x}#64 := by decide')
            lines.append(f'    rw [himm, hsp{idx}, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-(0x{sp_off:x}#64) + 0x{off:x}#64 : BitVec 64) = -(0x{sp_off - off:x}#64) by decide]')
            lines.append(f'  have hal{idx} : isAligned {sv}.sp 16 = true := by unfold isAligned; rw [beq_iff_eq]; omega')
            lines.append(f'  have heva{idx} : evalPairAddr {sv} .x (.off Reg.sp 0x{imm7:x}#7) = .ok (s0.sp - 0x{sp_off - off:x}#64, none) := by')
            lines.append(f'    rw [evalPairAddr_off_sp {sv} 0x{imm7:x}#7 hal{idx}, heff{idx}]')
            lines.append(f'  have hefn{idx} : (s0.sp - 0x{sp_off - off:x}#64).toNat = s0.sp.toNat - 0x{sp_off - off:x} := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega')
            lines.append(f'  have hm1_{idx} : checkMapped {sv} (s0.sp - 0x{sp_off - off:x}#64) 8 = true := checkMapped_stkOk hstk{idx} _ 8 (by omega) (by omega) (by decide)')
            lines.append(f'  have hm2_{idx} : checkMapped {sv} ((s0.sp - 0x{sp_off - off:x}#64) + 8#64) 8 = true := checkMapped_stkOk hstk{idx} _ 8 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by decide)')
            lines.append(f'  let {nv} : State := advance (writeMem (writeMem (applyWb {sv} none) .x (s0.sp - 0x{sp_off - off:x}#64) ({sv}.readGpr {r1}#5 .x)) .x ((s0.sp - 0x{sp_off - off:x}#64) + 8#64) ({sv}.readGpr {r2}#5 .x))')
            lines.append(f'  have hrun{idx} : runN 1 {sv} = some {nv} := one ((next1_word ha{idx} hrw{idx} hdec{idx}).trans (stp_x_exec heva{idx} rfl rfl hm1_{idx} hm2_{idx} _))')
            lines.append(f'  have hpc{idx + 1} : {nv}.pc = pcOf 0x{WIT_BASE:x}#64 {idx + 1} := by dsimp only [{nv}]; rw [advance_pc, writeMem_x_pc, writeMem_x_pc]; change (applyWb {sv} none).pc + 4#64 = _; rw [show (applyWb {sv} none).pc = {sv}.pc from rfl, hpc{idx}, pc_next]')
            lines.append(f'  have hsp{idx + 1} : {nv}.sp = s0.sp - 0x{sp_off:x}#64 := by dsimp only [{nv}]; rw [advance_sp, writeMem_x_sp, writeMem_x_sp]; exact hsp{idx}')
            lines.append(f'  have himg{idx + 1} : imgOk {nv}.mem := by')
            lines.append(f'    dsimp only [{nv}]; rw [advance_mem]')
            lines.append(f'    exact writeMem_x_imgOk hlo_ok (writeMem_x_imgOk hlo_ok himg{idx} (by omega) (by omega) _) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) _')
            lines.append(f'  have hstk{idx + 1} : stkOk 0x{lo:x} 0x{WIT_SP:x} {nv}.mem := by')
            lines.append(f'    dsimp only [{nv}]; rw [advance_mem]')
            lines.append(f'    exact writeMem_x_stkOk (writeMem_x_stkOk hstk{idx} _ _) _ _')
            if countdown:
                for reg_k, (cum, hv) in list(tracked.items()):
                    lines.append(f'  have htr_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat = (gpr s0 {parity_reg}).toNat - {cum} := by')
                    lines.append(f'    dsimp only [{nv}]; rw [gpr_advance]; unfold gpr; rw [writeMem_x_gprs, writeMem_x_gprs]; exact {hv}')
                    tracked[reg_k] = (cum, f'htr_{idx + 1}_{reg_k}')
            else:
                for reg_k, hv in list(odd_var.items()):
                    lines.append(f'  have hodd_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat % 2 = 1 := by')
                    lines.append(f'    dsimp only [{nv}]; rw [gpr_advance]; unfold gpr; rw [writeMem_x_gprs, writeMem_x_gprs]; exact {hv}')
                    odd_var[reg_k] = f'hodd_{idx + 1}_{reg_k}'
        elif kind_op == 'sub_sp':
            _, _, imm12 = op
            new_off = sp_off + imm12
            lines.append(f'  have hdec{idx} : decode 0x{w:x}#32 = some (.addSubImm .sub .x Reg.sp Reg.sp 0x{imm12:x}#12 false) := by kernel_rfl')
            lines.append(f'  let {nv} : State := advance ({sv}.writeGprSp Reg.sp .x (evalAddSub .sub .x ({sv}.readGprSp Reg.sp .x) ((0x{imm12:x}#12 : BitVec 12).setWidth 64)).1)')
            lines.append(f'  have hrun{idx} : runN 1 {sv} = some {nv} := one ((next1_word ha{idx} hrw{idx} hdec{idx}).trans (by simp only [execInstr, evalAddSub, AddSubOp.setsFlags, Bool.false_eq_true, ite_false]; rfl))')
            lines.append(f'  have hpc{idx + 1} : {nv}.pc = pcOf 0x{WIT_BASE:x}#64 {idx + 1} := by dsimp only [{nv}]; rw [advance_pc, writeGprSp_sp_pc, hpc{idx}, pc_next]')
            lines.append(f'  have hsp{idx + 1} : {nv}.sp = s0.sp - 0x{new_off:x}#64 := by')
            lines.append(f'    dsimp only [{nv}]; rw [advance_sp, writeGprSp_sp_sp]')
            lines.append(f'    have hspn : {sv}.sp.toNat = s0.sp.toNat - 0x{sp_off:x} := by rw [hsp{idx}, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega')
            lines.append(f'    show (evalAddSub .sub .x {sv}.sp 0x{imm12:x}#64).1 = s0.sp - 0x{new_off:x}#64')
            lines.append(f'    apply BitVec.eq_of_toNat_eq; simp only [evalAddSub, addWithCarry, BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not, ite_true]; omega')
            lines.append(f'  have himg{idx + 1} : imgOk {nv}.mem := by dsimp only [{nv}]; rw [advance_mem, writeGprSp_sp_mem]; exact himg{idx}')
            lines.append(f'  have hstk{idx + 1} : stkOk 0x{lo:x} 0x{WIT_SP:x} {nv}.mem := by dsimp only [{nv}]; rw [advance_mem, writeGprSp_sp_mem]; exact hstk{idx}')
            if countdown:
                for reg_k, (cum, hv) in list(tracked.items()):
                    lines.append(f'  have htr_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat = (gpr s0 {parity_reg}).toNat - {cum} := by')
                    lines.append(f'    dsimp only [{nv}]; rw [gpr_advance]; unfold gpr; rw [writeGprSp_sp_gprs]; exact {hv}')
                    tracked[reg_k] = (cum, f'htr_{idx + 1}_{reg_k}')
            else:
                for reg_k, hv in list(odd_var.items()):
                    lines.append(f'  have hodd_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat % 2 = 1 := by')
                    lines.append(f'    dsimp only [{nv}]; rw [gpr_advance]; unfold gpr; rw [writeGprSp_sp_gprs]; exact {hv}')
                    odd_var[reg_k] = f'hodd_{idx + 1}_{reg_k}'
            sp_off = new_off
        elif kind_op == 'addsub_imm':
            _, _, is_sub, is_x, rd, rn, imm12 = op
            op_s = '.sub' if is_sub else '.add'
            wd_s = '.x' if is_x else '.w'
            lem = 'sub_odd' if is_sub else 'add_odd'
            lines.append(f'  have hdec{idx} : decode 0x{w:x}#32 = some (.addSubImm {op_s} {wd_s} {rd}#5 {rn}#5 0x{imm12:x}#12 false) := by kernel_rfl')
            lines.append(f'  let {nv} : State := advance ({sv}.writeGpr {rd}#5 {wd_s} (evalAddSub {op_s} {wd_s} ({sv}.readGprSp {rn}#5 {wd_s}) ((0x{imm12:x}#12 : BitVec 12).setWidth 64)).1)')
            lines.append(f'  have hrun{idx} : runN 1 {sv} = some {nv} := one ((next1_word ha{idx} hrw{idx} hdec{idx}).trans (by simp only [execInstr, evalAddSub, AddSubOp.setsFlags, Bool.false_eq_true, ite_false, writeGprSp_eq_writeGpr {sv} {rd}#5 (by decide)]; rfl))')
            lines.append(f'  have hpc{idx + 1} : {nv}.pc = pcOf 0x{WIT_BASE:x}#64 {idx + 1} := by dsimp only [{nv}]; rw [advance_pc, writeGpr_pc, hpc{idx}, pc_next]')
            lines.append(f'  have hsp{idx + 1} : {nv}.sp = s0.sp - 0x{sp_off:x}#64 := by dsimp only [{nv}]; rw [advance_sp, writeGpr_sp, hsp{idx}]')
            lines.append(f'  have himg{idx + 1} : imgOk {nv}.mem := by dsimp only [{nv}]; rw [advance_mem, writeGpr_mem]; exact himg{idx}')
            lines.append(f'  have hstk{idx + 1} : stkOk 0x{lo:x} 0x{WIT_SP:x} {nv}.mem := by dsimp only [{nv}]; rw [advance_mem, writeGpr_mem]; exact hstk{idx}')
            if countdown:
                new_tracked = {}
                for reg_k, (cum, hv) in list(tracked.items()):
                    if reg_k != rd:
                        lines.append(f'  have htr_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat = (gpr s0 {parity_reg}).toNat - {cum} := by')
                        lines.append(f'    dsimp only [{nv}]; rw [gpr_advance, writeGpr_other (rd := {rd}#5) {wd_s} (by decide) _]; exact {hv}')
                        new_tracked[reg_k] = (cum, f'htr_{idx + 1}_{reg_k}')
                if rn in tracked and rd != 31 and ((is_sub and tracked[rn][0] + imm12 <= dec) or (not is_sub and imm12 == 0)):
                    rcum, rhv = tracked[rn]
                    ncum = rcum + imm12 if is_sub else rcum
                    lines.append(f'  have htr_{idx + 1}_{rd} : (gpr {nv} {rd}).toNat = (gpr s0 {parity_reg}).toNat - {ncum} := by')
                    lines.append(f'    dsimp only [{nv}]; rw [gpr_advance]')
                    lines.append(f'    have hself := writeGpr_self (s := {sv}) (r := {rd}#5) {wd_s} (by decide) (evalAddSub {op_s} {wd_s} ({sv}.readGprSp {rn}#5 {wd_s}) ((0x{imm12:x}#12 : BitVec 12).setWidth 64)).1')
                    lines.append(f'    change gpr ({sv}.writeGpr {rd}#5 {wd_s} (evalAddSub {op_s} {wd_s} ({sv}.readGprSp {rn}#5 {wd_s}) ((0x{imm12:x}#12 : BitVec 12).setWidth 64)).1) {rd} = _ at hself')
                    lines.append(f'    rw [hself]')
                    lines.append(f'    have hsrc : ({sv}.readGpr {rn}#5 {wd_s}).toNat = (gpr s0 {parity_reg}).toNat - {rcum} := by rw [readGpr_toNat_eq {wd_s} (by decide) (by omega)]; omega')
                    if is_sub:
                        lines.append(f'    have hsub := sub_eq_nat {wd_s} ({sv}.readGpr {rn}#5 {wd_s}) 0x{imm12:x}#64 (by rw [maskWidth_toNat_eq (by omega), BitVec.toNat_ofNat]; omega)')
                        lines.append(f'    rw [maskWidth_toNat_eq (by rw [hsub, maskWidth_toNat_eq (by omega), BitVec.toNat_ofNat]; omega), hsub, maskWidth_toNat_eq (by omega), BitVec.toNat_ofNat]; omega')
                    else:
                        lines.append(f'    have hadd := add_eq_nat {wd_s} ({sv}.readGpr {rn}#5 {wd_s}) 0x0#64 (by rw [maskWidth_toNat_eq (by omega), BitVec.toNat_ofNat]; omega)')
                        lines.append(f'    rw [maskWidth_toNat_eq (by rw [hadd, maskWidth_toNat_eq (by omega), BitVec.toNat_ofNat]; omega), hadd, maskWidth_toNat_eq (by omega), BitVec.toNat_ofNat]; omega')
                    new_tracked[rd] = (ncum, f'htr_{idx + 1}_{rd}')
                tracked = new_tracked
            else:
                new_odd = {}
                for reg_k, hv in list(odd_var.items()):
                    if reg_k != rd:
                        lines.append(f'  have hodd_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat % 2 = 1 := by')
                        lines.append(f'    dsimp only [{nv}]; rw [gpr_advance, writeGpr_other (rd := {rd}#5) {wd_s} (by decide) _]; exact {hv}')
                        new_odd[reg_k] = f'hodd_{idx + 1}_{reg_k}'
                if rn in odd_var and imm12 % 2 == 0 and rd != 31:
                    lines.append(f'  have hodd_{idx + 1}_{rd} : (gpr {nv} {rd}).toNat % 2 = 1 := by')
                    lines.append(f'    dsimp only [{nv}]; rw [gpr_advance]')
                    lines.append(f'    have hself := writeGpr_self (s := {sv}) (r := {rd}#5) {wd_s} (by decide) (evalAddSub {op_s} {wd_s} ({sv}.readGprSp {rn}#5 {wd_s}) ((0x{imm12:x}#12 : BitVec 12).setWidth 64)).1')
                    lines.append(f'    change gpr ({sv}.writeGpr {rd}#5 {wd_s} (evalAddSub {op_s} {wd_s} ({sv}.readGprSp {rn}#5 {wd_s}) ((0x{imm12:x}#12 : BitVec 12).setWidth 64)).1) {rd} = _ at hself')
                    lines.append(f'    rw [hself]')
                    lines.append(f'    exact maskWidth_odd ({lem} {wd_s} ({sv}.readGpr {rn}#5 {wd_s}) 0x{imm12:x}#64 (readGpr_odd {wd_s} (by decide) {odd_var[rn]}) (by decide))')
                    new_odd[rd] = f'hodd_{idx + 1}_{rd}'
                odd_var = new_odd
        elif kind_op == 'addsub_reg':
            _, _, is_sub, is_x, rd, rn, rm, sh_name, imm6 = op
            op_s = '.sub' if is_sub else '.add'
            wd_s = '.x' if is_x else '.w'
            lines.append(f'  have hdec{idx} : decode 0x{w:x}#32 = some (.addSubReg {op_s} {wd_s} {rd}#5 {rn}#5 {rm}#5 .{sh_name} {imm6}#6) := by kernel_rfl')
            lines.append(f'  let {nv} : State := advance ({sv}.writeGpr {rd}#5 {wd_s} (evalAddSub {op_s} {wd_s} ({sv}.readGpr {rn}#5 {wd_s}) (applyShift {wd_s} .{sh_name} ({sv}.readGpr {rm}#5 {wd_s}) {imm6})).1)')
            lines.append(f'  have hrun{idx} : runN 1 {sv} = some {nv} := one ((next1_word ha{idx} hrw{idx} hdec{idx}).trans rfl)')
            lines.append(f'  have hpc{idx + 1} : {nv}.pc = pcOf 0x{WIT_BASE:x}#64 {idx + 1} := by dsimp only [{nv}]; rw [advance_pc, writeGpr_pc, hpc{idx}, pc_next]')
            lines.append(f'  have hsp{idx + 1} : {nv}.sp = s0.sp - 0x{sp_off:x}#64 := by dsimp only [{nv}]; rw [advance_sp, writeGpr_sp, hsp{idx}]')
            lines.append(f'  have himg{idx + 1} : imgOk {nv}.mem := by dsimp only [{nv}]; rw [advance_mem, writeGpr_mem]; exact himg{idx}')
            lines.append(f'  have hstk{idx + 1} : stkOk 0x{lo:x} 0x{WIT_SP:x} {nv}.mem := by dsimp only [{nv}]; rw [advance_mem, writeGpr_mem]; exact hstk{idx}')
            if countdown:
                new_tracked = {}
                for reg_k, (cum, hv) in list(tracked.items()):
                    if reg_k != rd:
                        lines.append(f'  have htr_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat = (gpr s0 {parity_reg}).toNat - {cum} := by')
                        lines.append(f'    dsimp only [{nv}]; rw [gpr_advance, writeGpr_other (rd := {rd}#5) {wd_s} (by decide) _]; exact {hv}')
                        new_tracked[reg_k] = (cum, f'htr_{idx + 1}_{reg_k}')
                tracked = new_tracked
            else:
                new_odd = {}
                for reg_k, hv in list(odd_var.items()):
                    if reg_k != rd:
                        lines.append(f'  have hodd_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat % 2 = 1 := by')
                        lines.append(f'    dsimp only [{nv}]; rw [gpr_advance, writeGpr_other (rd := {rd}#5) {wd_s} (by decide) _]; exact {hv}')
                        new_odd[reg_k] = f'hodd_{idx + 1}_{reg_k}'
                odd_var = new_odd
        elif kind_op == 'mov_reg':
            _, _, is_x, rd, rm = op
            wd_s = '.x' if is_x else '.w'
            lines.append(f'  have hdec{idx} : decode 0x{w:x}#32 = some (.logicReg .orr {wd_s} {rd}#5 Reg.zr {rm}#5 .lsl 0#6) := by kernel_rfl')
            lines.append(f'  let {nv} : State := advance ({sv}.writeGpr {rd}#5 {wd_s} ({sv}.readGpr {rm}#5 {wd_s}))')
            lines.append(f'  have hrun{idx} : runN 1 {sv} = some {nv} := one ((next1_word ha{idx} hrw{idx} hdec{idx}).trans (mov_reg_exec {sv} _ {wd_s} {rd}#5 {rm}#5))')
            lines.append(f'  have hpc{idx + 1} : {nv}.pc = pcOf 0x{WIT_BASE:x}#64 {idx + 1} := by dsimp only [{nv}]; rw [advance_pc, writeGpr_pc, hpc{idx}, pc_next]')
            lines.append(f'  have hsp{idx + 1} : {nv}.sp = s0.sp - 0x{sp_off:x}#64 := by dsimp only [{nv}]; rw [advance_sp, writeGpr_sp, hsp{idx}]')
            lines.append(f'  have himg{idx + 1} : imgOk {nv}.mem := by dsimp only [{nv}]; rw [advance_mem, writeGpr_mem]; exact himg{idx}')
            lines.append(f'  have hstk{idx + 1} : stkOk 0x{lo:x} 0x{WIT_SP:x} {nv}.mem := by dsimp only [{nv}]; rw [advance_mem, writeGpr_mem]; exact hstk{idx}')
            if countdown:
                new_tracked = {}
                for reg_k, (cum, hv) in list(tracked.items()):
                    if reg_k != rd:
                        lines.append(f'  have htr_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat = (gpr s0 {parity_reg}).toNat - {cum} := by')
                        lines.append(f'    dsimp only [{nv}]; rw [gpr_advance, writeGpr_other (rd := {rd}#5) {wd_s} (by decide) _]; exact {hv}')
                        new_tracked[reg_k] = (cum, f'htr_{idx + 1}_{reg_k}')
                if rm in tracked and rd != 31:
                    rcum, rhv = tracked[rm]
                    lines.append(f'  have htr_{idx + 1}_{rd} : (gpr {nv} {rd}).toNat = (gpr s0 {parity_reg}).toNat - {rcum} := by')
                    lines.append(f'    dsimp only [{nv}]; rw [gpr_advance]')
                    lines.append(f'    have hself := writeGpr_self (s := {sv}) (r := {rd}#5) {wd_s} (by decide) ({sv}.readGpr {rm}#5 {wd_s})')
                    lines.append(f'    change gpr ({sv}.writeGpr {rd}#5 {wd_s} ({sv}.readGpr {rm}#5 {wd_s})) {rd} = _ at hself')
                    lines.append(f'    rw [hself, maskWidth_toNat_eq (by rw [readGpr_toNat_eq {wd_s} (by decide) (by omega)]; omega), readGpr_toNat_eq {wd_s} (by decide) (by omega)]; omega')
                    new_tracked[rd] = (rcum, f'htr_{idx + 1}_{rd}')
                tracked = new_tracked
            else:
                new_odd = {}
                for reg_k, hv in list(odd_var.items()):
                    if reg_k != rd:
                        lines.append(f'  have hodd_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat % 2 = 1 := by')
                        lines.append(f'    dsimp only [{nv}]; rw [gpr_advance, writeGpr_other (rd := {rd}#5) {wd_s} (by decide) _]; exact {hv}')
                        new_odd[reg_k] = f'hodd_{idx + 1}_{reg_k}'
                if rm in odd_var and rd != 31:
                    lines.append(f'  have hodd_{idx + 1}_{rd} : (gpr {nv} {rd}).toNat % 2 = 1 := by')
                    lines.append(f'    dsimp only [{nv}]; rw [gpr_advance]')
                    lines.append(f'    have hself := writeGpr_self (s := {sv}) (r := {rd}#5) {wd_s} (by decide) ({sv}.readGpr {rm}#5 {wd_s})')
                    lines.append(f'    change gpr ({sv}.writeGpr {rd}#5 {wd_s} ({sv}.readGpr {rm}#5 {wd_s})) {rd} = _ at hself')
                    lines.append(f'    rw [hself]; exact maskWidth_odd (readGpr_odd {wd_s} (by decide) {odd_var[rm]})')
                    new_odd[rd] = f'hodd_{idx + 1}_{rd}'
                odd_var = new_odd
        elif kind_op == 'cbz_odd':
            _, _, is_x, rt, imm19 = op
            wd_s = '.x' if is_x else '.w'
            lines.append(f'  have hdec{idx} : decode 0x{w:x}#32 = some (.cbz {wd_s} {rt}#5 0x{imm19:x}#19) := by kernel_rfl')
            lines.append(f'  let {nv} : State := advance {sv}')
            if countdown:
                rcum, rhv = tracked[rt]
                lines.append(f'  have hnz{idx} : ({sv}.readGpr {rt}#5 {wd_s} == 0#64) = false := readGpr_ne_zero_pos {wd_s} (by decide) (by omega) (by omega)')
            else:
                lines.append(f'  have hnz{idx} : ({sv}.readGpr {rt}#5 {wd_s} == 0#64) = false := readGpr_ne_zero {wd_s} (by decide) {odd_var[rt]}')
            lines.append(f'  have hrun{idx} : runN 1 {sv} = some {nv} := one ((next1_word ha{idx} hrw{idx} hdec{idx}).trans (by simp only [execInstr, hnz{idx}, Bool.false_eq_true, ite_false]; rfl))')
            lines.append(f'  have hpc{idx + 1} : {nv}.pc = pcOf 0x{WIT_BASE:x}#64 {idx + 1} := by dsimp only [{nv}]; rw [advance_pc, hpc{idx}, pc_next]')
            lines.append(f'  have hsp{idx + 1} : {nv}.sp = s0.sp - 0x{sp_off:x}#64 := hsp{idx}')
            lines.append(f'  have himg{idx + 1} : imgOk {nv}.mem := himg{idx}')
            lines.append(f'  have hstk{idx + 1} : stkOk 0x{lo:x} 0x{WIT_SP:x} {nv}.mem := hstk{idx}')
            if countdown:
                for reg_k, (cum, hv) in list(tracked.items()):
                    lines.append(f'  have htr_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat = (gpr s0 {parity_reg}).toNat - {cum} := {hv}')
                    tracked[reg_k] = (cum, f'htr_{idx + 1}_{reg_k}')
            else:
                for reg_k, hv in list(odd_var.items()):
                    lines.append(f'  have hodd_{idx + 1}_{reg_k} : (gpr {nv} {reg_k}).toNat % 2 = 1 := {hv}')
                    odd_var[reg_k] = f'hodd_{idx + 1}_{reg_k}'
        elif kind_op == 'bl_self':
            _, _, imm26 = op
            lines.append(f'  have hdec{idx} : decode 0x{w:x}#32 = some (.bl 0x{imm26:x}#26) := by kernel_rfl')
            lines.append(f'  let {nv} : State := ({sv}.writeGpr Reg.lr .x ({sv}.pc + 4#64)).setPc ({sv}.pc + ((0x{imm26:x}#26 : BitVec 26).signExtend 64 <<< 2))')
            lines.append(f'  have hrun{idx} : runN 1 {sv} = some {nv} := one ((next1_word ha{idx} hrw{idx} hdec{idx}).trans rfl)')
            lines.append(f'  have hpc{idx + 1} : {nv}.pc = pcOf 0x{WIT_BASE:x}#64 0 := by dsimp only [{nv}]; rw [setPc_pc, hpc{idx}]; decide')
            lines.append(f'  have hsp{idx + 1} : {nv}.sp = s0.sp - 0x{frame:x}#64 := by dsimp only [{nv}]; rw [setPc_sp, writeGpr_sp, hsp{idx}]')
            lines.append(f'  have himg{idx + 1} : imgOk {nv}.mem := by dsimp only [{nv}]; rw [setPc_mem, writeGpr_mem]; exact himg{idx}')
            lines.append(f'  have hstk{idx + 1} : stkOk 0x{lo:x} 0x{WIT_SP:x} {nv}.mem := by dsimp only [{nv}]; rw [setPc_mem, writeGpr_mem]; exact hstk{idx}')
            if countdown:
                lines.append(f'  have htr_{idx + 1}_{parity_reg} : (gpr {nv} {parity_reg}).toNat = (gpr s0 {parity_reg}).toNat - {dec} := by')
                lines.append(f'    dsimp only [{nv}]; rw [gpr_setPc, writeGpr_other (rd := Reg.lr) .x (by decide) _]; exact {tracked[parity_reg][1]}')
            else:
                lines.append(f'  have hodd_{idx + 1}_{parity_reg} : (gpr {nv} {parity_reg}).toNat % 2 = 1 := by')
                lines.append(f'    dsimp only [{nv}]; rw [gpr_setPc, writeGpr_other (rd := Reg.lr) .x (by decide) _]; exact {odd_var[parity_reg]}')
    final_prop = f'htr_{k}_{parity_reg}' if countdown else f'hodd_{k}_{parity_reg}'
    lines.append(f'  refine ⟨s{k}, ?_, hpc{k}, hsp{k}, himg{k}, hstk{k}, {final_prop}⟩')
    chain = ''
    for idx in range(k):
        chain += f'  have hrun_to_{idx + 1} : runN {idx + 1} s0 = some s{idx + 1} := '
        if idx == 0:
            chain += 'hrun0\n'
        else:
            chain += f'by rw [show {idx + 1} = {idx} + 1 by omega, runN_add, hrun_to_{idx}]; exact hrun{idx}\n'
    lines[-1] = chain + lines[-1]
    lines.append(f'  exact hrun_to_{k}\n')
    if countdown:
        init_val = n_iters * dec + r_min
        tail = (
            '\nprivate theorem rec_iter (n : Nat) :\n'
            '    ∀ (s : State),\n'
            f'      s.pc = pcOf 0x{WIT_BASE:x}#64 0 →\n'
            '      imgOk s.mem →\n'
            f'      stkOk 0x{lo:x} 0x{WIT_SP:x} s.mem →\n'
            f'      {r_min} + n * {dec} ≤ (gpr s {parity_reg}).toNat →\n'
            f'      (gpr s {parity_reg}).toNat < 2 ^ 32 →\n'
            '      s.sp.toNat % 16 = 0 →\n'
            f'      0x{lo:x} + n * {frame} ≤ s.sp.toNat →\n'
            f'      s.sp.toNat ≤ 0x{WIT_SP:x} →\n'
            f'      ∃ s\', runN (n * {k}) s = some s\' ∧\n'
            f'        s\'.pc = pcOf 0x{WIT_BASE:x}#64 0 ∧\n'
            f'        s\'.sp = s.sp - BitVec.ofNat 64 (n * {frame}) := by\n'
            '  induction n with\n'
            '  | zero =>\n'
            '    intro s hpc _ _ _ _ _ _ _\n'
            '    exact ⟨s, rfl, hpc, by simp⟩\n'
            '  | succ n ih =>\n'
            '    intro s hpc himg hstk hloR hltR hsp16 hlo hhi\n'
            f'    obtain ⟨s1, hr1, hpc1, hsp1, himg1, hstk1, hrR1⟩ := step_iter s hpc himg hstk (by omega) hltR hsp16 (by omega) hhi\n'
            f'    have hsp1n : s1.sp.toNat = s.sp.toNat - {frame} := by have := s.sp.isLt; rw [hsp1, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega\n'
            '    obtain ⟨s2, hr2, hpc2, hsp2⟩ := ih s1 hpc1 himg1 hstk1 (by omega) (by omega) (by omega) (by omega) (by omega)\n'
            '    refine ⟨s2, ?_, hpc2, ?_⟩\n'
            f'    · rw [show (n + 1) * {k} = {k} + n * {k} by omega, runN_add, hr1]; exact hr2\n'
            '    · rw [hsp2, hsp1]; have := s.sp.isLt; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega\n\n'
            f'theorem {thm_name} : ∀ (s0 : State),\n'
            f'    s0.pc = 0x{WIT_BASE:x}#64 →\n'
            f'    s0.sp = 0x{WIT_SP:x}#64 →\n'
            '    imgOk s0.mem →\n'
            f'    stkOk 0x{lo:x} 0x{WIT_SP:x} s0.mem →\n'
            f'    (gpr s0 {parity_reg}).toNat = {init_val} →\n'
            f'    ∃ s\', runN ({n_iters} * {k}) s0 = some s\' ∧\n'
            f'      s\'.sp = 0x{WIT_SP - n_iters * frame:x}#64 ∧\n'
            f'      s\'.pc = 0x{WIT_BASE:x}#64 := by\n'
            '  intro s0 hpc hsp himg hstk hg\n'
            f'  obtain ⟨s\', hr, hpc\', hsp\'⟩ := rec_iter {n_iters} s0 (by rw [hpc]; rfl) himg hstk (by omega) (by omega) (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)\n'
            f'  exact ⟨s\', hr, by rw [hsp\', hsp]; decide, hpc\'⟩\n\n'
            f'#print axioms {thm_name}\n'
        )
    else:
        tail = (
            '\nprivate theorem rec_iter (n : Nat) :\n'
            '    ∀ (s : State),\n'
            f'      s.pc = pcOf 0x{WIT_BASE:x}#64 0 →\n'
            '      imgOk s.mem →\n'
            f'      stkOk 0x{lo:x} 0x{WIT_SP:x} s.mem →\n'
            f'      (gpr s {parity_reg}).toNat % 2 = 1 →\n'
            '      s.sp.toNat % 16 = 0 →\n'
            f'      0x{lo:x} + n * {frame} ≤ s.sp.toNat →\n'
            f'      s.sp.toNat ≤ 0x{WIT_SP:x} →\n'
            f'      ∃ s\', runN (n * {k}) s = some s\' ∧\n'
            f'        s\'.pc = pcOf 0x{WIT_BASE:x}#64 0 ∧\n'
            f'        s\'.sp = s.sp - BitVec.ofNat 64 (n * {frame}) := by\n'
            '  induction n with\n'
            '  | zero =>\n'
            '    intro s hpc _ _ _ _ _ _\n'
            '    exact ⟨s, rfl, hpc, by simp⟩\n'
            '  | succ n ih =>\n'
            '    intro s hpc himg hstk hodd hsp16 hlo hhi\n'
            f'    obtain ⟨s1, hr1, hpc1, hsp1, himg1, hstk1, hodd1⟩ := step_iter s hpc himg hstk hodd hsp16 (by omega) hhi\n'
            f'    have hsp1n : s1.sp.toNat = s.sp.toNat - {frame} := by have := s.sp.isLt; rw [hsp1, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega\n'
            '    obtain ⟨s2, hr2, hpc2, hsp2⟩ := ih s1 hpc1 himg1 hstk1 hodd1 (by omega) (by omega) (by omega)\n'
            '    refine ⟨s2, ?_, hpc2, ?_⟩\n'
            f'    · rw [show (n + 1) * {k} = {k} + n * {k} by omega, runN_add, hr1]; exact hr2\n'
            '    · rw [hsp2, hsp1]; have := s.sp.isLt; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega\n\n'
            f'theorem {thm_name} : ∀ (s0 : State),\n'
            f'    s0.pc = 0x{WIT_BASE:x}#64 →\n'
            f'    s0.sp = 0x{WIT_SP:x}#64 →\n'
            '    imgOk s0.mem →\n'
            f'    stkOk 0x{lo:x} 0x{WIT_SP:x} s0.mem →\n'
            f'    (gpr s0 {parity_reg}).toNat % 2 = 1 →\n'
            f'    ∃ s\', runN ({n_iters} * {k}) s0 = some s\' ∧\n'
            f'      s\'.sp = 0x{WIT_SP - n_iters * frame:x}#64 ∧\n'
            f'      s\'.pc = 0x{WIT_BASE:x}#64 := by\n'
            '  intro s0 hpc hsp himg hstk hodd\n'
            f'  obtain ⟨s\', hr, hpc\', hsp\'⟩ := rec_iter {n_iters} s0 (by rw [hpc]; rfl) himg hstk hodd (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)\n'
            f'  exact ⟨s\', hr, by rw [hsp\', hsp]; decide, hpc\'⟩\n\n'
            f'#print axioms {thm_name}\n'
        )
    return head + '\n'.join(lines) + tail


def find_stack_witness(obj, d, sig):
    args = sig[0]
    int_args = [i for i, t in enumerate(args) if isinstance(t, str) and t in ('u8', 'i8', 'u16', 'i16', 'u32', 'i32', 'u64', 'i64')]
    if not int_args:
        return None
    patched = _patch_func_with_callees(obj, d, max_callees=0)
    if patched is None:
        return None
    code, calls, _, _, _ = patched
    sh_names = ('lsl', 'lsr', 'asr', 'ror')
    for parity_arg in int_args:
        gp_idx = 0
        parity_reg = None
        for i, t in enumerate(args):
            if isinstance(t, str) and t in ('f32', 'f64'):
                continue
            if i == parity_arg:
                parity_reg = gp_idx
                break
            gp_idx += 1
        if parity_reg is None or parity_reg >= 8:
            continue
        odds = {parity_reg}
        tracked = {parity_reg: 0}
        cbz_cums = []
        sp_off = 0
        ops = []
        ok_parity = False
        ok_countdown = False
        for idx in range(min(40, len(code) // 4)):
            pc = WIT_BASE + 4 * idx
            w, = struct.unpack_from('<I', code, 4 * idx)
            if pc in calls:
                break
            if (w >> 26) == 0b100101:
                imm26 = w & 0x3ffffff
                target = (pc + 4 * _wit_sext(imm26, 26)) & 0xffffffffffffffff
                if target == WIT_BASE and sp_off > 0 and sp_off % 16 == 0 and parity_reg != 30:
                    if parity_reg in odds:
                        ops.append(('bl_self', w, imm26))
                        ok_parity = True
                    elif parity_reg in tracked and tracked[parity_reg] > 0:
                        ops.append(('bl_self', w, imm26))
                        ok_countdown = True
                break
            if (w & 0x3e000000) == 0x28000000:
                opc, L, mode = (w >> 30) & 3, (w >> 22) & 1, (w >> 23) & 3
                imm7 = (w >> 15) & 0x7f
                rt2, rn, rt = (w >> 10) & 31, (w >> 5) & 31, w & 31
                if opc != 2 or L != 0 or rn != 31:
                    break
                off = _wit_sext(imm7, 7) * 8
                if mode == 3 and off < 0 and (-off) >= 16 and (-off) % 16 == 0:
                    ops.append(('stp_pre', w, rt, rt2, imm7, -off))
                    sp_off += -off
                    continue
                if mode == 2 and off >= 0 and off + 16 <= sp_off:
                    ops.append(('stp_off', w, rt, rt2, imm7, off))
                    continue
                break
            if (w & 0x1f800000) == 0x11000000:
                sf, op, sflag, sh = (w >> 31) & 1, (w >> 30) & 1, (w >> 29) & 1, (w >> 22) & 1
                imm12 = (w >> 10) & 0xfff
                rn, rd = (w >> 5) & 31, w & 31
                if sflag or sh:
                    break
                if rd == 31 and rn == 31 and op == 1 and sf == 1 and imm12 > 0 and imm12 % 16 == 0:
                    ops.append(('sub_sp', w, imm12))
                    sp_off += imm12
                    continue
                if rd != 31:
                    ops.append(('addsub_imm', w, bool(op), bool(sf), rd, rn, imm12))
                    if rn != 31 and rn in odds and imm12 % 2 == 0:
                        odds.add(rd)
                    else:
                        odds.discard(rd)
                    if rn != 31 and rn in tracked and (op == 1 or imm12 == 0):
                        tracked[rd] = tracked[rn] + (imm12 if op == 1 else 0)
                    else:
                        tracked.pop(rd, None)
                    continue
                break
            if (w & 0x1f200000) == 0x0b000000:
                sf, op, sflag = (w >> 31) & 1, (w >> 30) & 1, (w >> 29) & 1
                shift, rm, imm6, rn, rd = (w >> 22) & 3, (w >> 16) & 31, (w >> 10) & 0x3f, (w >> 5) & 31, w & 31
                if sflag or rd == 31:
                    break
                ops.append(('addsub_reg', w, bool(op), bool(sf), rd, rn, rm, sh_names[shift], imm6))
                odds.discard(rd)
                tracked.pop(rd, None)
                continue
            if (w & 0x7fe0ffe0) == 0x2a0003e0:
                sf = (w >> 31) & 1
                rm, rd = (w >> 16) & 31, w & 31
                if rd == 31:
                    break
                ops.append(('mov_reg', w, bool(sf), rd, rm))
                if rm != 31 and rm in odds:
                    odds.add(rd)
                else:
                    odds.discard(rd)
                if rm != 31 and rm in tracked:
                    tracked[rd] = tracked[rm]
                else:
                    tracked.pop(rd, None)
                continue
            if (w & 0x7f000000) == 0x34000000:
                sf = (w >> 31) & 1
                imm19 = (w >> 5) & 0x7ffff
                rt = w & 31
                if rt == 31 or (rt not in odds and rt not in tracked):
                    break
                ops.append(('cbz_odd', w, bool(sf), rt, imm19))
                if rt in tracked:
                    cbz_cums.append(tracked[rt])
                continue
            break
        if not (ok_parity or ok_countdown):
            continue
        n_iters = ((8 << 20) // sp_off) + 1
        lo = WIT_SP - n_iters * sp_off
        if lo < WIT_BASE + 4 * len(code) // 4 + 0x10000:
            continue
        if ok_parity:
            tup = tuple(1 if i == parity_arg else (0 if isinstance(t, str) else ('ptr', 0)) for i, t in enumerate(args))
            lay = _wit_layout(sig, tup)
            if lay is None:
                continue
            _, _, _, details, _, _ = lay
            return code, sp_off, parity_reg, ops, lo, n_iters, details, 0
        dec = tracked[parity_reg]
        if any(c > dec for c in cbz_cums):
            continue
        init_val = n_iters * dec + 1
        t_arg = args[parity_arg]
        t_hi = (1 << (8 * SIZE[t_arg])) - 1 if t_arg[0] == 'u' else (1 << (8 * SIZE[t_arg] - 1)) - 1
        if init_val >= (1 << 32) or init_val > t_hi:
            continue
        tup = tuple(init_val if i == parity_arg else (0 if isinstance(t, str) else ('ptr', 0)) for i, t in enumerate(args))
        lay = _wit_layout(sig, tup)
        if lay is None:
            continue
        _, _, _, details, _, _ = lay
        return code, sp_off, parity_reg, ops, lo, n_iters, details, dec
    return None


def find_witness(obj, d, sig, want, allow_malloc_zero=False, externs=None, own=None, with_callees=False):
    if want == 'align':
        for t in sig[0]:
            if isinstance(t, dict) and 'ptr' in t and t.get('align', 1) > 0x10000:
                return None
    if with_callees:
        patched = _patch_func_with_callees(obj, d)
        if patched is None:
            return None
        code, calls, segs, ro_ranges, extra_code = patched
    else:
        patched = _patch_func(obj, d)
        if patched is None:
            return None
        code, calls, segs, ro_ranges = patched
        extra_code = None
    if want == 'brk' and not any(struct.unpack_from('<I', b, i)[0] & 0xffe0001f == 0xd4200000 for _, b, _ in [(WIT_BASE, code, d.name)] + list(extra_code or ()) for i in range(0, len(b) - 3, 4)):
        return None
    for tup in _wit_candidates(sig, code):
        lay = _wit_layout(sig, tup)
        if lay is None:
            continue
        x0, d0, ptr_bufs, details, gm, fm = lay
        allow_null_entry = any(v is None for v in tup)
        hit = _wit_sim(code, calls, segs, ro_ranges, x0, d0, ptr_bufs, want, allow_malloc_zero=allow_malloc_zero, entry_gp_mask=gm, entry_fp_mask=fm, extra_code=extra_code, externs=externs, own=own, main_name=d.name, allow_null_entry=allow_null_entry)
        if hit is not None:
            if want == 'format' and hit[0] != 'format_null':
                hit = (*hit, gm | (fm << 32))
            if with_callees:
                return code, segs, ptr_bufs, x0, d0, details, hit, extra_code
            return code, segs, ptr_bufs, x0, d0, details, hit
    return None


def _call_assumes(call_events, extra=()):
    out = []
    seen = set()
    for a in extra:
        if a not in seen:
            seen.add(a)
            out.append(a)
    for ev in call_events:
        tag = ev[0]
        if tag in ('malloc_ok', 'malloc_null'):
            a = 'contract:malloc'
        elif tag == 'calloc_ok':
            a = 'contract:calloc'
        elif tag == 'realloc_ok':
            a = 'contract:realloc'
        elif tag == 'free':
            a = 'contract:free'
        elif tag == 'memset':
            a = 'contract:memset'
        elif tag == 'memcpy':
            a = 'contract:memcpy'
        elif tag == 'ext_quiet':
            a = f'given:{ev[5]}'
        else:
            continue
        if a not in seen:
            seen.add(a)
            out.append(a)
    return out


def _silent_witnesses(obj, sigs, rows, work, limit, memory, externs=None):
    by_fn = collections.defaultdict(list)
    for r in rows:
        by_fn[r[0]].append(r)
    defs = {d.name: d for d in obj.defs}
    own = set(defs)
    out = []
    row_kinds = ('const_write', 'float_int', 'format', 'align', 'stack', 'heap_unwritten', 'falls', 'dangling')
    for r in rows:
        fn, addr, kind, verdict = r[0], r[1], r[2], r[3]
        if verdict != 'unknown' or kind not in row_kinds or fn not in defs or fn not in sigs:
            out.append(r)
            continue
        if any(x[2] == kind and x[3] == 'proved' for x in by_fn[fn]):
            out.append(r)
            continue
        if any(x[2] == kind and x[3] == 'input' for x in out if x[0] == fn):
            continue
        tag = re.sub(r'\W', '_', fn)
        thm = f'W_{tag}.{kind}_witness'
        if kind == 'stack':
            sfound = find_stack_witness(obj, defs[fn], sigs[fn])
            if sfound is None:
                out.append(r)
                continue
            code, frame, parity_reg, ops, lo, n_iters, details, dec = sfound
            src = _stack_lean_src(thm, code, frame, parity_reg, ops, lo, n_iters, dec=dec)
            wpath = os.path.join(work, f'{tag}.stack.wit.lean')
            with open(wpath, 'w') as f:
                f.write(src)
            good, _ = check(wpath, limit, memory)
            if thm not in good:
                out.append(r)
                continue
            detail = f'unbounded self-recursion lowers sp by {frame} bytes per call; {details}; [assume stack:8M]'
            out.append([fn, '+0x0', 'stack', 'input', thm, detail])
            continue
        if kind == 'falls':
            found = find_witness(obj, defs[fn], sigs[fn], 'falls', externs=externs, own=own, with_callees=True)
            is_brk = False
            if found is None:
                found = find_witness(obj, defs[fn], sigs[fn], 'brk', externs=externs, own=own, with_callees=True)
                if found is None or found[6][3] != 0x5501:
                    out.append(r)
                    continue
                is_brk = True
            code, segs, ptr_bufs, x0, d0, details, hit, extra_code = found
            lkind = 'brk' if is_brk else 'falls'
            call_events = hit[8] if is_brk and len(hit) == 9 else (hit[5] if not is_brk else [])
            if is_brk and len(hit) == 9:
                hit_fn, hit_base = hit[6], hit[7]
            elif not is_brk:
                hit_fn, hit_base = hit[3], hit[4]
            else:
                hit_fn, hit_base = fn, WIT_BASE
            src = _wit_lean_src(thm, code, segs, ptr_bufs, x0, d0, lkind, hit, extra_code=extra_code)
            if src is None:
                out.append(r)
                continue
            wpath = os.path.join(work, f'{tag}.falls.wit.lean')
            with open(wpath, 'w') as f:
                f.write(src)
            good, _ = check(wpath, limit, memory)
            if thm not in good:
                out.append(r)
                continue
            assumes = _call_assumes(call_events)
            msg = 'execution reaches unreachable trap brk #0x5501' if is_brk else 'execution falls off the end of the function'
            waddr = f'{hit_fn}+0x{hit[2] - hit_base:x}' if hit_fn and hit_fn != fn else f'+0x{hit[2] - hit_base:x}'
            tail_assume = f'; [assume {" ".join(assumes)}]' if assumes else ''
            out.append([fn, waddr, 'falls', 'input', thm, f'{msg}; {details}{tail_assume}'])
            continue
        if kind == 'const_write':
            found = find_witness(obj, defs[fn], sigs[fn], 'const_write', externs=externs, own=own, with_callees=True)
            if found is None:
                out.append(r)
                continue
            code, segs, ptr_bufs, x0, d0, details, hit, extra_code = found
            src = _wit_lean_src(thm, code, segs, ptr_bufs, x0, d0, 'const_write', hit, extra_code=extra_code)
            if src is None:
                out.append(r)
                continue
            wpath = os.path.join(work, f'{tag}.const_write.wit.lean')
            with open(wpath, 'w') as f:
                f.write(src)
            good, _ = check(wpath, limit, memory)
            if thm not in good:
                out.append(r)
                continue
            hit_fn, hit_base = (hit[6], hit[7]) if len(hit) == 8 else (fn, WIT_BASE)
            waddr = f'{hit_fn}+0x{hit[2] - hit_base:x}' if hit_fn and hit_fn != fn else f'+0x{hit[2] - hit_base:x}'
            detail = f'a write reaches constant section {hit[5]}; {details}; [assume table:fixed:{hit[5]}]'
            out.append([fn, waddr, 'const_write', 'input', thm, detail])
            continue
        if kind == 'dangling':
            found = find_witness(obj, defs[fn], sigs[fn], 'dangling', externs=externs, own=own, with_callees=True)
            if found is None:
                out.append(r)
                continue
            code, segs, ptr_bufs, x0, d0, details, hit, extra_code = found
            src = _wit_lean_src(thm, code, segs, ptr_bufs, x0, d0, 'dangling', hit, extra_code=extra_code)
            if src is None:
                out.append(r)
                continue
            wpath = os.path.join(work, f'{tag}.dangling.wit.lean')
            with open(wpath, 'w') as f:
                f.write(src)
            good, _ = check(wpath, limit, memory)
            if thm not in good:
                out.append(r)
                continue
            tag_d = hit[0]
            call_events = hit[7] if tag_d == 'dangling_store' else hit[5]
            assumes = _call_assumes(call_events)
            msg = ('function returns address of local stack frame' if tag_d == 'dangling_ret'
                   else 'address of local stack frame is stored outside the stack' if tag_d == 'dangling_store'
                   else 'memory access lies below the live stack pointer')
            hit_fn, hit_base = fn, WIT_BASE
            for cbase, cbody, cname_fn in [(WIT_BASE, code, fn)] + list(extra_code or ()):
                if cbase <= hit[2] < cbase + len(cbody):
                    hit_fn, hit_base = cname_fn, cbase
                    break
            waddr = f'{hit_fn}+0x{hit[2] - hit_base:x}' if hit_fn and hit_fn != fn else f'+0x{hit[2] - hit_base:x}'
            tail_assume = f'; [assume {" ".join(assumes)}]' if assumes else ''
            out.append([fn, waddr, 'dangling', 'input', thm, f'{msg}; {details}{tail_assume}'])
            continue
        found = find_witness(obj, defs[fn], sigs[fn], kind, externs=externs, own=own)
        if found is None:
            out.append(r)
            continue
        code, segs, ptr_bufs, x0, d0, details, hit = found
        hranges = _heap_ranges_of(hit[8]) if kind == 'heap_unwritten' else None
        src = _wit_lean_src(thm, code, segs, ptr_bufs, x0, d0, kind, hit, heap_ranges=hranges)
        if src is None:
            out.append(r)
            continue
        wpath = os.path.join(work, f'{tag}.{kind}.wit.lean')
        with open(wpath, 'w') as f:
            f.write(src)
        good, _ = check(wpath, limit, memory)
        if thm not in good:
            out.append(r)
            continue
        if kind == 'float_int':
            assumes = ['fpcr0']
            msg = 'a floating point conversion does not fit the integer and changes the result'
        elif kind == 'align':
            call_events = hit[5] if len(hit) >= 6 else []
            assumes = _call_assumes(call_events, ('buffers',))
            msg = f'a {hit[3]}-byte access is not aligned to {hit[3]}'
        elif kind == 'heap_unwritten':
            assumes = _call_assumes(hit[8])
            msg = 'strlen reads unwritten heap memory' if hit[3] == 0 else 'a load reads unwritten heap memory'
        else:
            assumes = [f'contract:{hit[6]}', f'table:fixed:{hit[7]}']
            msg = f'{hit[6]} receives NULL for a %s argument' if hit[0] == 'format_null' else f'{hit[6]} reads an unset floating point or integer argument'
        waddr = f'+0x{hit[2] - WIT_BASE:x}'
        detail = f'{msg}; {details}; [assume {" ".join(assumes)}]'
        out.append([fn, waddr, kind, 'input', thm, detail])
    # Extra witness kinds outside KINDS
    for fn in sorted(own & set(sigs)):
        for kind in ('freed_twice', 'null', 'freed'):
            if any(x[2] == kind and x[3] in ('proved', 'input') for x in by_fn[fn]):
                continue
            if any(x[2] == kind and x[3] == 'input' for x in out if x[0] == fn):
                continue
            allow_zero = (kind == 'null')
            ext_arg = externs if kind in ('freed', 'freed_twice') else None
            found = find_witness(obj, defs[fn], sigs[fn], kind, allow_malloc_zero=allow_zero, externs=ext_arg, own=own)
            if found is None:
                continue
            code, segs, ptr_bufs, x0, d0, details, hit = found
            tag = re.sub(r'\W', '_', fn)
            thm = f'W_{tag}.{kind}_witness'
            call_events = hit[5] if kind in ('freed_twice', 'null') else hit[7]
            hranges = _heap_ranges_of(call_events) if kind in ('freed_twice', 'freed') else None
            src = _wit_lean_src(thm, code, segs, ptr_bufs, x0, d0, kind, hit, heap_ranges=hranges)
            if src is None:
                continue
            wpath = os.path.join(work, f'{tag}.{kind}.wit.lean')
            with open(wpath, 'w') as f:
                f.write(src)
            good, _ = check(wpath, limit, memory)
            if thm not in good:
                continue
            if kind == 'freed_twice':
                reason = hit[6] if len(hit) >= 7 else 'double'
                if reason == 'stack':
                    assumes = _call_assumes(call_events, ('contract:free',))
                    msg = 'free of stack pointer'
                elif reason == 'interior':
                    assumes = _call_assumes(call_events, ('contract:malloc', 'contract:free'))
                    msg = 'free of interior heap pointer'
                else:
                    assumes = _call_assumes(call_events, ('contract:malloc', 'contract:free'))
                    msg = 'double free of heap block'
            elif kind == 'null':
                assumes = _call_assumes(call_events) or ['buffers']
                msg = 'null pointer dereference after malloc returns null' if any(ev[0] == 'malloc_null' for ev in call_events) else 'null pointer dereference'
            else:
                assumes = _call_assumes(call_events, ('contract:malloc', 'contract:free'))
                msg = 'access to freed heap block'
            waddr = f'+0x{hit[2] - WIT_BASE:x}'
            detail = f'{msg}; {details}; [assume {" ".join(assumes)}]'
            out.append([fn, waddr, kind, 'input', thm, detail])
    return out


def noted(rows, notes):
    out = []
    for r in rows:
        texts, far = notes.get(r[0], ((), ()))
        if r[2:4] == ['format', 'proved'] and texts:
            r = [*r[:5], f'{r[5]}; the text is read from a section that nobody writes [assume {" ".join(sorted(texts))}]']
        if r[2:4] == ['float_int', 'proved'] and texts:
            r = [*r[:5], f'{r[5]}; the constant is read from a section that nobody writes [assume {" ".join(sorted(texts))}]']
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
        rows = noted(lent(rest_on(rows if a.no_lean else settle(work, rows, 1, a.limit, a.lean_memory), own), own, stated), notes)
        rows = _fix_callees(rows, own)
        if not a.no_lean and said:
            obj, osigs = signed(found[n], said)
            rows = _silent_witnesses(obj, osigs, rows, work, a.limit, a.lean_memory, externs=externs)
        return lost + [[n[:-2], *r] for r in rows]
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
