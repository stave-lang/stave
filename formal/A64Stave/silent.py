import argparse, collections, glob, json, os, re, struct, subprocess, sys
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
WIT_SP = 0x7fff0000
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
    'f32': [0, 0x3f800000, 0xbf800000],
    'f64': [0, 0x3ff0000000000000, 0xbff0000000000000],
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
    return struct.unpack('<I', struct.pack('<f', x))[0]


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
        while i < n and text[i].isdigit():
            i += 1
        if i < n and text[i] == '*':
            return None
        if i < n and text[i] == '.':
            i += 1
            if i < n and text[i] == '*':
                return None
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
        elif c in 'diuxXopsSc':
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


def _wit_sim(code, calls, segs, ro_ranges, x0_args, d0_args, ptr_bufs, want, allow_malloc_zero=False, max_steps=260, entry_fp_mask=0, entry_gp_mask=0):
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
    for off, b in enumerate(code):
        mem[WIT_BASE + off] = b
    for base, body in segs.items():
        for off, b in enumerate(body):
            mem[base + off] = b
    for base, body in ptr_bufs:
        for off, b in enumerate(body):
            mem[base + off] = b
    m = entry_gp_mask | (entry_fp_mask << 32)
    saved_mask = 0x3ff80000
    malloc_split = None

    def rd_r(r, sf, allow_sp=False):
        val = sp if (r == 31 and allow_sp) else (0 if r == 31 else x[r])
        return _wit_mask(val, sf)

    def wr_r(r, val, sf, allow_sp=False):
        nonlocal sp, m
        val = _wit_mask(val, sf)
        if r == 31:
            if allow_sp:
                sp = val
        else:
            x[r] = val
            m |= 1 << r

    def wr_f(r, val):
        nonlocal m
        v[r] = val & 0xffffffffffffffff
        m |= 1 << (32 + r)

    def rd_mem(addr, n):
        out = 0
        for k in range(n):
            b = mem.get((addr + k) & 0xffffffffffffffff)
            if b is None:
                return None
            out |= b << (8 * k)
        return out

    def wr_mem(addr, val, n):
        for k in range(n):
            mem[(addr + k) & 0xffffffffffffffff] = (val >> (8 * k)) & 0xff

    def in_ro(addr, n):
        for lo, hi, sec in ro_ranges:
            if lo < addr + n and addr < hi:
                return (lo, hi, sec)
        return None

    for step in range(max_steps):
        if pc < WIT_BASE or pc + 4 > WIT_BASE + len(code) or (pc - WIT_BASE) % 4:
            return None
        w, = struct.unpack_from('<I', code, pc - WIT_BASE)
        if (w & 0xffe0001f) == 0xd4200000:
            imm = (w >> 5) & 0xffff
            if want == 'brk':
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
                return None
            if want == 'brk' and allow_malloc_zero and cname == 'malloc' and malloc_split is None:
                malloc_split = (step, pc, cw, pc + 4)
                x[0] = 0
                m = (m & saved_mask) | 0x100000001
                pc += 4
                continue
            return None
        if w == 0xd65f03c0:
            return None
        if (w >> 26) == 0b000101:
            pc = (pc + 4 * _wit_sext(w & 0x3ffffff, 26)) & 0xffffffffffffffff
            continue
        if (w & 0xff000010) == 0x54000000:
            if _wit_cond(w & 0xf, nzcv):
                pc = (pc + 4 * _wit_sext((w >> 5) & 0x7ffff, 19)) & 0xffffffffffffffff
            else:
                pc += 4
            continue
        if (w & 0x7e000000) == 0x34000000:
            sf, op, rt = (w >> 31) & 1, (w >> 24) & 1, w & 31
            zero = rd_r(rt, sf) == 0
            if (zero if op == 0 else not zero):
                pc = (pc + 4 * _wit_sext((w >> 5) & 0x7ffff, 19)) & 0xffffffffffffffff
            else:
                pc += 4
            continue
        if (w & 0x7e000000) == 0x36000000:
            op = (w >> 24) & 1
            bit = (((w >> 31) & 1) << 5) | ((w >> 19) & 0x1f)
            rt = w & 31
            bval = (rd_r(rt, 1) >> bit) & 1
            if bval == op:
                pc = (pc + 4 * _wit_sext((w >> 5) & 0x3fff, 14)) & 0xffffffffffffffff
            else:
                pc += 4
            continue
        if (w & 0x1f000000) == 0x10000000:
            op, rd = (w >> 31) & 1, w & 31
            imm = _wit_sext((((w >> 5) & 0x7ffff) << 2) | ((w >> 29) & 3), 21)
            val = ((pc & ~0xfff) + (imm << 12)) if op else (pc + imm)
            wr_r(rd, val, 1)
            pc += 4
            continue
        if (w & 0x1f800000) == 0x11000000:
            sf, op, sflag, sh = (w >> 31) & 1, (w >> 30) & 1, (w >> 29) & 1, (w >> 22) & 1
            imm = ((w >> 10) & 0xfff) << (12 if sh else 0)
            rn, rd = (w >> 5) & 31, w & 31
            a = rd_r(rn, sf, allow_sp=True)
            b = (~imm if op else imm)
            r, f = _wit_nzcv_add(a, b, op, sf)
            if sflag:
                nzcv = f
                wr_r(rd, r, sf, allow_sp=False)
            else:
                wr_r(rd, r, sf, allow_sp=True)
            pc += 4
            continue
        if (w & 0x1f200000) == 0x0b000000:
            sf, op, sflag = (w >> 31) & 1, (w >> 30) & 1, (w >> 29) & 1
            shift, rm, imm6, rn, rd = (w >> 22) & 3, (w >> 16) & 31, (w >> 10) & 0x3f, (w >> 5) & 31, w & 31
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
            if sflag:
                nzcv = f
            wr_r(rd, r, sf)
            pc += 4
            continue
        if (w & 0x1fe00000) == 0x0b200000:
            sf, op, sflag = (w >> 31) & 1, (w >> 30) & 1, (w >> 29) & 1
            rm, opt, imm3, rn, rd = (w >> 16) & 31, (w >> 13) & 7, (w >> 10) & 7, (w >> 5) & 31, w & 31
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
            if sflag:
                nzcv = f
                wr_r(rd, r, sf, allow_sp=False)
            else:
                wr_r(rd, r, sf, allow_sp=True)
            pc += 4
            continue
        if (w & 0x1f800000) == 0x12000000:
            sf, opc, N = (w >> 31) & 1, (w >> 29) & 3, (w >> 22) & 1
            immr, imms, rn, rd = (w >> 16) & 0x3f, (w >> 10) & 0x3f, (w >> 5) & 31, w & 31
            imm = _wit_bitmask(sf, N, immr, imms)
            if imm is None:
                return None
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
            wr_r(rd, r, sf, allow_sp=(opc != 3))
            pc += 4
            continue
        if (w & 0x1f800000) == 0x12800000:
            sf, opc, hw, imm16, rd = (w >> 31) & 1, (w >> 29) & 3, (w >> 21) & 3, (w >> 5) & 0xffff, w & 31
            sh = hw * 16
            if opc == 0:
                r = _wit_mask(~(imm16 << sh), sf)
            elif opc == 2:
                r = _wit_mask(imm16 << sh, sf)
            elif opc == 3:
                r = _wit_mask((rd_r(rd, sf) & ~(0xffff << sh)) | (imm16 << sh), sf)
            else:
                return None
            wr_r(rd, r, sf)
            pc += 4
            continue
        if (w & 0x1f800000) == 0x13000000:
            sf, opc, N = (w >> 31) & 1, (w >> 29) & 3, (w >> 22) & 1
            immr, imms, rn, rd = (w >> 16) & 0x3f, (w >> 10) & 0x3f, (w >> 5) & 31, w & 31
            bits = 64 if sf else 32
            src = rd_r(rn, sf)
            if opc == 2:
                if imms >= immr:
                    r = (src >> immr) & ((1 << (imms - immr + 1)) - 1)
                else:
                    r = (src & ((1 << (imms + 1)) - 1)) << (bits - immr)
                wr_r(rd, r, sf)
                pc += 4
                continue
            if opc == 0:
                if imms >= immr:
                    r = _wit_sext((src >> immr) & ((1 << (imms - immr + 1)) - 1), imms - immr + 1)
                else:
                    r = _wit_sext(src & ((1 << (imms + 1)) - 1), imms + 1) << (bits - immr)
                wr_r(rd, r, sf)
                pc += 4
                continue
            return None
        if (w & 0x1f000000) == 0x0a000000:
            sf, opc, shift, N = (w >> 31) & 1, (w >> 29) & 3, (w >> 22) & 3, (w >> 21) & 1
            rm, imm6, rn, rd = (w >> 16) & 31, (w >> 10) & 0x3f, (w >> 5) & 31, w & 31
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
            wr_r(rd, r, sf)
            pc += 4
            continue
        if (w & 0x1fe00000) == 0x1a800000:
            sf, op, op2 = (w >> 31) & 1, (w >> 30) & 1, (w >> 10) & 3
            rm, cc, rn, rd = (w >> 16) & 31, (w >> 12) & 0xf, (w >> 5) & 31, w & 31
            if _wit_cond(cc, nzcv):
                r = rd_r(rn, sf)
            else:
                r = rd_r(rm, sf)
                if op == 0 and op2 == 1:
                    r = _wit_mask(r + 1, sf)
                elif op == 1 and op2 == 0:
                    r = _wit_mask(~r, sf)
                elif op == 1 and op2 == 1:
                    r = _wit_mask(-r, sf)
            wr_r(rd, r, sf)
            pc += 4
            continue
        if (w & 0x5fe00000) == 0x1ac00000:
            sf, rm, opc, rn, rd = (w >> 31) & 1, (w >> 16) & 31, (w >> 10) & 0x3f, (w >> 5) & 31, w & 31
            bits = 64 if sf else 32
            a, b = rd_r(rn, sf), rd_r(rm, sf)
            if opc == 8:
                r = _wit_mask(a << (b & (bits - 1)), sf)
            elif opc == 9:
                r = a >> (b & (bits - 1))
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
            wr_r(rd, r, sf)
            pc += 4
            continue
        if (w & 0x7f800000) == 0x1b000000:
            sf, op31, o0 = (w >> 31) & 1, (w >> 21) & 7, (w >> 15) & 1
            rm, ra, rn, rd = (w >> 16) & 31, (w >> 10) & 31, (w >> 5) & 31, w & 31
            if op31 == 0:
                p = rd_r(rn, sf) * rd_r(rm, sf)
                r = rd_r(ra, sf) - p if o0 else rd_r(ra, sf) + p
                wr_r(rd, r, sf)
                pc += 4
                continue
            if sf and op31 == 2 and o0 == 0:
                p = _wit_sext(rd_r(rn, 1), 64) * _wit_sext(rd_r(rm, 1), 64)
                wr_r(rd, (p >> 64) & 0xffffffffffffffff, 1)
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
            base = rd_r(rn, 1, allow_sp=True)
            addr = (base + imm) & 0xffffffffffffffff if mode in (2, 3) else base
            if L:
                a = rd_mem(addr, sz)
                b = rd_mem(addr + sz, sz)
                if a is None or b is None:
                    return None
                wr_r(rt, a, opc == 2)
                wr_r(rt2, b, opc == 2)
            else:
                if want == 'const_write' and (ro := in_ro(addr, 2 * sz)):
                    return ('const_write', step, pc, ro[0], ro[1], ro[2])
                wr_mem(addr, rd_r(rt, opc == 2), sz)
                wr_mem(addr + sz, rd_r(rt2, opc == 2), sz)
            if mode in (1, 3):
                wr_r(rn, (base + imm) & 0xffffffffffffffff, 1, allow_sp=True)
            pc += 4
            continue
        if (w & 0x3b000000) == 0x39000000:
            size, opc = (w >> 30) & 3, (w >> 22) & 3
            sz = 1 << size
            imm = ((w >> 10) & 0xfff) << size
            rn, rt = (w >> 5) & 31, w & 31
            addr = (rd_r(rn, 1, allow_sp=True) + imm) & 0xffffffffffffffff
            if opc == 0:
                if want == 'const_write' and (ro := in_ro(addr, sz)):
                    return ('const_write', step, pc, ro[0], ro[1], ro[2])
                wr_mem(addr, rd_r(rt, size == 3), sz)
            elif opc == 1:
                val = rd_mem(addr, sz)
                if val is None:
                    return None
                wr_r(rt, val, size == 3)
            elif opc in (2, 3):
                val = rd_mem(addr, sz)
                if val is None:
                    return None
                wr_r(rt, _wit_sext(val, 8 * sz), opc == 2)
            pc += 4
            continue
        if (w & 0x3b200000) == 0x38000000:
            size, opc, mode = (w >> 30) & 3, (w >> 22) & 3, (w >> 10) & 3
            if mode not in (0, 1, 3):
                return None
            sz = 1 << size
            imm = _wit_sext((w >> 12) & 0x1ff, 9)
            rn, rt = (w >> 5) & 31, w & 31
            base = rd_r(rn, 1, allow_sp=True)
            addr = (base + imm) & 0xffffffffffffffff if mode in (0, 3) else base
            if opc == 0:
                if want == 'const_write' and (ro := in_ro(addr, sz)):
                    return ('const_write', step, pc, ro[0], ro[1], ro[2])
                wr_mem(addr, rd_r(rt, size == 3), sz)
            elif opc == 1:
                val = rd_mem(addr, sz)
                if val is None:
                    return None
                wr_r(rt, val, size == 3)
            elif opc in (2, 3):
                val = rd_mem(addr, sz)
                if val is None:
                    return None
                wr_r(rt, _wit_sext(val, 8 * sz), opc == 2)
            if mode in (1, 3):
                wr_r(rn, (base + imm) & 0xffffffffffffffff, 1, allow_sp=True)
            pc += 4
            continue
        if (w & 0x3b200c00) == 0x38200800:
            size, opc = (w >> 30) & 3, (w >> 22) & 3
            rm, opt, S, rn, rt = (w >> 16) & 31, (w >> 13) & 7, (w >> 12) & 1, (w >> 5) & 31, w & 31
            sz = 1 << size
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
            if opc == 0:
                if want == 'const_write' and (ro := in_ro(addr, sz)):
                    return ('const_write', step, pc, ro[0], ro[1], ro[2])
                wr_mem(addr, rd_r(rt, size == 3), sz)
            elif opc == 1:
                val = rd_mem(addr, sz)
                if val is None:
                    return None
                wr_r(rt, val, size == 3)
            elif opc in (2, 3):
                val = rd_mem(addr, sz)
                if val is None:
                    return None
                wr_r(rt, _wit_sext(val, 8 * sz), opc == 2)
            pc += 4
            continue
        if (w & 0xffc00000) == 0xfd400000:
            imm = ((w >> 10) & 0xfff) * 8
            rn, rt = (w >> 5) & 31, w & 31
            val = rd_mem((rd_r(rn, 1, allow_sp=True) + imm) & 0xffffffffffffffff, 8)
            if val is None:
                return None
            wr_f(rt, val)
            pc += 4
            continue
        if w == 0x2f00e402 or (w & 0xfff8fc1f) == 0x2f00e400:
            wr_f(w & 31, 0)
            pc += 4
            continue
        if (w & 0xfffffc00) == 0x9e670000:
            wr_f(w & 31, rd_r((w >> 5) & 31, 1))
            pc += 4
            continue
        if (w & 0xffe01fe0) == 0x1e601000:
            wr_f(w & 31, _wit_fimm(64, (w >> 13) & 0xff))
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
            else:
                return None
            wr_f(rd, _wit_f64_to_u(fr) if is_d else _wit_f32_to_u(fr))
            pc += 4
            continue
        if (w & 0xff20fc07) == 0x1e202000 and ((w >> 22) & 3) in (0, 1):
            is_d = ((w >> 22) & 3) == 1
            rm, rn, z = (w >> 16) & 31, (w >> 5) & 31, (w >> 3) & 1
            nzcv = _wit_fcmp(v[rn], 0 if z else v[rm], is_d)
            pc += 4
            continue
        if (w & 0xff200c10) == 0x1e200400 and ((w >> 22) & 3) in (0, 1):
            is_d = ((w >> 22) & 3) == 1
            rm, cc, rn, nz = (w >> 16) & 31, (w >> 12) & 0xf, (w >> 5) & 31, w & 0xf
            if _wit_cond(cc, nzcv):
                nzcv = _wit_fcmp(v[rn], v[rm], is_d)
            else:
                nzcv = (bool(nz & 8), bool(nz & 4), bool(nz & 2), bool(nz & 1))
            pc += 4
            continue
        if (w & 0xff200c00) == 0x1e200c00 and ((w >> 22) & 3) in (0, 1):
            rm, cc, rn, rd = (w >> 16) & 31, (w >> 12) & 0xf, (w >> 5) & 31, w & 31
            wr_f(rd, v[rn] if _wit_cond(cc, nzcv) else v[rm])
            pc += 4
            continue
        if (w & 0x7f3f0000) in (0x1e380000, 0x1e390000, 0x1e780000, 0x1e790000):
            sf, is_d, uns = (w >> 31) & 1, ((w >> 22) & 3) == 1, (w >> 16) & 1
            rn, rd = (w >> 5) & 31, w & 31
            fv = _wit_f64_bits(v[rn]) if is_d else _wit_f32_bits(v[rn])
            lo = 0 if uns else (-(1 << 63) if sf else -(1 << 31))
            hi = ((1 << 64) - 1 if sf else (1 << 32) - 1) if uns else ((1 << 63) - 1 if sf else (1 << 31) - 1)
            bad = fv != fv or int(fv) < lo or int(fv) > hi
            if bad and want == 'float_int':
                return ('float_int', step, pc, rd)
            val = 0 if fv != fv else max(lo, min(hi, int(fv)))
            wr_r(rd, val, sf)
            pc += 4
            continue
        return None
    return None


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
    pools = []
    for t in args:
        if isinstance(t, str):
            pools.append(WIT_SCALARS.get(t, [0]))
        else:
            bufs = [0]
            if t.get('ptr') in ('i32', 'i64'):
                bufs.append(1)
            pools.append([('ptr', b) for b in bufs])
    seen, out = set(), []

    def add(tup):
        if tup not in seen and len(out) < 80:
            seen.add(tup)
            out.append(tup)

    add(tuple(def_vals))
    for i in range(len(args)):
        for val in pools[i][:8]:
            t = list(def_vals)
            t[i] = val
            add(tuple(t))
    if len(args) == 2:
        for a in pools[0][:5]:
            for b in pools[1][:5]:
                add((a, b))
    elif len(args) == 3:
        for a in pools[0][:2]:
            for b in pools[1][:4]:
                for c in pools[2][:4]:
                    add((a, b, c))
    return out


def _wit_layout(sig, tup):
    args = sig[0]
    x0, d0, ptr_bufs, details = [], [], [], []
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
            base = WIT_PTR + 0x10000 * i
            size = SIZE.get(t['ptr'], 8) if isinstance(t['ptr'], str) else 8
            if 'count' in t and isinstance(t['count'], int):
                count = t['count']
            elif 'len' in t and isinstance(t['len'], int) and isinstance(tup[t['len']], int):
                count = max(0, min(64, tup[t['len']]))
            else:
                count = 1
            nbytes = count * size
            body = bytearray(nbytes)
            if val[1] == 1 and t.get('ptr') == 'i32' and count >= 1:
                struct.pack_into('<i', body, 0, -2147483648)
            elif val[1] == 1 and t.get('ptr') == 'i64' and count >= 1:
                struct.pack_into('<q', body, 0, -(1 << 63))
            x0.append(base)
            gp += 1
            if nbytes > 0:
                ptr_bufs.append((base, bytes(body)))
            details.append(f'a{i} -> {nbytes}')
        else:
            return None
    return x0, d0, ptr_bufs, ', '.join(details), (1 << gp) - 1, (1 << fp) - 1


def _wit_lean_src(thm_name, code, segs, ptr_bufs, x0, d0, kind, hit):
    def fmt_bytes(addr, bs):
        return ', '.join(f'(0x{addr + i:x}, 0x{b:02x})' for i, b in enumerate(bs))
    parts = [fmt_bytes(WIT_BASE, code)]
    for base, body in sorted(segs.items()):
        if body:
            parts.append(fmt_bytes(base, body))
    for base, body in ptr_bufs:
        if body:
            parts.append(fmt_bytes(base, body))
    all_bytes = ', '.join(p for p in parts if p)
    glist = ', '.join(f'({i}, 0x{v:x})' for i, v in enumerate(x0) if v)
    vlist = ', '.join(f'({i}, 0x{v:x})' for i, v in enumerate(d0) if v)
    head = (
        'import A64Safe.UbDrop\n\n'
        'set_option autoImplicit false\n'
        'set_option linter.unusedVariables false\n'
        'set_option maxRecDepth 100000\n'
        'set_option maxHeartbeats 8000000\n\n'
        'open A64 A64Run A64Safe.Ub\n\n'
        'private def witMem (bs : List (Nat × Nat)) (a : BitVec 64) : Option (BitVec 8) :=\n'
        f'  if 0x{WIT_SP - 0x4000:x} ≤ a.toNat ∧ a.toNat < 0x{WIT_SP:x} then some 0#8\n'
        '  else (bs.find? (fun p => p.1 == a.toNat)).map (fun p => BitVec.ofNat 8 p.2)\n\n'
        'private def witGprs (rs : List (Nat × Nat)) (i : Fin 31) : BitVec 64 :=\n'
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
        f'    mem := witMem [{all_bytes}]\n'
        f'    sysregs := fun _ => 0#64\n'
        f'    vregs := witVregs [{vlist}] }}\n\n'
    )
    if kind == 'brk':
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
        _, step, pc, lo, hi, _ = hit
        body = (
            'private def witChk (k : Nat) (s0 : State) (pc : BitVec 64) (lo hi : Nat) : Bool :=\n'
            '  match runN k s0 with\n'
            '  | some t => t.pc == pc && (touches t).any (fun x => x.st && decide (lo ≤ x.a.toNat && x.a.toNat < hi))\n'
            '  | none => false\n\n'
            f'theorem {thm_name} : witChk {step} witS0 0x{pc:x}#64 0x{lo:x} 0x{hi:x} = true := by kernel_rfl\n'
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
            f'theorem {thm_name} : witChk {step} 16 witS0 0x{pc:x}#64 {rd}#5 = true := by kernel_rfl\n'
        )
    elif kind == 'format':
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


def find_witness(obj, d, sig, want, allow_malloc_zero=False):
    patched = _patch_func(obj, d)
    if patched is None:
        return None
    code, calls, segs, ro_ranges = patched
    if want == 'brk' and not any(struct.unpack_from('<I', code, i)[0] & 0xffe0001f == 0xd4200000 for i in range(0, len(code) - 3, 4)):
        return None
    for tup in _wit_candidates(sig, code):
        lay = _wit_layout(sig, tup)
        if lay is None:
            continue
        x0, d0, ptr_bufs, details, gm, fm = lay
        hit = _wit_sim(code, calls, segs, ro_ranges, x0, d0, ptr_bufs, want, allow_malloc_zero=allow_malloc_zero, entry_gp_mask=gm, entry_fp_mask=fm)
        if hit is not None:
            if want == 'format':
                hit = (*hit, gm | (fm << 32))
            return code, segs, ptr_bufs, x0, d0, details, hit
    return None


def _silent_witnesses(obj, sigs, rows, work, limit, memory):
    by_fn = collections.defaultdict(list)
    for r in rows:
        by_fn[r[0]].append(r)
    defs = {d.name: d for d in obj.defs}
    out = []
    for r in rows:
        fn, addr, kind, verdict = r[0], r[1], r[2], r[3]
        if verdict != 'unknown' or kind not in ('const_write', 'float_int', 'format') or fn not in defs or fn not in sigs:
            out.append(r)
            continue
        if any(x[2] == kind and x[3] == 'proved' for x in by_fn[fn]):
            out.append(r)
            continue
        if any(x[2] == kind and x[3] == 'input' for x in out if x[0] == fn):
            continue
        found = find_witness(obj, defs[fn], sigs[fn], kind)
        if found is None:
            out.append(r)
            continue
        code, segs, ptr_bufs, x0, d0, details, hit = found
        tag = re.sub(r'\W', '_', fn)
        thm = f'W_{tag}.{kind}_witness'
        src = _wit_lean_src(thm, code, segs, ptr_bufs, x0, d0, kind, hit)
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
        assumes = []
        if kind == 'const_write':
            assumes.append(f'table:fixed:{hit[5]}')
            msg = f'a write reaches constant section {hit[5]}'
        elif kind == 'float_int':
            assumes.append('fpcr0')
            msg = 'a floating point conversion does not fit the integer and changes the result'
        else:
            assumes += [f'contract:{hit[6]}', f'table:fixed:{hit[7]}']
            msg = f'{hit[6]} reads an unset floating point argument'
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
        if not a.no_lean and any(r[3] == 'unknown' and r[2] in ('const_write', 'float_int', 'format') for r in rows):
            obj, osigs = signed(found[n], said)
            rows = _silent_witnesses(obj, osigs, rows, work, a.limit, a.lean_memory)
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
