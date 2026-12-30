#!/usr/bin/env python3
import argparse, importlib, importlib.util, json, os, re, signal, struct, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('a64run_tables', os.path.join(HERE, 'tables.py'))
tables = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tables)
KIND = {'u8': 'w', 'u16': 'w', 'u32': 'w', 'u64': 'x', 'i8': 'w', 'i16': 'w', 'i32': 'w', 'i64': 'x', 'f64': 'd'}

ADRP, ADD_LO12, LDST64_LO12, LDST128_LO12 = (275, 276), 277, 286, 299
LD_PREL_LO19, ADR_PREL_LO21 = 273, 274
GOT_PAGE, GOT_LO12 = 311, 312
JUMP26 = 282
LOADS = {(LDST64_LO12, 0xfd400000): 8, (LDST128_LO12, 0x3dc00000): 16}
DATA = (*ADRP, ADD_LO12, LD_PREL_LO19, ADR_PREL_LO21, 278, 284, 285, LDST64_LO12, LDST128_LO12, GOT_PAGE, GOT_LO12)
TLS = {549: 0x91400000, 551: 0x91000000}
RELOC_SCALE = {278: 0, 284: 1, 285: 2, LDST64_LO12: 3, LDST128_LO12: 4}
MEM_INFO = {
    0x39000000: ('sb', 0, 1, False, True),
    0x39400000: ('b', 0, 1, True, True),
    0x39800000: ('sbx', 0, 1, True, True),
    0x39c00000: ('sbw', 0, 1, True, True),
    0x79000000: ('sh', 1, 2, False, True),
    0x79400000: ('h', 1, 2, True, True),
    0x79800000: ('shx', 1, 2, True, True),
    0x79c00000: ('shw', 1, 2, True, True),
    0xb9000000: ('sw', 2, 4, False, True),
    0xb9400000: ('w', 2, 4, True, True),
    0xb9800000: ('swx', 2, 4, True, True),
    0xf9000000: ('sd', 3, 8, False, True),
    0xf9400000: ('x', 3, 8, True, True),
    0xfd000000: ('sf', 3, 8, False, False),
    0xfd400000: ('d', 3, 8, True, False),
}
LIT_INFO = {0x18000000: ('w', 4), 0x58000000: ('x', 8), 0x98000000: ('swx', 4)}
MAX_BLOB = 16384
LOCAL, GLOBAL = 0, 1
SECTION = 3
MERGE, STRINGS = 0x10, 0x20
SHOWN = 4096
THREAD = 1 << 48


class Obj:
    root = facts = None

    def __init__(self, path):
        self.path = path
        with open(path, 'rb') as f:
            self.b = b = f.read()
        if b[:6] != b'\x7fELF\x02\x01' or struct.unpack_from('<H', b, 18)[0] != 183:
            raise SystemExit(f'{path}: not a little-endian AArch64 ELF file')
        self.kind = struct.unpack_from('<H', b, 16)[0]
        shoff, = struct.unpack_from('<Q', b, 40)
        shentsize, shnum, _ = struct.unpack_from('<HHH', b, 58)
        self.sec = [struct.unpack_from('<IIQQQQIIQQ', b, shoff + i * shentsize) for i in range(shnum)]
        self.syms, self.binds, self.relocs, self.jumps = [], [], {}, {}
        self.got, self.dyn_relocs, self.plt, self.plt_info = {}, set(), {}, {}
        has_symtab = any(t[1] == 2 for t in self.sec)
        for s in self.sec:
            if s[1] == 2 or (s[1] == 11 and not has_symtab):
                strtab = self.sec[s[6]]
                for o in range(s[4], s[4] + s[5], s[9] or 24):
                    name, info, _, shndx, value, size = struct.unpack_from('<IBBHQQ', b, o)
                    e = b.index(b'\0', strtab[4] + name)
                    self.syms.append((b[strtab[4] + name:e].decode(), info & 15, shndx, value, size))
                    self.binds.append(info >> 4)
        if self.kind == 1:
            for s in self.sec:
                if s[1] == 9 and self.sec[s[7]][2] & 2:
                    raise SystemExit(f'{path}: relocations without addends (SHT_REL) are not read')
                if s[1] == 4:
                    for o in range(s[4], s[4] + s[5], s[9] or 24):
                        off, info, add = struct.unpack_from('<QQq', b, o)
                        self.relocs.setdefault(s[7], {})[off] = (info & 0xffffffff, info >> 32, add)
        else:
            for s in self.sec:
                if s[1] == 4:
                    sym_sec = self.sec[s[6]] if 0 < s[6] < len(self.sec) else None
                    str_sec = self.sec[sym_sec[6]] if sym_sec and 0 < sym_sec[6] < len(self.sec) else None
                    for o in range(s[4], s[4] + s[5], s[9] or 24):
                        if o + 24 > len(b):
                            break
                        off, info, _ = struct.unpack_from('<QQq', b, o)
                        rkind, rsym = info & 0xffffffff, info >> 32
                        self.dyn_relocs.add(off)
                        if rkind in (1025, 1026) and sym_sec and str_sec and rsym > 0:
                            so = sym_sec[4] + rsym * (sym_sec[9] or 24)
                            if so + 24 <= len(b):
                                sname_off, = struct.unpack_from('<I', b, so)
                                st = str_sec[4] + sname_off
                                if st < len(b):
                                    clean = b[st:b.index(b'\0', st)].decode(errors='replace').split('@', 1)[0]
                                    if clean:
                                        self.got[off] = clean
            for idx, s in enumerate(self.sec):
                if s[1] == 1 and (s[2] & 4) and self.section(idx) in ('.plt', '.plt.sec', '.plt.got'):
                    base, size, off = s[3], s[5], s[4]
                    pos = 0
                    while pos + 8 <= size:
                        w0, = struct.unpack_from('<I', b, off + pos)
                        entry_va = base + pos
                        adrp_pos = pos
                        if w0 == 0xd503245f and pos + 12 <= size:
                            adrp_pos = pos + 4
                            w0, = struct.unpack_from('<I', b, off + adrp_pos)
                        if adrp_pos + 8 <= size and (w0 & 0x9f00001f) == 0x90000010:
                            w1, = struct.unpack_from('<I', b, off + adrp_pos + 4)
                            if (w1 & 0xffc003ff) == 0xf9400211:
                                adrp_va = base + adrp_pos
                                page = (adrp_va & ~0xfff) + (sext((((w0 >> 5) & 0x7ffff) << 2) | ((w0 >> 29) & 3), 21) << 12)
                                got_off = ((w1 >> 10) & 0xfff) << 3
                                sym = self.got.get(page + got_off)
                                if sym:
                                    stub_len = adrp_pos - pos + 16
                                    if adrp_pos + 12 <= size:
                                        w2, = struct.unpack_from('<I', b, off + adrp_pos + 8)
                                        if w2 == 0xd61f0220:
                                            stub_len = adrp_pos - pos + 12
                                        elif adrp_pos + 20 <= size and adrp_pos != pos and (w2 & 0xffc003ff) == 0x91000210:
                                            stub_len = adrp_pos - pos + 20
                                    self.plt[entry_va] = sym
                                    self.plt[adrp_va] = sym
                                    self.plt_info[entry_va] = (sym, entry_va, stub_len)
                                    self.plt_info[adrp_va] = (sym, entry_va, stub_len)
                                    pos = adrp_pos + 8
                                    continue
                        pos += 4
        self.funcs, self.twice = {}, set()
        for n, t, x, v, z in self.syms:
            if t == 2 and x != 0:
                if self.funcs.setdefault(n, (x, v, z)) != (x, v, z):
                    self.twice.add(n)
        self.at = {(x, v): n for n, (x, v, z) in self.funcs.items()}
        self.at_va = {v: n for n, (x, v, z) in self.funcs.items()} if self.kind != 1 else {}
        self.sec_syms = {}
        for n, t, x, v, z in self.syms:
            if 0 < x < 0xff00 and t != 3:
                self.sec_syms.setdefault(x, []).append((v, z, t, n))
        for x in self.sec_syms:
            self.sec_syms[x].sort()
        self.sec_names = {i: self.section(i) for i in range(len(self.sec))}

    def section(self, shndx):
        names = self.sec[struct.unpack_from('<H', self.b, 62)[0]][4]
        at = names + self.sec[shndx][0]
        return self.b[at:self.b.index(b'\0', at)].decode()

    def data(self, shndx, value, size):
        s = self.sec[shndx]
        off = s[4] + value - (s[3] if self.kind != 1 else 0)
        return self.b[off:off + size]

    def sec_by_va(self, va):
        for idx, s in enumerate(self.sec):
            if s[1] in (1, 8) and (s[2] & 0x402) == 2 and s[3] <= va < s[3] + s[5]:
                return idx
        return None

    def aim(self, rel):
        if not rel or rel[0] != 257:
            return None
        n, t, x, v, _ = self.syms[rel[1]]
        if x == 0:
            return None if self.binds[rel[1]] == 2 else n
        if t == 10 or x >= 0xff00:
            return None
        return self.at.get((x, v + rel[2])) or n or f'section_{x}_{v + rel[2]}'

    def table(self, section, start, end):
        if self.kind != 1 or not self.is_fixed(section) or start % 8 or (end - start) % 8 or end <= start:
            return []
        rel = self.relocs.get(section, {})
        out = [self.aim(rel.get(off)) for off in range(start, end, 8)]
        return out if all(out) else []

    def has_reloc_in(self, section, start, end):
        if self.kind == 1:
            return any(start - 8 < off < end for off in self.relocs.get(section, {}))
        return any(start - 8 < off < end for off in self.dyn_relocs)

    def slice_bounds(self, section, at):
        s = self.sec[section]
        sec_start = s[3] if self.kind != 1 else 0
        sec_end = sec_start + s[5]
        entries = self.sec_syms.get(section, ())
        best = None
        nxt = sec_end
        for v, z, t, _ in entries:
            if z > 0 and v <= at < v + z:
                key = (0 if t == 1 else 1, z)
                if best is None or key < best[0]:
                    best = (key, max(sec_start, v), min(sec_end, v + z))
            if v > at and v < nxt:
                nxt = v
        if best is not None:
            return best[1], best[2], True
        return at, min(sec_end, nxt, at + MAX_BLOB), False

    def element(self, section, start):
        s = self.sec[section]
        size = s[9]
        if s[1] != 1 or not s[2] & MERGE or not size or start % size or not 0 <= start < s[5]:
            return None
        named = {v + z for v, z, _, _ in self.sec_syms.get(section, ()) if z and v == start}
        if named:
            return start, max(named)
        if not s[2] & STRINGS:
            return start, start + size
        b = self.data(section, 0, s[5])
        if start and any(b[start - size:start]):
            return None
        end = next((k + size for k in range(start, s[5], size) if not any(b[k:k + size])), None)
        return end and (start, end)

    def alone(self, section):
        spans = {(v, v + z) for v, z, _, _ in self.sec_syms.get(section, ()) if z}
        return spans.pop() if spans == {(0, self.sec[section][5])} else None

    def shared(self, section, start, end):
        return any(z and v < end and start < v + z and (v, v + z) != (start, end) for v, z, _, _ in self.sec_syms.get(section, ()))

    def is_fixed(self, section):
        s = self.sec[section]
        return s[1] == 1 and (self.sec_names[section].startswith('.data.rel.ro') or s[2] & 7 == 2)

    def is_writable_sec(self, section):
        s = self.sec[section]
        name = self.sec_names[section]
        return bool((s[2] & 1) or s[1] == 8 or name.startswith('.data.rel.ro') or name in ('.got', '.got.plt'))


def sext(v, bits):
    return v - (1 << bits) if v >> (bits - 1) & 1 else v


def clean_name(name):
    return re.sub(r'\s|:', '_', name)


def odd(kind, name):
    name = clean_name(name)
    if kind in (279, 280, 282):
        return f'!tail:{name}'
    if 257 <= kind <= 278 or kind in (284, 285, 286, 299) or 309 <= kind <= 313:
        return f'!data:{name}'
    return f'!reloc{kind}'


def decode_adrp(w, pc_va):
    if (w & 0x9f000000) == 0x90000000:
        return w & 31, (pc_va & ~0xfff) + (sext((((w >> 5) & 0x7ffff) << 2) | ((w >> 29) & 3), 21) << 12)
    return None


def decode_adr(w, pc_va):
    if (w & 0x9f000000) == 0x10000000:
        return w & 31, pc_va + sext((((w >> 5) & 0x7ffff) << 2) | ((w >> 29) & 3), 21)
    return None


def decode_addlo(w):
    if (w & 0xffc00000) == 0x91000000:
        return w & 31, (w >> 5) & 31, (w >> 10) & 0xfff
    return None


def decode_memlo(w):
    op = w & 0xffc00000
    info = MEM_INFO.get(op)
    if info is not None:
        kind, scale, width, is_load, is_gpr = info
        return kind, scale, width, w & 31, (w >> 5) & 31, ((w >> 10) & 0xfff) << scale, is_load, is_gpr
    if op == 0x3dc00000:
        return 'q', 4, 16, w & 31, (w >> 5) & 31, ((w >> 10) & 0xfff) << 4, True, False
    return None


def decode_lit(w, pc_va):
    info = LIT_INFO.get(w & 0xff000000)
    if info is not None:
        kind, width = info
        return kind, width, w & 31, pc_va + (sext((w >> 5) & 0x7ffff, 19) << 2)
    return None


def branch_targets(code):
    targets = set()
    for i in range(0, len(code), 4):
        w, = struct.unpack_from('<I', code, i)
        if (w & 0xff000010) == 0x54000000 or (w & 0x7e000000) == 0x34000000:
            t = i + 4 * sext((w >> 5) & 0x7ffff, 19)
            if 0 <= t < len(code):
                targets.add(t)
        elif (w & 0x7e000000) == 0x36000000:
            t = i + 4 * sext((w >> 5) & 0x3fff, 14)
            if 0 <= t < len(code):
                targets.add(t)
        elif w >> 26 == 0b000101:
            t = i + 4 * sext(w & 0x3ffffff, 26)
            if 0 <= t < len(code):
                targets.add(t)
    return targets


def invalidate_pages(pages, w):
    if (w >> 26) in (0b000101, 0b100101) or (w & 0xff000010) == 0x54000000 or (w & 0x7e000000) in (0x34000000, 0x36000000) or (w & 0xff9ffc1f) == 0xd61f0000:
        pages.clear()
        return
    if (w & 0xfffff000) in (0xd5032000, 0xd5033000):
        return
    if (w & 0x1c000000) == 0x10000000:
        op = w & 0x1f800000
        rd = w & 31
        if op in (0x11000000, 0x11800000) and ((w >> 29) & 1) and rd == 31:
            return
        if op == 0x12000000 and ((w >> 29) & 3) == 3 and rd == 31:
            return
        pages.pop(rd, None)
        return
    if (w & 0x0e000000) == 0x0a000000:
        rd = w & 31
        if (w & 0x1f000000) == 0x1b000000 or (w & 0x1fe00c00) in (0x1a000000, 0x1a400000, 0x1a800000) or (w & 0x1fe00000) in (0x1ac00000, 0x1ae00000):
            pages.pop(rd, None)
            return
        if (w & 0x1f000000) in (0x0b000000, 0x0a000000):
            if ((w >> 29) & 1) and rd == 31:
                return
            pages.pop(rd, None)
            return
        pages.clear()
        return
    if (w & 0x0a000000) == 0x08000000:
        if (w & 0x38000000) == 0x28000000:
            is_v = bool((w >> 26) & 1)
            is_load = bool((w >> 22) & 1)
            mode = (w >> 23) & 3
            if mode in (1, 3):
                pages.pop((w >> 5) & 31, None)
            if is_load and not is_v:
                pages.pop(w & 31, None)
                pages.pop((w >> 10) & 31, None)
            return
        if (w & 0x3a000000) == 0x38000000:
            is_v = bool((w >> 26) & 1)
            opc = (w >> 22) & 3
            is_unscaled = not ((w >> 24) & 1) and not ((w >> 21) & 1)
            if is_unscaled and ((w >> 10) & 3) in (1, 3):
                pages.pop((w >> 5) & 31, None)
            if opc != 0 and not is_v:
                pages.pop(w & 31, None)
            return
        if (w & 0x3a000000) == 0x3a000000 or (w & 0x3b000000) == 0x18000000:
            if not ((w >> 26) & 1):
                pages.pop(w & 31, None)
            return
        pages.clear()
        return
    if (w & 0x0e000000) == 0x0e000000:
        if (w & 0x1e200000) == 0x1e200000 and ((w >> 21) & 1):
            pages.pop(w & 31, None)
        return
    pages.clear()


def clobbers(w, r):
    if w & 0x0e000000 == 0x0e000000:
        return (w & 0x5f20fc00 == 0x1e200000 or w & 0xbfe0c400 == 0x0e000400) and w & 31 == r
    if w & 0x1fe00800 == 0x1a800000:
        return w & 31 == r
    pages = {r: 0}
    invalidate_pages(pages, w)
    return not pages


def jump_tables(obj, code, start, section, groups):
    if section is None:
        return {}
    found = tables.find(obj, code, start, section, groups, branch_targets(code), clobbers)
    obj.jumps[section, start] = {t.br: sorted({(x - start) // 4 for x in t.targets}) for t in found.values()}
    return found


def table_slots(obj, found, groups, start, k, out):
    for key, t in found.items():
        for u in groups[key]:
            out[u['i']] = slot_for_use(u, k) if u['kind'] == 'page' else t.slot(u['w'], k, start + u['i'])
        k += 1
    return k


def datum(obj, sym, add, bad, wide):
    name, _, section, value, _ = obj.syms[sym]
    at = value + add
    plain = 0 < section < 0xff00
    said = clean_name((name or obj.section(section) if plain else name) + (f'+{add:#x}' if add else ''))
    if not plain or obj.binds[sym] not in (LOCAL, GLOBAL):
        return None, f'!other:{said}'
    kind, flags, size, align = (obj.sec[section][i] for i in (1, 2, 5, 8))
    if flags & 1:
        return None, f'!write:{said}'
    if obj.has_reloc_in(section, at, at + wide):
        return None, f'!moved:{said}'
    if bad or kind != 1 or not flags & 2 or at % wide or align % wide or not 0 <= at <= size - wide:
        return None, f'!{bad or "wide"}:{said}'
    return (section, at), struct.unpack(f'<{wide // 8}Q', obj.data(section, at, wide))


def sym_label(obj, section, at, name='', add=0):
    if name:
        return clean_name(name + (f'+{add:#x}' if add else ''))
    sec_start = obj.sec[section][3] if obj.kind != 1 else 0
    off = at - sec_start
    return clean_name(obj.sec_names[section] + (f'+{off:#x}' if off else ''))


def slot_for_use(use, k, as_blob=False):
    kind, w = use['kind'], use['w']
    if kind == 'page':
        return f'%page:{w & 31}:{k}'
    if kind == 'ldrd':
        return f'%memlo:d:{w & 31}:{(w >> 5) & 31}:{k}' if as_blob else f'%ldrd:{w & 31}:{(w >> 5) & 31}:{k}'
    if kind == 'ldrq':
        return f'%ldrq:{w & 31}:{(w >> 5) & 31}:{k}'
    if kind == 'addlo':
        return f'%addlo:{w & 31}:{(w >> 5) & 31}:{k}'
    if kind == 'adr':
        return f'%adr:{w & 31}:{k}'
    if kind == 'memlo':
        return f'%memlo:{use["mkind"]}:{w & 31}:{(w >> 5) & 31}:{k}'
    if kind == 'lit':
        return f'%lit:{use["mkind"]}:{w & 31}:{k}'
    return f'{w:x}'


def named_bounds(obj, uses):
    spans = set()
    for u in uses:
        if 'sym' not in u:
            return None
        _, kind, _, value, size = obj.syms[u['sym']]
        if kind == SECTION or not size or not 0 <= u['add'] <= size:
            return None
        spans.add((value, value + size))
    return spans.pop() if len(spans) == 1 else None


def exact_bounds(obj, uses):
    spans = set()
    for u in uses:
        if 'sym' not in u:
            return None
        _, kind, section, value, size = obj.syms[u['sym']]
        if not 0 < section < min(len(obj.sec), 0xff00):
            return None
        label, at = kind != SECTION, value + u['add']
        if label and size:
            span = None if obj.shared(section, value, value + size) else (value, value + size)
        elif obj.sec[section][2] & MERGE:
            span = obj.element(section, value if label else at)
        else:
            span = obj.alone(section)
        if span is None or at < span[0]:
            return None
        spans.add(span)
    return spans.pop() if len(spans) == 1 else None


def statics():
    if 'statics' not in sys.modules:
        sys.path.append(os.path.join(HERE, '..', 'A64Stave'))
    return importlib.import_module('statics')


class Told:
    def __init__(self, obj, *where):
        self.obj, self.where, self.found, self.used = obj, where, None, False

    def bounds(self, uses):
        span = exact_bounds(self.obj, uses)
        if span is not None or self.where[0] is None or any('sym' not in u for u in uses):
            return span
        if self.found is None:
            self.found = statics().find(self.obj, *self.where)
        span = self.found[0].get(self.obj.syms[uses[0]['sym']][2])
        self.used = self.used or span is not None
        return span

    def names(self):
        return self.found[1] if self.used else ()


def section_bounds(obj, section):
    start = obj.sec[section][3] if obj.kind != 1 else 0
    return start, start + obj.sec[section][5]


def move_lent(obj, single, deferred, told):
    while True:
        spans = []
        for key, uses in deferred:
            if len(key) == 2 and 0 < key[0] < len(obj.sec):
                spans.append((key[0], *(told.bounds(uses) or section_bounds(obj, key[0]))))
        hit = [k for k, (_, wide, _) in single.items() if any(s == k[0] and lo < k[1] + wide and k[1] < hi for s, lo, hi in spans)]
        if not hit:
            return
        for k in hit:
            deferred.append((k, single.pop(k)[0]))


def got_target(obj, gkey, single):
    _, sym, add = gkey
    name, _, section, at, _ = obj.syms[sym]
    bounds = named_bounds(obj, [{'sym': sym, 'add': 0}])
    if add or bounds is None or not 0 < section < 0xff00 or obj.binds[sym] not in (LOCAL, GLOBAL):
        return None
    mode, err, info = classify_target(obj, section, at, 0, True, name, bounds)
    if mode == 'err' or any(k[0] == section and k[1] < bounds[1] and bounds[0] < k[1] + wide for k, (_, wide, _) in single.items()):
        return None
    return mode, info


class Lent:
    def __init__(self, obj, told, tables=(), single=None):
        self.told, self.obj, self.globs, self.blobs, self.refs, self.loose, self.tables = told, obj, {}, {}, [], set(), dict(tables)
        self.guards, self.names = [], set()
        for section in {k[0] for k in (*self.tables, *(single or ()))}:
            self.rests('table:fixed:' + clean_name(obj.section(section)))
        for (_, at), (uses, wide, _) in (single or {}).items():
            span = told.bounds(uses)
            if span is None or not span[0] <= at <= span[1] - wide:
                self.rests('globals:section')

    def rests(self, name):
        self.names.add(name)

    def add(self, mode, key, text, k, off):
        (self.blobs if mode == 'blob' else self.globs).setdefault(key, text)
        self.refs.append((k, key, off))

    def guard(self, key, k, through):
        self.add('glob', key, '$8', k, 0)
        self.guards.append((key, through))

    def text(self, mode, section, start, end):
        return '*' + self.obj.data(section, start, end - start).hex() if mode == 'blob' else f'${end - start}'

    def put(self, mode, info, k, uses):
        section, start, end, off = info
        lo, hi = tables.room(self.tables, section, start + off, start, end)
        key = (section, lo, hi)
        self.add(mode, key, self.text(mode, *key), k, start + off - lo)
        if self.told.bounds(uses) is None:
            self.loose.add(key)

    def join(self):
        spans = []
        for key in sorted(k for k in (*self.globs, *self.blobs) if isinstance(k[0], int)):
            if spans and spans[-1][0][0] == key[0] and key[1] < spans[-1][0][2]:
                (section, lo, hi), old = spans[-1]
                spans[-1] = (section, lo, max(hi, key[2])), [*old, key]
            else:
                spans.append((key, [key]))
        for new, old in spans:
            if len(old) == 1:
                continue
            mode = 'blob' if all(k in self.blobs for k in old) else 'glob'
            rows = self.blobs if mode == 'blob' else self.globs
            first = next(k for k in rows if k in old)
            kept = [(new, self.text(mode, *new)) if k == first else (k, t) for k, t in rows.items() if k == first or k not in old]
            for l in (self.globs, self.blobs):
                for k in old:
                    l.pop(k, None)
            rows.clear()
            rows.update(kept)
            self.refs = [(k, new, off + key[1] - new[1]) if key in old else (k, key, off) for k, key, off in self.refs]
            self.loose = self.loose - set(old) | {new}

    def index(self, key):
        return list(self.globs).index(key) if key in self.globs else len(self.globs) + list(self.blobs).index(key)

    def tokens(self, areas):
        if areas:
            self.join()
        rmap = [f'@{k}:{list(self.blobs).index(key)}:{off % (1 << 64)}' for k, key, off in self.refs if key in self.blobs]
        gmap = [f'#{k}:{list(self.globs).index(key)}:{off % (1 << 64)}' for k, key, off in self.refs if key in self.globs]
        out = [*self.blobs.values(), *rmap, *self.globs.values(), *gmap]
        if areas:
            out += self.areas() + self.bytes_from()
        else:
            for key in self.blobs:
                self.rests('globals')
                self.rests('table:fixed:' + clean_name(self.obj.section(key[0])))
        if self.loose:
            self.rests('globals:section')
        self.names.update(self.told.names())
        return out + self.fixed() + [f'?{self.index(key)}:{through}' for key, through in self.guards] + self.named() + [f'&?{n}' for n in sorted(self.names)]

    def areas(self):
        out, shown = [], {}
        for key in [k for k in (*self.globs, *self.blobs) if k in self.loose]:
            if key[0] == 'thread':
                out.append(f'^{self.index(key)}:{THREAD + self.index(key)}:0:{key[3] - key[2]}:1')
                continue
            start, end = tables.room(self.tables, key[0], key[1], *section_bounds(self.obj, key[0]))
            part = key[0] + (sum(t.key[0] == key[0] and t.key[1] < key[1] for t in self.tables.values()) << 32)
            out.append(f'^{self.index(key)}:{part}:{key[1] - start}:{end - start}:1')
            if self.readable(key[0], start, end):
                shown[part] = f'^={part}:' + self.obj.data(key[0], start, end - start).hex()
        return out + list(shown.values())

    def readable(self, section, start, end):
        return 0 < end - start <= SHOWN and self.obj.sec[section][1] == 1 and not self.obj.is_writable_sec(section) and not self.obj.has_reloc_in(section, start, end)

    said = []

    def named(self):
        syms, out = self.obj.sec_syms, []
        for j, key in enumerate(self.globs):
            if not isinstance(key[0], int):
                continue
            section, start, end = key
            here = [n for v, z, _, n in syms.get(section, ()) if v == start and v + z == end]
            texts = {t for k, t in self.said for n in here if n == k or k.endswith('*') and n.startswith(k[:-1])}
            if len(texts) == 1 and start % 8 == 0 and (end - start) % 8 == 0:
                out.append(f'&g{j}|{texts.pop()}')
        return out

    def fixed(self):
        out = []
        for j, key in enumerate(self.globs):
            names = self.obj.table(*key) if isinstance(key[0], int) else []
            if names:
                out.append(f'={j}:' + ','.join(clean_name(n) for n in names) + ':' + clean_name(self.obj.section(key[0])))
            if isinstance(key[0], int) and (not self.obj.is_writable_sec(key[0]) or self.obj.sec_names[key[0]].startswith('.data.rel.ro')):
                out.append(f'&!{j}:' + clean_name(self.obj.section(key[0])))
        return out

    def bytes_from(self):
        return [f'&!{len(self.globs) + j}:' + clean_name(self.obj.section(key[0])) for j, key in enumerate(self.blobs)]


def classify_target(obj, section, at, width, allow_writable, said, bounds=None):
    if not (0 < section < len(obj.sec) and section < 0xff00):
        return 'err', f'!other:{said}', None
    s = obj.sec[section]
    sh_type, sh_flags = s[1], s[2]
    sec_start = s[3] if obj.kind != 1 else 0
    sec_end = sec_start + s[5]
    if sh_type not in (1, 8) or not (sh_flags & 2) or (sh_flags & 4):
        return 'err', f'!wide:{said}', None
    if width > 0:
        if at % width or not sec_start <= at <= sec_end - width:
            return 'err', f'!wide:{said}', None
    elif not sec_start <= at < sec_end + (bounds is not None):
        return 'err', f'!wide:{said}', None
    obj_start, obj_end = bounds or obj.slice_bounds(section, at)[:2]
    if obj_end <= obj_start:
        return 'err', f'!wide:{said}', None
    is_write = obj.is_writable_sec(section)
    is_moved = obj.has_reloc_in(section, obj_start, obj_end)
    if is_write:
        if not allow_writable:
            return 'err', f'!write:{said}', None
        return 'glob', None, (section, obj_start, obj_end, at - obj_start)
    if is_moved or sh_type != 1:
        if not allow_writable:
            return 'err', f'!moved:{said}', None
        return 'glob', None, (section, obj_start, obj_end, at - obj_start)
    return 'blob', None, (section, obj_start, obj_end, at - obj_start)


GUARDS = ('__stack_chk_guard',)


def thread_slots(obj, code, start, rel, k, lent):
    groups, out = {}, {}
    for i in range(0, len(code), 4):
        rkind, sym, add = rel.get(start + i, (0, 0, 0))
        if rkind in TLS:
            groups.setdefault((obj.syms[sym][2], obj.syms[sym][3] + add), []).append((i, rkind, sym, add))
    for (section, at), uses in groups.items():
        words = [struct.unpack_from('<I', code, i)[0] for i, *_ in uses]
        if not 0 < section < min(len(obj.sec), 0xff00) or not obj.sec[section][2] & 0x400 or not obj.sec[section][2] & 2:
            continue
        if any(obj.binds[sym] not in (LOCAL, GLOBAL) for _, _, sym, _ in uses) or any(w & 0xffc00000 != TLS[kind] for w, (_, kind, _, _) in zip(words, uses)):
            continue
        bounds = exact_bounds(obj, [{'sym': sym, 'add': add} for _, _, sym, add in uses])
        lo, hi, told = (*bounds, True) if bounds else obj.slice_bounds(section, at)
        if not told or not 0 <= lo <= at <= hi <= obj.sec[section][5] or lo == hi:
            continue
        key = 'thread', section, lo, hi
        lent.add('glob', key, f'${hi - lo}', k, at - lo)
        if bounds is None:
            lent.loose.add(key)
        for w, (i, kind, _, _) in zip(words, uses):
            out[i] = f'%tls:{int(kind == 549)}:{w & 31}:{w >> 5 & 31}:{k}'
        k += 1
    return out


def constants(obj, code, start, rel, allow_writable=False, home=None):
    if obj.kind != 1:
        return linked_constants(obj, code, start, allow_writable, home)
    groups = {}
    got_groups = {}
    for i in range(0, len(code), 4):
        rkind, sym, add = rel.get(start + i, (0, 0, 0))
        if rkind not in DATA:
            continue
        w, = struct.unpack_from('<I', code, i)
        name, _, section, value, _ = obj.syms[sym]
        at = value + add
        plain = 0 < section < 0xff00
        said = clean_name((name or obj.section(section) if plain else name) + (f'+{add:#x}' if add else ''))
        if rkind in (GOT_PAGE, GOT_LO12):
            if not allow_writable:
                got_groups.setdefault((sym, add, rkind, i), ('raw', odd(rkind, name or said), i))
                continue
            if rkind == GOT_PAGE and decode_adrp(w, start + i) is not None:
                got_groups.setdefault(('got', sym, add), []).append({'i': i, 'kind': 'page', 'w': w, 'mkind': None, 'width': 8, 'said': said})
            elif rkind == GOT_LO12 and (w & 0xffc00000) == 0xf9400000:
                got_groups.setdefault(('got', sym, add), []).append({'i': i, 'kind': 'memlo', 'w': w, 'mkind': 'x', 'width': 8, 'said': said})
            else:
                got_groups.setdefault(('got_err', sym, add, i), ('raw', f'!wide:{said}', i))
            continue
        use = {'i': i, 'w': w, 'rkind': rkind, 'sym': sym, 'add': add, 'said': said, 'bad': None, 'mkind': None, 'width': 0}
        if rkind in ADRP:
            use['kind'] = 'page' if decode_adrp(w, start + i) is not None else 'bad'
            if use['kind'] == 'bad':
                use['bad'] = 'wide'
        elif rkind == ADD_LO12:
            if decode_addlo(w) is not None:
                use['kind'] = 'addlo'
            else:
                use['kind'], use['bad'] = 'bad', 'wide'
        elif rkind == ADR_PREL_LO21:
            if decode_adr(w, start + i) is not None:
                use['kind'] = 'adr'
            else:
                use['kind'], use['bad'] = 'bad', 'wide'
        elif rkind == LD_PREL_LO19:
            d = decode_lit(w, start + i)
            if d is not None:
                use['kind'], use['mkind'], use['width'] = 'lit', d[0], d[1]
            else:
                use['kind'], use['bad'] = 'bad', 'wide'
        elif rkind == LDST128_LO12:
            if (w & 0xffc00000) == 0x3dc00000:
                use['kind'], use['mkind'], use['width'] = 'ldrq', 'q', 16
            else:
                use['kind'], use['bad'] = 'bad', 'wide'
        else:
            d = decode_memlo(w)
            exp_scale = RELOC_SCALE.get(rkind)
            if d is not None and d[1] == exp_scale and d[0] != 'q':
                mkind, _, width = d[0], d[1], d[2]
                use['kind'] = 'ldrd' if mkind == 'd' else 'memlo'
                use['mkind'], use['width'] = mkind, width
            else:
                use['kind'], use['bad'] = 'bad', 'wide'
        key = (section, at) if plain else (sym, add, section)
        groups.setdefault(key, []).append(use)
    jumps, told = jump_tables(obj, code, start, home, groups), Told(obj, home, start, len(code))
    out, vals = {}, []
    single, deferred = {}, []
    for key, uses in groups.items():
        if key in jumps:
            continue
        only_dq = all(u['kind'] in ('page', 'ldrd', 'ldrq') for u in uses)
        if only_dq:
            sizes = {16 if u['kind'] == 'ldrq' else 8 for u in uses if u['kind'] != 'page'}
            wide = max(sizes) if sizes else 8
            read = [datum(obj, u['sym'], u['add'], None, wide) for u in uses]
            reason = next((val for k, val in read if k is None), None)
            if reason is None:
                single[key] = uses, wide, read[0][1]
                continue
            if reason.startswith('!other:') or (sizes and reason.startswith('!wide:')) or (reason.startswith(('!write:', '!moved:')) and not allow_writable):
                for u in uses:
                    out[u['i']] = reason
                continue
        deferred.append((key, uses))
    if allow_writable:
        move_lent(obj, single, deferred, told)
    lent = Lent(obj, told, jumps, single)
    for uses, _, words in single.values():
        for u in uses:
            out[u['i']] = slot_for_use(u, len(vals))
        vals += [f'={v:x}' for v in words]
    next_k = table_slots(obj, jumps, groups, start, len(vals), out)
    for key, uses in deferred:
        bad_use = next((u for u in uses if u['bad'] is not None), None)
        if bad_use is not None:
            for u in uses:
                out[u['i']] = f'!{bad_use["bad"]}:{u["said"]}'
            continue
        if allow_writable and key[1:] == (0, 0) and obj.syms[key[0]][0] in GUARDS and all(u['kind'] == 'page' or (u['kind'], u['mkind']) == ('memlo', 'x') for u in uses):
            lent.guard(('guard', key[0]), next_k, 0)
            for u in uses:
                out[u['i']] = slot_for_use(u, next_k)
            next_k += 1
            continue
        other = next((u for u in uses if not (0 < obj.syms[u['sym']][2] < 0xff00) or obj.binds[u['sym']] not in (LOCAL, GLOBAL)), None)
        if other is not None:
            for u in uses:
                out[u['i']] = f'!other:{u["said"]}'
            continue
        section, at = key
        need_w = max((u['width'] for u in uses), default=0)
        if any(u['kind'] == 'ldrq' for u in uses):
            for u in uses:
                out[u['i']] = f'!wide:{u["said"]}'
            continue
        bad_align = next((u for u in uses if u['width'] > 0 and (at % u['width'] or not 0 <= at <= obj.sec[section][5] - u['width'])), None)
        if bad_align is not None:
            for u in uses:
                out[u['i']] = f'!wide:{u["said"]}'
            continue
        mode, err, info = classify_target(obj, section, at, need_w, allow_writable, uses[0]['said'], told.bounds(uses))
        if mode == 'err':
            for u in uses:
                out[u['i']] = err
            continue
        k = next_k
        next_k += 1
        lent.put(mode, info, k, uses)
        for u in uses:
            out[u['i']] = slot_for_use(u, k, as_blob=True)
    for gkey, item in got_groups.items():
        if isinstance(item, tuple):
            _, err, i = item
            out[i] = err
            continue
        k = next_k
        next_k += 1
        if gkey[2] == 0 and obj.syms[gkey[1]][0] in GUARDS and obj.syms[gkey[1]][2] == 0:
            lent.guard(gkey, k, 1)
            for u in item:
                out[u['i']] = slot_for_use(u, k)
            continue
        aim = got_target(obj, gkey, single)
        if aim is None:
            lent.add('glob', gkey, '$8', k, 0)
            for u in item:
                out[u['i']] = slot_for_use(u, k)
            continue
        lent.put(*aim, next_k, [{'sym': gkey[1], 'add': 0}])
        for u in item:
            out[u['i']] = slot_for_use(u, k) if u['kind'] == 'page' else f'%gotlo:{u["w"] & 31}:{(u["w"] >> 5) & 31}:{k}:{next_k}'
        next_k += 1
    if allow_writable:
        out |= thread_slots(obj, code, start, rel, next_k, lent)
    return out, vals + lent.tokens(allow_writable)


def linked_constants(obj, code, start, allow_writable=False, home=None):
    targets = branch_targets(code)
    pages = {}
    groups = {}
    adrp_uses = {}
    for i in range(0, len(code), 4):
        if i in targets:
            pages.clear()
        pc_va = start + i
        w, = struct.unpack_from('<I', code, i)
        d = decode_adrp(w, pc_va)
        if d is not None:
            rd, page_va = d
            if rd < 31:
                pages[rd] = (i, page_va, w)
            else:
                pages.pop(rd, None)
            continue
        d = decode_adr(w, pc_va)
        if d is not None:
            rd, target_va = d
            pages.pop(rd, None)
            sec = obj.sec_by_va(target_va)
            if sec is not None and not (obj.sec[sec][2] & 4):
                groups.setdefault((sec, target_va), []).append({'i': i, 'kind': 'adr', 'w': w, 'mkind': None, 'width': 0, 'said': sym_label(obj, sec, target_va)})
            continue
        d = decode_lit(w, pc_va)
        if d is not None:
            mkind, width, rt, target_va = d
            pages.pop(rt, None)
            sec = obj.sec_by_va(target_va)
            if sec is not None and not (obj.sec[sec][2] & 4):
                groups.setdefault((sec, target_va), []).append({'i': i, 'kind': 'lit', 'w': w, 'mkind': mkind, 'width': width, 'said': sym_label(obj, sec, target_va)})
            continue
        d = decode_addlo(w)
        if d is not None:
            rd, rn, off = d
            if rn in pages:
                adrp_i, page_va, adrp_w = pages[rn]
                target_va = page_va + off
                sec = obj.sec_by_va(target_va)
                if sec is not None and not (obj.sec[sec][2] & 4):
                    use = {'i': i, 'kind': 'addlo', 'w': w, 'mkind': None, 'width': 0, 'said': sym_label(obj, sec, target_va)}
                    groups.setdefault((sec, target_va), []).append(use)
                    adrp_uses.setdefault(adrp_i, (adrp_w, []))[1].append((sec, target_va))
            pages.pop(rd, None)
            continue
        d = decode_memlo(w)
        if d is not None:
            mkind, _, width, rt, rn, off, is_load, is_gpr = d
            if rn in pages:
                adrp_i, page_va, adrp_w = pages[rn]
                target_va = page_va + off
                sec = obj.sec_by_va(target_va)
                if sec is not None and not (obj.sec[sec][2] & 4):
                    kind = 'ldrq' if mkind == 'q' else 'ldrd' if mkind == 'd' else 'memlo'
                    use = {'i': i, 'kind': kind, 'w': w, 'mkind': mkind, 'width': width, 'said': sym_label(obj, sec, target_va)}
                    groups.setdefault((sec, target_va), []).append(use)
                    adrp_uses.setdefault(adrp_i, (adrp_w, []))[1].append((sec, target_va))
            if is_load and is_gpr:
                pages.pop(rt, None)
            continue
        invalidate_pages(pages, w)
    jumps, told = jump_tables(obj, code, start, home, groups), Told(obj, home, start, len(code))
    out, vals = {}, []
    key_to_k = {}
    key_err = {}
    single, deferred = {}, []
    for key, uses in groups.items():
        if key in jumps:
            continue
        section, at = key
        only_dq = all(u['kind'] in ('ldrd', 'ldrq') for u in uses) and bool(uses)
        if only_dq:
            sizes = {16 if u['kind'] == 'ldrq' else 8 for u in uses}
            wide = max(sizes)
            s = obj.sec[section]
            sec_start = s[3]
            if s[1] == 1 and (s[2] & 2) and not (s[2] & 1) and not obj.is_writable_sec(section) and not obj.has_reloc_in(section, at, at + wide) and at % wide == 0 and s[8] % wide == 0 and sec_start <= at <= sec_start + s[5] - wide:
                single[key] = uses, wide, struct.unpack(f'<{wide // 8}Q', obj.data(section, at, wide))
                continue
        deferred.append((key, uses))
    if allow_writable:
        move_lent(obj, single, deferred, told)
    lent = Lent(obj, told, jumps, single)
    for key, (uses, _, words) in single.items():
        key_to_k[key] = len(vals)
        for u in uses:
            out[u['i']] = slot_for_use(u, len(vals))
        vals += [f'={v:x}' for v in words]
    for n, key in enumerate(jumps):
        key_to_k[key] = len(vals) + n
    next_k = table_slots(obj, jumps, groups, start, len(vals), out)
    for key, uses in deferred:
        section, at = key
        if any(u['kind'] == 'ldrq' for u in uses):
            key_err[key] = f'!wide:{uses[0]["said"]}'
            for u in uses:
                out[u['i']] = key_err[key]
            continue
        need_w = max((u['width'] for u in uses), default=0)
        mode, err, info = classify_target(obj, section, at, need_w, allow_writable, uses[0]['said'])
        if mode == 'err':
            key_err[key] = err
            for u in uses:
                out[u['i']] = err
            continue
        k = next_k
        next_k += 1
        key_to_k[key] = k
        lent.put(mode, info, k, uses)
        for u in uses:
            out[u['i']] = slot_for_use(u, k, as_blob=True)
    for adrp_i, (adrp_w, refs) in adrp_uses.items():
        err = next((key_err[r] for r in refs if r in key_err), None)
        if err is not None:
            out[adrp_i] = err
            continue
        k = next((key_to_k[r] for r in refs if r in key_to_k), None)
        if k is not None:
            out[adrp_i] = f'%page:{adrp_w & 31}:{k}'
    return out, vals + lent.tokens(allow_writable)


def leaves(w, i, size):
    return w >> 26 == 0b000101 and not 0 <= i + 4 * sext(w & 0x3ffffff, 26) <= size


def slots(obj, name, allow_writable=False):
    shndx, value, size = obj.funcs[name]
    code = obj.data(shndx, value, size)
    rel = obj.relocs.get(shndx, {})
    out, calls = [], []
    known, vals = constants(obj, code, value, rel, allow_writable, shndx)
    for i in range(0, size, 4):
        w, = struct.unpack_from('<I', code, i)
        r = rel.get(value + i)
        target, tail = None, False
        if i in known:
            out.append(known[i])
            continue
        if r is not None:
            kind, sym, add = r
            to, _, section, at, _ = obj.syms[sym]
            tail = kind == JUMP26 and w >> 26 == 0b000101
            if kind == 283 or tail:
                target = to if to and add == 0 else obj.at.get((section, at + add))
                if target is None or tail and target == name:
                    out.append(odd(kind, f'section_{section}+{at + add:#x}' if target is None else name) if tail else '!call')
                    continue
            else:
                out.append(odd(kind, to or obj.at.get((section, at + add)) or f'section_{section}+{at + add:#x}'))
                continue
        elif w >> 26 == 0b100101:
            at = value + i + 4 * sext(w & 0x3ffffff, 26)
            if obj.kind != 1 and at in obj.plt:
                out.append(f'!call:{clean_name(obj.plt[at])}')
                continue
            target = obj.at.get((shndx, at))
            if target is None and obj.kind != 1:
                target = obj.at_va.get(at)
            if target is None:
                out.append('!call')
                continue
        elif leaves(w, i, size):
            at = value + i + 4 * sext(w & 0x3ffffff, 26)
            if obj.kind != 1 and at in obj.plt:
                out.append(f'!tail:{clean_name(obj.plt[at])}')
                continue
            target = obj.at.get((shndx, at))
            if target is None and obj.kind != 1:
                target = obj.at_va.get(at)
            tail = target is not None
        if target is None:
            out.append(f'{w:x}')
        else:
            if target not in calls:
                calls.append(target)
            out.append(f'%tail:{calls.index(target)}' if tail else f'@{calls.index(target)}')
    return out + vals, calls


class Program:
    def __init__(self, objects, sigs):
        self.sigs, self.where, self.objs, self.origin = sigs, {}, {}, {}
        for p in objects:
            o = self.objs[p] = Obj(p)
            for n in o.funcs:
                self.where.setdefault(n, []).append(p)

    def find(self, name, near=None):
        ps = self.where.get(name, [])
        return near if near in ps else (ps[0] if ps else None)

    def closure(self, name, near=None, order=None, state=None):
        order = {} if order is None else order
        state = {} if state is None else state
        p = self.find(name, near)
        if p is not None and (name in self.objs[p].twice or self.origin.setdefault(name, p) != p):
            raise SystemExit(f'{name}: more than one function of this name; formal/A64Stave/chain.py tells them apart by object')
        if name in order:
            return order
        if state.get(name):
            raise SystemExit(f'{name}: recursive calls are not supported')
        state[name] = True
        if p is None:
            raise SystemExit(f'{name}: no such function in the given objects')
        if name not in self.sigs:
            raise SystemExit(f'{name}: no signature')
        s, calls = slots(self.objs[p], name)
        for c in calls:
            self.closure(c, p, order, state)
        order[name] = (s, calls)
        return order


def load_sigs(path):
    with open(path) as f:
        d = json.load(f)
    fs = d['functions'] if isinstance(d, dict) else d
    out = {}
    for f in fs:
        if all(a in KIND for a in f['args']) and f['ret'] in KIND:
            out[f['name']] = ([KIND[a] for a in f['args']], KIND[f['ret']])
    return out


def request(order, sigs):
    lines = []
    for n, (s, calls) in order.items():
        args, ret = sigs[n]
        lines.append(' '.join(['fn', n, ret, str(len(args)), *args, str(len(calls)), *calls, *s]))
    return lines


def run_lifter(lines, out):
    exe = os.path.join(HERE, '..', '.lake', 'build', 'bin', 'a64lift')
    r = subprocess.run([exe, out], input='\n'.join(lines) + '\n', capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(r.stderr or 'a64lift failed')
    return r.stdout


def check(path, symbol, limit):
    with open(path) as f:
        src = f.read() + f'\n#print axioms {symbol}.correct\n'
    root = os.path.join(HERE, '..')
    p = subprocess.Popen(['lake', 'env', 'lean', '--stdin'], cwd=root, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, start_new_session=True)
    try:
        out, _ = p.communicate(src, timeout=limit)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.wait()
        print(f'not checked: no answer in {limit:g} s')
        return 1
    m = re.search(r'depends on axioms: \[([^\]]*)\]', out)
    known = {'propext', 'Classical.choice', 'Quot.sound'}
    ok = p.returncode == 0 and m and set(m.group(1).replace(',', ' ').split()) <= known
    print(out.strip()[:2000] if not ok else f'checked: {symbol}.correct, axioms {m.group(1)}')
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser(description='lift a function of an AArch64 object file to a Lean definition with a theorem')
    ap.add_argument('object')
    ap.add_argument('symbol')
    ap.add_argument('--sigs', help='functions.json with argument and result types')
    ap.add_argument('--args', help='argument types, for example u32,u64')
    ap.add_argument('--ret', help='result type')
    ap.add_argument('--with', dest='more', action='append', default=[], help='more object files for callees')
    ap.add_argument('--out', default='.')
    ap.add_argument('--check', type=float, metavar='SECONDS', help='let Lean check the file, with this time limit')
    a = ap.parse_args()
    sigs = load_sigs(a.sigs) if a.sigs else {}
    if a.ret:
        sigs[a.symbol] = ([KIND[t] for t in (a.args or '').split(',') if t], KIND[a.ret])
    pr = Program([a.object, *a.more], sigs)
    order = pr.closure(a.symbol, a.object)
    names = ','.join(order)
    path = os.path.join(a.out, a.symbol + '.lean')
    if os.path.exists(path):
        os.remove(path)
    sys.stdout.write(run_lifter(request(order, sigs) + [f'write {a.symbol}.lean {names}'], a.out))
    if not os.path.exists(path):
        raise SystemExit(1)
    print(path)
    if a.check:
        raise SystemExit(check(path, a.symbol, a.check))


if __name__ == '__main__':
    main()
