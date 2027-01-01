import argparse
import bisect
import collections
import dataclasses
import json
import os
import re
import struct
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dwarf
import given as given_mod
import objects

LIFT = objects.lifter()

CALL26, JUMP26, ABS64 = 283, 282, 257
ADR_PREL_LO21 = 274
ADR_PREL_PG_HI21, ADR_PREL_PG_HI21_NC = 275, 276
ADD_ABS_LO12_NC = 277
LDST_LO12 = {278: 0, 284: 1, 285: 2, 286: 3, 299: 4}
GOT_PAGE, GOT_LO12 = 311, 312
TLS_HI12, TLS_LO12 = 549, 551

BAILOUT_PRIMS = {'longjmp', '_longjmp', 'siglongjmp', '__siglongjmp', '__longjmp_chk', 'setcontext'}
PROCESS_EXIT = {'abort', 'exit', '_exit', '_Exit', 'quick_exit', '__stack_chk_fail', '__assert_fail', '__assert_perror_fail'}
SETJMP_PRIMS = {'setjmp', '_setjmp', 'sigsetjmp', '__sigsetjmp'}
REQ_ALLOCS = {
    '_emalloc': 'request', 'emalloc': 'request',
    '_ecalloc': 'request', 'ecalloc': 'request',
    '_erealloc': 'request', 'erealloc': 'request',
    '_estrdup': 'request', 'estrdup': 'request',
    '_estrndup': 'request', 'estrndup': 'request',
    '_safe_emalloc': 'request',
    'zend_arena_alloc': 'request', 'zend_string_alloc': 'request',
    'apr_palloc': 'request', 'apr_pcalloc': 'request', 'apr_pstrdup': 'request',
    'ngx_palloc': 'request', 'ngx_pnalloc': 'request',
}
ZEROING_ALLOCS = {'calloc', '_ecalloc', 'ecalloc', 'apr_pcalloc'}
COND_REQ_ALLOCS = {
    '_pemalloc': ('request', 1),
    'pemalloc': ('request', 1),
    'zend_string_init': ('request', 2),
}
PERSIST_ALLOCS = {'malloc', 'calloc', 'realloc', 'reallocarray', 'strdup', 'strndup', 'mmap', 'aligned_alloc'}
NULLABLE_ALLOCS = {'malloc', 'calloc', 'realloc', 'reallocarray', 'aligned_alloc', 'strdup', 'strndup'}
FREE_FUNCS = {'free', 'efree', '_efree'}
RESET_FUNCS = {
    'zend_mm_shutdown': 'request',
    'shutdown_memory_manager': 'request',
    'apr_pool_clear': 'request',
    'apr_pool_destroy': 'request',
    'ngx_destroy_pool': 'request',
}
MEMSET_FUNCS = {'memset'}
SHUTDOWN_RX = re.compile(r'(?:r?shutdown|deactivate|cleanup|destroy|dtor|teardown|fini|reset_state)(?:$|_)', re.I)
RINIT_RX = re.compile(r'(?:^|_)(?:rinit|request_init|request_startup|zend_activate|init_compiler|init_executor)(?:$|_)', re.I)
_DEREF_GLOB_RX = re.compile(r'^\*(.+)\+0x([0-9a-fA-F]+)$')

WIT_STACK_LO = 0x7ffec000
WIT_STACK_HI = 0x7fff0000
WIT_GLOB_BASE = 0x200000
WIT_GLOB_STRIDE = 0x1000
WIT_CODE_BASE = 0x100000
WIT_CODE_STRIDE = 0x1000
WIT_ARENA_BASE = 0x400000
WIT_ARENA_STRIDE = 0x10000


def _sext(v, bits):
    return v - (1 << bits) if (v >> (bits - 1)) & 1 else v


def _s64(v):
    v &= (1 << 64) - 1
    return v - (1 << 64) if v >> 63 else v


def _u64(v):
    return v & ((1 << 64) - 1)


def _u32(v):
    return v & ((1 << 32) - 1)


def _decode_bitmask(n, imms, immr, sf):
    esize_bits = (n << 6) | (~imms & 0x3f)
    if esize_bits == 0:
        return None
    l = esize_bits.bit_length() - 1
    if l < 1 or l > 6:
        return None
    esize = 1 << l
    if not sf and esize == 64:
        return None
    levels = esize - 1
    s = imms & levels
    r = immr & levels
    if s == levels:
        return None
    welem = (1 << (s + 1)) - 1
    elem = ((welem >> r) | (welem << (esize - r))) & ((1 << esize) - 1)
    bits = 64 if sf else 32
    val = 0
    for shift in range(0, bits, esize):
        val |= elem << shift
    return val


@dataclasses.dataclass
class FuncIR:
    name: str
    path: str = ''
    base_va: int = 0
    words: list = dataclasses.field(default_factory=list)
    calls: dict = dataclasses.field(default_factory=dict)
    tail_calls: dict = dataclasses.field(default_factory=dict)
    rel_globs: dict = dataclasses.field(default_factory=dict)
    tls_refs: dict = dataclasses.field(default_factory=dict)
    static_ro: set = dataclasses.field(default_factory=set)

    @property
    def direct_callees(self):
        return set(self.calls.values()) | set(self.tail_calls.values())


@dataclasses.dataclass
class BinaryIR:
    funcs: dict = dataclasses.field(default_factory=dict)
    table_hooks: set = dataclasses.field(default_factory=set)
    fini_hooks: set = dataclasses.field(default_factory=set)
    global_sizes: dict = dataclasses.field(default_factory=dict)
    global_ro: set = dataclasses.field(default_factory=set)
    global_tls: set = dataclasses.field(default_factory=set)
    field_names: dict = dataclasses.field(default_factory=dict)


@dataclasses.dataclass
class Val:
    kind: str
    glob: str = ''
    off: int = 0
    arena: str = ''
    arg: int = -1
    site: int = -1
    uninit: bool = False
    const: int = 0

    def is_req(self):
        return self.kind == 'req'

    def is_null(self):
        return self.kind == 'null'

    def is_zero(self):
        return self.kind == 'null'

    def with_off(self, delta):
        if self.kind in ('glob_addr', 'req', 'cond_req', 'persist', 'arg'):
            return dataclasses.replace(self, off=self.off + delta)
        if self.kind == 'null' and delta == 0:
            return self
        if self.kind == 'const':
            return dataclasses.replace(self, const=_u64(self.const + delta))
        return TOP


BOT = Val('bot')
NULL = Val('null')
PERSIST = Val('persist')
TOP = Val('top')


def _join_val(a, b):
    if a == b:
        return a
    if a.kind == 'bot':
        return b
    if b.kind == 'bot':
        return a
    if a.kind == 'top' or b.kind == 'top':
        return TOP
    if a.kind == 'req' and b.kind == 'req' and a.arena == b.arena:
        return Val('req', arena=a.arena, site=min(a.site, b.site), uninit=a.uninit or b.uninit)
    if a.kind == 'req' and b.kind == 'null':
        return a
    if b.kind == 'req' and a.kind == 'null':
        return b
    if a.kind == 'cond_req' and b.kind == 'cond_req' and a.arena == b.arena and a.arg == b.arg:
        return a
    if a.kind == 'glob_addr' and b.kind == 'glob_addr' and a.glob == b.glob and a.off == b.off:
        return a
    return TOP


def _canon_glob(elf, sym_idx, add, obj_tag=''):
    name, _, sec, val, size = elf.syms[sym_idx]
    if 0 < sec < 0xff00:
        sec_name = elf.section(sec)
        if name and not name.startswith('.'):
            return name, add, size or 0, not elf.is_writable_sec(sec)
        base = f'{sec_name}+0x{val:x}'
        if obj_tag:
            base = f'{obj_tag}:{base}'
        return base, add, size or 0, not elf.is_writable_sec(sec)
    if name:
        return name, add, size or 0, False
    return f'ext_{sym_idx}', add, 0, False


_DW_TAG_STRUCT = 0x13
_DW_TAG_UNION = 0x17
_DW_TAG_CLASS = 0x02
_DW_TAG_MEMBER = 0x0d
_DW_TAG_POINTER = 0x0f
_DW_TAG_VARIABLE = 0x34
_DW_TAG_SUBPROGRAM = 0x2e
_DW_TAG_INLINED = 0x1d
_DW_TAG_LEXICAL = 0x0b
_DW_TAG_SAME = {0x16, 0x26, 0x35, 0x37, 0x47}
_DW_AT_NAME = 0x03
_DW_AT_TYPE = 0x49
_DW_AT_LOC = 0x38
_DW_AT_DECL = 0x3c
_DW_AT_ORIGIN = 0x31
_DW_AT_SPEC = 0x47
_DW_AT_LINKAGE = 0x6e
_DW_AT_OFFSETS = 0x72
_DW_AT_ADDRS = 0x73
_DW_AT_LISTS = 0x8c


def _extract_dwarf_field_names(obj, bir):
    try:
        dbg = obj.debug
        data = dbg.part('.debug_info')
        if not data or not dbg.part('.debug_abbrev'):
            return
        dies = {}
        vars_top = []
        at = 0
        while at < len(data):
            r = dwarf.Reader(data, at)
            size, off = r.length()
            end = r.at + size
            if end <= r.at or end > len(data):
                break
            u = {'start': at, 'off': off, 'version': r.num(2)}
            kind = r.num(1) if u['version'] > 4 else 1
            if u['version'] > 4:
                u['addr'], table_off = r.num(1), r.num(off)
            else:
                table_off, u['addr'] = r.num(off), r.num(1)
            if not 2 <= u['version'] <= 5:
                break
            if kind in (4, 5):
                r.take(8)
            if kind in (2, 6):
                r.take(8 + off)
            table = dbg.abbrevs(table_off)
            above = []
            while r.at < end:
                here = r.at
                code = r.uleb()
                if not code:
                    if above:
                        above.pop()
                    if not above:
                        break
                    continue
                tag, kids, attrs = table[code]
                raw = [(a, dbg.value(r, form, const, u)) for a, form, const in attrs]
                for a, v in raw:
                    if a == _DW_AT_OFFSETS:
                        u['offsets'] = v
                    elif a == _DW_AT_LISTS:
                        u['lists'] = v
                    elif a == _DW_AT_ADDRS:
                        u['addrs'] = v
                keep = {a: v for a, v in raw}
                keep['u'] = u
                keep['tag'] = tag
                keep['kids'] = []
                dies[here] = keep
                if above:
                    dies[above[-1]]['kids'].append(here)
                if tag == _DW_TAG_VARIABLE and not any(
                    dies[p]['tag'] in (_DW_TAG_SUBPROGRAM, _DW_TAG_INLINED, _DW_TAG_LEXICAL)
                    for p in above
                ):
                    vars_top.append(here)
                if kids:
                    above.append(here)
                elif not above:
                    break
            at = end

        def get_attr(d, attr):
            seen = 0
            while d is not None and seen < 8:
                if attr in d:
                    return dbg.far(d[attr], d['u'])
                d = dies.get(d.get(_DW_AT_ORIGIN, d.get(_DW_AT_SPEC)))
                seen += 1
            return None

        def unwrap_type(type_off):
            for _ in range(32):
                d = dies.get(type_off)
                if d is None or d['tag'] not in _DW_TAG_SAME:
                    return d
                type_off = d.get(_DW_AT_TYPE)
            return None

        def member_offset(m, parent_tag):
            loc = m.get(_DW_AT_LOC)
            if isinstance(loc, bool):
                return None
            if isinstance(loc, int):
                return loc
            if isinstance(loc, bytes) and len(loc) >= 2 and loc[0] == 0x23:
                return dwarf.Reader(loc, 1).uleb()
            if loc is None and parent_tag == _DW_TAG_UNION:
                return 0
            return None

        def populate_struct(gkey, td, base_off=0, prefix='', depth=0):
            if td is None or depth > 2 or td['tag'] not in (_DW_TAG_STRUCT, _DW_TAG_UNION, _DW_TAG_CLASS):
                return
            for k in td['kids']:
                m = dies.get(k)
                if m is None or m['tag'] != _DW_TAG_MEMBER or m.get(_DW_AT_DECL):
                    continue
                moff = member_offset(m, td['tag'])
                mname = get_attr(m, _DW_AT_NAME)
                if moff is None or not isinstance(mname, str) or not mname:
                    continue
                full_name = f'{prefix}.{mname}' if prefix else mname
                bir.field_names.setdefault((gkey, base_off + moff), full_name)
                mt = unwrap_type(m.get(_DW_AT_TYPE))
                if mt is not None:
                    if mt['tag'] in (_DW_TAG_STRUCT, _DW_TAG_UNION, _DW_TAG_CLASS):
                        populate_struct(gkey, mt, base_off + moff, full_name, depth + 1)
                    elif mt['tag'] == _DW_TAG_POINTER and depth == 0:
                        pt = unwrap_type(mt.get(_DW_AT_TYPE))
                        if pt is not None and pt['tag'] in (_DW_TAG_STRUCT, _DW_TAG_UNION, _DW_TAG_CLASS):
                            populate_struct(f'*{gkey}+0x{base_off + moff:x}', pt, 0, '', 1)

        for here in vars_top:
            d = dies[here]
            if d.get(_DW_AT_DECL):
                continue
            name = get_attr(d, _DW_AT_NAME)
            linkage = get_attr(d, _DW_AT_LINKAGE)
            gkey = linkage if isinstance(linkage, str) and linkage else name if isinstance(name, str) and name else ''
            if not gkey:
                continue
            td = unwrap_type(d.get(_DW_AT_TYPE))
            if td is None:
                continue
            if td['tag'] in (_DW_TAG_STRUCT, _DW_TAG_UNION, _DW_TAG_CLASS):
                populate_struct(gkey, td)
                if isinstance(name, str) and name and name != gkey:
                    populate_struct(name, td)
            elif td['tag'] == _DW_TAG_POINTER:
                pt = unwrap_type(td.get(_DW_AT_TYPE))
                if pt is not None and pt['tag'] in (_DW_TAG_STRUCT, _DW_TAG_UNION, _DW_TAG_CLASS):
                    populate_struct(f'*{gkey}+0x0', pt, 0, '', 1)
                    if isinstance(name, str) and name and name != gkey:
                        populate_struct(f'*{name}+0x0', pt, 0, '', 1)
    except Exception:
        return


def _attach_field_names(f, bir):
    if not bir.field_names:
        return
    gkey = f.get('glob', '')
    f1 = bir.field_names.get((gkey, f.get('off1')))
    f2 = bir.field_names.get((gkey, f.get('off2')))
    if f1:
        f['field1'] = f1
    if f2:
        f['field2'] = f2


def _base_glob(gkey):
    if gkey.startswith('*'):
        inner = gkey[1:]
        plus = inner.rfind('+0x')
        return inner[:plus] if plus != -1 else inner
    return gkey


def _read_uleb128(buf, pos, end):
    val = 0
    shift = 0
    while pos < end:
        b = buf[pos]
        pos += 1
        val |= (b & 0x7f) << shift
        if not (b & 0x80):
            return val, pos
        shift += 7
    return val, pos


def _read_enc_ptr(buf, pos, base_va, enc):
    if enc == 0xff or enc == 0:
        if enc == 0:
            val, = struct.unpack_from('<Q', buf, pos)
            return val, pos + 8
        return None, pos
    fmt = enc & 0x0f
    rel = enc & 0x70
    if fmt in (0x00, 0x04):
        raw, = struct.unpack_from('<Q', buf, pos)
        size = 8
    elif fmt == 0x0c:
        raw, = struct.unpack_from('<q', buf, pos)
        size = 8
    elif fmt == 0x03:
        raw, = struct.unpack_from('<I', buf, pos)
        size = 4
    elif fmt == 0x0b:
        raw, = struct.unpack_from('<i', buf, pos)
        size = 4
    else:
        return None, pos
    if rel == 0x10:
        val = (base_va + raw) & ((1 << 64) - 1)
    elif rel == 0x00:
        val = raw & ((1 << 64) - 1)
    else:
        return None, pos + size
    return val, pos + size


def _extract_eh_frame_funcs(elf):
    eh_idx = next((i for i, s in enumerate(elf.sec) if elf.sec_names.get(i) == '.eh_frame'), None)
    if eh_idx is None:
        return []
    eh_va, eh_off, eh_size = elf.sec[eh_idx][3], elf.sec[eh_idx][4], elf.sec[eh_idx][5]
    if eh_size <= 0 or eh_off + eh_size > len(elf.b):
        return []
    buf = elf.b[eh_off:eh_off + eh_size]
    exec_secs = [(i, s[3], s[3] + s[5]) for i, s in enumerate(elf.sec) if s[1] == 1 and (s[2] & 4)]
    cies = {}
    out = []
    pos = 0
    while pos + 4 <= eh_size:
        rec_start = pos
        length, = struct.unpack_from('<I', buf, pos)
        pos += 4
        if length == 0:
            break
        if length == 0xffffffff:
            if pos + 8 > eh_size:
                break
            length, = struct.unpack_from('<Q', buf, pos)
            pos += 8
        rec_end = pos + length
        if rec_end > eh_size or pos + 4 > rec_end:
            break
        cie_ptr_off = pos
        cie_id, = struct.unpack_from('<I', buf, pos)
        pos += 4
        if cie_id == 0:
            # CIE entry: skip version(1)
            if pos + 1 > rec_end:
                pos = rec_end
                continue
            pos += 1
            aug_end = buf.find(b'\0', pos, rec_end)
            if aug_end == -1:
                pos = rec_end
                continue
            aug = buf[pos:aug_end].decode('ascii', 'ignore')
            pos = aug_end + 1
            _, pos = _read_uleb128(buf, pos, rec_end)  # code_align
            _, pos = _read_uleb128(buf, pos, rec_end)  # data_align (sleb skipped cleanly)
            _, pos = _read_uleb128(buf, pos, rec_end)  # ret_reg
            fde_enc = 0x00
            if aug.startswith('z'):
                aug_len, pos = _read_uleb128(buf, pos, rec_end)
                aend = min(pos + aug_len, rec_end)
                for ch in aug[1:]:
                    if pos >= aend:
                        break
                    if ch == 'L':
                        pos += 1
                    elif ch == 'P':
                        penc = buf[pos]
                        pos += 1
                        _, pos = _read_enc_ptr(buf, pos, eh_va + pos, penc)
                    elif ch == 'R':
                        fde_enc = buf[pos]
                        pos += 1
            cies[rec_start] = fde_enc
        else:
            cie_off = cie_ptr_off - cie_id
            fde_enc = cies.get(cie_off, 0x00)
            pc_begin, pos2 = _read_enc_ptr(buf, pos, eh_va + pos, fde_enc)
            if pc_begin is not None and pos2 < rec_end:
                fmt = fde_enc & 0x0f
                if fmt in (0x03, 0x0b) and pos2 + 4 <= rec_end:
                    pc_range, = struct.unpack_from('<I', buf, pos2)
                elif fmt in (0x00, 0x04, 0x0c) and pos2 + 8 <= rec_end:
                    pc_range, = struct.unpack_from('<Q', buf, pos2)
                else:
                    pc_range = 0
                if pc_range >= 4:
                    sec_idx = next((i for i, lo, hi in exec_secs if lo <= pc_begin < hi), None)
                    if sec_idx is not None:
                        out.append((sec_idx, pc_begin, pc_range))
        pos = rec_end
    return out


def _extract_rela_dyn(elf):
    got_rel = {}
    for s in elf.sec:
        if s[1] == 4:
            for o in range(s[4], s[4] + s[5], s[9] or 24):
                if o + 24 > len(elf.b):
                    break
                off, info, add = struct.unpack_from('<QQq', elf.b, o)
                rkind = info & 0xffffffff
                if rkind == 1027 and add > 0:
                    got_rel[off] = add
    return got_rel


def _build_data_syms(elf):
    syms = []
    for name, kind, sec, val, size in elf.syms:
        if 0 < sec < 0xff00 and kind != 2 and name and not name.startswith('.') and size > 0:
            if not (elf.sec[sec][2] & 4):
                syms.append((val, val + size, name, size, not elf.is_writable_sec(sec)))
    syms.sort()
    starts = [x[0] for x in syms]
    return starts, syms


def _va_to_glob(elf, got_rel, data_starts, data_syms, target_va, depth=0):
    if depth > 2:
        return None
    if target_va in elf.got:
        return elf.got[target_va], 0, 0, False, True
    if target_va in got_rel:
        inner = _va_to_glob(elf, got_rel, data_starts, data_syms, got_rel[target_va], depth + 1)
        if inner is not None:
            return inner[0], inner[1], inner[2], inner[3], True
    sec = elf.sec_by_va(target_va)
    if sec is None or (elf.sec[sec][2] & 4):
        return None
    s = elf.sec[sec]
    is_ro = not elf.is_writable_sec(sec)
    if data_starts:
        pos = bisect.bisect_right(data_starts, target_va) - 1
        if 0 <= pos < len(data_syms):
            lo, hi, name, size, sro = data_syms[pos]
            if lo <= target_va < hi:
                return name, target_va - lo, size, sro, False
    sname = elf.sec_names.get(sec, f'sec{sec}')
    return f'{sname}+0x{target_va - s[3]:x}', 0, 0, is_ro, False


def _resolve_linked_globs(elf, got_rel, data_starts, data_syms, fn, bir):
    n = len(fn.words)
    if n == 0:
        return
    targets = set()
    for i, w in enumerate(fn.words):
        t = _branch_target(i, w, n)
        if t is not None:
            targets.add(t)
    pages = {}
    for idx, w in enumerate(fn.words):
        if idx in targets:
            pages.clear()
        pc_va = fn.base_va + 4 * idx
        d = LIFT.decode_adrp(w, pc_va)
        if d is not None:
            rd, page_va = d
            if rd < 31:
                pages[rd] = (idx, page_va)
            else:
                pages.pop(rd, None)
            continue
        d = LIFT.decode_adr(w, pc_va)
        if d is not None:
            rd, target_va = d
            pages.pop(rd, None)
            res = _va_to_glob(elf, got_rel, data_starts, data_syms, target_va)
            if res is not None:
                gkey, goff, gsz, is_ro, is_got = res
                fn.rel_globs[idx] = ('got' if is_got else 'adr', gkey, goff)
                if gsz:
                    bir.global_sizes[gkey] = max(bir.global_sizes.get(gkey, 0), gsz)
                if is_ro:
                    bir.global_ro.add(gkey)
                    fn.static_ro.add(gkey)
            continue
        d = LIFT.decode_addlo(w)
        if d is not None:
            rd, rn, off = d
            if rn in pages:
                _, page_va = pages[rn]
                target_va = page_va + off
                res = _va_to_glob(elf, got_rel, data_starts, data_syms, target_va)
                if res is not None:
                    gkey, goff, gsz, is_ro, is_got = res
                    fn.rel_globs[idx] = ('got' if is_got else 'addlo', gkey, goff)
                    if gsz:
                        bir.global_sizes[gkey] = max(bir.global_sizes.get(gkey, 0), gsz)
                    if is_ro:
                        bir.global_ro.add(gkey)
                        fn.static_ro.add(gkey)
            pages.pop(rd, None)
            continue
        d = LIFT.decode_memlo(w)
        if d is not None:
            mkind, _, _, rt, rn, off, is_load, is_gpr = d
            if rn in pages:
                _, page_va = pages[rn]
                target_va = page_va + off
                res = _va_to_glob(elf, got_rel, data_starts, data_syms, target_va)
                if res is not None:
                    gkey, goff, gsz, is_ro, is_got = res
                    tag = 'got' if (is_got and is_load and is_gpr) else 'memlo'
                    fn.rel_globs[idx] = (tag, gkey, goff)
                    if gsz:
                        bir.global_sizes[gkey] = max(bir.global_sizes.get(gkey, 0), gsz)
                    if is_ro:
                        bir.global_ro.add(gkey)
                        fn.static_ro.add(gkey)
            if is_load and is_gpr:
                pages.pop(rt, None)
            continue
        LIFT.invalidate_pages(pages, w)


def extract_binary(paths):
    bir = BinaryIR()
    base_counts = collections.Counter(os.path.basename(p) for p in paths)
    multi = len(paths) > 1
    for p_idx, path in enumerate(paths):
        obj = objects.Object(path)
        elf = obj.elf
        bname = os.path.basename(path)
        obj_tag = ''
        if multi and elf.kind == 1:
            obj_tag = bname if base_counts[bname] == 1 else f'{bname}#{p_idx}'
        _extract_dwarf_field_names(obj, bir)
        got_rel = _extract_rela_dyn(elf) if elf.kind != 1 else {}
        data_starts, data_syms = _build_data_syms(elf) if elf.kind != 1 else ([], [])
        va_to_name = {}
        all_defs = []
        for d in obj.defs:
            if not d.name or d.size < 4:
                continue
            all_defs.append((d.name, d.section, d.value, d.size))
            if elf.kind != 1:
                va_to_name[d.value] = d.name
        if elf.kind != 1:
            for sec_idx, fva, fsz in _extract_eh_frame_funcs(elf):
                if fva not in va_to_name:
                    fname = f'sub_{fva:x}'
                    va_to_name[fva] = fname
                    all_defs.append((fname, sec_idx, fva, fsz))
        for sec_idx, rels in elf.relocs.items():
            sname = elf.section(sec_idx)
            if sname.startswith(('.data', '.init_array', '.fini_array')):
                is_fini = sname.startswith('.fini_array')
                for _, (rkind, sym, add) in rels.items():
                    if rkind == ABS64 and 0 <= sym < len(elf.syms):
                        tname, tkind, tsec, tval, _ = elf.syms[sym]
                        if 0 < tsec < 0xff00:
                            local = obj.local_at(tsec, tval + add)
                            if local and local.name:
                                bir.table_hooks.add(local.name)
                                if is_fini:
                                    bir.fini_hooks.add(local.name)
                            elif tkind == objects.FUNC and tname:
                                bir.table_hooks.add(tname)
                                if is_fini:
                                    bir.fini_hooks.add(tname)
        if elf.kind != 1:
            for sec_idx, s in enumerate(elf.sec):
                sname = elf.section(sec_idx)
                if s[1] == 1 and sname.startswith(('.data', '.data.rel.ro', '.fini_array')) and s[5] >= 8:
                    is_fini = sname.startswith('.fini_array')
                    raw = elf.data(sec_idx, s[3], s[5] - (s[5] % 8))
                    for off in range(0, len(raw), 8):
                        va, = struct.unpack_from('<Q', raw, off)
                        name = va_to_name.get(va)
                        if name:
                            bir.table_hooks.add(name)
                            if is_fini:
                                bir.fini_hooks.add(name)
            for off, add in got_rel.items():
                sec = elf.sec_by_va(off)
                sname = elf.sec_names.get(sec, '') if sec is not None else ''
                if sname.startswith(('.data', '.init_array', '.fini_array')):
                    name = va_to_name.get(add)
                    if name:
                        bir.table_hooks.add(name)
                        if sname.startswith('.fini_array'):
                            bir.fini_hooks.add(name)
        for fname, fsec, fval, fsize in all_defs:
            raw = elf.data(fsec, fval, fsize - (fsize % 4))
            words = [w for (w,) in struct.iter_unpack('<I', raw)]
            rel = elf.relocs.get(fsec, {})
            fn = FuncIR(name=fname, path=path, base_va=fval, words=words)
            for idx, w in enumerate(words):
                va = fval + 4 * idx
                r = rel.get(va)
                op = w >> 26
                if r is not None:
                    rkind, sym, add = r
                    sname, _, ssec, sval, _ = elf.syms[sym]
                    if rkind in (CALL26, JUMP26):
                        if 0 < ssec < 0xff00:
                            target = obj.local_at(ssec, sval + add)
                            cname = target.name if target else sname
                        else:
                            cname = sname
                        if cname:
                            if op == 0b100101:
                                fn.calls[idx] = cname
                            else:
                                fn.tail_calls[idx] = cname
                        continue
                    if rkind in (TLS_HI12, TLS_LO12):
                        gkey, goff, gsz, _ = _canon_glob(elf, sym, add, obj_tag=obj_tag)
                        fn.tls_refs[idx] = (gkey, goff)
                        bir.global_tls.add(gkey)
                        if gsz:
                            bir.global_sizes[gkey] = max(bir.global_sizes.get(gkey, 0), gsz)
                        continue
                    if rkind in (ADR_PREL_PG_HI21, ADR_PREL_PG_HI21_NC, ADR_PREL_LO21, ADD_ABS_LO12_NC, GOT_PAGE, GOT_LO12) or rkind in LDST_LO12:
                        gkey, goff, gsz, is_ro = _canon_glob(elf, sym, add, obj_tag=obj_tag)
                        kind_tag = 'got' if rkind in (GOT_PAGE, GOT_LO12) else 'page' if rkind in (ADR_PREL_PG_HI21, ADR_PREL_PG_HI21_NC) else 'adr' if rkind == ADR_PREL_LO21 else 'addlo' if rkind == ADD_ABS_LO12_NC else 'memlo'
                        fn.rel_globs[idx] = (kind_tag, gkey, goff)
                        if gsz:
                            bir.global_sizes[gkey] = max(bir.global_sizes.get(gkey, 0), gsz)
                        if is_ro:
                            bir.global_ro.add(gkey)
                            fn.static_ro.add(gkey)
                        continue
                if op in (0b100101, 0b000101):
                    to = va + 4 * _sext(w & 0x3ffffff, 26)
                    if op == 0b000101 and fval <= to < fval + fsize:
                        continue
                    cname = va_to_name.get(to) if elf.kind != 1 else None
                    if not cname:
                        target = obj.local_at(fsec, to)
                        cname = target.name if target else (elf.plt.get(to) if elf.kind != 1 else None)
                    if cname:
                        if op == 0b100101:
                            fn.calls[idx] = cname
                        else:
                            fn.tail_calls[idx] = cname
            if elf.kind != 1:
                _resolve_linked_globs(elf, got_rel, data_starts, data_syms, fn, bir)
            bir.funcs[fname] = fn
    return bir


def _is_branch(w):
    op = w >> 26
    if op == 0b000101:
        return True
    if (w & 0xff000010) == 0x54000000:
        return True
    if (w & 0x7e000000) == 0x34000000:
        return True
    if (w & 0x7e000000) == 0x36000000:
        return True
    if (w & 0xfffffc1f) == 0xd65f0000:
        return True
    return False


def _branch_target(idx, w, n):
    op = w >> 26
    if op == 0b000101:
        t = idx + _sext(w & 0x3ffffff, 26)
        return t if 0 <= t < n else None
    if (w & 0xff000010) == 0x54000000:
        t = idx + _sext((w >> 5) & 0x7ffff, 19)
        return t if 0 <= t < n else None
    if (w & 0x7e000000) == 0x34000000:
        t = idx + _sext((w >> 5) & 0x7ffff, 19)
        return t if 0 <= t < n else None
    if (w & 0x7e000000) == 0x36000000:
        t = idx + _sext((w >> 5) & 0x3fff, 14)
        return t if 0 <= t < n else None
    return None


def _is_ret(w):
    return (w & 0xfffffc1f) == 0xd65f0000


def _build_cfg(fn):
    n = len(fn.words)
    if n == 0:
        return {}, {}
    succ = {i: [] for i in range(n)}
    for i, w in enumerate(fn.words):
        if _is_ret(w) or i in fn.tail_calls:
            continue
        op = w >> 26
        if op == 0b000101:
            t = _branch_target(i, w, n)
            if t is not None:
                succ[i].append(t)
            continue
        if (w & 0xff000010) == 0x54000000 or (w & 0x7e000000) in (0x34000000, 0x36000000):
            t = _branch_target(i, w, n)
            if t is not None:
                succ[i].append(t)
            if i + 1 < n:
                succ[i].append(i + 1)
            continue
        if i + 1 < n:
            succ[i].append(i + 1)
    pred = {i: [] for i in range(n)}
    for i, ts in succ.items():
        for t in ts:
            pred[t].append(i)
    return succ, pred


def _can_reach_ret(fn, always_bail):
    succ, _ = _build_cfg(fn)
    n = len(fn.words)
    if n == 0:
        return True
    seen = set()
    stack = [0]
    while stack:
        i = stack.pop()
        if i in seen:
            continue
        seen.add(i)
        callee = fn.calls.get(i) or fn.tail_calls.get(i)
        if callee in always_bail or callee in PROCESS_EXIT:
            continue
        if _is_ret(fn.words[i]) or i in fn.tail_calls:
            return True
        for nxt in succ[i]:
            if nxt not in seen:
                stack.append(nxt)
    return False


def propagate_bailouts(bir, g=None):
    seeds_may = set(BAILOUT_PRIMS)
    if g is not None:
        seeds_may |= set(g.may_bailout)
    seeds_always = set(BAILOUT_PRIMS)
    callers = collections.defaultdict(set)
    for name, fn in bir.funcs.items():
        for callee in fn.direct_callees:
            if callee not in PROCESS_EXIT:
                callers[callee].add(name)

    may = {s: (0, [s]) for s in seeds_may if s not in PROCESS_EXIT}
    q = collections.deque(sorted(may.keys()))
    while q:
        cur = q.popleft()
        cur_d, cur_chain = may[cur]
        for caller in sorted(callers.get(cur, ())):
            if caller in PROCESS_EXIT or caller in may:
                continue
            may[caller] = (cur_d + 1, [caller] + cur_chain)
            q.append(caller)

    always = set(seeds_always)
    changed = True
    while changed:
        changed = False
        for name, fn in bir.funcs.items():
            if name in always or name in PROCESS_EXIT:
                continue
            if not _can_reach_ret(fn, always) and any(c in always for c in fn.direct_callees):
                always.add(name)
                changed = True

    return {'may': may, 'always': always}


def _setjmp_catch_blocks(fn):
    succ, _ = _build_cfg(fn)
    catches = set()
    for i, callee in fn.calls.items():
        if callee not in SETJMP_PRIMS:
            continue
        for j in range(i + 1, min(i + 5, len(fn.words))):
            w = fn.words[j]
            if (w & 0x7f000000) == 0x35000000 and (w & 31) == 0:
                t = _branch_target(j, w, len(fn.words))
                if t is not None:
                    catches.add(t)
                break
            if (w & 0x7f000000) == 0x34000000 and (w & 31) == 0:
                if j + 1 < len(fn.words):
                    catches.add(j + 1)
                break
            if (w & 0xff000010) == 0x54000000:
                cond = w & 0xf
                t = _branch_target(j, w, len(fn.words))
                if cond == 1 and t is not None:
                    catches.add(t)
                    break
                if cond == 0 and j + 1 < len(fn.words):
                    catches.add(j + 1)
                    break
    return catches


def _reachable_from(fn, starts):
    succ, _ = _build_cfg(fn)
    seen = set()
    stack = list(starts)
    while stack:
        i = stack.pop()
        if i in seen:
            continue
        seen.add(i)
        for nxt in succ.get(i, ()):
            if nxt not in seen:
                stack.append(nxt)
    return seen


def _decode_adrp_va(fn, idx, w):
    page = ((fn.base_va + 4 * idx) & ~0xfff) + (_sext((((w >> 5) & 0x7ffff) << 2) | ((w >> 29) & 3), 21) << 12)
    return page


def _resolve_va_glob(bir, va):
    for name, fn in bir.funcs.items():
        if fn.base_va <= va < fn.base_va + 4 * len(fn.words):
            return None
    return None


def _decode_mem_op(w):
    if (w & 0x3b000000) == 0x39000000:
        size = (w >> 30) & 3
        is_v = (w >> 26) & 1
        if is_v:
            return None
        opc = (w >> 22) & 3
        rn = (w >> 5) & 31
        rt = w & 31
        imm12 = ((w >> 10) & 0xfff) << size
        if opc == 0:
            return ('str', 1 << size, rt, rn, imm12)
        if opc == 1:
            return ('ldr', 1 << size, rt, rn, imm12)
        if opc in (2, 3):
            return ('ldr', 1 << size, rt, rn, imm12)
    if (w & 0x3e000000) == 0x28000000 and ((w >> 23) & 3) in (1, 2, 3):
        opc = (w >> 30) & 3
        is_l = (w >> 22) & 1
        size = 8 if opc >= 2 else 4
        imm7 = _sext((w >> 15) & 0x7f, 7) * size
        rn = (w >> 5) & 31
        rt = w & 31
        rt2 = (w >> 10) & 31
        mode = (w >> 23) & 3
        if mode == 2:
            return ('ldp' if is_l else 'stp', size, (rt, rt2), rn, imm7)
        if mode == 3:
            return ('ldp_pre' if is_l else 'stp_pre', size, (rt, rt2), rn, imm7)
        if mode == 1:
            return ('ldp_post' if is_l else 'stp_post', size, (rt, rt2), rn, imm7)
    if (w & 0x3b200c00) in (0x38000c00, 0x38000400):
        size = (w >> 30) & 3
        opc = (w >> 22) & 3
        rn = (w >> 5) & 31
        rt = w & 31
        imm9 = _sext((w >> 12) & 0x1ff, 9)
        pre = ((w >> 10) & 3) == 3
        if opc == 0:
            return ('str_wb' if pre else 'str_post', 1 << size, rt, rn, imm9)
        if opc >= 1:
            return ('ldr_wb' if pre else 'ldr_post', 1 << size, rt, rn, imm9)
    return None


def _is_cmp_zero(w):
    if (w & 0x7f80001f) == 0x7100001f:
        return (w >> 5) & 31, ((w >> 10) & 0xfff) == 0
    return None, False


def _step_regs(fn, idx, w, regs, stack, bir, alloc_info):
    events = []
    if idx in fn.rel_globs:
        kind, gkey, goff = fn.rel_globs[idx]
        if kind == 'page':
            rd = w & 31
            val = PERSIST if gkey in bir.global_ro else Val('glob_addr', glob=gkey, off=goff)
            regs[rd] = val
            return events
        if kind == 'adr':
            rd = w & 31
            val = PERSIST if gkey in bir.global_ro else Val('glob_addr', glob=gkey, off=goff)
            regs[rd] = val
            return events
        if kind == 'addlo':
            rd = w & 31
            val = PERSIST if gkey in bir.global_ro else Val('glob_addr', glob=gkey, off=goff)
            regs[rd] = val
            return events
        if kind == 'got':
            rd = w & 31
            regs[rd] = PERSIST if gkey in bir.global_ro else Val('glob_addr', glob=gkey, off=goff)
            return events
        if kind == 'memlo':
            m = _decode_mem_op(w)
            if m:
                op, size, rt, rn, _ = m
                if op == 'str':
                    val = NULL if rt == 31 else regs.get(rt, TOP)
                    if gkey not in bir.global_ro:
                        events.append(('gstore', gkey, goff, size, val))
                elif op == 'ldr':
                    if rt < 31:
                        regs[rt] = PERSIST if gkey in bir.global_ro else Val('glob_val', glob=gkey, off=goff)
                        events.append(('gload', gkey, goff, size, rt))
            return events

    if idx in fn.tls_refs:
        gkey, goff = fn.tls_refs[idx]
        rd = w & 31
        regs[rd] = Val('glob_addr', glob=gkey, off=goff)
        return events

    if (w & 0x7f800000) == 0x52800000:
        rd = w & 31
        imm16 = (w >> 5) & 0xffff
        hw = (w >> 21) & 3
        val = imm16 << (hw * 16)
        if rd < 31:
            regs[rd] = NULL if val == 0 else Val('const', const=val)
        return events

    if (w & 0x7f800000) == 0x72800000:
        rd = w & 31
        imm16 = (w >> 5) & 0xffff
        hw = (w >> 21) & 3
        prev = regs.get(rd, TOP)
        if prev.kind in ('const', 'null'):
            base = 0 if prev.kind == 'null' else prev.const
            mask = ~(0xffff << (hw * 16)) & ((1 << 64) - 1)
            val = (base & mask) | (imm16 << (hw * 16))
            regs[rd] = NULL if val == 0 else Val('const', const=val)
        elif rd < 31:
            regs[rd] = TOP
        return events

    if (w & 0x7fe0ffe0) == 0x2a0003e0:
        rd = w & 31
        rm = (w >> 16) & 31
        if rd < 31:
            regs[rd] = NULL if rm == 31 else regs.get(rm, TOP)
        return events

    if (w & 0x7f800000) == 0x11000000:
        rd = w & 31
        rn = (w >> 5) & 31
        imm12 = (w >> 10) & 0xfff
        sh = (w >> 22) & 1
        delta = imm12 << (12 if sh else 0)
        if rd < 31 and rn < 31:
            regs[rd] = regs.get(rn, TOP).with_off(delta)
        elif rd < 31:
            regs[rd] = TOP
        return events

    if (w & 0x7f800000) == 0x51000000:
        rd = w & 31
        rn = (w >> 5) & 31
        imm12 = (w >> 10) & 0xfff
        sh = (w >> 22) & 1
        delta = imm12 << (12 if sh else 0)
        if rd < 31 and rn < 31:
            regs[rd] = regs.get(rn, TOP).with_off(-delta)
        elif rd < 31:
            regs[rd] = TOP
        return events

    if (w & 0x7f800000) in (0x12000000, 0x32000000):
        sf = (w >> 31) & 1
        is_or = ((w >> 29) & 1) == 1
        n = (w >> 22) & 1
        immr = (w >> 16) & 0x3f
        imms = (w >> 10) & 0x3f
        rn = (w >> 5) & 31
        rd = w & 31
        mask = _decode_bitmask(n, imms, immr, sf)
        base = NULL if rn == 31 else regs.get(rn, TOP)
        if rd < 31:
            if mask is not None and base.kind in ('req', 'cond_req', 'persist', 'glob_addr'):
                keep = (mask & ~0xf) == (~0xf & ((1 << (64 if sf else 32)) - 1)) if not is_or else (mask & ~0xf) == 0
                regs[rd] = base if keep else TOP
            elif mask is not None and base.kind in ('const', 'null'):
                bv = 0 if base.kind == 'null' else base.const
                nv = (bv | mask) if is_or else (bv & mask)
                regs[rd] = NULL if nv == 0 else Val('const', const=nv)
            else:
                regs[rd] = TOP
        return events

    if (w & 0x9f000000) == 0x90000000:
        rd = w & 31
        regs[rd] = TOP
        return events

    m = _decode_mem_op(w)
    if m:
        op, size, rt, rn, off = m
        base = regs.get(rn, TOP) if rn < 31 else Val('sp', off=0)
        if op in ('str', 'str_wb', 'str_post'):
            val = NULL if rt == 31 else regs.get(rt, TOP)
            if rn == 31 or rn == 29:
                stack[(rn, off)] = val
            elif base.kind == 'glob_addr':
                events.append(('gstore', base.glob, base.off + off, size, val))
            elif base.kind == 'glob_val':
                events.append(('gstore', f'*{base.glob}+0x{base.off:x}', off, size, val))
            elif base.kind == 'glob_deref_val':
                events.append(('gderef', base.glob, base.off, size))
            elif base.kind == 'arg':
                events.append(('astore', base.arg, base.off + off, size, val))
            elif base.kind in ('req', 'persist') and base.uninit:
                events.append(('ainit', base.site, off, size))
        elif op in ('ldr', 'ldr_wb', 'ldr_post'):
            if rt < 31:
                if rn == 31 or rn == 29:
                    regs[rt] = stack.get((rn, off), TOP)
                elif base.kind == 'glob_addr':
                    regs[rt] = Val('glob_val', glob=base.glob, off=base.off + off)
                    events.append(('gload', base.glob, base.off + off, size, rt))
                elif base.kind == 'glob_val':
                    deref_glob = f'*{base.glob}+0x{base.off:x}'
                    events.append(('gderef', base.glob, base.off, size))
                    events.append(('gload', deref_glob, off, size, rt))
                    regs[rt] = Val('glob_deref_val', glob=deref_glob, off=off)
                elif base.kind == 'glob_deref_val':
                    events.append(('gderef', base.glob, base.off, size))
                    regs[rt] = TOP
                elif base.kind == 'arg':
                    events.append(('aderef', base.arg, off, size))
                    regs[rt] = TOP
                else:
                    regs[rt] = TOP
        elif op in ('stp', 'stp_pre', 'stp_post'):
            r1, r2 = rt
            v1 = NULL if r1 == 31 else regs.get(r1, TOP)
            v2 = NULL if r2 == 31 else regs.get(r2, TOP)
            if rn == 31 or rn == 29:
                stack[(rn, off)] = v1
                stack[(rn, off + size)] = v2
            elif base.kind == 'glob_addr':
                events.append(('gstore', base.glob, base.off + off, size, v1))
                events.append(('gstore', base.glob, base.off + off + size, size, v2))
            elif base.kind == 'glob_val':
                deref_glob = f'*{base.glob}+0x{base.off:x}'
                events.append(('gstore', deref_glob, off, size, v1))
                events.append(('gstore', deref_glob, off + size, size, v2))
            elif base.kind == 'glob_deref_val':
                events.append(('gderef', base.glob, base.off, size))
            elif base.kind == 'arg':
                events.append(('astore', base.arg, base.off + off, size, v1))
                events.append(('astore', base.arg, base.off + off + size, size, v2))
        elif op in ('ldp', 'ldp_pre', 'ldp_post'):
            r1, r2 = rt
            if rn == 31 or rn == 29:
                if r1 < 31:
                    regs[r1] = stack.get((rn, off), TOP)
                if r2 < 31:
                    regs[r2] = stack.get((rn, off + size), TOP)
            else:
                if base.kind == 'glob_addr':
                    if r1 < 31:
                        regs[r1] = Val('glob_val', glob=base.glob, off=base.off + off)
                        events.append(('gload', base.glob, base.off + off, size, r1))
                    if r2 < 31:
                        regs[r2] = Val('glob_val', glob=base.glob, off=base.off + off + size)
                        events.append(('gload', base.glob, base.off + off + size, size, r2))
                elif base.kind == 'glob_val':
                    deref_glob = f'*{base.glob}+0x{base.off:x}'
                    events.append(('gderef', base.glob, base.off, size))
                    if r1 < 31:
                        regs[r1] = Val('glob_deref_val', glob=deref_glob, off=off)
                        events.append(('gload', deref_glob, off, size, r1))
                    if r2 < 31:
                        regs[r2] = Val('glob_deref_val', glob=deref_glob, off=off + size)
                        events.append(('gload', deref_glob, off + size, size, r2))
                elif base.kind == 'glob_deref_val':
                    events.append(('gderef', base.glob, base.off, size))
                    if r1 < 31:
                        regs[r1] = TOP
                    if r2 < 31:
                        regs[r2] = TOP
                else:
                    if r1 < 31:
                        regs[r1] = TOP
                    if r2 < 31:
                        regs[r2] = TOP
        return events

    callee = fn.calls.get(idx)
    if callee is not None:
        events.append(('call', callee, dict(regs)))
        ret_val = TOP
        if callee in alloc_info['req_allocs']:
            arena = alloc_info['req_allocs'][callee]
            ret_val = Val('req', arena=arena, site=idx, uninit=callee not in ZEROING_ALLOCS)
        elif callee in alloc_info['cond_req']:
            arena, arg_k = alloc_info['cond_req'][callee]
            flag = regs.get(arg_k, TOP)
            if flag.kind == 'null':
                ret_val = Val('req', arena=arena, site=idx, uninit=True)
            elif flag.kind == 'const' and flag.const != 0:
                ret_val = PERSIST
            elif flag.kind == 'arg':
                ret_val = Val('cond_req', arena=arena, arg=flag.arg, site=idx, uninit=True)
            else:
                ret_val = Val('req', arena=arena, site=idx, uninit=True)
        elif callee in alloc_info['persist_allocs']:
            ret_val = PERSIST
        for r in range(19):
            regs[r] = TOP
        regs[0] = ret_val
        regs[30] = TOP
        return events

    if (w & 0x1f000000) == 0x0b000000 or (w & 0x1f000000) == 0x0a000000 or (w & 0x1f000000) == 0x1b000000:
        rd = w & 31
        if rd < 31:
            regs[rd] = TOP
    return events


def _entry_regs():
    regs = {i: Val('arg', arg=i) for i in range(8)}
    for i in range(8, 31):
        regs[i] = TOP
    return regs


def _join_regs(a, b):
    out = {}
    for r in set(a.keys()) | set(b.keys()):
        va = a.get(r, BOT)
        vb = b.get(r, BOT)
        out[r] = _join_val(va, vb)
    return out


def _dataflow(fn, bir, alloc_info):
    n = len(fn.words)
    if n == 0:
        return {}, {}
    succ, _ = _build_cfg(fn)
    in_regs = {0: _entry_regs()}
    in_stack = {0: {}}
    out_events = {}
    work = collections.deque([0])
    visits = collections.Counter()
    while work:
        i = work.popleft()
        visits[i] += 1
        if visits[i] > 8:
            continue
        regs = dict(in_regs[i])
        stack = dict(in_stack[i])
        w = fn.words[i]
        evs = _step_regs(fn, i, w, regs, stack, bir, alloc_info)
        out_events[i] = evs
        for nxt in succ[i]:
            edge_regs = regs
            if (w & 0x7e000000) == 0x34000000:
                rt = w & 31
                rv = regs.get(rt, TOP)
                if rt < 31:
                    is_nz = (w >> 24) & 1
                    t = _branch_target(i, w, n)
                    is_nonzero_edge = (nxt == t) if is_nz else (nxt != t)
                    if rv.kind == 'arg' and rv.off == 0:
                        refined = Val('const', const=1) if is_nonzero_edge else NULL
                        edge_regs = dict(regs)
                        for rk, rval in regs.items():
                            if rval.kind == 'arg' and rval.arg == rv.arg and rval.off == 0:
                                edge_regs[rk] = refined
                    elif not is_nonzero_edge and rv.kind in ('persist', 'req', 'cond_req'):
                        # Refine only the zero branch so non-zero preserves allocator provenance.
                        edge_regs = dict(regs)
                        edge_regs[rt] = NULL
            if nxt not in in_regs:
                in_regs[nxt] = dict(edge_regs)
                in_stack[nxt] = dict(stack)
                work.append(nxt)
            else:
                joined = _join_regs(in_regs[nxt], edge_regs)
                jstack = dict(in_stack[nxt])
                for k, v in stack.items():
                    jstack[k] = _join_val(jstack.get(k, BOT), v)
                if joined != in_regs[nxt] or jstack != in_stack[nxt]:
                    in_regs[nxt] = joined
                    in_stack[nxt] = jstack
                    work.append(nxt)
    return in_regs, out_events


def propagate_allocators(bir, g=None):
    req_allocs = dict(REQ_ALLOCS)
    cond_req = dict(COND_REQ_ALLOCS)
    persist_allocs = set(PERSIST_ALLOCS)
    nullable_allocs = set(NULLABLE_ALLOCS)
    free_funcs = set(FREE_FUNCS)
    reset_funcs = dict(RESET_FUNCS)
    if g is not None:
        req_allocs.update(g.arena_alloc)
        reset_funcs.update(g.arena_reset)

    stores_arg = collections.defaultdict(set)
    derefs_arg = collections.defaultdict(set)
    clears_arg = collections.defaultdict(set)
    info = {
        'req_allocs': req_allocs,
        'cond_req': cond_req,
        'persist_allocs': persist_allocs,
        'nullable_allocs': nullable_allocs,
        'free_funcs': free_funcs,
        'reset_funcs': reset_funcs,
        'stores_arg': stores_arg,
        'derefs_arg': derefs_arg,
        'clears_arg': clears_arg,
    }

    for _ in range(3):
        changed = False
        for name, fn in bir.funcs.items():
            in_regs, out_events = _dataflow(fn, bir, info)
            saw_null_ret = False
            saw_alloc_ret = False
            for i, w in enumerate(fn.words):
                if _is_ret(w) and i in in_regs:
                    r0 = in_regs[i].get(0, TOP)
                    if r0.is_zero():
                        saw_null_ret = True
                    elif r0.kind == 'persist':
                        saw_alloc_ret = True
                    if r0.kind == 'req' and name not in req_allocs:
                        req_allocs[name] = r0.arena
                        changed = True
                    elif r0.kind == 'cond_req' and name not in req_allocs and name not in cond_req:
                        cond_req[name] = (r0.arena, r0.arg)
                        changed = True
                if i in fn.tail_calls and i in in_regs:
                    tc = fn.tail_calls[i]
                    if tc in nullable_allocs:
                        saw_null_ret = True
                        saw_alloc_ret = True
                    if tc in req_allocs and name not in req_allocs:
                        req_allocs[name] = req_allocs[tc]
                        changed = True
                    elif tc in cond_req and name not in req_allocs and name not in cond_req:
                        cond_req[name] = cond_req[tc]
                        changed = True
            if saw_null_ret and saw_alloc_ret and name not in nullable_allocs:
                nullable_allocs.add(name)
                changed = True
            for i, evs in out_events.items():
                for ev in evs:
                    if ev[0] == 'gstore':
                        _, gkey, goff, _, val = ev
                        if val.kind == 'arg':
                            key = (val.arg, gkey, goff)
                            if key not in stores_arg[name]:
                                stores_arg[name].add(key)
                                changed = True
                    elif ev[0] == 'astore':
                        _, arg_i, aoff, _, val = ev
                        if val.is_zero() or val.kind == 'persist':
                            ckey = (arg_i, aoff)
                            if ckey not in clears_arg[name]:
                                clears_arg[name].add(ckey)
                                changed = True
                    elif ev[0] == 'aderef':
                        _, arg_i, _, _ = ev
                        if arg_i not in derefs_arg[name]:
                            derefs_arg[name].add(arg_i)
                            changed = True
                    elif ev[0] == 'call':
                        _, callee, cregs = ev
                        for arg_i, gkey, goff in stores_arg.get(callee, ()):
                            if cregs.get(arg_i, TOP).kind == 'arg':
                                key = (cregs[arg_i].arg, gkey, goff)
                                if key not in stores_arg[name]:
                                    stores_arg[name].add(key)
                                    changed = True
                        for arg_i, aoff in clears_arg.get(callee, ()):
                            cval = cregs.get(arg_i, TOP)
                            if cval.kind == 'arg':
                                ckey = (cval.arg, cval.off + aoff)
                                if ckey not in clears_arg[name]:
                                    clears_arg[name].add(ckey)
                                    changed = True
                        for arg_i in derefs_arg.get(callee, ()):
                            if cregs.get(arg_i, TOP).kind == 'arg':
                                da = cregs[arg_i].arg
                                if da not in derefs_arg[name]:
                                    derefs_arg[name].add(da)
                                    changed = True
        if not changed:
            break
    return info


def _shutdown_reader_summary(fn, bir, alloc_info):
    in_regs, out_events = _dataflow(fn, bir, alloc_info)
    n = len(fn.words)
    reads = {}
    gates = {}
    active_gate = None
    reg_loaded_from = {}
    for i in range(n):
        w = fn.words[i]
        for ev in out_events.get(i, ()):
            if ev[0] == 'gload':
                _, gkey, goff, size, rt = ev
                reg_loaded_from[rt] = (gkey, goff)
                slot = reads.setdefault((gkey, goff), {'gated_by': set(), 'derefed': False, 'freed': False, 'null_checked': False})
                if active_gate is not None:
                    slot['gated_by'].add(active_gate)
            elif ev[0] == 'gderef':
                _, gkey, goff, _ = ev
                slot = reads.setdefault((gkey, goff), {'gated_by': set(), 'derefed': False, 'freed': False, 'null_checked': False})
                slot['derefed'] = True
                if active_gate is not None:
                    slot['gated_by'].add(active_gate)
            elif ev[0] == 'call':
                _, callee, cregs = ev
                if callee in alloc_info['free_funcs']:
                    v0 = cregs.get(0, TOP)
                    if v0.kind in ('glob_val', 'glob_deref_val'):
                        slot = reads.setdefault((v0.glob, v0.off), {'gated_by': set(), 'derefed': False, 'freed': False, 'null_checked': False})
                        slot['freed'] = True
                        if active_gate is not None:
                            slot['gated_by'].add(active_gate)
        if (w & 0x7f000000) == 0x34000000:
            rt = w & 31
            src = reg_loaded_from.get(rt)
            if src is not None:
                gates[i] = src
                reads[src]['null_checked'] = True
                active_gate = src
        elif (w & 0x7f000000) == 0x35000000:
            rt = w & 31
            src = reg_loaded_from.get(rt)
            if src is not None:
                gates[i] = src
                reads[src]['null_checked'] = True
        else:
            rn, is_z = _is_cmp_zero(w)
            if is_z and rn is not None and rn in reg_loaded_from:
                src = reg_loaded_from[rn]
                gates[i] = src
                reads[src]['null_checked'] = True
                active_gate = src
    return reads


def discover_shutdowns(bir, g=None, bailouts=None, alloc_info=None, max_depth=3):
    seeds = set(bir.fini_hooks)
    if g is not None:
        seeds |= set(g.shutdown)
    for name in bir.funcs:
        if SHUTDOWN_RX.search(name):
            seeds.add(name)
    for name in bir.table_hooks:
        if SHUTDOWN_RX.search(name):
            seeds.add(name)
    for name, fn in bir.funcs.items():
        catches = _setjmp_catch_blocks(fn)
        if catches:
            reach = _reachable_from(fn, catches)
            for i in reach:
                callee = fn.calls.get(i) or fn.tail_calls.get(i)
                if callee and callee in bir.funcs:
                    seeds.add(callee)
    shutdown_fns = set()
    q = collections.deque((s, 0) for s in sorted(seeds) if s in bir.funcs)
    while q:
        cur, depth = q.popleft()
        if cur in shutdown_fns:
            continue
        shutdown_fns.add(cur)
        if depth >= max_depth:
            continue
        fn = bir.funcs[cur]
        # Avoid walking from cleanup helpers through giant interpreter/dispatcher hubs.
        if depth > 0 and len(fn.words) > 600 and cur not in seeds:
            continue
        for callee in sorted(fn.direct_callees):
            if callee in bir.funcs and callee not in shutdown_fns:
                q.append((callee, depth + 1))
    readers = {}
    if alloc_info is not None:
        for name in sorted(shutdown_fns):
            readers[name] = _shutdown_reader_summary(bir.funcs[name], bir, alloc_info)
    return {'funcs': shutdown_fns, 'readers': readers}


def _null_branch_reaches_ret_without_clear(fn, succ, out_events, start, slot, alloc_info):
    seen = set()
    stack = [start]
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        cleared_here = False
        for ev in out_events.get(cur, ()):
            if ev[0] == 'gstore' and (ev[1], ev[2]) == slot and ev[4].is_zero():
                cleared_here = True
                break
            if ev[0] == 'call':
                _, cname, cregs = ev
                for arg_i, g2, o2 in alloc_info['stores_arg'].get(cname, ()):
                    if (g2, o2) == slot and cregs.get(arg_i, TOP).is_zero():
                        cleared_here = True
                        break
                if cleared_here:
                    break
                for arg_i, aoff in alloc_info.get('clears_arg', {}).get(cname, ()):
                    cval = cregs.get(arg_i, TOP)
                    if cval.kind == 'glob_addr' and (cval.glob, cval.off + aoff) == slot:
                        cleared_here = True
                        break
                    if cval.kind == 'glob_val' and (f'*{cval.glob}+0x{cval.off:x}', aoff) == slot:
                        cleared_here = True
                        break
                if cleared_here:
                    break
                if cname in MEMSET_FUNCS:
                    v0 = cregs.get(0, TOP)
                    v1 = cregs.get(1, TOP)
                    v2 = cregs.get(2, TOP)
                    if v0.kind == 'glob_addr' and v1.kind == 'null' and v2.kind == 'const':
                        if v0.glob == slot[0] and v0.off <= slot[1] < v0.off + v2.const:
                            cleared_here = True
                            break
        if cleared_here:
            continue
        if _is_ret(fn.words[cur]) or cur in fn.tail_calls:
            return True
        for nxt in succ.get(cur, ()):
            if nxt not in seen:
                stack.append(nxt)
    return False


def _find_null_branch_after_call(fn, aidx):
    n = len(fn.words)
    res_regs = {0}
    j = aidx + 1
    while j < n:
        w = fn.words[j]
        if _is_ret(w) or j in fn.calls or j in fn.tail_calls:
            return None
        if (w & 0x7e000000) == 0x34000000:
            rt = w & 31
            if rt in res_regs:
                is_nz = (w >> 24) & 1
                if is_nz:
                    return j + 1 if j + 1 < n else None
                return _branch_target(j, w, n)
        rn, is_z = _is_cmp_zero(w)
        if is_z and rn in res_regs and j + 1 < n:
            nw = fn.words[j + 1]
            if (nw & 0xff000010) == 0x54000000:
                cond = nw & 0xf
                if cond == 0:
                    return _branch_target(j + 1, nw, n)
                if cond == 1:
                    return j + 2 if j + 2 < n else None
        if (w & 0x7fe0ffe0) == 0x2a0003e0:
            rd = w & 31
            rm = (w >> 16) & 31
            if rd < 31:
                if rm in res_regs:
                    res_regs.add(rd)
                else:
                    res_regs.discard(rd)
        elif (w >> 26) == 0b000101:
            return None
        j += 1
    return None


def analyze_function(fn, bir, alloc_info, bailouts):
    in_regs, out_events = _dataflow(fn, bir, alloc_info)
    succ, _ = _build_cfg(fn)
    n = len(fn.words)
    catches = _setjmp_catch_blocks(fn)
    catch_reach = _reachable_from(fn, catches) if catches else set()
    catch_clears = set()
    for i in catch_reach:
        for ev in out_events.get(i, ()):
            if ev[0] == 'gstore' and ev[4].is_zero():
                catch_clears.add((ev[1], ev[2]))

    written_any = {}
    written_req = {}
    restored = set()
    clears = {}
    memset_ranges = []
    memset_ranges_idx = []
    stale_reads = {}
    seen_store = set()
    bailout_windows = []
    bailout_arena_leaks = []
    nullable_alloc_windows = []

    all_gwrites = []
    all_clears = []
    pre_gwrites = []
    pre_req_stores = []
    pre_frees = []
    pre_uninit_pub = []
    may_bail_sites = []
    nullable_alloc_sites = []
    nullable_set = alloc_info.get('nullable_allocs', NULLABLE_ALLOCS)

    for i in range(n):
        evs = out_events.get(i, ())
        for ev in evs:
            if ev[0] == 'gstore':
                _, gkey, goff, size, val = ev
                slot = (gkey, goff)
                written_any[slot] = val
                seen_store.add(slot)
                all_gwrites.append((i, gkey, goff, val))
                if val.is_req():
                    written_req[slot] = (i, val.arena)
                    restored.discard(slot)
                    pre_req_stores.append((i, gkey, goff, val.arena))
                elif val.is_zero() or val.kind == 'persist':
                    clears[slot] = 'uncond' if i < n else 'cond'
                    restored.add(slot)
                    all_clears.append((i, gkey, goff))
                elif val.kind in ('glob_val', 'glob_deref_val') and (val.glob, val.off) == slot:
                    restored.add(slot)
                    all_clears.append((i, gkey, goff))
                if not val.is_zero():
                    pre_gwrites.append((i, gkey, goff, val))
                if val.kind == 'req' and val.uninit:
                    pre_uninit_pub.append((i, gkey, goff, val.site))
            elif ev[0] == 'gload':
                _, gkey, goff, _, _ = ev
                slot = (gkey, goff)
                if slot not in seen_store:
                    stale_reads.setdefault(slot, {'null_guarded': False, 'derefed': False, 'pc_idx': i})
            elif ev[0] == 'gderef':
                _, gkey, goff, _ = ev
                slot = (gkey, goff)
                info = stale_reads.setdefault(slot, {'null_guarded': False, 'derefed': False, 'pc_idx': i})
                info['derefed'] = True
            elif ev[0] == 'call':
                _, callee, cregs = ev
                for arg_i, gkey, goff in alloc_info['stores_arg'].get(callee, ()):
                    val = cregs.get(arg_i, TOP)
                    slot = (gkey, goff)
                    all_gwrites.append((i, gkey, goff, val))
                    if val.is_req():
                        written_req[slot] = (i, val.arena)
                        restored.discard(slot)
                        pre_req_stores.append((i, gkey, goff, val.arena))
                    elif val.is_zero() or val.kind == 'persist':
                        clears[slot] = 'uncond'
                        restored.add(slot)
                        all_clears.append((i, gkey, goff))
                for arg_i, aoff in alloc_info.get('clears_arg', {}).get(callee, ()):
                    cval = cregs.get(arg_i, TOP)
                    cslot = None
                    if cval.kind == 'glob_addr':
                        cslot = (cval.glob, cval.off + aoff)
                    elif cval.kind == 'glob_val':
                        cslot = (f'*{cval.glob}+0x{cval.off:x}', aoff)
                    if cslot is not None:
                        clears[cslot] = 'uncond'
                        restored.add(cslot)
                        all_clears.append((i, cslot[0], cslot[1]))
                for arg_i in alloc_info['derefs_arg'].get(callee, ()):
                    val = cregs.get(arg_i, TOP)
                    if val.kind in ('glob_val', 'glob_deref_val'):
                        slot = (val.glob, val.off)
                        info = stale_reads.setdefault(slot, {'null_guarded': False, 'derefed': False, 'pc_idx': i})
                        info['derefed'] = True
                if callee in alloc_info['free_funcs']:
                    v0 = cregs.get(0, TOP)
                    if v0.kind in ('glob_val', 'glob_deref_val'):
                        pre_frees.append((i, v0.glob, v0.off))
                if callee in MEMSET_FUNCS:
                    v0 = cregs.get(0, TOP)
                    v1 = cregs.get(1, TOP)
                    v2 = cregs.get(2, TOP)
                    if v0.kind == 'glob_addr' and v1.kind == 'null' and v2.kind == 'const':
                        memset_ranges.append((v0.glob, v0.off, v0.off + v2.const))
                        memset_ranges_idx.append((i, v0.glob, v0.off, v0.off + v2.const))
                if callee in bailouts['may']:
                    depth, chain = bailouts['may'][callee]
                    may_bail_sites.append((i, callee, depth, chain))
                if callee in nullable_set:
                    nullable_alloc_sites.append((i, callee))
        w = fn.words[i]
        if (w & 0x7f000000) in (0x34000000, 0x35000000):
            rt = w & 31
            val = in_regs.get(i, {}).get(rt, TOP)
            if val.kind in ('glob_val', 'glob_deref_val'):
                slot = (val.glob, val.off)
                if slot in stale_reads:
                    stale_reads[slot]['null_guarded'] = True

    req_stores = {}
    for slot, (idx, arena) in written_req.items():
        if slot not in restored:
            req_stores[slot] = (idx, arena)

    def val_known_zero_before(gkey, off, bidx):
        last_idx = -1
        last_zero = True
        for wi, g, o, v in all_gwrites:
            if wi < bidx and g == gkey and o == off and wi >= last_idx:
                last_idx = wi
                last_zero = v.is_zero()
        for mi, g, lo, hi in memset_ranges_idx:
            if mi < bidx and g == gkey and lo <= off < hi and mi >= last_idx:
                last_idx = mi
                last_zero = True
        return last_zero

    def _reaches_without_clear(start, target, clear_sites):
        seen = set()
        stack = [start]
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            if cur == target:
                return True
            if cur != start and cur in clear_sites:
                continue
            for nxt in succ.get(cur, ()):
                if nxt not in seen:
                    stack.append(nxt)
        return False

    def _rev_reach(target):
        seen = set()
        stack = [target]
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            for p in pred.get(cur, ()):
                if p not in seen:
                    stack.append(p)
        return seen

    clear_sites_by_slot = collections.defaultdict(set)
    for cidx, cg, co in all_clears:
        clear_sites_by_slot[(cg, co)].add(cidx)
    _, pred = _build_cfg(fn)

    seen_temp_leaks = set()
    for bidx, callee, depth, chain in may_bail_sites:
        can_reach_bail = _rev_reach(bidx)
        reach_after_bail = _reachable_from(fn, [bidx])
        post_stores = []
        post_inits = set()
        for j in reach_after_bail:
            if j <= bidx:
                continue
            for ev in out_events.get(j, ()):
                if ev[0] == 'gstore':
                    post_stores.append((j, ev[1], ev[2], ev[4]))
                elif ev[0] == 'ainit':
                    post_inits.add(ev[1])
        for sidx, gkey, goff, arena in pre_req_stores:
            if sidx >= bidx or (gkey, goff) in catch_clears or (gkey, goff) in req_stores:
                continue
            if (gkey, goff, bidx) in seen_temp_leaks or sidx not in can_reach_bail:
                continue
            if not _reaches_without_clear(sidx, bidx, clear_sites_by_slot.get((gkey, goff), ())):
                continue
            cleared_after = any(g == gkey and o == goff and cidx in reach_after_bail and cidx > bidx for cidx, g, o in all_clears)
            if cleared_after:
                seen_temp_leaks.add((gkey, goff, bidx))
                bailout_arena_leaks.append({
                    'fn': fn.name,
                    'glob': gkey,
                    'off': goff,
                    'arena': arena,
                    'store_idx': sidx,
                    'bail_idx': bidx,
                    'bail_callee': callee,
                    'bail_depth': depth,
                    'bail_chain': chain,
                })
        for fidx, gkey, goff in pre_frees:
            if fidx < bidx and (gkey, goff) not in catch_clears and fidx in can_reach_bail:
                if not _reaches_without_clear(fidx, bidx, clear_sites_by_slot.get((gkey, goff), ())):
                    continue
                cleared_after = any(g == gkey and o == goff and (v.is_zero() or v.is_req() or v.kind == 'persist') for _, g, o, v in post_stores)
                if cleared_after:
                    bailout_windows.append({
                        'pattern': 'free_before_bailout',
                        'fn': fn.name,
                        'glob': gkey,
                        'off1': goff,
                        'off2': goff,
                        'bail_idx': bidx,
                        'bail_callee': callee,
                        'bail_depth': depth,
                        'bail_chain': chain,
                    })
        for pidx, gkey, goff, site in pre_uninit_pub:
            if pidx < bidx and pidx in can_reach_bail and site in post_inits and (gkey, goff) not in catch_clears:
                bailout_windows.append({
                    'pattern': 'publish_uninit_before_bailout',
                    'fn': fn.name,
                    'glob': gkey,
                    'off1': goff,
                    'off2': goff,
                    'bail_idx': bidx,
                    'bail_callee': callee,
                    'bail_depth': depth,
                    'bail_chain': chain,
                })
        seen_pairs = set()
        for widx, gkey, off1, val1 in pre_gwrites:
            if widx >= bidx or widx not in can_reach_bail or (gkey, off1) in catch_clears:
                continue
            for _, g2, off2, val2 in post_stores:
                if g2 == gkey and off2 != off1 and (gkey, off1, off2, bidx) not in seen_pairs:
                    seen_pairs.add((gkey, off1, off2, bidx))
                    bailout_windows.append({
                        'pattern': 'split_fields_across_bailout',
                        'fn': fn.name,
                        'glob': gkey,
                        'off1': off1,
                        'off2': off2,
                        'bail_idx': bidx,
                        'bail_callee': callee,
                        'bail_depth': depth,
                        'bail_chain': chain,
                        'val2_known_zero': val_known_zero_before(gkey, off2, bidx),
                    })

    seen_null_rb = set()
    for aidx, callee in nullable_alloc_sites:
        null_start = _find_null_branch_after_call(fn, aidx)
        if null_start is None:
            continue
        for widx, gkey, goff, _ in pre_gwrites:
            if widx >= aidx or (gkey, goff, aidx) in seen_null_rb:
                continue
            if any(g == gkey and o == goff and widx < cidx < aidx for cidx, g, o in all_clears):
                continue
            if _null_branch_reaches_ret_without_clear(fn, succ, out_events, null_start, (gkey, goff), alloc_info):
                seen_null_rb.add((gkey, goff, aidx))
                nullable_alloc_windows.append({
                    'fn': fn.name,
                    'glob': gkey,
                    'off': goff,
                    'alloc_idx': aidx,
                    'alloc_callee': callee,
                })

    return {
        'req_stores': req_stores,
        'clears': clears,
        'memset_ranges': memset_ranges,
        'stale_reads': stale_reads,
        'bailout_windows': bailout_windows,
        'bailout_arena_leaks': bailout_arena_leaks,
        'nullable_alloc_windows': nullable_alloc_windows,
    }


def _covered_by_clear(slot, clears_all, memset_all, shutdown_fns):
    gkey, goff = slot
    result = ''
    for fn_name in clears_all.get(slot, ()):
        if fn_name in shutdown_fns:
            return 'shutdown'
    for fn_name, g, lo, hi in memset_all:
        if g == gkey and lo <= goff < hi and fn_name in shutdown_fns:
            return 'shutdown'
    if clears_all.get(slot):
        result = 'other'
    else:
        for _, g, lo, hi in memset_all:
            if g == gkey and lo <= goff < hi:
                result = 'other'
                break
    m = _DEREF_GLOB_RX.match(gkey)
    if m:
        parent = _covered_by_clear((m.group(1), int(m.group(2), 16)), clears_all, memset_all, shutdown_fns)
        if parent == 'shutdown':
            return 'shutdown'
        return result or parent
    return result


def _covered_by_rinit(slot, rinit_slots):
    cur = slot
    seen = set()
    while cur not in seen:
        if cur in rinit_slots:
            return True
        seen.add(cur)
        m = _DEREF_GLOB_RX.match(cur[0])
        if not m:
            break
        cur = (m.group(1), int(m.group(2), 16))
    return False


def _always_calls_before_ret(fn, succ, target_callee, non_returning):
    n = len(fn.words)
    if not n:
        return False
    seen = set()
    stack = [0]
    saw_call = False
    while stack:
        cur = stack.pop()
        if cur in seen or cur < 0 or cur >= n:
            continue
        seen.add(cur)
        tc = fn.tail_calls.get(cur)
        cc = fn.calls.get(cur)
        if cc == target_callee or tc == target_callee:
            saw_call = True
            continue
        if cc in non_returning or tc in non_returning:
            continue
        if _is_ret(fn.words[cur]) or tc is not None:
            return False
        for nxt in succ.get(cur, ()):
            if nxt not in seen:
                stack.append(nxt)
    return saw_call


def _uncond_init_slots(fn, succ, out_events, alloc_info, non_returning):
    n = len(fn.words)
    if not n:
        return set()
    writes_at = collections.defaultdict(set)
    reads_at = collections.defaultdict(set)
    memset_at = collections.defaultdict(list)
    for i in range(n):
        for ev in out_events.get(i, ()):
            if ev[0] == 'gstore':
                writes_at[i].add((ev[1], ev[2]))
            elif ev[0] in ('gload', 'gderef'):
                reads_at[i].add((ev[1], ev[2]))
            elif ev[0] == 'call':
                _, cname, cregs = ev
                for arg_i, g2, o2 in alloc_info['stores_arg'].get(cname, ()):
                    writes_at[i].add((g2, o2))
                for arg_i, aoff in alloc_info.get('clears_arg', {}).get(cname, ()):
                    cval = cregs.get(arg_i, TOP)
                    if cval.kind == 'glob_addr':
                        writes_at[i].add((cval.glob, cval.off + aoff))
                    elif cval.kind == 'glob_val':
                        writes_at[i].add((f'*{cval.glob}+0x{cval.off:x}', aoff))
                if cname in MEMSET_FUNCS:
                    v0 = cregs.get(0, TOP)
                    v1 = cregs.get(1, TOP)
                    v2 = cregs.get(2, TOP)
                    if v0.kind == 'glob_addr' and v1.kind == 'null' and v2.kind == 'const':
                        memset_at[i].append((v0.glob, v0.off, v0.off + v2.const))
    candidates = set()
    for s in writes_at.values():
        candidates |= s
    inited = set()
    for slot in candidates:
        seen = set()
        stack = [0]
        saw_write = False
        ok = True
        gkey, goff = slot
        while stack and ok:
            cur = stack.pop()
            if cur in seen or cur < 0 or cur >= n:
                continue
            seen.add(cur)
            if slot in reads_at.get(cur, ()):
                ok = False
                break
            if slot in writes_at.get(cur, ()) or any(g == gkey and lo <= goff < hi for g, lo, hi in memset_at.get(cur, ())):
                saw_write = True
                continue
            cc = fn.calls.get(cur)
            tc = fn.tail_calls.get(cur)
            if cc in non_returning or tc in non_returning:
                continue
            if _is_ret(fn.words[cur]) or tc is not None:
                ok = False
                break
            for nxt in succ.get(cur, ()):
                if nxt not in seen:
                    stack.append(nxt)
        if ok and saw_write:
            inited.add(slot)
    return inited


def discover_rinits(bir, g=None, bailouts=None, alloc_info=None, shutdowns=None, max_depth=3):
    shut_fns = shutdowns['funcs'] if shutdowns is not None else set()
    non_returning = set(PROCESS_EXIT)
    if bailouts is not None:
        non_returning |= set(bailouts.get('always', ()))
    seeds = set()
    for name in bir.funcs:
        if name in shut_fns or SHUTDOWN_RX.search(name):
            continue
        if RINIT_RX.search(name):
            seeds.add(name)
    rinit_fns = set()
    q = collections.deque((s, 0) for s in sorted(seeds))
    while q:
        cur, depth = q.popleft()
        if cur in rinit_fns or cur in shut_fns or cur not in bir.funcs:
            continue
        rinit_fns.add(cur)
        if depth >= max_depth:
            continue
        fn = bir.funcs[cur]
        if depth > 0 and len(fn.words) > 600 and cur not in seeds:
            continue
        succ, _ = _build_cfg(fn)
        for callee in sorted(fn.direct_callees):
            if callee in bir.funcs and callee not in rinit_fns and callee not in shut_fns:
                if _always_calls_before_ret(fn, succ, callee, non_returning):
                    q.append((callee, depth + 1))
    slots = set()
    if alloc_info is not None:
        for name in sorted(rinit_fns):
            fn = bir.funcs[name]
            succ, _ = _build_cfg(fn)
            _, out_events = _dataflow(fn, bir, alloc_info)
            slots |= _uncond_init_slots(fn, succ, out_events, alloc_info, non_returning)
    return {'funcs': rinit_fns, 'slots': slots}


def _cond_holds(cond, nzcv):
    n_f, z_f, c_f, v_f = nzcv
    c = cond & 0xf
    if c == 0:
        return z_f == 1
    if c == 1:
        return z_f == 0
    if c == 2:
        return c_f == 1
    if c == 3:
        return c_f == 0
    if c == 4:
        return n_f == 1
    if c == 5:
        return n_f == 0
    if c == 6:
        return v_f == 1
    if c == 7:
        return v_f == 0
    if c == 8:
        return c_f == 1 and z_f == 0
    if c == 9:
        return c_f == 0 or z_f == 1
    if c == 10:
        return n_f == v_f
    if c == 11:
        return n_f != v_f
    if c == 12:
        return z_f == 0 and n_f == v_f
    if c == 13:
        return z_f == 1 or n_f != v_f
    return True


def _sub_flags(a, b, sf):
    bits = 64 if sf else 32
    mask = (1 << bits) - 1
    sign = 1 << (bits - 1)
    ua = a & mask
    ub = b & mask
    res = (ua - ub) & mask
    n_f = 1 if (res & sign) else 0
    z_f = 1 if res == 0 else 0
    c_f = 1 if ua >= ub else 0
    v_f = 1 if (((ua ^ ub) & (ua ^ res)) & sign) else 0
    return (n_f, z_f, c_f, v_f)


def _sim_exec_func(fn, mem, regs, sp, glob_map, stub_handler, max_steps=64):
    pc_idx = 0
    steps = 0
    n = len(fn.words)
    call_evs = []
    nzcv = (0, 0, 0, 0)
    while 0 <= pc_idx < n and steps < max_steps:
        w = fn.words[pc_idx]
        cur_pc = fn.base_va + 4 * pc_idx
        if pc_idx in fn.calls:
            cname = fn.calls[pc_idx]
            action = stub_handler(cname, pc_idx, cur_pc, w, steps, regs)
            if action is None:
                return ('abort', pc_idx, call_evs, None)
            kind = action[0]
            if kind == 'bailout':
                call_evs.append(('bailout', steps, cur_pc, w))
                return ('bailout', pc_idx, call_evs, None)
            if kind == 'arena_alloc':
                _, base, size, arena = action
                for off in range(size):
                    mem[base + off] = 0
                call_evs.append(('arena_alloc', steps, cur_pc, w, cur_pc + 4, base, size, arena))
                for r in range(19):
                    regs[r] = 0
                regs[0] = base
                regs[30] = 0
                pc_idx += 1
                steps = 0
                continue
            if kind == 'quiet':
                call_evs.append(('quiet', steps, cur_pc, w, cur_pc + 4))
                for r in range(19):
                    regs[r] = 0
                regs[30] = 0
                pc_idx += 1
                steps = 0
                continue
            return ('abort', pc_idx, call_evs, None)
        if _is_ret(w):
            return ('ret', pc_idx, call_evs, steps)
        if pc_idx in fn.rel_globs and fn.rel_globs[pc_idx][0] in ('page', 'adr', 'addlo'):
            _, gkey, goff = fn.rel_globs[pc_idx]
            rd = w & 31
            if rd < 31:
                regs[rd] = glob_map[gkey] + goff
            pc_idx += 1
            steps += 1
            continue
        if (w & 0x7f800000) == 0x52800000:
            sf = (w >> 31) & 1
            rd = w & 31
            imm16 = (w >> 5) & 0xffff
            hw = (w >> 21) & 3
            if rd < 31:
                val = imm16 << (hw * 16)
                regs[rd] = _u64(val) if sf else _u32(val)
            pc_idx += 1
            steps += 1
            continue
        if (w & 0x7f800000) == 0x72800000:
            sf = (w >> 31) & 1
            rd = w & 31
            imm16 = (w >> 5) & 0xffff
            hw = (w >> 21) & 3
            shift = hw * 16
            if rd < 31:
                prev = regs.get(rd, 0)
                val = (prev & ~(0xffff << shift)) | (imm16 << shift)
                regs[rd] = _u64(val) if sf else _u32(val)
            pc_idx += 1
            steps += 1
            continue
        if (w & 0x7fe0ffe0) == 0x2a0003e0:
            rd = w & 31
            rm = (w >> 16) & 31
            sf = (w >> 31) & 1
            val = 0 if rm == 31 else regs.get(rm, 0)
            if rd < 31:
                regs[rd] = _u64(val) if sf else _u32(val)
            pc_idx += 1
            steps += 1
            continue
        if (w & 0x7f000000) in (0x0a000000, 0x2a000000, 0x4a000000):
            sf = (w >> 31) & 1
            opc = (w >> 29) & 3
            shift = (w >> 22) & 3
            neg = (w >> 21) & 1
            rm = (w >> 16) & 31
            imm6 = (w >> 10) & 0x3f
            rn = (w >> 5) & 31
            rd = w & 31
            bits = 64 if sf else 32
            bits_mask = (1 << bits) - 1
            a = 0 if rn == 31 else (regs.get(rn, 0) & bits_mask)
            b = 0 if rm == 31 else (regs.get(rm, 0) & bits_mask)
            if shift == 0:
                b = (b << imm6) & bits_mask
            elif shift == 1:
                b = b >> imm6
            elif shift == 2:
                b = (_sext(b, bits) >> imm6) & bits_mask
            else:
                r = imm6 & (bits - 1)
                b = ((b >> r) | (b << (bits - r))) & bits_mask if r else b
            if neg:
                b = (~b) & bits_mask
            res = (a & b) if opc == 0 else (a | b) if opc == 1 else (a ^ b)
            if rd < 31:
                regs[rd] = res & bits_mask
            pc_idx += 1
            steps += 1
            continue
        if (w & 0x7f80001f) == 0x7100001f:
            sf = (w >> 31) & 1
            rn = (w >> 5) & 31
            imm12 = (w >> 10) & 0xfff
            sh = (w >> 22) & 1
            imm = imm12 << (12 if sh else 0)
            a = sp if rn == 31 else regs.get(rn, 0)
            nzcv = _sub_flags(a, imm, sf)
            pc_idx += 1
            steps += 1
            continue
        if (w & 0x7f20001f) == 0x6b00001f:
            sf = (w >> 31) & 1
            shift = (w >> 22) & 3
            rm = (w >> 16) & 31
            imm6 = (w >> 10) & 0x3f
            rn = (w >> 5) & 31
            a = 0 if rn == 31 else regs.get(rn, 0)
            b = 0 if rm == 31 else regs.get(rm, 0)
            if shift == 0:
                b = _u64(b << imm6) if sf else _u32(b << imm6)
            elif shift == 1:
                b = (_u64(b) if sf else _u32(b)) >> imm6
            elif shift == 2:
                b = _s64(b) >> imm6 if sf else _sext(_u32(b), 32) >> imm6
            else:
                return ('abort', pc_idx, call_evs, None)
            nzcv = _sub_flags(a, b, sf)
            pc_idx += 1
            steps += 1
            continue
        if (w & 0x7fe00c00) == 0x1a800000:
            sf = (w >> 31) & 1
            rm = (w >> 16) & 31
            cond = (w >> 12) & 0xf
            rn = (w >> 5) & 31
            rd = w & 31
            src = rn if _cond_holds(cond, nzcv) else rm
            val = 0 if src == 31 else regs.get(src, 0)
            if rd < 31:
                regs[rd] = _u64(val) if sf else _u32(val)
            pc_idx += 1
            steps += 1
            continue
        if (w & 0x7f800000) == 0x11000000:
            rd = w & 31
            rn = (w >> 5) & 31
            sf = (w >> 31) & 1
            imm12 = (w >> 10) & 0xfff
            sh = (w >> 22) & 1
            delta = imm12 << (12 if sh else 0)
            base = sp if rn == 31 else regs.get(rn, 0)
            res = _u64(base + delta) if sf else _u32(base + delta)
            if rd < 31:
                regs[rd] = res
            else:
                sp = res
            pc_idx += 1
            steps += 1
            continue
        if (w & 0x7f800000) == 0x51000000:
            rd = w & 31
            rn = (w >> 5) & 31
            sf = (w >> 31) & 1
            imm12 = (w >> 10) & 0xfff
            sh = (w >> 22) & 1
            delta = imm12 << (12 if sh else 0)
            base = sp if rn == 31 else regs.get(rn, 0)
            res = _u64(base - delta) if sf else _u32(base - delta)
            if rd < 31:
                regs[rd] = res
            else:
                sp = res
            pc_idx += 1
            steps += 1
            continue
        if (w & 0x7e000000) == 0x34000000:
            sf = (w >> 31) & 1
            is_nz = (w >> 24) & 1
            rt = w & 31
            val = 0 if rt == 31 else (regs.get(rt, 0) if sf else _u32(regs.get(rt, 0)))
            take = (val != 0) if is_nz else (val == 0)
            if take:
                t = _branch_target(pc_idx, w, n)
                if t is None:
                    return ('abort', pc_idx, call_evs, None)
                pc_idx = t
            else:
                pc_idx += 1
            steps += 1
            continue
        if (w & 0xff000010) == 0x54000000:
            if _cond_holds(w & 0xf, nzcv):
                t = _branch_target(pc_idx, w, n)
                if t is None:
                    return ('abort', pc_idx, call_evs, None)
                pc_idx = t
            else:
                pc_idx += 1
            steps += 1
            continue
        if (w >> 26) == 0b000101:
            t = _branch_target(pc_idx, w, n)
            if t is None:
                return ('abort', pc_idx, call_evs, None)
            pc_idx = t
            steps += 1
            continue
        m = _decode_mem_op(w)
        if m and m[0] in ('str', 'ldr'):
            op, size, rt, rn, off = m
            base = sp if rn == 31 else regs.get(rn, 0)
            addr = _u64(base + off)
            if op == 'str':
                val = 0 if rt == 31 else regs.get(rt, 0)
                for b in range(size):
                    if (addr + b) not in mem:
                        return ('fault', pc_idx, call_evs, (steps, addr, size))
                for b in range(size):
                    mem[addr + b] = (val >> (8 * b)) & 0xff
            else:
                for b in range(size):
                    if (addr + b) not in mem:
                        return ('fault', pc_idx, call_evs, (steps, addr, size))
                val = 0
                for b in range(size):
                    val |= mem[addr + b] << (8 * b)
                if rt < 31:
                    regs[rt] = val
            pc_idx += 1
            steps += 1
            continue
        if m and m[0] in ('stp', 'stp_pre', 'stp_post', 'ldp', 'ldp_pre', 'ldp_post'):
            op, size, (r1, r2), rn, off = m
            base = sp if rn == 31 else regs.get(rn, 0)
            if op in ('stp_pre', 'ldp_pre'):
                addr = _u64(base + off)
                wb = addr
            elif op in ('stp_post', 'ldp_post'):
                addr = _u64(base)
                wb = _u64(base + off)
            else:
                addr = _u64(base + off)
                wb = None
            if op.startswith('stp'):
                v1 = 0 if r1 == 31 else regs.get(r1, 0)
                v2 = 0 if r2 == 31 else regs.get(r2, 0)
                for b in range(size * 2):
                    if (addr + b) not in mem:
                        return ('fault', pc_idx, call_evs, (steps, addr + b, size))
                for b in range(size):
                    mem[addr + b] = (v1 >> (8 * b)) & 0xff
                    mem[addr + size + b] = (v2 >> (8 * b)) & 0xff
                if wb is not None:
                    if rn == 31:
                        sp = wb
                    else:
                        regs[rn] = wb
            else:
                for b in range(size * 2):
                    if (addr + b) not in mem:
                        return ('fault', pc_idx, call_evs, (steps, addr + b, size))
                v1 = 0
                v2 = 0
                for b in range(size):
                    v1 |= mem[addr + b] << (8 * b)
                    v2 |= mem[addr + size + b] << (8 * b)
                if wb is not None:
                    if rn == 31:
                        sp = wb
                    else:
                        regs[rn] = wb
                if r1 < 31:
                    regs[r1] = v1
                if r2 < 31:
                    regs[r2] = v2
            pc_idx += 1
            steps += 1
            continue
        return ('abort', pc_idx, call_evs, None)
    return ('abort', pc_idx, call_evs, None)


def _fresh_stack_mem(mem):
    for a in range(WIT_STACK_LO, WIT_STACK_HI):
        mem[a] = 0


def simulate_two_phase(bir, finding, alloc_info, bailouts):
    glob = finding['glob']
    base_glob = _base_glob(glob)
    gsize = max(16, bir.global_sizes.get(base_glob, 16), bir.global_sizes.get(glob, 16), finding.get('off1', 0) + 8, finding.get('off2', 0) + 8)
    glob_map = {base_glob: WIT_GLOB_BASE}
    next_g = WIT_GLOB_BASE + WIT_GLOB_STRIDE
    for name in (finding.get('fn_store'), finding.get('fn_read'), finding.get('fn_init'), finding.get('fn_shutdown')):
        if not name or name not in bir.funcs:
            continue
        for _, gkey, _ in bir.funcs[name].rel_globs.values():
            if gkey not in glob_map:
                glob_map[gkey] = next_g
                next_g += WIT_GLOB_STRIDE

    mem = {}
    _fresh_stack_mem(mem)
    for gaddr in glob_map.values():
        for b in range(gsize):
            mem[gaddr + b] = 0

    if finding['kind'] == 'arena_escape':
        fn1 = bir.funcs.get(finding['fn_store'])
        fn2 = bir.funcs.get(finding['fn_read'])
        if not fn1 or not fn2:
            return None
        arena_blocks = []
        alloc_seq = [0]

        def stub1(cname, idx, cur_pc, w, steps, regs):
            if cname in alloc_info['req_allocs'] or cname in alloc_info['cond_req']:
                base = WIT_ARENA_BASE + alloc_seq[0] * WIT_ARENA_STRIDE
                alloc_seq[0] += 1
                size = 64
                arena_blocks.append((base, size, 1))
                return ('arena_alloc', base, size, 1)
            return ('quiet',)

        r1, _, evs1, tail1 = _sim_exec_func(fn1, mem, {i: 0 for i in range(31)}, WIT_STACK_HI, glob_map, stub1)
        if r1 != 'ret' or not arena_blocks:
            return None
        for base, size, _ in arena_blocks:
            for b in range(size):
                mem.pop(base + b, None)
        _fresh_stack_mem(mem)

        def stub2(cname, idx, cur_pc, w, steps, regs):
            return ('quiet',)

        r2, fidx2, evs2, info2 = _sim_exec_func(fn2, mem, {i: 0 for i in range(31)}, WIT_STACK_HI, glob_map, stub2)
        if r2 != 'fault':
            return None
        tail2, faddr, fsize = info2
        if not any(faddr < b + sz and b < faddr + fsize for b, sz, _ in arena_blocks):
            return None
        return {
            'kind': 'arena_uaf',
            'fn1': fn1.name,
            'fn2': fn2.name,
            'base1': fn1.base_va,
            'base2': fn2.base_va,
            'glob_regions': [(ga, gsize) for ga in glob_map.values()],
            'arena_regions': [(b, sz) for b, sz, _ in arena_blocks],
            'evs1': evs1,
            'tail1': tail1,
            'ret_pc1': fn1.base_va + 4 * (len(fn1.words) - 1),
            'evs2': evs2,
            'tail2': tail2,
            'fault_pc': fn2.base_va + 4 * fidx2,
            'fault_addr': faddr,
        }

    if finding['kind'] == 'bailout_init':
        fn1 = bir.funcs.get(finding['fn_init'])
        fn2 = bir.funcs.get(finding['fn_shutdown'])
        if not fn1 or not fn2:
            return None
        target_bidx = finding['bail_idx']

        def stub1(cname, idx, cur_pc, w, steps, regs):
            if idx == target_bidx and cname in bailouts['may']:
                return ('bailout',)
            return ('quiet',)

        r1, _, evs1, _ = _sim_exec_func(fn1, mem, {i: 0 for i in range(31)}, WIT_STACK_HI, glob_map, stub1)
        if r1 != 'bailout':
            return None
        _fresh_stack_mem(mem)

        def stub2(cname, idx, cur_pc, w, steps, regs):
            return ('quiet',)

        r2, fidx2, evs2, info2 = _sim_exec_func(fn2, mem, {i: 0 for i in range(31)}, WIT_STACK_HI, glob_map, stub2)
        if r2 != 'fault':
            return None
        tail2, faddr, _ = info2
        return {
            'kind': 'bailout_init',
            'fn1': fn1.name,
            'fn2': fn2.name,
            'base1': fn1.base_va,
            'base2': fn2.base_va,
            'glob_regions': [(ga, gsize) for ga in glob_map.values()],
            'arena_regions': [],
            'evs1': evs1,
            'evs2': evs2,
            'tail2': tail2,
            'fault_pc': fn2.base_va + 4 * fidx2,
            'fault_addr': faddr,
        }
    return None


def _fmt_ev(ev):
    if ev[0] == 'arena_alloc':
        _, steps, pc, cw, rpc, base, size, arena = ev
        return f'.arenaAlloc {steps} 0x{pc:x}#64 0x{cw:x}#32 0x{rpc:x}#64 0x{base:x}#64 {size} {arena}'
    if ev[0] == 'bailout':
        _, steps, pc, cw = ev
        return f'.bailout {steps} 0x{pc:x}#64 0x{cw:x}#32'
    if ev[0] == 'quiet':
        _, steps, pc, cw, rpc = ev
        return f'.extQuiet {steps} 0x{pc:x}#64 0x{cw:x}#32 0x{rpc:x}#64'
    raise ValueError(f'unknown event {ev[0]}')


def emit_lean_witness(wit, bir, theorem_name='lifecycle_witness'):
    fn1 = bir.funcs[wit['fn1']]
    fn2 = bir.funcs[wit['fn2']]
    w1 = ', '.join(f'0x{w:x}#32' for w in fn1.words)
    w2 = ', '.join(f'0x{w:x}#32' for w in fn2.words)
    segs = f'[(0x{wit["base1"]:x}, [{w1}]), (0x{wit["base2"]:x}, [{w2}])]'
    regs = ', '.join(f'(0x{a:x}, {sz})' for a, sz in wit['glob_regions'] + wit['arena_regions'])
    evs1 = ', '.join(_fmt_ev(e) for e in wit['evs1'])
    evs2 = ', '.join(_fmt_ev(e) for e in wit['evs2'])
    if wit['kind'] == 'arena_uaf':
        return '\n'.join([
            'import A64Safe.UbWitness',
            '',
            'set_option autoImplicit false',
            'set_option maxRecDepth 100000',
            '',
            'open A64Safe.Ub.Witness',
            '',
            f'theorem {theorem_name} :',
            '    arenaUafChk',
            f'      (mkState 0x{wit["base1"]:x}#64 {segs} [] [{regs}])',
            f'      [{evs1}]',
            f'      {wit["tail1"]} 0x{wit["ret_pc1"]:x}#64 1',
            f'      0x{wit["base2"]:x}#64 [] [{evs2}] {wit["tail2"]} 0x{wit["fault_pc"]:x}#64 = true := by',
            '  kernel_rfl',
            '',
        ])
    return '\n'.join([
        'import A64Safe.UbWitness',
        '',
        'set_option autoImplicit false',
        'set_option maxRecDepth 100000',
        '',
        'open A64Safe.Ub.Witness',
        '',
        f'theorem {theorem_name} :',
        '    bailoutInitChk',
        f'      (mkState 0x{wit["base1"]:x}#64 {segs} [] [{regs}])',
        f'      [{evs1}]',
        f'      0x{wit["base2"]:x}#64 [] [{evs2}] {wit["tail2"]} 0x{wit["fault_pc"]:x}#64 = true := by',
        '  kernel_rfl',
        '',
    ])


def analyze_binary(bir, g=None, simulate=True):
    bailouts = propagate_bailouts(bir, g)
    alloc_info = propagate_allocators(bir, g)
    shutdowns = discover_shutdowns(bir, g, bailouts, alloc_info)
    rinits = discover_rinits(bir, g, bailouts, alloc_info, shutdowns)

    summaries = {}
    clears_all = collections.defaultdict(set)
    memset_all = []
    for name, fn in sorted(bir.funcs.items()):
        s = analyze_function(fn, bir, alloc_info, bailouts)
        summaries[name] = s
        for slot in s['clears']:
            clears_all[slot].add(name)
        for gkey, lo, hi in s['memset_ranges']:
            memset_all.append((name, gkey, lo, hi))

    findings = []

    for store_fn, s in summaries.items():
        for slot, (sidx, arena) in s['req_stores'].items():
            gkey, goff = slot
            clear_kind = _covered_by_clear(slot, clears_all, memset_all, shutdowns['funcs'])
            if clear_kind == 'shutdown':
                continue
            for read_fn, rs in summaries.items():
                if read_fn not in shutdowns['funcs'] and _covered_by_rinit(slot, rinits['slots']):
                    continue
                rinfo = rs['stale_reads'].get(slot)
                if rinfo is None or not rinfo['derefed']:
                    continue
                tier = 1 if clear_kind == '' else 2
                f = {
                    'kind': 'arena_escape',
                    'tier': tier,
                    'glob': gkey,
                    'off1': goff,
                    'off2': goff,
                    'arena': arena,
                    'fn_store': store_fn,
                    'store_idx': sidx,
                    'fn_read': read_fn,
                    'read_idx': rinfo['pc_idx'],
                    'null_guarded': rinfo['null_guarded'],
                    'clear_kind': clear_kind or 'none',
                }
                if simulate and tier == 1:
                    wit = simulate_two_phase(bir, f, alloc_info, bailouts)
                    if wit is not None:
                        f['witness'] = wit
                _attach_field_names(f, bir)
                findings.append(f)

    for store_fn, s in summaries.items():
        for entry in s.get('bailout_arena_leaks', ()):
            gkey = entry['glob']
            goff = entry['off']
            slot = (gkey, goff)
            clear_kind = _covered_by_clear(slot, clears_all, memset_all, shutdowns['funcs'])
            if clear_kind == 'shutdown':
                continue
            for read_fn, rs in summaries.items():
                if read_fn == store_fn:
                    continue
                if read_fn not in shutdowns['funcs'] and _covered_by_rinit(slot, rinits['slots']):
                    continue
                rinfo = rs['stale_reads'].get(slot)
                if rinfo is None or not rinfo['derefed']:
                    continue
                f = {
                    'kind': 'bailout_arena_leak',
                    'tier': 2,
                    'glob': gkey,
                    'off1': goff,
                    'off2': goff,
                    'arena': entry['arena'],
                    'fn_store': store_fn,
                    'fn_read': read_fn,
                    'bail_idx': entry['bail_idx'],
                    'bail_callee': entry['bail_callee'],
                    'bail_depth': entry['bail_depth'],
                    'bail_chain': entry['bail_chain'],
                    'clear_kind': clear_kind or 'none',
                }
                _attach_field_names(f, bir)
                findings.append(f)

    bailout_best = {}
    for init_fn, s in summaries.items():
        for win in s['bailout_windows']:
            gkey = win['glob']
            off1 = win['off1']
            off2 = win['off2']
            pat = win['pattern']
            matched_shutdowns = []
            for sh_fn, rmap in shutdowns['readers'].items():
                if pat == 'split_fields_across_bailout' and sh_fn == init_fn:
                    continue
                r1 = rmap.get((gkey, off1))
                r2 = rmap.get((gkey, off2))
                if pat == 'split_fields_across_bailout':
                    if r1 and r2 and (gkey, off1) in r2['gated_by']:
                        if win.get('val2_known_zero') and r2['null_checked']:
                            continue
                        matched_shutdowns.append((sh_fn, r2['derefed'] or r2['freed']))
                else:
                    if r1 and (r1['derefed'] or r1['freed']):
                        matched_shutdowns.append((sh_fn, True))
            if pat == 'split_fields_across_bailout' and not matched_shutdowns:
                continue
            if matched_shutdowns:
                for sh_fn, strong in matched_shutdowns:
                    tier = 1 if (strong and win['bail_depth'] <= 3) else 2
                    f = {
                        'kind': 'bailout_init',
                        'tier': tier,
                        'pattern': pat,
                        'glob': gkey,
                        'off1': off1,
                        'off2': off2,
                        'fn_init': init_fn,
                        'fn_shutdown': sh_fn,
                        'bail_idx': win['bail_idx'],
                        'bail_callee': win['bail_callee'],
                        'bail_depth': win['bail_depth'],
                        'bail_chain': win['bail_chain'],
                    }
                    dkey = (pat, gkey, off1, off2, init_fn, sh_fn)
                    prev = bailout_best.get(dkey)
                    if prev is None or (f['tier'], f['bail_depth']) < (prev['tier'], prev['bail_depth']):
                        bailout_best[dkey] = f
            else:
                f = {
                    'kind': 'bailout_init',
                    'tier': 2,
                    'pattern': pat,
                    'glob': gkey,
                    'off1': off1,
                    'off2': off2,
                    'fn_init': init_fn,
                    'fn_shutdown': '',
                    'bail_idx': win['bail_idx'],
                    'bail_callee': win['bail_callee'],
                    'bail_depth': win['bail_depth'],
                    'bail_chain': win['bail_chain'],
                }
                dkey = (pat, gkey, off1, off2, init_fn, '')
                prev = bailout_best.get(dkey)
                if prev is None or (f['tier'], f['bail_depth']) < (prev['tier'], prev['bail_depth']):
                    bailout_best[dkey] = f
    for f in bailout_best.values():
        if simulate and f['tier'] == 1:
            wit = simulate_two_phase(bir, f, alloc_info, bailouts)
            if wit is not None:
                f['witness'] = wit
        _attach_field_names(f, bir)
        findings.append(f)

    for init_fn, s in summaries.items():
        for win in s.get('nullable_alloc_windows', ()):
            gkey = win['glob']
            goff = win['off']
            slot = (gkey, goff)
            has_shutdown_reader = any(slot in rmap for rmap in shutdowns['readers'].values())
            tier = 1 if has_shutdown_reader else 2
            f = {
                'kind': 'nullable_alloc_rollback',
                'tier': tier,
                'glob': gkey,
                'off1': goff,
                'off2': goff,
                'fn_init': init_fn,
                'alloc_idx': win['alloc_idx'],
                'alloc_callee': win['alloc_callee'],
            }
            _attach_field_names(f, bir)
            findings.append(f)

    findings.sort(key=lambda x: (x['tier'], x['kind'], x['glob'], x['off1']))
    return {
        'findings': findings,
        'may_bailout': {k: list(v[1]) for k, v in sorted(bailouts['may'].items())},
        'always_bailout': sorted(bailouts['always']),
        'shutdown_funcs': sorted(shutdowns['funcs']),
        'req_allocs': dict(sorted(alloc_info['req_allocs'].items())),
        'cond_req': {k: list(v) for k, v in sorted(alloc_info['cond_req'].items())},
    }


def filter_findings(report, kinds=None, globs=None, oom_only=False, confirmed_only=False):
    alloc_names = set(report.get('req_allocs', ())) | set(report.get('cond_req', ())) | set(PERSIST_ALLOCS)
    kind_set = set(kinds) if kinds else None
    glob_pats = list(globs) if globs else None
    out = []
    for f in report['findings']:
        if kind_set is not None and f['kind'] not in kind_set:
            continue
        if glob_pats is not None and not any(pat in f.get('glob', '') for pat in glob_pats):
            continue
        if confirmed_only and not f.get('witness'):
            continue
        if oom_only:
            if f['kind'] in ('bailout_init', 'bailout_arena_leak'):
                chain = f.get('bail_chain', ())
                if not any(c in alloc_names for c in chain):
                    continue
        out.append(f)
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description='Cross-function lifecycle scanner for AArch64 ELF binaries')
    ap.add_argument('paths', nargs='+', help='AArch64 ELF executables or relocatable objects')
    ap.add_argument('--given', action='append', default=[], help='JSON file with lifecycle/contract hints')
    ap.add_argument('--kind', action='append', default=[], help='Filter findings to this kind (repeatable)')
    ap.add_argument('--glob', action='append', default=[], help='Filter findings to globals matching substring (repeatable)')
    ap.add_argument('--oom-only', action='store_true', help='Restrict bailout findings to allocator-mediated OOM chains')
    ap.add_argument('--confirmed-only', action='store_true', help='Only report findings with a confirmed concrete witness')
    ap.add_argument('--no-sim', action='store_true', help='Skip two-phase concrete simulation')
    ap.add_argument('--json', action='store_true', help='Emit JSON report')
    ap.add_argument('--summary-out', default='', help='Write compact JSON summary report to this path')
    ap.add_argument('--emit-lean', default='', help='Write verified Lean witnesses into this directory')
    args = ap.parse_args(argv)

    g = given_mod.Given()
    if args.given:
        g.read(args.given)
    bir = extract_binary(args.paths)
    report = analyze_binary(bir, g, simulate=not args.no_sim)
    if args.kind or args.glob or args.oom_only or args.confirmed_only:
        report = {**report, 'findings': filter_findings(report, args.kind, args.glob, args.oom_only, args.confirmed_only)}
    if args.emit_lean:
        os.makedirs(args.emit_lean, exist_ok=True)
        for idx, f in enumerate(report['findings']):
            wit = f.get('witness')
            if wit is not None:
                tname = f'lifecycle_witness_{idx}'
                out_path = os.path.join(args.emit_lean, f'{tname}.lean')
                with open(out_path, 'w') as out:
                    out.write(emit_lean_witness(wit, bir, tname))
    if args.summary_out:
        parent = os.path.dirname(os.path.abspath(args.summary_out))
        if parent:
            os.makedirs(parent, exist_ok=True)
        counts = collections.Counter((f['tier'], f['kind']) for f in report['findings'])
        compact_findings = []
        for f in report['findings']:
            cf = {k: v for k, v in f.items() if k != 'witness'}
            if f.get('witness'):
                cf['has_witness'] = True
            compact_findings.append(cf)
        compact = {
            'finding_count': len(report['findings']),
            'tier_kind_counts': {f'T{t}:{k}': c for (t, k), c in sorted(counts.items())},
            'witness_count': sum(1 for f in report['findings'] if f.get('witness')),
            'may_bailout_count': len(report['may_bailout']),
            'always_bailout_count': len(report['always_bailout']),
            'shutdown_func_count': len(report['shutdown_funcs']),
            'findings': compact_findings,
        }
        with open(args.summary_out, 'w') as out:
            json.dump(compact, out, indent=2)
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        for f in report['findings']:
            wit_tag = ' [witness]' if f.get('witness') else ''
            if f['kind'] == 'arena_escape':
                print(f'T{f["tier"]} arena_escape {f["glob"]}+0x{f["off1"]:x}: store={f["fn_store"]} read={f["fn_read"]} clear={f["clear_kind"]}{wit_tag}')
            elif f['kind'] == 'bailout_arena_leak':
                print(f'T{f["tier"]} bailout_arena_leak {f["glob"]}+0x{f["off1"]:x}: store={f["fn_store"]} read={f["fn_read"]} via={f["bail_callee"]} clear={f["clear_kind"]}')
            elif f['kind'] == 'nullable_alloc_rollback':
                print(f'T{f["tier"]} nullable_alloc_rollback {f["glob"]}+0x{f["off1"]:x}: init={f["fn_init"]} via={f["alloc_callee"]}')
            else:
                print(f'T{f["tier"]} bailout_init({f["pattern"]}) {f["glob"]}+0x{f["off1"]:x}/+0x{f["off2"]:x}: init={f["fn_init"]} shutdown={f["fn_shutdown"] or "-"} via={f["bail_callee"]}{wit_tag}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
