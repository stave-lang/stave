import json
import os
import struct
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL = os.path.join(HERE, '..', '..', 'A64Stave')
sys.path.insert(0, TOOL)
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import given as given_mod
import lifecycle
import lifecycle_corpus

RET = 0xd65f03c0
BL0 = 0x94000000
ADRP_X8 = 0x90000808
ADRP_X8_B = 0xf00007e8
MOV_X20_X8 = 0xaa0803f4
MOV_X9_0 = 0xd2800009
MOV_X9_1 = 0xd2800029
MOV_X1_1 = 0xd2800021
MOV_X1_0 = 0xd2800001
MOV_X2_16 = 0xd2800202
MOV_X0_X8 = 0xaa0803e0
STR_X0_X8 = 0xf9000100
STR_X9_X8 = 0xf9000109
STR_X9_X20_0 = 0xf9000289
STR_X9_X20_8 = 0xf9000689
STR_X0_X20_8 = 0xf9000680
STR_X9_X0_0 = 0xf9000009
LDR_X0_X8 = 0xf9400100
LDR_X9_X8 = 0xf9400109
LDR_X0_X8_8 = 0xf9400500
LDR_W0_X0 = 0xb9400000
CBZ_X0_8 = 0xb4000040
CBZ_X9_12 = 0xb4000069
CBNZ_X0_8 = 0xb5000040


def cbz(rt, delta_words, sf=1):
    return (sf << 31) | 0x34000000 | ((delta_words & 0x7ffff) << 5) | (rt & 31)


def cbnz(rt, delta_words, sf=1):
    return (sf << 31) | 0x35000000 | ((delta_words & 0x7ffff) << 5) | (rt & 31)


def b_cond(cond, delta_words):
    return 0x54000000 | ((delta_words & 0x7ffff) << 5) | (cond & 0xf)


def cmp_imm(rn, imm12, sf=1):
    return (sf << 31) | 0x7100001f | ((imm12 & 0xfff) << 10) | ((rn & 31) << 5)


def stp_pre(rt, rt2, rn, imm_bytes, sf=1):
    scale = 8 if sf else 4
    imm7 = (imm_bytes // scale) & 0x7f
    return (sf << 31) | 0x29800000 | (imm7 << 15) | ((rt2 & 31) << 10) | ((rn & 31) << 5) | (rt & 31)


def ldp_post(rt, rt2, rn, imm_bytes, sf=1):
    scale = 8 if sf else 4
    imm7 = (imm_bytes // scale) & 0x7f
    return (sf << 31) | 0x28c00000 | (imm7 << 15) | ((rt2 & 31) << 10) | ((rn & 31) << 5) | (rt & 31)


def movk(rd, imm16, hw=0, sf=1):
    return (sf << 31) | 0x72800000 | ((hw & 3) << 21) | ((imm16 & 0xffff) << 5) | (rd & 31)


def _ldst_size_code(size):
    return {1: 0, 2: 1, 4: 2, 8: 3}[size]


def str_imm(rt, rn, off_bytes, size=8):
    sc = _ldst_size_code(size)
    return (sc << 30) | 0x39000000 | (((off_bytes >> sc) & 0xfff) << 10) | ((rn & 31) << 5) | (rt & 31)


def ldr_imm(rt, rn, off_bytes, size=8):
    sc = _ldst_size_code(size)
    return (sc << 30) | 0x39400000 | (((off_bytes >> sc) & 0xfff) << 10) | ((rn & 31) << 5) | (rt & 31)

WRONG = []
COUNT = 0


def check(name, got, want):
    global COUNT
    COUNT += 1
    if got != want:
        WRONG.append(f'FAIL {name}: got {got!r}, want {want!r}')


def mk_elf_obj(path, funcs, data_syms=(), ext_syms=(), rels=(), data_relocs=()):
    """Build a minimal valid little-endian AArch64 ET_REL ELF object."""
    text = bytearray()
    sym_entries = [('', 0, 0, 0, 0)]
    text_rels = bytearray()
    data_buf = bytearray()
    data_rels = bytearray()

    sh_names = ['']

    def add_shname(s):
        idx = len(sh_names_buf)
        sh_names_buf.extend(s.encode() + b'\0')
        return idx

    strtab = bytearray(b'\0')

    def add_str(s):
        idx = len(strtab)
        strtab.extend(s.encode() + b'\0')
        return idx

    func_offs = {}
    for fname, words in funcs:
        off = len(text)
        func_offs[fname] = (off, 4 * len(words))
        for w in words:
            text.extend(struct.pack('<I', w))

    data_offs = {}
    for dname, size in data_syms:
        off = len(data_buf)
        data_offs[dname] = (off, size)
        data_buf.extend(b'\0' * size)

    sym_idx = {}
    for dname, (off, size) in data_offs.items():
        sym_idx[dname] = len(sym_entries)
        sym_entries.append((dname, (1 << 4) | 1, 2, off, size))
    for fname, (off, size) in func_offs.items():
        sym_idx[fname] = len(sym_entries)
        sym_entries.append((fname, (1 << 4) | 2, 1, off, size))
    for ename in ext_syms:
        if ename not in sym_idx:
            sym_idx[ename] = len(sym_entries)
            sym_entries.append((ename, (1 << 4) | 0, 0, 0, 0))

    for fname, word_idx, rkind, target, addend in rels:
        foff, _ = func_offs[fname]
        r_off = foff + 4 * word_idx
        r_info = (sym_idx[target] << 32) | rkind
        text_rels.extend(struct.pack('<QQq', r_off, r_info, addend))

    for data_off, rkind, target, addend in data_relocs:
        r_info = (sym_idx[target] << 32) | rkind
        data_rels.extend(struct.pack('<QQq', data_off, r_info, addend))

    symtab = bytearray()
    for name, info, shndx, val, size in sym_entries:
        noff = add_str(name) if name else 0
        symtab.extend(struct.pack('<IBBHQQ', noff, info, 0, shndx, val, size))

    sh_names_buf = bytearray(b'\0')
    n_text = add_shname('.text')
    n_data = add_shname('.data')
    n_sym = add_shname('.symtab')
    n_str = add_shname('.strtab')
    n_shstr = add_shname('.shstrtab')
    n_rtext = add_shname('.rela.text')
    n_rdata = add_shname('.rela.data')

    def align8(b):
        while len(b) % 8:
            b.append(0)

    hdr_size = 64
    cur = hdr_size
    off_text = cur
    cur += len(text)
    if cur % 8:
        pad = 8 - (cur % 8)
        text.extend(b'\0' * pad)
        cur += pad
    off_data = cur
    cur += len(data_buf)
    if cur % 8:
        pad = 8 - (cur % 8)
        data_buf.extend(b'\0' * pad)
        cur += pad
    off_sym = cur
    cur += len(symtab)
    off_str = cur
    cur += len(strtab)
    align8(strtab)
    off_shstr = off_sym + len(symtab) + len(strtab)
    cur = off_shstr + len(sh_names_buf)
    if cur % 8:
        pad = 8 - (cur % 8)
        sh_names_buf.extend(b'\0' * pad)
        cur += pad
    off_rtext = cur
    cur += len(text_rels)
    off_rdata = cur
    cur += len(data_rels)
    off_shdr = cur

    shdrs = [
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
        (n_text, 1, 6, 0, off_text, sum(4 * len(ws) for _, ws in funcs), 0, 0, 4, 0),
        (n_data, 1, 3, 0, off_data, sum(sz for _, sz in data_syms), 0, 0, 8, 0),
        (n_sym, 2, 0, 0, off_sym, len(symtab), 4, 1, 8, 24),
        (n_str, 3, 0, 0, off_str, len(strtab), 0, 0, 1, 0),
        (n_shstr, 3, 0, 0, off_shstr, len(sh_names_buf), 0, 0, 1, 0),
        (n_rtext, 4, 0x40, 0, off_rtext, len(text_rels), 3, 1, 8, 24),
        (n_rdata, 4, 0x40, 0, off_rdata, len(data_rels), 3, 2, 8, 24),
    ]

    ehdr = struct.pack(
        '<16sHHIQQQIHHHHHH',
        b'\x7fELF\x02\x01\x01' + b'\0' * 9,
        1, 183, 1, 0, 0, off_shdr, 0, 64, 0, 0, 64, len(shdrs), 5,
    )
    out = bytearray(ehdr)
    out.extend(text)
    out.extend(data_buf)
    out.extend(symtab)
    out.extend(strtab)
    out.extend(sh_names_buf)
    out.extend(text_rels)
    out.extend(data_rels)
    for sh in shdrs:
        out.extend(struct.pack('<IIQQQQIIQQ', *sh))
    with open(path, 'wb') as f:
        f.write(out)


def test_given():
    with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as f:
        json.dump({
            'my_arena_alloc': {'arena_alloc': 'req'},
            'my_arena_reset': {'arena_reset': 'req'},
            'my_bail': {'may_bailout': True},
            'my_shut': {'shutdown': True},
            'ext_mix': {
                'args': [{'ptr': 'u8', 'len': 1}, 'u64'],
                'ret': 'void',
                'contract': 'reads n bytes',
                'may_bailout': True,
            },
        }, f)
        path = f.name
    try:
        g = given_mod.Given()
        g.read([path])
        check('given arena_alloc', g.arena_alloc, {'my_arena_alloc': 'req'})
        check('given arena_reset', g.arena_reset, {'my_arena_reset': 'req'})
        check('given may_bailout', g.may_bailout, {'my_bail', 'ext_mix'})
        check('given shutdown', g.shutdown, {'my_shut'})
        check('given no spurious refused', g.refused, {})
        check('given keeps contract', 'ext_mix' in g.names, True)
    finally:
        os.unlink(path)


def test_bailout_propagation():
    bir = lifecycle.BinaryIR(funcs={
        'zend_bailout': lifecycle.FuncIR('zend_bailout', words=[BL0, RET], calls={0: 'siglongjmp'}),
        'zend_mm_safe_error': lifecycle.FuncIR('zend_mm_safe_error', words=[BL0, RET], calls={0: 'zend_bailout'}),
        '_emalloc': lifecycle.FuncIR('_emalloc', words=[CBZ_X0_8, BL0, RET], calls={1: 'zend_mm_safe_error'}),
        'die_hard': lifecycle.FuncIR('die_hard', words=[BL0, RET], calls={0: 'abort'}),
    })
    res = lifecycle.propagate_bailouts(bir)
    check('bailout always contains zend_bailout', 'zend_bailout' in res['always'], True)
    check('bailout always contains zend_mm_safe_error', 'zend_mm_safe_error' in res['always'], True)
    check('bailout always excludes _emalloc', '_emalloc' in res['always'], False)
    check('bailout may contains _emalloc', '_emalloc' in res['may'], True)
    check('bailout chain length', res['may']['_emalloc'][0], 3)
    check('bailout excludes abort caller', 'die_hard' in res['may'], False)


def test_arena_escape_twins():
    # Buggy: store_cache allocates from request arena and stores into g_cache; read_cache reads and derefs g_cache.
    bir_bad = lifecycle.BinaryIR(
        funcs={
            'store_cache': lifecycle.FuncIR(
                'store_cache', base_va=0x100000,
                words=[BL0, ADRP_X8, STR_X0_X8, RET],
                calls={0: '_emalloc'},
                rel_globs={1: ('page', 'g_cache', 0)},
            ),
            'read_cache': lifecycle.FuncIR(
                'read_cache', base_va=0x101000,
                words=[ADRP_X8_B, LDR_X0_X8, CBZ_X0_8, LDR_W0_X0, RET],
                rel_globs={0: ('page', 'g_cache', 0)},
            ),
        },
        global_sizes={'g_cache': 16},
    )
    rep_bad = lifecycle.analyze_binary(bir_bad, simulate=True)
    esc = [f for f in rep_bad['findings'] if f['kind'] == 'arena_escape']
    check('arena bad finds tier 1', [(f['tier'], f['glob'], f['fn_store'], f['fn_read']) for f in esc], [(1, 'g_cache', 'store_cache', 'read_cache')])
    check('arena bad has concrete witness', bool(esc and esc[0].get('witness')), True)
    if esc and esc[0].get('witness'):
        lean = lifecycle.emit_lean_witness(esc[0]['witness'], bir_bad, 't_arena')
        check('arena lean witness uses arenaUafChk', 'arenaUafChk' in lean and 'kernel_rfl' in lean, True)

    # Clean: rshutdown zeroes g_cache.
    bir_cleared = lifecycle.BinaryIR(
        funcs={
            **bir_bad.funcs,
            'ext_rshutdown': lifecycle.FuncIR(
                'ext_rshutdown', base_va=0x102000,
                words=[ADRP_X8, MOV_X9_0, STR_X9_X8, RET],
                rel_globs={0: ('page', 'g_cache', 0)},
            ),
        },
        global_sizes={'g_cache': 16},
    )
    rep_clr = lifecycle.analyze_binary(bir_cleared, simulate=False)
    check('arena cleared in rshutdown suppressed', [f for f in rep_clr['findings'] if f['kind'] == 'arena_escape'], [])

    # Clean: rshutdown calls memset(g_cache, 0, 16).
    bir_memset = lifecycle.BinaryIR(
        funcs={
            **bir_bad.funcs,
            'ext_rshutdown': lifecycle.FuncIR(
                'ext_rshutdown', base_va=0x102000,
                words=[ADRP_X8, MOV_X0_X8, MOV_X1_0, MOV_X2_16, BL0, RET],
                calls={4: 'memset'},
                rel_globs={0: ('page', 'g_cache', 0)},
            ),
        },
        global_sizes={'g_cache': 16},
    )
    rep_ms = lifecycle.analyze_binary(bir_memset, simulate=False)
    check('arena memset in rshutdown suppressed', [f for f in rep_ms['findings'] if f['kind'] == 'arena_escape'], [])

    # Clean: pemalloc(size, 1) persistent allocation.
    bir_persist = lifecycle.BinaryIR(
        funcs={
            'store_cache': lifecycle.FuncIR(
                'store_cache', base_va=0x100000,
                words=[MOV_X1_1, BL0, ADRP_X8, STR_X0_X8, RET],
                calls={1: 'pemalloc'},
                rel_globs={2: ('page', 'g_cache', 0)},
            ),
            'read_cache': bir_bad.funcs['read_cache'],
        },
        global_sizes={'g_cache': 16},
    )
    rep_p = lifecycle.analyze_binary(bir_persist, simulate=False)
    check('pemalloc persistent suppressed', [f for f in rep_p['findings'] if f['kind'] == 'arena_escape'], [])

    # Clean: temporary save/restore inside store_cache.
    bir_restore = lifecycle.BinaryIR(
        funcs={
            'store_cache': lifecycle.FuncIR(
                'store_cache', base_va=0x100000,
                words=[BL0, ADRP_X8, STR_X0_X8, MOV_X9_0, STR_X9_X8, RET],
                calls={0: '_emalloc'},
                rel_globs={1: ('page', 'g_cache', 0)},
            ),
            'read_cache': bir_bad.funcs['read_cache'],
        },
        global_sizes={'g_cache': 16},
    )
    rep_r = lifecycle.analyze_binary(bir_restore, simulate=False)
    check('save/restore suppressed', [f for f in rep_r['findings'] if f['kind'] == 'arena_escape'], [])

    # Clean: static rodata pointer stored into g_cache.
    bir_ro = lifecycle.BinaryIR(
        funcs={
            'store_cache': lifecycle.FuncIR(
                'store_cache', base_va=0x100000,
                words=[ADRP_X8, 0xaa0803e0, ADRP_X8, STR_X0_X8, RET],
                rel_globs={0: ('page', 'ro_str', 0), 2: ('page', 'g_cache', 0)},
            ),
            'read_cache': bir_bad.funcs['read_cache'],
        },
        global_sizes={'g_cache': 16},
        global_ro={'ro_str'},
    )
    rep_ro = lifecycle.analyze_binary(bir_ro, simulate=False)
    check('static rodata pointer suppressed', [f for f in rep_ro['findings'] if f['kind'] == 'arena_escape'], [])


def test_bailout_init_twins():
    # Buggy: sets g_mod.ready = 1, calls _emalloc (may_bailout), then sets g_mod.table;
    # setjmp catch invokes request_cleanup which checks g_mod.ready and derefs g_mod.table.
    bir_bad = lifecycle.BinaryIR(
        funcs={
            'zend_bailout': lifecycle.FuncIR('zend_bailout', words=[BL0, RET], calls={0: 'siglongjmp'}),
            '_emalloc': lifecycle.FuncIR('_emalloc', words=[CBZ_X0_8, BL0, RET], calls={1: 'zend_bailout'}),
            'mod_init': lifecycle.FuncIR(
                'mod_init', base_va=0x100000,
                words=[ADRP_X8, MOV_X20_X8, MOV_X9_1, STR_X9_X20_0, BL0, STR_X0_X20_8, RET],
                calls={4: '_emalloc'},
                rel_globs={0: ('page', 'g_mod', 0)},
            ),
            'request_loop': lifecycle.FuncIR(
                'request_loop', base_va=0x102000,
                words=[BL0, CBNZ_X0_8, RET, BL0, RET],
                calls={0: 'sigsetjmp', 3: 'request_cleanup'},
            ),
            'request_cleanup': lifecycle.FuncIR(
                'request_cleanup', base_va=0x101000,
                words=[ADRP_X8_B, LDR_X9_X8, CBZ_X9_12, LDR_X0_X8_8, LDR_W0_X0, RET],
                rel_globs={0: ('page', 'g_mod', 0)},
            ),
        },
        global_sizes={'g_mod': 16},
    )
    rep = lifecycle.analyze_binary(bir_bad, simulate=True)
    bails = [f for f in rep['findings'] if f['kind'] == 'bailout_init']
    check('bailout finds tier 1 split', [(f['tier'], f['pattern'], f['glob'], f['off1'], f['off2'], f['fn_init'], f['fn_shutdown']) for f in bails],
          [(1, 'split_fields_across_bailout', 'g_mod', 0, 8, 'mod_init', 'request_cleanup')])
    check('bailout has concrete witness', bool(bails and bails[0].get('witness')), True)
    if bails and bails[0].get('witness'):
        lean = lifecycle.emit_lean_witness(bails[0]['witness'], bir_bad, 't_bail')
        check('bailout lean witness uses bailoutInitChk', 'bailoutInitChk' in lean and 'kernel_rfl' in lean, True)

    # Buggy: free before bailout then clear.
    bir_free = lifecycle.BinaryIR(
        funcs={
            'zend_bailout': bir_bad.funcs['zend_bailout'],
            '_emalloc': bir_bad.funcs['_emalloc'],
            'reset_mod': lifecycle.FuncIR(
                'reset_mod', base_va=0x100000,
                words=[ADRP_X8, MOV_X20_X8, LDR_X0_X8, BL0, BL0, MOV_X9_0, STR_X9_X20_0, RET],
                calls={3: 'efree', 4: '_emalloc'},
                rel_globs={0: ('page', 'g_mod', 0)},
            ),
        },
        global_sizes={'g_mod': 16},
    )
    rep_f = lifecycle.analyze_binary(bir_free, simulate=False)
    check('free_before_bailout detected', [f['pattern'] for f in rep_f['findings'] if f['kind'] == 'bailout_init'], ['free_before_bailout'])

    # Clean: allocates before writing g_mod.table and g_mod.ready.
    bir_ok = lifecycle.BinaryIR(
        funcs={
            'zend_bailout': bir_bad.funcs['zend_bailout'],
            '_emalloc': bir_bad.funcs['_emalloc'],
            'mod_init': lifecycle.FuncIR(
                'mod_init', base_va=0x100000,
                words=[ADRP_X8, MOV_X20_X8, BL0, STR_X0_X20_8, MOV_X9_1, STR_X9_X20_0, RET],
                calls={2: '_emalloc'},
                rel_globs={0: ('page', 'g_mod', 0)},
            ),
            'request_loop': bir_bad.funcs['request_loop'],
            'request_cleanup': bir_bad.funcs['request_cleanup'],
        },
        global_sizes={'g_mod': 16},
    )
    rep_ok = lifecycle.analyze_binary(bir_ok, simulate=False)
    check('alloc-before-publish suppressed', [f for f in rep_ok['findings'] if f['kind'] == 'bailout_init'], [])

    # Clean: unrelated fields with no shutdown reader coupling.
    bir_uncoupled = lifecycle.BinaryIR(
        funcs={
            'zend_bailout': bir_bad.funcs['zend_bailout'],
            '_emalloc': bir_bad.funcs['_emalloc'],
            'mod_init': bir_bad.funcs['mod_init'],
        },
        global_sizes={'g_mod': 16},
    )
    rep_u = lifecycle.analyze_binary(bir_uncoupled, simulate=False)
    check('uncoupled split suppressed', [f for f in rep_u['findings'] if f['kind'] == 'bailout_init'], [])


def test_elf_roundtrip():
    with tempfile.TemporaryDirectory() as td:
        path = os.path.join(td, 'mini.o')
        mk_elf_obj(
            path,
            funcs=[
                ('store_cache', [BL0, ADRP_X8, STR_X0_X8, RET]),
                ('read_cache', [ADRP_X8_B, LDR_X0_X8, CBZ_X0_8, LDR_W0_X0, RET]),
            ],
            data_syms=[('g_cache', 16)],
            ext_syms=['_emalloc'],
            rels=[
                ('store_cache', 0, lifecycle.CALL26, '_emalloc', 0),
                ('store_cache', 1, lifecycle.ADR_PREL_PG_HI21, 'g_cache', 0),
                ('store_cache', 2, 286, 'g_cache', 0),
                ('read_cache', 0, lifecycle.ADR_PREL_PG_HI21, 'g_cache', 0),
                ('read_cache', 1, 286, 'g_cache', 0),
            ],
        )
        bir = lifecycle.extract_binary([path])
        rep = lifecycle.analyze_binary(bir, simulate=True)
        esc = [f for f in rep['findings'] if f['kind'] == 'arena_escape']
        check('elf roundtrip finds arena escape', [(f['tier'], f['glob'], f['fn_store'], f['fn_read']) for f in esc], [(1, 'g_cache', 'store_cache', 'read_cache')])
        check('elf roundtrip produces witness', bool(esc and esc[0].get('witness')), True)


def test_struct_hop_escape():
    # Allocate before loading g_ctx into caller-saved x9 so x9 survives _emalloc.
    bir_bad = lifecycle.BinaryIR(
        funcs={
            'store_hop': lifecycle.FuncIR(
                'store_hop', base_va=0x100000,
                words=[BL0, ADRP_X8, ldr_imm(9, 8, 0), str_imm(0, 9, 8), RET],
                calls={0: '_emalloc'},
                rel_globs={1: ('page', 'g_ctx', 0)},
            ),
            'read_hop': lifecycle.FuncIR(
                'read_hop', base_va=0x101000,
                words=[ADRP_X8_B, ldr_imm(9, 8, 0), ldr_imm(0, 9, 8), LDR_W0_X0, RET],
                rel_globs={0: ('page', 'g_ctx', 0)},
            ),
        },
        global_sizes={'g_ctx': 16},
    )
    rep_bad = lifecycle.analyze_binary(bir_bad, simulate=False)
    esc = [f for f in rep_bad['findings'] if f['kind'] == 'arena_escape']
    check('struct hop arena escape tier 1',
          [(f['tier'], f['glob'], f['off1'], f['fn_store'], f['fn_read']) for f in esc],
          [(1, '*g_ctx+0x0', 8, 'store_hop', 'read_hop')])

    bir_ok = lifecycle.BinaryIR(
        funcs={
            **bir_bad.funcs,
            'ext_rshutdown': lifecycle.FuncIR(
                'ext_rshutdown', base_va=0x102000,
                words=[ADRP_X8, ldr_imm(9, 8, 0), MOV_X1_0, str_imm(1, 9, 8), RET],
                rel_globs={0: ('page', 'g_ctx', 0)},
            ),
        },
        global_sizes={'g_ctx': 16},
    )
    rep_ok = lifecycle.analyze_binary(bir_ok, simulate=False)
    check('struct hop cleared in rshutdown suppressed',
          [f for f in rep_ok['findings'] if f['kind'] == 'arena_escape'], [])


def test_bailout_arena_leak():
    base_funcs = {
        'zend_bailout': lifecycle.FuncIR('zend_bailout', words=[BL0, RET], calls={0: 'siglongjmp'}),
        '_emalloc': lifecycle.FuncIR('_emalloc', words=[cbz(0, 2), BL0, RET], calls={1: 'zend_bailout'}),
        'safe_helper': lifecycle.FuncIR('safe_helper', words=[RET]),
        'read_cache': lifecycle.FuncIR(
            'read_cache', base_va=0x101000,
            words=[ADRP_X8_B, LDR_X0_X8, cbz(0, 2), LDR_W0_X0, RET],
            rel_globs={0: ('page', 'g_cache', 0)},
        ),
    }
    bir_bad = lifecycle.BinaryIR(
        funcs={
            **base_funcs,
            'temp_store': lifecycle.FuncIR(
                'temp_store', base_va=0x100000,
                words=[BL0, ADRP_X8, str_imm(0, 8, 0), BL0, ADRP_X8, MOV_X9_0, str_imm(9, 8, 0), RET],
                calls={0: '_emalloc', 3: '_emalloc'},
                rel_globs={1: ('page', 'g_cache', 0), 4: ('page', 'g_cache', 0)},
            ),
        },
        global_sizes={'g_cache': 16},
    )
    rep_bad = lifecycle.analyze_binary(bir_bad, simulate=False)
    leaks = [f for f in rep_bad['findings'] if f['kind'] == 'bailout_arena_leak']
    check('bailout arena leak detected',
          [(f['tier'], f['glob'], f['fn_store'], f['fn_read']) for f in leaks],
          [(2, 'g_cache', 'temp_store', 'read_cache')])

    bir_ok = lifecycle.BinaryIR(
        funcs={
            **base_funcs,
            'temp_store': lifecycle.FuncIR(
                'temp_store', base_va=0x100000,
                words=[BL0, ADRP_X8, str_imm(0, 8, 0), BL0, ADRP_X8, MOV_X9_0, str_imm(9, 8, 0), RET],
                calls={0: '_emalloc', 3: 'safe_helper'},
                rel_globs={1: ('page', 'g_cache', 0), 4: ('page', 'g_cache', 0)},
            ),
        },
        global_sizes={'g_cache': 16},
    )
    rep_ok = lifecycle.analyze_binary(bir_ok, simulate=False)
    check('temp store without bailout clean',
          [f for f in rep_ok['findings'] if f['kind'] in ('arena_escape', 'bailout_arena_leak')], [])


def test_cond_req_branch_aware():
    read_fn = lifecycle.FuncIR(
        'read_cache', base_va=0x101000,
        words=[ADRP_X8_B, LDR_X0_X8, cbz(0, 2), LDR_W0_X0, RET],
        rel_globs={0: ('page', 'g_cache', 0)},
    )
    # Fallthrough of cbz x1 implies x1 != 0, so pemalloc resolves to PERSIST.
    bir_persist = lifecycle.BinaryIR(
        funcs={
            'store_persist': lifecycle.FuncIR(
                'store_persist', base_va=0x100000,
                words=[cbz(1, 5), BL0, ADRP_X8, str_imm(0, 8, 0), RET, RET],
                calls={1: 'pemalloc'},
                rel_globs={2: ('page', 'g_cache', 0)},
            ),
            'read_cache': read_fn,
        },
        global_sizes={'g_cache': 16},
    )
    rep_p = lifecycle.analyze_binary(bir_persist, simulate=False)
    check('cond_req nonzero branch suppressed',
          [f for f in rep_p['findings'] if f['kind'] == 'arena_escape'], [])

    # Fallthrough of cbnz x1 implies x1 == 0, so pemalloc resolves to request arena.
    bir_req = lifecycle.BinaryIR(
        funcs={
            'store_persist': lifecycle.FuncIR(
                'store_persist', base_va=0x100000,
                words=[cbnz(1, 5), BL0, ADRP_X8, str_imm(0, 8, 0), RET, RET],
                calls={1: 'pemalloc'},
                rel_globs={2: ('page', 'g_cache', 0)},
            ),
            'read_cache': read_fn,
        },
        global_sizes={'g_cache': 16},
    )
    rep_r = lifecycle.analyze_binary(bir_req, simulate=False)
    esc = [f for f in rep_r['findings'] if f['kind'] == 'arena_escape']
    check('cond_req zero branch detected',
          [(f['tier'], f['glob'], f['fn_store'], f['fn_read']) for f in esc],
          [(1, 'g_cache', 'store_persist', 'read_cache')])


def test_split_null_checked_suppression():
    bir = lifecycle.BinaryIR(
        funcs={
            'zend_bailout': lifecycle.FuncIR('zend_bailout', words=[BL0, RET], calls={0: 'siglongjmp'}),
            '_emalloc': lifecycle.FuncIR('_emalloc', words=[cbz(0, 2), BL0, RET], calls={1: 'zend_bailout'}),
            'mod_init': lifecycle.FuncIR(
                'mod_init', base_va=0x100000,
                words=[ADRP_X8, MOV_X20_X8, MOV_X9_1, str_imm(9, 20, 0), BL0, str_imm(0, 20, 8), RET],
                calls={4: '_emalloc'},
                rel_globs={0: ('page', 'g_mod', 0)},
            ),
            'request_loop': lifecycle.FuncIR(
                'request_loop', base_va=0x102000,
                words=[BL0, cbnz(0, 2), RET, BL0, RET],
                calls={0: 'sigsetjmp', 3: 'safe_shutdown'},
            ),
            'safe_shutdown': lifecycle.FuncIR(
                'safe_shutdown', base_va=0x101000,
                words=[ADRP_X8_B, ldr_imm(9, 8, 0), cbz(9, 4), ldr_imm(0, 8, 8), cbz(0, 2), LDR_W0_X0, RET],
                rel_globs={0: ('page', 'g_mod', 0)},
            ),
        },
        global_sizes={'g_mod': 16},
    )
    rep = lifecycle.analyze_binary(bir, simulate=False)
    check('known-zero off2 with null-checked shutdown suppressed',
          [f for f in rep['findings'] if f['kind'] == 'bailout_init'], [])


def test_nullable_alloc_rollback():
    shut = lifecycle.FuncIR(
        'mod_shutdown', base_va=0x101000,
        words=[ADRP_X8_B, ldr_imm(9, 8, 0), cbz(9, 3), ldr_imm(0, 8, 8), LDR_W0_X0, RET],
        rel_globs={0: ('page', 'g_mod', 0)},
    )
    bir_bad = lifecycle.BinaryIR(
        funcs={
            'bad_init': lifecycle.FuncIR(
                'bad_init', base_va=0x100000,
                words=[ADRP_X8, MOV_X20_X8, MOV_X9_1, str_imm(9, 20, 0), BL0, cbz(0, 3), str_imm(0, 20, 8), RET, RET],
                calls={4: 'malloc'},
                rel_globs={0: ('page', 'g_mod', 0)},
            ),
            'mod_shutdown': shut,
        },
        global_sizes={'g_mod': 16},
    )
    rep_bad = lifecycle.analyze_binary(bir_bad, simulate=False)
    nr = [f for f in rep_bad['findings'] if f['kind'] == 'nullable_alloc_rollback']
    check('nullable_alloc_rollback tier 1 detected',
          [(f['tier'], f['glob']) for f in nr], [(1, 'g_mod')])

    bir_ok = lifecycle.BinaryIR(
        funcs={
            'ok_init': lifecycle.FuncIR(
                'ok_init', base_va=0x100000,
                words=[
                    ADRP_X8, MOV_X20_X8, MOV_X9_1, str_imm(9, 20, 0), BL0,
                    cbz(0, 3), str_imm(0, 20, 8), RET,
                    MOV_X9_0, str_imm(9, 20, 0), RET,
                ],
                calls={4: 'malloc'},
                rel_globs={0: ('page', 'g_mod', 0)},
            ),
            'mod_shutdown': shut,
        },
        global_sizes={'g_mod': 16},
    )
    rep_ok = lifecycle.analyze_binary(bir_ok, simulate=False)
    check('nullable_alloc_rollback rolled back suppressed',
          [f for f in rep_ok['findings'] if f['kind'] == 'nullable_alloc_rollback'], [])


def test_expanded_simulator():
    bir = lifecycle.BinaryIR(
        funcs={
            'store_sim': lifecycle.FuncIR(
                'store_sim', base_va=0x100000,
                words=[
                    stp_pre(29, 30, 31, -16),
                    MOV_X9_1,
                    movk(9, 0x0002, hw=1),
                    cmp_imm(9, 0),
                    b_cond(0, 4),
                    BL0,
                    ADRP_X8,
                    str_imm(0, 8, 0),
                    ldp_post(29, 30, 31, 16),
                    RET,
                ],
                calls={5: '_emalloc'},
                rel_globs={6: ('page', 'g_cache', 0)},
            ),
            'read_sim': lifecycle.FuncIR(
                'read_sim', base_va=0x101000,
                words=[
                    stp_pre(29, 30, 31, -16),
                    ADRP_X8_B,
                    ldr_imm(0, 8, 0),
                    cmp_imm(0, 0),
                    b_cond(0, 2),
                    ldr_imm(0, 0, 0, size=4),
                    ldp_post(29, 30, 31, 16),
                    RET,
                ],
                rel_globs={1: ('page', 'g_cache', 0)},
            ),
        },
        global_sizes={'g_cache': 16},
    )
    rep = lifecycle.analyze_binary(bir, simulate=True)
    esc = [f for f in rep['findings'] if f['kind'] == 'arena_escape']
    check('expanded simulator finds arena escape',
          [(f['tier'], f['glob'], f['fn_store'], f['fn_read']) for f in esc],
          [(1, 'g_cache', 'store_sim', 'read_sim')])
    check('expanded simulator produces witness', bool(esc and esc[0].get('witness')), True)


def test_lifecycle_corpus():
    with tempfile.TemporaryDirectory() as td:
        manifest = lifecycle_corpus.generate(td)
        twins = manifest['twins']
        check('corpus has 7 twin pairs', len(twins), 7)
        check('corpus twin names unique', len({t['name'] for t in twins}), 7)
        required_keys = {'name', 'kind', 'bad_path', 'ok_path', 'bad_fn', 'ok_fn'}
        all_ok = all(
            required_keys.issubset(t.keys())
            and os.path.isfile(t['bad_path']) and os.path.getsize(t['bad_path']) > 0
            and os.path.isfile(t['ok_path']) and os.path.getsize(t['ok_path']) > 0
            for t in twins
        )
        check('corpus twin files present and non-empty', all_ok, True)
        g = given_mod.Given()
        g.read([manifest['given_path']])
        check('corpus given.json valid', (g.refused, 'req_alloc' in g.arena_alloc, 'may_bail' in g.may_bailout), ({}, True, True))
        with open(manifest['harness_path']) as f:
            harness = f.read()
        check('corpus harness.c non-empty with setjmp and mprotect',
              bool(harness) and 'setjmp' in harness and 'mprotect' in harness, True)


def test_free_cleared_before_bailout_and_filters():
    bir = lifecycle.BinaryIR(
        funcs={
            'zend_bailout': lifecycle.FuncIR('zend_bailout', words=[BL0, RET], calls={0: 'siglongjmp'}),
            '_emalloc': lifecycle.FuncIR('_emalloc', words=[CBZ_X0_8, BL0, RET], calls={1: 'zend_bailout'}),
            'safe_reset_mod': lifecycle.FuncIR(
                'safe_reset_mod', base_va=0x100000,
                words=[ADRP_X8, MOV_X20_X8, LDR_X0_X8, BL0, MOV_X9_0, STR_X9_X20_0, BL0, STR_X0_X20_8, RET],
                calls={3: 'efree', 6: '_emalloc'},
                rel_globs={0: ('page', 'g_mod', 0)},
            ),
        },
        global_sizes={'g_mod': 16},
    )
    rep = lifecycle.analyze_binary(bir, simulate=False)
    check('free cleared before bailout suppressed',
          [f for f in rep['findings'] if f['kind'] == 'bailout_init' and f['pattern'] == 'free_before_bailout'], [])

    fake_report = {
        'req_allocs': {'_emalloc': 'request'},
        'cond_req': {},
        'findings': [
            {'kind': 'bailout_init', 'tier': 1, 'glob': 'g_mod', 'bail_chain': ['_emalloc', 'zend_bailout']},
            {'kind': 'bailout_init', 'tier': 1, 'glob': 'g_mod', 'bail_chain': ['zend_throw_error', 'zend_bailout']},
            {'kind': 'arena_escape', 'tier': 1, 'glob': 'g_cache', 'witness': {'kind': 'arena_uaf'}},
        ],
    }
    check('filter kind+oom_only',
          len(lifecycle.filter_findings(fake_report, kinds=['bailout_init'], oom_only=True)), 1)
    check('filter glob',
          len(lifecycle.filter_findings(fake_report, globs=['g_cache'])), 1)
    check('filter confirmed_only',
          len(lifecycle.filter_findings(fake_report, confirmed_only=True)), 1)


def test_multi_obj_section_glob_isolation():
    class FakeElf:
        syms = [
            ('', 0, 0, 0, 0),
            ('.bss', 3, 1, 0, 8),
            ('g_shared', 1, 1, 8, 8),
        ]
        def section(self, sec):
            return '.bss'
        def is_writable_sec(self, sec):
            return True

    elf = FakeElf()
    check('anon bss isolated with obj_tag',
          (lifecycle._canon_glob(elf, 1, 0, 'a.o')[0], lifecycle._canon_glob(elf, 1, 0, 'b.o')[0]),
          ('a.o:.bss+0x0', 'b.o:.bss+0x0'))
    check('anon bss default unqualified', lifecycle._canon_glob(elf, 1, 0)[0], '.bss+0x0')
    check('named global stays unqualified', lifecycle._canon_glob(elf, 2, 0, 'a.o')[0], 'g_shared')


def test_req_alloc_not_nullable():
    bir = lifecycle.BinaryIR(
        funcs={
            'wrap_req': lifecycle.FuncIR(
                'wrap_req', words=[cbz(0, 3), BL0, RET, MOV_X9_0, 0xaa0903e0, RET], calls={1: '_emalloc'},
            ),
            'wrap_malloc': lifecycle.FuncIR(
                'wrap_malloc', words=[cbz(0, 3), BL0, RET, MOV_X9_0, 0xaa0903e0, RET], calls={1: 'malloc'},
            ),
        }
    )
    info = lifecycle.propagate_allocators(bir)
    check('req alloc wrapper not nullable', 'wrap_req' in info['nullable_allocs'], False)
    check('malloc wrapper is nullable', 'wrap_malloc' in info['nullable_allocs'], True)
    check('reallocarray in persist allocs', 'reallocarray' in info['persist_allocs'], True)


def test_clears_arg_dtor_suppresses_escape():
    bir = lifecycle.BinaryIR(
        funcs={
            'slot_dtor': lifecycle.FuncIR('slot_dtor', words=[MOV_X9_0, str_imm(9, 0, 16), RET]),
            'store_slot': lifecycle.FuncIR(
                'store_slot', base_va=0x100000,
                words=[ADRP_X8, MOV_X20_X8, BL0, str_imm(0, 20, 16), RET],
                calls={2: '_emalloc'}, rel_globs={0: ('page', 'g_state', 0)},
            ),
            'read_slot': lifecycle.FuncIR(
                'read_slot', base_va=0x100800,
                words=[ADRP_X8, ldr_imm(0, 8, 16), LDR_W0_X0, RET],
                rel_globs={0: ('page', 'g_state', 0)},
            ),
            'ext_rshutdown': lifecycle.FuncIR(
                'ext_rshutdown', base_va=0x101000,
                words=[ADRP_X8, MOV_X0_X8, BL0, RET],
                calls={2: 'slot_dtor'}, rel_globs={0: ('page', 'g_state', 0)},
            ),
        },
        global_sizes={'g_state': 32},
    )
    rep = lifecycle.analyze_binary(bir, simulate=False)
    check('clears_arg dtor in rshutdown suppresses escape',
          [f for f in rep['findings'] if f['kind'] == 'arena_escape'], [])


def test_parent_clear_covers_deref_child():
    def mk_bir(clear_parent):
        shut_words = [ADRP_X8, MOV_X9_0, STR_X9_X8, RET] if clear_parent else [RET]
        return lifecycle.BinaryIR(
            funcs={
                'store_child': lifecycle.FuncIR(
                    'store_child', base_va=0x100000,
                    words=[ADRP_X8, LDR_X9_X8, 0xaa0903f4, BL0, str_imm(0, 20, 8), RET],
                    calls={3: '_emalloc'}, rel_globs={0: ('page', 'g_ctx', 0)},
                ),
                'read_child': lifecycle.FuncIR(
                    'read_child', base_va=0x100800,
                    words=[ADRP_X8, LDR_X9_X8, ldr_imm(0, 9, 8), LDR_W0_X0, RET],
                    rel_globs={0: ('page', 'g_ctx', 0)},
                ),
                'ext_rshutdown': lifecycle.FuncIR(
                    'ext_rshutdown', base_va=0x101000,
                    words=shut_words,
                    rel_globs={0: ('page', 'g_ctx', 0)} if clear_parent else {},
                ),
            },
            global_sizes={'g_ctx': 16},
        )
    check('parent cleared suppresses deref child escape',
          [f for f in lifecycle.analyze_binary(mk_bir(True), simulate=False)['findings'] if f['kind'] == 'arena_escape'], [])
    check('parent uncleared keeps deref child escape',
          len([f for f in lifecycle.analyze_binary(mk_bir(False), simulate=False)['findings'] if f['kind'] == 'arena_escape']), 1)


def test_uncond_rinit_suppresses_non_shutdown_only():
    def mk_bir(cond_rinit, reader_name):
        rinit_words = [cbz(0, 4), ADRP_X8, MOV_X9_0, STR_X9_X8, RET] if cond_rinit else [ADRP_X8, MOV_X9_0, STR_X9_X8, RET]
        rinit_rel = {1: ('page', 'g_slot', 0)} if cond_rinit else {0: ('page', 'g_slot', 0)}
        return lifecycle.BinaryIR(
            funcs={
                'request_init': lifecycle.FuncIR('request_init', base_va=0x100000, words=rinit_words, rel_globs=rinit_rel),
                'store_slot': lifecycle.FuncIR(
                    'store_slot', base_va=0x100400,
                    words=[ADRP_X8, MOV_X20_X8, BL0, str_imm(0, 20, 0), RET],
                    calls={2: '_emalloc'}, rel_globs={0: ('page', 'g_slot', 0)},
                ),
                reader_name: lifecycle.FuncIR(
                    reader_name, base_va=0x100800,
                    words=[ADRP_X8, LDR_X0_X8, LDR_W0_X0, RET],
                    rel_globs={0: ('page', 'g_slot', 0)},
                ),
            },
            global_sizes={'g_slot': 16},
        )
    check('uncond rinit suppresses non-shutdown reader',
          [f for f in lifecycle.analyze_binary(mk_bir(False, 'read_fn'), simulate=False)['findings'] if f['kind'] == 'arena_escape'], [])
    check('cond rinit does not suppress reader',
          len([f for f in lifecycle.analyze_binary(mk_bir(True, 'read_fn'), simulate=False)['findings'] if f['kind'] == 'arena_escape']), 1)
    check('uncond rinit does not suppress shutdown reader',
          len([f for f in lifecycle.analyze_binary(mk_bir(False, 'ext_rshutdown'), simulate=False)['findings'] if f['kind'] == 'arena_escape']), 1)


def main():
    test_given()
    test_bailout_propagation()
    test_arena_escape_twins()
    test_bailout_init_twins()
    test_elf_roundtrip()
    test_struct_hop_escape()
    test_bailout_arena_leak()
    test_cond_req_branch_aware()
    test_split_null_checked_suppression()
    test_nullable_alloc_rollback()
    test_expanded_simulator()
    test_lifecycle_corpus()
    test_free_cleared_before_bailout_and_filters()
    test_multi_obj_section_glob_isolation()
    test_req_alloc_not_nullable()
    test_clears_arg_dtor_suppresses_escape()
    test_parent_clear_covers_deref_child()
    test_uncond_rinit_suppresses_non_shutdown_only()
    print(f'{COUNT} cases, {len(WRONG)} wrong', *WRONG, sep='\n' if WRONG else ' ')
    sys.exit(bool(WRONG))


if __name__ == '__main__':
    main()
