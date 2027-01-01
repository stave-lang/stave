import json
import os
import struct
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL = os.path.join(HERE, '..', '..', 'A64Stave')
sys.path.insert(0, TOOL)

import given as given_mod
import lifecycle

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


def main():
    test_given()
    test_bailout_propagation()
    test_arena_escape_twins()
    test_bailout_init_twins()
    test_elf_roundtrip()
    print(f'{COUNT} cases, {len(WRONG)} wrong', *WRONG, sep='\n' if WRONG else ' ')
    sys.exit(bool(WRONG))


if __name__ == '__main__':
    main()
