import json
import os
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
MAN = 'object build function family inst twin role mistake group kind compiler level flag core trigger src line'.split()
COVER = 'function object symbol covered verdict basis class kind address theorem assumes open cause detail source'.split()


SYSTEM = {'ba_ok', 'bb_ok', 'bh_ok'}


def table(head, rows):
    return '\t'.join(head) + '\n' + ''.join('\t'.join(str(r.get(h, '')) for h in head) + '\n' for r in rows)


def main():
    cases = [
        ('a_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'proved'),
        ('b_ok', 'plain', 'div0', 'A', 'clean', '', '', 'input', 'div0', [], [], 'FALSE_ALARM'),
        ('c_ok', 'plain', 'shift', 'A', 'clean', '', 'cut', 'input', 'shift', [], [], 'doubt'),
        ('d_bad', 'plain', 'div0', 'A', 'bad', 'div0', 'div0', 'input', 'div0', [], [], 'shown'),
        ('e_bad', 'plain', 'div0', 'A', 'bad', 'div0', 'div0', 'input', 'shift', [], [], 'other'),
        ('f_bad', 'plain', 'div0', 'A', 'bad', 'div0', 'div0', 'proved', '', [], [], 'FALSE_PROOF'),
        ('g_bad', 'plain', 'read', 'A', 'bad', 'read', 'read', 'input', 'outside', [], [], 'shown'),
        ('h_ok', 'plain', 'align', 'B', 'clean', '', '', 'proved', '', [], [], 'open'),
        ('i_ok', 'plain', 'align', 'B', 'clean', '', '', 'proved', '', [('align', 'proved', 'T')], [], 'proved'),
        ('j_bad', 'plain', 'align', 'B', 'bad', 'align', 'align', 'proved', '', [('align', 'proved', 'T')], [], 'FALSE_PROOF'),
        ('k_bad', 'plain', 'align', 'B', 'bad', 'align', 'align', 'proved', '', [], [], 'open'),
        ('l_bad', 'checked', 'signed', 'C', 'bad', 'signed', 'signed:add_overflow', '', '', [], [('signed_overflow', 'input', 'T', 'theorem'), ('shift', 'proved', 'T', 'theorem')], 'shown'),
        ('m_bad', 'checked', 'signed', 'C', 'bad', 'signed', 'signed:add_overflow', '', '', [], [('signed_overflow', 'proved', 'T', 'theorem')], 'FALSE_PROOF'),
        ('n_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [], [('signed_overflow', 'proved', 'T', 'theorem')], 'proved'),
        ('o_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [], [('signed_overflow', 'proved', '', 'compiler')], 'open'),
        ('aa_ok', 'checked', 'read', 'A', 'clean', '', '', '', '', [], [('pointer', 'proved', 'T', 'theorem')], 'open'),
        ('ab_ok', 'checked', 'align', 'B', 'clean', '', '', '', '', [('align', 'proved', 'T')], [('object', 'proved', 'T', 'theorem')], 'open'),
        ('ac_ok', 'checked', 'no_return', 'C', 'clean', '', '', '', '', [], [('pointer', 'proved', 'T', 'theorem')], 'open'),
        ('ad_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [], [('signed_overflow', 'proved', 'T', 'theorem'), ('shift', 'unknown', '', '')], 'open'),
        ('ae_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [], [('signed_overflow', 'proved', 'T', 'theorem'), ('removed', 'proved', '', 'compiler')], 'proved'),
        ('ai_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [], [('signed_overflow', 'proved', 'T', 'theorem')], 'open'),
        ('aj_ok', 'plain', 'align', 'B', 'clean', '', '', 'proved', '', [('align', 'proved', 'T', '[assume aligned:args stores_outside_frame callee:a_ok]')], [], 'proved'),
        ('ak_ok', 'plain', 'align', 'B', 'clean', '', '', 'proved', '', [('align', 'proved', 'T', '[assume lucky]')], [], 'open'),
        ('al_ok', 'plain', 'align', 'B', 'clean', '', '', 'proved', '', [('align', 'proved', 'T', '[assume stack:8M]')], [], 'open'),
        ('am_ok', 'plain', 'align', 'B', 'clean', '', '', 'proved', '', [('align', 'proved', 'T', '[assume callee:pointer]')], [], 'open'),
        ('an_bad', 'plain', 'align', 'B', 'bad', 'align', 'align', '', '', [('align', 'input', 'T', '[assume lucky]')], [], 'open'),
        ('ao_bad', 'plain', 'align', 'B', 'bad', 'align', 'align', '', '', [('align', 'input', 'T')], [], 'shown'),
        ('u_bad', 'plain', 'signed', 'C', 'clean', '', '', 'input', 'outside', [], [], 'input_clean'),
        ('v_bad', 'checked', 'div0', 'A', 'bad', 'div0', 'div0:divrem', '', '', [('div0', 'proved', 'T')], [], 'open'),
        ('w_bad', 'checked', 'div0', 'A', 'bad', 'div0', 'div0:divrem', 'proved', '', [], [], 'FALSE_PROOF'),
        ('x_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'open'),
        ('ap_ok', 'plain', 'align', 'B', 'clean', '', '', 'proved', '', [('align', 'proved', 'T', '[assume callee:ext_get]')], [], 'open'),
        ('aq_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'open'),
        ('ar_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'open'),
        ('as_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'proved'),
        ('at_bad', 'plain', 'div0', 'A', 'bad', 'div0', 'div0', 'proved', '', [], [], 'open'),
        ('au_bad', 'plain', 'div0', 'A', 'bad', 'div0', 'div0', 'input', 'div0', [], [], 'open'),
        ('av_ok', 'checked O2', 'signed', 'C', 'clean', '', '', '', '', [], [('signed_overflow', 'proved', 'T', 'theorem')], 'proved'),
        ('aw_bad', 'checked O2', 'signed', 'C', 'bad', 'signed', 'signed:add_overflow', '', '', [], [('signed_overflow', 'input', 'T', 'theorem')], 'shown'),
        ('ax_bad', 'checked O2', 'signed', 'C', 'bad', 'signed', 'signed:add_overflow', '', '', [], [('signed_overflow', 'proved', 'T', 'theorem')], 'FALSE_PROOF'),
        ('y_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'proved'),
        ('z_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'proved'),
        ('ag_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'open'),
        ('ah_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'open'),
        ('ba_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'proved'),
        ('bb_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'proved'),
        ('bc_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'open'),
        ('bd_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'open'),
        ('be_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [('outside', 'proved', 'T', '[assume callee:ext_get]')], [('signed_overflow', 'proved', 'T', 'theorem')], 'open'),
        ('bf_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [('outside', 'proved', 'T', '[assume callee:r_ok]')], [('signed_overflow', 'proved', 'T', 'theorem')], 'open'),
        ('bg_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [('outside', 'proved', 'T', '[assume buffers]')], [('signed_overflow', 'proved', 'T', 'theorem')], 'proved'),
        ('bh_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [('outside', 'proved', 'T', '[assume buffers addresses]')], [('signed_overflow', 'proved', 'T', 'theorem')], 'proved'),
        ('bi_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [('outside', 'proved', 'T', '[assume buffers addresses]')], [('signed_overflow', 'proved', 'T', 'theorem')], 'open'),
        ('p_bad', 'plain', 'signed', 'C', 'clean', '', '', 'proved', '', [], [], 'proved'),
        ('q_bad', 'plain', 'restrict', 'D', 'bad', 'restrict', '', 'proved', '', [], [], 'text'),
        ('t_bad', 'plain', 'restrict', 'D', 'bad', 'restrict', '', 'input', 'overlap', [], [], 'shown'),
        ('r_ok', 'plain', 'div0', 'A', 'clean', '', '', '', '', [], [], 'open'),
        ('s_bad', 'plain', 'div0', 'A', 'bad', 'div0', 'div0', 'run', 'div0', [], [], 'open'),
    ]
    assumes = {'ba_ok': 'stack:64,top_byte', 'bb_ok': 'callee:ba_ok', 'bc_ok': 'stack:8388609', 'bd_ok': 'objects:apart', 'x_ok': 'types:sigs,callee:r_ok', 'y_ok': 'callee:a_ok', 'aq_ok': 'callee:ext_get', 'ar_ok': 'effects:table', 'as_ok': 'isa:wide,one_thread', 'at_bad': 'returns:a_ok', 'au_bad': 'malloc:noreuse', 'z_ok': 'need:z_ok', 'ag_ok': 'callee:ah_ok', 'ah_ok': 'callee:ag_ok', 'f_bad': 'callee:a_ok'}
    man, truth, cover, rows, checked = [], [], [], [], []
    for f, build, kind, group, t, tk, also, v, vk, rr, cc, _ in cases:
        build, _, level = build.partition(' ')
        level = level or ('O0' if group == 'C' and build == 'checked' else 'O1')
        o = f'x1.gcc.{level}' + ('.chk' if build == 'checked' else '') + '.o'
        man.append(dict(object=o, build=build, function=f, family='x', inst=1, twin=f.split('_')[1], role='main', group=group, kind=kind, compiler='gcc', level=level, core=1))
        truth.append(dict(object=o, function=f, verdict='clean' if group == 'D' else t, kind=tk, place='+0x4' if t == 'bad' else '', note=also, machine_only='shift' if also == 'cut' else '', basis='text' if group == 'D' else 'machine'))
        if v:
            cover.append(dict(function=f, object=o, symbol=f, covered='no' if v == 'run' else 'yes', verdict='input' if v == 'run' else v, basis='theorem', kind=vk, assumes=assumes.get(f, '')))
        if f in ('n_ok', 'ad_ok', 'ae_ok', 'aa_ok', 'ac_ok', 'av_ok'):
            rr = rr + [('outside', 'proved', 'T')]
        rows += [dict(function=f, object=o, kind=x[0], verdict=x[1], theorem=x[2], detail=(*x, '')[3], address='+0x8' if x[0] == 'div0' else '') for x in rr]
        checked += [dict(function=f, object=o, address='+0x4', ub=a, verdict=b, theorem=c, basis=d) for a, b, c, d in cc]
    with tempfile.TemporaryDirectory(dir=os.environ.get('TMPDIR', here)) as d:
        for n, h, r in (('manifest', MAN, man), ('truth', 'object function verdict kind place source input basis c_text machine_only note runs'.split(), truth), ('cover', COVER, cover), ('rows', 'object function address kind verdict theorem detail'.split(), rows),
                        ('checked', 'function object address ub line verdict basis theorem assumes detail'.split(), checked)):
            open(f'{d}/{n}.tsv', 'w').write(table(h, r))
        open(d + '/functions.json', 'w').write(json.dumps({'functions': [dict(name='bd_ok', object='x1.gcc.O1.o', args=[{'ptr': 'u8', 'len': 2, 'overlap': [1]}, {'ptr': 'u8', 'len': 2}, 'u32']), dict(name='bi_ok', object='x1.gcc.O0.chk.o', args=[{'ptr': 'u8', 'len': 1, 'null': True}, 'u32'])]}))
        open(d + '/externs.json', 'w').write('{"ext_get": "any value"}')
        r = subprocess.run([sys.executable, here + '/ub_table.py', '--corpus', d, '--cover', d + '/cover.tsv', '--rows', d + '/rows.tsv', '--checked', d + '/checked.tsv', '--out', d + '/out.tsv'], capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        head, *lines = [l.rstrip('\n').split('\t') for l in open(d + '/out.tsv')]
        got = {l[1]: l[9] for l in lines}
        aside = sorted(l[1] for l in lines if l[head.index('beside')] == '1')
    wrong = [(c[0], c[-1], got.get(c[0])) for c in cases if got.get(c[0]) != c[-1]]
    right = [c for c in cases if c[4] == 'clean' and c[3] != 'D' and not c[1].endswith('O2')]
    if aside != ['av_ok', 'aw_bad', 'ax_bad']:
        wrong.append(('beside', aside))
    for l in (f'all: correct functions proved {sum(c[-1] == "proved" for c in right)}/{len(right)}, without names of the system {sum(c[-1] == "proved" and c[0] not in SYSTEM for c in right)}/{len(right)}, wrong functions PROVED SAFE {sum(c[-1] == "FALSE_PROOF" for c in cases if not c[1].endswith("O2"))},', 'at the other levels, beside the numbers above: 2/3 covered', 'FALSE_PROOF x1.gcc.O2.chk.o ax_bad', 'isa:wide 1'):
        if l not in r.stdout:
            wrong.append(('missing', l))
    print(len(cases), 'cases,', len(wrong), 'wrong', *wrong)
    sys.exit(bool(wrong))


main()
