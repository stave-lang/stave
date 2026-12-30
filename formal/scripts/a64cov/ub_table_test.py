import json
import os
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
MAN = 'object build function family inst twin role mistake group kind compiler level flag core trigger src line'.split()
COVER = 'function object symbol covered verdict basis class kind address theorem assumes open cause detail source'.split()


SYSTEM = {'ba_ok', 'bb_ok', 'cc_ok'}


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
        ('k_bad', 'plain', 'align', 'B', 'bad', 'align', 'align', 'proved', '', [], [], 'apart'),
        ('l_bad', 'checked', 'signed', 'C', 'bad', 'signed', 'signed:add_overflow', '', '', [], [('signed_overflow', 'input', 'T', 'theorem'), ('shift', 'proved', 'T', 'theorem')], 'shown'),
        ('m_bad', 'checked', 'signed', 'C', 'bad', 'signed', 'signed:add_overflow', '', '', [], [('signed_overflow', 'proved', 'T', 'theorem')], 'FALSE_PROOF'),
        ('n_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [], [('signed_overflow', 'proved', 'T', 'theorem')], 'part'),
        ('o_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [], [('signed_overflow', 'proved', '', 'compiler')], 'open'),
        ('aa_ok', 'checked', 'read', 'A', 'clean', '', '', '', '', [], [('pointer', 'proved', 'T', 'theorem')], 'open'),
        ('ab_ok', 'checked', 'align', 'B', 'clean', '', '', '', '', [('align', 'proved', 'T')], [('object', 'proved', 'T', 'theorem')], 'open'),
        ('ac_ok', 'checked', 'no_return', 'C', 'clean', '', '', '', '', [], [('pointer', 'proved', 'T', 'theorem')], 'no check'),
        ('ad_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [], [('signed_overflow', 'proved', 'T', 'theorem'), ('shift', 'unknown', '', '')], 'open'),
        ('ae_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [], [('signed_overflow', 'proved', 'T', 'theorem'), ('removed', 'proved', '', 'compiler')], 'part'),
        ('ai_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [], [('signed_overflow', 'proved', 'T', 'theorem')], 'open'),
        ('aj_ok', 'plain', 'align', 'B', 'clean', '', '', 'proved', '', [('align', 'proved', 'T', '[assume aligned:args stores_outside_frame callee:a_ok]')], [], 'proved'),
        ('ak_ok', 'plain', 'align', 'B', 'clean', '', '', 'proved', '', [('align', 'proved', 'T', '[assume lucky]')], [], 'open'),
        ('al_ok', 'plain', 'align', 'B', 'clean', '', '', 'proved', '', [('align', 'proved', 'T', '[assume stack:8M]')], [], 'open'),
        ('am_ok', 'plain', 'align', 'B', 'clean', '', '', 'proved', '', [('align', 'proved', 'T', '[assume callee:pointer]')], [], 'open'),
        ('an_bad', 'plain', 'align', 'B', 'bad', 'align', 'align', '', '', [('align', 'input', 'T', '[assume lucky]')], [], 'open'),
        ('ao_bad', 'plain', 'align', 'B', 'bad', 'align', 'align', '', '', [('align', 'input', 'T')], [], 'shown'),
        ('u_bad', 'plain', 'div0', 'A', 'clean', '', '', 'input', 'outside', [], [], 'input_clean'),
        ('v_bad', 'checked', 'div0', 'A', 'bad', 'div0', 'div0:divrem', '', '', [('div0', 'proved', 'T')], [], 'open'),
        ('w_bad', 'checked', 'div0', 'A', 'bad', 'div0', 'div0:divrem', 'proved', '', [], [], 'FALSE_PROOF'),
        ('x_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'open'),
        ('ap_ok', 'plain', 'align', 'B', 'clean', '', '', 'proved', '', [('align', 'proved', 'T', '[assume callee:ext_get]')], [], 'open'),
        ('aq_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'open'),
        ('ar_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'open'),
        ('as_ok', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'proved'),
        ('at_bad', 'plain', 'div0', 'A', 'bad', 'div0', 'div0', 'proved', '', [], [], 'open'),
        ('au_bad', 'plain', 'div0', 'A', 'bad', 'div0', 'div0', 'input', 'div0', [], [], 'open'),
        ('av_ok', 'checked O2', 'signed', 'C', 'clean', '', '', '', '', [], [('signed_overflow', 'proved', 'T', 'theorem')], 'part'),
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
        ('bg_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [('outside', 'proved', 'T', '[assume buffers]')], [('signed_overflow', 'proved', 'T', 'theorem')], 'part'),
        ('bh_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [('outside', 'proved', 'T', '[assume buffers addresses]')], [('signed_overflow', 'proved', 'T', 'theorem')], 'part'),
        ('bi_ok', 'checked', 'signed', 'C', 'clean', '', '', '', '', [('outside', 'proved', 'T', '[assume buffers addresses]')], [('signed_overflow', 'proved', 'T', 'theorem')], 'open'),
        ('bj_bad', 'plain', 'contract', 'A', 'bad', 'contract', 'contract,falls,write', 'unknown', '', [('falls', 'proved', 'T', 'stays in the function [assume callee:memcpy]')], [], 'open'),
        ('bk_bad', 'plain', 'contract', 'A', 'bad', 'contract', 'contract,falls,write', 'unknown', '', [('falls', 'proved', 'T', 'stays in the function')], [], 'FALSE_PROOF'),
        ('bl_bad', 'plain', 'contract', 'A', 'bad', 'contract', 'contract', 'proved', '', [], [], 'FALSE_PROOF'),
        ('bm_bad', 'plain', 'falls', 'B', 'bad', 'falls', 'falls', 'unknown', '', [('falls', 'proved', 'T', 'stays in the function [assume callee:memcpy]')], [], 'FALSE_PROOF'),
        ('p_bad', 'plain', 'div0', 'A', 'clean', '', '', 'proved', '', [], [], 'proved'),
        ('cm_bad', 'plain', 'inner', 'C', 'clean', '', '', 'proved', '', [], [], 'no truth'),
        ('cn_bad', 'plain', 'read', 'A', 'clean', '', '', 'proved', '', [], [], 'no truth'),
        ('q_bad', 'plain', 'restrict', 'D', 'bad', 'restrict', '', 'proved', '', [], [], 'text'),
        ('t_bad', 'plain', 'restrict', 'D', 'bad', 'restrict', '', 'input', 'overlap', [], [], 'shown'),
        ('r_ok', 'plain', 'div0', 'A', 'clean', '', '', '', '', [], [], 'open'),
        ('s_bad', 'plain', 'div0', 'A', 'bad', 'div0', 'div0', 'run', 'div0', [], [], 'open'),
        ('ca_ok', 'checked', 'no_return', 'C', 'clean', '', '', 'proved', '', [], [], 'no check'),
        ('ca_bad', 'checked', 'no_return', 'C', 'clean', '', '', 'proved', '', [], [], 'no check'),
        ('cb_ok', 'checked', 'signed', 'C', 'clean', '', '', 'proved', '', [], [], 'proved'),
        ('cc_ok', 'plain', 'stack', 'B', 'clean', '', '', 'proved', '', [('stack', 'proved', 'T', '[assume stack:8M]')], [], 'proved'),
        ('cd_ok', 'plain', 'align', 'B', 'clean', '', '', 'proved', '', [('align', 'proved', 'T', '[assume args_writable]')], [], 'open'),
        ('ce_ok', 'plain', 'const_write', 'B', 'clean', '', '', 'proved', '', [('const_write', 'proved', 'T', '[assume args_writable stores_outside_frame]')], [], 'proved'),
        ('cf_ok', 'plain', 'div0', 'A', 'none', '', '', 'proved', '', [], [], 'no truth'),
        ('cg_bad', 'plain', 'read', 'A', 'clean', '', '', 'proved', '', [], [], 'no truth'),
        ('ch_h_bad', 'plain', 'dangling', 'B', 'clean', '', '', 'proved', '', [], [], 'no truth'),
        ('ci_h_bad', 'plain', 'dangling', 'B', 'clean', '', '', 'proved', '', [('dangling', 'proved', 'T')], [], 'proved'),
        ('cj_bad', 'plain', 'div0', 'A', 'bad', 'div0', 'div0', 'input', 'div0', [], [], 'against'),
        ('ck_bad', 'plain', 'div0', 'A', 'bad', 'div0', 'div0', 'input', 'div0', [], [], 'unsure'),
        ('cl_bad', 'checked', 'no_return', 'C', 'bad', 'read', 'read', 'proved', '', [], [], 'FALSE_PROOF'),
    ]
    assumes = {'ba_ok': 'stack:64,top_byte', 'bb_ok': 'callee:ba_ok', 'bc_ok': 'stack:8388609', 'bd_ok': 'objects:apart', 'x_ok': 'types:sigs,callee:r_ok', 'y_ok': 'callee:a_ok', 'aq_ok': 'callee:ext_get', 'ar_ok': 'effects:table', 'as_ok': 'isa:wide,one_thread', 'at_bad': 'returns:a_ok', 'au_bad': 'malloc:noreuse', 'z_ok': 'need:z_ok', 'ag_ok': 'callee:ah_ok', 'ah_ok': 'callee:ag_ok', 'f_bad': 'callee:a_ok'}
    man, truth, cover, rows, checked = [], [], [], [], []
    for f, build, kind, group, t, tk, also, v, vk, rr, cc, _ in cases:
        build, _, level = build.partition(' ')
        level = level or ('O0' if group == 'C' and build == 'checked' else 'O1')
        o = f'x1.gcc.{level}' + ('.chk' if build == 'checked' else '') + '.o'
        man.append(dict(object=o, build=build, function=f, family='x', inst=1, twin=f.split('_')[-1], role='helper' if '_h_' in f else 'main', src='src/x.c', group=group, kind=kind, compiler='gcc', level=level, core=1))
        if t != 'none':
            truth.append(dict(object=o, function=f, verdict='clean' if group == 'D' else t, kind=tk, place='+0x4' if t == 'bad' else '', note=also, machine_only='shift' if also == 'cut' else '', basis='text' if group == 'D' else 'machine'))
        if v:
            cover.append(dict(function=f, object=o, symbol=f, covered='no' if v == 'run' else 'yes', verdict='input' if v == 'run' else v, basis='theorem', kind=vk, assumes=assumes.get(f, ''), detail={'cj_bad': 'x; arguments 5, 6', 'ck_bad': 'nothing said'}.get(f, 'x; arguments 5')))
        if f in ('n_ok', 'ad_ok', 'ae_ok', 'aa_ok', 'ac_ok', 'av_ok'):
            rr = rr + [('outside', 'proved', 'T')]
        rows += [dict(function=f, object=o, kind=x[0], verdict=x[1], theorem=x[2], detail=(*x, '')[3] + '; arguments 5' * (x[1] == 'input'), address='+0x8' if x[0] == 'div0' else '') for x in rr]
        checked += [dict(function=f, object=o, address='+0x4', ub=a, verdict=b, theorem=c, basis=d, detail='x; arguments 5') for a, b, c, d in cc]
    truth += [dict(object='x1.gcc.O3.chk.o' if f == 'cm_bad' else 'x1.gcc.O3.o', function=f, verdict='bad', kind='div0', place='+0x4', note='div0', basis='machine') for f in ('u_bad', 'p_bad', 'cm_bad', 'cn_bad')]
    with tempfile.TemporaryDirectory(dir=os.environ.get('TMPDIR', here)) as d:
        for n, h, r in (('manifest', MAN, man), ('truth', 'object function verdict kind place source input basis c_text machine_only note runs'.split(), truth), ('cover', COVER, cover), ('rows', 'object function address kind verdict theorem detail'.split(), rows),
                        ('checked', 'function object address ub line verdict basis theorem assumes detail'.split(), checked)):
            open(f'{d}/{n}.tsv', 'w').write(table(h, r))
        open(d + '/functions.json', 'w').write(json.dumps({'functions': [dict(name='bd_ok', object='x1.gcc.O1.o', args=[{'ptr': 'u8', 'len': 2, 'overlap': [1]}, {'ptr': 'u8', 'len': 2}, 'u32']), dict(name='bi_ok', object='x1.gcc.O0.chk.o', args=[{'ptr': 'u8', 'len': 1, 'null': True}, 'u32'])] + [dict(name=m['function'], object=m['object'], args=['u32']) for m in man if m['function'] not in ('bd_ok', 'bi_ok')]}))
        os.mkdir(d + '/src')
        open(d + '/src/x.c', 'w').write('int ci_h_ok(int a) { return a; }\nint ci_h_bad(int a) { return a; }\nint ch_h_ok(int a) { return a; }\nint ch_h_bad(int a) { return a + 1; }\n')
        open(d + '/externs.json', 'w').write('{"ext_get": "any value"}')
        r = subprocess.run([sys.executable, here + '/ub_table.py', '--corpus', d, '--cover', d + '/cover.tsv', '--rows', d + '/rows.tsv', '--checked', d + '/checked.tsv', '--out', d + '/out.tsv'], capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        head, *lines = [l.rstrip('\n').split('\t') for l in open(d + '/out.tsv')]
        got = {l[1]: l[9] for l in lines}
        for n, made, line in (('chain', 'cover.tsv', '\t'.join(COVER)), ('silent', 'rows.tsv', 'object\tfunction\taddress\tkind\tverdict\ttheorem\tdetail\\nx1.gcc.O1\tb_ok\t\tdiv0\tinput\tT\tx; arguments 5'), ('checked', 'checked.tsv', 'function\tobject\taddress\tub\tline\tverdict\tbasis\ttheorem\tassumes\tdetail')):
            os.makedirs(f'{d}/tools/A64Stave', exist_ok=True)
            open(f'{d}/tools/A64Stave/{n}.py', 'w').write(f"import os, sys\no = sys.argv[sys.argv.index('--out') + 1]\nos.makedirs(o, exist_ok=True)\nopen(o + '/{made}', 'w').write('{line}\\n')\nprint('done')\n")
        os.mkdir(d + '/obj')
        cmd = [sys.executable, here + '/ub_cover.py', d, '--out', d + '/run', '--formal', d + '/tools', '--cover', d + '/tools/A64Stave/chain.py', '--only', 'x1.gcc.O1.o']
        whole = subprocess.run(cmd, capture_output=True, text=True)
        os.remove(d + '/tools/A64Stave/silent.py')
        lame = subprocess.run(cmd, capture_output=True, text=True)
        open(d + '/tools/A64Stave/silent.py', 'w').write('raise SystemExit(2)\n')
        stops = subprocess.run(cmd, capture_output=True, text=True)
        later = subprocess.run([*cmd, '--table-only'], capture_output=True, text=True)
        aside = sorted(l[1] for l in lines if l[head.index('beside')] == '1')
    wrong = [(c[0], c[-1], got.get(c[0])) for c in cases if got.get(c[0]) != c[-1]]
    right = [c for c in cases if c[4] == 'clean' and c[3] != 'D' and not c[1].endswith('O2') and c[-1] not in ('no truth', 'no check')]
    if 'FALSE_ALARM x1.gcc.O1.o b_ok' not in whole.stdout or 'step' in whole.stdout or whole.returncode != 1:
        wrong.append(('a whole run', whole.stdout[-300:], whole.stderr[-300:]))
    for r_, why in ((lame, 'NOT WHOLE: step silent is missing'), (stops, 'NOT WHOLE: step silent stopped'), (later, 'NOT WHOLE: step silent stopped')):
        if r_.returncode != 1 or why not in r_.stdout or 'FALSE_ALARM' in r_.stdout.replace("'FALSE_ALARM'", ''):
            wrong.append((why, r_.returncode, r_.stdout[-300:], r_.stderr[-300:]))
    if aside != ['av_ok', 'aw_bad', 'ax_bad']:
        wrong.append(('beside', aside))
    for l in (f'all: correct functions proved {sum(c[-1] == "proved" for c in right)}/{len(right)}, without names of the system {sum(c[-1] == "proved" and c[0] not in SYSTEM for c in right)}/{len(right)}, wrong functions PROVED SAFE {sum(c[-1] == "FALSE_PROOF" for c in cases if not c[1].endswith("O2"))}, proved with an error of a kind that is no part of "proved" 1,', 'at the other levels, beside the numbers above: 1/3 covered', 'right twins alone: proved ', 'functions of a wrong twin with the text of the right one: proved 1/1', 'wrong twins whose error the compiler removed: proved 1/2', 'the compiler has no check for the kind, in no number: 3 functions, 2 of them proved', 'without a known truth, in no number: 5 functions, 5 of them proved', 'apart x1.gcc.O1.o k_bad', 'proved x1.gcc.O1.o p_bad', 'no truth x1.gcc.O1.o cg_bad', 'FALSE_PROOF x1.gcc.O2.chk.o ax_bad', 'isa:wide 1'):
        if l not in r.stdout:
            wrong.append(('missing', l))
    print(len(cases), 'cases,', len(wrong), 'wrong', *wrong)
    sys.exit(bool(wrong))


main()
