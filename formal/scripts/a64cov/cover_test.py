import json
import os
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cover
import cover_rules as rules

CHAIN = '''import json, os, sys
a = sys.argv
out = a[a.index('--out') + 1]
base = os.path.basename(a[1])[:-2]
with open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'said.json')) as f:
    said = json.load(f)[base]
for name in ('cover', 'safety'):
    if said.get(name) is not None:
        head = said['head'][name]
        with open(os.path.join(out, f'c.{name}.tsv'), 'w') as f:
            f.write('\\t'.join(head) + '\\n' + ''.join('\\t'.join(str(r.get(h, '')) for h in head) + '\\n' for r in said[name]))
for old, rows in said.get('raw', {}).items():
    d = os.path.join(out, 'c.outside', old + '.d')
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, 'rows.tsv'), 'w') as f:
        f.write(''.join('\\t'.join(r) + '\\n' for r in rows))
sys.exit(1)
'''
COVER = 'function object symbol covered verdict basis class kind address theorem assumes open cause detail source silent'.split()
SAFETY = 'function address kind verdict theorem detail source'.split()
TRUTH = 'object function verdict kind place source input basis c_text machine_only note'.split()
MANIFEST = 'object function family inst twin role mistake compiler level flag'.split()
PTR = {'ptr': 'u32', 'len': 1}


def yes(**k):
    return dict(dict(covered='yes', verdict='proved', basis='theorem', kind='all', theorem='safe', assumes='types:sigs,len:sigs,buffers'), **k)


def hit(kind, cls, detail='', **k):
    return dict(dict(covered='yes', verdict='input', basis='theorem', kind=kind, theorem='leaves', address='+0x8', detail=detail, assumes='types:sigs'), **{'class': cls}, **k)


def names(text):
    return yes(assumes='types:sigs,' + text)


CLEAN = ('clean', '')
ARGS = {'null_bad': [{'ptr': 'u8', 'zero': True}, 'u32'], 'div_bad': ['u32', 'u32'], 'twice_ok': [dict(PTR, overlap=[1]), PTR, 'u32'], 'apart_ok': [PTR, PTR, 'u32'], 'optional_ok': [{'fn': ['u32'], 'ret': 'u32', 'null': True}], 'called_ok': [{'fn': ['u32'], 'ret': 'u32'}],
        'said_ok': [{'ptr': 'u8', 'zero': True}]}
SYSTEM = {'room_ok', 'onroom_ok', 'guard_ok', 'const_ok', 'given_ok', 'ongiven_ok', 'got_ok', 'tls_ok', 'text_ok', 'words_ok'}
GOOD = 'load of 4 bytes at a0 + 8 with a0 -> 8 bytes, a1 = 2'
OPEN = dict(covered='no', verdict='unknown', basis='none', kind='outside', open='outside@+0x8,end', cause='no relation found')
CASES = [
    ('plain_ok', CLEAN, yes(), 'proved'),
    ('wide_ok', CLEAN, names('isa:wide'), 'proved'),
    ('thread_ok', CLEAN, names('one_thread,aligned:atomic,excl_ends'), 'proved'),
    ('long_ok', CLEAN, names('len:ptrdiff,contract:memcpy'), 'proved'),
    ('table_ok', CLEAN, names('effects:table'), 'proved, not counted'),
    ('odd_ok', CLEAN, names('lucky'), 'proved, not counted'),
    ('reuse_ok', CLEAN, names('contract:malloc,malloc:noreuse'), 'proved, not counted'),
    ('mapped_ok', CLEAN, names('free:mapped'), 'proved, not counted'),
    ('returns_ok', CLEAN, names('returns:plain_ok'), 'proved, not counted'),
    ('pointer_ok', CLEAN, names('callee:pointer'), 'proved, not counted'),
    ('foreign_ok', CLEAN, names('callee:ext_get'), 'proved, not counted'),
    ('weak_ok', CLEAN, names('weak:ext_get'), 'proved, not counted'),
    ('empty_ok', CLEAN, names('contract:'), 'proved, not counted'),
    ('tag_ok', CLEAN, yes(detail='for all inputs; [assume lucky]'), 'proved, not counted'),
    ('calls_ok', CLEAN, names('callee:plain_ok'), 'proved'),
    ('callsodd_ok', CLEAN, names('callee:odd_ok'), 'proved, not counted'),
    ('callsopen_ok', CLEAN, names('callee:open_ok'), 'proved, not counted'),
    ('ring_ok', CLEAN, names('callee:round_ok'), 'proved, not counted'),
    ('round_ok', CLEAN, names('callee:ring_ok'), 'proved, not counted'),
    ('self_ok', CLEAN, names('callee:self_ok'), 'proved, not counted'),
    ('need_ok', CLEAN, names('need:need_ok'), 'proved'),
    ('needs_ok', CLEAN, names('need:open_ok'), 'proved, not counted'),
    ('room_ok', CLEAN, names('buffers,stack:8388608,top_byte'), 'proved'),
    ('onroom_ok', CLEAN, names('callee:room_ok'), 'proved'),
    ('roomy_ok', CLEAN, names('buffers,stack:8388609,top_byte'), 'proved, not counted'),
    ('ring_room_ok', CLEAN, names('stack:(a0+1)*48,top_byte'), 'proved, not counted'),
    ('guard_ok', CLEAN, names('guard:fixed'), 'proved'),
    ('const_ok', CLEAN, names('table:fixed:.data.rel.ro.local'), 'proved'),
    ('somewhere_ok', CLEAN, names('table:fixed'), 'proved, not counted'),
    ('data_ok', CLEAN, names('table:fixed:.data'), 'proved, not counted'),
    ('page_ok', CLEAN, names('page_zero'), 'proved, not counted'),
    ('stated_ok', CLEAN, names('contract:ext_get'), 'proved, not counted'),
    ('given_ok', CLEAN, names('given:ext_get'), 'proved'),
    ('ongiven_ok', CLEAN, names('callee:given_ok'), 'proved'),
    ('given_none_ok', CLEAN, names('given:'), 'proved, not counted'),
    ('aimed_ok', CLEAN, names('pointer:hook'), 'proved, not counted'),
    ('got_ok', CLEAN, names('got:fixed'), 'proved'),
    ('tls_ok', CLEAN, names('tls:block'), 'proved'),
    ('text_ok', CLEAN, names('border:source,source:given'), 'proved'),
    ('words_ok', CLEAN, names('words:sum'), 'proved'),
    ('low_ok', CLEAN, names('buffers,addresses'), 'proved, not counted'),
    ('given_bad', ('bad', 'outside'), names('given:ext_get,words:sum,got:fixed'), 'proved absent'),
    ('atomic_ok', CLEAN, names('contract:__aarch64_ldadd4_acq_rel,one_thread'), 'proved'),
    ('stops_ok', CLEAN, names('contract:abort,stops:abort'), 'proved, not counted'),
    ('twice_ok', CLEAN, names('objects:apart'), 'proved, not counted'),
    ('apart_ok', CLEAN, names('objects:apart'), 'proved'),
    ('optional_ok', CLEAN, names('not_null:a0'), 'proved, not counted'),
    ('called_ok', CLEAN, names('not_null:a0'), 'proved'),
    ('nowhere_ok', CLEAN, names('not_null:a7'), 'proved, not counted'),
    ('said_ok', CLEAN, names('ends:a0'), 'proved'),
    ('unsaid_ok', CLEAN, names('ends:a0'), 'proved, not counted'),
    ('open_ok', CLEAN, OPEN, 'not covered'),
    ('gone_ok', CLEAN, None, 'not covered'),
    ('safe_bad', ('bad', 'outside'), yes(), 'proved absent'),
    ('safeodd_bad', ('bad', 'outside'), names('callee:ext_get'), 'proved, not counted'),
    ('below_bad', ('bad', 'outside'), names('callee:outside_bad'), 'proved, not counted'),
    ('outside_bad', ('bad', 'outside'), hit('outside', 'stops', GOOD), 'found'),
    ('null_bad', ('bad', 'null'), hit('outside', 'stops'), 'found, input not compared'),
    ('shape_bad', ('bad', 'result'), yes(), cover.BESIDE),
    ('shapeseen_bad', ('bad', 'result'), hit('outside', 'stops', GOOD), 'found, other kind'),
    ('same_bad', CLEAN, yes(), 'proved'),
    ('samealarm_bad', CLEAN, hit('outside', 'stops', GOOD), 'false alarm'),
    ('sameodd_bad', CLEAN, yes(), 'no truth'),
    ('neighbour_bad', ('unsure', '', '', 'stack-buffer-overflow:3'), yes(), 'no truth'),
    ('away_bad', ('bad', 'outside'), hit('outside', 'stops', GOOD, address='+0x10'), 'found'),
    ('kind_bad', ('bad', 'div0'), hit('outside', 'stops', GOOD), 'found, other kind'),
    ('div_bad', ('bad', 'div0'), hit('div0', 'hides', 'x; arguments 0, 7'), 'found'),
    ('loop_bad', ('bad', 'endless'), hit('end', 'endless', GOOD), 'found'),
    ('past_bad', ('bad', 'end'), hit('end', 'endless'), 'found, other kind'),
    ('stack_bad', ('bad', 'stack'), hit('outside', 'stops'), 'found, other kind'),
    ('callee_bad', ('bad', 'endless'), hit('callee', 'endless', GOOD), 'found'),
    ('calleeodd_bad', ('bad', 'endless'), hit('callee', 'stops'), 'found, other kind'),
    ('nothere_bad', ('bad', 'outside'), hit('outside', 'stops', 'load of 4 bytes at a0 + 8 with a0 = null, a1 = 2'), 'found, input against the signature'),
    ('length_bad', ('bad', 'outside'), hit('outside', 'stops', 'load of 4 bytes at a0 + 4 with a0 -> 4 bytes, a1 = 2'), 'found, input against the signature'),
    ('guess_bad', ('bad', 'outside'), hit('outside', 'stops', GOOD, assumes='callee:ext_get'), 'found, not counted'),
    ('run_bad', ('bad', 'outside'), hit('outside', 'stops', GOOD, covered='no', basis='run', theorem=''), 'found in a run'),
    ('half_bad', ('bad', 'outside'), OPEN, 'not proved safe'),
    ('only_bad', ('bad', 'div0'), dict(OPEN, open='', cause='only outside is proved'), 'not proved safe'),
    ('model_bad', ('bad', 'outside'), dict(covered='no', verdict='refused', basis='none', kind='model', open='outside', cause='no rule'), 'nothing'),
    ('gone_bad', ('bad', 'outside'), None, 'nothing'),
    ('unread_bad', ('bad', 'outside'), dict(OPEN, kind='model', open='model', cause='no rule'), 'nothing'),
    ('cut_ok', ('clean', '', 'shift@cut_ok+0x8'), hit('shift', 'hides', covered='no'), 'shift cut'),
    ('bits_ok', ('clean', '', 'unwritten@bits_ok+0x8'), hit('unwritten', 'unwritten'), 'machine only'),
    ('bitsodd_ok', CLEAN, hit('unwritten', 'unwritten'), 'false alarm'),
    ('alarm_ok', CLEAN, hit('outside', 'stops', GOOD), 'false alarm'),
    ('alarmrun_ok', CLEAN, hit('outside', 'stops', GOOD, covered='no', basis='run', theorem=''), 'false alarm in a run'),
    ('erased_bad', ('clean', '', '', 'heap-buffer-overflow:3'), hit('outside', 'stops', GOOD), 'input, truth clean'),
    ('erasedproved_bad', ('clean', '', '', 'heap-buffer-overflow:3'), yes(), 'proved'),
    ('quiet_bad', CLEAN, yes(), 'no truth'),
    ('unsure_bad', ('unsure', ''), yes(), 'no truth'),
    ('fault_ok', ('fault', ''), yes(), 'no truth'),
    ('unrun_ok', ('unrun', ''), hit('outside', 'stops', GOOD), 'no truth'),
    ('norow_ok', None, yes(), 'no truth'),
    ('part_ok.constprop.0', ('clean', '', '', ''), yes(), 'proved'),
    ('lost_bad.part.0', None, yes(), 'no truth'),
    ('quiet_bad.part.0', ('clean', '', '', ''), yes(), 'no truth'),
]
HALF = {'half_bad': [('div0', 'proved')], 'only_bad': [('outside', 'proved')], 'safe_bad': [('all', 'proved')]}
OLD = [
    ('a_ok', CLEAN, [('', 'outside', 'proved', 'T', '')], 'not covered'),
    ('b_ok', CLEAN, [('', 'outside', 'proved', 'T', ''), ('', 'end', 'proved', 'T', ''), ('+0x4', 'div0', 'proved', 'T', '')], 'proved'),
    ('c_ok', CLEAN, [('', 'outside', 'proved', 'T', 'for all inputs; assumes of ext_get: it returns'), ('', 'end', 'proved', 'T', '')], 'proved, not counted'),
    ('d_ok', CLEAN, [('', 'outside', 'proved', 'T', '[assume effects:table]'), ('', 'end', 'proved', 'T', '')], 'proved, not counted'),
    ('e_bad', ('bad', 'div0'), [('', 'need', 'proved', 'T', '[assume need:e_bad]'), ('+0x8', 'div0', 'unknown', '', 'no proof')], 'not proved safe'),
    ('f_bad', ('bad', 'shift'), [('', 'need', 'proved', 'T', ''), ('', 'outside', 'proved', 'T', ''), ('+0x8', 'shift', 'unknown', '', ''), ('', 'end', 'unknown', '', '')], 'not proved safe'),
    ('g_bad', ('bad', 'outside'), [('+0x8', 'outside', 'input', 'leaves', GOOD)], 'found'),
    ('h_bad', ('bad', 'outside'), [('', 'model', 'unknown', '', 'no rule for str')], 'nothing'),
]
IDLE = [
    ('a_ok', CLEAN, [('', 'outside', 'unknown', '', 'not checked by Lean'), ('', 'end', 'unknown', '', 'not checked by Lean')], [], 'proof waits for Lean'),
    ('b_ok', CLEAN, [('', 'outside', 'unknown', '', 'not checked by Lean')], [], 'not covered'),
    ('c_ok', CLEAN, [('', 'outside', 'unknown', '', 'not checked by Lean'), ('', 'end', 'unknown', '', 'no end found')], [], 'not covered'),
    ('d_bad', ('bad', 'outside'), [('+0x8', 'outside', 'input', '', GOOD)], [['old_d_bad', '+0x8,+0xc', 'outside', 'input', 'old_d_bad.leaves', GOOD]], 'input waits for Lean'),
    ('e_bad', ('bad', 'outside'), [('+0x8', 'outside', 'input', '', GOOD)], [['old_e_bad', '+0x8', 'outside', 'input', '', GOOD]], 'found in a run'),
    ('f_ok', CLEAN, [('+0x8', 'outside', 'input', '', GOOD)], [['old_f_ok', '+0x8', 'outside', 'input', 'old_f_ok.leaves', GOOD]], 'input waits for Lean'),
]


TEXT = '''static const unsigned tab_ok[2] = { 1, 2 };
static const unsigned tab_bad[2] = { 1, 3 };
unsigned same_ok(unsigned *a, unsigned n) { return n; }
unsigned same_bad(unsigned *a, unsigned n) { return n; }
unsigned samealarm_ok(unsigned *a, unsigned n) { return same_ok(a, n); }
unsigned samealarm_bad(unsigned *a, unsigned n) { return same_bad(a, n); }
unsigned sameodd_ok(unsigned *a, unsigned n) { return tab_ok[n & 1]; }
unsigned sameodd_bad(unsigned *a, unsigned n) { return tab_bad[n & 1]; }
'''


def tsv(path, head, rows):
    with open(path, 'w') as f:
        f.write('\t'.join(head) + '\n' + ''.join('\t'.join(str(r.get(h, '')) for h in head) + '\n' for r in rows))


def corpus(root, obj, cases):
    os.makedirs(root + '/obj')
    open(f'{root}/obj/{obj}.o', 'wb').close()
    man, truth, sigs = [], [], []
    _, compiler, level, *flag = obj.split('.')
    for f, t, *_ in cases:
        clone = '.' in f
        twin = 'bad' if '_bad' in f else 'ok'
        man.append(dict(object=obj + '.o', function=f, family='x', inst=f, twin=twin, role='clone' if clone else 'main', compiler=compiler, level=level, flag=(flag or ['-'])[0]))
        if t:
            verdict, kind, only, text = (*t, *('', '', 'clean:0')[len(t) - 1:])[:4] if len(t) > 2 else (*t, '', 'clean:0')
            truth.append(dict(object=obj + '.o', function=f, verdict=verdict, kind=kind, place=f + '+0x8' if verdict == 'bad' else '', basis='run', machine_only=only, c_text=text))
        if not clone:
            sigs.append(dict(name=f, object=obj + '.o', args=ARGS.get(f, [PTR, 'u32']), ret='u32'))
    tsv(root + '/manifest.tsv', MANIFEST, man)
    tsv(root + '/truth.tsv', TRUTH, truth)
    with open(root + '/functions.json', 'w') as f:
        json.dump({'functions': sigs}, f)
    os.makedirs(root + '/src', exist_ok=True)
    with open(f'{root}/src/{obj.split(".")[0]}.c', 'w') as f:
        f.write(TEXT)


def run(d, name, obj, cases, said, *more):
    root, tools = f'{d}/{name}', f'{d}/{name}-tools'
    corpus(root, obj, cases)
    for x in ('A64Stave', 'A64Run', '.lake/build/bin'):
        os.makedirs(f'{tools}/{x}')
    for x in ('a64safe', 'a64outside', 'a64var', 'a64lift', 'a64need', 'a64pass', 'a64ub'):
        open(f'{tools}/.lake/build/bin/{x}', 'w').close()
    os.makedirs(f'{tools}/.lake/build/lib/lean')
    with open(f'{tools}/.lake/build/lib/lean/A64Safe.olean.hash', 'w') as f:
        f.write('1')
    with open(tools + '/A64Stave/chain.py', 'w') as f:
        f.write(CHAIN)
    with open(tools + '/said.json', 'w') as f:
        json.dump({obj: dict(said, head={'cover': COVER, 'safety': SAFETY})}, f)
    r = subprocess.run([sys.executable, HERE + '/cover.py', root, '--out', f'{d}/{name}-out', '--formal', tools, *more], capture_output=True, text=True)
    assert r.returncode in (0, 1) and 'Traceback' not in r.stderr, r.stderr
    with open(f'{d}/{name}-out/cover.tsv') as f:
        head, *lines = [l.rstrip('\n').split('\t') for l in f]
    with open(f'{d}/{name}-out/table.txt') as f:
        table = f.read()
    return r, {l[head.index('function')]: dict(zip(head, l)) for l in lines}, table


def safety(cases):
    return [dict(function=f, address=a, kind=k, verdict=v, theorem=t, detail=x) for f, _, rows, *_ in cases for a, k, v, t, x in rows]


def main():
    wrong = []

    def check(what, got, want):
        if got != want:
            wrong.append(f'{what}: {got!r}, wanted {want!r}')

    def has(table, *lines):
        for l in lines:
            if l not in table:
                wrong.append(f'the table has no {l!r}')
    with tempfile.TemporaryDirectory() as d:
        rows = [dict(r, function=f, symbol=f, object='x1.gcc.O1.o') for f, _, r, _ in CASES if r]
        half = [dict(function=f, kind=k, verdict=v, theorem='T') for f, l in HALF.items() for k, v in l]
        r, got, table = run(d, 'one', 'x1.gcc.O1', CASES, dict(cover=rows, safety=half))
        for f, _, _, want in CASES:
            check(f, got[f]['result'], want)
            check(f + ' counted', got[f]['counted'], 'yes' if want in ('proved', 'found') else 'no')
        check('exit', r.returncode, 1)
        clean = [c for c in CASES if c[3] != 'no truth' and c[1][0] == 'clean']
        bad = [c for c in CASES if c[3] != 'no truth' and c[1][0] == 'bad']
        k, n = sum(c[3] == 'proved' for c in clean), sum(c[3] == 'found' for c in bad)
        has(table, f'correct functions proved: {k} of {len(clean)} (', 'wrong functions PROVED SAFE (must be none): 2\n', f'  right twins alone: {k - 2} of {len(clean) - 4} (', '  functions of a wrong twin with the text of the right one: 1 of 2 (', '  wrong twins whose error the compiler removed: 1 of 2 (', '\nwrong functions that are proved, with an error of a kind that is no part of "proved": 1\n  x1.gcc.O1.o shape_bad |', '\n  x1.gcc.O1.o erasedproved_bad: C text heap-buffer-overflow:3, proved\n', '\n  x1.gcc.O1.o safe_bad | truth outside safe_bad+0x8 | rests on types:sigs,len:sigs,buffers', '\n  x1.gcc.O1.o given_bad | truth outside given_bad+0x8 | rests on types:sigs,given:ext_get,words:sum,got:fixed',
            '  1 of them rest on the stated contract of a foreign function (given:NAME)', '  given:F                    correct proved 1, right input 0', '  tls:block                  correct proved 1, right input 0', '  source:given               correct proved 1, right input 0',
            f'wrong functions with a proved input of the right kind: {n} of {len(bad)} (', f'all functions together: {k + n} of {len(clean) + len(bad)} (', f'{sum(c[3] == "no truth" for c in CASES)} of them without a known truth',
            f'also in the functions that they call: {k - len(SYSTEM)} of {len(clean)} (', '  stack:N                    correct proved 1, right input 0', '  table:fixed:SECTION        correct proved 1, right input 0', ', page_zero 1,',
            '  isa:wide                   correct proved 1, right input 0', '  one_thread                 correct proved 2, right input 0', 'proved under a name that does not count 2;', 'found at another place: x1.gcc.O1.o away_bad',
            'quiet_bad: neither the text nor the machine code showed the planted error in this function', 'lost_bad.part.0: no row in the truth', 'unsure_bad: unsure', '  without stack protector ')
        for name in ('safe_bad', 'alarm_ok', 'kind_bad', 'nothere_bad', 'length_bad', 'safeodd_bad', 'erased_bad'):
            check('looked at ' + name, any(name in l for l in table.split('to look at')[1].split('left out')[0].splitlines()), True)
        check('place', [got[f]['place'] for f in ('outside_bad', 'away_bad')], ['same', 'other'])
        check('arguments', [got[f]['arguments'] for f in ('outside_bad', 'null_bad', 'div_bad')], ['fit', '', 'fit'])
        with open(d + '/one-out/wrong.tsv') as f:
            left = {l.split('\t')[2]: l.rstrip('\n').split('\t') for l in f}
        check('wrong.tsv', left['half_bad'][6:11], ['not proved safe', 'outside', 'half_bad+0x8', 'outside@+0x8,end', 'div0'])
        check('wrong.tsv names', 'outside_bad' in left or 'quiet_bad' in left, False)
        good = [c for c in CASES if c[3] not in ('proved absent', 'false alarm', 'false alarm in a run')]
        r, got, table = run(d, 'two', 'x1.clang.O2.ssp', good, dict(cover=[dict(x, object='x1.clang.O2.ssp.o') for x in rows if x['function'] in {c[0] for c in good}], safety=half))
        check('exit without a fault', r.returncode, 0)
        has(table, 'wrong functions PROVED SAFE (must be none): 0\nwrong', '  with stack protector ', '  clang O2 ')
        r, got, table = run(d, 'old', 'x2.gcc.O2', OLD, dict(safety=safety(OLD)))
        for f, _, _, want in OLD:
            check('old ' + f, got[f]['result'], want)
        check('failed', got['f_bad']['failed'], 'shift@+0x8,end')
        check('half', got['e_bad']['half'], 'need')
        raw = {x[0]: [x] for c in IDLE for x in c[3]}
        r, got, table = run(d, 'idle', 'x3.gcc.O3', IDLE, dict(safety=safety(IDLE), raw=raw), '--no-lean')
        for f, _, _, _, want in IDLE:
            check('idle ' + f, got[f]['result'], want)
            check(f'idle {f} counted', got[f]['counted'], 'no')
        has(table, 'answers that wait for Lean: proof of a correct function 1, input for a wrong one 1, INPUT FOR A CORRECT ONE 1, PROOF OF A WRONG ONE 0')
        plans = [('a_ok', CLEAN, 'model,outside,all', 'proof waits for Lean'), ('b_ok', CLEAN, 'model,outside,all,contract@+0x8', 'not covered'), ('c_bad', ('bad', 'outside'), 'model,outside,all', 'proof waits for Lean')]
        wait = [dict(function=f, kind=k, verdict='unknown', detail='not checked by Lean') for f, *_ in plans for k in ('outside', 'all')]
        r, got, table = run(d, 'plan', 'x4.gcc.O3', plans, dict(cover=[dict(OPEN, function=f, symbol=f, object='x4.gcc.O3.o', kind='all', open=o) for f, _, o, _ in plans], safety=wait), '--no-lean')
        for f, _, _, want in plans:
            check('plan ' + f, got[f]['result'], want)
        has(table, 'PROOF OF A WRONG ONE 1', '  proof waits for Lean: x4.gcc.O3.o c_bad ')
        with open(d + '/plan-tools/said.json') as f:
            said = json.load(f)
        again = [sys.executable, HERE + '/cover.py', d + '/plan', '--out', d + '/plan-out', '--formal', d + '/plan-tools', '--no-lean']
        said['x4.gcc.O3']['cover'] = []
        with open(d + '/plan-tools/said.json', 'w') as f:
            json.dump(said, f)

        def kept():
            subprocess.run(again, capture_output=True)
            with open(d + '/plan-out/objects/x4.gcc.O3/done.json') as f:
                return bool(json.load(f)['rows']['cover'])
        check('an answer is kept while nothing changed', kept(), True)
        with open(d + '/plan-tools/.lake/build/lib/lean/A64Safe.olean.hash', 'w') as f:
            f.write('2')
        check('an answer is not kept when the Lean library changed', kept(), False)
        head = 'object function build family kind twin role side truth result covered verdict cause names beside'.split()
        os.makedirs(d + '/ub-out')
        tsv(d + '/ub-out/ub.tsv', head, [dict(object='x.gcc.O0.chk.o', function='a', build='checked', twin='ok', role='main', side='right', result='proved', names='isa:wide', beside=0),
                                         dict(object='x.gcc.O1.chk.o', function='a', build='checked', twin='ok', role='main', side='right', result='proved', beside=1),
                                         dict(object='x.gcc.O0.o', function='b', build='plain', twin='bad', role='main', side='wrong', result='FALSE_PROOF', beside=0),
                                         dict(object='x.gcc.O0.o', function='c', build='plain', twin='bad', role='main', side='text', result='text', beside=0)])
        with open(d + '/ub-out/run.json', 'w') as f:
            json.dump(dict(part='ub', lacks=['--only x']), f)

        def join(*parts):
            return subprocess.run([sys.executable, HERE + '/cover.py', '--join', *parts, '--out', d + '/all'], capture_output=True, text=True)
        r = join(d + '/two-out', d + '/ub-out')
        check('join exit', (r.returncode, r.stderr), (1, ''))
        with open(d + '/all/table.txt') as f:
            table = f.read()
        has(table, '  ub checked                 correct proved 1 of 1 ', '  ub plain                   correct proved 0 of 0 ', '  two ', 'wrong functions PROVED SAFE (must be none): 1\n  x.gcc.O0.o b |', 'NOT WHOLE: ub: --only x\n')
        check('a part twice', (join(d + '/two-out', d + '/two-out').returncode, 'come twice' in join(d + '/two-out', d + '/two-out').stderr), (1, True))
        os.makedirs(d + '/ub2-out')
        some = dict(twin='ok', role='main', side='right', verdict='unknown', beside=0)
        tsv(d + '/ub2-out/ub.tsv', head, [dict(some, object='y.gcc.O0.chk.o', function='a', build='checked', result='part', names='sanitizer'), dict(some, object='y.gcc.O0.o', function='b', build='plain', result='no check', side='', cause='no check here'),
                                          dict(some, object='y.gcc.O0.o', function='c', build='plain', twin='bad', side='wrong', result='apart', verdict='proved'), dict(some, object='y.gcc.O2.chk.o', function='a', build='checked', twin='bad', side='wrong', result='FALSE_PROOF', verdict='proved', beside=1)])
        r = join(d + '/ub2-out')
        with open(d + '/all/table.txt') as f:
            table = f.read()
        check('a false proof beside the numbers', r.returncode, 1)
        has(table, 'correct functions proved: 0 of 1 (', 'only the checks of the compiler are proved 1,', 'no part of "proved": 1\n  y.gcc.O0.o c |', 'in no number: PROVED SAFE 1, FALSE ALARM 0\n  FALSE_PROOF y.gcc.O2.chk.o a |', 'y.gcc.O0.o b: no check here', 'NOT WHOLE: ub: its options are not known')
    for names, more, want in [('stack:8M', {}, 1), ('stack:8M', dict(kind='stack'), 0), ('aligned:args', dict(kind='stack'), 1), ('stores_outside_frame', dict(kind='align'), 1), ('stores_outside_frame', dict(kind='align', inside=True), 0), ('sanitizer', {}, 1), ('sanitizer', dict(checks=True), 0), ('globals:section', dict(inside=True, checks=True), 1)]:
        check(f'{names} with {more}', len(rules.strange({names}, **more)), want)
    check('the limit of the stack is a fact about the system', rules.system({'stack:8M', 'buffers'}), {'stack:N'})
    for args, text, want in [
        ([{'ptr': 'void', 'any': True}, 'u32'], 'a0 -> 0 bytes, a1 = 2', ''), ([{'fn': ['u32'], 'ret': 'u32', 'null': True}], 'x; arguments 0', ''), ([{'fn': ['u32'], 'ret': 'u32'}], 'x; arguments 0', 'argument 0 is null, the signature forbids it'), ([{'fn': ['u32'], 'ret': 'u32'}], 'x; arguments 4096', None),
        ([PTR, 'u32'], 'with a0 -> 8 bytes, a1 = 2', ''), ([PTR, 'u32'], 'with a0 -> 8 bytes, a1 = 3', 'argument 0 has 8 bytes, the signature says 12'), ([dict(PTR, null=True), 'u32'], 'a0 = null, a1 = 0', ''),
        ([dict(PTR, null=True), 'u32'], 'a0 = null, a1 = 1', 'argument 0 is null with a length above 0'), ([{'ptr': 'u16', 'len': 1}, 'i32'], 'a0 -> 0 bytes, a1 = 4294967295', ''), ([{'ptr': 'u64', 'count': 2}], 'a0 -> 16 bytes', ''),
        ([{'ptr': 'u64', 'count': 2, 'fields': []}], 'a0 -> 16 bytes', None), ([{'ptr': 'u64', 'count': 2, 'fields': []}], 'a0 -> 24 bytes', None), ([{'ptr': 'u64', 'count': 2, 'fields': []}], 'a0 -> 8 bytes', 'argument 0 has 8 bytes, the signature says 16'),
        ([{'ptr': 'u64', 'link': [0]}], 'a0 -> object', None), ([{'ptr': 'u64', 'link': [0]}], 'a0 = null', 'argument 0 is null, the signature forbids it'), ([{'ptr': 'u64', 'len': 1, 'fields': []}, 'u32'], 'a0 -> 16 bytes, a1 = 2', None), ([{'ptr': 'u64', 'len': 1, 'fields': []}, 'u32'], 'a0 -> 8 bytes, a1 = 2', 'argument 0 has 8 bytes, the signature says 16'),
        ([{'ptr': 'u8', 'size': {'args': [1, 2], 'mul': 2, 'add': 1}}, 'u32', 'u32'], 'a0 -> 13 bytes, a1 = 2, a2 = 3', ''), (['bool'], 'x; arguments 2', 'argument 0 is a bool with the value 2'),
        ([{'ptr': 'u8', 'zero': True}], 'a0 -> 3 bytes', None), ([{'ptr': 'u8', 'zero': True}], 'a0 -> 0 bytes', 'argument 0 has 0 bytes, the signature says at least 1'), ([{'ptr': 'u16', 'zero': True}], 'a0 -> 1 bytes', 'argument 0 has 1 bytes, the signature says at least 2'), ([{'ptr': 'u8', 'zero': True, 'null': True}], 'a0 = null', ''), ([{'ptr': 'u8', 'zero': True}], 'a0 = null', 'argument 0 is null, the signature forbids it'),
        ([{'ptr': 'u32', 'end': 1}, {'ptr': 'u32', 'end_of': 0}], 'a0 -> 8 bytes, a1 -> 0 bytes', None), ([{'ptr': 'u32', 'end': 1}, {'ptr': 'u32', 'end_of': 0}], 'a0 -> 5 bytes, a1 -> 0 bytes', 'argument 0 has 5 bytes, not a multiple of 4'),
        ([{'ptr': 'u32', 'end': 1}, {'ptr': 'u32', 'end_of': 0}], 'a0 = 65536, a1 = 65544', None), ([{'ptr': 'u32', 'end': 1}, {'ptr': 'u32', 'end_of': 0}], 'a0 = 65544, a1 = 65536', 'argument 1 is before argument 0'), ([{'ptr': 'u32', 'end': 1}, {'ptr': 'u32', 'end_of': 0}], 'a0 = 65536, a1 = 65539', 'argument 0 has 3 bytes, not a multiple of 4'),
        ([{'ptr': 'u32', 'cases': [{'arg': 1, 'op': '==', 'to': 0, 'count': 0}, {'count': 1}]}, 'u32'], 'a0 -> 4 bytes, a1 = 1', ''), ([{'ptr': 'u32', 'cases': [{'arg': 1, 'op': '==', 'to': 0, 'count': 0}, {'count': 1}]}, 'u32'], 'a0 -> 0 bytes, a1 = 0', ''),
        ([{'ptr': 'u32', 'cases': [{'arg': 1, 'op': '==', 'to': 0, 'count': 0}, {'count': 1}]}, 'u32'], 'a0 -> 8 bytes, a1 = 1', 'argument 0 has 8 bytes, the signature says 4'), ([{'ptr': 'u32', 'null': True, 'cases': [{'arg': 1, 'op': '==', 'to': 0, 'count': 0}, {'count': 1}]}, 'u32'], 'a0 = null, a1 = 1', 'argument 0 is null with a length above 0'),
        ([{'ptr': 'u32', 'cases': [{'arg': 1, 'op': '==', 'to': 0, 'count': 0}, {'count': 1}]}, 'u32'], 'a0 -> 4 bytes', None),
        (['u32'], 'nothing said', None), (['u32', 'u32'], 'x; arguments 1', None)]:
        check(text, rules.breaks(args, text), want)
    import ptr_cover
    x, m, t = dict(yes(), arguments='', fit=True), dict(twin='bad', role='main', touch='below'), dict(zip(TRUTH, ('o', 'f', 'bad', 'outside', 'g+0x8', '', '', 'run', '', '', '')))
    for owner, want in (('own', 'proved absent'), ('below:g', 'proved absent'), ('caller:g', 'proved, error of the caller'), ('', 'proved absent')):
        check('owner ' + owner, ptr_cover.judge(x, m, dict(t, owner=owner)), want)
    check('a clone that holds the mistake', ptr_cover.judge(x, dict(m, touch='own', role='clone'), dict(t, owner='caller:g')), 'proved absent')
    def told(touch, role, c_text, *others, **more):
        world = [dict(object='o', function=f, inst='i', twin='bad', role=role, touch=touch, **more) for f in ('f', *(o for o, _ in others))]
        cover.show(world, {('o', 'f'): dict(t, verdict='clean', kind='', c_text=c_text), **{('o', o): dict(t, verdict=v) for o, v in others}})
        return world[0]['side'], bool(world[0]['lost'])
    for what, got, want in [('shows only in the caller', told('own', 'helper', 'clean:0', ('use', 'bad')), ('', True)), ('shows only in the caller, C text wrong too', told('own', 'helper', 'heap-use-after-free:1', ('use', 'bad')), ('', True)),
                            ('calls a wrong function and stays quiet', told('below', 'main', 'clean:0', ('get', 'bad')), ('', True)), ('the compiler removed it', told('below', 'main', 'heap-buffer-overflow:1', ('get', 'bad')), ('erased', False)),
                            ('nobody saw it', told('own', 'main', 'clean:0', ('get', 'clean')), ('', True)), ('a clone that nobody saw', told('own', 'clone', '', ('get', 'clean')), ('', True)), ('a clone of a twin that was seen', told('own', 'clone', '', ('get', 'bad')), ('', True)),
                            ('a helper that nobody saw', told(None, 'helper', 'clean:0', ('main', 'clean')), ('', True)), ('a helper of a twin that was seen', told(None, 'helper', 'clean:0', ('main', 'bad')), ('', True)), ('ub, seen nowhere', told(None, 'main', 'bad', group='A', kind='div0'), ('', True))]:
        check(what, got, want)
    ub = dict(m, group='B', kind='align')
    for kind, note, want in (('align', 'align', cover.BESIDE), ('signed', 'signed:add_overflow', cover.BESIDE), ('read', 'read', 'proved absent'), ('align', 'align,write', 'proved absent')):
        check(f'ub {kind} {note}', ptr_cover.plain(x, ub, dict(t, kind=kind, note=note)), want)
    check('ub end', ptr_cover.plain(dict(hit('end', 'endless'), fit=True), dict(ub, kind='end', group='A'), dict(t, kind='end', note='end')), 'found')
    tool = os.path.join(HERE, '..', '..', 'A64Stave')
    if os.path.exists(tool + '/objects.py'):
        import truth
        ran = [dict(code='ok', same='same')] * truth.NIN
        every = (1 << truth.NIN) - 1
        gone = [dict(end='error', hash='', errors=[dict(kind='stack-buffer-overflow', line=7, dir=1, msg='', name='b', off=16, size=16)])] * truth.NIN
        load = 0xb9400000 | 31 << 5
        for what, sites, want in [('a fixed index in another variable', [(('f', 8, 'x.c:7', load), 1000, every, 0, 0, 1, 4)], True), ('only its own array', [(('f', 8, 'x.c:7', load), 1001, every, 0, 0, 1, 4)], False),
                                  ('nothing left on the line', [(('f', 8, 'x.c:9', load), 1000, every, 0, 0, 1, 4)], False), ('a store on the line of a load', [(('f', 8, 'x.c:7', load), 1000, every, 0, 0, 2, 4)], False)]:
            out, only, *_ = truth.judge('f', dict(runs=ran, sites=sites), gone, {1000: 'a', 1001: 'b'})
            check(what, (out, 'neighbour' in only), ([], want))
        clean = [dict(end='ok', hash='', errors=[])] * truth.NIN
        out, *_ = truth.judge('f', dict(runs=[dict(code='result', same='same', near=3)] + ran[1:], sites=[]), clean, {})
        check('a wrong result', [(e[2], e[4]) for e in out], [('result', 'the result has too few elements behind it')])
        with tempfile.TemporaryDirectory() as d:
            open(d + '/a.c.json', 'w').close()
            truth.fresh(d, 'one')
            first = os.listdir(d)
            open(d + '/a.c.json', 'w').close()
            truth.fresh(d, 'one')
            check('results of the runs are dropped when the programs changed, and only then', (first, len(os.listdir(d))), (['STAMP'], 2))
        text = truth.returns([('f', [PTR, 'u32'], {'ptr': 'u32', 'in': 0, 'count': 2}), ('g', ['u32'], 'u32'), ('h', [PTR, 'u32'], {'ptr': 'u32', 'null': True})])
        check('only a contract of the result is checked', 'how[])(u64, const u64 *) = {result0, 0, 0}' in text and 'if (n < (2) * 4) return 3;' in text, True)
    if os.path.exists(tool + '/verdict.py'):
        sys.path.insert(0, tool)
        import verdict
        check('names of verdict.py that the count refuses', sorted(set(verdict.NAMED) - rules.NAMED), [])
        check('names of the count that verdict.py refuses', sorted(rules.NAMED - set(verdict.NAMED)), [])
        check('a refused name stands in no list', sorted(rules.REFUSED & (rules.NAMED | set(rules.OF_KIND) | rules.BESIDE_OUTSIDE | rules.OF_CHECKS | set(verdict.NAMED))), [])
        check('names with a function', sorted(verdict.NAMED_OF), sorted(rules.OF))
        words = 'stack:0 stack:8388608 stack:8388609 stack: stack:8M stack:N stack:(a0+1)*48 top_byte page_zero guard:fixed guard: table:fixed table:fixed: table:fixed:.rodata table:fixed:.rodata.cst8 table:fixed:.rodataX table:fixed:.data table:fixed:.data.rel table:fixed:.data.rel.ro.local ' \
            'table:fixed:SECTION not_null:a0 not_null:a12 not_null: not_null not_null:x ends:a1 ends objects:apart stops:abort effects:table contract: contract:memcpy contract:old_f contract:ext_sum contract:__aarch64_cas8_sync contract:__aarch64_cas3_sync contract:__stack_chk_fail callee:f words:f words: given:ext_sum given: pointer:x got:fixed got: tls:block tls: border:source border: source:given source: lifecycle:arena lifecycle:bailout addresses blocks globals:section border:base stack:0:x args_writable stores_outside_frame loaded_alive aligned:args quad_elems sanitizer'.split()
        check('the same names count in both programs', [w for w in words if verdict.named(w) == bool(rules.strange({w}))], [])
        check('a name that only a checked build may use is no name here and stands apart', (bool(rules.strange({'addresses'})), rules.system({'addresses', 'buffers'})), (True, {'addresses'}))
        for given in ([dict(PTR, overlap=[1]), PTR, 'u32'], [{'fn': [], 'null': True}], [{'fn': []}], [{'ptr': 'u8', 'zero': True}], ['u32'], None):
            for w in ('objects:apart', 'not_null:a0', 'ends:a0', 'not_null:a3', 'top_byte'):
                check(f'{w} against {given}', bool(verdict.against({w}, given)), bool(rules.denied({w}, given)))
    print(len(CASES) + len(OLD) + len(IDLE) + len(plans), 'cases,', len(wrong), 'wrong', *wrong, sep='\n' if wrong else ' ')
    sys.exit(bool(wrong))


main()
