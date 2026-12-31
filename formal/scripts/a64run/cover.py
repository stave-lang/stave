#!/usr/bin/env python3
import contextlib, os, re, signal, stat, subprocess, sys, tempfile, time, types

HERE = os.path.dirname(os.path.abspath(__file__))
STAVE = os.path.join(HERE, '..', '..', 'A64Stave')
sys.dont_write_bytecode = True
sys.path[:0] = [STAVE, os.path.join(STAVE, '..', 'A64Run')]
import atomics, chain, extra, fresh, leanrun, objects, outside, own, results, shapes, silent, verdict

TOOL = '''#!{python}
import os, sys, time
n = sys.stdin.readline().split()[1]
with open(os.environ['STUB_LOG'], 'a') as f:
    f.write('run\\n')
if n == 'old_slow':
    time.sleep(60)
if n == 'old_crash':
    os.abort()
def write(end, name, blocks=2):
    with open(os.path.join(sys.argv[1], n + end), 'w') as f:
        f.write('import A64Safe.SumTac\\n\\nopen A64 A64Run\\n\\ndef x := 1\\n\\n' + ''.join(f'theorem {{n}}.vc{{k}} : True := trivial\\n\\n' for k in range(blocks)) +
                f'theorem {{n}}.holds : True := trivial\\n\\ntheorem {{n}}.safe : True := trivial\\n\\n#print axioms {{name}}.safe\\n')
if n == 'old_none':
    print(n + '\\t\\tend\\tunknown\\t\\tno measure')
    sys.exit()
if n == 'old_seen':
    print(n + '\\t+0x4\\tdiv0\\tinput\\t\\tseen in a run of the model, no theorem')
    sys.exit()
if n == 'old_again' and 'firm' not in sys.argv:
    print(n + '\\t\\tend\\tunknown\\t\\tno measure')
    sys.exit()
if n in ('old_firm', 'old_again', 'old_shaky') and 'firm' in sys.argv:
    write('.firm0.lean', 'old_refuse' if n == 'old_shaky' else n)
    print(n + '\\t+0x8\\tcrosses\\topen\\t' + n + '.safe\\tthe index stays in bytes 0 to 7')
    print(n + '\\t+0xc\\tcrosses\\tunknown\\t\\tstray')
elif 'firm' in sys.argv:
    write('.firm0.lean', 'old_refuse', 3)
else:
    write('.safe.lean', 'old_refuse' if n in ('old_refuse', 'old_wide', 'old_firm', 'old_shaky') else n)
if n in ('old_firm', 'old_shaky') and 'firm' not in sys.argv:
    print(n + '\\t+0x8\\tcrosses\\topen\\t' + n + '.safe\\tthe index stays in bytes 0 to 3')
if n == 'old_wide':
    write('.more1.lean', n)
print(n + '\\t\\tall\\topen\\t' + n + '.safe\\tevery run ends')
'''


NEEDS = '''#!{python}
import os, sys
n = sys.stdin.readline().split()[1]
if not os.environ.get('LEAN_PATH', '').endswith(os.path.join('.lake', 'build', 'lib', 'lean')):
    t = [n, 'unknown', '', 'needs', '', '', 'Lean does not find the library of the proofs']
elif n == 'old_bare':
    t = [n, 'proved', n + '.need', 'agrees', 'a0[0 .. 4*a1) read', 'fn old_bare w 2 p4@1 w 0 d65f03c0', '']
elif n == 'old_free':
    t = [n, 'proved', n + '.need', 'needs', 'a0[0 .. 4*a1) read', 'fn old_free w 2 p4@1 w 0 d65f03c0', 'not in the signature']
else:
    sys.exit(3)
with open(os.path.join(sys.argv[1], 'needs.tsv'), 'w') as f:
    f.write('\\t'.join(t) + '\\n')
'''


PASS = '''#!{python}
import os, sys
asked = dict(l.split()[1:3] for l in sys.stdin.read().splitlines())
names = list(asked)
with open(os.environ['STUB_LOG'], 'a') as f:
    f.write('pass ' + ' '.join(names) + ' / ' + ' '.join(sys.argv[2:]) + '\\n')
if 'old_crash' in names:
    sys.exit(3)
rows = []
HALF = 'not lifted: return at +4: x0 or d0 holds no known value of the result type'
SAID = {{'old_leaf': ('alone', '-', 'the contract has no form that a caller can check'), 'old_breaks': ('open', '-', 'not lifted: call at +0: an argument without a known value'),
        'old_weak': ('open', '-', 'no complete theorem: old_weak  end unknown  no measure'), 'old_number': ('open', '-', HALF), 'old_hurt': ('open', '-', 'not lifted: call at +0: no value')}}
for n in names:
    half = n == 'old_nothing' and asked[n] == 'x'
    print('\\t'.join([n, *(('open', '-', '', HALF) if half else (SAID[n][0], SAID[n][1], 'buffers', SAID[n][2]) if n in SAID else ('own', 'callee', 'buffers', ''))]))
    if n == 'old_nothing' and not half:
        rows += [(n, '', k, 'open', n + '.own', 'every own function returns') for k in ('outside', 'whole')]
        with open(os.path.join(sys.argv[1], n + '.lean'), 'w') as f:
            f.write('#print axioms ' + n + '.own\\n')
    elif n in ('old_open', 'old_shy', 'old_far', 'old_weak'):
        with open(os.path.join(sys.argv[1], n + '.lean'), 'w') as f:
            f.write('refused ' * (n == 'old_far' or n == 'old_shy' and n not in sys.argv[2:]) + '#print axioms ' + n + '.own\\n')
        rows += [(n, '', k, 'open', n + '.own', 'every own function returns, once Lean accepts the theorem; [assume buffers]') for k in (('outside',) if n == 'old_weak' else ('outside', 'whole'))]
        rows.append((n, '+0x4', 'beside', 'if_one_array', n + '.own', 'area'))
    elif n == 'old_breaks':
        rows += [(n, '+0x8', 'contract', 'input', '', 'seen in a run of the model, no theorem'), (n, '', 'outside', 'part', n + '.outside', 'no plan')]
with open(os.path.join(sys.argv[1], 'pass.tsv'), 'w') as f:
    f.write(''.join('\\t'.join(r) + '\\n' for r in rows))
'''


class Args:
    name, jobs, block_limit, lean_limit, no_lean = 'x', 2, 2, 5, False


def lean(a, path, more='', olean=None):
    with open(path) as f:
        src = f.read()
    with open(os.environ['STUB_LOG'], 'a') as f:
        f.write('lean\n')
    if olean:
        return set(), {'old_bent': 'type mismatch'} if 'old_bent.vc1' in src else {}, 1 if 'old_bent.vc1' in src else 0
    whole = 'def x' in src
    if whole and re.search(r'old_(late|bent|stuck)\.vc0', src):
        return set(), {}, None
    good, errors, code = set(), {}, 0
    for n in re.findall(r'(?m)^#print axioms (\S+)\.safe$', src):
        if n == 'old_refuse':
            errors, code = {m: 'type mismatch' for m in re.findall(r'(?m)^theorem (old_\w+)\.safe', src) if m in ('old_refuse', 'old_wide', 'old_firm', 'old_shaky')}, 1
        else:
            good.add(n + '.safe')
    return good, errors, code


def row(n, kind, said, theorem='', detail='', at=''):
    return [n, at, kind, said, theorem, detail, '']


def owned(a, path, more='', olean=None):
    with open(path) as f:
        text = f.read()
    return (set(), {'': 'type mismatch'}, 1) if 'refused' in text else (set(re.findall(r'#print axioms (\S+)', text)), {}, 0)


def passes(top, same):
    program = types.SimpleNamespace(key=lambda d: d.name)
    calls = {'nothing': ['leaf'], 'number': ['leaf'], 'leaf': [], 'open': ['leaf'], 'shy': ['open'], 'far': ['leaf'], 'weak': ['leaf'], 'breaks': ['leaf'], 'done': ['leaf'], 'leans': ['leaf'], 'crash': ['alone'], 'alone': [], 'lost': ['alone2'], 'alone2': [], 'torn': [], 'hurt': ['torn'], 'mute': ['leaf']}
    who = {n: objects.Def('/x.o', n, 1, 4 * k, 4, 1) for k, n in enumerate(calls)}
    old, a, tool = (outside.slots, outside.request), Args(), os.path.join(top, own.TOOL)
    program.said = {objects.place(d): (d, [], {'nothing': 'void', 'number': 'u64'}.get(n, 'u32')) for n, d in who.items()}
    program.said[objects.place(who['mute'])] = (who['mute'], None, 'u32')

    def slots(program, d):
        if d.name == 'torn':
            raise objects.Refused('no code')
        return ['@0'], [*(who[c] for c in calls[d.name]), objects.Def('', 'foreign', 0, 0, 0, 0)]

    outside.slots = slots
    outside.request = lambda program, d: None if d.name in ('lost', 'alone2', 'mute') or not outside.slots(program, d) else f'fn old_{d.name} {outside.answer(program, d)} 0 0 d65f03c0'
    a.out, a.name = top, 'z'
    table = [row(n, 'model', 'unknown', '', 'not lifted')[:6] for n in calls if n not in ('done', 'leans')] + [row('open', 'whole', 'unknown')[:6], row('open', 'freed', 'unknown')[:6], ALL('done')[:6], ALL('leans', 'every run ends; assumes of leaf: it returns')[:6]]
    try:
        with open(os.devnull, 'w') as sink, contextlib.redirect_stderr(sink):
            same('own calls without the program', own.settle(a, program, who, table, tool, 'library', owned), (table, []))
            with open(tool, 'w') as f:
                f.write(PASS.format(python=sys.executable))
            os.chmod(tool, os.stat(sys.executable).st_mode | stat.S_IXUSR)
            open(os.environ['STUB_LOG'], 'w').close()
            got, broken = own.settle(a, program, who, table, tool, 'library', owned)
            halves, program.halves = program.halves, set()
            again = own.settle(a, program, who, table, tool, 'library', owned)
            a.no_lean, a.name = True, 'zz'
            bare, _ = own.settle(a, program, who, table, tool, 'library', owned)
    finally:
        outside.slots, outside.request = old
    said = {}
    for t in got:
        if t[3] != 'hint':
            said.setdefault(t[0], []).append((t[2], t[3], t[4]))
    noform = 'the call goes to leaf, which has no contract: the contract has no form that a caller can check'
    same('the reason of a64pass stays', {t[0]: t[5] for t in got if t[2:4] == [verdict.OWN, 'hint']},
         {'breaks': f'not lifted: call at +0: an argument without a known value; {noform}', 'weak': 'no complete theorem: end: no measure', 'far': 'Lean does not accept the theorem with the callees: type mismatch',
          'number': 'not lifted: return at +4: x0 or d0 holds no known value of the result type', 'crash': 'a64pass stopped with exit 3: ',
          'lost': 'not asked: a64pass has no form for the types of its signature', 'hurt': 'not lifted: call at +0: no value; the call goes to torn, which has no contract: no code', 'mute': 'not asked: its signature is not known'})
    same('only the low half of what a void function leaves is asked for', (sorted(halves), outside.result('u64', True), outside.result('u32', True)), ([objects.place(who['nothing'])], 'x', 'w'))
    good = [('outside', 'proved', 'own'), ('whole', 'proved', 'own'), ('beside', 'if_one_array', 'own')]
    left = [('model', 'unknown', '')]
    same('own calls', {n: sorted(said[n]) for n in calls if n not in ('done', 'leans')},
         {**{n: left for n in calls if n not in ('done', 'leans')}, 'nothing': good[:2], 'open': sorted([('freed', 'unknown', ''), *good]), 'shy': sorted(good), 'breaks': sorted([*left, ('contract', 'input', '')])})
    same('alone caller names uncontracted own callee', own.reasons(program, {'top': (who['open'], ['leaf']), 'leaf': (who['leaf'], [])}, {'top': ('', 'no contract'), 'leaf': ('', 'the contract has no form that a caller can check')})('top'), noform)
    same('rows that were proved stay', (said['done'], said['leans']), ([('all', 'proved', 'safe')], [('all', 'proved', 'safe')]))
    same('own calls broken', (len(broken), again), (1, (got, broken)))
    same('own calls without Lean', [t for t in bare if t[4] == 'own' or t[2] == 'whole' and t[3] != 'unknown'], [])
    with open(os.environ['STUB_LOG']) as f:
        log = [l.split() for l in f]
    same('the names that Lean refused, with their callees, get the wider text', [l[l.index('/') + 1:] for l in log if l[-1] != '/'], [['old_breaks', 'old_far', 'old_leaf', 'old_open', 'old_shy']])
    same('a function whose rows are all proved is not asked for', any('old_done' in l for l in log), False)


class Program:
    def __init__(self, sigs):
        self.said, self.objects, self.names, self.at = {}, {}, {}, {}
        self.types = types.SimpleNamespace(rows={n: 1 for n in sigs}, given=set())
        for k, (n, (args, words)) in enumerate(sigs.items()):
            d = objects.Def('/x.o', n, 1, 4 * k, 4 * len(words), 1)
            self.names[n] = d
            self.said[objects.place(d)] = (d, args, 'u32')
            self.objects['/x.o'] = self
        self.elf, self.relocs, self.syms = self, {}, []
        self.words = {d.value: sigs[n][1] for n, d in self.names.items()}

    def data(self, section, value, size):
        return b''.join(int(w, 16).to_bytes(4, 'little') for w in self.words[value])

    def key(self, d):
        return d.name


RET, DIV, LSL = 'd65f03c0', '1ac10800', '1ac12000'
ALL = lambda n, detail='every run ends': row(n, 'all', 'proved', 'safe', detail)
TWO = [{'ptr': 'u32', 'len': 2, 'overlap': [1]}, {'ptr': 'u32', 'len': 2}, 'u32']
SIGS = {
    'whole': (['u32'], [RET]), 'strict': (['u32', 'u32'], [DIV, RET]), 'gap': (['u32'], [RET]), 'bad': (['u32'], [DIV, RET]), 'run': (['u32'], [RET]), 'cut': (['u32'], [LSL, RET]),
    'array': (['u32'], [RET]), 'refused': (['u32'], [RET]), 'nothing': (['u32'], [RET]), 'untyped': (None, [RET]), 'asks': (['u32'], [RET]), 'asked': (['u32'], [RET]),
    'uses': (['u32'], [RET]), 'copies': (['u32'], [RET]), 'loop': (['u32'], [RET]), 'odd': ([{'ptr': 'u32', 'len': 1, 'strange': 2}, 'u32'], [RET]), 'signed': ([{'ptr': 'u32', 'len': 1}, 'i32'], [RET]),
    'takes': ([{'ptr': 'u32', 'len': 1}, 'u32'], [RET]), 'gives': (['u32'], [RET]), 'mark': (['u32'], [DIV, RET]), 'kept': (['u32'], [RET]),
    'strange': (['u32'], [RET]), 'stops': (['u32'], [RET]), 'text': ([{'ptr': 'u8', 'zero': True}], [RET]), 'inner': (['u32'], [RET]), 'needed': (['u32'], [RET]), 'user': (['u32'], ['97ffffff', RET]), 'root': (['u32'], [RET]), 'fresh': (['u32'], [RET]), 'quiet': (['u32'], [RET]), 'tilt': (['u32'], [RET]),
    'spans': (['u32'], [RET]), 'spans_named': (['u32'], [RET]), 'spans_alone': (['u32'], [RET]),
    'half': (['u32'], [RET]), 'lone': (['u32'], [RET]), 'hidden': (['u32'], [DIV, RET]), 'away': (['u32'], [RET]), 'calls': (['u32'], [RET]), 'lane': (['u32'], [RET]), 'even': ([{'ptr': 'u32', 'len': 1, 'align': 4}, 'u32'], [RET]),
    'given': (['u32', 'u32'], ['97ffffff', RET]), 'crossed': (['u32'], [RET]), 'top': (['u32'], ['97ffffff', RET]), 'higher': (['u32'], ['97ffffff', RET]), 'mute': (['u32'], [RET]), 'trusts': (['u32'], ['97ffffff', RET]), 'shown': (['u32'], [RET]), 'placed': (['u32'], [RET]), 'based': (['u32'], [RET]), 'read_by': (['u32'], [RET]),
    'filled': (['u32'], [RET]), 'twice': (TWO, [RET]), 'shared': (TWO, [RET]), 'maybe': ([{'fn': ['u32'], 'ret': 'u32', 'null': True}], [RET]), 'endless_text': ([{'ptr': 'u8', 'len': 1}, 'u32'], [RET]), 'deep': (['u32'], [RET]), 'deeper': (['u32'], [RET]), 'page': (['u32'], [RET]),
    'flag_two': (['u32', 'bool'], [RET]), 'flag_one': (['u32', 'bool'], [RET]), 'flag_flat': (['u32', 'bool'], [RET]),
}
NEED = lambda n: row(n, 'need', 'proved', 'rooted', f'needs: a0[0 .. 4*a1) read; [assume need:{n}]')
ROWS = {
    'whole': [row('whole', 'model', 'unknown', '', 'not lifted: a pointer argument'), ALL('whole')],
    'strict': [row('strict', 'div0', 'proved', 'strict', 'for all inputs', '+0x0')],
    'gap': [row('gap', 'div0', 'proved', 'strict', '', '+0x0'), row('gap', 'end', 'unknown', '', 'no measure')],
    'bad': [row('bad', 'div0', 'input', 'traps', 'divisor 0', '+0x0'), row('bad', 'end', 'unknown', '', 'no measure')],
    'run': [row('run', 'div0', 'input', '', 'seen in a run of the model, no theorem', '+0x0')],
    'cut': [row('cut', 'shift', 'input', 'wide', 'amount 40', '+0x0')],
    'array': [row('array', 'end', 'proved', 'ends'), row('array', 'access', 'if_one_array', '', 'area', '+0x4')],
    'refused': [row('refused', 'model', 'unknown', '', 'not lifted: vector instruction at +4')],
    'asks': [row('asks', 'div0', 'input', '', 'seen in a run of the model with invented answers of the callee, no theorem', '+0x0')],
    'asked': [ALL('asked', 'every run ends; assumes of foreign: it returns')],
    'uses': [ALL('uses', 'every run ends; assumes of gap: it returns')],
    'copies': [ALL('copies', 'every run ends; assumes of memcpy: it returns')],
    'loop': [ALL('loop', 'every run ends; assumes of loop: it returns')],
    'odd': [ALL('odd')], 'signed': [ALL('signed')], 'takes': [ALL('takes', 'every run ends; assumes of a0: mapped for the whole length')],
    'gives': [ALL('gives', 'every run ends; assumes of takes: it returns')],
    'mark': [row('mark', 'model', 'unknown', '', 'not lifted'), row('mark', 'outside', 'proved', 'outside'), row('mark', 'end', 'proved', 'ends')],
    'kept': [ALL('kept'), row('kept', 'freed', 'unknown', '', 'a use after free')],
    'fresh': [ALL('fresh'), row('fresh', 'new_kind', 'unknown', '', 'a kind that the theorem does not know')],
    'text': [row('text', 'whole', 'proved', 'settled', 'every run ends'), row('text', 'outside', 'proved', 'outside', 'no access outside the buffers; a text ends with a zero byte: a0 [assume ends:a0]')],
    'inner': [ALL('inner', 'every run ends; [assume contract:old_other]')],
    'strange': [ALL('strange', 'every run ends; [assume no_pac new_guess]')], 'stops': [ALL('stops', 'every run ends or stops in abort, which does not return; [assume contract:abort]')], 'needed': [ALL('needed', 'every run ends; [assume need:needed]')], 'root': [ALL('root', 'every run ends; [assume need:root]')],
    'spans': [row('spans', 'whole', 'proved', 'settled', 'every run ends'), row('spans', 'outside', 'proved', 'outside', 'no access outside the buffers; assumes of foreign: it returns')],
    'spans_named': [row('spans_named', 'whole', 'proved', 'settled', 'every run ends'), row('spans_named', 'outside', 'proved', 'outside', 'no access outside the buffers; [assume contract:memcpy]')],
    'spans_alone': [row('spans_alone', 'whole', 'proved', 'settled', 'every run ends')],
    'quiet': [ALL('quiet'), row('quiet', 'stack', 'unknown', '', 'depth')], 'tilt': [ALL('tilt'), row('tilt', 'align', 'input', 'tilts', 'address 2')],
    'half': [NEED('half'), row('half', 'model', 'unknown', '', 'not lifted: a pointer argument')], 'lone': [NEED('lone')],
    'hidden': [NEED('hidden'), row('hidden', 'model', 'unknown', '', 'not lifted'), row('hidden', 'outside', 'proved', 'outside')], 'away': [row('away', 'outside', 'proved', 'outside')],
    'calls': [ALL('calls', 'every run ends; assumes of whole: it returns')], 'lane': [ALL('lane', 'every run ends; [assume isa:wide aligned:atomic excl_ends len:ptrdiff]')], 'even': [ALL('even')],
    'crossed': [ALL('crossed'), row('crossed', 'crosses', 'unknown', '', 'a fixed place outside every variable', '+0x0')], 'top': [ALL('top')], 'higher': [ALL('higher')], 'trusts': [ALL('trusts')],
    **{n: [row(n, 'whole', 'proved', 'settled'), row(n, 'outside', 'proved', 'outside'), row(n, 'crosses', 'proved', 'settled', f'the index stays in bytes 0 to 15; [assume {said}]', '+0x8')]
       for n, said in (('placed', 'border:debug'), ('based', 'border:debug border:base'))},
    'read_by': [ALL('read_by'), row('read_by', 'border', 'hint', '', 'accesses start from their variables; [assume border:source source:given]')],
    'given': [row('given', 'model', 'unknown', '', 'not lifted'), row('given', 'outside', 'proved', 'own'), row('given', 'whole', 'proved', 'own')],
    'twice': [ALL('twice', 'every run ends; the buffers lie apart from each other [assume objects:apart]')], 'shared': [ALL('shared')], 'maybe': [ALL('maybe', 'every run ends; [assume not_null:a0]')],
    'endless_text': [ALL('endless_text', 'every run ends; [assume ends:a0]')], 'deep': [ALL('deep', 'every run ends; [assume stack:64 top_byte]')], 'deeper': [ALL('deeper', 'every run ends; [assume stack:8388609 top_byte]')],
    'page': [ALL('page', 'every run ends; [assume page_zero]')],
    **{n: [row(n, 'outside', 'input', 'leaves', f'load of 4 bytes at g0 + 8{said}', '+0x0')] for n, said in (('flag_two', ' with a0 = 7, a1 = 2'), ('flag_one', ' with a0 = 7, a1 = 257'), ('flag_flat', '; arguments 7, 2'))},
    'filled': [row('filled', 'outside', 'proved', 'outside'), row('filled', 'unread', 'proved', 'unread', 'no byte is read before it is written')],
    'shown': [row('shown', 'outside', 'input', 'leaves', 'a load past the end; [assume effects:table]', '+0x0')],
}
WANT = {'whole': 'proved', 'strict': 'proved', 'gap': 'unknown', 'bad': 'input', 'run': 'input', 'cut': 'input', 'array': 'if_one_array', 'refused': 'refused', 'nothing': 'unknown', 'untyped': 'unknown',
        'asks': 'unknown', 'asked': 'proved', 'uses': 'unknown', 'copies': 'unknown', 'loop': 'unknown', 'odd': 'unknown', 'signed': 'proved', 'takes': 'proved', 'gives': 'unknown', 'mark': 'unknown', 'kept': 'unknown', 'fresh': 'unknown',
        'strange': 'proved', 'stops': 'proved', 'text': 'proved', 'inner': 'proved', 'needed': 'unknown', 'user': 'unknown', 'root': 'proved', 'quiet': 'proved', 'tilt': 'proved', 'spans': 'proved', 'spans_named': 'proved', 'spans_alone': 'unknown',
        'half': 'unknown', 'lone': 'unknown', 'hidden': 'unknown', 'away': 'unknown', 'calls': 'proved', 'lane': 'proved', 'even': 'proved', 'crossed': 'unknown', 'top': 'unknown', 'higher': 'unknown', 'mute': 'unknown', 'trusts': 'unknown',
        'given': 'proved', 'shown': 'input', 'placed': 'proved', 'based': 'proved', 'read_by': 'proved', 'twice': 'unknown', 'shared': 'proved', 'maybe': 'unknown', 'endless_text': 'unknown', 'deep': 'proved', 'deeper': 'proved', 'page': 'proved', 'flag_two': 'unknown', 'flag_one': 'input', 'flag_flat': 'unknown', 'filled': 'unknown'}
YES = {'whole', 'stops', 'strict', 'bad', 'signed', 'takes', 'text', 'root', 'quiet', 'tilt', 'spans_named', 'calls', 'lane', 'even', 'given', 'placed', 'read_by', 'shared', 'deep', 'flag_one'}


BL, FRAME = '97ffffff', ['d10083ff', 'b90007e0', 'b94007e0', '910083ff', RET]
AMOUNT = f'{verdict.LANES}: nothing says that each amount is below the width'
WHOLE = lambda n, detail='every run ends': [row(n, 'whole', 'proved', 'settled', detail), row(n, 'outside', 'proved', 'outside', 'no access outside the buffers')]
FREE = lambda n: row(n, 'none', 'proved', 'strict', 'every run ends, and nothing in these words can fail')
CASES = {
    'lanes_said': (['6ea04400', RET], [*WHOLE('lanes_said'), row('lanes_said', 'shift', 'unknown', '', AMOUNT, '+0x0')], 'no', ''),
    'lanes_mute': (['6ea04400', RET], WHOLE('lanes_mute'), 'no', ''),
    'lanes_all': (['5ee04400', RET], [ALL('lanes_all')], 'no', ''),
    'lanes_not': (['6ea08400', RET], WHOLE('lanes_not'), 'yes', 'types:sigs'),
    'word_shift': ([LSL, RET], [*WHOLE('word_shift'), row('word_shift', 'shift', 'unknown', '', 'no bound', '+0x0')], 'yes', 'types:sigs'),
    'free': ([RET], [FREE('free')], 'yes', 'types:sigs'),
    'free_open': ([RET], [FREE('free_open'), row('free_open', 'end', 'unknown', '', 'no measure')], 'no', ''),
    'spill': (FRAME, [ALL('spill')], 'no', 'border:base types:sigs'),
    'saves': (['a9bf7bfd', 'a8c17bfd', RET], [ALL('saves')], 'yes', 'types:sigs'),
    'section': ([RET], [ALL('section', 'every run ends; g0 is a whole section of 16 bytes')], 'no', 'globals:section types:sigs'),
    'sum': (['4e21d400', RET], [ALL('sum', 'every run ends; [assume isa:wide need:sum]')], 'yes', 'fpcr0 isa:wide need:sum types:sigs'),
    'asks_sum': ([BL, RET], [ALL('asks_sum')], 'yes', 'fpcr0 isa:wide types:sigs'),
    'floats': (['4e21d400', RET], [ALL('floats', 'every run ends; [assume isa:wide border:debug]')], 'yes', 'border:debug fpcr0 isa:wide types:sigs'),
    'asks_floats': ([BL, RET], [ALL('asks_floats')], 'yes', 'border:debug fpcr0 isa:wide types:sigs'),
    'soft': ([RET], [ALL('soft'), row('soft', 'weak', 'hint', '', 'the symbol is weak; [assume weak:memset]')], 'no', 'types:sigs weak:memset'),
    'asks_soft': ([BL, RET], [ALL('asks_soft')], 'no', 'types:sigs weak:memset'),
    'low': ([RET], [ALL('low', 'every run ends; [assume stack:5000000]')], 'yes', 'stack:5000000 types:sigs'),
    'mid': ([BL, RET], [ALL('mid', 'every run ends; [assume stack:3000000 callee:low]')], 'yes', 'callee:low stack:8000000 types:sigs'),
    'high': ([BL, RET], [ALL('high', 'every run ends; [assume stack:3000000 callee:mid]')], 'no', 'callee:low callee:mid stack:11000000 types:sigs'),
    'deep_in': ([RET], [ALL('deep_in', 'every run ends; [assume stack:64]')], 'yes', 'stack:64 types:sigs'),
    'held': ([BL, RET], [ALL('held', 'every run ends; [assume stack:96]')], 'yes', 'stack:96 types:sigs'),
    'no_size': ([RET], [ALL('no_size', 'every run ends; [assume stack:?]')], 'no', 'stack:? types:sigs'),
}
SIG = "def old_{}.unit : Fn where\n  words := []\n  sig := ⟨[.w, .w], .w, {}, [2, 3], false⟩\n\n"


def naming(same):
    program = Program({n: (['u32', 'u32'], w) for n, (w, *_) in CASES.items()})
    at = 0
    for n, d in list(program.names.items()):
        program.names[n] = d = d._replace(value=at)
        at += d.size
    program.said = {objects.place(d): (d, ['u32', 'u32'], 'u32') for d in program.names.values()}
    program.words = {d.value: CASES[n][0] for n, d in program.names.items()}
    last = {n: k for k, n in enumerate(program.names)}
    for n, d in program.names.items():
        if BL in CASES[n][0]:
            to = list(program.names.values())[last[n] - 1]
            program.words[d.value] = [f'{0x94000000 | (to.value - d.value) // 4 & 0x3ffffff:x}', RET]
    rows = {n: [list(t) for t in l] for n, (_, l, *_) in CASES.items()}
    out = {r[0]: (r[3], ' '.join(r[10].split(','))) for r in verdict.table(program, None, program.names, rows, lambda n: '', {})}
    same('names and rows that stay open', {n: w for n, w in out.items() if w != CASES[n][2:]}, {})
    one, got = program.names['free'], {}
    for unsure, hands in ((False, False), (True, False), (False, True)):
        program.debug = types.SimpleNamespace(frames={(one.section, one.value): types.SimpleNamespace(vars=[one])}, edges={(one.section, one.value): ([], unsure, hands)})
        got[unsure, hands] = ['border:base' in verdict.table(program, None, {'free': one}, {'free': [list(t) for t in l]}, lambda n: '', {})[0][10].split(',') for l in ([FREE('free')], [ALL('free')], WHOLE('free'))]
    del program.debug
    same('a start that is not known, an address that is handed out', got, {(False, False): [False] * 3, (True, False): [True] * 3, (False, True): [True, True, False]})
    same('a proof of the whole keeps the row of a vector shift', [t[2] for t in verdict.without(rows['lanes_said'] + rows['word_shift'], {'lanes_said', 'word_shift'})], ['whole', 'outside', 'shift', 'whole', 'outside'])
    stale = [row('f', 'crosses', 'unknown', '', 'old', '+0x8'), row('f', 'beside', 'if_one_array', '', 'old', '+0x8'), row('f', 'crosses', 'unknown', '', 'other', '+0xc')]
    fixed = [row('f', 'crosses', 'proved', 'safe', 'ok', '+0x8'), row('f', 'all', 'proved', 'safe', 'ok')]
    same('proved crosses supersedes stale crosses/beside at same address only', [(t[1], t[2], t[3]) for t in verdict.without(stale, {'f'}, fixed)], [('+0xc', 'crosses', 'unknown')])
    whole, above = verdict.graph(types.SimpleNamespace(objects={k: types.SimpleNamespace(elf=program, at={}) for k in program.objects}, key=program.key), program.names)
    table = [t for l in rows.values() for t in l]
    verdict.through(table, verdict.beneath(above))
    same('a row names what the callees name', [verdict.names_of(rows[n][0][5]) for n in ('asks_soft', 'high', 'floats')], [['weak:memset'], ['stack:3000000', 'callee:mid', 'callee:low', 'stack:11000000'], ['isa:wide', 'border:debug']])
    same('words with floating point numbers', [w for w in ('1e212800', '1f020420', '4e21d400', '0e401400', '4ee1b841', '4e30c800', '4f811000', '4f3ffc00', '6e40c400', '5e61d800', '4ea18400', '6ea04400', '4f3f0400', '4e31b800', '8b010000') if verdict.floats([w])],
         ['1e212800', '1f020420', '4e21d400', '0e401400', '4ee1b841', '4e30c800', '4f811000', '4f3ffc00', '6e40c400', '5e61d800'])
    with tempfile.TemporaryDirectory() as top:
        a = types.SimpleNamespace(name='x', out=top, object=os.path.join(top, 'in.o'), more=[], sigs=None)
        for f in ('in.o', 'x.cover.tsv', 'x.safety.tsv', 'y.cover.tsv'):
            open(os.path.join(top, f), 'w').close()
        chain.clean(a, os.path.join(top, 'x'))
        same('an old table of covered functions is deleted', sorted(os.listdir(top)), ['in.o', 'y.cover.tsv'])
        os.makedirs(os.path.join(top, 'x.outside'))
        with open(os.path.join(top, 'x.safety.lean'), 'w') as f:
            f.write(SIG.format('f', 48) + SIG.format('g', 0) + SIG.format('h', 16))
        with open(os.path.join(top, 'x.outside', 'old_h.lean'), 'w') as f:
            f.write(SIG.format('h', 32))
        l = [ALL(n)[:6] for n in ('f', 'g', 'h', 'lost')] + [ALL('f', 'every run ends; [assume stack:96]')[:6], row('f', 'need', 'proved', 'need')[:6], row('f', 'end', 'unknown')[:6]]
        chain.rooms(a, l)
        same('the frame is named', [verdict.names_of(t[5]) for t in l], [['stack:48'], [], ['stack:32'], ['stack:?'], ['stack:96'], [], []])
    text = 'theorem old_low.settled : True := trivial\n\ntheorem old_f.own : True := trivial\n'
    same('the theorem of a callee counts too', [bool(own.unbacked(text, 'old_f', {'old_f.own', *more}, set())) for more in ((), ('old_low.settled',))], [True, False])


ASKS = '''#!{python}
import os, sys
line = sys.stdin.read().split('\\n')[0].split()
n, ret = line[1:3]
if ret == 'x':
    print(n + '\\t\\toutside\\tunknown\\t\\tnot lifted: return at +8: x0 or d0 holds no known value of the result type')
else:
    with open(os.path.join(sys.argv[1], n + '.lean'), 'w') as f:
        f.write('#print axioms ' + n + '.outside\\n')
    print(n + '\\t\\toutside\\topen\\t' + n + '.outside\\tno access outside the buffers')
'''


def halved(same):
    kinds = {'nothing': 'void', 'word': 'u32', 'number': 'u64', 'place': {'ptr': 'u32'}}
    who = {n: objects.Def('/x.o', n, 1, 4 * k, 4, 1) for k, n in enumerate(kinds)}
    program, a, old = types.SimpleNamespace(said={objects.place(d): (d, [], kinds[n]) for n, d in who.items()}), Args(), outside.lines_of
    outside.lines_of = lambda program, d: f'fn old_{d.name} {outside.answer(program, d)} 0 0 d65f03c0'
    try:
        with tempfile.TemporaryDirectory() as top:
            a.out, tool = top, os.path.join(top, 'tool')
            with open(tool, 'w') as f:
                f.write(ASKS.format(python=sys.executable))
            os.chmod(tool, os.stat(tool).st_mode | stat.S_IXUSR)
            rows, broken = outside.run(a, program, who, list(who), tool, lambda: 'library', lambda a, path: ({m for m in re.findall(r'#print axioms (\S+)', open(path).read())}, {}, 0))
    finally:
        outside.lines_of = old
    same('a void function is asked for the low half of x0, a function with a result is not', ({t[0]: t[3] for t in rows}, broken), ({'nothing': 'proved', 'word': 'proved', 'number': 'unknown', 'place': 'unknown'}, []))


def causes(same):
    model, tell = lambda n: row(n, 'model', 'unknown', '', 'call at +0: an argument without a known value'), lambda n, text: row(n, verdict.OWN, 'hint', '', text)
    said = {n: (['u32'], [LSL, RET]) for n in ('mute', 'called', 'unset', 'rings', 'seen', 'run')} | {'asks': (['u32'], [BL, RET]), 'holds': ([PTR], [RET]), 'better': (['u32'], [RET]), 'blocks': (['u32'], [RET]), 'over': (['u32'], [BL, RET])}
    rows = {'mute': [model('mute')], 'called': [model('called'), tell('called', 'not lifted: call at +0: an argument; the call goes to holds, which has no contract: a global')], 'better': [ALL('better'), tell('better', 'no plan')],
            'unset': [row('unset', 'unset', 'unknown', '', 'reads x9'), tell('unset', 'no plan')], 'rings': [row('rings', 'end', 'unknown', '', 'no measure'), tell('rings', 'a cycle of calls without a number that falls')],
            'seen': [row('seen', 'shift', 'input', 'wide', 'amount 40', '+0x0')], 'run': [row('run', 'shift', 'input', '', 'amount 40', '+0x0')], 'holds': [ALL('holds')], 'asks': [ALL('asks', 'every run ends; assumes of holds: it returns'), tell('asks', 'a global of a callee')],
            'blocks': [ALL('blocks', 'every run ends; [assume contract:malloc]'), row('blocks', 'heap_unwritten', 'hint', '', 'a byte may not be written')], 'over': [ALL('over', 'every run ends; assumes of blocks: it returns')]}
    out = {r[0]: (r[3], r[4], r[5], r[12]) for r in verdict.table(laid(said, {'asks': 'holds', 'over': 'blocks'}), None, laid(said, {'asks': 'holds', 'over': 'blocks'}).names, rows, lambda n: '', {})}
    same('the reason in the table', out, {
        'mute': ('no', 'refused', 'none', 'call at N: an argument without a known value'), 'called': ('no', 'refused', 'none', 'own: not lifted: call at N: an argument; the call goes to F, which has no contract: a global'), 'better': ('yes', 'proved', 'theorem', ''),
        'unset': ('no', 'unknown', 'none', 'unset: reads x9'), 'rings': ('no', 'unknown', 'none', 'own: a cycle of calls without a number that falls'), 'seen': ('no', 'input', 'theorem', verdict.CUT), 'run': ('no', 'input', 'run', verdict.CUT),
        'holds': ('yes', 'proved', 'theorem', ''), 'asks': ('no', 'unknown', 'theorem', f'calls F: {verdict.PASS[0]}; own: a global of a callee'), 'blocks': ('no', 'proved', 'theorem', 'it rests on heap:written: a byte may not be written'),
        'over': ('no', 'proved', 'theorem', 'it rests on heap:written: F: a byte may not be written')})


GREEDY, LONG = 'import time\nx = []\nwhile True:\n    x.append(bytearray(b"x" * (8 << 20)))\n    time.sleep(0.02)', 'import subprocess, sys\nsubprocess.run([sys.executable, "-c", "import time; time.sleep(50)"])'


def alive(p):
    try:
        os.kill(p, 0)
        return subprocess.run(['ps', '-o', 'stat=', '-p', str(p)], capture_output=True, text=True).stdout.strip()[:1] not in ('', 'Z')
    except OSError:
        return False


def ends(same):
    beside = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(50)'], start_new_session=True)
    try:
        calm = leanrun.run([sys.executable, '-c', 'import sys; print(sys.stdin.read()); sys.exit(3)'], 20, 4000, 'word')
        t = time.monotonic()
        full, slow = leanrun.run([sys.executable, '-c', GREEDY], 40, 200), leanrun.run([sys.executable, '-c', 'print(7, flush=True)\n' + LONG], 1)
        same('a program over the memory limit ends, one over the time too, each with all that it started', (calm, full.late, full.returncode, slow, time.monotonic() - t < 30), (leanrun.Done('word\n', '', 3, ''), 'memory', None, leanrun.Done('7\n', '', None, 'time'), True))
        same('a program beside them goes on', beside.poll(), None)
        with tempfile.TemporaryDirectory() as top:
            note = os.path.join(top, 'note')
            inner = f'import os, time\nwith open({note + "_"!r}, "w") as f:\n    f.write(str(os.getpid()))\nos.rename({note + "_"!r}, {note!r})\ntime.sleep(50)'
            above = subprocess.Popen([sys.executable, '-c', f'import sys\nsys.path.insert(0, {STAVE!r})\nimport leanrun\nleanrun.run([sys.executable, "-c", {inner!r}], 60)'], start_new_session=True)
            last = time.monotonic() + 20
            while not os.path.exists(note) and time.monotonic() < last:
                time.sleep(0.05)
            with open(note) as f:
                child = int(f.read())
        os.killpg(above.pid, signal.SIGKILL)
        above.wait()
        while alive(child) and time.monotonic() < last:
            time.sleep(0.05)
        same('it ends when the program that started it is killed', alive(child), False)
    finally:
        beside.kill()
        beside.wait()


def tails(same):
    d, near = objects.Def('/x.o', 'f', 1, 0, 8, 1), [objects.Def('/x.o', 'k', 1, 8 + 4 * k, 4, 1) for k in range(4)]
    said = dict(zip(near, (['u32', 'u32'], ['u32', 'u32', 'u64'], ['u32', '...'], ['f64', {'ptr': 'u32', 'len': 0}])))
    code = b''.join(w.to_bytes(4, 'little') for w in (0x0b010000, 0x14000001))
    elf = types.SimpleNamespace(data=lambda s, v, n: code, jumps={})
    program = types.SimpleNamespace(objects={'/x.o': types.SimpleNamespace(elf=elf)}, said={objects.place(c): (c, l, 'u32') for c, l in said.items()})
    line = 'reads x2, x3, x4 on a path where nothing has written it since the entry'
    old, got = outside.slots, []
    try:
        for c in [*near, objects.Def('', 'foreign', 0, 0, 0, 0)]:
            outside.slots = lambda program, d: (['b010000', '%tail:0'], [c])
            got.append([t[5] for t in own.aired(program, {'f': d}, [row('f', 'unset', 'unknown', '', line)[:6]])])
    finally:
        outside.slots = old
    same('a vector instruction reads no other register, a move into a lane reads one', [int.from_bytes(own.without_vectors(w.to_bytes(4, 'little')), 'little') for w in (0x4ea18400, 0x5ee18400, 0x4e040c20, 0x4e0c1c60, 0x1e260000, 0x4c407820, 0x0b010000)],
         [0xd503201f, 0xd503201f, 0xf100003f, 0xf100007f, 0x1e260000, 0x4c407820, 0x0b010000])
    same('registers that a tail call of an own function reads', got, [[], [line.replace('x2, x3, x4', 'x2')], [line], [], [line]])


def replaced(same):
    d = objects.Def('/x.so', 'user', 1, 0, 4, 1)
    elf = types.SimpleNamespace(kind=3, relocs={}, syms=[], data=lambda s, v, n: 0x94000010.to_bytes(4, 'little'), plt_info={64: ('own', 64, 16)})
    o = types.SimpleNamespace(elf=elf, bind=[])
    got = [objects.weakly(types.SimpleNamespace(objects={'/x.so': o}, named={'own': {0: objects.Def('/x.so', 'own', 1, 128, 4, bind)}}), d) for bind in (0, 1, 2)]
    same('a call through the table of a shared library may reach another function', got, [set(), {'own'}, {'own'}])


ATOMIC = {
    'offset 2 at O1': (0, 'a9bf7bfd 910003fd aa0003e2 2a0103e0 91000841 94000000 a8c17bfd d65f03c0', {5: 'ldadd4'}, '+0x14'),
    'offset 4 at O1': (0, 'a9bf7bfd 910003fd aa0003e2 2a0103e0 91001041 94000000 a8c17bfd d65f03c0', {5: 'ldadd4'}, ''),
    'offset 2 at O0': (0, 'd100c3ff a9027bfd 910083fd f81f83a0 b81f43a1 f85f83a8 b85f43a9 b90013e9 b94013e0 91000901 94000000 b9000fe0 b9400fe0 a9427bfd 9100c3ff d65f03c0', {10: 'ldadd4'}, '+0x28'),
    'offset 4 at O0': (0, 'd100c3ff a9027bfd 910083fd f81f83a0 b81f43a1 f85f83a8 b85f43a9 b90013e9 b94013e0 91001101 94000000 b9000fe0 b9400fe0 a9427bfd 9100c3ff d65f03c0', {10: 'ldadd4'}, ''),
    'an index of bytes': (0, 'a9bf7bfd 910003fd 92400821 8b010001 52800020 94000000 a8c17bfd d65f03c0', {5: 'swp4'}, '+0x14'),
    'an index of words': (0, 'a9bf7bfd 910003fd 927e0021 8b010001 52800020 94000000 a8c17bfd d65f03c0', {5: 'swp4'}, ''),
    'a load at offset 2': (0, '91000800 88dffc00 d65f03c0', {}, '+0x4'),
    'a store at offset 2': (0, '91000800 889ffc01 d65f03c0', {}, '+0x4'),
    'a store at offset 4': (0, '91001000 889ffc01 d65f03c0', {}, ''),
    'eight bytes at offset 4': (1, 'a9bf7bfd 910003fd 91001001 d2800020 94000000 a8c17bfd d65f03c0', {4: 'ldadd8'}, '+0x10'),
    'eight bytes at offset 8': (1, 'a9bf7bfd 910003fd 91002001 d2800020 94000000 a8c17bfd d65f03c0', {4: 'ldadd8'}, ''),
    'eight bytes of an array of words': (0, 'c8dffc00 d65f03c0', {}, '+0x0'),
    'an odd place of the own frame': (2, 'a9be7bfd 910003fd 290203e0 290303e0 91006be1 52800020 94000000 b9401be0 a8c27bfd d65f03c0', {6: 'ldadd4'}, '+0x18'),
    'a word of the own frame': (2, 'a9be7bfd 910003fd 290203e0 290303e0 910063e1 52800020 94000000 b9401be0 a8c27bfd d65f03c0', {6: 'ldadd4'}, ''),
    'a pointer that was loaded': (0, 'f9400001 885f7c20 d65f03c0', {}, '+0x4'),
    'two ways, one of them odd': (0, '34000041 91000800 885f7c00 d65f03c0', {}, '+0x8'),
    'a number of the caller': (2, '885f7c00 d65f03c0', {}, '+0x0'),
}


def aligned(same):
    got = {}
    for n, (k, words, calls, _) in ATOMIC.items():
        code = b''.join(int(w, 16).to_bytes(4, 'little') for w in words.split())
        elf = types.SimpleNamespace(data=lambda s, v, z: code, relocs={1: {4 * i: (283, j, 0) for j, i in enumerate(calls)}}, syms=[(f'__aarch64_{c}_acq_rel', 2, 0, 0, 0) for c in calls.values()], jumps={}, sec=[])
        program = types.SimpleNamespace(objects={'/x.o': types.SimpleNamespace(elf=elf)})
        got[n] = atomics.odd(program, objects.Def('/x.o', 'f', 1, 0, len(code), 1), [[{'ptr': 'u32', 'count': 4}, 'u32'], [{'ptr': 'u64', 'count': 4}, 'u64'], ['u64']][k], [])
    same('the address of an atomic access', got, {n: t[3] for n, t in ATOMIC.items()})
    line = '[assume aligned:atomic excl_ends]'
    said = {'near': ([PTR], ['91001000', '88dffc00', RET]), 'off': ([PTR], ['91000800', '88dffc00', RET]), 'leaf': ([PTR, 'u32'], ['88dffc00', RET]), 'ask_near': ([PTR, 'u32'], ['91001000', BL, RET]),
            'ask_off': ([PTR, 'u32'], ['91000800', BL, RET]), 'ask_deep': ([PTR, 'u32'], [BL, RET])}
    goal = {'ask_near': 'leaf', 'ask_off': 'leaf', 'ask_deep': 'ask_off'}
    program = laid(said, goal)
    rows = {n: WHOLE(n, f'every run ends; {line}' if n not in goal else 'every run ends') for n in said}
    out = {r[0]: (r[3], 'aligned:offset' in r[10].split(',')) for r in verdict.table(program, None, program.names, rows, lambda n: '', {})}
    same('an atomic access at an odd address does not count, nor does its caller', out, {n: ('no', True) if 'off' in n or 'deep' in n else ('yes', False) for n in said})


PTR = {'ptr': 'u32', 'count': 4}


def laid(said, goal, bind={}, gives={}):
    program, at = Program(said), 0
    for n, d in list(program.names.items()):
        program.names[n] = d = d._replace(value=at, bind=bind.get(n, 1))
        at += d.size
    program.said = {objects.place(d): (d, said[n][0], gives.get(n, 'u32')) for n, d in program.names.items()}
    program.words = {d.value: [f'{0x94000000 | (program.names[goal[n]].value - d.value) // 4 - k & 0x3ffffff:x}' if w == BL else w for k, w in enumerate(said[n][1])] for n, d in program.names.items()}
    return program


EMPTY = {
    'returns what a void call left': (['u32'], 'u32', [BL, RET], 'quiet', 'no'),
    'gives no result itself': (['u32'], 'void', [BL, RET], 'quiet', 'yes'),
    'sets its result after the call': (['u32'], 'u32', [BL, '52800020', RET], 'quiet', 'yes'),
    'sets it on one way only': (['u32'], 'u32', [BL, '34000053', '52800020', RET], 'quiet', 'no'),
    'loads its result': ([PTR], 'u32', ['aa0003f3', BL, 'b9400260', RET], 'quiet', 'yes'),
    'loads it with an exclusive load': ([PTR], 'u32', ['aa0003f3', BL, '885f7e60', RET], 'quiet', 'yes'),
    'adds in memory and gives the old value': ([PTR], 'u32', ['aa0003f3', BL, 'b8330260', RET], 'quiet', 'yes'),
    'uses what the call left': (['u32'], 'u32', [BL, '11000400', RET], 'quiet', 'no'),
    'stores what the call left': ([PTR], 'void', ['aa0003f3', BL, 'b9000260', RET], 'quiet', 'no'),
    'returns the result of the call': (['u32'], 'u32', [BL, RET], 'word', 'yes'),
    'takes a float for a word': (['u32'], 'u32', [BL, RET], 'real', 'no'),
    'takes a word for a float': (['u32'], 'f64', [BL, RET], 'word', 'no'),
    'returns the float of the call': (['u32'], 'f64', [BL, RET], 'real', 'yes'),
    'sets a float after the call': (['u32'], 'f64', [BL, '1e6e1000', RET], 'quiet', 'yes'),
    'only compares the float': (['u32'], 'f64', [BL, '1e602008', RET], 'quiet', 'no'),
    'nothing sets the result': ([], 'u32', ['52800021', RET], '', 'no'),
    'hands its argument back': (['u32'], 'u32', [RET], '', 'yes'),
    'keeps its argument over a call that leaves it alone': (['u32'], 'u32', [BL, RET], 'calm', 'yes'),
    'keeps it over a call that stores two vectors there': (['u32'], 'u32', [BL, RET], 'pair', 'yes'),
    'fails and never comes back': (['u32'], 'u32', ['34000060', '52800020', RET, BL, '11000400'], 'dies', 'yes'),
    'hands a float back as a word': (['f64'], 'u32', [RET], '', 'no'),
    'returns a saved register that one way sets': (['u32', 'u32'], 'u32', ['a9be7bfd', 'f9000bf3', '35000040', '11000433', BL, '2a1303e0', 'f9400bf3', 'a8c27bfd', RET], 'quiet', 'no'),
    'returns a saved register that both ways set': (['u32', 'u32'], 'u32', ['a9be7bfd', 'f9000bf3', '2a1f03f3', '35000040', '11000433', BL, '2a1303e0', 'f9400bf3', 'a8c27bfd', RET], 'quiet', 'yes'),
    'stores half of a saved register': (['u32'], 'void', ['b9000bf3', RET], '', 'no'),
    'reads a register that the call may have changed': (['u32', 'u32'], 'u32', [BL, '2a0103e0', RET], 'word', 'yes'),
    'reads one that the call did change': (['u32', 'u32'], 'u32', [BL, '2a0803e0', RET], 'word', 'no'),
    'decides by flags of a value that nothing set': (['u32'], 'u32', ['7100013f', '54000040', '52800020', RET], '', 'no'),
    'sets it where it goes on after a trap': (['u32'], 'u32', ['34000040', 'd4207d00', '52800020', RET], '', 'yes'),
    'loads with a sign and adds': ([PTR], 'u64', ['b9800008', '8b080100', RET], '', 'yes'),
    'takes one lane': (['f64'], 'f64', ['5e180400', RET], '', 'yes'),
    'widens a vector': (['f64'], 'f64', ['2f20a400', RET], '', 'yes'),
}


def given_back(same):
    out = {}
    for n, (args, ret, words, goal, _) in EMPTY.items():
        said = {'f': (args, words), 'above': (args, [BL, RET]), 'quiet': (['u32'], ['52800020', RET]), 'word': (['u32'], ['52800020', RET]), 'real': (['u32'], ['52800020', '1e6e1000', RET]), 'calm': (['u32'], ['d2800061', 'b4000041', RET, 'd1000421', '17fffffd']), 'pair': (['u32'], ['6f00e400', '6f00e401', 'ad000001', RET]), 'dies': (['u32'], ['d503201f', '17ffffff'])}
        program = laid(said, {'above': 'f', **({'f': goal} if goal else {})}, {}, {'f': ret, 'above': ret, 'quiet': 'void', 'real': 'f64', 'calm': 'void', 'pair': 'void', 'dies': 'void'})
        got = {r[0]: r[3] for r in verdict.table(program, None, program.names, {m: [ALL(m)] for m in said}, lambda n: '', {})}
        out[n] = got['f']
        same(f'its caller, {n}', got['above'], got['f'])
        same(f'the called ones, {n}', {got[m] for m in ('quiet', 'word', 'real', 'calm', 'pair', 'dies')}, {'yes'})
    same('a result that nothing gives', out, {n: t[4] for n, t in EMPTY.items()})


def blocks_of_the_heap(same):
    names = '[assume contract:malloc contract:free stack:32]'
    shown = lambda n, said, theorem='F_x.heap_unwritten': row(n, 'heap_unwritten', said, theorem, 'every byte that is read from a new block was written before; [assume contract:malloc callee:own]')
    said = {n: (['u32'], [RET]) for n in ('own', 'read', 'open_', 'mute', 'zeros', 'bare', 'grown')} | {'asks_read': (['u32'], [BL, RET])}
    rows = {n: [ALL(n, f'every run ends; {names}')] for n in ('read', 'open_', 'mute', 'bare')}
    rows |= {'own': [ALL('own')], 'zeros': [ALL('zeros', 'every run ends; [assume contract:calloc]')], 'grown': [ALL('grown', 'every run ends; [assume contract:malloc contract:aligned_alloc]'), shown('grown', 'proved')],
             'asks_read': [ALL('asks_read', 'every run ends; [assume callee:open_]')]}
    rows['read'].append(shown('read', 'proved'))
    rows['open_'].append(shown('open_', 'unknown', ''))
    rows['bare'].append(shown('bare', 'proved', ''))
    program = laid(said, {'asks_read': 'open_'})
    out = {r[0]: (r[3], 'heap:written' in r[10].split(',')) for r in verdict.table(program, None, program.names, rows, lambda n: '', {})}
    same('a new block of the heap', out, {'own': ('yes', False), 'read': ('yes', False), 'open_': ('no', True), 'mute': ('no', True), 'zeros': ('yes', False), 'bare': ('no', True), 'grown': ('no', True), 'asks_read': ('no', True)})
    same('names of the heap row', fresh.rest('x [assume contract:malloc callee:free callee:own stores_outside_frame in_bounds]', {'contract:malloc', 'contract:free'}), ['callee:own', 'contract:free', 'contract:malloc'])


def inward(same):
    said = {'part': (['u32'], [DIV, RET]), 'caller': (['u32'], [BL, RET])}
    rows = {'part': [row('part', 'div0', 'input', 'traps', 'divisor 0', '+0x0')], 'caller': [ALL('caller')]}

    def one(bind, frame=None, called=True):
        program = laid(said, {'caller': 'part' if called else 'caller'}, {'part': bind})
        if frame is not None:
            program.debug = types.SimpleNamespace(frames={(1, 0): types.SimpleNamespace(vars=[], slow=frame)})
        return next(r[3:5] for r in verdict.table(program, None, program.names, rows, lambda n: '', {}) if r[0] == 'part')
    same('an input of a function that only its own object calls', [one(0), one(0, False), one(0, True), one(1), one(0, called=False)], [['no', 'unknown']] * 2 + [['yes', 'input']] * 3)


def hollow(same):
    line = '{} of {} bytes at byte 32 of the function\'s own frame area, which has 44; arguments a0 = 0; seen in a run of the model, no theorem; rests on the contract of {}'
    said = {n: line.format(*t) for n, t in {'open_': ('load', 100000, 'strcpy, snprintf'), 'known': ('load', 100000, 'strlen'), 'short': ('load', 12, 'strcpy'), 'store': ('store', 100000, 'strcpy')}.items()}
    got = {n: verdict.judge([row(n, 'outside', 'input', '', t)], [RET])['verdict'] for n, t in said.items()}
    same('a text that a callee wrote', got, {'open_': 'unknown', 'known': 'input', 'short': 'input', 'store': 'input'})


def falls(same):
    defs = [objects.Def('/x.o', 'f', 1, 0, 16, 1), objects.Def('/x.o', 'next', 1, 16, 4, 1)]
    got = []
    for words in ([0x36000040, 0x14000003, 0x52800060, RET_], [0x36000040, 0x14000002, 0x52800060, RET_], [0x36000040, 0x14000004, 0x52800060, RET_]):
        text = b''.join(w.to_bytes(4, 'little') for w in [*words, RET_, RET_])
        elf = types.SimpleNamespace(data=lambda s, v, n: text[v:v + n], relocs={}, syms=[], jumps={}, kind=1)
        near = [*defs, objects.Def('/x.o', 'last', 1, 20, 4, 1)]
        obj = types.SimpleNamespace(elf=elf, local_at=lambda s, v: next((d for d in near if d.value == v), None))
        got.append([silent.code(obj, silent.Data(obj), defs[0])[0][1], silent.LIFT.leaves(words[1], 4, 16)])
    same('a jump to the first byte behind the function is no call', got, [['!jump', False], ['14000002', False], ['%tail:0', True]])


RET_ = 0xd65f03c0


def main():
    wrong = 0

    def same(what, got, want):
        nonlocal wrong
        if got != want:
            wrong += 1
            print(f'{what}: wanted {want}, got {got}')
    program = Program(SIGS)
    out = verdict.table(program, None, program.names, ROWS, lambda n: '', {'strange': ['memset']})
    same('one row for each function', [r[0] for r in out], list(SIGS))
    same('columns', {len(r) for r in out}, {len(verdict.HEAD)})
    for r in out:
        same(r[0], (r[4], r[3]), (WANT[r[0]], 'yes' if r[0] in YES else 'no'))
        same(f'{r[0]}: a reason or a theorem', bool(r[9] if r[3] == 'yes' else r[12]), True)
    names = {r[0]: r[10].split(',') for r in out}
    same('assumptions', (names['asked'], 'buffers' in names['takes'], 'weak:memset' in names['strange'], 'len:sigs' in names['takes']), (['callee:foreign', 'types:sigs'], True, True, True))
    same('a border names its assumption beside a proof of the whole', [names[n] for n in ('placed', 'based')], [['border:debug', 'types:sigs'], ['border:base', 'border:debug', 'types:sigs']])
    same('a border that the C text confirms has its own names', names['read_by'], ['border:source', 'source:given', 'types:sigs'])
    twin = Program({'first': (['u32'], [RET])})
    d, rows = twin.names['first'], {'first': [ALL('first')]}
    twin.objects['/x.o'].at, twin.labels = {0: [d, d._replace(name='second'), d._replace(name='third')]}, []
    twin.types.rows = {n: [(None, (t,), 'u32')] for n, t in [('first', 'u32'), ('second', 'u32'), ('third', 'u64')]}
    twin.key = lambda d: 'first'
    path, old = '/x.o', verdict.os.path.realpath
    verdict.os.path.realpath = lambda p: p
    try:
        same('names of one code', [(r[2], r[3], r[4]) for r in verdict.table(twin, [path], None, rows, lambda n: '', {})], [('first', 'yes', 'proved'), ('second', 'yes', 'proved'), ('third', 'no', 'unknown')])
    finally:
        verdict.os.path.realpath = old
    same('silent kinds', {r[0]: r[15] for r in out if r[15]}, {'quiet': 'stack:unknown', 'tilt': 'align:input'})
    given = [ALL('a'), *(row('a', k, 'unknown') for k in ('contract', 'freed', 'null', 'new_kind', 'stack', 'outside', 'end', 'model')), row('b', 'end', 'unknown')]
    same('rows that a whole theorem settles', [(t[0], t[2]) for t in verdict.without(given, {'a'})], [('a', 'all'), *(('a', k) for k in ('contract', 'freed', 'null', 'new_kind', 'stack')), ('b', 'end')])
    same('Lean over its memory limit is late, a refusal is not', [leanrun.full(*x) for x in (('', -6), ('excessive memory consumption detected', 1), ('type mismatch', 1), ('', 0))], [True, True, False, False])
    same('summary', verdict.summary(out)[0][1:3], [len(YES), len(SIGS)])
    with tempfile.TemporaryDirectory() as top:
        os.environ['STUB_LOG'] = os.path.join(top, 'log')
        tool = os.path.join(top, 'tool')
        with open(tool, 'w') as f:
            f.write(TOOL.format(python=sys.executable))
        os.chmod(tool, os.stat(tool).st_mode | stat.S_IXUSR)
        todo = ['good', 'fine', 'refuse', 'wide', 'late', 'bent', 'none', 'seen', 'slow', 'crash']
        a, old = Args(), extra.outside.request
        extra.needsig.table = lambda program, who: ''
        a.out = top
        extra.outside.request = lambda program, d: f'fn old_{d} w 0 0 d65f03c0'
        given = [row(n, 'model', 'unknown', '', 'not lifted')[:6] for n in todo] + [row('done', 'end', 'proved', 'ends')[:6]]

        def quiet():
            with open(os.devnull, 'w') as sink, contextlib.redirect_stderr(sink):
                return extra.settle(a, None, {n: n for n in [*todo, 'done']}, given, tool, 'library', lean)

        def run():
            with open(os.environ['STUB_LOG'], 'w'):
                pass
            rows, broken = quiet()
            with open(os.environ['STUB_LOG']) as f:
                log = f.read().split()
            return {t[0]: tuple(t[2:6]) for t in rows}, len(broken), log.count('run'), log.count('lean')
        try:
            rows, broken, runs, leans = run()
            fine = ('all', 'proved', 'safe', 'every run ends')
            same('plans', rows, {'good': fine, 'fine': fine, 'wide': fine, 'late': fine, 'refuse': ('all', 'unknown', '', 'Lean: type mismatch'), 'bent': ('all', 'unknown', '', 'Lean: type mismatch'),
                                 'none': ('end', 'unknown', '', 'no measure'), 'seen': ('div0', 'input', '', 'seen in a run of the model, no theorem'), 'slow': ('all', 'unknown', '', 'no answer in 2 s'),
                                 'crash': rows.get('crash')})
            same('crash', (rows['crash'][:2], broken), (('all', 'unknown'), 1))
            same('second run asks again only for the crash', run(), (rows, 1, 1, 0))
            todo[:], given[:], a.name = ['firm', 'again', 'shaky'], [row(n, 'end', 'unknown', '', 'no measure')[:6] for n in ('firm', 'again', 'shaky')], 'z'
            second = [('+0x8', 'crosses', 'proved', 'safe', 'the index stays in bytes 0 to 7'), ('', 'all', 'proved', 'safe', 'every run ends'), ('+0xc', 'crosses', 'unknown', '', 'stray')]
            for _ in range(2):
                rows, _ = quiet()
                same('the second search brings its own rows', {n: [tuple(t[1:6]) for t in rows if t[0] == n] for n in todo},
                     {'firm': second, 'again': second, 'shaky': [('', 'all', 'unknown', '', 'Lean: type mismatch')]})
            one, part = ('scalar', 1), ('struct', 16, {'a': (0, ('array', 8, ('scalar', 1))), 'b': (8, ('array', 8, ('scalar', 1)))})
            near = [types.SimpleNamespace(place=-16 * k, size=16, array=x, type=t) for k, (x, t) in enumerate([(True, ('array', 16, one)), (True, part), (False, ('struct', 16, {'a': (0, one)})),
                    (True, ('array', 1, part)), (True, ('array', 2, ('array', 8, one))), (True, None)], 1)]
            same('an array inside the variable is no place of its own', [extra.parted(f'fn f &* &={k}:{16 * k}:16:read &-:9', near) == f'fn f &* &={k}:{16 * k}:16:read &-:9' for k in range(1, 8)],
                 [True, False, True] + [False] * 4)
            given[:] = [row(n, 'outside', 'unknown', '', 'a pointer argument without a length')[:6] for n in ('bare', 'free', 'fell')]
            extra.outside.request = lambda program, d: f'fn old_{d} w 2 p4 w 0 d65f03c0'
            todo[:] = ['bare', 'free', 'fell']
            with open(os.path.join(top, 'a64need'), 'w') as f:
                f.write(NEEDS.format(python=sys.executable))
            os.chmod(os.path.join(top, 'a64need'), os.stat(tool).st_mode)
            a.name = 'y'
            rows, broken = quiet()
            told = {(t[0], t[2]): (t[3], t[4], '[assume need:' + t[0] + ']' in t[5]) for t in rows}
            same('needs', {k: v for k, v in told.items() if k[1] == 'need'}, {('bare', 'need'): ('proved', 'need', True), ('free', 'need'): ('unknown', '', False), ('fell', 'need'): ('unknown', '', False)})
            same('a plan under a need names it', told[('bare', 'all')], ('proved', 'safe', True))
            same('needs broken', len(broken), 1)
            with open(os.path.join(top, 'y.settled', 'old_bare.d', 'request')) as f:
                same('the need gives the length', f.read().split()[4], 'p4@1')
        finally:
            extra.outside.request = old
        passes(top, same)
    ends(same)
    halved(same)
    causes(same)
    naming(same)
    tails(same)
    replaced(same)
    aligned(same)
    blocks_of_the_heap(same)
    given_back(same)
    inward(same)
    hollow(same)
    falls(same)
    same('alignment is a promise that the search does not need', (outside.argument({'ptr': 'u8', 'len': 1, 'align': 4}), shapes.tokens([{'ptr': 'u8', 'len': 1, 'align': 4, 'null': True}, 'u32']) is None), ('p1@1', False))
    print(f'cover: {wrong} wrong')
    raise SystemExit(1 if wrong else 0)


if __name__ == '__main__':
    main()
