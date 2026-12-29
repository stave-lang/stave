#!/usr/bin/env python3
import contextlib, os, re, stat, sys, tempfile, types

HERE = os.path.dirname(os.path.abspath(__file__))
STAVE = os.path.join(HERE, '..', '..', 'A64Stave')
sys.dont_write_bytecode = True
sys.path[:0] = [STAVE, os.path.join(STAVE, '..', 'A64Run')]
import chain, extra, objects, outside, own, shapes, verdict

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
write('.safe.lean', 'old_refuse' if n in ('old_refuse', 'old_wide') else n)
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
names = [l.split()[1] for l in sys.stdin.read().splitlines()]
with open(os.environ['STUB_LOG'], 'a') as f:
    f.write('pass ' + ' '.join(names) + ' / ' + ' '.join(sys.argv[2:]) + '\\n')
if 'old_crash' in names:
    sys.exit(3)
rows = []
for n in names:
    if n in ('old_open', 'old_shy', 'old_far', 'old_weak'):
        with open(os.path.join(sys.argv[1], n + '.lean'), 'w') as f:
            f.write('refused ' * (n == 'old_far' or n == 'old_shy' and n not in sys.argv[2:]) + '#print axioms ' + n + '.own\\n')
        rows += [(n, '', k, 'open', n + '.own', 'every own function returns, once Lean accepts the theorem; [assume buffers]') for k in (('outside',) if n == 'old_weak' else ('outside', 'whole'))]
        rows.append((n, '+0x4', 'beside', 'if_one_array', n + '.own', 'area'))
    elif n == 'old_breaks':
        rows += [(n, '+0x8', 'contract', 'input', '', 'seen in a run of the model, no theorem'), (n, '', 'outside', 'unknown', '', 'no plan')]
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
            errors, code = {m: 'type mismatch' for m in re.findall(r'(?m)^theorem (old_\w+)\.safe', src) if m in ('old_refuse', 'old_wide')}, 1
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
    calls = {'leaf': [], 'open': ['leaf'], 'shy': ['open'], 'far': ['leaf'], 'weak': ['leaf'], 'breaks': ['leaf'], 'done': ['leaf'], 'leans': ['leaf'], 'crash': ['alone'], 'alone': [], 'lost': ['alone2'], 'alone2': []}
    who = {n: objects.Def('/x.o', n, 1, 4 * k, 4, 1) for k, n in enumerate(calls)}
    old, a, tool = (outside.slots, outside.request), Args(), os.path.join(top, own.TOOL)
    outside.slots = lambda program, d: ([], [*(who[c] for c in calls[d.name]), objects.Def('', 'foreign', 0, 0, 0, 0)])
    outside.request = lambda program, d: None if d.name in ('lost', 'alone2') else f'fn old_{d.name} w 0 0 d65f03c0'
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
            again = own.settle(a, program, who, table, tool, 'library', owned)
            a.no_lean, a.name = True, 'zz'
            bare, _ = own.settle(a, program, who, table, tool, 'library', owned)
    finally:
        outside.slots, outside.request = old
    said = {}
    for t in got:
        said.setdefault(t[0], []).append((t[2], t[3], t[4]))
    good = [('outside', 'proved', 'own'), ('whole', 'proved', 'own'), ('beside', 'if_one_array', 'own')]
    left = [('model', 'unknown', '')]
    same('own calls', {n: sorted(said[n]) for n in calls if n not in ('done', 'leans')},
         {**{n: left for n in calls if n not in ('done', 'leans')}, 'open': sorted([('freed', 'unknown', ''), *good]), 'shy': sorted(good), 'breaks': sorted([*left, ('contract', 'input', '')])})
    same('rows that were proved stay', (said['done'], said['leans']), ([('all', 'proved', 'safe')], [('all', 'proved', 'safe')]))
    same('own calls broken', (len(broken), again), (1, (got, broken)))
    same('own calls without Lean', [t for t in bare if t[4] == 'own' or t[2] == 'whole' and t[3] != 'unknown'], [])
    with open(os.environ['STUB_LOG']) as f:
        log = [l.split() for l in f]
    same('the names that Lean refused, with their callees, get the wider text', [l[l.index('/') + 1:] for l in log if l[-1] != '/'], [['old_far', 'old_leaf', 'old_open', 'old_shy']])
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
    'whole': (['u32'], [RET]), 'strict': (['u32'], [DIV, RET]), 'gap': (['u32'], [RET]), 'bad': (['u32'], [DIV, RET]), 'run': (['u32'], [RET]), 'cut': (['u32'], [LSL, RET]),
    'array': (['u32'], [RET]), 'refused': (['u32'], [RET]), 'nothing': (['u32'], [RET]), 'untyped': (None, [RET]), 'asks': (['u32'], [RET]), 'asked': (['u32'], [RET]),
    'uses': (['u32'], [RET]), 'copies': (['u32'], [RET]), 'loop': (['u32'], [RET]), 'odd': ([{'ptr': 'u32', 'len': 1, 'strange': 2}, 'u32'], [RET]), 'signed': ([{'ptr': 'u32', 'len': 1}, 'i32'], [RET]),
    'takes': ([{'ptr': 'u32', 'len': 1}, 'u32'], [RET]), 'gives': (['u32'], [RET]), 'mark': (['u32'], [DIV, RET]), 'kept': (['u32'], [RET]),
    'strange': (['u32'], [RET]), 'stops': (['u32'], [RET]), 'text': ([{'ptr': 'u8', 'zero': True}], [RET]), 'inner': (['u32'], [RET]), 'needed': (['u32'], [RET]), 'user': (['u32'], ['97ffffff', RET]), 'root': (['u32'], [RET]), 'fresh': (['u32'], [RET]), 'quiet': (['u32'], [RET]), 'tilt': (['u32'], [RET]),
    'spans': (['u32'], [RET]), 'spans_named': (['u32'], [RET]), 'spans_alone': (['u32'], [RET]),
    'half': (['u32'], [RET]), 'lone': (['u32'], [RET]), 'hidden': (['u32'], [DIV, RET]), 'away': (['u32'], [RET]), 'calls': (['u32'], [RET]), 'lane': (['u32'], [RET]), 'even': ([{'ptr': 'u32', 'len': 1, 'align': 4}, 'u32'], [RET]),
    'given': (['u32'], ['97ffffff', RET]), 'crossed': (['u32'], [RET]), 'top': (['u32'], ['97ffffff', RET]), 'higher': (['u32'], ['97ffffff', RET]), 'mute': (['u32'], [RET]), 'trusts': (['u32'], ['97ffffff', RET]), 'shown': (['u32'], [RET]), 'placed': (['u32'], [RET]), 'based': (['u32'], [RET]), 'read_by': (['u32'], [RET]),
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
    same('Lean over its memory limit is late, a refusal is not', [chain.full(*x) for x in (('', -6), ('excessive memory consumption detected', 1), ('type mismatch', 1), ('', 0))], [True, True, False, False])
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
    same('alignment is a promise that the search does not need', (outside.argument({'ptr': 'u8', 'len': 1, 'align': 4}), shapes.tokens([{'ptr': 'u8', 'len': 1, 'align': 4, 'null': True}, 'u32']) is None), ('p1@1', False))
    print(f'cover: {wrong} wrong')
    raise SystemExit(1 if wrong else 0)


if __name__ == '__main__':
    main()
