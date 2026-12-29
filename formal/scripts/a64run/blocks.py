#!/usr/bin/env python3
import contextlib, os, re, stat, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
STAVE = os.path.join(HERE, '..', '..', 'A64Stave')
sys.dont_write_bytecode = True
sys.path[:0] = [STAVE, os.path.join(STAVE, '..', 'A64Run')]
import chain, constants, objects, outside, safety

TOOL = '''#!{python}
import os, sys, time
if sys.argv[1] != '--index':
    sys.exit(7)
index, request, rows, lean = sys.argv[2:6]
with open(os.environ['STUB_LOG'], 'a') as f:
    f.write('run\\n')
known, at = set(), 0
with open(index, 'w') as i, open(rows, 'w') as r, open(lean, 'w') as t:
    r.write('function\\taddress\\tkind\\tverdict\\ttheorem\\tdetail\\n')
    head = 'import A64Safe\\n\\nopen A64 A64Run\\n\\n'
    t.write(head)
    at = len(head)
    for l in open(request):
        w = l.split()
        if w[0] == 'known':
            known.add(w[1])
            if w[2] != '-' and w[3:] != [w[1] + ':4']:
                sys.exit(8)
            continue
        n = w[1]
        if n in known:
            continue
        i.write(f'start\\t{{n}}\\n')
        i.flush()
        if n.startswith('slow'):
            time.sleep(60)
        if n.startswith('crash'):
            os.abort()
        old = 'old_' + n
        text = f'theorem {{old}}.strict : True := trivial\\n#print axioms {{old}}.strict\\n\\n'
        verdict = 'input' if n.startswith('bad') else 'if_one_array' if n.startswith('array') else 'proved'
        if n.startswith('gone'):
            i.write(f'done\\t{{n}}\\tr\\t{{at}}\\t0\\t1\\t0\\n')
            r.write(f'{{n}}\\t\\tmodel\\tunknown\\t\\tnot lifted: +12\\n')
            continue
        r.write(f'{{n}}\\t+0x4\\tdiv0\\t{{verdict}}\\tstrict\\tfor all inputs\\n')
        t.write(text)
        i.write(f'done\\t{{n}}\\tnqg\\t{{at}}\\t{{len(text)}}\\t1\\t1\\t{{n}}:4\\n')
        at += len(text)
        for f in (r, t, i):
            f.flush()
'''


BUFFERS = '''#!{python}
import os, sys, time
n = sys.stdin.readline().split()[1]
if n == 'old_slow':
    time.sleep(60)
if n == 'old_crash':
    os.abort()
def write(end, text):
    with open(os.path.join(sys.argv[1], n + end), 'w') as f:
        f.write(text)
if n == 'old_wrong':
    write('.lean', '#print axioms old_refuse.strict\\n')
    print(n + '\\t+0x8\\toutside\\tinput\\told_wrong.leaves\\tload of 4 bytes at a0 + 4 with a0 -> 0 bytes')
    sys.exit()
if n == 'old_second':
    write('.lean', '#print axioms old_refuse.strict\\n')
    write('.more', '#print axioms old_second.outside\\n')
elif n == 'old_bad':
    write('.lean', '#print axioms old_bad.leaves\\n')
    print(n + '\\t+0x8, +0xc\\toutside\\tinput\\told_bad.leaves\\tload of 4 bytes at a0 + 4 with a0 -> 0 bytes, a1 = 0')
    sys.exit()
elif n == 'old_open':
    print(n + '\\t\\toutside\\tunknown\\t\\ta pointer argument without a length')
    sys.exit()
else:
    write('.lean', '#print axioms ' + (n + '.outside' if n == 'old_good' else 'old_refuse.strict') + '\\n')
print(n + '\\t+0x4\\taccess\\thint\\t\\tload')
print(n + '\\t\\toutside\\topen\\t' + n + '.outside\\tno access outside the buffers, once Lean accepts the theorem; assumes of g: it returns')
'''


class Args:
    name, tries, jobs, block, block_limit, lean_limit, no_lean = 'x', 1, 2, 3, 2, 5, False


def lean(a, path):
    with open(path) as f:
        src = f.read()
    with open(os.environ['STUB_LOG'], 'a') as f:
        f.write('lean\n')
    good, errors, code = set(), {}, 0
    for n in re.findall(r'(?m)^#print axioms (\S+)$', src):
        if n in ('old_late.strict', 'old_dead.strict'):
            return good, errors, None if n == 'old_late.strict' else -9
        if n == 'old_refuse.strict':
            errors, code = {'old_refuse': 'type mismatch'}, 1
        else:
            good.add(n)
    return good, errors, code


def order_of(calls):
    return {n: (None, (['w'], 'w'), ['d65f03c0'], c, (['u32'], 'u32')) for n, c in calls.items()}


def one(folder, calls, **more):
    with open(os.devnull, 'w') as sink, contextlib.redirect_stderr(sink):
        return quiet_one(folder, calls, **more)


def quiet_one(folder, calls, **more):
    a = Args()
    a.out = folder
    for k, v in more.items():
        setattr(a, k, v)
    with open(os.environ['STUB_LOG'], 'w'):
        pass
    order = order_of(calls)
    job = safety.Safety(a, order, os.path.join(folder, 'tool'), 'library', lean)
    job.search()
    table = job.table(job.check())
    with open(os.environ['STUB_LOG']) as f:
        log = f.read().split()
    lines, groups = safety.summary(table, list(order), {})
    return {t[0]: (t[2], t[3], t[5]) for t in table}, groups, job.broken, (log.count('run'), log.count('lean'))


def typed(top):
    a = Args()
    a.out, a.typed, a.abi, a.text, a.split, a.no_lean, a.tool_limit = os.path.join(top, 'typed'), True, 'stave', None, 0, False, 5
    a.entries, a.typed_ok, a.typed_no, a.floats, a.failed = {}, {}, {}, set(), []
    os.mkdir(a.out)
    order = {n: (objects.Def('', n, 1, 0, 4, 1), (['w'], 'w'), ['d65f03c0'], [], t) for n, t in
             {'add': (['i8'], 'i8'), 'add_typed': (['u32'], 'u32'), 'sub': (['i16'], 'i16'), 'odd': (['i16'], 'i16')}.items()}
    text = ''.join(f'pub fn {n}(a: u32) -> u32 {{\n    return a;\n}}\n' for n in order)

    def build(a, pkg):
        with open(os.path.join(a.out, a.name + '.program'), 'wb') as f:
            f.write(constants.elf([constants.RET], constants.ROD, [], []))
        return 'x.ir'

    def prove(a, ir, order, names, tag, row, files, notes):
        a.typed_ok['sub'], a.typed_no['odd'] = 'typed entry add', 'no typed entry: a reason'
        for n in names:
            row[n].update(accepted='yes', joined='both', note='; '.join(dict.fromkeys([*notes.get(n, []), *(d[n] for d in (a.typed_ok, a.typed_no) if n in d)])))
        return []
    old = chain.printer.write_stave, chain.build_step, chain.prove
    try:
        chain.printer.write_stave = lambda *_: subprocess.CompletedProcess([], 0, text, ''.join(f'{n} printed 1\n' for n in order))
        chain.build_step, chain.prove = build, prove
        with open(os.devnull, 'w') as sink, contextlib.redirect_stderr(sink):
            row = chain.steps(a, order, {})
    finally:
        chain.printer.write_stave, chain.build_step, chain.prove = old
    return {n: (r['joined'], r.get('typed'), '; '.join(w for w in r['note'].split('; ') if 'typed entry' in w), chain.unjoined(r)) for n, r in row.items()}


def main():
    wrong = 0

    def same(what, got, want):
        nonlocal wrong
        if got != want:
            wrong += 1
            print(f'{what}: wanted {want}, got {got}')
    ok = ('div0', 'proved', 'for all inputs')
    with tempfile.TemporaryDirectory() as top:
        os.environ['STUB_LOG'] = os.path.join(top, 'log')

        def fresh(name):
            d = os.path.join(top, name)
            os.mkdir(d)
            tool = os.path.join(d, 'tool')
            with open(tool, 'w') as f:
                f.write(TOOL.format(python=sys.executable))
            os.chmod(tool, os.stat(tool).st_mode | stat.S_IXUSR)
            return d
        d = fresh('good')
        rows, groups, broken, runs = one(d, {'a': [], 'b': ['a'], 'c': [], 'e': ['b']})
        same('good rows', rows, dict.fromkeys('abce', ok))
        same('good groups', (len(groups['all proved']), broken), (4, []))
        same('second run starts nothing', one(d, {'a': [], 'b': ['a'], 'c': [], 'e': ['b']})[3], (0, 0))
        same('other tries', one(d, {'a': [], 'b': ['a'], 'c': [], 'e': ['b']}, tries=2)[3][0] > 0, True)
        d = fresh('slow')
        calls = {'a': [], 'slow': [], 'b': [], 'c': [], 'f': ['slow'], 'g': ['f', 'a'], 'array': [], 'bad': []}
        rows, groups, broken, _ = one(d, calls, block=10, jobs=1)
        same('slow', rows['slow'], ('search', 'unknown', 'no answer in 2 s'))
        same('beside slow', [rows[n] for n in 'abc'], [ok] * 3)
        same('callers of slow', [rows[n] for n in 'fg'], [('callee', 'unknown', f'{n} or a function that it calls has no answer: no answer in 2 s') for n in ('slow', 'f')])
        same('slow groups', ({k: sorted(v) for k, v in groups.items() if v}, broken), ({'all proved': ['a', 'b', 'c'], 'proved if an area is one array': ['array'], 'input': ['bad'], 'unknown': ['f', 'g', 'slow']}, []))
        same('slow again', one(d, calls, block=10, jobs=1)[3], (0, 0))
        same('slow again with more time', one(d, calls, block=10, jobs=1, block_limit=3)[3], (1, 0))
        with open(os.path.join(d, 'tool')) as f:
            tool = f.read()
        with open(os.path.join(d, 'tool'), 'w') as f:
            f.write(tool.replace('time.sleep(60)', 'time.sleep(0)'))
        rows, _, _, runs = one(d, calls, block=10, jobs=1, block_limit=4)
        same('slow with an answer', (rows['slow'], runs), (ok, (3, 1)))
        d = fresh('crash')
        rows, groups, broken, _ = one(d, {'a': [], 'crash': [], 'b': [], 'gone': []}, block=10, jobs=1)
        same('crash', (rows['crash'][:2], rows['a'], rows['b'], rows['gone'][:2], len(broken)), (('search', 'unknown'), ok, ok, ('model', 'unknown'), 1))
        same('crash refused', groups['refused'], ['gone'])
        d = fresh('late')
        calls = {'a': [], 'late': [], 'b': [], 'refuse': [], 'up': ['refuse', 'a']}
        rows, _, broken, _ = one(d, calls, block=10, jobs=1)
        same('late', rows, {'a': ok, 'b': ok, 'late': ('div0', 'unknown', 'Lean: no answer in 5 s'), 'refuse': ('div0', 'unknown', 'Lean: type mismatch'),
                            'up': ('callee', 'unknown', 'refuse or a function that it calls has no answer: Lean: type mismatch')})
        same('late broken', broken, [])
        same('late again', one(d, calls, block=10, jobs=1)[3], (0, 0))
        d = fresh('dead')
        rows, _, broken, _ = one(d, {'a': [], 'dead': [], 'b': []}, block=10, jobs=1)
        same('dead', ([rows[n] for n in 'ab'], rows['dead'][1], len(broken)), ([ok, ok], 'unknown', 1))
        d = fresh('buffers')
        tool = os.path.join(d, 'tool')
        with open(tool, 'w') as f:
            f.write(BUFFERS.format(python=sys.executable))
        lines = {n: f'fn old_{n} w 0 0 d65f03c0' for n in ('good', 'second', 'bad', 'wrong', 'open', 'none', 'slow', 'crash')}

        def buffers(**more):
            a = Args()
            a.out = d
            for k, v in more.items():
                setattr(a, k, v)
            job = outside.Outside(a, tool, 'library', lean)
            return {t[0]: tuple(t[1:]) for t in job.rows(lines) if t[2] == 'outside'}, job.broken
        rows, broken = buffers()
        fine = ('', 'outside', 'proved', 'outside', 'no access outside the buffers; assumes of g: it returns')
        same('buffers', {n: rows[n] for n in rows if n != 'crash'}, {'good': fine, 'second': fine, 'bad': ('+0x8', 'outside', 'input', 'leaves', 'load of 4 bytes at a0 + 4 with a0 -> 0 bytes, a1 = 0'),
             'wrong': ('+0x8', 'outside', 'unknown', '', 'Lean: type mismatch; load of 4 bytes at a0 + 4 with a0 -> 0 bytes'),
             'open': ('', 'outside', 'unknown', '', 'a pointer argument without a length'), 'none': ('', 'outside', 'unknown', '', 'Lean: type mismatch'), 'slow': ('', 'outside', 'unknown', '', 'no answer in 2 s')})
        same('buffers crash', (rows['crash'][:4], len(broken)), (('', 'outside', 'unknown', ''), 1))
        os.remove(os.path.join(d, 'x.outside', 'old_good.lean'))
        same('buffers again', (buffers()[0], os.path.exists(os.path.join(d, 'x.outside', 'old_good.lean'))), (rows, False))
        same('buffers without Lean', [buffers(no_lean=True)[0][n][2:] for n in ('good', 'bad')], [('unknown', '', 'not checked by Lean'), ('input', '', 'load of 4 bytes at a0 + 4 with a0 -> 0 bytes, a1 = 0')])
        d = fresh('route')
        route_a = Args()
        route_a.out = d
        old_bin, old_lib, old_lean = chain.BIN, chain.library, chain.run_lean
        try:
            chain.BIN = d
            chain.library = lambda: 'library'
            chain.run_lean = lean
            os.symlink(os.path.join(d, 'tool'), os.path.join(d, 'a64safe'))
            seen_failed = []
            def stub_more(failed):
                seen_failed.append(dict(failed))
                return [['gone', '', 'outside', 'proved', 'outside', 'no access outside the buffers']], []
            with open(os.devnull, 'w') as sink, contextlib.redirect_stderr(sink):
                tbl, _ = chain.safety_step(route_a, order_of({'gone': [], 'a': []}), {}, lambda n, at=0: '', stub_more)
            same('route passed model row', 'gone' in seen_failed[0], True)
            same('route keeps the first refusal', [t[2:4] for t in tbl if t[0] == 'gone'], [['model', 'unknown'], ['outside', 'proved']])
            lines, groups = safety.summary(tbl, ['gone', 'a'], {})
            same('route groups', (groups['all proved'], groups['refused']), (['a'], ['gone']))
            same('route counts the accesses', [l[1] for l in lines if l[0] == 'no access outside the buffers'], [1])
        finally:
            chain.BIN, chain.library, chain.run_lean = old_bin, old_lib, old_lean
        merged_refuse = safety.merge_outside([['gone', '', 'model', 'unknown', '', 'not lifted: callee x is not lifted']], [['gone', '', 'outside', 'unknown', '', 'not lifted: vector instruction at +4']])
        same('merge second refusal', merged_refuse, [['gone', '', 'model', 'unknown', '', 'vector instruction at +4']])
        merged_nolen = safety.merge_outside([['gone', '', 'model', 'unknown', '', 'not lifted: callee x is not lifted']], [['gone', '', 'outside', 'unknown', '', 'a pointer argument without a length']])
        same('merge pointer no length', len(merged_nolen), 2)
        merged_unknown = safety.merge_outside([['gone', '', 'model', 'unknown', '', 'not lifted: +12']], [['gone', '', 'outside', 'unknown', '', 'no answer in 2 s']])
        same('merge no answer', [t[5] for t in merged_unknown], ['not lifted: +12', 'no answer in 2 s'])
        same('typed entries', typed(top), {'add': ('both', 'no', 'no typed entry, the name add_typed is taken', True), 'add_typed': ('both', None, '', False),
             'odd': ('both', 'no', 'no typed entry: a reason', True), 'sub': ('both', None, 'typed entry add', False)})
    names = {'f_1', 'g.isra.0'}
    for text, want in [('callee f_1 is not lifted', 'callee F is not lifted'), ('f_1: no signature', 'no signature'), ('shift amount; arguments 64, 5', 'shift amount'),
                       ('not lifted: the jump at +0x1c leaves', 'not lifted: the jump at N leaves'), ('divisor 0, ARM gives 0', 'divisor 0, ARM gives 0'),
                       ('load of 4 bytes at a0 + 4 with a0 -> 0 bytes', 'load of 4 bytes outside the buffers'), ('store of 8 bytes at g1 - 8 with g1 -> 4 bytes', 'store of 8 bytes outside the buffers'),
                       ('callee g.isra.0 is refused: f_1: no signature', 'no signature')]:
        same(text, safety.plain(text, names), want)
    for text, want in [("'old_f.strict' depends on axioms: [propext, Classical.choice, Quot.sound]", {'old_f.strict'}), ("'old_f.within_g.ends' does not depend on any axioms", {'old_f.within_g.ends'}),
                       ("'old_f.strict' depends on axioms: [propext,\n sorryAx]", set()), ("'old_f.strict' depends on axioms: [Lean.ofReduceBool]", set()), ('type checking took 3 s', set())]:
        same(text, chain.sound(text), want)
    for run, want in [(lambda: None, None), (lambda: sys.exit('text'), 2), (lambda: sys.exit(1), 1), (lambda: 1 // 0, 2)]:
        old, sys.stderr = sys.stderr, open(os.devnull, 'w')
        try:
            chain.guarded(run)
            got = None
        except SystemExit as e:
            got = e.code
        finally:
            sys.stderr.close()
            sys.stderr = old
        same('exit code', got, want)
    for argv, want in [(['--help'], 0), ([], 2), (['/nowhere.o', '--all', '--out', '/tmp'], 2)]:
        r = subprocess.run([sys.executable, '-B', os.path.join(STAVE, 'chain.py'), *argv], capture_output=True)
        same(f'chain.py {argv}', r.returncode, want)
    print(f'blocks: {wrong} wrong')
    raise SystemExit(1 if wrong else 0)


if __name__ == '__main__':
    main()
