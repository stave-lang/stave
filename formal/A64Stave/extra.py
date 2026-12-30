import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

import needsig, objects, outside, safety

GROUP, WEIGHT = 10, 400_000
START = re.compile(r'(?m)^theorem (old_\w+)\.(vc\d+)\b')
BARE = re.compile(r' p\d+(?= )')
NEED = 'a64need'
LOST = 'Lean does not find the library'
LIBRARY = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '.lake', 'build', 'lib', 'lean')
MORE = tuple(f'.more{i}.lean' for i in (1, 2))


def open_names(table):
    out = {}
    for t in table:
        if t[3] not in ('proved', 'hint'):
            out[t[0]] = None
    seen = {t[0] for t in table if t[3] == 'input' and t[4] and t[2] != 'shift'}
    return [n for n in out if n not in seen]


def refusal(e):
    return str(e).splitlines()[0] if str(e) else type(e).__name__


class Extra:
    def __init__(self, a, tool, library, run_lean):
        self.a, self.tool, self.run_lean = a, tool, run_lean
        self.work = os.path.join(a.out, a.name + '.settled')
        os.makedirs(self.work, exist_ok=True)
        self.found, self.checked = safety.Store(os.path.join(self.work, 'search')), safety.Store(os.path.join(self.work, 'check'))
        with open(tool, 'rb') as f:
            self.stamp = safety.digest(f.read(), safety.scripts())
        self.library, self.broken, self.count = library, [], 0

    def folder(self, n):
        return os.path.join(self.work, safety.old_name(n) + '.d')

    def text(self, n, end='.safe.lean'):
        path = os.path.join(self.folder(n), safety.old_name(n) + end)
        if not os.path.exists(path):
            return ''
        with open(path) as f:
            return f.read()

    def search(self, item):
        n, line = item
        key = safety.digest(self.stamp, line)
        old = self.found.rows.get(key)
        if old and (not old['late'] or old['limit'] >= self.a.block_limit) and (not old['text'] or safety.digest(self.text(n)) == old['text']):
            return n, old['rows']
        path = os.path.join(self.folder(n), safety.old_name(n) + '.safe.lean')
        os.makedirs(self.folder(n), exist_ok=True)
        for p in (path, *(path[:-10] + e for e in MORE)):
            if os.path.exists(p):
                os.remove(p)
        with open(os.path.join(self.folder(n), 'request'), 'w') as f:
            f.write(line + '\n')
        late, rows = False, []
        try:
            r = subprocess.run([self.tool, self.folder(n), 'safe'], input=line + '\n', capture_output=True, text=True, timeout=self.a.block_limit)
        except subprocess.TimeoutExpired:
            late, rows = True, [[n, '', 'all', 'unknown', '', f'no answer in {self.a.block_limit} s']]
        else:
            if r.returncode:
                why = f'a64outside safe stopped with exit {r.returncode}: {((r.stderr or r.stdout).strip().splitlines() or [""])[-1]}'
                self.broken.append(f'{n}: {why}')
                return n, [[n, '', 'all', 'unknown', '', why]]
            head = safety.old_name(n) + '\t'
            rows = [[n, *l.split('\t')[1:]] for l in r.stdout.split('\n') if l.startswith(head)]
        text = self.text(n)
        self.found.put(dict(key=key, rows=rows, late=late, limit=self.a.block_limit, text=text and safety.digest(text)))
        return n, rows

    def key(self, n):
        return safety.digest(self.library, self.text(n))

    def known(self, n):
        old = self.checked.rows.get(self.key(n))
        return old if old and (not old['late'] or old['limit'] >= self.a.lean_limit) else None

    def keep(self, n, why, late=False):
        self.checked.put(dict(key=self.key(n), name=n, why=why, late=late, limit=self.a.lean_limit))

    def path(self, end='.lean'):
        with self.lock:
            self.count += 1
            return os.path.join(self.work, f'Part{self.count}{end}')

    def check(self, names):
        import threading
        self.lock = threading.Lock()
        left = [n for n in names if self.known(n) is None]
        groups, cur, size = [], [], 0
        for n in sorted(left, key=lambda n: len(self.text(n))):
            k = len(self.text(n))
            if cur and (len(cur) >= GROUP or size + k > WEIGHT):
                groups.append(cur)
                cur, size = [], 0
            cur, size = [*cur, n], size + k
        groups += [cur] if cur else []
        with ThreadPoolExecutor(self.a.jobs) as pool:
            again = [n for l in pool.map(self.group, groups) for n in l]
            list(pool.map(self.alone, again))
            list(pool.map(self.wider, [n for n in left if self.known(n) and self.known(n)['why'] and not self.known(n)['late']]))
        return {n: (self.known(n) or {'why': 'no answer of Lean'})['why'] for n in names}

    def group(self, names):
        texts = [self.text(n) for n in names]
        head = texts[0].partition('open A64 A64Run\n')[0] + 'open A64 A64Run\n'
        path = self.path()
        with open(path, 'w') as f:
            f.write(head + ''.join(t.partition('open A64 A64Run\n')[2] for t in texts))
        good, errors, code = self.run_lean(self.a, path)
        again = []
        for n in names:
            old = safety.old_name(n)
            if '' in errors:
                again.append(n)
            elif old + '.safe' in good and old not in errors:
                self.keep(n, '')
            elif old in errors and code is not None:
                self.keep(n, errors[old])
            else:
                again.append(n)
        return again

    def wider(self, n):
        old = safety.old_name(n)
        for text in (self.text(n, e) for e in MORE):
            if not text:
                return
            path = self.path()
            with open(path, 'w') as f:
                f.write(text)
            good, errors, code = self.run_lean(self.a, path)
            if old + '.safe' in good and not errors and code == 0:
                return self.keep(n, '')

    def alone(self, n):
        text, old = self.text(n), safety.old_name(n)
        path = self.path()
        with open(path, 'w') as f:
            f.write(text)
        good, errors, code = self.run_lean(self.a, path)
        if old + '.safe' in good and not errors and code == 0:
            return self.keep(n, '')
        if code is not None:
            return self.keep(n, next(iter(errors.values()), f'stopped with exit {code}'))
        why = self.pieces(n, text, old)
        self.keep(n, why, bool(why))

    def pieces(self, n, text, old):
        cuts = [m.start() for m in START.finditer(text)]
        end = text.find(f'theorem {old}.holds')
        if len(cuts) < 2 or end < cuts[-1]:
            return f'no answer in {self.a.lean_limit} s'
        head, _, defs = text[:cuts[0]].partition('open A64 A64Run\n')
        opened = 'open A64 A64Run\n'
        lines = [l for l in head.split('\n') if not l.startswith('import ')]
        first = [l for l in head.split('\n') if l.startswith('import ')]
        folder = self.path('.d')
        os.makedirs(folder, exist_ok=True)

        def build(name, imports, body, last=False):
            path = os.path.join(folder, name + '.lean')
            with open(path, 'w') as f:
                f.write('\n'.join([*imports, *lines, opened]) + body)
            return self.run_lean(self.a, path, folder, None if last else path[:-5] + '.olean')
        top = old + '_defs'
        good, errors, code = build(top, first, defs)
        if code != 0 or errors:
            return 'Lean refused the definitions of a file in pieces' if code is not None else f'no answer in {self.a.lean_limit} s for the definitions'
        parts = [text[a:b] for a, b in zip(cuts, [*cuts[1:], end])]
        for k, p in enumerate(parts):
            good, errors, code = build(f'{old}_{k}', [f'import {top}'], p)
            if code != 0 or errors:
                return next(iter(errors.values()), '') or f'no answer in {self.a.lean_limit} s for block {k} alone'
        good, errors, code = build(old + '_last', [f'import {old}_{k}' for k in range(len(parts))], text[end:], True)
        return '' if old + '.safe' in good and not errors and code == 0 else next(iter(errors.values()), 'no theorem from the pieces')


def needs(a, lines, tool, signs):
    todo = {n: l for n, l in lines.items() if BARE.search(l)}
    path = os.path.join(os.path.dirname(tool), NEED)
    if not todo:
        return {}, [], []
    if not os.path.exists(path):
        print(f'{NEED} is not built: {len(todo)} functions with a pointer without a length stay open', file=sys.stderr)
        return {}, [], []
    top, rows, longer, broken = os.path.join(a.out, a.name + '.needs'), [], {}, []
    os.makedirs(top, exist_ok=True)
    sheet = os.path.join(top, 'signs')
    with open(sheet, 'w') as f:
        f.write(signs())
    env = dict(os.environ, LEAN_PATH=LIBRARY)

    def one(item):
        n, line = item
        folder = os.path.join(top, safety.old_name(n) + '.d')
        os.makedirs(folder, exist_ok=True)
        table = os.path.join(folder, 'needs.tsv')
        if os.path.exists(table):
            os.remove(table)
        try:
            r = subprocess.run([path, folder, 'jobs=1', f'sig={sheet}', *([] if a.no_lean else [f'check={a.lean_limit}'])], input=line + '\n', env=env, capture_output=True, text=True, timeout=a.block_limit + 3 * a.lean_limit)
        except subprocess.TimeoutExpired:
            return n, None, 'no answer about the need of the pointers'
        if r.returncode or not os.path.exists(table):
            return n, None, f'{NEED} stopped with exit {r.returncode}'
        with open(table) as f:
            found = [l.split('\t') for l in f.read().split('\n') if l.startswith(safety.old_name(n) + '\t')]
        return n, found[0] if found and len(found[0]) >= 7 else None, 'no row about the need of the pointers'
    with ThreadPoolExecutor(a.jobs) as pool:
        for n, t, why in pool.map(one, todo.items()):
            if t is None:
                rows.append([n, '', 'need', 'unknown', '', why])
                broken += [f'{n}: {why}'] * ('stopped' in why)
                continue
            _, said, theorem, roots, need, line, detail = t[:7]
            broken += [f'{n}: {detail}'] * (LOST in detail)
            good = said == 'proved' and theorem and roots in ('agrees', 'given')
            rows.append([n, '', 'need', 'proved' if good else 'unknown', theorem.rpartition('.')[2] if good else '', f'needs: {need}; {detail}' + f'; [assume need:{n}]' * good])
            if good and line:
                longer[n] = line
    return longer, rows, broken


def settle(a, program, who, table, tool, library, run_lean):
    lines, lost = {}, []
    for n in open_names(table):
        if who.get(n) is None:
            continue
        try:
            line = outside.request(program, who[n])
        except objects.Refused as e:
            lost.append([n, '', 'all', 'unknown', '', refusal(e)])
            continue
        if line:
            lines[n] = line
    if not lines or not os.path.exists(tool):
        return lost, []
    longer, asked, fell = needs(a, lines, tool, lambda: needsig.table(program, who))
    lines.update(longer)
    lost += asked
    job = Extra(a, tool, library, run_lean)
    with ThreadPoolExecutor(a.jobs) as pool:
        rows = dict(pool.map(job.search, lines.items()))
    ready = [n for n, l in rows.items() if any(t[3] == 'open' for t in l)]
    said = {n: 'not checked by Lean' for n in ready} if a.no_lean else job.check(ready)
    print(f'settled: {len(lines)} functions with open rows, {len(ready)} plans, {sum(not w for w in said.values())} accepted by Lean', file=sys.stderr)
    refused, out = {t[0] for t in table if t[2] == 'model'}, []
    for n, l in rows.items():
        for t in l:
            if t[3] == 'open':
                why = said[n]
                t = [*t[:3], 'unknown' if why else 'proved', '' if why else t[4].partition('.')[2], why and (why if a.no_lean else f'Lean: {why}') or t[5].replace(outside.ONCE, '')]
            elif n not in refused:
                continue
            if n in longer and t[3] == 'proved':
                t = [*t[:5], f'{t[5]}; [assume need:{n}]']
            out.append(t)
        if n not in refused and not said.get(n, 'x'):
            out += [t for t in l if t[2] == 'beside']
    return lost + out, [*fell, *job.broken]
