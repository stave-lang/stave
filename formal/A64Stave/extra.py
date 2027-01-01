import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

import leanrun, needsig, objects, outside, safety

GROUP, WEIGHT = 10, 400_000
START = re.compile(r'(?m)^theorem (old_\w+)\.(vc\d+)\b')
BARE = re.compile(r' p\d+(?= )')
NEED = 'a64need'
LOST = 'Lean does not find the library'
LIBRARY = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '.lake', 'build', 'lib', 'lean')
MORE = tuple(f'.more{i}.lean' for i in (1, 2))
FIRM = tuple(f'.firm{i}.lean' for i in (0, 1, 2))


def open_names(table):
    out = {}
    for t in table:
        if t[3] not in ('proved', 'hint'):
            out[t[0]] = None
    seen = {t[0] for t in table if t[3] == 'input' and t[4] and t[2] != 'shift'}
    return [n for n in out if n not in seen]


def holds(kind):
    return kind is None or kind[0] == 'array' or kind[0] == 'struct' and any(holds(t) for _, t in kind[2].values())


def single(v):
    return not v.array or v.type is not None and v.type[0] == 'array' and not holds(v.type[2])


def parted(line, near):
    def more(w):
        m = re.fullmatch(r'&=\d+:(\d+):(\d+)(:\w+)?', w)
        l = [v for v in near if m and v.place is not None and (-v.place, v.size) == (int(m[1]), int(m[2]))]
        return w.startswith('&=') and not (l and all(single(v) for v in l))
    return ' '.join(x for w in line.split(' ') for x in [w] * (1 + more(w)))


def near(program, d):
    debug = getattr(program.objects[d.path], 'debug', None)
    return getattr(getattr(debug, 'frames', {}).get((d.section, d.value)), 'vars', [])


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
        self.library, self.broken, self.count, self.other = library, [], 0, {}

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
        path = os.path.join(self.folder(n), safety.old_name(n))
        os.makedirs(self.folder(n), exist_ok=True)
        for p in (path + e for e in ('.safe.lean', *MORE, *FIRM)):
            if os.path.exists(p):
                os.remove(p)
        with open(os.path.join(self.folder(n), 'request'), 'w') as f:
            f.write(line + '\n')
        late, rows = False, []
        try:
            rows, why = self.ask(n, line)
            if why:
                return n, rows
            if rows and all(t[3] != 'open' for t in rows) and any(t[3] == 'unknown' and t[2] != 'all' for t in rows) and not any(t[3] == 'input' and t[4].endswith('.leaves') for t in rows):
                late = True
                more, _ = self.ask(n, line, 'firm')
                late = False
                if any(t[3] == 'open' for t in more):
                    rows = more
                    for old, new in zip(FIRM, ('.safe.lean', *MORE)):
                        if os.path.exists(path + old):
                            os.replace(path + old, path + new)
        except subprocess.TimeoutExpired:
            late, rows = True, rows or [[n, '', 'all', 'unknown', '', f'no answer in {self.a.block_limit} s']]
        text = self.text(n)
        self.found.put(dict(key=key, rows=rows, late=late, limit=self.a.block_limit, text=text and safety.digest(text)))
        return n, rows

    def ask(self, n, line, *mode):
        r = subprocess.run([self.tool, self.folder(n), 'safe', *mode], input=line + '\n', capture_output=True, text=True, timeout=self.a.block_limit)
        if r.returncode:
            why = f'a64outside safe stopped with exit {r.returncode}: {((r.stderr or r.stdout).strip().splitlines() or [""])[-1]}'
            self.broken.append(f'{n}: {why}')
            return [[n, '', 'all', 'unknown', '', why]], why
        head = safety.old_name(n) + '\t'
        return [[n, *l.split('\t')[1:]] for l in r.stdout.split('\n') if l.startswith(head)], ''

    def key(self, n):
        return safety.digest(self.library, self.text(n))

    def known(self, n):
        old = self.checked.rows.get(self.key(n))
        return old if old and (not old['late'] or old['limit'] >= self.a.lean_limit) else None

    def keep(self, n, why, late=False, rows=None):
        self.checked.put(dict(key=self.key(n), name=n, why=why, late=late, limit=self.a.lean_limit, rows=rows))

    def path(self, end='.lean'):
        with self.lock:
            self.count += 1
            return os.path.join(self.work, f'Part{self.count}{end}')

    def check(self, names, wants=None):
        import threading
        self.lock = threading.Lock()
        self.wants = wants or {}
        left = [n for n in names if self.known(n) is None]
        groups = []
        for kind in ('safe', 'leaves'):
            cur, size = [], 0
            for n in sorted((n for n in left if self.wants.get(n, 'safe') == kind), key=lambda n: len(self.text(n))):
                k = len(self.text(n))
                if cur and (len(cur) >= GROUP or size + k > WEIGHT):
                    groups.append(cur)
                    cur, size = [], 0
                cur, size = [*cur, n], size + k
            groups += [cur] if cur else []
        with ThreadPoolExecutor(self.a.jobs) as pool:
            again = [n for l in pool.map(self.group, groups) for n in l]
            list(pool.map(self.alone, again))
            list(pool.map(self.wider, [n for n in left if self.wants.get(n, 'safe') == 'safe' and self.known(n) and self.known(n)['why'] and not self.known(n)['late']]))
        said = {n: self.known(n) or {'why': 'no answer of Lean'} for n in names}
        self.other = {n: d['rows'] for n, d in said.items() if d.get('rows')}
        return {n: d['why'] for n, d in said.items()}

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
            end = self.wants.get(n, 'safe')
            if '' in errors:
                again.append(n)
            elif old + '.' + end in good and old not in errors:
                self.keep(n, '')
            elif old in errors and code is not None:
                self.keep(n, errors[old])
            else:
                again.append(n)
        return again

    def wider(self, n):
        if self.holds(n, MORE):
            return self.keep(n, '')
        with open(os.path.join(self.folder(n), 'request')) as f:
            line = f.read().rstrip('\n')
        for e in FIRM:
            if self.text(n, e):
                os.remove(os.path.join(self.folder(n), safety.old_name(n) + e))
        try:
            rows, why = self.ask(n, line, 'firm')
        except subprocess.TimeoutExpired:
            return
        if self.text(n, FIRM[0]) != self.text(n) and not why and any(t[3] == 'open' for t in rows) and self.holds(n, FIRM):
            self.keep(n, '', rows=rows)

    def holds(self, n, ends):
        old = safety.old_name(n)
        end = self.wants.get(n, 'safe')
        for text in filter(None, (self.text(n, e) for e in ends)):
            path = self.path()
            with open(path, 'w') as f:
                f.write(text)
            good, errors, code = self.run_lean(self.a, path)
            if old + '.' + end in good and not errors and code == 0:
                return True
        return False

    def alone(self, n):
        text, old = self.text(n), safety.old_name(n)
        end = self.wants.get(n, 'safe')
        path = self.path()
        with open(path, 'w') as f:
            f.write(text)
        good, errors, code = self.run_lean(self.a, path)
        if old + '.' + end in good and not errors and code == 0:
            return self.keep(n, '')
        if code is not None:
            return self.keep(n, next(iter(errors.values()), f'stopped with exit {code}'))
        if end == 'leaves':
            return self.keep(n, f'no answer in {self.a.lean_limit} s', True)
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
        r = leanrun.run([path, folder, 'jobs=1', f'sig={sheet}', *([] if a.no_lean else [f'check={a.lean_limit}'])], a.block_limit + 3 * a.lean_limit, getattr(a, 'lean_memory', 0), line + '\n', env=env)
        if r.late:
            return n, None, 'no answer about the need of the pointers' + ', probably over the limit of the memory' * (r.late == 'memory')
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
            lines[n] = parted(line, near(program, who[n])) if '&=' in line else line
    if not lines or not os.path.exists(tool):
        return lost, []
    longer, asked, fell = needs(a, lines, tool, lambda: needsig.table(program, who))
    for n, line in longer.items():
        lines[n] = parted(line, near(program, who[n])) if '&=' in line else line
    lost += asked
    job = Extra(a, tool, library, run_lean)
    with ThreadPoolExecutor(a.jobs) as pool:
        rows = dict(pool.map(job.search, lines.items()))
    is_wit = lambda t: t[3] == 'input' and t[4].endswith('.leaves')
    wants = {n: 'leaves' if any(is_wit(t) for t in l) else 'safe' for n, l in rows.items() if any(t[3] == 'open' or is_wit(t) for t in l)}
    ready = list(wants)
    said = {n: 'not checked by Lean' for n in ready} if a.no_lean else job.check(ready, wants)
    print(f'settled: {len(lines)} functions with open rows, {len(ready)} plans, {sum(not w for w in said.values())} accepted by Lean', file=sys.stderr)
    rows.update(job.other)
    refused, have, out = {t[0] for t in table if t[2] == 'model'}, {tuple(t[:4]) for t in table}, []
    for n, l in rows.items():
        l = [t for t in l if tuple(t[:4]) not in have or t[2] != 'crosses']
        for t in l:
            if t[3] == 'open':
                why = said[n]
                if why and t[2] == 'crosses':
                    continue
                t = [*t[:3], 'unknown' if why else 'proved', '' if why else t[4].partition('.')[2], why and (why if a.no_lean else f'Lean: {why}') or t[5].replace(outside.ONCE, '')]
            elif is_wit(t):
                why = said[n]
                if a.no_lean:
                    t = [*t[:4], '', t[5]]
                elif why:
                    t = [*t[:3], 'unknown', '', f'Lean: {why}; {t[5]}']
                else:
                    t = [*t[:4], t[4].partition('.')[2], t[5]]
            elif n not in refused:
                continue
            if n in longer and t[3] == 'proved':
                t = [*t[:5], f'{t[5]}; [assume need:{n}]']
            out.append(t)
        if n not in refused and not said.get(n, 'x'):
            out += [t for t in l if t[2] == 'beside' or t[2] == 'crosses' and t[3] == 'unknown']
    return lost + out, [*fell, *job.broken]
