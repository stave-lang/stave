import hashlib, json, os, re, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor

HEAD = ['function', 'address', 'kind', 'verdict', 'theorem', 'detail', 'source']
SURE = ('proved', 'hint')
ONE_ARRAY = 'if_one_array'
HEAVY = 600_000


def digest(*parts):
    h = hashlib.sha256()
    for p in parts:
        h.update(p if isinstance(p, bytes) else str(p).encode())
        h.update(b'\0')
    return h.hexdigest()


def scripts():
    here = os.path.dirname(os.path.abspath(__file__))
    out = []
    for p in [*sorted(os.path.join(here, f) for f in os.listdir(here) if f.endswith('.py')), *(os.path.join(here, '..', 'A64Run', f) for f in ('lift.py', 'tables.py'))]:
        with open(p, 'rb') as f:
            out.append(f.read())
    return digest(*out)


def old_name(n):
    s = 'old_' + n.replace('.', '_')
    raw = s.encode('utf-8', errors='surrogateescape')
    if len(raw) <= 160:
        return s
    return raw[:143].decode('utf-8', errors='ignore') + '_' + digest(n)[:16]


class Store:
    def __init__(self, path):
        self.path, self.rows, self.lock = path, {}, threading.Lock()
        if os.path.exists(path):
            with open(path) as f:
                for l in f:
                    try:
                        d = json.loads(l)
                    except ValueError:
                        continue
                    self.rows[d['key']] = d

    def put(self, d):
        with self.lock:
            self.rows[d['key']] = d
            with open(self.path, 'a') as f:
                f.write(json.dumps(d) + '\n')


class Safety:
    def __init__(self, a, order, tool, library, run_lean):
        self.a, self.order, self.tool, self.library, self.run_lean = a, order, tool, library, run_lean
        self.base = os.path.join(a.out, a.name + '.safety')
        self.work = self.base + '.d'
        os.makedirs(self.work, exist_ok=True)
        self.found, self.checked = Store(os.path.join(self.work, 'search')), Store(os.path.join(self.work, 'check'))
        self.state, self.keys, self.broken, self.count, self.lock = {}, {}, [], 0, threading.Lock()
        self.stamp = f'{int(time.time())}_{os.getpid()}'

    def request(self, n):
        _, (args, ret), words, calls, _ = self.order[n]
        return ' '.join(['fn', n, ret, str(len(args)), *args, str(len(calls)), *calls, *words])

    def closure(self, names):
        out = {}

        def add(n):
            if n not in out:
                for c in self.order[n][3]:
                    add(c)
                out[n] = None
        for n in names:
            add(n)
        return list(out)

    def level(self):
        deep = {}

        def of(n):
            if n not in deep:
                deep[n] = 1 + max((of(c) for c in self.order[n][3]), default=-1)
            return deep[n]
        out = {}
        for n in self.order:
            out.setdefault(of(n), []).append(n)
        return [out[k] for k in sorted(out)]

    def fresh(self, suffix):
        with self.lock:
            self.count += 1
            return os.path.join(self.work, f'{self.stamp}_{self.count}{suffix}')

    def search(self):
        with open(self.tool, 'rb') as f:
            tool = digest(f.read())
        with ThreadPoolExecutor(self.a.jobs) as pool:
            again = 0
            for names in self.level():
                left = []
                for n in names:
                    below = [(self.keys[c], self.state[c]['state'], self.state[c]['flags'], self.state[c]['more']) for c in self.order[n][3]]
                    self.keys[n] = digest(tool, self.a.tries, self.request(n), json.dumps(below))
                    old = self.found.rows.get(self.keys[n])
                    if old and (old['state'] == 'done' or old['limit'] >= self.a.block_limit) and (not old['file'] or os.path.exists(os.path.join(self.work, old['file']))):
                        self.state[n] = old
                        again += 1
                    else:
                        left.append(n)
                size = max(1, min(self.a.block, -(-len(left) // self.a.jobs)))
                list(pool.map(self.block, [left[k:k + size] for k in range(0, len(left), size)]))
            print(f'safety: searched {len(self.order)} functions, {again} of them in an earlier run', file=sys.stderr)

    def block(self, names):
        while names:
            base = self.fresh('')
            lines = []
            for c in self.closure(names):
                if c in names:
                    lines.append(self.request(c))
                elif self.state[c]['flags'] != 'r':
                    lines += [' '.join(['known', c, self.state[c]['flags'], *self.state[c]['more']]), self.request(c)]
            with open(base + '.request', 'w') as f:
                f.write('\n'.join(lines) + '\n')
            t = time.time()
            try:
                r = subprocess.run([self.tool, '--index', base + '.index', base + '.request', base + '.rows', base + '.lean', str(self.a.tries)],
                                   stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=self.a.block_limit)
                why = '' if r.returncode == 0 else f'a64safe stopped with exit {r.returncode}: {(r.stderr.strip().splitlines() or [""])[-1]}'
            except subprocess.TimeoutExpired:
                why = f'no answer in {self.a.block_limit} s'
            running, done = self.read(base)
            for n in done:
                names.remove(n)
            if not why:
                if names:
                    raise SystemExit(f'a64safe gave no answer for {names[0]} and did not say so')
            elif done and running in names:
                names.remove(running)
                names.insert(0, running)
            elif not done:
                n = running if running in names else names[0]
                late = why.startswith('no answer')
                if not late:
                    self.broken.append(f'{n}: {why}')
                self.keep(n, state='stopped', limit=self.a.block_limit if late else 0, flags='-', more=[], rows=[[n, '', 'search', 'unknown', '', why]], file='', at=0, size=0, ms=int(1000 * (time.time() - t)))
                names.remove(n)
            os.remove(base + '.request')

    def keep(self, n, **d):
        d = dict(key=self.keys[n], name=n, **d)
        if d['state'] == 'done' or d['limit']:
            self.found.put(d)
        with self.lock:
            self.state[n] = d

    def read(self, base):
        running, done, rows = None, [], {}
        if not os.path.exists(base + '.index'):
            return None, []
        with open(base + '.rows', errors='replace') as f:
            for l in f.read().split('\n')[1:]:
                rows.setdefault(l.split('\t')[0], []).append(l.split('\t'))
        with open(base + '.index') as f:
            text = f.read()
        for l in text.split('\n')[:-1]:
            what, n, *rest = l.split('\t')
            if what == 'start':
                running = n
                continue
            running = None
            flags, at, size, lift, study, *more = rest
            done.append(n)
            self.keep(n, state='done', limit=0, flags=flags, more=more, rows=rows.get(n, []), file=os.path.basename(base) + '.lean', at=int(at), size=int(size), ms=int(lift) + int(study))
        return running, done

    def text(self, n):
        d = self.state[n]
        if not d['size']:
            return ''
        with open(os.path.join(self.work, d['file']), 'rb') as f:
            f.seek(d['at'])
            return f.read(d['size']).decode()

    def head(self):
        for d in self.state.values():
            if d['file']:
                with open(os.path.join(self.work, d['file'])) as f:
                    return f.read(10000).partition('open A64 A64Run\n\n')[0] + 'open A64 A64Run\n\n'
        return ''

    def open(self, key):
        old = self.checked.rows.get(key)
        return old is None or old.get('limit', self.a.lean_limit) < self.a.lean_limit

    def check(self):
        head = self.head()
        texts = {n: digest(self.text(n)) for n in self.order}
        keys = {n: digest(self.library, head, *(texts[c] for c in self.closure([n]))) for n in self.order if self.state[n]['size']}
        todo = {n for n in keys if self.open(keys[n])}
        if len(todo) < len(keys):
            print(f'safety: {len(keys) - len(todo)} functions checked in an earlier run', file=sys.stderr)
        blocks, cur, seen = [], [], set()
        for n in reversed(keys):
            if n in seen:
                continue
            cur = self.closure([*cur, n])
            seen |= set(cur)
            if len(cur) >= self.a.block or sum(self.state[c]['size'] for c in cur) >= HEAVY:
                blocks.append(cur)
                cur = []
        blocks += [cur] if cur else []
        files = [self.base + (f'_{k}' if len(blocks) > 1 else '') + '.lean' for k in range(len(blocks))]
        with ThreadPoolExecutor(self.a.jobs) as pool:
            left = [n for l in pool.map(lambda x: self.lean(head, keys, todo, *x), zip(blocks, files)) for n in l]
            left = [n for n in reversed(keys) if n in left]
            list(pool.map(lambda x: self.open(keys[x[1]]) and self.lean(head, keys, todo, self.closure([x[1]]), f'{self.base}_one{x[0]}.lean', True), enumerate(left)))
        return keys

    def lean(self, head, keys, todo, names, path, alone=False):
        names = [n for n in names if self.state[n]['size']]
        with open(path, 'w') as f:
            f.write(head)
            for n in names:
                f.write(self.text(n))
        if not todo & set(names):
            return []
        t = time.time()
        good, errors, code = self.run_lean(self.a, path)
        why = f'no answer in {self.a.lean_limit} s' if code is None else 'a theorem is missing' if code == 0 else f'stopped with exit {code}'
        print(f'{path}: Lean {time.time() - t:.0f} s, exit {code}, {len(names)} functions', file=sys.stderr)
        left = []
        for n in names:
            raw_old = 'old_' + n.replace('.', '_')
            asked = re.findall(r'(?m)^#print axioms (\S+)$', self.text(n))
            # a64safe emits untruncated leanName identifiers; match against the emitted prefix.
            prefix = asked[0].partition('.')[0] if asked else raw_old
            have = sorted(x.partition('.')[2] for x in good if x.partition('.')[0] == prefix)
            bad = errors.get(prefix, '')
            d = dict(key=keys[n], name=n, theorems=have, error=bad)
            if not bad and '' not in errors and all(x in good for x in asked):
                self.checked.put(d)
            elif bad and '' not in errors and code == 1:
                self.checked.put(d)
            elif '' in errors:
                self.checked.rows[keys[n]] = dict(d, error=errors[''])
                self.broken.append(f'{os.path.basename(path)}: Lean: {errors[""]}')
            elif not alone:
                left.append(n)
            elif n == names[-1] and code is None:
                self.checked.put(dict(d, error=why, limit=self.a.lean_limit))
            elif n == names[-1]:
                self.checked.rows[keys[n]] = dict(d, error=why)
                self.broken.append(f'{n}: Lean {why}')
        return left

    def rests(self, n):
        names = sorted({w[2:] for c in self.closure([n]) for w in self.order[c][2] if w.startswith('&?')})
        return f'; [assume {" ".join(names)}]' if names else ''

    def table(self, keys):
        out, lost = [], {}
        for n in self.order:
            rests = self.rests(n)
            done = self.checked.rows.get(keys.get(n), {}) if keys is not None else {}
            if self.state[n]['state'] == 'stopped':
                lost[n] = self.state[n]['rows'][0][5]
            for t in self.state[n]['rows']:
                t = list(t)
                if not (t[4] and t[4] in done.get('theorems', []) and not done['error']):
                    if t[3] == 'proved' or t[4] and t[3] == ONE_ARRAY:
                        t[3], t[5] = 'unknown', 'not checked by Lean' if keys is None else f'Lean: {done.get("error") or "no theorem"}'
                        if keys is not None:
                            lost.setdefault(n, t[5])
                    t[4] = ''
                if t[3] in ('proved', 'input', ONE_ARRAY):
                    t[5] += rests
                out.append(t)
            for c in self.order[n][3]:
                if c in lost:
                    out.append([n, '', 'callee', 'unknown', '', f'{c} or a function that it calls has no answer: {lost[c]}'])
                    lost.setdefault(n, lost[c])
        return out


def plain(text, names):
    text = re.sub(r'^(load|store) of (\d+) bytes at [afg]\d+ [-+] .*', r'\1 of \2 bytes outside the buffers', text)
    text = text.split('; arguments ')[0].split('; the index at ')[0]
    text = re.sub(r'[\w.$]+', lambda m: 'F' if m[0] in names or m[0].rstrip('.') in names else m[0], text)
    while m := re.match(r'(callee F (?:is|has) \w+(?: \w+)?): F: ', text):
        text = text[m.end():]
    text = re.sub(r'^(?!Lean:)[\w.$@]+: ', '', text)
    return re.sub(r'(?<!\w)[-+]?(?:0x[0-9a-f]+|\d{2,}|(?<=[-+])\d+)\b', 'N', text)


def tally(table, names):
    groups = {'all proved': [], 'proved if an area is one array': [], 'input': [], 'unknown': [], 'refused': []}
    rows = {}
    for t in table:
        rows.setdefault(t[0], []).append(t)
    why = {}
    for n in names:
        l = [t for t in rows.get(n, []) if t[3] != 'hint']
        verdicts = {t[3] for t in l}
        if any(t[2] == 'model' for t in l):
            group = 'refused'
        elif 'unknown' in verdicts or not l:
            group = 'unknown'
        elif 'input' in verdicts:
            group = 'input'
        elif verdicts <= {'proved'}:
            group = 'all proved'
        elif verdicts <= {'proved', ONE_ARRAY}:
            group = 'proved if an area is one array'
        else:
            group = 'unknown'
        groups[group].append(n)
        if not l:
            why.setdefault(('unknown', '', 'no row for this function'), {}).setdefault(n, 0)
        for t in l:
            if t[3] not in SURE:
                key = ('refused' if t[2] == 'model' else t[3], t[2], plain(t[5], names))
                seen = why.setdefault(key, {})
                seen[n] = seen.get(n, 0) + 1
    return groups, why


def merge_outside(table, out_rows):
    refused = {r[0]: r[5].removeprefix('not lifted:').strip() for r in out_rows if r[2] == 'outside' and r[5].startswith('not lifted:')}
    out, said = [], set()
    for t in table:
        if t[2] == 'model' and refused.get(t[0]):
            t = [*t[:5], refused[t[0]], *t[6:]]
            said.add(t[0])
        out.append(t)
    return out + [r for r in out_rows if not (r[0] in said and r[2] == 'outside')]


def summary(table, names, sizes):
    known = set(names)
    groups, why = tally(table, known)
    both = len({t[0] for t in table if t[3] == 'input'} & set(groups['unknown']))
    lines = [['what', 'functions', 'rows', 'kind', 'reason', 'smallest']]
    lines.append(['functions', len(names), len(table), '', '', ''])
    for g, l in groups.items():
        lines.append([g, len(l), '', '', f'{both} of them have a row with an input too' if g == 'unknown' and both else '', ''])
    fine = {t[0] for t in table if t[2] == 'outside' and t[3] == 'proved'} & set(groups['refused'])
    if fine:
        lines.append(['no access outside the buffers', len(fine), '', '', 'counted under refused: no row says more about them', ''])
    for (g, kind, text), seen in sorted(why.items(), key=lambda x: (x[0][0], -len(x[1]), x[0])):
        lines.append(['why ' + g, len(seen), sum(seen.values()), kind, text, min(seen, key=lambda n: (sizes.get(n, 1 << 30), n))])
    return lines, groups
