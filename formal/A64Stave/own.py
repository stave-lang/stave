import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

import extra, objects, outside, safety, verdict

TOOL = 'a64pass'
BOTH = {'outside', 'whole'}
SURE = re.compile(r'(?m)^def (old_\w+)\.sure(\d+) :')
WRITES = re.compile(r'wr := true(?!, fill := some \(\.lit 0\))|A64Run\.Known\.')
BACKED = re.compile(r'A64Safe\.Fill\.Backed img \[([^\]]*)\] callee (old_\w+)\.fn\.u := by\n')


def graph(program, who):
    out, todo = {}, [(n, d) for n, d in who.items() if d is not None]
    while todo:
        n, d = todo.pop()
        if n in out:
            continue
        try:
            calls = [c for c in outside.slots(program, d)[1] if c.path]
        except objects.Refused:
            calls = []
        out[n] = d, [program.key(c) for c in calls]
        todo += [(program.key(c), c) for c in calls]
    return out


def below(calls, n):
    out, todo = set(), list(calls[n][1])
    while todo:
        c = todo.pop()
        if c not in out:
            out.add(c)
            todo += calls[c][1]
    return out


def wanted(calls, table):
    left, rests = set(extra.open_names(table)), {}
    for t in table:
        if t[3] == 'proved':
            rests.setdefault(t[0], set()).update(x[7:] for x in verdict.names_of(t[5]) if x.startswith('callee:'))
    return [n for n, (_, l) in calls.items() if l and (n in left or rests.get(n, set()) & set(l))]


def groups(calls, names):
    out = []
    for n in names:
        cur = {n} | below(calls, n)
        for g in [g for g in out if g & cur]:
            out.remove(g)
            cur |= g
        out.append(cur)
    return [sorted(g) for g in out]


def unbacked(text, old, good, names):
    lost = [f'{f}.{t}{k}' for f, k in SURE.findall(text) for t in ('fills', 'vouched') if f'{f}.{t}{k}' not in good]
    if lost:
        return f'{lost[0]} was not accepted, so nothing proves that the callee writes the bytes that the caller counts as written'
    said = [m[1] for m in BACKED.finditer(text.partition(f'\ntheorem {old}.own ')[2]) if m[2] == old]
    if len(said) != 1:
        return f'{old}.own does not say that each callee writes the bytes that it counts as written' if said or WRITES.search(text) else ''
    told = [n.strip().strip('"') for n in said[0].split(',') if n.strip()]
    free = [n for n in told if n.startswith('old_') or f'contract:{n}' not in names]
    return f'{old}.own takes from {free[0]} that it writes bytes, and the row does not name that contract' if free else ''


class Own:
    def __init__(self, a, tool, library, run_lean):
        self.a, self.tool, self.run_lean = a, tool, run_lean
        self.work = os.path.join(a.out, a.name + '.own')
        os.makedirs(self.work, exist_ok=True)
        with open(tool, 'rb') as f:
            self.stamp = safety.digest(f.read(), safety.scripts(), library, a.no_lean)
        self.found = safety.Store(os.path.join(self.work, 'done'))

    def ask(self, folder, text, size, wide=()):
        os.makedirs(folder, exist_ok=True)
        for f in os.listdir(folder):
            os.remove(os.path.join(folder, f))
        limit = self.a.block_limit * size
        try:
            r = subprocess.run([self.tool, folder, *wide], input=text, capture_output=True, text=True, timeout=limit)
        except subprocess.TimeoutExpired:
            return None, f'no answer in {limit} s'
        path = os.path.join(folder, 'pass.tsv')
        if r.returncode or not os.path.exists(path):
            return None, f'{TOOL} stopped with exit {r.returncode}: {((r.stderr or r.stdout).strip().splitlines() or [""])[-1]}'
        with open(path) as f:
            return [l.split('\t') for l in f.read().split('\n') if l.count('\t') == 5], ''

    def check(self, folder, old, names):
        path = os.path.join(folder, old + '.lean')
        if not os.path.exists(path):
            return 'no theorem', False
        good, errors, code = self.run_lean(self.a, path)
        if old + '.own' in good and not errors and code == 0:
            with open(path) as f:
                why = unbacked(f.read(), old, good, names)
            if why:
                print(f'{TOOL}: {why}', file=sys.stderr)
            return why, False
        return f'no answer in {self.a.lean_limit} s' if code is None else next(iter(errors.values()), f'stopped with exit {code}' if code else 'no theorem'), code is None

    def one(self, lines, near):
        text = ''.join(l + '\n' for l in lines.values())
        key = safety.digest(self.stamp, text)
        limits = [self.a.block_limit, 0 if self.a.no_lean else self.a.lean_limit]
        old = self.found.rows.get(key)
        if old and (not old['late'] or old['limits'] >= limits):
            return old['rows'], []
        names, folder = {safety.old_name(n): n for n in lines}, os.path.join(self.work, key[:16])
        rows, why = self.ask(folder, text, len(lines))
        if rows is None:
            late = why.startswith('no answer')
            print(f'{TOOL}: {", ".join(lines)}: {why}', file=sys.stderr)
            return [], [] if late else [f'{next(iter(lines))}: {why}']
        claims = list(dict.fromkeys(t[0] for t in rows if t[4]))
        said, late = {}, False
        named = lambda rows, old: {x for t in rows if t[0] == old and t[4] for x in verdict.names_of(t[5])}
        for old in claims if not self.a.no_lean else ():
            said[old], slow = self.check(folder, old, named(rows, old))
            late |= slow
        again = [old for old in claims if said.get(old)]
        if again:
            wide = sorted({safety.old_name(m) for old in again for m in (names[old], *near[names[old]]) if m in lines})
            more, _ = self.ask(folder + '.wide', text, len(lines), wide)
            for old in again:
                mine = [t for t in more or [] if t[0] == old]
                if any(t[4] for t in mine):
                    why, slow = self.check(folder + '.wide', old, named(mine, old))
                    late |= slow
                    if not why:
                        said[old] = ''
                        rows = [t for t in rows if t[0] != old] + mine
        out = []
        for t in rows:
            n, why = names.get(t[0]), 'not checked by Lean' if self.a.no_lean else said.get(t[0], '')
            if n is None:
                continue
            if not t[4]:
                out.append([n, t[1].split(',')[0], *t[2:]])
            elif not why:
                out.append([n, t[1].split(',')[0], t[2], outside.OPEN.get(t[3], t[3]), t[4].partition('.')[2], t[5].replace(outside.ONCE, '')])
        self.found.put(dict(key=key, rows=out, late=late, limits=limits))
        return out, []


def settle(a, program, who, table, tool, library, run_lean):
    calls = graph(program, who)
    names = wanted(calls, table)
    if not names:
        return table, []
    if not os.path.exists(tool):
        print(f'{TOOL} is not built: {len(names)} functions that call other functions of the object stay as they are', file=sys.stderr)
        return table, []
    lines = {}
    for n in {m for g in groups(calls, names) for m in g}:
        try:
            lines[n] = outside.request(program, calls[n][0])
        except objects.Refused:
            lines[n] = None
    olds = [safety.old_name(n) for n in lines]
    lines = {n: l for n, l in lines.items() if l and olds.count(safety.old_name(n)) == 1}
    work = [{n: lines[n] for n in g if n in lines} for g in groups(calls, names)]
    job = Own(a, tool, library, run_lean)
    near = {n: below(calls, n) for n in lines}
    with ThreadPoolExecutor(a.jobs) as pool:
        said = list(pool.map(lambda l: job.one(l, near) if any(n in l for n in names) else ([], []), work))
    rows, broken = [t for l, _ in said for t in l if t[0] in names], [w for _, l in said for w in l]
    kinds = {}
    for t in rows:
        if t[3] == 'proved' and t[4]:
            kinds.setdefault(t[0], set()).add(t[2])
    done = {n for n, k in kinds.items() if BOTH <= k}
    print(f'own calls: {len(names)} functions with open rows call functions of the given objects, {len(done)} of them are proved together with their callees', file=sys.stderr)
    keep = [t for t in table if not (t[0] in done and t[2] in verdict.BY_ALL and t[3] != 'input')]
    return keep + [t for t in rows if t[0] in done or t[2] == 'contract' and t[3] in ('input', 'unknown')], broken
