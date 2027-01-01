import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

import extra, objects, outside, reads, regions, safety, verdict

TOOL = 'a64pass'
BOTH = {'outside', 'whole'}
WITNESS = {'outside', 'contract', 'div0', 'min_div', 'shift', 'null', 'brk'}
SURE = re.compile(r'(?m)^def (old_\w+)\.sure(\d+) :')
SWORN = re.compile(r'\b(old_\w+)\.(?:sworn|vouched)(\d+)\b')
CALL = re.compile(r'\bcall at \+(\d+): ')
PARTS = re.compile(r'(no complete theorem: )\S+ \S* (\S+) unknown \S* (.*)', re.S)
WRITES = re.compile(r'wr := true(?!, fill := some \(\.lit 0\))|A64Run\.Known\.')
CALLEE = re.compile(r'(?m)^theorem (old_\w+\.settled)\b')
UNSET = re.compile(r'reads ((?:[xv]\d+, )*[xv]\d+) on a path')
CMP, NOP = 0xf100001f, 0xd503201f.to_bytes(4, 'little')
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
    if bare := [t for t in CALLEE.findall(text) if t not in good]:
        return f'{bare[0]} was not accepted, so nothing proves the own function that is called'
    sure = SURE.findall(text)
    asked = [f'{f}.fills{k}' for f, k in sure] + [f'{f}.vouched{k}' for f, k in sorted({*dict(sure).items(), *SWORN.findall(text)})]
    if lost := [t for t in asked if t not in good]:
        return f'{lost[0]} was not accepted, so nothing proves that the callee writes the bytes that the caller counts as written'
    said = [m[1] for m in BACKED.finditer(text.partition(f'\ntheorem {old}.own ')[2]) if m[2] == old]
    if len(said) != 1:
        return f'{old}.own does not say that each callee writes the bytes that it counts as written' if said or WRITES.search(text) else ''
    told = [n.strip().strip('"') for n in said[0].split(',') if n.strip()]
    free = [n for n in told if n.startswith('old_') or f'contract:{n}' not in names]
    return f'{old}.own takes from {free[0]} that it writes bytes, and the row does not name that contract' if free else ''


def reached(program, d):
    try:
        words, calls = outside.slots(program, d)
    except objects.Refused:
        return {}
    return {4 * i: calls[int(m[1])] for i, s in enumerate(words[:d.size // 4]) if (m := re.fullmatch(r'(?:@|%tail:)(\d+)', s))}


def reasons(program, calls, told):
    olds = {safety.old_name(n): n for n in calls}

    def shy(n):
        d = calls[n][0]
        if program.said.get(objects.place(d), (d, None, None))[1] is None:
            return 'its signature is not known'
        try:
            return outside.odd(program, d) or f'{TOOL} has no form for the types of its signature'
        except objects.Refused as e:
            return str(e)

    def deal(n, above):
        if n not in told:
            return shy(n)
        mine, why = told[n]
        return why and (mine and of(n, above) or why)

    def of(n, above=()):
        if n not in told:
            return f'not asked: {shy(n)}'
        text = told[n][0]
        if not text:
            for c in calls[n][1] if told[n][1] else ():
                if c in calls and c != n and c not in above and (why := deal(c, [*above, n])):
                    return f'the call goes to {c}, which has no contract: {why}'
            return ''
        if m := PARTS.fullmatch(text):
            text = f'{m[1]}{m[2]}: {m[3]}'
        text = re.sub(r'\bold_\w+', lambda m: olds.get(m[0], m[0]), text)
        c = reached(program, calls[n][0]).get(int(m[1])) if (m := CALL.search(text)) else None
        if c is None:
            return text
        name = program.key(c) if c.path else c.name
        text += f'; the call goes to {name}'
        if name in calls and name != n and name not in above and (why := deal(name, [*above, n])):
            text += f', which has no contract: {why}'
        return text
    return of


def handed(args):
    out, x, v = [], 0, 0
    for t in args:
        real = t in ('f32', 'f64') if isinstance(t, str) else False
        if not (isinstance(t, str) and t in outside.SIZE or isinstance(t, dict) and ('ptr' in t or 'fn' in t)):
            return None
        out.append((reads.FP, v, 64) if real else (reads.GP, x, 64 if isinstance(t, dict) or outside.SIZE[t] == 8 else 32))
        x, v = x + (not real), v + real
    return out if max(x, v) <= 8 else None


def without_vectors(code):
    out = bytearray(code)
    for at in range(0, len(code) // 4 * 4, 4):
        w = int.from_bytes(code[at:at + 4], 'little')
        if w >> 25 & 7 == 7 and (not w >> 28 & 1 or w >> 30 & 1) and reads.step(w) is None:
            out[at:at + 4] = (CMP | w & 0x3e0).to_bytes(4, 'little') if w & 0x9fe08400 == 0x0e000400 else NOP
    return bytes(out)


def asked(program, d):
    elf = program.objects[d.path].elf
    code, calls = elf.data(d.section, d.value, d.size), {}
    try:
        words, callees = outside.slots(program, d)
    except objects.Refused:
        return None
    for i, s in enumerate(words[:d.size // 4]):
        call = re.fullmatch(r'(?:@|%tail:)(\d+)', s)
        if call:
            c = callees[int(call[1])]
            args = program.said.get(objects.place(c), (c, None, None))[1] if c.path else None
            calls[i] = handed(args) if args is not None else None
            if calls[i] is None:
                return None
        elif s.startswith('!') or re.fullmatch(r'd63f0[0-9a-f]{3}', s):
            return None
    found = reads.entry_reads(without_vectors(code), calls, elf.jumps.get((d.section, d.value), {}))
    return None if found is None else {f'x{r}' for k, r in found if k == reads.GP}


def aired(program, who, table):
    out = []
    for t in table:
        m = UNSET.search(t[5]) if t[2:4] == ['unset', 'unknown'] and who.get(t[0]) else None
        seen = asked(program, who[t[0]]) if m else None
        if seen is not None:
            left = [r for r in m[1].split(', ') if r[0] == 'v' or r == 'x0' or r in seen]
            if not left:
                continue
            t = [*t[:5], t[5].replace(m[1], ', '.join(left), 1), *t[6:]]
        out.append(t)
    return out


class Own:
    def __init__(self, a, tool, library, run_lean, half=lambda n, why: False):
        self.a, self.tool, self.run_lean, self.half = a, tool, run_lean, half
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
            return None, f'no answer in {limit} s', {}
        path = os.path.join(folder, 'pass.tsv')
        if r.returncode or not os.path.exists(path):
            return None, f'{TOOL} stopped with exit {r.returncode}: {((r.stderr or r.stdout).strip().splitlines() or [""])[-1]}', {}
        told = {t[0]: (t[4] if t[1] in ('open', 'loop') else '', '' if t[2] == 'callee' else t[4] or 'no contract') for t in (l.split('\t', 4) for l in r.stdout.split('\n')) if len(t) == 5}
        with open(path) as f:
            return [l.split('\t') for l in f.read().split('\n') if l.count('\t') == 5], '', told

    def check(self, folder, old, names, thms=()):
        path = os.path.join(folder, old + '.lean')
        if not os.path.exists(path):
            return 'no theorem', False
        good, errors, code = self.run_lean(self.a, path)
        if thms and all(t.endswith('.leaves') for t in thms):
            if old + '.leaves' in good and not errors and code == 0:
                return '', False
            return f'no answer in {self.a.lean_limit} s' if code is None else next(iter(errors.values()), f'stopped with exit {code}' if code else 'no theorem'), code is None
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
            return old['rows'], [], old['told']
        names, folder = {safety.old_name(n): n for n in lines}, os.path.join(self.work, key[:16])
        rows, why, told = self.ask(folder, text, len(lines))
        while less := [names[old] for old, (mine, _) in told.items() if old in names and self.half(names[old], mine)]:
            lines = {n: re.sub(r'^(fn \S+) x ', r'\1 w ', l) if n in less else l for n, l in lines.items()}
            text = ''.join(l + '\n' for l in lines.values())
            rows, why, told = self.ask(folder, text, len(lines))
        if rows is None:
            late = why.startswith('no answer')
            print(f'{TOOL}: {", ".join(lines)}: {why}', file=sys.stderr)
            return [], [] if late else [f'{next(iter(lines))}: {why}'], {n: (why, why) for n in lines}
        named = lambda rows, old: {x for t in rows if t[0] == old and t[4] for x in verdict.names_of(t[5])}
        thms_of = lambda rows, old: {t[4] for t in rows if t[0] == old and t[4]}
        is_leaves = lambda rows, old: all(t.endswith('.leaves') for t in thms_of(rows, old))
        fsize = lambda d, old: os.path.getsize(p) if os.path.exists(p := os.path.join(d, old + '.lean')) else 0
        deps_of = lambda old: {safety.old_name(m) for m in near.get(names.get(old, ''), ()) if m in lines}
        claims = sorted(
            dict.fromkeys(t[0] for t in rows if t[4]),
            key=lambda old: (0 if is_leaves(rows, old) else 1, len(deps_of(old)), fsize(folder, old)),
        )
        said, late, timed_out = {}, False, set()
        for old in claims if not self.a.no_lean else ():
            if not is_leaves(rows, old) and deps_of(old) & timed_out:
                said[old], slow = f'no answer in {self.a.lean_limit} s', True
            else:
                said[old], slow = self.check(folder, old, named(rows, old), thms_of(rows, old))
            late |= slow
            if slow and not is_leaves(rows, old):
                timed_out.add(old)
        again = [old for old in claims if said.get(old) and not is_leaves(rows, old)]
        if again:
            wide = sorted({m for old in again if old in names for m in (old, *deps_of(old))})
            more, *_ = self.ask(folder + '.wide', text, len(lines), wide)
            wide_timed_out = set()
            for old in again:
                mine = [t for t in more or [] if t[0] == old]
                if any(t[4] for t in mine):
                    p1, p2 = os.path.join(folder, old + '.lean'), os.path.join(folder + '.wide', old + '.lean')
                    same = os.path.exists(p1) and os.path.exists(p2) and open(p1, 'rb').read() == open(p2, 'rb').read()
                    if same:
                        if old in timed_out:
                            wide_timed_out.add(old)
                        continue
                    if deps_of(old) & wide_timed_out:
                        late = True
                        wide_timed_out.add(old)
                        continue
                    why, slow = self.check(folder + '.wide', old, named(mine, old), thms_of(mine, old))
                    late |= slow
                    if slow:
                        wide_timed_out.add(old)
                    if not why:
                        said[old] = ''
                        rows = [t for t in rows if t[0] != old] + mine
        out = []
        for t in rows:
            n, why = names.get(t[0]), 'not checked by Lean' if self.a.no_lean else said.get(t[0], '')
            if n is None:
                continue
            if not t[4]:
                if not (t[2] == 'outside' and t[3] == 'input'):
                    out.append([n, t[1].split(',')[0], *t[2:]])
            elif not why:
                out.append([n, t[1].split(',')[0], t[2], outside.OPEN.get(t[3], t[3]), t[4].partition('.')[2], t[5].replace(outside.ONCE, '')])
            elif self.a.no_lean and t[3] in outside.OPEN:
                out.append([n, t[1].split(',')[0], t[2], 'unknown', '', why])
            elif self.a.no_lean and t[3] == 'input' and t[4].endswith('.leaves'):
                out.append([n, t[1].split(',')[0], t[2], 'input', '', t[5]])
        tried = {old for old in said if said[old] and os.path.exists(os.path.join(folder, old + '.lean'))}
        told = {names[old]: (f'Lean does not accept the theorem with the callees: {said[old]}' if old in tried else mine, why) for old, (mine, why) in told.items() if old in names}
        self.found.put(dict(key=key, rows=out, late=late, limits=limits, told=told))
        return out, [], told


def request_for(program, d):
    if line := outside.request(program, d):
        return line
    args = program.said.get(objects.place(d), (d, None, None))[1]
    if args and regions.ranged(args) and 'out' not in regions.keys(args) and (l := regions.region(args)):
        null_fns = [f'&n:{j}' for j, t in enumerate(args) if isinstance(t, dict) and 'fn' in t and t.get('null')]
        bools = [f'&b:{j}' for j, t in enumerate(args) if t == 'bool']
        return outside.spoken(program, d, l, outside.answer(program, d), *outside.slots(program, d), [*null_fns, *bools])
    return None


def settle(a, program, who, table, tool, library, run_lean):
    calls, table = graph(program, who), aired(program, who, table)
    names = wanted(calls, table)
    if not names:
        return table, []
    if not os.path.exists(tool):
        print(f'{TOOL} is not built: {len(names)} functions that call other functions of the object stay as they are', file=sys.stderr)
        return table, []
    lines = {}
    for n in {m for g in groups(calls, names) for m in g}:
        try:
            lines[n] = request_for(program, calls[n][0])
        except objects.Refused:
            lines[n] = None
    olds = [safety.old_name(n) for n in lines]
    lines = {n: l for n, l in lines.items() if l and olds.count(safety.old_name(n)) == 1}
    work = [{n: lines[n] for n in g if n in lines} for g in groups(calls, names)]
    job = Own(a, tool, library, run_lean, lambda n, why: outside.halve(program, calls[n][0], why))
    near = {n: below(calls, n) for n in lines}
    with ThreadPoolExecutor(a.jobs) as pool:
        said = list(pool.map(lambda l: job.one(l, near) if any(n in l for n in names) else ([], [], {}), work))
    open_set = set(extra.open_names(table))
    rows, broken = [t for l, *_ in said for t in l if t[0] in names or t[0] in open_set and t[2] in WITNESS and t[3] == 'input' and (t[4] or a.no_lean)], [w for _, l, _ in said for w in l]
    kinds = {}
    for t in rows:
        if t[3] == 'proved' and t[4]:
            kinds.setdefault(t[0], set()).add(t[2])
    done = {n for n, k in kinds.items() if BOTH <= k}
    print(f'own calls: {len(names)} functions with open rows call functions of the given objects, {len(done)} of them are proved together with their callees', file=sys.stderr)
    keep = [t for t in table if not (t[0] in done and verdict.settles(t) and t[3] != 'input')]
    of = reasons(program, calls, {n: tuple(t) for *_, l in said for n, t in l.items()})
    tell = [[n, '', verdict.OWN, 'hint', '', why] for n in names if n not in done and (why := of(n))]
    return keep + [t for t in rows if t[0] in done or t[2] == 'contract' and t[3] in ('input', 'unknown') or t[2] in WITNESS and t[3] == 'input' and (t[4] or a.no_lean)] + tell, broken
