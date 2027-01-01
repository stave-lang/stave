import json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

import known, objects, regions, safety, shapes, variadic

SIZE = {'bool': 1, 'u8': 1, 'i8': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'f32': 4, 'u64': 8, 'i64': 8, 'f64': 8}
ONCE = ', once Lean accepts the theorem'
OPEN = {'open': 'proved', 'part': 'unknown', 'array': 'if_one_array'}
OWN = ' while the run stays in its own frame area and reads there only bytes that it wrote; no proof that it does'
INNER = {'ptr', 'len', 'count', 'type', 'at'}
READ = {'ptr', 'len', 'count', 'fields', 'zero', 'type', 'align', 'overlap'}


def _ptr_spec(t):
    if not isinstance(t, dict) or 'ptr' not in t or set(t) - INNER or {'len', 'count'} <= set(t):
        return None
    ptr = t['ptr']
    size = SIZE.get(ptr) if isinstance(ptr, str) else 8 if isinstance(ptr, dict) and 'ptr' in ptr else None
    if size is None:
        return None
    if 'len' in t:
        return f'p{size}@{t["len"]}'
    if 'count' in t:
        return f'p{size}*{t["count"]}'
    return f'p{size}'


def argument(t):
    if objects.lifted(t):
        return objects.KIND[t]
    if isinstance(t, str) and t in shapes.WORD:
        return shapes.WORD[t]
    if isinstance(t, dict) and 'fn' in t:
        return 'x' if t.get('null') else 'f'
    if not isinstance(t, dict) or 'ptr' not in t or set(t) - READ or {'len', 'count'} <= set(t):
        return None
    if t.get('zero'):
        size = SIZE.get(t['ptr']) if isinstance(t['ptr'], str) else None
        return f't{size}' if size == 1 and not {'len', 'count', 'fields'} & set(t) else None
    ptr = t['ptr']
    if isinstance(ptr, dict) and 'ptr' in ptr:
        base = _ptr_spec(t)
        if base is None:
            return None
        cnt = t.get('count')
        inner = _ptr_spec(ptr)
        if isinstance(cnt, int) and 0 < cnt <= 8 and inner and ('*' in inner or '@' in inner):
            return base + ''.join(f'+{8 * i}:{inner}' for i in range(cnt))
        return base
    size = SIZE.get(ptr) if isinstance(ptr, str) else None
    if 'len' in t or 'count' in t:
        base = size and f'p{size}' + (f'@{t["len"]}' if 'len' in t else f'*{t["count"]}')
    else:
        base = f'p{size or 1}'
    if not base:
        return None
    fields = t.get('fields')
    if fields:
        parts = []
        for f in fields:
            if not isinstance(f, dict) or 'at' not in f or 'ptr' not in f:
                return None
            inner = _ptr_spec(f)
            if not inner:
                return None
            parts.append(f'+{f["at"]}:{inner}')
        return base + ''.join(parts)
    return base


def slots(program, d):
    linked = program.linked

    def known(name):
        try:
            return linked(name)
        except objects.Refused:
            return objects.Def('', name, 0, 0, 0, 0)
    program.linked = known
    try:
        return program.slots(d, allow_writable=True)
    finally:
        del program.linked


def signed_length(args):
    return any(str(args[t['len']])[0] == 'i' for t in args if isinstance(t, dict) and isinstance(t.get('len'), int) and t['len'] < len(args))


HALF = 'x0 or d0 holds no known value of the result type'


def result(ret, half=False):
    if ret == 'void':
        return 'w' if half else 'x'
    return 'd' if ret == 'f32' else objects.KIND[ret] if objects.lifted(ret) else 'w' if ret == 'bool' else 'x' if isinstance(ret, dict) and 'ptr' in ret else None


def answer(program, d):
    return result(program.said[objects.place(d)][2], objects.place(d) in getattr(program, 'halves', ()))


def halve(program, d, text):
    said, halves = program.said.get(objects.place(d)), program.__dict__.setdefault('halves', set())
    if HALF not in text or not said or said[2] != 'void' or objects.place(d) in halves:
        return False
    halves.add(objects.place(d))
    return True


def spoken(program, d, args, ret, words, calls, more=()):
    if ret is None or None in args:
        return None
    names, words = known.told([(program.key(c), True) if c.path else (c.name, False) for c in calls], words, program.objects[d.path].elf.jumps.get((d.section, d.value), {}))
    return ' '.join(['fn', safety.old_name(program.key(d)), ret, str(len(args)), *args, str(len(names)), *('!' + n for n in names), *words, *more])


def heaps(calls):
    return any(not c.path and c.name in shapes.HEAP for c in calls)


def odd(program, d):
    _, args, _ = program.said.get(objects.place(d), (d, None, None))
    if args is None:
        return ''
    seen = args if regions.ranged(args) else regions.plain(args)
    why = shapes.odd(seen, heaps(slots(program, d)[1]))
    keys = [sorted({k for t in l if isinstance(t, dict) and 'ptr' in t for k in set(t) - READ}) for l in (seen, args)]
    return why or (f'signature says {", ".join(keys[0] or keys[1])}' if any(keys) else '')


def lines_of(program, d):
    args = program.said.get(objects.place(d), (d, None, None))[1]
    if args is None:
        return None
    ranged, veiled, words = regions.ranged(args), 'out' in regions.keys(args), None
    if ranged or veiled:
        words = slots(program, d)
    null_fns = [f'&n:{j}' for j, t in enumerate(args) if isinstance(t, dict) and 'fn' in t and t.get('null')]
    bools = [f'&b:{j}' for j, t in enumerate(args) if t == 'bool']
    extra = [*null_fns, *bools]
    first = (l := regions.region(args)) and spoken(program, d, l, answer(program, d), *words, extra) if ranged else request(program, d)
    second = (l := regions.veil(args)) and spoken(program, d, l, answer(program, d), *words, extra) if veiled else None
    return first and '\n'.join(['region ' * ranged + first, *(['veil ' + second] if second else [])])


def request(program, d):
    args = program.said.get(objects.place(d), (d, None, None))[1]
    if args is None or regions.ranged(args):
        return None
    args = regions.plain(args)
    words, calls = slots(program, d)
    shaped = shapes.tokens(args, heaps(calls))
    if shaped is None and (shapes.new(args) or signed_length(args)):
        return None
    said = args
    args, more = shaped or ([argument(t) for t in args], [])
    null_fns = [f'&n:{j}' for j, t in enumerate(said) if isinstance(t, dict) and 'fn' in t and t.get('null')]
    bools = [f'&b:{j}' for j, t in enumerate(said) if t == 'bool']
    return spoken(program, d, args, answer(program, d), words, calls, [*known.pointers(said), *more, *null_fns, *bools])


def refused(log):
    out = set()
    with open(log) as f:
        for l in f:
            if not (l.startswith('{') and l.endswith('}\n')):
                continue
            d = json.loads(l)
            if d['severity'] != 'error' or d['data'].startswith('(kernel)'):
                continue
            m = re.match(r'open: case \S*?fact_(\d+)_(\d+)', d['data'])
            if not m:
                return set()
            out.add((int(m[1]), int(m[2])))
    return out


class Outside:
    def __init__(self, a, tool, library, run_lean):
        self.a, self.tool, self.library, self.run_lean = a, tool, library, run_lean
        self.work = os.path.join(a.out, a.name + '.outside')
        os.makedirs(self.work, exist_ok=True)
        self.found, self.broken = safety.Store(os.path.join(self.work, 'done')), []
        self.told, self.asked = {}, {}

    def rows(self, lines):
        with open(self.tool, 'rb') as f:
            tool = safety.digest(f.read(), safety.scripts())
        with ThreadPoolExecutor(self.a.jobs) as pool:
            return [r for l in pool.map(lambda x: self.one(tool, *x), lines.items()) for r in l]

    def one(self, tool, n, line):
        key = safety.digest(tool, self.library, self.a.no_lean, line)
        limits = [self.a.block_limit, 0 if self.a.no_lean else self.a.lean_limit]
        old = self.found.rows.get(key)
        if old and (not old['late'] or old['limits'] >= limits):
            return old['rows']
        rows, late, bad = self.study(n, line)
        self.broken += [f'{n}: {w}' for w in bad]
        if not bad:
            self.found.put(dict(key=key, rows=rows, late=late, limits=limits))
        return rows

    def study(self, n, line):
        old, late, bad = safety.old_name(n), False, []
        for end in ('.lean', '.more', '_more.lean', '.leaves', '_leaves.lean', '_a.lean', '_b.lean', '.veil', '_veil.lean', '_last.lean', '_last1.lean', '_last2.lean'):
            self.told.pop(os.path.join(self.work, old + end), None)
            if os.path.exists(os.path.join(self.work, old + end)):
                os.remove(os.path.join(self.work, old + end))
        folder = os.path.join(self.work, old + '.d')
        os.makedirs(folder, exist_ok=True)
        for end in ('.lean', '.more', '.leaves', '.last', '.veil'):
            if os.path.exists(os.path.join(folder, old + end)):
                os.remove(os.path.join(folder, old + end))
        self.asked[old] = line
        self.told.pop((folder, old), None)
        try:
            r = subprocess.run([self.tool, folder], input=line + '\n', capture_output=True, text=True, timeout=self.a.block_limit)
        except subprocess.TimeoutExpired:
            return [[n, '', 'outside', 'unknown', '', f'no answer in {self.a.block_limit} s']], True, []
        if r.returncode or not r.stdout.startswith(old + '\t'):
            why = f'{os.path.basename(self.tool)} stopped with exit {r.returncode}: {((r.stderr or r.stdout).strip().splitlines() or [""])[-1]}'
            return [[n, '', 'outside', 'unknown', '', why]], False, [why]
        rows = [[n, *l.split('\t')[1:]] for l in r.stdout.split('\n') if l.startswith(old + '\t')]
        for t in rows:
            t[1] = t[1].split(',')[0]
            if not t[4] and t[3] not in OPEN:
                continue
            why = 'not checked by Lean'
            if not self.a.no_lean:
                why, slow = self.check(folder, old, t[4])
                late |= slow
            t[4] = '' if why else t[4].partition('.')[2]
            if t[3] in OPEN and not why:
                own = t[3] == 'part' and any(r[2:4] == ['whole', 'proved'] for r in rows)
                t[3], t[5] = 'proved' if own else OPEN[t[3]], t[5].replace(ONCE, '').replace(OWN if own else ONCE, '')
            elif why and self.a.no_lean and t[3] in OPEN:
                t[3], t[5] = 'unknown', why
            elif why and not self.a.no_lean:
                t[3], t[5] = 'unknown', f'Lean: {why}' + (f'; {t[5]}' if t[3] == 'input' else '')
        done = {r[2] for r in rows if r[3] == 'proved'}
        if {'whole', 'outside'} <= done:
            for t in rows:
                if t[2:4] == ['access', 'unknown']:
                    t[3], t[5] = 'hint', t[5] + '; the rows outside and whole hold for this place too'
        return rows, late, bad

    def check(self, folder, old, theorem):
        why, late = 'no theorem', False
        tries = [('.lean', '.lean', False), ('.more', '_more.lean', False)]
        if theorem.endswith('.leaves'):
            tries = [('.leaves', '_leaves.lean', False)] + tries
        if theorem.endswith('.unread'):
            tries = [('.veil', '_veil.lean', False)]
        if theorem.endswith('.outside'):
            tries += [('.lean', '_a.lean', True), ('_more.lean', '_b.lean', True)]
        for end, name, cut in tries:
            to = os.path.join(self.work, old + name)
            if to not in self.told:
                path = os.path.join(self.work if cut else folder, old + end)
                if not os.path.exists(path):
                    continue
                if cut:
                    with open(path) as f:
                        text, mark, _ = f.read().partition(f'def {old}.marked')
                    if not mark:
                        continue
                    with open(to, 'w') as f:
                        f.write(text)
                else:
                    os.replace(path, to)
                self.told[to] = self.run_lean(self.a, to)
            good, errors, code = self.told[to]
            if theorem in good and not errors and code == 0:
                return '', False
            late |= code is None
            why = f'no answer in {self.a.lean_limit} s' if code is None else next(iter(errors.values()), f'stopped with exit {code}' if code else 'no theorem')
        if not late and ((folder, old) in self.told or os.path.exists(os.path.join(folder, old + '.last'))) and any(theorem in good for good in self.thin(folder, old)):
            return '', False
        return why, late

    def thin(self, folder, old):
        if (folder, old) in self.told:
            return self.told[folder, old]
        drops, out, start = set(), [], time.monotonic()
        for k in range(3):
            path, to = os.path.join(folder, old + '.last'), os.path.join(self.work, old + f'_last{k or ""}.lean')
            if k:
                more = ''.join(f' drop:{h}:{i}' for h, i in sorted(drops))
                line = '\n'.join(l + more if l.startswith('fn ') else l for l in self.asked[old].split('\n'))
                try:
                    subprocess.run([self.tool, folder], input=line + '\n', capture_output=True, text=True, timeout=self.a.block_limit)
                except subprocess.TimeoutExpired:
                    break
                if not os.path.exists(path):
                    break
            os.replace(path, to)
            good, errors, code = self.run_lean(self.a, to)
            out.append(good if code == 0 and not errors else set())
            if code is None or not errors or time.monotonic() - start > self.a.lean_limit:
                break
            more = refused(to[:-5] + '.log')
            if not more or more <= drops:
                break
            drops |= more
        self.told[folder, old] = out
        return out


def run(a, program, wanted, refused, tool, library, run_lean):
    import checks
    known.load(getattr(a, 'given', None))
    lines, lists, lost = {}, {}, []

    def whole(d, line):
        return ('' if line.startswith('region ') else checks.before(program, d, line.split('\n')[0])) + line
    for n in refused:
        if wanted.get(n) is None:
            continue
        if line := lines_of(program, wanted[n]):
            lines[n] = whole(wanted[n], line)
        elif line := variadic.request(program, wanted[n]):
            lists[n] = line
        elif why := odd(program, wanted[n]):
            lost.append([n, '', 'outside', 'unknown', '', f'not lifted: {why}'])
    walk, broken = os.path.join(os.path.dirname(tool), variadic.TOOL), []
    if lists and os.path.exists(walk):
        job = Outside(a, walk, library(), run_lean)
        lost, broken = lost + job.rows(lists), job.broken
    elif lists:
        print(f'{len(lists)} functions with a list of arguments: {variadic.TOOL} is not built, no rows for them', file=sys.stderr)
    if not lines:
        return lost, broken
    if not os.path.exists(tool):
        print(f'{len(lines)} functions with a pointer or an unknown callee: a64outside is not built, no rows for them', file=sys.stderr)
        return lost, broken
    job = Outside(a, tool, library(), run_lean)
    rows = job.rows(lines)
    if again := {n: whole(wanted[n], lines_of(program, wanted[n])) for n in sorted({t[0] for t in rows if t[3] == 'unknown' and halve(program, wanted[t[0]], t[5])})}:
        rows = [t for t in rows if t[0] not in again] + job.rows(again)
    return lost + rows, broken + job.broken
