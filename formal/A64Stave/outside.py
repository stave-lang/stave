import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

import objects, safety

SIZE = {'bool': 1, 'u8': 1, 'i8': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'f32': 4, 'u64': 8, 'i64': 8, 'f64': 8}
ONCE = ', once Lean accepts the theorem'
OPEN = {'open': 'proved', 'part': 'unknown'}


def _ptr_spec(t):
    if not isinstance(t, dict) or 'ptr' not in t:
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
    if not isinstance(t, dict) or 'ptr' not in t:
        return None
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


def request(program, d):
    _, args, ret = program.said.get(objects.place(d), (d, None, None))
    if args is None:
        return None
    args = [argument(t) for t in args]
    ret = objects.KIND[ret] if objects.lifted(ret) else 'x' if ret == 'void' or isinstance(ret, dict) and 'ptr' in ret else None
    if ret is None or None in args:
        return None
    words, calls = slots(program, d)
    return ' '.join(['fn', safety.old_name(program.key(d)), ret, str(len(args)), *args, str(len(calls)), *('!' + (program.key(c) if c.path else c.name) for c in calls), *words])


class Outside:
    def __init__(self, a, tool, library, run_lean):
        self.a, self.tool, self.library, self.run_lean = a, tool, library, run_lean
        self.work = os.path.join(a.out, a.name + '.outside')
        os.makedirs(self.work, exist_ok=True)
        self.found, self.broken = safety.Store(os.path.join(self.work, 'done')), []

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
        for end in ('.lean', '.more', '_more.lean'):
            if os.path.exists(os.path.join(self.work, old + end)):
                os.remove(os.path.join(self.work, old + end))
        folder = os.path.join(self.work, old + '.d')
        os.makedirs(folder, exist_ok=True)
        try:
            r = subprocess.run([self.tool, folder], input=line + '\n', capture_output=True, text=True, timeout=self.a.block_limit)
        except subprocess.TimeoutExpired:
            return [[n, '', 'outside', 'unknown', '', f'no answer in {self.a.block_limit} s']], True, []
        if r.returncode or not r.stdout.startswith(old + '\t'):
            why = f'a64outside stopped with exit {r.returncode}: {((r.stderr or r.stdout).strip().splitlines() or [""])[-1]}'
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
                t[3], t[5] = OPEN[t[3]], t[5].replace(ONCE, '')
            elif why and self.a.no_lean and t[3] in OPEN:
                t[3], t[5] = 'unknown', why
            elif why and not self.a.no_lean:
                t[3], t[5] = 'unknown', f'Lean: {why}' + (f'; {t[5]}' if t[3] == 'input' else '')
        return rows, late, bad

    def check(self, folder, old, theorem):
        why, late = 'no theorem', False
        for end, name in (('.lean', '.lean'), ('.more', '_more.lean')):
            path = os.path.join(folder, old + end)
            if not os.path.exists(path):
                continue
            to = os.path.join(self.work, old + name)
            os.replace(path, to)
            good, errors, code = self.run_lean(self.a, to)
            if theorem in good and not errors and code == 0:
                return '', False
            late |= code is None
            why = f'no answer in {self.a.lean_limit} s' if code is None else next(iter(errors.values()), f'stopped with exit {code}' if code else 'no theorem')
        return why, late


def run(a, program, wanted, refused, tool, library, run_lean):
    lines = {}
    for n in refused:
        if wanted.get(n) is not None and (line := request(program, wanted[n])):
            lines[n] = line
    if not lines:
        return [], []
    if not os.path.exists(tool):
        print(f'{len(lines)} functions with a pointer or an unknown callee: a64outside is not built, no rows for them', file=sys.stderr)
        return [], []
    job = Outside(a, tool, library(), run_lean)
    return job.rows(lines), job.broken
