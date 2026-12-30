import types
from collections import namedtuple

import source
from source import CLOSES, KEYWORDS, OPENS, choice, close

Fn = namedtuple('Fn', 'name params lo hi')
NEW = {'malloc', 'calloc'}
ENDS = {',', ';', ')', '}', ']', ':'}
FRESH = {'', ';', '{', '}', '(', ')', '=', '&&', '||', '?', ':', '!', 'return', 'else', 'do'}


def functions(text):
    out = []
    for n in sorted(text.heads):
        a, b = text.parts[n]
        toks = text.toks[a:b]
        at = next((k for k, t in enumerate(toks) if t[1] == '(' and k and toks[k - 1][0] == 'name' and toks[k - 1][1] not in KEYWORDS and source.close(toks, k) == len(toks) - 1), None)
        last = close(text.toks, b) if b < len(text.toks) else None
        if at is None or last is None:
            continue
        names = []
        for p in source.parts(toks[at + 1:-1]):
            p = p[:next((k for k, t in enumerate(p) if t[1] == '['), len(p))]
            plain = p and p[-1][0] == 'name' and not any(t[1] in OPENS for t in p)
            names.append(p[-1][1] if plain and len(p) > 1 else None)
        out.append(Fn(toks[at - 1][1], names, b, last))
    return out


def statement(toks, k):
    deep = 0
    for j in range(k - 1, -1, -1):
        s = toks[j][1] if toks[j][0] == 'op' else ''
        if s in (';', '{', '}') or s == '(' and deep == 0:
            return j + 1
        deep += (s in CLOSES and s != '') - (s in OPENS and s != '')
    return 0


def sets(toks, k, kinds):
    j = k - 1
    while j >= 0 and toks[j][1] == '*':
        j -= 1
    before = toks[j][1] if j >= 0 else ''
    if j == k - 1:
        return before not in ('.', '->', '++', '--')
    first = toks[statement(toks, k)]
    declares = first[0] == 'name' and (first[1] in kinds or first[1] in KEYWORDS and first[1] not in ('return', 'else', 'do', 'case', 'goto', 'sizeof'))
    if before == ',':
        return declares or None
    if before in ('const', 'volatile', 'restrict', '__restrict', '__restrict__') or toks[j][0] == 'name' and before not in FRESH:
        return declares or None
    return False if before in FRESH else None


def until(toks, k):
    deep = 0
    for j in range(k, len(toks)):
        s = toks[j][1] if toks[j][0] == 'op' else ''
        if deep == 0 and s in ENDS and not (s == ':' and any(t[1] == '?' for t in toks[k:j])):
            return toks[k:j]
        deep += (s in OPENS and s != '') - (s in CLOSES and s != '')
    return toks[k:]


def bare(toks, world):
    while toks and toks[0][1] == '(' and (end := close(toks, 0)) is not None and (end == len(toks) - 1 or source.typed(toks, end, world)):
        toks = toks[1:end] if end == len(toks) - 1 else toks[end + 1:]
    return toks


class Aims:
    def __init__(self, text, world):
        self.text, self.world = text, world
        self.fns, self.points = functions(text), world.points
        self.main = next((f for f in self.fns if world.body == (f.lo, f.hi)), None)
        self.views, self.map, self.toks = {}, {}, {}
        if self.main:
            self.reached = self.below()
        if self.main:
            self.solve()

    def inside(self, n):
        a = self.text.parts[n][0]
        return next((f for f in self.fns if f.lo < a <= f.hi), None)

    def body(self, f):
        if f.lo not in self.toks:
            toks = self.text.expand(self.text.toks[f.lo + 1:f.hi])
            self.toks[f.lo] = None if toks is None or any(t[1] in ('asm', '__asm__', '__asm') for t in toks) else toks
        return self.toks[f.lo]

    def below(self):
        out, todo = [], [self.main]
        while todo:
            f = todo.pop()
            if f in out:
                continue
            out.append(f)
            if self.body(f) is None:
                self.main = None
                return []
            names = {t[1] for t in self.body(f) if t[0] == 'name'}
            todo += [g for g in self.fns if g.name in names]
        return out

    def arrays(self, f):
        own = f == self.main
        rows = {n: [v for v in l if v.own == own and (n not in f.params or v.lent)] for n, l in self.world.arrays.items()}
        return {n: l for n, l in rows.items() if l}

    def solve(self):
        jobs = []
        for f in self.reached:
            toks, arrays = self.body(f), self.arrays(f)
            for p in f.params:
                self.map[f.lo, p] = frozenset() if self.main == f or p in self.points[False] else None
            world = self.view(f)
            for k, t in enumerate(toks):
                before, after = toks[k - 1][1] if k else '', toks[k + 1][1] if k + 1 < len(toks) else ''
                key = f.lo, t[1]
                if t[0] != 'name' or before in ('.', '->') or t[1] in arrays:
                    continue
                if after == '=' and (how := sets(toks, k, self.text.types)) is not False:
                    jobs.append((key, f, bare(until(toks, k + 2), world) if how else None))
                    self.map.setdefault(key, frozenset())
                elif before == '&' and after not in ('[', '->') and not (k > 1 and (toks[k - 2][0] != 'op' and toks[k - 2][1] != 'return' or toks[k - 2][1] in (')', ']'))):
                    self.map[key] = None
                g = next((g for g in self.reached if g.name == t[1]), None)
                if g and g != self.main:
                    end = close(toks, k + 1) if after == '(' else None
                    args = source.parts(toks[k + 2:end]) if end else None
                    for i, p in enumerate(g.params):
                        jobs.append(((g.lo, p), f, bare(args[i], world) if args and i < len(args) else None))
                elif g:
                    self.map.update({(g.lo, p): None for p in g.params})
        more = True
        while more:
            more = False
            for key, f, toks in jobs:
                old, new = self.map.get(key), self.of(toks, f) if toks else None
                new = None if old is None or new is None else old | new
                if new != old:
                    self.map[key], more = new, True

    def of(self, toks, f):
        toks = bare(toks, self.view(f))
        if any(t[1] == '?' for t in toks):
            two = choice(toks)
            if two is None:
                return None
            a, b = (self.of(x, f) if x else None for x in two)
            return None if a is None or b is None else a | b
        if len(toks) == 1 and toks[0][1] in ('0', 'NULL'):
            return frozenset()
        if len(toks) > 1 and toks[0][1] in NEW and toks[1][1] == '(' and close(toks, 1) == len(toks) - 1:
            return frozenset()
        taken = bool(toks) and toks[0][1] == '&'
        toks = toks[taken:]
        if not toks or toks[0][0] != 'name' or any(t[1] == ',' for t in toks):
            return None
        name, j = toks[0][1], 1
        arrays, kinds = self.arrays(f), [v.type for v in self.arrays(f).get(name, [])] or [('array', 0, ('scalar', 0))]
        while taken and j < len(toks) and toks[j][1] in ('[', '.'):
            if toks[j][1] == '[' and all(k and k[0] == 'array' for k in kinds):
                kinds, j = [k[2] for k in kinds], (close(toks, j) or len(toks)) + 1
            elif toks[j][1] == '.' and j + 1 < len(toks) and all(k and k[0] == 'struct' and toks[j + 1][1] in k[2] for k in kinds):
                kinds, j = [k[2][toks[j + 1][1]][1] for k in kinds], j + 2
            else:
                return None
        if taken and j < len(toks) or taken and j == 1 and name not in arrays or j < len(toks) and toks[j][1] not in ('+', '-', '++', '--'):
            return None
        if name in self.view(f).mixed:
            return None
        if name in arrays:
            return frozenset([name]) if taken or all(v.type and v.type[0] == 'array' for v in arrays[name]) else None
        return self.map.get((f.lo, name)) if name in self.points[f == self.main] else None

    def view(self, f):
        if f is None:
            return self.world
        if f.lo not in self.views:
            w, arrays = self.world, self.arrays(f)
            self.views[f.lo] = types.SimpleNamespace(vars=w.vars, arrays=arrays, fixed=w.fixed, made=w.made, values=w.values, known=w.known, own={n: l for n, m in w.own.items() if (l := [v for v in m if v.own == (f == self.main)])}, grains=w.grains, still=w.still, sizes=w.sizes, outer={}, mixed=arrays.keys() & w.plain[f == self.main])
        return self.views[f.lo]

    def of_part(self, n):
        f = self.inside(n) if self.main else None
        if f is None or f not in self.reached:
            return self.world
        view = self.view(f)
        view.outer = {name: aims for (lo, name), aims in self.map.items() if lo == f.lo and aims is not None and name in self.points[f == self.main]}
        return view
