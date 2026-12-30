import bisect, hashlib, os, re

TOKEN = re.compile(r'''(?P<skip>\s+|//[^\n]*|/\*.*?\*/|\\\n)|(?P<text>"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*')|(?P<name>[A-Za-z_]\w*)|(?P<num>\.?\d(?:[eEpP][+-]|[\w.])*)|(?P<op><<=|>>=|\.\.\.|->|\+\+|--|<=|>=|==|!=|&&|\|\||<<|>>|[-+*/%&|^]=|\#\#|.)''', re.S)
DIRECTIVE = re.compile(r'^[ \t]*#(?:[^\n\\]|\\.|\\\n)*', re.M)
CXX = re.compile(r'[ \t]*#[ \t]*(?:ifdef[ \t]+__cplusplus|if[ \t]+defined[ \t]*(?:[ \t]__cplusplus|\([ \t]*__cplusplus[ \t]*\)))[ \t]*')
ENDIF = re.compile(r'[ \t]*#[ \t]*endif[ \t]*')
DEFINE = re.compile(r'\s*#\s*define\s+([A-Za-z_]\w*)(\([^)]*\))?(.*)', re.S)
KEYWORDS = set('auto break case char const continue default do double else enum extern float for goto if inline int long register restrict return short signed static struct switch typedef union '
               'unsigned void volatile while _Alignas _Alignof _Atomic _Bool _Noreturn _Static_assert __inline __inline__ __restrict __restrict__ __volatile__ __const __signed__ '
               'bool true false NULL size_t ssize_t ptrdiff_t intptr_t uintptr_t int8_t int16_t int32_t int64_t uint8_t uint16_t uint32_t uint64_t __int128'.split())
PLAIN = set('break case continue default do else for goto if return sizeof switch while true false NULL'.split())
INLINE = re.compile(r'__builtin_|__atomic_|__sync_|_?_?(?:mem|str|stp|wmem|wcs|b(?:copy|zero|cmp))')
COPIES = {p + n for p in ('', '__builtin_') for n in ('memcpy', 'memmove', 'memset')}
ATOMIC = re.compile(r'__atomic_(?:(load|store|exchange|compare_exchange)(_n)?|fetch_(?:add|sub|and|or|xor|nand)|(?:add|sub|and|or|xor|nand)_fetch)')
AIMED = {'load': 2, 'store': 2, 'exchange': 3, 'compare_exchange': 3, 'compare_exchange_n': 2}
SCALAR = re.compile(r'__builtin_(?:(?:ctz|clz|clrsb|popcount|parity|ffs)(?:l|ll)?|bswap(?:16|32|64))')
NUMBER = re.compile(r'(0[xX][0-9a-fA-F]+|0[bB][01]+|\d+)[uUlL]*')
LEVELS = ('|',), ('^',), ('&',), ('<<', '>>'), ('+', '-'), ('*', '/', '%')
TOP = (1 << 31) - 1
SAMPLES = sorted({*range(33), *((1 << k) - e for k in range(5, 32) for e in (0, 1) if (1 << k) - e <= TOP)})
REMARK = re.compile(r"""("(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*')|//(?:\\\n|[^\n])*|/\*.*?\*/""", re.S)
BENT = re.compile(r'(\\?)[ \t\r\f\v]*\r?\n')
ODD = re.compile(r'[\w/*+\-<>=&|:%#.!^]\\\n[\w/*+\-<>=&|:%#.]|\r|\?\?[=(/)\'<!>-]|\bpop_macro\b')
PAIR = re.compile(r'''("(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*')|(?P<bad>[<%:](?:%:%:|<:|:>|<%|%>|%:))|%:%:|<:|:>|<%|%>|%:''')
SIGNS = {'%:%:': '##  ', '<:': '[ ', ':>': '] ', '<%': '{ ', '%>': '} ', '%:': '# '}
ORDERS = {'__ATOMIC_' + n for n in ('RELAXED', 'CONSUME', 'ACQUIRE', 'RELEASE', 'ACQ_REL', 'SEQ_CST')}
TUNED = re.compile(r'\b(?:__)?optimize(?:__)?\b|#\s*pragma\s+GCC\s+\w+_options')
OPENS, CLOSES = '([{', ')]}'
DEEP = 8


def scan(text, line=1, col=1):
    out = []
    for m in TOKEN.finditer(text):
        s = m[0]
        if m.lastgroup != 'skip':
            out.append((m.lastgroup, s, line, col))
        n = s.count('\n')
        line, col = line + n, len(s) - s.rfind('\n') if n else col + len(s)
    return out


def close(toks, at):
    deep = 0
    for k in range(at, len(toks)):
        if toks[k][0] == 'op':
            deep += (toks[k][1] in OPENS) - (toks[k][1] in CLOSES)
            if deep == 0:
                return k
    return None


def linkage(plain):
    rows, out = list(DIRECTIVE.finditer(plain)), []
    for p, q in zip(rows, rows[1:]):
        if CXX.fullmatch(p[0]) and ENDIF.fullmatch(q[0]):
            words = [t[1] for t in scan(plain[p.end():q.start()])]
            out += [(p.end(), q.start(), '}{'[len(words) > 1])] if words in (['extern', '"C"', '{'], ['}']) else []
    named = any(re.match(r'\s*#\s*(?:define|undef)\s+__cplusplus\b', m[0]) for m in rows)
    return [] if named or ''.join(x[2] for x in out) != '{}' * (len(out) // 2) else out


class Source:
    def __init__(self, text, c=False):
        text = BENT.sub(r'\1\n', text)
        self.macros, self.types, self.values, self.sizes, self.flags, self.tops = {}, set(), {}, {}, set(), set()
        self.since, self.vague = {}, set()
        self.torn, self.cuts, ways, deep = bool(ODD.search(text) or not c and re.search(r'<:|:>|<%|%>|%:', text)), [], [], 0

        def remark(m):
            if m[1]:
                return m[0]
            self.torn = self.torn or '\n' in m[0] and text[text.rfind('\n', 0, m.start()) + 1:m.start()].lstrip().startswith(('#', '%:'))
            return re.sub(r'[^\n]', ' ', m[0])

        def directive(m):
            nonlocal deep
            line, word = plain.count('\n', 0, m.start()) + 1, re.match(r'\s*#\s*(\w*)\s*(\w*)', m[0])
            self.cuts.append(line)
            if word[1] in ('if', 'ifdef', 'ifndef', 'elif', 'elifdef', 'elifndef', 'else', 'endif'):
                deep += (word[1] in ('if', 'ifdef', 'ifndef')) - (word[1] == 'endif')
                ways.append((line, deep > 0))
            elif word[1] == 'line' or word[1].isdigit():
                self.torn = True
            elif word[1] == 'undef':
                self.vague.add(word[2])
            elif d := DEFINE.match(m[0]):
                self.vague |= {d[1]} if d[1] in self.macros or deep else set()
                self.macros[d[1]] = [p.strip() for p in d[2][1:-1].split(',')] if d[2] else None, [*self.macros.get(d[1], (None, []))[1], *(t[:2] for t in scan(d[3]))]
                self.since[d[1]] = line
            return re.sub(r'[^\n]', ' ', m[0])
        plain = PAIR.sub(self.sign, REMARK.sub(remark, text))
        links = linkage(plain) if c else []
        for a, b, _ in links:
            plain = plain[:a] + re.sub(r'[^\n]', ' ', plain[a:b]) + plain[b:]
        self.tuned = bool(TUNED.search(plain))
        self.toks = scan(DIRECTIVE.sub(directive, plain))
        self.torn = self.torn or deep != 0 or self.uneven(ways) or self.pierced() or self.inner([plain.count('\n', 0, a) + 1 for a, _, _ in links])
        self.below = [(lo, hi) for (lo, inside), (hi, _) in zip(ways, ways[1:]) if inside]
        self.parts, self.part, self.heads, self.tails = [], [], set(), set()
        self.split()
        self.named()
        self.raw, self.only = text, self if c or '__cplusplus' not in text and not self.torn else None

    def sign(self, m):
        self.torn = self.torn or bool(m['bad'])
        return m[0] if m[1] or m['bad'] else SIGNS[m[0]]

    def of_c(self):
        self.only = self.only or Source(self.raw, True)
        return self.only

    def inner(self, lines):
        deep, k = 0, 0
        for kind, s, line, _ in self.toks if lines else ():
            while k < len(lines) and lines[k] < line:
                if deep:
                    return True
                k += 1
            deep += (kind == 'op') * ((s in OPENS) - (s in CLOSES))
            if deep < 0:
                return True
        return deep != 0

    def uneven(self, ways):
        lines = [t[2] for t in self.toks]
        for (lo, inside), (hi, _) in zip(ways, ways[1:]):
            deep = 0
            for t in self.toks[bisect.bisect_right(lines, lo):bisect.bisect_left(lines, hi)] if inside else ():
                deep += (t[0] == 'op') * ((t[1] in OPENS) - (t[1] in CLOSES))
                if deep < 0:
                    return True
            if deep:
                return True
        return False

    def pierced(self):
        deep, k = 0, 0
        for kind, s, line, _ in self.toks if self.cuts else ():
            while k < len(self.cuts) and self.cuts[k] < line:
                if deep > 0:
                    return True
                k += 1
            deep += (kind == 'op') * ((s in ('(', '[')) - (s in (')', ']')))
        return False

    def split(self):
        start, open_ = 0, []
        for k, (kind, s, _, _) in enumerate(self.toks):
            cut = False
            if kind == 'op' and s == '{':
                cut = not self.value_at(k, open_)
                if cut and not open_:
                    self.heads.add(len(self.parts))
                open_.append(cut)
            elif kind == 'op' and s == '}':
                cut = open_.pop() if open_ else True
                if not open_:
                    self.tails.add(k)
            elif kind == 'op' and s == ';':
                cut = True
            if cut:
                self.parts.append((start, k))
                start = k + 1
        self.parts.append((start, len(self.toks)))
        for n, (a, b) in enumerate(self.parts):
            self.part += [n] * (b - a + 1)

    def value_at(self, k, open_):
        if k == 0:
            return False
        kind, s = self.toks[k - 1][:2]
        if open_ and not open_[-1]:
            return True
        if s in ('=', ',', '(', '[', 'return'):
            return True
        if s != ')':
            return False
        deep = 0
        for j in range(k - 1, -1, -1):
            t = self.toks[j]
            if t[0] == 'op':
                deep += (t[1] in CLOSES) - (t[1] in OPENS)
                if deep == 0:
                    before = self.toks[j - 1] if j else ('op', ';')
                    return before[0] == 'op' and before[1] not in ')];}{' or before[1] == 'return'
        return False

    def named(self):
        deep, other = 0, set()
        for k, (a, b) in enumerate(self.parts):
            seg, flat = self.toks[a:b], 0
            for t in seg if deep == 0 else ():
                flat += (t[0] == 'op') * ((t[1] in OPENS) - (t[1] in CLOSES))
                if flat == 0 and t[0] == 'name':
                    self.tops.add(t[1])
            deep += (self.toks[b][1] == '{') - (self.toks[b][1] == '}') if b < len(self.toks) else 0
            if seg and seg[0][1] == 'typedef':
                self.types.update(t[1] for t in seg if t[0] == 'name')
                if len(seg) > 2 and all(t[0] == 'name' for t in seg) and (size := basic([t[1] for t in seg[1:-1]])):
                    twice = self.sizes.get(seg[-1][1], size) != size or seg[-1][1] in other or any(lo < seg[0][2] < hi for lo, hi in self.below)
                    self.sizes[seg[-1][1]] = 0 if twice else size
                    self.flags |= {seg[-1][1]} if twice or {t[1] for t in seg} & {'_Bool', 'bool'} else set()
                else:
                    flat = 0
                    for t, r in zip(seg, [*seg[1:], ('op', ';')]):
                        flat += (t[0] == 'op') * ((t[1] in OPENS) - (t[1] in CLOSES))
                        other |= {t[1]} if flat == 0 and t[0] == 'name' and r[0] == 'op' and r[1] != '*' else set()
                    self.flags |= other & self.sizes.keys()
                    self.sizes.update(dict.fromkeys(other & self.sizes.keys(), 0))
            if seg and any(t[1] in ('struct', 'union', 'enum') for t in seg):
                self.types.update(t[1] for p, t in zip(seg, seg[1:]) if p[1] in ('struct', 'union', 'enum') and t[0] == 'name')
            if a and self.toks[a - 1][1] == '{' and any(t[1] == 'enum' for t in self.toks[max(0, a - 3):a]):
                self.types.update(t[1] for t in seg if t[0] == 'name')
            if a and self.toks[a - 1][1] == '}':
                self.types.update(t[1] for t in seg if t[0] == 'name' and len(seg) == 1)

    def kinds(self, name):
        out, deep = [], 0
        for n, (a, b) in enumerate(self.parts):
            seg, flat, at = self.toks[a:b], 0, []
            for j, t in enumerate(seg if deep == 0 else ()):
                flat += (t[0] == 'op') * ((t[1] in OPENS) - (t[1] in CLOSES))
                at += [j] if flat == 0 and t[:2] == ('name', name) else []
            deep += (self.toks[b][1] == '{') - (self.toks[b][1] == '}') if b < len(self.toks) else 0
            if at:
                out.append(self.kind(seg, at[0]) if len(at) == 1 and n not in self.heads else None)
        return out

    def kind(self, seg, at):
        says = [t[1] for t in seg[:at] if t[1] not in ('static', 'extern', 'const', 'volatile', '_Atomic')]
        if any(n in self.macros or n in self.vague for n in [seg[at][1], *says]):
            return None
        size, j = self.sizes.get(says[0]) if len(says) == 1 and says[0] in self.sizes else basic(says) if says and set(says) <= KEYWORDS - PLAIN else None, at + 1
        kind = ('scalar', size) if size else None
        while kind and j < len(seg) and seg[j][1] == '[':
            kind, j = ('array', 0, kind), (close(seg, j) or len(seg)) + 1
        return kind if j == len(seg) or seg[j][1] == '=' else None

    def around(self, line, col):
        toks = self.toks
        if self.torn:
            return None
        if not toks:
            return []
        if col > 0:
            at = next((k for k in range(len(toks) - 1, -1, -1) if (toks[k][2], toks[k][3]) <= (line, col)), None)
            if at is None or toks[at][2] != line and toks[at][0] != 'text' or toks[at][3] + len(toks[at][1]) <= col and toks[at][2] == line:
                return None
            n = self.part[at]
            hit = [n, n + 1] if at == self.parts[n][1] and at not in self.tails else [n]
        else:
            hit = [n for n, (a, b) in enumerate(self.parts) if a < len(toks) and toks[a][2] <= line <= toks[min(b, len(toks) - 1)][2]]
        return [(n, [] if n in self.heads else self.toks[self.parts[n][0]:self.parts[n][1]]) for n in hit if n < len(self.parts)]

    def body(self, name, line):
        toks = self.toks
        for k, t in enumerate(toks if not self.torn else ()):
            if t[:3] == ('name', name, line) and k + 1 < len(toks) and toks[k + 1][1] == '(' and (end := close(toks, k + 1)) and end + 1 < len(toks) and toks[end + 1][1] == '{' and (last := close(toks, end + 1)):
                return end + 1, last
        return None

    def fits(self, said):
        have = {(t[1], t[2]) for t in self.toks if t[0] == 'name'}
        return all(x in have for x in said)

    def right(self, line, col):
        toks, at = self.toks, next((k for k, t in enumerate(self.toks) if t[1] == '=' and t[2:] == (line, col)), None) if col else None
        if at is None:
            return None
        lo, hi = self.parts[self.part[at]]
        left = next((k for k in range(at - 1, lo - 1, -1) if toks[k][1] == '['), None)
        if left is None or left == lo or toks[left - 1][0] != 'name' or close(toks, left) != at - 1 or toks[left - 2][1] in ('.', '->', ']') or not all(t[0] in ('name', 'num') or t[1] in ('+', '-', '++', '--') for t in toks[left + 1:at - 1]):
            return None
        return toks[at + 1:hi]

    def named_at(self, line, col, store, world):
        at = next((k for k, t in enumerate(self.toks) if t[2:] == (line, col)), None) if col else None
        if at is None or self.toks[at][1] in self.macros:
            return None
        toks, s, low = self.toks, self.toks[at][1], self.parts[self.part[at]][0]

        def base(k):
            while k > low and toks[k][1] == ']':
                deep = 0
                while k >= low:
                    deep += (toks[k][1] == ']') - (toks[k][1] == '[')
                    k -= 1
                    if deep == 0:
                        break
            k -= k > low and toks[k][1] in ('++', '--')
            before = [t[1] for t in toks[max(low, k - 2):k]]
            if k < low or toks[k][0] != 'name' or toks[k][1] in world.mixed or before[-1:] in (['.'], ['->'], ['&']):
                return None
            if toks[k][1] in world.arrays:
                return toks[k][1] if before[-1:] != ['*'] else None
            aims, after = world.outer.get(toks[k][1], ()), toks[k + 1][1] if k + 1 < len(toks) else ''
            reads = after == '[' or before[-1:] == ['*'] or before in (['*', '++'], ['*', '--'])
            return min(aims) if len(aims) == 1 and reads and before[:1] != ['&'] else None
        if toks[at][0] == 'name':
            return base(at)
        if s == '[' or store and s == '=' and at > low:
            return base(at - 1)
        return None

    def expand(self, seg, deep=0):
        if deep > DEEP:
            return None
        out, k = [], 0
        while k < len(seg):
            t = seg[k]
            row = self.macros.get(t[1]) if t[0] == 'name' else None
            if t[0] == 'name' and t[1] in self.vague:
                return None
            if row is None or row[0] is not None and not (k + 1 < len(seg) and seg[k + 1][1] == '('):
                out.append(t)
                k += 1
                continue
            params, body = row
            if t[2] <= self.since[t[1]] or any(b[1] in ('#', '##') for b in body):
                return None
            body, k = [(*b, *t[2:]) for b in body], k + 1
            if params is not None:
                end = close(seg, k)
                if end is None:
                    return None
                args, deep_, last = [], 0, k + 1
                for j in range(k + 1, end + 1):
                    s = seg[j][1] if seg[j][0] == 'op' else ''
                    if deep_ == 0 and (s == ',' or j == end):
                        args.append(seg[last:j])
                        last = j + 1
                    deep_ += (s in OPENS and s != '') - (s in CLOSES and s != '')
                if len(args) != len(params) or '...' in params:
                    return None
                table = dict(zip(params, args))
                body, k = [x for b in body for x in (table[b[1]] if b[0] == 'name' and b[1] in table else [b])], end + 1
            if any(b[1] == t[1] for b in body):
                return None
            got = self.expand(body, deep + 1)
            if got is None:
                return None
            out += got
        return out


def load(path, digest, beside=None):
    try:
        if os.path.getsize(path) > 1 << 22:
            return None
        with open(path, 'rb') as f:
            data = f.read()
        same = hashlib.md5(data).digest() == digest if digest else beside is None or os.path.getmtime(path) <= os.path.getmtime(beside)
        return Source(data.removeprefix(b'\xef\xbb\xbf').decode('latin-1')) if same else None
    except OSError:
        return None


class Said:
    def __init__(self):
        self.names, self.bad, self.wild, self.through, self.loose, self.past = set(), [], '', False, set(), []
        self.asked, self.open, self.exact, self.marks, self.hits, self.every = {}, set(), [], set(), [], []

    def stop(self, why):
        self.wild = self.wild or why


def literal(s):
    if not (m := NUMBER.fullmatch(s)):
        return None
    v = m[1]
    try:
        return int(v, 8) if len(v) > 1 and v[0] == '0' and v.isdigit() else int(v, 0)
    except ValueError:
        return None


class Unread(Exception):
    pass


class Term:
    def __init__(self, toks, world):
        self.toks, self.world, self.at, self.atoms, self.loads = toks, world, 0, {}, {}
        self.tree = self.level(0)
        if self.at != len(toks):
            raise Unread

    def peek(self):
        return self.toks[self.at][1] if self.at < len(self.toks) and self.toks[self.at][0] == 'op' else ''

    def level(self, n):
        if n == len(LEVELS):
            return self.unary()
        left = self.level(n + 1)
        while self.peek() in LEVELS[n]:
            op, self.at = self.peek(), self.at + 1
            left = op, left, self.level(n + 1)
        return left

    def unary(self):
        if self.at >= len(self.toks):
            raise Unread
        toks, (kind, s, *_) = self.toks, self.toks[self.at]
        if kind == 'num' or kind == 'text' and s[0] == "'" and len(s) == 3 and s.isascii():
            v, self.at = literal(s) if kind == 'num' else ord(s[1]), self.at + 1
            if v is None or v > TOP:
                raise Unread
            return 'num', v
        if kind == 'op' and s in ('-', '~'):
            self.at += 1
            return s, self.unary()
        if kind == 'op' and s in ('*', '++', '--'):
            return self.aimed(self.at)
        if s == '(':
            end = close(toks, self.at)
            if end is None:
                raise Unread
            if (most := self.cast(toks[self.at + 1:end])) and end + 1 < len(toks) and typed(toks, end, self.world):
                self.at = end + 1
                return 'cast', most, self.unary()
            self.at += 1
            v = self.level(0)
            if self.at != end or end + 1 < len(toks) and toks[end + 1][1] in ('[', '.', '->', '(', '++', '--'):
                raise Unread
            self.at = end + 1
            return v
        if kind != 'name':
            raise Unread
        if s in self.world.values and s not in self.world.vars:
            self.at += 1
            if not 0 <= self.world.values[s] <= TOP:
                raise Unread
            return 'num', self.world.values[s]
        return self.called() if s not in self.world.vars else self.path(self.at)

    def cast(self, toks):
        names, sizes = [t[1] for t in toks], getattr(self.world, 'sizes', {})
        if not names or any(t[0] != 'name' for t in toks) or set(names) & {'float', 'double', 'void', '_Complex', 'struct', 'union', *self.world.values}:
            return 0
        if set(names) <= KEYWORDS:
            size = basic(['long'] if names[-1] in ('size_t', 'ssize_t', 'ptrdiff_t', 'intptr_t', 'uintptr_t') else names)
            return 0 if size is None else 1 if set(names) & {'_Bool', 'bool'} else min(TOP, (1 << 8 * size - 1) - 1)
        return 0 if len(names) > 1 or names[0] not in sizes and names[0] not in self.world.known else min(TOP, (1 << 8 * sizes[names[0]] - 1) - 1) if names[0] in sizes else 1

    def aimed(self, start):
        while self.peek() in ('*', '++', '--'):
            self.at += 1
        if self.peek() == '(' and (end := close(self.toks, self.at)):
            self.at = end + 1
            return self.atom(start, 1, self.loose(self.toks[start:end]))
        if self.at < len(self.toks) and self.toks[self.at][0] == 'name' and self.toks[self.at][1] in self.world.vars:
            star = any(t[1] == '*' for t in self.toks[start:self.at])
            return self.path(self.at, self.at if not star else start)
        raise Unread

    def loose(self, toks):
        return any(t[0] == 'name' and t[1] in self.world.vars and t[1] not in self.world.fixed and t[1] not in self.world.arrays and not (p and p[1] in ('.', '->')) for p, t in zip([None, *toks], toks))

    def called(self):
        toks, start = self.toks, self.at
        s, end = toks[start][1], close(toks, start + 1) if start + 1 < len(toks) and toks[start + 1][1] == '(' else None
        if end is None or s in KEYWORDS:
            raise Unread
        args = toks[start + 2:end]
        if SCALAR.fullmatch(s) and (len(args) != 1 or not self.loose(args)) or not SCALAR.fullmatch(s) and INLINE.match(s) or not self.loose(args):
            raise Unread
        self.at = end + 1
        self.after()
        return self.atom(start, 1, True)

    def after(self):
        out = []
        while (s := self.peek()) in ('[', '.', '->', '++', '--') and s:
            end = close(self.toks, self.at) if s == '[' else self.at + (s in ('.', '->'))
            if end is None or end >= len(self.toks):
                raise Unread
            if s not in ('++', '--'):
                out.append((s, self.toks[self.at + 1:end] if s == '[' else self.toks[end][1]))
            self.at = end + 1
        return out

    def path(self, at, start=None):
        name, world, start = self.toks[at][1], self.world, at if start is None else start
        self.at = at + 1
        steps, kind = self.after(), getattr(world, 'grains', {}).get(name)
        free = any(self.loose(x) for s, x in steps if s == '[')
        if not steps and start == at:
            far = at > 1 and self.toks[at - 1][1] == '-' and self.toks[at - 2][1] in world.vars and self.toks[at - 2][1] not in world.arrays
            if name in world.fixed or name in world.arrays and not far:
                raise Unread
            return self.atom(start, kind if isinstance(kind, int) else TOP if kind and kind[0] == 'to' else 1, True, name)
        firm = name in world.fixed or name in world.arrays and not (kind and kind[0] == 'to' and not kind[2])
        for s, x in steps:
            kind = kind[1] if s == '[' and kind and kind[0] == 'to' else kind[1].get(x) if s == '.' and kind and kind[0] == 'in' else kind[1][1].get(x) if s == '->' and kind and kind[0] == 'to' and kind[1] and kind[1][0] == 'in' else None
            kind = (kind,) if isinstance(kind, int) else kind
        for t in self.toks[start:at]:
            kind = kind[1] if t[1] == '*' and kind and kind[0] == 'to' else None
            kind = (kind,) if isinstance(kind, int) else kind
        return self.atom(start, kind[0] if kind and isinstance(kind[0], int) else 1, free or not firm)

    def atom(self, start, most, free, name=None):
        toks = self.toks[start:self.at]
        key = name or ' '.join(t[1] for t in toks)
        names = frozenset(t[1] for t in toks if t[0] == 'name')
        frame, plain = ' '.join('#' if t[0] == 'num' else t[1] for t in toks), all(p[1] == '[' and q[1] == ']' for p, t, q in zip(toks, toks[1:], toks[2:]) if t[0] == 'num')
        if not free or name is None and any(k != key and n == names and not (plain and even and form == frame) for k, (n, form, even) in self.loads.items()):
            raise Unread
        if name is None:
            self.loads[key] = names, frame, plain
        self.atoms[key] = most
        return 'atom', key


def worth(tree, env):
    op = tree[0]
    if op == 'num':
        return tree[1]
    if op == 'atom':
        return env[tree[1]]
    if op == 'cast':
        v = worth(tree[2], env)
        if v > tree[1]:
            raise Unread
        return v
    if len(tree) == 2:
        raise Unread
    turned = [x[0] == '~' for x in tree[1:]]
    if op == '&' and any(turned) and not all(turned):
        a, b = tree[1:] if turned[1] else tree[:0:-1]
        return worth(a, env) & ~worth(b[1], env)
    a, b = worth(tree[1], env), worth(tree[2], env)
    if op in ('/', '%') and b == 0 or op in ('<<', '>>') and b > 31:
        raise Unread
    v = {'+': a + b, '-': a - b, '*': a * b, '&': a & b, '|': a | b, '^': a ^ b}[op] if op in '+-*&|^' else a // b if op == '/' else a % b if op == '%' else a << b if op == '<<' else a >> b
    if not 0 <= v <= TOP:
        raise Unread
    return v


def apart(tree):
    op = tree[0]
    if op in ('num', 'atom'):
        return tree[1] if op == 'num' else 0
    if op == 'cast':
        return apart(tree[2])
    if len(tree) == 2:
        return -apart(tree[1]) if op == '-' else ~apart(tree[1])
    a, b = apart(tree[1]), apart(tree[2])
    if op in ('/', '%'):
        return 0 if b == 0 else a // b if op == '/' else a % b
    if op in ('<<', '>>'):
        return 0 if not 0 <= b < 32 else a << b if op == '<<' else a >> b
    return {'+': a + b, '-': a - b, '*': a * b, '&': a & b, '|': a | b, '^': a ^ b}[op]


def number(toks, world):
    if len(toks) == 2 and toks[0][1] == '-' and toks[1][0] == 'num' and toks[1][1][-1] not in 'uU':
        toks, sign = toks[1:], -1
    else:
        sign = 1
    if len(toks) > 200:
        return None
    try:
        t = Term(toks, world)
        return None if t.atoms else sign * worth(t.tree, {})
    except (Unread, RecursionError):
        return None


def moves(toks, world):
    if len(toks) > 200:
        return None
    try:
        t = Term(toks, world)
    except (Unread, RecursionError):
        return None
    seen = set()
    for base in (0, 1, 2, 3, 7, 64, 127, 1 << 20):
        for name, most in t.atoms.items():
            for v in SAMPLES:
                if v > most:
                    break
                try:
                    seen.add(worth(t.tree, {**{n: min(base, m) for n, m in t.atoms.items()}, name: v}))
                except Unread:
                    continue
                if len(seen) > 1:
                    return apart(t.tree)
    return None


def spread(tree):
    op = tree[0]
    if op == 'num':
        return tree[1], tree[1]
    if op in ('atom', 'cast') or len(tree) == 2:
        return None
    a, b = spread(tree[1]), spread(tree[2])
    if op == '&':
        most = [x[1] for x in (a, b) if x and x[0] >= 0]
        return (0, min(most)) if most else None
    if a is None or b is None or min(*a, *b) < 0 or op not in ('+', '*'):
        return None
    return (a[0] + b[0], a[1] + b[1]) if op == '+' else (a[0] * b[0], a[1] * b[1])


def stays(toks, world, n):
    try:
        two = spread(Term(toks, world).tree) if len(toks) <= 200 else None
    except (Unread, RecursionError):
        return False
    return two is not None and 0 <= two[0] and two[1] < n


def choice(toks):
    deep, ask = 0, None
    for j, t in enumerate(toks):
        s = t[1] if t[0] == 'op' else ''
        deep += (s in OPENS and s != '') - (s in CLOSES and s != '')
        if deep == 0 and s == '?' and ask is None:
            ask, more = j, 0
        elif deep == 0 and s == '?':
            more += 1
        elif deep == 0 and s == ':' and ask is not None:
            if more == 0:
                return toks[ask + 1:j], toks[j + 1:]
            more -= 1
    return None


def index(toks, world):
    v = number(toks, world)
    if v is not None:
        return v
    if getattr(world, 'still', True):
        return None if moves(toks, world) is None else 'var'
    if any(t[1] == '?' or t[1] == ',' for t in toks):
        two = choice(toks) if sum(t[1] == '?' for t in toks) == 1 and not any(t[1] == ',' for t in toks) else None
        ways = [index(x, world) for x in two] if two and index(toks[:next(k for k, t in enumerate(toks) if t[1] == '?')], world) == 'var' else []
        return 'var' if ways and all(w in ('var', 0) for w in ways) and 'var' in ways else None
    for a, b, c in zip([None, *toks], toks, [*toks[1:], None]):
        v = literal(b[1]) if b[0] == 'num' else None
        if v == 0 and any(x and x[1] in ('*', '&') for x in (a, c)) or v == 1 and a and a[1] == '%':
            return None
    free = [t[1] for p, t in zip([None, *toks], toks) if t[0] == 'name' and not (p and p[1] in ('.', '->')) and t[1] in world.vars and t[1] not in world.fixed]
    return 'var' if len(free) == 1 or free and len(set(free)) == len(free) else None


def settles(toks, world, source):
    kinds = [('to', a) if (a := getattr(r, 'aim', None)) else r.type for r in owned(world).get(toks[0][1], [])] if toks[0][1] in world.vars else source.kinds(toks[0][1])
    out = set()
    for kind in kinds:
        j = 1
        while kind and j < len(toks):
            s, to = toks[j][1], kind[0] == 'to'
            if s == '[' and kind[0] in ('array', 'to') and (end := close(toks, j)):
                kind, j = kind[1 if to else 2], end + 1
            elif s in ('.', '->') and j + 1 < len(toks) and to == (s == '->') and (kind := kind[1] if to else kind)[0] == 'struct' and toks[j + 1][1] in kind[2]:
                kind, j = kind[2][toks[j + 1][1]][1], j + 2
            else:
                kind = None
        out.add(None if not kind or kind[0] == 'array' else 8 if kind[0] == 'to' else width(kind))
    return out.pop() if len(out) == 1 else None


def atomics(toks, world, source):
    k = 0
    while k < len(toks):
        m, end = toks[k][0] == 'name' and ATOMIC.fullmatch(toks[k][1]), close(toks, k + 1) if k + 1 < len(toks) and toks[k + 1][1] == '(' else None
        if m and end and toks[k][1] not in world.vars and not (k and toks[k - 1][1] in ('.', '->')):
            args, sizes = parts(toks[k + 2:end]), []
            for j, a in enumerate(args[:AIMED.get((m[1] or '') + (m[2] or ''), 1)]):
                held = len(a) > 1 and a[0][1] == '&' and a[1][0] == 'name'
                star = len(a) == 1 and a[0][0] == 'name' and a[0][1] in world.vars
                name = a[held][1] if held or star else None
                sizes.append(settles(a[1:] if held else [a[0], ('op', '['), ('num', '0'), ('op', ']')], world, source) if name and name not in world.arrays and not world.outer.get(name) else None)
                args[j] = a[1:] if held else [('op', '*', *t[2:]) for t in a[:1]] + a
            if None not in sizes and all(n >= sizes[0] for n in sizes):
                inner = [t for a in args for t in [*a, ('op', ',', *toks[end][2:])]][:-1]
                toks = [*toks[:k], toks[k + 1], *inner, *toks[end:]]
        k += 1
    return toks


def changed(toks):
    for k, (_, s, *_) in enumerate(toks):
        before, after = toks[k - 1][:2] if k else ('', ''), toks[k + 1][:2] if k + 1 < len(toks) else ('', '')
        if s in ('++', '--') and not (before[0] == 'name' and before[1] not in PLAIN or before[1] in (')', ']')):
            j = k + 1 + (after[1] == '*')
            name = j < len(toks) and toks[j][0] == 'name' and toks[j][1]
            then = toks[j + 1][1] if j + 1 < len(toks) else ''
            if not name or then in ('.', '->', '(') or after[1] == '*' and then == '[':
                yield None
            elif after[1] == '*' or then == '[':
                yield name
        elif s in ('++', '--') or len(s) > 1 and s[-1] == '=' and s not in ('==', '!=', '<=', '>='):
            j = k - 1
            while j >= 0 and toks[j][1] == ']':
                j = opener(toks, j) - 1
            name = j >= 0 and toks[j][0] == 'name' and toks[j][1]
            first = toks[j - 1][1] if j > 0 else ''
            if not name or first in ('.', '->') or first == '*' and j < k - 1:
                yield None
            elif j < k - 1 or first == '*' and s not in ('++', '--'):
                yield name


def read(source, segs, world, calls):
    out = Said()
    view = world if callable(world) else lambda n: world
    for n, seg in segs:
        if seg and any(seg[0][2] < line <= seg[-1][2] for line in source.cuts):
            out.stop('a directive inside the statement')
            continue
        if seg and seg[0][1] in PAST[:1] + PAST[3:]:
            out.stop('a part of a value without a name')
            continue
        plain = source.expand(seg)
        if plain is None:
            out.stop('a macro that is not read')
            continue
        plain, seen = strip(atomics(plain, view(n), source), out, view(n), source), len(out.every)
        walk(plain, view(n), out, source)
        for name in changed(plain):
            here = view(n)
            aims = [frozenset([name]) if name in here.arrays else here.outer.get(name)] if name else set(out.every[seen:])
            out.every += [x for x in aims if x in out.every[seen:]]
    for s in sorted(out.open):
        if out.asked[s] > calls.get(s, 0):
            out.stop(f'{s} may be part of the code')
    return out


def strip(toks, out, world, source):
    left, k = [], 0
    while k < len(toks):
        t = toks[k]
        if t[1] == 'sizeof' and (size := sized(toks, k + 1, world, source)):
            left.append(('num', str(size[0]), *t[2:]))
            k = size[1]
        elif t[0] == 'name' and t[1] in ('__attribute__', '__attribute', 'sizeof', '_Alignof', '__alignof__', 'offsetof', '__typeof__', 'typeof'):
            k += 1
            if k < len(toks) and toks[k][1] == '(':
                end = close(toks, k)
                if end is None:
                    out.stop('an open bracket')
                    return left
                k = end + 1
            else:
                while k < len(toks) and (toks[k][0] == 'name' or toks[k][1] in ('.', '->', '*', '&', '[')):
                    k = (close(toks, k) or len(toks)) + 1 if toks[k][1] == '[' else k + 1
            if t[1] in ('sizeof', '_Alignof', '__alignof__', 'offsetof'):
                left.append(('name', 'sizeof', *t[2:]))
        elif t[1] in ('asm', '__asm__', '__asm'):
            out.stop('machine text')
            return left
        else:
            left.append(t)
            k += 1
    return left


def basic(names):
    names = [n for n in names if n not in ('const', 'volatile', 'signed', 'unsigned', '__const', '__signed__')] or ['int']
    if names == ['__int128']:
        return 16
    if len(names) == 1 and (m := re.fullmatch(r'u?int(8|16|32|64)_t', names[0])):
        return int(m[1]) // 8
    if 'double' in names and 'long' in names or any(n not in ('char', 'short', 'int', 'long', 'float', 'double', '_Bool', 'bool') for n in names):
        return None
    return next((z for n, z in (('char', 1), ('short', 2), ('_Bool', 1), ('bool', 1), ('float', 4), ('double', 8), ('long', 8)) if n in names), 4)


def sized(toks, k, world, source):
    if k < len(toks) and toks[k][1] == '(':
        end = close(toks, k)
        inner, stop = toks[k + 1:end or k], (end or k) + 1
        if stop < len(toks) and toks[stop][1] in ('[', '.', '->', '(', '++', '--', '{'):
            return None
    else:
        stop = k + (k < len(toks) and toks[k][1] == '*') + 1
        while stop < len(toks) and toks[stop][1] in ('[', '.'):
            stop = (close(toks, stop) or len(toks)) + 1 if toks[stop][1] == '[' else stop + 2
        inner = toks[k:stop]
    names = [t[1] for t in inner]
    if names and all(t[0] == 'name' for t in inner) and names[0] not in world.vars:
        size = source.sizes.get(names[0]) if len(names) == 1 and names[0] in source.sizes else basic(names) if set(names) <= KEYWORDS else None
        return (size, stop) if size else None
    star = names[:1] == ['*']
    inner = inner[star:]
    if not inner or inner[0][1] not in owned(world) or inner[0][1] in world.mixed:
        return None
    out = set()
    for r in owned(world)[inner[0][1]]:
        if not r.type:
            return None
        j, kind = 1, r.type
        while j < len(inner):
            if inner[j][1] == '[' and kind[0] == 'array' and (end := close(inner, j)):
                kind, j = kind[2], end + 1
            elif inner[j][1] == '.' and kind[0] == 'struct' and j + 1 < len(inner) and inner[j + 1][1] in kind[2]:
                kind, j = kind[2][inner[j + 1][1]][1], j + 2
            else:
                return None
        if star and kind[0] != 'array':
            return None
        out.add(width(kind[2] if star else kind))
    return (out.pop(), stop) if len(out) == 1 else None


def owned(world):
    return getattr(world, 'own', world.arrays)


def parts(toks):
    out, deep, last = [], 0, 0
    for j, t in enumerate(toks):
        if t[0] == 'op':
            deep += (t[1] in OPENS) - (t[1] in CLOSES)
            if deep == 0 and t[1] == ',':
                out.append(toks[last:j])
                last = j + 1
    return [*out, toks[last:]]


def reach(toks, world):
    while toks and toks[0][1] == '(' and (end := close(toks, 0)) is not None:
        if end == len(toks) - 1:
            toks = toks[1:end]
        elif typed(toks, end, world):
            toks = toks[end + 1:]
            if any(t[1] in ('+', '-') for t in toks):
                return None
        else:
            return None
    taken = bool(toks) and toks[0][1] == '&'
    toks = toks[taken:]
    if not toks or toks[0][1] not in owned(world) or toks[0][1] in world.mixed or any(not r.type for r in owned(world)[toks[0][1]]):
        return None
    left, spots = [], []
    for r in owned(world)[toks[0][1]]:
        j, kind, rest, off = 1, r.type, width(r.type), 0
        while j < len(toks) and toks[j][1] in ('[', '.'):
            if toks[j][1] == '[':
                end = close(toks, j)
                v = number(toks[j + 1:end], world) if end is not None and kind[0] == 'array' else None
                if v is None or not 0 <= v <= kind[1]:
                    return None
                kind, rest, off, j = kind[2], (kind[1] - v) * width(kind[2]), off + v * width(kind[2]), end + 1
            else:
                hit = kind[2].get(toks[j + 1][1]) if kind[0] == 'struct' and j + 1 < len(toks) else None
                if hit is None:
                    return None
                kind, rest, off, j = hit[1], width(hit[1]), off + hit[0], j + 2
        if j < len(toks):
            v = number(toks[j + 1:], world) if toks[j][1] == '+' and kind[0] == 'array' and not taken else None
            if v is None or not 0 <= v <= kind[1]:
                return None
            rest, off = (kind[1] - v) * width(kind[2]), off + v * width(kind[2])
        elif kind[0] != 'array' and not taken:
            return None
        left.append(width(kind) if kind[0] == 'array' and j == len(toks) else rest)
        spots += [] if r.place is None else [r.place + off]
    return toks[0][1], min(left), spots


def copied(toks, k, world, out, source):
    end = close(toks, k + 1)
    args = parts(toks[k + 2:end]) if end is not None else []
    n = number(args[2], world) if len(args) == 3 else None
    if n is None or n < 0:
        return None
    own = 1 if toks[k][1].endswith('memset') else 2
    rows = [(a, reach(a, world)) for a in args[:own]]
    if any(n > r[1] if r else any(t[1] in world.arrays or p[1] == '&' and t[1] in owned(world) and q[1] not in ('[', '->') for p, t, q in zip([('op', ''), *a], a, [*a[1:], ('op', '')])) for a, r in rows):
        return None
    for a, r in rows:
        if r:
            out.names |= {r[0]} & world.arrays.keys()
            out.marks.add(r[0])
            out.exact += [(x, x + n) for x in r[2]]
            continue
        taken = a[:1] != [] and a[0][1] == '&'
        if len(a) == taken + 1 and not taken or len(a) > taken + 1 and (close(a, 2) == len(a) - 1 and a[2][1] == '[' if taken else a[1][1] in ('+', '-')):
            lent(a, taken, world, out)
        else:
            out.through = True
        walk(a, world, out, source)
    for a in args[own:2]:
        walk(a, world, out, source)
    return end + 1


def declared(toks, world, source):
    a, b = (t[:2] for t in [*toks[:2], ('', ''), ('', '')][:2])
    kind = a[1] in KEYWORDS - PLAIN or a[1] in source.sizes
    if a[0] != 'name' or a[1] in world.vars or not (kind and b[1] == '*' or b[0] == 'name' and b[1] not in PLAIN and (kind or a[1] in source.types or a[1] in world.known)):
        return set()
    out, deep = set(), 0
    for k, t in enumerate(toks):
        deep += (t[0] == 'op') * ((t[1] in OPENS) - (t[1] in CLOSES))
        if deep == 0 and t[1] == '*' and (toks[k - 1][1] == ',' or k - 1 in out):
            out.add(k)
    return out


def walk(toks, world, out, source):
    k, names = 0, declared(toks, world, source)
    while k < len(toks):
        kind, s = toks[k][:2]
        before, after = toks[k - 1] if k else ('op', '', 0, 0), toks[k + 1] if k + 1 < len(toks) else ('op', '', 0, 0)
        if kind == 'op':
            if s == '{' and before[1] == ')' and not bare_value(toks, k):
                out.stop('a value in braces that is not read')
            if s == '&' and after[1] == '(' and unary(toks, k, world) and ((end := close(toks, k + 1)) is None or end + 1 < len(toks) and toks[end + 1][1] in PAST or goes_on(toks, k, end + 1)):
                out.stop('a place counted from an address')
            if s in ('.', '[') and before[1] == ')' and kept_apart(toks, k, world):
                out.stop('a part of a value without a name')
            if s == '->' or s == '[':
                lent(toks, k - 1, world, out)
            if s == '*' and k not in names and unary(toks, k, world):
                j = k + 1
                while j < len(toks) and toks[j][1] in ('(', '++', '--'):
                    j += 1
                lent(toks, j, world, out, star=j - k > 1)
                if toks[j + 1:j + 2] and toks[j + 1][1] in ('[', '->', '.', '('):
                    out.through = True
        if kind != 'name' or before[1] in ('.', '->', 'goto'):
            k += 1
            continue
        if s in world.arrays:
            if s in world.mixed:
                out.stop(f'{s} names two variables')
            out.names.add(s)
            k = mention(toks, k, world, out, source)
            continue
        if s in owned(world) and s in world.vars and after[1] != '(':
            single(toks, k, world, out)
        if after[1] == '(' and s not in KEYWORDS and s not in world.vars:
            if SCALAR.fullmatch(s):
                pass
            elif INLINE.match(s):
                call = s.removeprefix('__builtin_')
                out.asked[call] = out.asked.get(call, 0) + 1
                if s in COPIES and (end := copied(toks, k, world, out, source)):
                    k = end
                    continue
                out.open.add(call)
            elif s not in world.known and s not in source.tops:
                out.stop(f'{s} is not known')
        elif not (s in KEYWORDS or s in ORDERS or s in world.vars or s in world.known or s in source.types or s in source.tops or s in world.values or after[1] == ':' or s == 'sizeof'):
            out.stop(f'{s} is not known')
        k += 1


def familiar(toks, world, source):
    for p, t, q in zip([('op', ';')] + toks, toks, toks[1:] + [('op', '')]):
        s = t[1]
        if t[0] == 'name' and p[1] not in ('.', '->', 'goto') and not (q[1] == ':' and p[1] in (';', '{', '}', ':')) and not (s in KEYWORDS or s in ORDERS or s in world.vars or s in world.known or s in source.types or s in source.tops or s in world.values or INLINE.match(s) or s.startswith('__attribute')):
            return False
    return True


def lent_out(toks):
    for k, t in enumerate(toks):
        if t[1] == '{' and k and toks[k - 1][1] == ')' and not ((o := opener(toks, k - 1)) and toks[o - 1][1] in ('if', 'while', 'for', 'switch')) or t[1] == '.' and k and toks[k - 1][1] == ')':
            yield None
        if t[1] == '&':
            while k + 1 < len(toks) and toks[k + 1][1] in ('(', '*', '&'):
                k += 1
            if k + 1 < len(toks) and toks[k + 1][0] == 'name':
                yield toks[k + 1][1]


def unary(toks, k, world):
    before = toks[k - 1] if k else ('op', '')
    if before[1] != ')':
        return before[0] == 'op' and before[1] != ']' or before[1] in ('return', 'else', 'do')
    deep = 0
    for j in range(k - 1, -1, -1):
        if toks[j][0] == 'op':
            deep += (toks[j][1] in CLOSES) - (toks[j][1] in OPENS)
            if deep == 0:
                return j > 0 and toks[j - 1][1] in ('if', 'while', 'for', 'switch') or typed(toks, k - 1, world)
    return True


def lent(toks, k, world, out, star=False):
    if 0 <= k < len(toks) and toks[k][0] == 'name' and toks[k][1] in world.outer and toks[k][1] not in world.arrays and not (k and toks[k - 1][1] in ('.', '->')) and (not star or toks[k + 1:k + 2] == [] or toks[k + 1][1] in ('+', '-', ')', '++', '--', '=')):
        out.names |= world.outer[toks[k][1]]
        out.loose |= world.outer[toks[k][1]]
        out.hits += [world.outer[toks[k][1]]] * bool(world.outer[toks[k][1]])
        out.every += [world.outer[toks[k][1]]] * bool(world.outer[toks[k][1]])
    else:
        out.through = True


def typed(toks, k, world):
    deep = 0
    for j in range(k, -1, -1):
        if toks[j][0] == 'op':
            deep += (toks[j][1] in CLOSES) - (toks[j][1] in OPENS)
            if deep == 0:
                names = [t[1] for t in toks[j + 1:k] if t[0] == 'name']
                return bool(names) and not any(n in world.vars for n in names) and all(t[0] == 'name' or t[1] == '*' for t in toks[j + 1:k]) and not (j and toks[j - 1][0] == 'name' and toks[j - 1][1] != 'return')
    return False


PAST = ('[', '+', '-', '->', '.')


def kept_apart(toks, k, world):
    o, j = opener(toks, k - 1), k
    if o and (toks[o - 1][0] == 'name' and toks[o - 1][1] != 'return' or toks[o - 1][1] in (')', ']')):
        while j + 1 < len(toks) and toks[j][1] == '.':
            j += 2
        return toks[k][1] == '.' and j < len(toks) and toks[j][1] == '['
    return any(t[1] in world.arrays for t in toks[o:k])


def bare_value(toks, k):
    end, deep, open_ = close(toks, k), 0, None
    for j in range(k - 1, -1, -1):
        deep += (toks[j][0] == 'op') * ((toks[j][1] in CLOSES) - (toks[j][1] in OPENS))
        if deep == 0:
            open_ = j
            break
    if end is None or open_ is None or any(t[1] == '[' for t in toks[open_:k]) or open_ and toks[open_ - 1][1] == '&':
        return False
    return not (end + 1 < len(toks) and toks[end + 1][1] in PAST or goes_on(toks, open_, end + 1))


def peeled(toks, lo, hi):
    while lo and hi < len(toks) and toks[lo - 1][1] == '(' and toks[hi][1] == ')' and not (lo > 1 and toks[lo - 2][0] == 'name' and toks[lo - 2][1] != 'return'):
        lo, hi = lo - 1, hi + 1
    return lo, hi, toks[lo - 1][1] if lo else '', toks[hi][1] if hi < len(toks) else ''


def opener(toks, k):
    deep = 0
    for j in range(k, -1, -1):
        deep += (toks[j][0] == 'op') * ((toks[j][1] in CLOSES) - (toks[j][1] in OPENS))
        if deep == 0:
            return j
    return 0


def taken(toks, lo, world):
    if lo < 1 or toks[lo - 1][1] != '&' or lo > 1 and not unary(toks, lo - 1, world) and toks[lo - 2][1] != ')':
        return False
    if lo < 2 or unary(toks, lo - 1, world):
        return True
    o = opener(toks, lo - 2)
    return not (o and toks[o - 1][0] == 'name' and toks[o - 1][1] != 'return') and not any(t[1] in world.vars for t in toks[o:lo - 2])


def turned(toks, lo, hi, world):
    c = lo - 1
    if c < 0 or toks[c][1] != ')':
        return None
    o = opener(toks, c)
    if o and toks[o - 1][1] in ('if', 'while', 'for', 'switch'):
        return None
    if not typed(toks, c, world):
        return -1
    lo, hi, before, after = peeled(toks, o, hi)
    if before != '*' or not unary(toks, lo - 1, world):
        return 0
    names = [t[1] for t in toks[o + 1:c]]
    if names[-1] != '*' or names.count('*') != 1:
        return -1
    sizes = getattr(world, 'sizes', {})
    return (sizes.get(names[0]) if len(names) == 2 and names[0] in sizes else basic(names[:-1]) if set(names[:-1]) <= KEYWORDS and names[:-1] else None) or -1


def within(toks, lo):
    deep = 0
    for j in range(lo - 1, -1, -1):
        deep += (toks[j][0] == 'op') * ((toks[j][1] in CLOSES) - (toks[j][1] in OPENS))
        if deep == -1:
            return toks[j][1] == '['
    return False


def single(toks, k, world, out):
    name, k, at = toks[k][1], k + 1, k
    ways = []
    for r in owned(world)[name]:
        j, kind, off, size = k, r.type, 0, width(r.type) if r.type else r.size
        while kind and kind[0] == 'struct' and j + 1 < len(toks) and toks[j][1] == '.':
            hit = kind[2].get(toks[j + 1][1])
            if hit is None:
                while j + 1 < len(toks) and toks[j][1] == '.':
                    j += 2
                break
            off, kind, j = off + hit[0], hit[1], j + 2
            size = width(kind)
        ways.append((r, off, size, j))
    last = max(w[3] for w in ways)
    lo, hi, before, after = peeled(toks, at, last)
    held = taken(toks, lo, world) and not (lo == at and after in ('[', '->'))
    cast = turned(toks, lo - 1, hi, world) if held else None
    if held and (after in PAST and not (cast and cast > 0 and after in ('+', '-')) or goes_on(toks, lo - 1, hi) or cast == -1 or lo > 1 and toks[lo - 2][1] == '+' or within(toks, lo - 1)):
        out.stop(f'a place counted from {name} that is not read')
    out.every += [frozenset([name])] * (not held or bool(cast and cast > 0))
    for r, off, size, _ in ways:
        out.marks.add(name)
        whole = width(r.type) if r.type else r.size
        if held and cast and cast > 0 and size and off + cast > whole:
            out.stop(f'{name} through a larger type')
        elif r.place is not None and size:
            out.exact.append((r.place + off, r.place + off + (cast if held and cast and cast > 0 else size)))


def goes_on(toks, k, end):
    while end < len(toks) and toks[end][1] == ')':
        deep, open_ = 0, None
        for j in range(k - 1, -1, -1):
            if toks[j][0] == 'op':
                deep += (toks[j][1] in CLOSES) - (toks[j][1] in OPENS)
                if deep == -1:
                    open_ = j
                    break
        if open_ is None or open_ and toks[open_ - 1][0] == 'name' and toks[open_ - 1][1] != 'return':
            return False
        k, end = open_, end + 1
        if end < len(toks) and toks[end][1] in ('[', '+', '-', '->', '.'):
            return True
    return False


def mention(toks, k, world, out, source):
    at, name = k, toks[k][1]
    k += 1
    out.marks.add(name)
    if toks[at][2:] in world.made.get(name, ()):
        out.exact += [(r.place, r.place + width(r.type)) for r in world.arrays[name] if r.place is not None and r.type]
        while k < len(toks) and toks[k][1] == '[':
            k = (close(toks, k) or len(toks)) + 1
        return k
    ends, inner, far, near = [k], [], False, False
    for r in world.arrays[name]:
        j, kind, off, free, bad, slack = k, r.type, 0, False, False, False
        slips = []
        while j < len(toks) and toks[j][1] in ('[', '.', '->'):
            if toks[j][1] == '[':
                end = close(toks, j)
                if end is None:
                    out.stop('an open bracket')
                    return len(toks)
                if kind[0] != 'array':
                    break
                if (j + 1, end) not in inner:
                    inner.append((j + 1, end))
                v = index(toks[j + 1:end], world)
                if v is None:
                    out.stop(f'an index of {name} that is not read')
                    v = 0
                if v == 'var':
                    free, slack = True, slack or not stays(toks[j + 1:end], world, kind[1])
                    slips.append((moves(toks[j + 1:end], world) or 0, kind[1], width(kind[2])))
                else:
                    bad, off = bad or not 0 <= v < kind[1], off + v * width(kind[2])
                kind, j = kind[2], end + 1
                continue
            kind = kind[2] if toks[j][1] == '->' and kind[0] == 'array' else kind
            hit = kind[2].get(toks[j + 1][1]) if kind[0] == 'struct' and j + 1 < len(toks) else None
            if hit is None:
                out.stop(f'a member of {name} that is not read')
                return j + 1
            off, kind, j = off + hit[0], hit[1], j + 2
        ends.append(j)
        lo, hi, before, after = peeled(toks, at, j)
        held, last = taken(toks, lo, world), j
        gone = kind[0] == 'array' or held
        cast = turned(toks, lo - held, hi, world) if gone else None
        read = cast is not None and cast > 0
        star = kind[0] == 'array' and before == '*' and after in ('+', '-')
        if gone and lo < at and after in PAST and not star:
            out.stop(f'a place counted from {name} that is not read')
        elif kind[0] == 'array' and before == '+' or held and lo > 1 and toks[lo - 2][1] == '+' or (cast is not None and not read and kind[0] == 'array' or held and not read) and after in ('+', '-'):
            out.stop(f'a place counted from {name} that is not read')
        elif kind[0] == 'array' and after in ('+', '-') and lo == at and not star and not read:
            end = j + 1
            while end < len(toks) and toks[end][1] not in (',', ')', ']', '}', '<', '>', '<=', '>=', '==', '!=', '&&', '||', '?', ':', '='):
                end = (close(toks, end) or len(toks)) + 1 if toks[end][1] in ('(', '[') else end + 1
            v, last = index(toks[j + 1:end], world), end
            if v is None:
                out.stop(f'a place counted from {name} that is not read')
            elif v == 'var':
                free, slack = True, slack or after == '-' or not stays(toks[j + 1:end], world, kind[1])
                v = moves(toks[j + 1:end], world) or 0
                slips.append((v if after == '+' else -v, kind[1], width(kind[2])))
            else:
                v = v if after == '+' else -v
                bad, off, kind = bad or not 0 <= v < kind[1], off + v * width(kind[2]), kind[2]
        if cast == -1 or read and off + cast > width(r.type):
            out.stop(f'{name} through another type')
        if gone and before not in ('*', '-') and within(toks, lo - held):
            out.stop(f'{name} between brackets')
        if not free and (r.type[0] == 'array' or held) and goes_on(toks, at, last) and (kind[0] == 'array' or held or last != j):
            out.stop(f'a place counted from {name} that is not read')
        if bad and (free or r.place is None):
            out.stop(f'an index of {name} outside its array')
        elif bad:
            out.bad.append((r.place + off, r.place + off + max(1, width(kind))))
            if not held and (last == j or before == '*' or before == '(' and at > 1 and toks[at - 2][1] == '*'):
                out.past.append(out.bad[-1])
        elif free and r.place is not None:
            out.bad += [(r.place + off + c * w, r.place + off + (c + 1) * w) for c, n, w in slips if not 0 <= c <= n]
        elif r.place is not None and (last != j or kind[0] != 'array'):
            out.exact.append((r.place + off, r.place + off + (cast if read else width(kind))))
        elif r.place is not None and (read or before == '*'):
            out.exact.append((r.place + off, r.place + off + (cast if read else width(kind[2]))))
        if free or kind[0] == 'array' or held or last != j:
            out.loose.add(name)
        now = read or not held and (kind[0] != 'array' or before == '*')
        near, far = near or now, far or slack and now
    out.hits += [frozenset([name])] * bool(far)
    out.every += [frozenset([name])] * bool(near)
    for a, b in inner:
        walk(toks[a:b], world, out, source)
    return max(ends)


def width(kind):
    return kind[1] * width(kind[2]) if kind[0] == 'array' else kind[1]


def made(source, name, line):
    for p, t in zip([None, *source.toks], source.toks):
        if t[2] == line and t[0] == 'name' and t[1] == name:
            return t[2:] if p and (p[0] == 'name' and p[1] not in ('return', 'sizeof', 'else', 'do', 'case', 'goto') or p[1] in ('*', ',')) else None
    return None
