import os, re, struct, zlib

import border, dwarf, source

LOCATION, LANGUAGE, CONST, DECL_FILE, DECL_LINE, DECLARED, EXTERNAL = 0x02, 0x13, 0x1c, 0x3a, 0x3b, 0x3c, 0x3f
VARIABLE, PARAM, BLOCK, UNIT, SUBPROGRAM, INLINED, ENUMERATOR, TYPEDEF = 0x34, 0x05, 0x0b, 0x11, 0x2e, 0x1d, 0x28, 0x16
TYPES = {TYPEDEF, 0x24, ENUMERATOR}
C = {0x01, 0x02, 0x0c, 0x1d, 0x2c, 0x3e}
LOCAL, FUNC, ALLOC, WRITE, EXEC, MERGE, THREAD, NOBITS = 0, 2, 2, 1, 4, 0x10, 0x400, 8
TOKEN = re.compile(r'''(?P<skip>[ \t\r\f\v]+|\\\r?\n|/\*.*?\*/|//[^\n]*)|(?P<end>\n)|(?P<text>"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*')|(?P<name>[A-Za-z_][A-Za-z0-9_]*)|(?P<num>\.?[0-9](?:[eEpP][+-]|[A-Za-z0-9_.])*)'''
                   r'''|(?P<op><<=|>>=|\.\.\.|->|\+\+|--|<=|>=|==|!=|&&|\|\||<<|>>|[-+*/%&|^]=|\#\#|[-+*/%&|^~!<>=?:;,.(){}\[\]\#])''', re.S)
CUT = re.compile(r'[A-Za-z0-9_/*]\\\r?\n[A-Za-z0-9_/*]|//[^\n]*\\\r?\n|\?\?')
PAIRS = {'<%', '%>', '<:', ':>', '%:'}
BARRED = set('asm __asm __asm__ _Pragma alias __alias__ weakref __weakref__ ifunc __ifunc__ optimize __optimize__ __label__ __auto_type auto_type'.split())
TAGS = ('struct', 'union', 'enum')
HERE = {'extern', '__func__', '__FUNCTION__', '__PRETTY_FUNCTION__'}
KEYWORDS = source.KEYWORDS - {'NULL'} | set('sizeof typeof __typeof__ _Alignof __alignof__ _Generic __attribute__ __extension__ _Float16 __real__ __imag__ _Complex'.split())
WORDS = set('char short int long float double signed unsigned _Bool bool size_t ssize_t ptrdiff_t intptr_t uintptr_t int8_t int16_t int32_t int64_t uint8_t uint16_t uint32_t uint64_t __int128'.split())
CONSTS = re.compile(r'NULL|EOF|CHAR_BIT|INFINITY|NAN|HUGE_VAL|U?INT(?:_LEAST|_FAST)?(?:8|16|32|64|MAX|PTR)_(?:MAX|MIN)|(?:S|U)?(?:CHAR|SHRT|INT|LONG|LLONG)_(?:MAX|MIN)|(?:SIZE|SSIZE|PTRDIFF)_(?:MAX|MIN)|(?:FLT|DBL)_(?:MAX|MIN|EPSILON|DIG|MANT_DIG)')
BUILTIN = re.compile(r'__builtin_\w+|__atomic_\w+|__sync_\w+')
LIBRARY = set('memcpy memmove memset memcmp memchr strlen strnlen strcpy strncpy strcat strncat strcmp strncmp strchr strrchr strstr strspn strcspn strpbrk stpcpy abs labs llabs fabs fabsf sqrt sqrtf floor ceil trunc round '
              'fmin fmax fma copysign malloc calloc realloc free abort exit printf puts putchar snprintf sprintf fprintf'.split())
HEADERS = re.compile(r'<(?:assert|ctype|errno|float|inttypes|limits|math|stdalign|stdarg|stdatomic|stdbool|stddef|stdint|stdio|stdlib|string|wchar)\.h>')
MARKS = {'noinline', '__noinline__', 'noclone', '__noclone__', 'noipa', '__noipa__', 'unused', '__unused__', 'used', '__used__', 'aligned', '__aligned__', 'packed', '__packed__', 'always_inline', '__always_inline__', 'noreturn', '__noreturn__', 'fallthrough', '__fallthrough__', 'const', 'pure', 'cold', 'hot', 'nonnull'}
AFTER, BEFORE = {'', ')', ';', '&&', '||', '?', ':', ',', '|', '&'}, {'', '(', '&&', '||', '!', '?', ':', ',', '=', 'return', '|', '&'}
PAD, DEEP = 16, 12


class Refused(Exception):
    pass


class Text:
    def __init__(self, text):
        self.toks, self.macros, self.defs, self.top, self.types = [], {}, {}, set(), set()
        if not text.isascii() or CUT.search(text):
            raise Refused('the text has a form that is not read')
        at, line, row = 0, 1, []
        while at < len(text):
            m = TOKEN.match(text, at)
            if not m or m.lastgroup == 'op' and text[at:at + 2] in PAIRS:
                raise Refused('the text has a sign that is not read')
            if m.lastgroup == 'end':
                self.row(row)
                row = []
            elif m.lastgroup != 'skip':
                row.append((m.lastgroup, m[0], line, at))
            line, at = line + m[0].count('\n'), m.end()
        self.row(row)
        said = {t[1] for t in self.toks} | {t[1] for l in self.macros.values() for d in l for t in d[1]}
        if said & BARRED or any(t[1] in ('#', '##') for t in self.toks):
            raise Refused('the text has a word that is not read')
        self.outline()

    def row(self, row):
        if not row or row[0][1] != '#':
            self.toks += row
            return
        words = [t[1] for t in row[1:]]
        if not words or words == ['pragma', 'once']:
            return
        if words[0] == 'include' and HEADERS.fullmatch(''.join(words[1:])):
            return
        if words[0] == 'undef' and len(words) == 2:
            self.macros.setdefault(words[1], []).extend([(None, []), (None, [])])
            return
        if words[0] != 'define' or len(words) < 2 or row[2][0] != 'name':
            raise Refused('the text has a line for the preprocessor that is not read')
        params, body = [], row[3:]
        if body and body[0][1] == '(' and body[0][3] == row[2][3] + len(row[2][1]):
            end = next((k for k, t in enumerate(body) if t[1] == ')'), None)
            if end is None:
                raise Refused('the text has a macro that is not read')
            params, body = [t[1] for t in body[1:end] if t[1] != ','], body[end + 1:]
        self.macros.setdefault(words[1], []).append((params, body))

    def close(self, at):
        deep = 0
        for k in range(at, len(self.toks)):
            if self.toks[k][0] == 'op':
                deep += (self.toks[k][1] in '([{') - (self.toks[k][1] in ')]}')
                if deep == 0:
                    return k
        raise Refused('the text has an open bracket')

    def outline(self):
        k, toks, first, kind = 0, self.toks, True, False
        while k < len(toks):
            what, s = toks[k][:2]
            if first:
                kind, first = s == 'typedef', False
            if what == 'name' and (not k or toks[k - 1][1] not in TAGS):
                self.top.add(s)
                if kind:
                    self.types.add(s)
            elif s in ('(', '[', '{'):
                end = self.close(k)
                if s == '(' and toks[k + 1][1] in ('*', '(', '^'):
                    self.top.update(t[1] for t in toks[k:end] if t[0] == 'name')
                    self.types.update(t[1] for t in toks[k:end] if kind and t[0] == 'name')
                if s == '(' and k and toks[k - 1][0] == 'name' and end + 1 < len(toks) and toks[end + 1][1] == '{':
                    last = self.close(end + 1)
                    self.defs.setdefault(toks[k - 1][1], []).append((toks[k - 1][2], k, last))
                    end, first = last, True
                k = end
            elif s == ';':
                first = True
            k += 1

    def body(self, name):
        l = self.defs.get(name, [])
        if len(l) != 1 or name in self.macros:
            raise Refused(f'{name}: the text of the function is not found')
        line, a, b = l[0]
        return line, self.toks[a:b + 1]


class Spot(bytes):
    at = None


class Var:
    def __init__(self, facts, d):
        self.name, self.line, self.file = facts.get(d, 0x03), facts.get(d, DECL_LINE), facts.get(d, DECL_FILE)
        self.type = facts.get(d, dwarf.TYPE)
        self.size, self.home, self.fixed = border.size_of(facts, self.type), facts.home(d), CONST in d
        self.whole, self.shape, self.outer, said = number(facts, self.type), border.shape(facts, self.type), DECLARED in d, facts.get(d, LOCATION)
        self.moves = said is not None and (not isinstance(said, bytes) or said[:1] == b'\x91')

    def key(self):
        return self.home, self.size, self.name, self.line


def number(facts, at):
    return border.scalar(facts, at) and not border.points(facts, at)


def wide(kind):
    return kind is None or (kind[1] >= 8 if kind[0] == 'scalar' else wide(kind[2]) if kind[0] == 'array' else any(wide(t) for _, t in kind[2].values()))


class Facts(dwarf.Debug):
    dies = property(lambda self: self.tree, lambda self, v: setattr(self, 'tree', v), lambda self: None)

    def __init__(self, elf, root=None):
        self.tree, self.broken, self.dead, self.layouts, self.read, self.why, self.padded = {}, set(), '', {}, {}, {}, set()
        super().__init__(elf, root)
        try:
            self.gather()
        except (dwarf.Bad, ValueError, IndexError, KeyError, RecursionError, struct.error, zlib.error, TypeError) as e:
            self.dead = f'debug information not read: {e or type(e).__name__}'

    def value(self, r, form, const, u):
        v = super().value(r, form, const, u)
        if type(v) is bytes:
            v = Spot(v)
            v.at = r.at - len(v)
        return v

    def gather(self):
        units = [d for d in self.dies.values() if d['tag'] == UNIT]
        if self.trouble or len(units) != 1 or units[0].get(LANGUAGE) not in C:
            self.dead = self.trouble or 'the object is not made of one C text'
            return
        self.top, self.funcs, self.places, self.names, self.vars, self.numbers = {}, {}, {}, set(), {}, set(self.values)
        self.symbols, self.starts = {}, {}
        for (n, t, x, v, _), b in zip(self.elf.syms, self.elf.binds):
            self.symbols.setdefault(n, set()).add(x)
            if t == FUNC:
                self.starts.setdefault((x, v), []).append((n, b))
        inside = {k for d in self.dies.values() if d['tag'] == SUBPROGRAM for k in self.under(d, all)}
        for at, d in self.dies.items():
            if d['tag'] in TYPES and (n := self.get(d, 0x03)):
                self.names.add(n)
            if d['tag'] == SUBPROGRAM:
                self.funcs.setdefault(self.get(d, 0x03), []).append(d)
                if dwarf.LOW in d and (spot := self.far(d[dwarf.LOW], d['u'])):
                    self.places.setdefault(spot, []).append(d)
            if d['tag'] == VARIABLE:
                self.vars[at] = v = Var(self, d)
                if at not in inside:
                    self.top.setdefault(v.name, []).append(v)

    def under(self, d, tags):
        for k in d['kids']:
            yield k
            if tags is all or self.dies[k]['tag'] in tags:
                yield from self.under(self.dies[k], tags)

    def home(self, d):
        b = self.get(d, LOCATION)
        if not isinstance(b, bytes) or not b:
            return None
        spot, rest, r = None, b, dwarf.Reader(b, 1)
        if b[0] == 0x03 and len(b) >= 9:
            spot, rest = self.place('.debug_info', b.at + 1, int.from_bytes(b[1:9], 'little')), b[9:]
        elif b[0] == 0xa1:
            k = r.uleb()
            spot, rest = self.far(('addr', k), d['u']), b[r.at:]
        if spot and rest and rest[0] == 0x23:
            r = dwarf.Reader(rest, 1)
            spot, rest = (spot[0], spot[1] + r.uleb()), rest[r.at:]
        if spot and not rest:
            return spot
        if b[-1] == 0x9f:
            return None
        self.broken |= {self.sections['.debug_info'][1][x] for x in range(b.at, b.at + len(b)) if x in self.sections['.debug_info'][1]}
        if 0xa1 in b and b[0] not in (0x91, 0x9c) and not 0x50 <= b[0] <= 0x8f:
            self.broken.add(None)
        return None

    def layout(self, section):
        if section not in self.layouts:
            self.layouts[section] = self.whole(section)
        return self.layouts[section]

    def whole(self, section):
        elf = self.elf
        _, kind, flags, _, _, size, _, _, align, _ = elf.sec[section]
        if self.broken & {None, section} or kind not in (1, NOBITS) or not flags & ALLOC or flags & (EXEC | MERGE | THREAD) or not size:
            return False
        rows = sorted({v.key() for v in self.vars.values() if v.home and v.home[0] == section}, key=lambda k: k[0][1])
        if not rows or not all(isinstance(z, int) and z > 0 and n for _, z, n, _ in rows):
            return False
        spans, last = {}, 0
        for (_, lo), z, _, _ in rows:
            pad = lo - last
            if pad < 0 or pad and (pad >= PAD or pad >= min(lo & -lo, align) or kind != NOBITS and any(elf.data(section, last, pad)) or elf.has_reloc_in(section, last, lo)):
                return False
            if pad and not flags & WRITE:
                self.padded.add(section)
            spans[lo, z] = set()
            last = lo + z
        tail = size - last
        if tail < 0 or tail and (tail >= PAD or tail >= align or kind != NOBITS and any(elf.data(section, last, tail)) or elf.has_reloc_in(section, last, size)):
            return False
        if tail and not flags & WRITE:
            self.padded.add(section)
        for v, z, t, n in elf.sec_syms.get(section, ()):
            if z == 0 and n.startswith('$'):
                continue
            if (v, z) not in spans:
                return False
            spans[v, z].add(n)
        return all(len(l) < 2 for l in spans.values())

    def text_of(self, path):
        if path not in self.read:
            self.read[path] = None
            if self.source(path):
                full = self.moved(path) if path in self.given else path if os.path.isabs(path) or len(self.folders) != 1 else os.path.join(*self.folders, path)
                try:
                    with open(full, encoding='ascii', newline='') as f:
                        self.read[path] = Text(f.read())
                except (OSError, UnicodeDecodeError, Refused):
                    pass
        return self.read[path]


class Closure:
    def __init__(self, facts, text, file):
        self.facts, self.text, self.file, self.named, self.seen, self.done, self.held = facts, text, file, {}, set(), set(), set()
        self.quoted, self.lent, self.even = False, False, False
        self.spots = {(t[1], t[2]) for t in text.toks if t[0] == 'name'}

    def shown(self, v):
        if v.file != self.file or (v.name, v.line) not in self.spots:
            raise Refused(f'{v.name}: the text does not hold this variable at its line')

    def function(self, name):
        if name in self.seen:
            return
        self.seen.add(name)
        dies, (line, toks) = self.facts.funcs.get(name, []), self.text.body(name)
        if not dies or any(self.facts.get(d, DECL_LINE) != line or self.facts.get(d, DECL_FILE) != self.file for d in dies if DECLARED not in d):
            raise Refused(f'{name}: the debug information does not show this function at its line')
        own, held, keeps = {}, {}, any(t[1] == 'static' for t in toks)
        for at in {k for d in dies for k in self.facts.under(d, {BLOCK})}:
            d = self.facts.dies[at]
            n = self.facts.get(d, 0x03)
            if d['tag'] == VARIABLE and n:
                v = self.facts.vars[at]
                self.shown(v)
                if v.home:
                    held.setdefault(n, []).append(v)
                elif v.outer or keeps and not v.moves:
                    raise Refused(f'{n}: a variable of the function without a known place')
                else:
                    own[n] = own.get(n, True) and v.whole
            elif d['tag'] == PARAM:
                whole = number(self.facts, self.facts.get(d, dwarf.TYPE))
                self.lent = self.lent or not whole
                if n:
                    own[n] = own.get(n, True) and whole
        if not keeps:
            for x, t, y in zip(toks, toks[1:], toks[2:]):
                if t[0] == 'name' and (x[1] in WORDS or x[1] in self.text.types) and y[1] in ('=', ';', ',', '[') and t[1] not in self.text.top | KEYWORDS:
                    own.setdefault(t[1], False)
        self.words(toks, (name, own, held), (), 0)

    def words(self, toks, scope, params, deep):
        if deep > DEEP:
            raise Refused('macros that go too deep')
        for k, (kind, s, _, _) in enumerate(toks):
            self.quoted = self.quoted or kind == 'text' and s[0] == '"'
            if s in ('==', '!='):
                self.even = self.even or not (self.plain(toks[k + 1:k + 3], scope, params, AFTER) or self.plain(toks[k - 1:k - 3 if k > 2 else None:-1], scope, params, BEFORE))
            if kind != 'name' or s in params:
                continue
            before, after = toks[k - 1][1] if k else '', toks[k + 1][1] if k + 1 < len(toks) else ''
            if s in self.text.macros:
                self.macro(s, scope, deep)
            elif s in HERE or deep and s == 'static':
                raise Refused(f'{s}: a word that is not read')
            elif before not in ('.', '->', 'goto', *TAGS) and not (after == ':' and before in (';', '{', '}')):
                self.name(s, after == '(', scope)

    def plain(self, two, scope, params, ends):
        (kind, s, _, _), out = two[0], two[1][1] if len(two) > 1 else ''
        if out not in ends or s in params:
            return False
        rows = self.text.macros.get(s, [])
        return kind == 'num' or kind == 'text' and s[0] == "'" or scope[1].get(s, False) or s in self.facts.numbers or len(rows) == 1 and [t[0] for t in rows[0][1]] == ['num']

    def macro(self, s, scope, deep):
        rows, (name, own, held) = self.text.macros[s], scope
        if len(rows) != 1 or s in own or s in held or s in self.facts.top or s in self.facts.funcs or s in KEYWORDS or any(t[1] in ('#', '##') for t in rows[0][1]):
            raise Refused(f'{s}: a macro that is not read')
        if (s, name) not in self.done:
            self.done.add((s, name))
            self.words(rows[0][1], scope, rows[0][0], deep + 1)

    def name(self, s, called, scope):
        _, own, held = scope
        hits, dies = held.get(s, []) + self.facts.top.get(s, []), self.facts.funcs.get(s, [])
        for v in hits:
            self.variable(v, hits)
        if hits:
            return
        self.lent = self.lent or any(not number(self.facts, d[dwarf.TYPE]) for d in dies if dwarf.TYPE in d)
        if s in self.text.defs:
            return self.function(s)
        away = called and all(DECLARED in d for d in dies) and not any(self.facts.symbols.get(s, ())) and bool(
            dies or BUILTIN.fullmatch(s) or s in LIBRARY or s in self.facts.symbols)
        if s in self.text.top and s not in self.text.types and s not in KEYWORDS and not away:
            raise Refused(f'{s}: a name of the text without a place')
        if not (away or s in own or s in KEYWORDS or s in self.text.types or s in self.facts.names or CONSTS.fullmatch(s) or s in MARKS):
            raise Refused(f'{s}: a name that is not known')

    def holds(self, section, lo, hi):
        elf = self.facts.elf
        for at, (_, sym, add) in elf.relocs.get(section, {}).items():
            _, _, to, value, _ = elf.syms[sym]
            if not lo <= at < hi or to == 0 or to in self.held:
                continue
            if to >= min(len(elf.sec), 0xff00):
                raise Refused('an address that is not read')
            if not elf.sec[to][2] & EXEC:
                self.held.add(to)
                self.holds(to, 0, elf.sec[to][5])
                continue
            name = next((n for d in self.facts.places.get((to, value + add), []) if (n := self.facts.get(d, 0x03)) in self.text.defs), None)
            if name is None:
                raise Refused('an address of code that is not read')
            self.function(name)

    def variable(self, v, hits):
        self.shown(v)
        elf = self.facts.elf
        self.lent = self.lent or v.whole is False and (v.shape is None or v.shape[0] == 'scalar')
        if v.home:
            section, lo = v.home
            if not v.size or v.size == 8 and elf.sec[section][2] & WRITE and wide(v.shape):
                raise Refused(f'{v.name}: a variable that may hold an address')
            self.named.setdefault(section, set()).add((lo, v.size))
            self.holds(section, lo - 7, lo + v.size)
        elif not (v.fixed or v.outer and (any(x.home for x in hits) or self.facts.symbols.get(v.name) == {0})):
            raise Refused(f'{v.name}: a variable without a known place')


CLONE = re.compile(r'^(.+?)(?:\.(?:isra|part|constprop)(?:\.\d+)?)+$')


def fits(facts, section, start, size):
    rows, dies = facts.starts.get((section, start), []), facts.places.get((section, start), [])
    if not rows or len(dies) != 1:
        raise Refused('a function that the compiler made')
    d, path = dies[0], facts.position(section, start)[0]
    name = facts.get(d, 0x03)
    names = {n for n, _ in rows}
    cloned = any('.' in n for n in names)
    if cloned:
        if not name or any(not (m := CLONE.fullmatch(n)) or m[1] != name for n in names if '.' in n):
            raise Refused('a function that the compiler made')
        if any('.' not in n and n != name for n in names):
            raise Refused('a function with another name')
    elif name not in names:
        raise Refused('a function with another name')
    if not facts.get(d, EXTERNAL) or all(b == LOCAL for _, b in rows):
        for k in facts.kids(d):
            n = border.size_of(facts, facts.get(k, dwarf.TYPE)) if k['tag'] == PARAM else None
            if not isinstance(n, int) or n > 4:
                raise Refused('a function whose arguments may be known to the compiler')
    if not path or any(r[1] is not None and r[3] != path for r in facts.rows.get(section, ()) if start <= r[0] < start + size):
        raise Refused('code from another text')
    return name, path, facts.get(d, DECL_FILE), cloned


def called(elf, section, start, size):
    rel = elf.relocs.get(section, {})
    for at, (w,) in zip(range(start, start + size, 4), struct.iter_unpack('<I', elf.data(section, start, size // 4 * 4))):
        if w >> 26 in (0b000101, 0b100101):
            _, _, to, value, _ = elf.syms[rel[at][1]] if at in rel else ('', 0, section, at + 4 * border.signed(w & 0x3ffffff, 26), 0)
            spot = to, value + (rel[at][2] if at in rel else 0)
            if to and not (to == section and start <= spot[1] < start + size):
                yield spot


def find(elf, section, start, size):
    if elf.kind != 1 or section is None:
        return {}, ()
    facts = elf.facts = elf.facts or Facts(elf, elf.root)
    if facts.dead:
        return {}, ()
    try:
        name, path, file, cloned = fits(facts, section, start, size)
        text = facts.text_of(path)
        if text is None:
            return {}, ()
        seen = Closure(facts, text, file)
        seen.function(name)
        used = [facts.dies[k] for k in facts.under(facts.places[section, start][0], all) if facts.dies[k]['tag'] == INLINED]
        for spot in called(elf, section, start, size):
            used += facts.places.get(spot, [{}])
        if any(facts.get(d, 0x03) not in seen.seen for d in used):
            raise Refused('code of a function that the text does not name')
        if seen.lent and seen.even:
            raise Refused('two addresses that may be compared')
        if cloned and sum(len(l) for l in seen.named.values()) != 1:
            raise Refused('a clone that reads more than one static variable')
    except Refused as e:
        facts.why[section, start] = str(e)
        return {}, ()
    out = {s: next(iter(l)) for s, l in seen.named.items() if len(l) == 1 and s not in seen.held and facts.layout(s) and not (seen.quoted and s in facts.padded)}
    return {s: (lo, lo + z) for s, (lo, z) in out.items()}, ('border:debug', 'border:source', *(['source:given'] if path in facts.given else []))
