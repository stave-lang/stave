import os, struct, zlib

import border, source

ABS64, ABS32 = 257, 258
COMPRESSED = 0x800
SUBPROGRAM, PARAM, MORE = 0x2e, 0x05, 0x18
BASE, POINTER, REFERENCE, RVALUE, STRUCT, UNION, CLASS, ARRAY, ENUM = 0x24, 0x0f, 0x10, 0x42, 0x13, 0x17, 0x02, 0x01, 0x04
SAME = {0x16, 0x26, 0x35, 0x37, 0x47}
NAME, SIZE, STMT, LOW, COMP_DIR, ORIGIN, ENCODING, SPEC, TYPE, LINKAGE, OFFSETS, ADDRS = 0x03, 0x0b, 0x10, 0x11, 0x1b, 0x31, 0x3e, 0x47, 0x49, 0x6e, 0x72, 0x73
CONVENTION = 0x36
SIGNED, UNSIGNED = {5, 6, 0x0d}, {2, 7, 8, 0x10}
FLOAT = 4


class Bad(Exception):
    pass


class Reader:
    def __init__(self, data, at=0):
        self.data, self.at = data, at

    def take(self, n):
        v = self.data[self.at:self.at + n]
        if len(v) != n:
            raise Bad('the section ends early')
        self.at += n
        return v

    def num(self, n):
        return int.from_bytes(self.take(n), 'little')

    def sint(self, n):
        return int.from_bytes(self.take(n), 'little', signed=True)

    def uleb(self):
        v, k = 0, 0
        while True:
            b = self.num(1)
            v |= (b & 127) << k
            k += 7
            if b < 128:
                return v

    def sleb(self):
        v, k = 0, 0
        while True:
            b = self.num(1)
            v |= (b & 127) << k
            k += 7
            if b < 128:
                return v - (1 << k) if b & 64 else v

    def text(self):
        e = self.data.index(b'\0', self.at)
        v = self.data[self.at:e].decode(errors='replace')
        self.at = e + 1
        return v

    def length(self):
        n = self.num(4)
        return (self.num(8), 8) if n == 0xffffffff else (n, 4)


def text_at(data, at):
    return Reader(data, at).text()


class Debug:
    def __init__(self, elf, root=None):
        self.elf, self.root, self.given, self.leans, self.sections = elf, root, set(), {}, {}
        for i, s in enumerate(elf.sec):
            name = elf.section(i)
            if name.startswith('.debug_') and s[1] != 8 and name not in self.sections:
                self.sections[name] = self.load(i, s)
        self.functions, self.rows, self.trouble, self.frames, self.aligns = {}, {}, '', {}, {}
        self.inlined, self.values, self.known, self.sums, self.folders, self.texts = {}, {}, {t[0] for t in elf.syms if t[0]}, {}, set(), {}
        if '.debug_info' in self.sections:
            try:
                self.info()
            except (Bad, ValueError, IndexError, KeyError, RecursionError, struct.error, zlib.error) as e:
                self.trouble = f'debug information not read: {e or type(e).__name__}'
        self.lines()

    def load(self, i, s):
        data = self.elf.b[s[4]:s[4] + s[5]]
        if s[2] & COMPRESSED:
            if struct.unpack_from('<I', data)[0] != 1:
                return b'', {}
            data = zlib.decompress(data[24:])
        data, where = bytearray(data), {}
        for off, (kind, sym, add) in self.elf.relocs.get(i, {}).items():
            _, _, section, value, _ = self.elf.syms[sym]
            n = {ABS64: 8, ABS32: 4}.get(kind)
            if n and off + n <= len(data):
                data[off:off + n] = ((value + add) % 2 ** (8 * n)).to_bytes(n, 'little')
                where[off] = section
        return bytes(data), where

    def part(self, name):
        return self.sections.get(name, (b'', {}))[0]

    def place(self, name, at, value):
        section = self.sections[name][1].get(at)
        if section is not None:
            return section, value
        if self.elf.kind != 1:
            for i, s in enumerate(self.elf.sec):
                if s[2] & 4 and s[3] <= value < s[3] + s[5]:
                    return i, value
        return None

    def abbrevs(self, at):
        r, out = Reader(self.part('.debug_abbrev'), at), {}
        while code := r.uleb():
            tag, kids, attrs = r.uleb(), r.num(1), []
            while True:
                a, form = r.uleb(), r.uleb()
                const = r.sleb() if form == 0x21 else None
                if not a and not form:
                    break
                attrs.append((a, form, const))
            out[code] = tag, kids, attrs
        return out

    def value(self, r, form, const, u):
        if form in (0x05, 0x06, 0x07, 0x0b):
            return r.num({0x05: 2, 0x06: 4, 0x07: 8, 0x0b: 1}[form])
        if form == 0x01:
            at = r.at
            return self.place('.debug_info', at, r.num(u['addr']))
        if form in (0x11, 0x12, 0x13, 0x14):
            return u['start'] + r.num({0x11: 1, 0x12: 2, 0x13: 4, 0x14: 8}[form])
        if form == 0x15:
            return u['start'] + r.uleb()
        if form == 0x10:
            return r.num(u['off'] if u['version'] > 2 else u['addr'])
        if form == 0x0e:
            return text_at(self.part('.debug_str'), r.num(u['off']))
        if form == 0x1f:
            return text_at(self.part('.debug_line_str'), r.num(u['off']))
        if form == 0x08:
            return r.text()
        if form == 0x17:
            return r.num(u['off'])
        if form == 0x19:
            return True
        if form == 0x21:
            return const
        if form == 0x0c:
            return bool(r.num(1))
        if form == 0x0d:
            return r.sleb()
        if form == 0x22:
            return 'loc', r.uleb()
        if form in (0x0f, 0x23):
            return r.uleb()
        if form in (0x18, 0x09):
            return r.take(r.uleb())
        if form in (0x0a, 0x03, 0x04):
            return r.take(r.num({0x0a: 1, 0x03: 2, 0x04: 4}[form]))
        if form in (0x1a, 0x25, 0x26, 0x27, 0x28):
            return 'str', r.uleb() if form == 0x1a else r.num(form - 0x24)
        if form in (0x1b, 0x29, 0x2a, 0x2b, 0x2c):
            return 'addr', r.uleb() if form == 0x1b else r.num(form - 0x28)
        if form == 0x1e:
            return r.take(16)
        if form == 0x20:
            r.take(8)
            return -1
        if form == 0x16:
            return self.value(r, r.uleb(), None, u)
        raise Bad(f'form {form:#x} is not known')

    def far(self, v, u):
        if not isinstance(v, tuple) or v[0] not in ('str', 'addr'):
            return v
        kind, k = v
        if kind == 'str':
            at = u.get('offsets', 2 * u['off'] if u['version'] > 4 else 0) + k * u['off']
            return text_at(self.part('.debug_str'), Reader(self.part('.debug_str_offsets'), at).num(u['off']))
        at = u.get('addrs', 8) + k * u['addr']
        return self.place('.debug_addr', at, Reader(self.part('.debug_addr'), at).num(u['addr']))

    def info(self):
        data, at = self.part('.debug_info'), 0
        self.dies, found, inner = {}, [], []
        while at < len(data):
            r = Reader(data, at)
            size, off = r.length()
            end = r.at + size
            u = {'start': at, 'off': off, 'version': r.num(2)}
            kind = r.num(1) if u['version'] > 4 else 1
            if u['version'] > 4:
                u['addr'], table = r.num(1), r.num(off)
            else:
                table, u['addr'] = r.num(off), r.num(1)
            if not 2 <= u['version'] <= 5:
                raise Bad(f'DWARF version {u["version"]} is not known')
            if kind in (4, 5):
                r.take(8)
            if kind in (2, 6):
                r.take(8 + off)
            table, above = self.abbrevs(table), []
            while r.at < end:
                here, code = r.at, r.uleb()
                if not code:
                    if above:
                        above.pop()
                    if not above:
                        break
                    continue
                tag, kids, attrs = table[code]
                raw = [(a, self.value(r, form, const, u)) for a, form, const in attrs]
                for a, v in raw:
                    if a == OFFSETS:
                        u['offsets'] = v
                    if a == 0x8c:
                        u['lists'] = v
                    if a == ADDRS:
                        u['addrs'] = v
                keep = {a: v for a, v in raw}
                keep['u'], keep['tag'], keep['kids'] = u, tag, []
                self.dies[here] = keep
                if tag == 0x11 and COMP_DIR in keep:
                    self.folders.add(self.far(keep[COMP_DIR], u))
                if tag not in (PARAM, 0x34, 0x0d) and NAME in keep:
                    self.known.add(self.far(keep[NAME], u))
                if tag == 0x28 and NAME in keep:
                    name, v = self.far(keep[NAME], u), keep.get(0x1c)
                    self.values[name] = v if isinstance(v, int) and self.values.get(name, v) == v else None
                if above:
                    self.dies[above[-1]]['kids'].append(here)
                if tag == SUBPROGRAM and LOW in keep:
                    found.append(here)
                if tag == 0x1d and LOW in keep and 0x59 in keep:
                    inner.append(here)
                if kids:
                    above.append(here)
                elif not above:
                    break
            at = end
        for here in found:
            d = self.dies[here]
            where = self.far(d[LOW], d['u'])
            if where:
                self.functions[where] = self.signature(d)
                self.frames[where] = border.frame(self, d)
        for here in inner:
            d = self.dies[here]
            where = self.far(d[LOW], d['u'])
            if where and isinstance(d.get(0x12), int):
                for at in range(where[1], where[1] + d[0x12], 4):
                    self.inlined[where[0], at] = d[0x59]
        self._collect_aligns()
        del self.dies

    def _align(self, at, deep=0):
        for _ in range(32):
            d = self.dies.get(at)
            if d is None or deep > 8:
                return 1
            a = d.get(0x88)
            if isinstance(a, int) and not isinstance(a, bool) and a > 0:
                return a
            if d['tag'] in (POINTER, REFERENCE, RVALUE):
                return 8
            if d['tag'] in (BASE, ENUM):
                n = self.get(d, SIZE)
                return n if n in (1, 2, 4, 8, 16) else 1
            if d['tag'] in (STRUCT, UNION):
                kids = [self.dies[k] for k in d['kids'] if k in self.dies and self.dies[k]['tag'] == 0x0d]
                n = max((self._align(k.get(TYPE), deep + 1) for k in kids), default=1)
                size = self.get(d, SIZE)
                return n if (
                    isinstance(size, int) and not isinstance(size, bool) and size % n == 0
                    and all(isinstance(k.get(0x38, 0), int) and not isinstance(k.get(0x38, 0), bool)
                            and k.get(0x38, 0) % self._align(k.get(TYPE), deep + 1) == 0 for k in kids)
                ) else 1
            at = d.get(TYPE)
        return 1

    def _collect_aligns(self):
        # Preserve struct, union, and typedef alignments before dropping self.dies.
        said = {}
        for at, d in self.dies.items():
            if d['tag'] in (STRUCT, UNION, 0x16) and (d['tag'] == 0x16 or d['kids']):
                name = self.get(d, NAME)
                if name:
                    said.setdefault(name, set()).add(self._align(at))
        self.aligns = {name: min(vals) for name, vals in said.items() if vals}

    def get(self, d, a):
        seen = 0
        while d is not None and seen < 8:
            if a in d:
                return self.far(d[a], d['u'])
            d = self.dies.get(d.get(ORIGIN, d.get(SPEC)))
            seen += 1
        return None

    def places(self, d):
        v, u = d.get(0x02), d['u']
        if isinstance(v, tuple) and v[0] == 'loc':
            base = u.get('lists', 12)
            v = base + Reader(self.part('.debug_loclists'), base + v[1] * u['off']).num(u['off'])
        if isinstance(v, bytes):
            return [v]
        if not isinstance(v, int) or isinstance(v, bool):
            return []
        out = []
        if u['version'] < 5:
            r = Reader(self.part('.debug_loc'), v)
            while (a := (r.num(u['addr']), r.num(u['addr']))) != (0, 0):
                if a[0] != 2 ** (8 * u['addr']) - 1:
                    out.append(r.take(r.num(2)))
            return out
        r = Reader(self.part('.debug_loclists'), v)
        while kind := r.num(1):
            if kind in (1, 2, 3):
                r.uleb(), kind > 1 and r.uleb()
            elif kind == 4:
                r.uleb(), r.uleb()
            elif kind in (6, 7, 8):
                r.num(u['addr']), kind > 6 and (r.num(u['addr']) if kind == 7 else r.uleb())
            elif kind != 5:
                raise Bad(f'location list entry {kind} is not known')
            if kind in (2, 3, 4, 5, 7, 8):
                out.append(r.take(r.uleb()))
        return out

    def producer(self, d):
        return next((str(self.far(u.get(0x25, ''), u['u'])) for at, u in self.dies.items() if at >= d['u']['start'] and u['tag'] == 0x11), '')

    def calls(self, section, value, n):
        rel = self.elf.relocs.get(section, {})
        return [(i, self.elf.syms[rel[value + 4 * i][1]][0]) for i in range(n) if value + 4 * i in rel and rel[value + 4 * i][0] == 283]

    def touched(self, section, value, n):
        elf = self.elf
        code = {(t[2], t[3]): t[4] for t in elf.syms if t[1] == 2 and t[4]}

        def aim(section, at):
            r, w = elf.relocs.get(section, {}).get(at), int.from_bytes(elf.data(section, at, 4), 'little')
            if r:
                return (elf.syms[r[1]][2], elf.syms[r[1]][3] + r[2]) if r[0] in (282, 283) else None
            return section, at + 4 * ((w & 0x3ffffff ^ 0x2000000) - 0x2000000)

        def below(place):
            seen, todo, out = set(), [place], 0
            while todo:
                p = todo.pop()
                if p in seen:
                    continue
                seen.add(p)
                if p not in code:
                    return border.CALLED
                for at in range(p[1], p[1] + code[p], 4):
                    w = int.from_bytes(elf.data(p[0], at, 4), 'little')
                    if w >> 25 == 0b1101011 and w >> 21 & 15 != 2:
                        return border.CALLED
                    if w >> 26 == 0b100101 or w >> 26 == 0b000101 and not p[1] <= at + 4 * ((w & 0x3ffffff ^ 0x2000000) - 0x2000000) < p[1] + code[p] or w >> 26 == 0b000101 and at in elf.relocs.get(p[0], {}):
                        todo.append(aim(p[0], at))
                    elif (g := border.goes(w, 0)) and any(not p[1] <= at + 4 * t < p[1] + code[p] for t in g[0]):
                        return border.CALLED
                    else:
                        out |= border.writes(w)
            return out | border.VEILED
        out = {}
        for i in range(n):
            if int.from_bytes(elf.data(section, value + 4 * i, 4), 'little') >> 26 == 0b100101:
                out[i] = below(aim(section, value + 4 * i))
        return out

    def source(self, path):
        if path not in self.texts:
            full = path if os.path.isabs(path) or len(self.folders) != 1 else os.path.join(*self.folders, path)
            text = source.load(full, self.sums.get(path), self.elf.path) if os.path.isabs(full) else None
            if text is None and (full := self.moved(path)):
                text = source.load(full, self.sums.get(path))
                self.given |= {path} if text else set()
            self.texts[path] = text
        return self.texts[path]

    def moved(self, path):
        if not self.root or len(self.folders) != 1:
            return None
        rel = os.path.relpath(path, *self.folders) if os.path.isabs(path) else os.path.normpath(path)
        return None if rel.split(os.sep)[0] in ('..', '.') else os.path.join(self.root, rel)

    def kids(self, d):
        seen = 0
        while d is not None and seen < 8:
            l = [self.dies[k] for k in d['kids'] if self.dies[k]['tag'] in (PARAM, MORE)]
            if l:
                return l
            d = self.dies.get(d.get(ORIGIN, d.get(SPEC)))
            seen += 1
        return []

    def signature(self, d):
        kids = self.kids(d)
        args = [('...' if k['tag'] == MORE else self.type(self.get(k, TYPE))) for k in kids]
        return {self.get(d, NAME), self.get(d, LINKAGE)} - {None}, args, self.type(self.get(d, TYPE)), self.kept(d, kids)

    def kept(self, d, kids):
        rule, start = self.get(d, CONVENTION), self.far(d[LOW], d['u'])
        if rule in (None, 1) and self.producer(d).startswith('GNU '):
            return True
        first = self.dies.get(d.get(ORIGIN, d.get(SPEC)))
        same = first is None or [self.get(k, NAME) for k in self.kids(first)] == [self.get(k, NAME) for k in kids]
        return rule not in (None, 1), [self.arrives(k, start) for k in kids if k['tag'] == PARAM] if same else []

    def arrives(self, k, start):
        try:
            return self.entry(k, start)
        except (Bad, ValueError, IndexError, KeyError, struct.error):
            return None

    def entry(self, k, start):
        v, u = k.get(0x02), k['u']
        if isinstance(v, tuple) and v[0] == 'loc':
            at = u.get('lists', 12)
            v = at + Reader(self.part('.debug_loclists'), at + v[1] * u['off']).num(u['off'])
        if isinstance(v, int) and not isinstance(v, bool):
            v = self.first(v, u, start)
        if not isinstance(v, bytes) or not v:
            return None
        if v[0] == 0x91 or v[0] == 0x8f:
            return 'frame'
        if len(v) == 1 and 0x50 <= v[0] < 0x6f:
            return 'x', v[0] - 0x50
        r = Reader(v, 1)
        n = r.uleb() - 64 if v[0] == 0x90 else -1
        return ('d', n) if 0 <= n < 32 and r.at == len(v) else None

    def first(self, at, u, start):
        top = next((d for a, d in self.dies.items() if a >= u['start'] and d['tag'] == 0x11), {})
        base, low = self.far(top[LOW], u) if LOW in top else None, None
        name, size = '.debug_loc' if u['version'] < 5 else '.debug_loclists', u['addr']
        r = Reader(self.part(name), at)

        def fixed():
            return self.place(name, r.at, r.num(size))

        def far():
            return self.far(('addr', r.uleb()), u)

        def near(n):
            return base and (base[0], base[1] + n)
        if u['version'] < 5:
            while True:
                at, a, b = r.at, r.num(size), r.num(size)
                if a == 2 ** (8 * size) - 1:
                    base = self.place(name, at + size, b)
                elif (a, b) == (0, 0) and at not in self.sections[name][1]:
                    return None
                else:
                    low = self.place(name, at, a) if at in self.sections[name][1] or base is None else near(a)
                    return r.take(r.num(2)) if low == start else None
        while kind := r.num(1):
            if kind == 1:
                base = far()
            elif kind == 6:
                base = fixed()
            elif kind in (2, 3):
                low, _ = far(), r.uleb()
            elif kind == 4:
                low, _ = near(r.uleb()), r.uleb()
            elif kind in (7, 8):
                low, _ = fixed(), r.num(size) if kind == 7 else r.uleb()
            else:
                return None
            if kind not in (1, 6):
                return r.take(r.uleb()) if low == start else None
        return None

    def type(self, at):
        for _ in range(32):
            if at is None:
                return 'void'
            d = self.dies.get(at)
            if d is None:
                return 'a type of another file'
            if d['tag'] not in SAME:
                break
            at = d.get(TYPE)
        else:
            return 'an endless type'
        tag, name, size = d['tag'], self.get(d, NAME), self.get(d, SIZE)
        if tag == BASE:
            how = d.get(ENCODING)
            if size in (1, 2, 4, 8) and how in SIGNED | UNSIGNED:
                return f'{"i" if how in SIGNED else "u"}{8 * size}'
            return {4: 'f32', 8: 'f64'}.get(size, str(name)) if how == FLOAT else str(name or f'base type {how}')
        if tag == ENUM:
            inner = self.type(d[TYPE]) if TYPE in d else 'u32'
            return inner if size in (None, 1, 2, 4, 8) and inner[1:] == str(8 * (size or 4)) else f'enum {name or ""}'.strip()
        if tag in (POINTER, REFERENCE, RVALUE):
            to = self.dies.get(d.get(TYPE))
            for _ in range(32):
                if to is None or to['tag'] not in SAME:
                    break
                to = self.dies.get(to.get(TYPE))
            if to is None:
                return {'ptr': 'void'}
            if to['tag'] in (BASE, ENUM):
                return {'ptr': self.type(d[TYPE])}
            word = {POINTER: 'pointer', REFERENCE: 'pointer', RVALUE: 'pointer', STRUCT: 'struct', CLASS: 'class', UNION: 'union', ARRAY: 'array', 0x15: 'function'}.get(to['tag'], 'something')
            return {'ptr': ' '.join(x for x in (word, self.get(to, NAME)) if x)}
        word = {STRUCT: 'struct', CLASS: 'class', UNION: 'union', ARRAY: 'array'}.get(tag, f'type {tag:#x}')
        return ' '.join(x for x in (word, name) if x)

    def lines(self):
        data, at = self.part('.debug_line'), 0
        while at < len(data):
            r = Reader(data, at)
            try:
                size, off = r.length()
                at = r.at + size
                self.program(r, off, at)
            except (Bad, ValueError, IndexError, KeyError, struct.error) as e:
                self.trouble = self.trouble or f'line table not read: {e or type(e).__name__}'
                if not r.at:
                    return
        for l in self.rows.values():
            l.sort(key=lambda x: x[0])

    def names(self, r, off, dirs=()):
        form, out = [], []
        for _ in range(r.num(1)):
            form.append((r.uleb(), r.uleb()))
        u = {'off': off, 'addr': 8, 'version': 5, 'start': 0}
        for _ in range(r.uleb()):
            row = {a: self.value(r, f, None, u) for a, f in form}
            v = row.get(1, '')
            v = v if isinstance(v, str) else ''
            here = os.path.join(dirs[row.get(2, 0)], v) if row.get(2, 0) < len(dirs) else v
            if isinstance(row.get(5), bytes):
                self.sums[here] = row[5]
            out.append(here)
        return out

    def program(self, r, off, end):
        version = r.num(2)
        if not 2 <= version <= 5:
            raise Bad(f'line table of version {version}')
        if version > 4:
            r.take(2)
        size = r.num(off)
        start = r.at + size
        least = r.num(1)
        if version > 3:
            r.num(1)
        r.num(1)
        base, span, first = r.sint(1), r.num(1), r.num(1)
        lens = [0] + [r.num(1) for _ in range(first - 1)]
        if version > 4:
            files = self.names(r, off, self.names(r, off))
        else:
            dirs, files = [''], ['']
            while name := r.text():
                dirs.append(name)
            while name := r.text():
                k, _, _ = r.uleb(), r.uleb(), r.uleb()
                files.append(os.path.join(dirs[k], name) if k < len(dirs) else name)
        r.at = start
        section, addr, file, line, run, col = None, 0, 1, 1, [], 0

        def put():
            path = files[file] if 0 <= file < len(files) else ''
            run.append((addr, os.path.basename(path), line, path, col))
        while r.at < end:
            op = r.num(1)
            if op >= first:
                addr += (op - first) // span * least
                line += base + (op - first) % span
                put()
            elif op == 0:
                size = r.uleb()
                then = r.at + size
                sub = r.num(1)
                if sub == 1:
                    if section is not None:
                        self.rows.setdefault(section, []).extend([*run, (addr, None, 0, '', 0)])
                    section, addr, file, line, run, col = None, 0, 1, 1, [], 0
                elif sub == 2:
                    at = r.at
                    section, addr = self.place('.debug_line', at, r.num(size - 1)) or (None, 0)
                elif sub == 3 and version < 5:
                    files.append(r.text())
                r.at = then
            elif op == 1:
                put()
            elif op == 2:
                addr += r.uleb() * least
            elif op == 3:
                line += r.sleb()
            elif op == 4:
                file = r.uleb()
            elif op == 5:
                col = r.uleb()
            elif op == 8:
                addr += (255 - first) // span * least
            elif op == 9:
                addr += r.num(2)
            else:
                for _ in range(lens[op]):
                    r.uleb()

    def row(self, section, at):
        rows, lo = self.rows.get(section, []), 0
        hi = len(rows)
        while lo < hi:
            mid = (lo + hi) // 2
            if rows[mid][0] <= at:
                lo = mid + 1
            else:
                hi = mid
        same = lo - 1
        while same >= 0 and rows[same][1] is None and same > 0 and rows[same - 1][0] == rows[same][0] and rows[same - 1][1] is not None:
            same -= 1
        return rows[same] if same >= 0 and rows[same][1] else None

    def position(self, section, at):
        r = self.row(section, at)
        return (r[3], r[2], r[4]) if r and r[2] > 0 else ('', 0, 0)

    def line(self, section, at):
        r = self.row(section, at)
        if r and r[2] < 1 and (section, at) in self.inlined:
            return f'{r[1]}:{self.inlined[section, at]}'
        return f'{r[1]}:{r[2]}' if r and r[2] > 0 else ''
