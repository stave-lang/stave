import os, struct, zlib

ABS64, ABS32 = 257, 258
COMPRESSED = 0x800
SUBPROGRAM, PARAM, MORE = 0x2e, 0x05, 0x18
BASE, POINTER, REFERENCE, RVALUE, STRUCT, UNION, CLASS, ARRAY, ENUM = 0x24, 0x0f, 0x10, 0x42, 0x13, 0x17, 0x02, 0x01, 0x04
SAME = {0x16, 0x26, 0x35, 0x37, 0x47}
NAME, SIZE, STMT, LOW, COMP_DIR, ORIGIN, ENCODING, SPEC, TYPE, LINKAGE, OFFSETS, ADDRS = 0x03, 0x0b, 0x10, 0x11, 0x1b, 0x31, 0x3e, 0x47, 0x49, 0x6e, 0x72, 0x73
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
    def __init__(self, elf):
        self.elf, self.sections = elf, {}
        for i, s in enumerate(elf.sec):
            name = elf.section(i)
            if name.startswith('.debug_') and s[1] != 8 and name not in self.sections:
                self.sections[name] = self.load(i, s)
        self.functions, self.rows, self.trouble = {}, {}, ''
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
        if form in (0x0f, 0x22, 0x23):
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
        self.dies, found = {}, []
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
                    if a == ADDRS:
                        u['addrs'] = v
                keep = {a: v for a, v in raw}
                keep['u'], keep['tag'], keep['kids'] = u, tag, []
                self.dies[here] = keep
                if above:
                    self.dies[above[-1]]['kids'].append(here)
                if tag == SUBPROGRAM and LOW in keep:
                    found.append(here)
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
        del self.dies

    def get(self, d, a):
        seen = 0
        while d is not None and seen < 8:
            if a in d:
                return self.far(d[a], d['u'])
            d = self.dies.get(d.get(ORIGIN, d.get(SPEC)))
            seen += 1
        return None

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
        return {self.get(d, NAME), self.get(d, LINKAGE)} - {None}, args, self.type(self.get(d, TYPE))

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

    def names(self, r, off):
        form, out = [], []
        for _ in range(r.num(1)):
            form.append((r.uleb(), r.uleb()))
        u = {'off': off, 'addr': 8, 'version': 5, 'start': 0}
        for _ in range(r.uleb()):
            row = {a: self.value(r, f, None, u) for a, f in form}
            v = row.get(1, '')
            out.append((v if isinstance(v, str) else '', row.get(2, 0)))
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
            self.names(r, off)
            files = [n for n, _ in self.names(r, off)]
        else:
            while r.text():
                pass
            files = ['']
            while name := r.text():
                r.uleb(), r.uleb(), r.uleb()
                files.append(name)
        r.at = start
        section, addr, file, line, run = None, 0, 1, 1, []

        def put():
            name = os.path.basename(files[file]) if 0 <= file < len(files) else ''
            run.append((addr, name, line))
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
                        self.rows.setdefault(section, []).extend([*run, (addr, None, 0)])
                    section, addr, file, line, run = None, 0, 1, 1, []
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
            elif op == 8:
                addr += (255 - first) // span * least
            elif op == 9:
                addr += r.num(2)
            else:
                for _ in range(lens[op]):
                    r.uleb()

    def line(self, section, at):
        rows, lo, hi = self.rows.get(section, []), 0, 0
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
        if same < 0 or not rows[same][1] or rows[same][2] < 1:
            return ''
        return f'{rows[same][1]}:{rows[same][2]}'
