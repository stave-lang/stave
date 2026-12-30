#!/usr/bin/env python3
import os, struct, sys, tempfile, zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path[:0] = [os.path.join(HERE, '..', '..', 'A64Run'), os.path.join(HERE, '..', '..', 'A64Stave')]
import objects, outside, reads

ABS64, ABS32 = 257, 258
UDIV, LSL, RET = 0x1ac10800, 0x9ac12000, 0xd65f03c0
CU, SUB, PARAM, BASE, PTR, TYPEDEF, CONST, STRUCT, ENUM, MORE = 0x11, 0x2e, 5, 0x24, 0x0f, 0x16, 0x26, 0x13, 4, 0x18
NAME, SIZE, STMT, LOW, HIGH, ORIGIN, ENC, TYPE, OFFSETS, ADDRS = 3, 0x0b, 0x10, 0x11, 0x12, 0x31, 0x3e, 0x49, 0x72, 0x73
ADDR, DATA1, DATA4, STRING, STRP, REF4, SECOFF, STRX1, ADDRX, CONSTANT, LINE_STRP, EXPR = 1, 0x0b, 6, 8, 0x0e, 0x13, 0x17, 0x25, 0x1b, 0x21, 0x1f, 0x18
LOC, PRODUCER, RULE = 2, 0x25, 0x36


def uleb(v):
    out = b''
    while True:
        v, b = v >> 7, v & 127
        out += bytes([b | (128 if v else 0)])
        if not v:
            return out


class Words:
    def __init__(self):
        self.data, self.at = b'', {}

    def add(self, s):
        if s not in self.at:
            self.at[s] = len(self.data)
            self.data += s.encode() + b'\0'
        return self.at[s]


def dies(version, cut=None):
    five = version == 5
    name = (NAME, STRX1 if five else STRP)
    low = (LOW, ADDRX if five else ADDR)
    base = [('u32', 7, 4), ('i8', 6, 1), ('u16', 7, 2), ('f64', 4, 8), ('f32', 4, 4), ('bool', 2, 1), ('big', 7, 16)]
    out = [('cu', CU, [(STMT, SECOFF, 0)] + ([(OFFSETS, SECOFF, 8), (ADDRS, SECOFF, 8)] if five else []), None)]
    out += [(n, BASE, [(*name, n), (ENC, DATA1, e), (SIZE, DATA1, z)], 'cu') for n, e, z in base]
    out += [('c', CONST, [(TYPE, REF4, 'u32')], 'cu'), ('size', TYPEDEF, [(*name, 'size'), (TYPE, REF4, 'c')], 'cu'), ('p', PTR, [(TYPE, REF4, 'c')], 'cu'),
            ('pv', PTR, [], 'cu'), ('s', STRUCT, [(*name, 'pair'), (SIZE, DATA1, 8)], 'cu'), ('e', ENUM, [(TYPE, REF4, 'u32'), (SIZE, DATA1, 4)], 'cu')]
    out += [('f', ENUM, [(TYPE, REF4, 'u32'), (SIZE, DATA1, 4)], 'cu')] + [(f'{on}{n}', 0x28, [(*name, n), (0x1c, DATA1, v)], on) for on, n, v in (('e', 'AT', 2), ('e', 'TOP', 3), ('f', 'AT', 6), ('f', 'TOP', 3))]

    def fn(n, at, ret, *args):
        rows = [(n, SUB, [(*name, n), (*low, at), (HIGH, DATA4, 8)] + ([(TYPE, REF4, ret)] if ret else []), 'cu')]
        return rows + [(f'{n}{k}', MORE if a == '...' else PARAM, [] if a == '...' else [(TYPE, REF4, a)], n) for k, a in enumerate(args)]
    if cut:
        out[0][2].append((PRODUCER, STRING, cut['by']))
        rows = fn('div', 0, 'u32', 'i8', 'bool', 'u16')
        rows[0][2].extend([(RULE, DATA1, 3)] if cut.get('marked') else [])
        for row, at in zip(rows[1:], cut['places']):
            row[2].extend([(LOC, SECOFF, 0) if at == 'list' else (LOC, EXPR, bytes([at]))] if at else [])
        return out + rows
    out += fn('div', 0, 'u32', 'u32', 'size') + fn('sh', 8, 'e', 'i8', 'bool', 'u16', 'f64') + fn('ptr', 16, None, 'p', 'pv') + fn('odd', 24, 'f32', 's', 'big', '...')
    return out + [('was', SUB, [(*name, 'was'), (TYPE, REF4, 'u32')], 'cu'), ('was0', PARAM, [(TYPE, REF4, 'u32')], 'was'), ('now', SUB, [(ORIGIN, REF4, 'was'), (*low, 32), (HIGH, DATA4, 8)], 'cu')]


def info(version, strings, fault, cut=None):
    abbrev, body, rel, patch, where, codes = b'', b'', [], [], {}, {}
    rows, addrs, names = dies(version, cut), [], []
    head = 12 if version == 5 else 11

    def write(row, depth):
        nonlocal abbrev, body
        key, tag, attrs, _ = row
        kids = [r for r in rows if r[3] == key]
        shape = (tag, bool(kids), tuple((a, f) for a, f, _ in attrs))
        if shape not in codes:
            codes[shape] = len(codes) + 1
            abbrev += uleb(codes[shape]) + uleb(tag) + bytes([bool(kids)]) + b''.join(uleb(a) + uleb(f if fault != 'form' or f != DATA4 else 0x7f) for a, f, _ in attrs) + b'\0\0'
        where[key] = head + len(body)
        body += uleb(codes[shape])
        for a, f, v in attrs:
            at = head + len(body)
            if f == DATA1:
                body += bytes([v])
            elif f == ADDR:
                rel.append((at, ABS64, 1, v))
                body += bytes(8)
            elif f == ADDRX:
                addrs.append(v)
                body += uleb(len(addrs) - 1)
            elif f == STRX1:
                names.append(strings.add(v))
                body += bytes([len(names) - 1])
            elif f == STRP:
                rel.append((at, ABS32, 2, strings.add(v)))
                body += bytes(4)
            elif f == REF4:
                patch.append((len(body), v))
                body += bytes(4)
            elif f == STRING:
                body += v.encode() + b'\0'
            elif f == EXPR:
                body += uleb(len(v)) + v
            else:
                body += struct.pack('<I', v)
        for k in kids:
            write(k, depth + 1)
        if kids:
            body += b'\0'
    write(rows[0], 0)
    body = bytearray(body)
    for at, key in patch:
        struct.pack_into('<I', body, at, where[key])
    number = 9 if fault == 'version' else version
    top = struct.pack('<IHBBI', head - 4 + len(body), number, 1, 8, 0) if version == 5 else struct.pack('<IHIB', head - 4 + len(body), number, 0, 8)
    data = top + bytes(body)
    return abbrev + b'\0', data[:-9] if fault == 'short' else data, rel, names, addrs


def lines(version, extra):
    if version == 5:
        text = lambda s: extra.add(s)
        rows = lambda l: bytes([2]) + uleb(1) + uleb(LINE_STRP) + uleb(2) + uleb(DATA1) + uleb(len(l)) + b''.join(struct.pack('<IB', text(s), d) for s, d in l)
        names = bytes([1]) + uleb(1) + uleb(LINE_STRP) + uleb(1) + struct.pack('<I', text('/home')) + rows([('one.c', 0), ('dir/two.c', 0)])
    else:
        names = b'inc\0\0one.c\0\0\0\0dir/two.c\0\1\0\0\0'
    first = 0 if version == 5 else 1
    lens = bytes([0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1])
    program = b'\0' + uleb(9) + b'\2'
    hole = len(program)
    program += bytes(8) + b'\4' + uleb(first) + b'\3' + uleb(6) + b'\1'
    program += bytes([13 + (3 + 5) + 14 * 4]) + b'\4' + uleb(first + 1) + b'\3' + uleb(9) + b'\2' + uleb(4) + b'\1' + b'\2' + uleb(24) + b'\3\x1c\1' + b'\2' + uleb(8) + b'\0\1\1'
    middle = bytes([1, 1, 1, 256 - 5, 14, 13]) + lens + names
    before = (struct.pack('<H', 5) + bytes([8, 0])) if version == 5 else struct.pack('<H', version)
    body = before + struct.pack('<I', len(middle)) + middle
    return struct.pack('<I', len(body) + len(program)) + body + program, 4 + len(body) + hole


def make(version, fault='', packed=False, cut=None):
    strings, extra = Words(), Words()
    abbrev, data, rel, names, addrs = info(version, strings, fault, cut)
    line, hole = lines(version, extra)
    code = struct.pack('<10I', UDIV, RET, LSL, RET, UDIV, RET, UDIV, RET, UDIV, RET)
    syms = [('', 0, 0, 0, 0), ('', 3, 1, 0, 0), ('', 3, 'str', 0, 0)] + [(n, 0x12, 1, at, 8) for n, at in (('div', 0), ('sh', 8), ('ptr', 16), ('odd', 24), ('was.isra.0', 32))]
    syms = [('div', 0x12 if cut.get('seen') else 2, *s[2:]) if s[0] == 'div' else s for s in syms if s[1] != 0x12 or s[0] == 'div'] if cut else syms
    secs = [('', 0, 0, b'', []), ('.text', 1, 6, code, []), ('.debug_abbrev', 1, 0, abbrev, []), ('.debug_info', 1, 0, data, rel), ('.debug_line', 1, 0, line, [(hole, ABS64, 1, 0)]),
            ('.debug_str', 1, 0, strings.data, [])]
    if cut and 'list' in cut['places']:
        secs.append(('.debug_loc', 1, 0, struct.pack('<QQH', 0, 4, 1) + b'\x50' + bytes(16), [(0, ABS64, 1, 0), (8, ABS64, 1, 4)]))
    if version == 5:
        secs += [('.debug_line_str', 1, 0, extra.data, []), ('.debug_addr', 1, 0, struct.pack('<IHBB', 4 + 8 * len(addrs), 5, 8, 0) + bytes(8 * len(addrs)), [(8 + 8 * k, ABS64, 1, v) for k, v in enumerate(addrs)]),
                 ('.debug_str_offsets', 1, 0, struct.pack('<IHH', 4 + 4 * len(names), 5, 0) + bytes(4 * len(names)), [(8 + 4 * k, ABS32, 2, v) for k, v in enumerate(names)])]
    if fault == 'stripped':
        secs = secs[:2]
    index = {s[0]: k for k, s in enumerate(secs)}
    if packed:
        secs = [(n, t, 0x800, struct.pack('<IIQQ', 1, 0, len(b), 1) + zlib.compress(b), r) if n.startswith('.debug_') else (n, t, f, b, r) for n, t, f, b, r in secs]
    count = len(secs)
    late = [(k, r) for k, (_, _, _, _, r) in enumerate(secs) if r]
    table = Words()
    table.add('')
    tab = b''.join(struct.pack('<IBBHQQ', table.add(n), i, 0, index.get('.debug_str', 0) if x == 'str' else x, v, z) for n, i, x, v, z in syms)
    rows = [(n, t, f, b, 0, 0, 0) for n, t, f, b, _ in secs]
    rows += [('.symtab', 2, 0, tab, count + 1, 3, 24), ('.strtab', 3, 0, table.data, 0, 0, 0)]
    rows += [('.rela' + secs[k][0], 4, 0, b''.join(struct.pack('<QQq', at, sym << 32 | kind, add) for at, kind, sym, add in r), count, k, 24) for k, r in late]
    heads = Words()
    for n, *_ in rows:
        heads.add(n)
    heads.add('.shstrtab')
    rows.append(('.shstrtab', 3, 0, heads.data, 0, 0, 0))
    body, table = b'', b''
    for name, kind, flags, b, link, more, ent in rows:
        body += bytes(-len(body) % 16)
        table += struct.pack('<IIQQQQIIQQ', heads.at[name], kind, flags, 0, 64 + len(body), len(b), link, more, 1, ent)
        body += b
    head = b'\x7fELF\2\1\1' + bytes(9) + struct.pack('<HHIQQQIHHHHHH', 1, 183, 1, 0, 0, 64 + len(body), 0, 64, 0, 0, 64, len(rows), len(rows) - 1)
    return head + body + table


SAID = {'div': (('u32', 'u32'), 'u32'), 'sh': (('i8', 'u8', 'u16', 'f64'), 'u32'), 'was.isra.0': (('u32', 'u32'), 'u32')}
WHY = {'ptr': 'ptr: the signature has a type that is not lifted: pointer to u32, pointer to void, result void',
       'odd': 'odd: the signature has a type that is not lifted: ..., big, struct pair, result f32'}
AT = {('div', 0): 'one.c:7', ('div', 4): 'one.c:10', ('sh', 0): 'two.c:19', ('sh', 4): 'two.c:19', ('odd', 0): 'two.c:19', ('was.isra.0', 0): 'two.c:47', ('was.isra.0', 4): 'two.c:47'}

GONE, ALL, LEFT = (None, 0x50, 0x51), ('i8', 'u8', 'u16'), ('u8', 'u16')
CUT = [('the first argument is gone', 4, {'places': GONE}, LEFT), ('the first argument is gone', 5, {'places': GONE}, LEFT), ('the first argument is gone, a list of places', 4, {'places': (None, 'list', 0x51)}, LEFT),
       ('each argument in its register', 5, {'places': (0x50, 0x51, 0x52)}, ALL), ('a function that others see', 5, {'places': GONE, 'seen': True}, ALL), ('a function that the compiler marks', 4, {'places': GONE, 'seen': True, 'marked': True}, LEFT),
       ('gcc gives a changed function another name', 4, {'places': GONE, 'by': 'GNU C17'}, ALL)]


def main():
    wrong = 0

    def same(what, got, want):
        nonlocal wrong
        if got != want:
            wrong += 1
            print(f'{what}: wanted {want}, got {got}')
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, 't.o')

        def read(data, sigs=None):
            with open(path, 'wb') as f:
                f.write(data)
            return objects.collect([path], [], [], True, sigs, None, None)
        for version, packed in ((4, False), (5, False), (4, True), (5, True)):
            what = f'version {version}{", packed" if packed else ""}'
            program, wanted, order, refused = read(make(version, packed=packed))
            same(what, {n: v[4] for n, v in order.items()}, SAID)
            same(what, refused, WHY)
            same(what, {k: program.line(wanted[k[0]], k[1]) for k in AT}, AT)
            same(what + ' enum values', objects.Object(path).debug.values, {'AT': None, 'TOP': 3})
            same(what + ' request', [outside.request(program, wanted[n]) for n in ('ptr', 'odd', 'div')],
                 [f'fn old_ptr x 2 p4 p1 0 {UDIV:x} {RET:x}', None, f'fn old_div w 2 w w 0 {UDIV:x} {RET:x}'])
        sigs = os.path.join(d, 's.json')
        with open(sigs, 'w') as f:
            f.write('{"functions": [{"name": "div", "args": ["u64", "u64"], "ret": "u64"}]}')
        same('--sigs wins', read(make(5), sigs)[2]['div'][4], (('u64', 'u64'), 'u64'))
        for name, want in (('t.o', (('u64', 'u64'), 'u64')), ('other.o', SAID['div'])):
            with open(sigs, 'w') as f:
                f.write(f'{{"functions": [{{"name": "div", "object": "{name}", "args": ["u64", "u64"], "ret": "u64"}}]}}')
            same(f'--sigs for {name}', read(make(5), sigs)[2]['div'][4], want)
        for what, version, cut, want in CUT:
            got = read(make(version, cut={'by': 'clang', **cut}))[2]
            same(f'{what} {version}', got['div'][4] if 'div' in got else None, (want, 'u32'))
        code = struct.pack('<4I', UDIV, 0x14000100, LSL, RET)
        same('jump to another function', reads.entry_reads(code, {1: [(reads.GP, 0, 32), (reads.GP, 2, 64)]}), {(reads.GP, 0): 32, (reads.GP, 1): 32, (reads.GP, 2): 64})
        same('call', reads.entry_reads(struct.pack('<4I', UDIV, 0x94000100, LSL, RET), {1: [(reads.GP, 2, 64)]}), {(reads.GP, 0): 32, (reads.GP, 1): 64, (reads.GP, 2): 64})
        for t, want in [({'ptr': 'u32', 'len': 1}, 'p4@1'), ({'ptr': 'u8', 'count': 10}, 'p1*10'), ({'ptr': {'ptr': 'u8'}}, 'p8'), ({'ptr': 'struct pair', 'len': 1}, None), ('struct pair', None), ('f64', 'd')]:
            same(f'argument {t}', outside.argument(t), want)
        program, wanted, order, refused = read(make(4, 'stripped'))
        same('stripped', ([n for n in order], sorted(set(refused.values()))[:1], program.line(wanted['div'], 0)), ([], ['div: no signature'], ''))
        for fault in ('version', 'form', 'short'):
            for version in (4, 5):
                program, wanted, order, refused = read(make(version, fault))
                same(f'{fault} {version}', (list(order), refused['div'].startswith('div: no signature, debug information not read')), ([], True))
    print(f'debug: {wrong} wrong')
    raise SystemExit(1 if wrong else 0)


if __name__ == '__main__':
    main()
