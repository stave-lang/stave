#!/usr/bin/env python3
import base64, json, os, struct, sys, tempfile, zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, '..', '..', 'A64Run'), os.path.join(HERE, '..', '..', 'A64Stave')]
import lift, objects, safety, statics

ADRP, ADD, LDST64, LDST128, CALL, JUMP = 275, 277, 286, 299, 283, 282
RET, LDR_D1, LDR_D2, LDR_X1, LDR_Q1, ADD_X0 = 0xd65f03c0, 0xfd400001, 0xfd400002, 0xf9400001, 0x3dc00001, 0x91000000
PAGE0, PAGE1 = 0x90000000, 0x90000001
LOCAL, GLOBAL, WEAK, UNIQUE = 0, 1, 2, 10
RO, RW = 2, 3


def table(names):
    out, at = b'\0', {'': 0}
    for n in names:
        if n not in at:
            at[n] = len(out)
            out += n.encode() + b'\0'
    return out, at


def elf(words, data, relocs, symbols, moved=()):
    syms = [('', 0, 0, 0, 0), ('f', 0x12, 1, 0, 4 * len(words))] + symbols
    rel = b''.join(struct.pack('<QQq', 4 * i, (s + 2) << 32 | k, a) for i, k, s, a in relocs)
    late = b''.join(struct.pack('<QQq', o, 1 << 32 | 257, 0) for o in moved)
    names, at = table([s[0] for s in syms])
    tab = b''.join(struct.pack('<IBBHQQ', at[n], i, 0, x, v, z) for n, i, x, v, z in syms)
    secs = [('', 0, 0, b'', 0, 0, 0, 0), ('.text', 1, 6, struct.pack(f'<{len(words)}I', *words), 0, 0, 4, 0)]
    secs += [(n, 1, fl, b, 0, 0, al, *(ent or [0])) for n, fl, b, al, *ent in data]
    n = len(secs)
    secs += [('.rela.text', 4, 0, rel, n + 1, 1, 8, 24), ('.symtab', 2, 0, tab, n + 2, 1, 8, 24), ('.strtab', 3, 0, names, 0, 0, 1, 0)]
    if moved:
        secs.append(('.rela.rodata', 4, 0, late, n + 1, 2, 8, 24))
    heads, hat = table([s[0] for s in secs] + ['.shstrtab'])
    secs.append(('.shstrtab', 3, 0, heads, 0, 0, 1, 0))
    body, rows = b'', b''
    for name, kind, flags, b, link, info, align, ent in secs:
        body += b'\0' * (-len(body) % 16)
        rows += struct.pack('<IIQQQQIIQQ', hat[name], kind, flags, 0, 64 + len(body), len(b), link, info, align, ent)
        body += b
    head = b'\x7fELF\x02\x01\x01' + b'\0' * 9 + struct.pack('<HHIQQQIHHHHHH', 1, 183, 1, 0, 0, 64 + len(body), 0, 64, 0, 0, 64, len(secs), len(secs) - 1)
    return head + body + rows


HALF, TWO = struct.pack('<d', 0.5), struct.pack('<d', -2.0)
ROD = [('.rodata.cst8', RO | 16, HALF + TWO, 8, 8)]
SEC = [('', 3, 2, 0, 0)]
ROQ = [('.rodata.cst16', RO | 16, HALF + TWO + TWO + HALF, 16, 16)]
Q1, B8, B0, G = [PAGE0, LDR_Q1, RET], 0x14000002, 0x14000000, [('g', 0x12, 1, 8, 8)]
ONE = [PAGE0, LDR_D1, RET]


def pair(add=0, late=None, second=LDST64):
    return [(0, ADRP, 0, add), (1, second, 0, add if late is None else late)]


def named(bind, section, kind=1):
    return [('k', bind << 4 | kind, section, 0, 8)]


CASES = {
    'first': (elf(ONE, ROD, pair(), SEC), ['%page:0:0', '%ldrd:1:0:0', 'd65f03c0', '=3fe0000000000000', '&?table:fixed:.rodata.cst8']),
    'second': (elf(ONE, ROD, pair(8), SEC), ['%page:0:0', '%ldrd:1:0:0', 'd65f03c0', '=c000000000000000', '&?table:fixed:.rodata.cst8']),
    'both': (elf([PAGE0, PAGE1, LDR_D1, LDR_D2 | 1 << 5, RET], ROD, [(0, ADRP, 0, 0), (1, ADRP, 0, 8), (2, LDST64, 0, 0), (3, LDST64, 0, 8)], SEC),
             ['%page:0:0', '%page:1:1', '%ldrd:1:0:0', '%ldrd:2:1:1', 'd65f03c0', '=3fe0000000000000', '=c000000000000000', '&?table:fixed:.rodata.cst8']),
    'shared': (elf([PAGE0, LDR_D1, LDR_D2, RET], ROD, [*pair(), (2, LDST64, 0, 0)], SEC),
               ['%page:0:0', '%ldrd:1:0:0', '%ldrd:2:0:0', 'd65f03c0', '=3fe0000000000000', '&?table:fixed:.rodata.cst8']),
    'other pair': (elf(ONE, ROD, pair(0, 8), SEC), ['%page:0:0', '%ldrd:1:0:1', 'd65f03c0', '=3fe0000000000000', '=c000000000000000', '&?table:fixed:.rodata.cst8']),
    'global': (elf(ONE, ROD, pair(), named(GLOBAL, 2)), ['%page:0:0', '%ldrd:1:0:0', 'd65f03c0', '=3fe0000000000000', '&?table:fixed:.rodata.cst8']),
    'writable': (elf(ONE, [('.data', RW, HALF, 8)], pair(), SEC), ['!write:.data'] * 2 + ['d65f03c0']),
    'relro': (elf(ONE, [('.data.rel.ro', RW, HALF, 8)], pair(), SEC), ['!write:.data.rel.ro'] * 2 + ['d65f03c0']),
    'address': (elf(ONE, ROD, pair(), SEC, [0]), ['!moved:.rodata.cst8'] * 2 + ['d65f03c0']),
    'address half': (elf(ONE, ROD, pair(), SEC, [4]), ['!moved:.rodata.cst8'] * 2 + ['d65f03c0']),
    'address beside': (elf(ONE, ROD, pair(), SEC, [8]), ['%page:0:0', '%ldrd:1:0:0', 'd65f03c0', '=3fe0000000000000', '&?table:fixed:.rodata.cst8']),
    'weak': (elf(ONE, ROD, pair(), named(WEAK, 2)), ['!other:k'] * 2 + ['d65f03c0']),
    'unique': (elf(ONE, ROD, pair(), named(UNIQUE, 2)), ['!other:k'] * 2 + ['d65f03c0']),
    'two undefined': (elf([PAGE0, LDR_D1, PAGE1, LDR_D2 | 1 << 5, RET], ROD, [*pair(), (2, ADRP, 1, 0), (3, LDST64, 1, 0)], [('k', GLOBAL << 4, 0, 0, 0), ('q', GLOBAL << 4, 0, 0, 0)]),
                      ['!other:k'] * 2 + ['!other:q'] * 2 + ['d65f03c0']),
    'undefined': (elf(ONE, ROD, pair(), named(GLOBAL, 0, 0)), ['!other:k'] * 2 + ['d65f03c0']),
    'common': (elf(ONE, ROD, pair(), named(GLOBAL, 0xfff2)), ['!other:k'] * 2 + ['d65f03c0']),
    'past the end': (elf(ONE, ROD, pair(16), SEC), ['!wide:.rodata.cst8+0x10'] * 2 + ['d65f03c0']),
    'before the start': (elf(ONE, ROD, pair(-8), SEC), ['!wide:.rodata.cst8+-0x8'] * 2 + ['d65f03c0']),
    'misaligned': (elf(ONE, ROD, pair(4), SEC), ['!wide:.rodata.cst8+0x4'] * 2 + ['d65f03c0']),
    'loose section': (elf(ONE, [('.rodata', RO, HALF, 4)], pair(), SEC), ['!wide:.rodata'] * 2 + ['d65f03c0']),
    'general register': (elf([PAGE0, LDR_X1, RET], ROD, pair(), SEC), ['%page:0:0', '%memlo:x:1:0:0', 'd65f03c0', '*' + HALF.hex(), '@0:0:0', '&?globals', '&?table:fixed:.rodata.cst8']),
    'sixteen bytes': (elf([PAGE0, LDR_Q1, RET], ROD, pair(second=LDST128), SEC), ['!wide:.rodata.cst8'] * 2 + ['d65f03c0']),
    'sixteen aligned': (elf(Q1, ROQ, pair(second=LDST128), SEC), ['%page:0:0', '%ldrq:1:0:0', 'd65f03c0', '=3fe0000000000000', '=c000000000000000', '&?table:fixed:.rodata.cst16']),
    'sixteen second': (elf(Q1, ROQ, pair(16, second=LDST128), SEC), ['%page:0:0', '%ldrq:1:0:0', 'd65f03c0', '=c000000000000000', '=3fe0000000000000', '&?table:fixed:.rodata.cst16']),
    'sixteen halfway': (elf(Q1, ROQ, pair(8, second=LDST128), SEC), ['!wide:.rodata.cst16+0x8'] * 2 + ['d65f03c0']),
    'sixteen past the end': (elf(Q1, ROQ, pair(32, second=LDST128), SEC), ['!wide:.rodata.cst16+0x20'] * 2 + ['d65f03c0']),
    'sixteen address': (elf(Q1, ROQ, pair(second=LDST128), SEC, [8]), ['!moved:.rodata.cst16'] * 2 + ['d65f03c0']),
    'sixteen writable': (elf(Q1, [('.data', RW, HALF + TWO, 16)], pair(second=LDST128), SEC), ['!write:.data'] * 2 + ['d65f03c0']),
    'eight and sixteen': (elf([PAGE0, LDR_Q1, LDR_D2, RET], ROQ, [*pair(second=LDST128), (2, LDST64, 0, 0)], SEC), ['%page:0:0', '%ldrq:1:0:0', '%ldrd:2:0:0', 'd65f03c0', '=3fe0000000000000', '=c000000000000000', '&?table:fixed:.rodata.cst16']),
    'tail inside the section': (elf([RET, B8], ROD, [], [('g', 0x12, 1, 12, 8)]), ['d65f03c0', '%tail:0']),
    'jump to the first byte behind the function': (elf([RET, B8 - 1], ROD, [], G), ['d65f03c0', '14000001']),
    'tail to itself': (elf([RET, B0], ROD, [(1, JUMP, -1, 0)], G), ['d65f03c0', '!tail:f']),
    'tail to a function': (elf([RET, B0], ROD, [(1, JUMP, 0, 0)], G), ['d65f03c0', '%tail:0']),
    'jump inside': (elf([B8, RET, RET], ROD, [], [('g', 0x12, 1, 12, 8)]), ['14000002', 'd65f03c0', 'd65f03c0']),
    'jump to no function': (elf([RET, B8], ROD, [], G), ['d65f03c0', '14000002']),
    'leaves through a register': (elf([0xb4000041, 0xd61f0020, RET], ROD, [], SEC), ['b4000041', 'd61f0020', 'd65f03c0']),
    'table': (elf([PAGE0, ADD_X0, LDR_D1, RET], ROD, pair(second=ADD), SEC), ['%page:0:0', '%addlo:0:0:0', 'fd400001', 'd65f03c0', '*' + HALF.hex(), '@0:0:0', '&?globals', '&?table:fixed:.rodata.cst8']),
}


PAGE2, ADD_X2, LDR_W1, LDR_W2 = 0x90000002, 0x91000042, 0xb9400001, 0xb9400402
FOUR = [('.rodata', RO, HALF + TWO + TWO + HALF, 8)]
VARS = [('.data', RW, struct.pack('<2I', 1, 2), 4)]
TABLE = [PAGE0, LDR_D1, PAGE2, ADD_X2, RET]
AT_TABLE = [(0, ADRP, 0, 8), (1, LDST64, 0, 8), (2, ADRP, 0, 0), (3, ADD, 0, 0)]
TWO_VARS = [PAGE0, ADD_X0, LDR_W1, LDR_W2, RET]


PLACE = [PAGE0, ADD_X0, RET]
AT_PLACE = ['%page:0:0', '%addlo:0:0:0', 'd65f03c0']
WORDS = [('.rodata.str1.1', RO | 48, b'abcdef\0zyx\0', 1, 1)]
UNITS = [('.rodata.str4.4', RO | 48, struct.pack('<5I', 65, 66, 0, 256, 0), 4, 4)]
LAPS = [('.data', RW, bytes(16), 8)]
SWITCH = [0x7100081f, 0x54000108, PAGE1, 0x91000021, 0x38604821, 0x10000062, 0x8b218841, 0xd61f0020, RET, RET, RET]
AT_SWITCH = [(2, ADRP, 0, 0), (3, ADD, 0, 0)]


def pointers(section, flags):
    return elf([PAGE0, ADD_X0, RET], [(section, flags, HALF, 8)], pair(second=ADD), [('k', GLOBAL << 4 | 1, 2, 0, 8)], [0])


GUARD = '__stack_chk_guard'
FAR_WORD = ['%page:0:0', '%memlo:x:0:0:0', 'f9400001', 'd65f03c0', '$8', '#0:0:0']
NEAR_WORD = ['%page:0:0', '%memlo:x:1:0:0', 'd65f03c0', '$8', '#0:0:0']


def far_word(name, section=0):
    return elf([PAGE0, 0xf9400000, LDR_X1, RET], VARS, [(0, 311, 0, 0), (1, 312, 0, 0)], [(name, GLOBAL << 4 | (section > 0), section, 0, 8 * (section > 0))])


def near_word(name):
    return elf([PAGE0, LDR_X1, RET], VARS, pair(), [(name, GLOBAL << 4, 0, 0, 0)])


LENT = {
    'guard word through its place': (far_word(GUARD), FAR_WORD + ['?0:1']),
    'guard word at its address': (near_word(GUARD), NEAR_WORD + ['?0:0']),
    'word with another name': (far_word('stack_guard'), FAR_WORD),
    'word with another name at its address': (near_word('stack_guard'), ['!other:stack_guard'] * 2 + ['d65f03c0']),
    'guard word that the object defines': (far_word(GUARD, 2), ['%page:0:0', '%gotlo:0:0:0:1', 'f9400001', 'd65f03c0', '$8', '#1:0:0']),
    'functions in a constant table': (pointers('.rodata', RO), ['%page:0:0', '%addlo:0:0:0', 'd65f03c0', '$8', '#0:0:0', '=0:f:.rodata', '&!0:.rodata']),
    'functions that the loader fills in': (pointers('.data.rel.ro.local', RW), ['%page:0:0', '%addlo:0:0:0', 'd65f03c0', '$8', '#0:0:0', '=0:f:.data.rel.ro.local', '&!0:.data.rel.ro.local']),
    'functions in a table that can change': (pointers('.data', RW), ['%page:0:0', '%addlo:0:0:0', 'd65f03c0', '$8', '#0:0:0']),
    'constant alone': (elf(ONE, FOUR, pair(8), SEC), ['%page:0:0', '%ldrd:1:0:0', 'd65f03c0', '=c000000000000000', '&?globals:section', '&?table:fixed:.rodata']),
    'constant in a table': (elf(TABLE, FOUR, AT_TABLE, SEC + [('T', 1, 2, 0, 32)]),
                            ['%page:0:1', '%memlo:d:1:0:1', '%page:2:0', '%addlo:2:2:0', 'd65f03c0', '*' + FOUR[0][2].hex(), '@0:0:0', '@1:0:8', '&!0:.rodata']),
    'constant beside a table': (elf(TABLE, FOUR, AT_TABLE, SEC + [('T', 1, 2, 0, 8)]),
                                ['%page:0:1', '%memlo:d:1:0:1', '%page:2:0', '%addlo:2:2:0', 'd65f03c0', '*' + HALF.hex(), '*' + (TWO + TWO + HALF).hex(), '@0:0:0', '@1:1:0', '^0:2:0:32:1', '^1:2:8:32:1', '^=2:' + FOUR[0][2].hex(), '&!0:.rodata', '&!1:.rodata', '&?globals:section']),
    'constant beside a named table': (elf(TABLE, FOUR, [(0, ADRP, 0, 8), (1, LDST64, 0, 8), (2, ADRP, 1, 0), (3, ADD, 1, 0)], SEC + [('T', GLOBAL << 4 | 1, 2, 0, 8)]),
                                      ['%page:0:0', '%ldrd:1:0:0', '%page:2:1', '%addlo:2:2:1', 'd65f03c0', '=c000000000000000', '*' + HALF.hex(), '@1:0:0', '&!0:.rodata', '&?globals:section', '&?table:fixed:.rodata']),
    'sixteen in a table': (elf([PAGE0, LDR_Q1, PAGE2, ADD_X2, RET], ROQ, [(0, ADRP, 0, 0), (1, LDST128, 0, 0), (2, ADRP, 0, 16), (3, ADD, 0, 16)], SEC),
                           ['%page:0:0', '%ldrq:1:0:0', '%page:2:2', '%addlo:2:2:2', 'd65f03c0', '=3fe0000000000000', '=c000000000000000', '*' + (TWO + HALF).hex(), '@2:0:0', '&!0:.rodata.cst16', '&?table:fixed:.rodata.cst16']),
    'two variables': (elf(TWO_VARS, VARS, pair(second=ADD), SEC + [('a', 1, 2, 0, 4), ('b', 1, 2, 4, 4)]),
                      ['%page:0:0', '%addlo:0:0:0', 'b9400001', 'b9400402', 'd65f03c0', '$4', '#0:0:0', '^0:2:0:8:1', '&?globals:section']),
    'named variable': (elf(TWO_VARS, VARS, pair(second=ADD), [('a', GLOBAL << 4 | 1, 2, 0, 4)]),
                       ['%page:0:0', '%addlo:0:0:0', 'b9400001', 'b9400402', 'd65f03c0', '$4', '#0:0:0']),
    'next variable': (elf(PLACE, VARS, pair(4, second=ADD), SEC + [('a', 1, 2, 0, 4), ('b', 1, 2, 4, 4)]), AT_PLACE + ['$4', '#0:0:0', '^0:2:4:8:1', '&?globals:section']),
    'variable that fills its section': (elf(PLACE, VARS, pair(4, second=ADD), SEC + [('a', 1, 2, 0, 8)]), AT_PLACE + ['$8', '#0:0:4']),
    'far behind a named variable': (elf(PLACE, VARS, pair(4, second=ADD), [('a', GLOBAL << 4 | 1, 2, 0, 4)]), AT_PLACE + ['$4', '#0:0:4']),
    'variables that overlap': (elf([PAGE0, ADD_X0, PAGE2, ADD_X2, RET], LAPS, [*pair(second=ADD), (2, ADRP, 1, 4), (3, ADD, 1, 4)], [('a', GLOBAL << 4 | 1, 2, 0, 8), ('b', GLOBAL << 4 | 1, 2, 4, 8)]),
                               ['%page:0:0', '%addlo:0:0:0', '%page:2:1', '%addlo:2:2:1', 'd65f03c0', '$12', '#0:0:0', '#1:0:8', '^0:2:0:16:1', '&?globals:section']),
    'variable inside another': (elf(PLACE, LAPS, pair(second=ADD), [('b', GLOBAL << 4 | 1, 2, 8, 8), ('a', GLOBAL << 4 | 1, 2, 0, 16)]), AT_PLACE + ['$8', '#0:0:0', '^0:2:8:16:1', '&?globals:section']),
    'text up to its zero': (elf(PLACE, WORDS, pair(7, second=ADD), SEC), AT_PLACE + ['*' + b'zyx\0'.hex(), '@0:0:0', '&!0:.rodata.str1.1']),
    'wide text up to its zero': (elf(PLACE, UNITS, pair(12, second=ADD), SEC), AT_PLACE + ['*' + struct.pack('<2I', 256, 0).hex(), '@0:0:0', '&!0:.rodata.str4.4']),
    'far behind a text': (elf(PLACE, WORDS, pair(9, second=ADD), [('t', 0, 2, 0, 0)]), AT_PLACE + ['*' + b'abcdef\0'.hex(), '@0:0:9', '&!0:.rodata.str1.1']),
    'middle of a text': (elf(PLACE, WORDS, pair(8, second=ADD), SEC), AT_PLACE + ['*' + b'yx\0'.hex(), '@0:0:0', '^0:2:8:11:1', '^=2:' + WORDS[0][2].hex(), '&!0:.rodata.str1.1', '&?globals:section']),
    'constant behind its table': (elf(ONE, FOUR, pair(8), [('T', GLOBAL << 4 | 1, 2, 0, 8)]), ['%page:0:0', '%ldrd:1:0:0', 'd65f03c0', '=c000000000000000', '&?globals:section', '&?table:fixed:.rodata']),
    'jump table': (elf(SWITCH, [('.rodata', RO, b'\0\1\2\3', 4)], AT_SWITCH, SEC),
                   ['7100081f', '54000108', '%page:1:0', '%tablo:1:1:0:b:0,1,2', '38604821', '10000062', '8b218841', 'd61f0020', *['d65f03c0'] * 3, '&?table:fixed:.rodata']),
    'jump table that can change': (elf(SWITCH, [('.data', RW, b'\0\1\2\3', 4)], AT_SWITCH, SEC),
                                   ['7100081f', '54000108', '%page:1:0', '%addlo:1:1:0', '38604821', '10000062', '8b218841', 'd61f0020', *['d65f03c0'] * 3, '$4', '#0:0:0', '^0:2:0:4:1', '&?globals:section']),
    'end of a variable': (elf([PAGE0, ADD_X0, PAGE2, ADD_X2, RET], VARS, [*pair(second=ADD), (2, ADRP, 0, 8), (3, ADD, 0, 8)], [('a', GLOBAL << 4 | 1, 2, 0, 8)]),
                          ['%page:0:0', '%addlo:0:0:0', '%page:2:1', '%addlo:2:2:1', 'd65f03c0', '$8', '#0:0:0', '#1:0:8']),
}


BL = 0x94000000
CALLS = ([BL, RET, RET], ROD, [(0, CALL, 0, 0)])
MARKS = [('g', GLOBAL << 4, 1, 8, 0), ('here', LOCAL << 4, 1, 8, 0), ('f_too', GLOBAL << 4, 1, 0, 0), ('v', GLOBAL << 4, 2, 0, 0), ('end', GLOBAL << 4, 1, 12, 0), ('far', GLOBAL << 4, 0, 0, 0)]


def every(folder, *images):
    paths = []
    for k, image in enumerate(images):
        paths.append(os.path.join(folder, f'm{k}.o'))
        with open(paths[-1], 'wb') as f:
            f.write(image)
    sigs = os.path.join(folder, 'sigs.json')
    with open(sigs, 'w') as f:
        json.dump([{'name': n, 'object': os.path.basename(p), 'args': ['u32'], 'ret': 'u32'} for n in ('f', 'k') for p in paths], f)
    return objects.collect(paths[:1], paths[1:], [], True, sigs, None, None)


def whole(folder):
    def body(bind):
        return elf(*CALLS, [('k', bind << 4 | 2, 1, 8, 4)])

    def linked(*images):
        program, _, order, refused = every(folder, *images)
        return program.loose({n: x[0] for n, x in order.items()}, lambda n: order[n][3]), sorted(refused)
    other = elf([RET], ROD, [], [('k', GLOBAL << 4 | 2, 1, 0, 4)])
    program, wanted, order, refused = every(folder, elf([RET, RET, RET], ROD, [], MARKS))
    try:
        program.pick('g', next(iter(program.objects)))
        asked = ''
    except objects.Refused as e:
        asked = str(e)
    search = safety.Safety.__new__(safety.Safety)
    search.order = {'g': (None, None, ['*00', '&?table:fixed:.rodata'], [], None), 'f': (None, None, ['&?globals'], ['g'], None), 'h': (None, None, ['d65f03c0'], [], None)}
    yield 'names of a callee', [search.rests(n) for n in 'fgh'], ['; [assume globals table:fixed:.rodata]', '; [assume table:fixed:.rodata]', '']
    yield 'labels', (sorted(wanted), sorted(order), refused), (['f', 'g'], ['f'], {'g': objects.untyped('g')})
    yield 'label by name', asked, objects.untyped('g')
    yield 'weak callee', linked(body(WEAK)), ({'f': ['k']}, [])
    yield 'strong callee', linked(body(GLOBAL)), ({}, [])
    yield 'weak callee, strong elsewhere', linked(body(WEAK), other), ({}, [])


TOLD = 'a_ok a_far b_ok b_far a_next b_next a_low b_low ra_far rb_ok'.split()
HIDDEN = 'both macro_next inline_next held_next scope_next same_far'.split()
MOVED = {'statics.gcc.O2': {'b_ok': '16-16', 'b_far': '16-16', 'a_next': '16+16', 'b_next': '16+16', 'a_low': '!wide', 'b_low': '16-4', 'rb_ok': '24-16'}, 'statics.clang.O2': {'a_next': '16+16', 'b_next': '16+16'}}
UNREAD = ['#if X\n#endif\n', '#ifdef X\n#endif\n', '#include "x.h"\n', '#include <x.h>\n', '#pragma weak a = b\n', '#line 3\n', '%:define a b\n', 'int a??(3??);\n', 'int a\\\nb;\n', '// a \\\nint b;\n', 'int $a;\n',
          'int a[4] __asm__("b");\n', 'int a[4] __attribute__((alias("b")));\n', 'int \u00e9;\n']


def placed(words):
    if '&?globals:section' in words:
        return 'section'
    sizes = [int(w[1:]) if w[0] == '$' else len(w) // 2 for w in words if w[0] in '$*']
    offs = [(int(j), (int(at) + (1 << 63)) % (1 << 64) - (1 << 63)) for w in words if w[0] in '#@' and w.count(':') == 2 for _, j, at in [w[1:].split(':')]]
    return ' '.join(f'{sizes[j]}{at:+}' if at else str(sizes[j]) for j, at in offs) or next((w.split(':')[0] for w in words if w[0] == '!'), '')


def variables(folder):
    with open(os.path.join(HERE, 'statics.json')) as f:
        d = json.load(f)
    for n, text in d['texts'].items():
        with open(os.path.join(folder, n), 'w') as f:
            f.write(text)
    os.mkdir(os.path.join(folder, 'late'))
    with open(os.path.join(folder, 'late', 'statics.c'), 'w') as f:
        f.write('\n' + d['texts']['statics.c'])
    for n, image in d['objects'].items():
        path = os.path.join(folder, n + '.o')
        with open(path, 'wb') as f:
            f.write(zlib.decompress(base64.b64decode(image)))

        def seen(root):
            o = lift.Obj(path)
            o.root = root
            l = {x: lift.slots(o, x, True)[0] for x in o.funcs}
            return {x: placed(w) for x, w in l.items()}, {x: {t for t in w if t.startswith('&?') and t != '&?globals:section'} for x, w in l.items()}
        got, names = seen(folder)
        if n.startswith('renamed'):
            yield n, got, dict.fromkeys(got, 'section')
            continue
        want = {**{x: '24' if x == 'rb_ok' else '16' for x in TOLD}, **dict.fromkeys(HIDDEN, 'section'), **MOVED.get(n, {})}
        yield n, {x: got[x] for x in want}, want
        lost = [x for x in TOLD if x[0] != 'r' and got[x] != '!wide']
        yield n + ', names', {frozenset(names[x]) for x in lost}, {frozenset({'&?border:debug', '&?border:source', '&?source:given'})}
        for why, root in (('no text', None), ('another text', os.path.join(folder, 'late'))):
            got, names = seen(root)
            yield f'{n}, {why}', {(got[x], frozenset(names[x])) for x in lost}, {('section', frozenset())}


def unread():
    for t in UNREAD:
        try:
            statics.Text(t)
            yield f'text {t!r}', 'read', 'not read'
        except statics.Refused:
            yield t, '', ''
    t = statics.Text('/*\n#define v b\n*/\n#define w(i) \\\n  v[i]\nstatic int v[4], (*p);\nint f(int i)\n{ return w(i); }\n')
    yield 'text that is read', (sorted(t.macros), t.top >= {'v', 'p', 'f'}, sorted(t.defs), t.body('f')[0]), (['w'], True, ['f'], 7)


def main():
    bad = 0
    with tempfile.TemporaryDirectory() as d:
        for name, (image, want), lent in [*((n, c, False) for n, c in CASES.items()), *((n, c, True) for n, c in LENT.items())]:
            path = os.path.join(d, 'a.o')
            with open(path, 'wb') as f:
                f.write(image)
            one = lift.slots(lift.Obj(path), 'f', lent)[0]
            program = objects.Program([path], objects.Types(None))
            two = program.slots(program.pick('f', path), lent)[0]
            if one != want or two != want:
                bad += 1
                print(f'{name}: wanted {want}, lift.py {one}, objects.py {two}')
        more = [*whole(d), *variables(d), *unread()]
        for name, got, want in more:
            if got != want:
                bad += 1
                print(f'{name}: wanted {want}, got {got}')
    print(f'{len(CASES) + len(LENT) + len(more)} objects, {bad} wrong')
    raise SystemExit(1 if bad else 0)


if __name__ == '__main__':
    main()
