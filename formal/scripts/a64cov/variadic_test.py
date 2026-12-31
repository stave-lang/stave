import os, sys, types

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'A64Stave'))
import objects, source, variadic, verdict

SAVE, REST, RET = 0xa9bf7bfd, 0xa8c17bfd, 0xd65f03c0
TWO, THREE, FIRST, NEXT, SEVEN, THIRD, CALL = 0x52800040, 0x52800060, 0x2a1303e1, 0x91000420, 0x528000e2, 0x2a0303e0, 0x94000005


def lacks(args, most, *code):
    code = [SAVE, *code, REST, RET]
    return variadic.lacks(code, args, [k for k, w in enumerate(code) if w == CALL], most)


same = 0x2a0003e1
assert lacks(['u32'], None, same, SEVEN, TWO, CALL) == ''
assert 'nothing sets word 3' in lacks(['u32'], None, same, SEVEN, THREE, CALL)
assert lacks(['u32'], 2, same, SEVEN, CALL) == ''
assert 'nothing sets word 3' in lacks(['u32'], 3, same, SEVEN, CALL)
assert 'nothing sets word 1' in lacks(['u32'], None, FIRST, SEVEN, TWO, CALL)
assert 'nothing sets word 1' in lacks(['u32'], None, same, SEVEN, TWO, CALL, TWO, CALL)
assert 'not a constant' in lacks(['u32', 'u32', 'u32', 'u32'], None, THIRD, CALL)
assert 'more than seven' in lacks(['u32'], None, same, 0x52800100, CALL)
assert 'nothing sets word 1' in lacks(['u32', 'f32'], None, SEVEN, TWO, CALL)
assert 'not a constant' in lacks(['u32', 'u32', 'u32'], None, TWO, 0x34000041, THREE, CALL)

put = [0xd100c3ff, 0x128000e3, 0x910083e4, 0x9100c3e5, 0x0b010420, 0xa90017e5, 0x0b020000, 0xf9000be4, 0x29037fe3, 0xa9020be1, 0x9100c3ff, 0xd65f03c0]
high = [0xd100c3ff, 0x8b010420, 0x910083e4, 0x9100c3e5, 0x8b020000, 0x128000e3, 0xa90017e5, 0xd360fc00, 0xf9000be4, 0x29037fe3, 0xa9020be1, 0x9100c3ff, 0xd65f03c0]
assert not variadic.deep(put) and variadic.deep(high)
for w in (0xf94013e0, 0xa94203e0, 0x94000005, 0xf9000020, 0xb8616860, 0x3dc007e0, 0xb7f80041, 0xb5000041, 0x9e630020, 0x4e081c20, 0xaa0103e8, 0xd61f0020):
    assert variadic.deep([*put[:10], w, *put[10:]]), hex(w)
for w in (0xb94013e0, 0x294203e0, 0xb9000061, 0x37f80041, 0x35000041, 0x1e630020, 0x2a0103e8, 0xb90013e1, 0xf90013e1):
    assert not variadic.deep([*put[:10], w, *put[10:]]), hex(w)

GIVEN, TWICE = 'what the caller itself was given', 'for something else than the call'
assert GIVEN in lacks(['u32', 'f32', 'u32'], None, SEVEN, TWO, CALL)
assert GIVEN in lacks(['u32'] * 4, None, same, SEVEN, THREE, CALL)
assert lacks(['u32'] * 4, None, same, SEVEN, 0x2a0303e3, THREE, CALL) == ''

STORE, STORED, SUM, FLAGS, SKIP, TO_FLOAT, AFTER, RELOAD = 0xb9000262, 0xb90023e2, 0x0b020048, 0x71000442, 0x34000068, 0x1e220040, 0x0b020000, 0xb94023e2
for w in (STORE, STORED, SUM, TO_FLOAT, 0xf8226a68, 0x9b020d09, 0xb8627928, 0x34000022, 0x37000022):
    assert TWICE in lacks(['u32'], None, same, SEVEN, w, TWO, CALL), hex(w)
assert TWICE in lacks(['u32'], None, same, FLAGS, TWO, CALL)
assert TWICE in lacks(['u32'], None, same, SEVEN, TWO, CALL, AFTER)
assert TWICE in lacks(['u32'], None, same, SEVEN, TWO, SKIP, CALL, SKIP, SUM)
assert TWICE in lacks(['u32'], None, same, SEVEN, TWO, SKIP, CALL, 0xd503201f, 0xd63f0100)
assert lacks(['u32'], None, same, SEVEN, STORED, RELOAD, TWO, CALL) == ''
assert lacks(['u32'], None, same, SEVEN, TWO, CALL, RELOAD, AFTER) == ''

few_arg = [0xa9be7bfd, 0xa9014ff4, 0x910003fd, 0x2a0103e8, 0x2a0203f4, 0x11000401, 0x11000902, 0x52800060, 0x2a0303f3, 0x97ffffcb, 0x0b140268, 0x0b000100, 0xa9414ff4, 0xa8c27bfd, 0xd65f03c0]
few_tmp = [0xaa0003e4, 0x52800060, 0x29400883, 0x4a020022, 0x0b030463, 0x0b020061, 0x4b020065, 0x29011481, 0x2a0303e1, 0x17ffffaf]
right = [0xa9bf7bfd, 0x0b000c23, 0x4b000063, 0x910003fd, 0x528000a2, 0x4a020022, 0x52800040, 0x2a0303e1, 0x97ffffc8, 0xa8c17bfd, 0x0b030000, 0xd65f03c0]
assert 'word 3 of the 3 that are read is what the caller itself was given' in variadic.lacks(few_arg, ['u32'] * 4, [9], None)
assert 'word 2 of the 3 that are read is set at +0xc for something else' in variadic.lacks(few_tmp, [{'ptr': 'u32'}, 'u32'], [9], None)
assert variadic.lacks(right, ['u32'] * 2, [8], None) == ''


class Program:
    def __init__(self, codes):
        self.said, self.names, self.at, self.words, self.objects = {}, {}, {}, {}, {'/x.o': self}
        self.types, self.elf, self.relocs, self.syms, at = types.SimpleNamespace(rows={n: 1 for n in codes}, given=set()), self, {}, [], 0
        for n, (args, code) in codes.items():
            d = self.names[n] = objects.Def('/x.o', n, 1, at, 4 * len(code), 1)
            self.said[objects.place(d)], self.words[at], at = (d, args, 'u32'), code, at + 4 * len(code)

    def data(self, section, value, size):
        return b''.join(w.to_bytes(4, 'little') for w in self.words[value])

    def key(self, d):
        return d.name


def told(*code):
    code = [SAVE, *code, REST, RET]
    call = [k for k, w in enumerate(code) if w == CALL]
    code = [0x94000000 | len(code) - k if k in call else w for k, w in enumerate(code)]
    row = lambda n, kind, text: [n, '', kind, 'proved', 'safe', text, '']
    rows = {'user': [row('user', 'all', 'every run ends; assumes of list: it returns')], 'list': [row('list', k, 'reads the words; [assume buffers stack:64]') for k in ('outside', 'whole')]}
    program = Program({'user': (['u32'] * 4, code), 'list': (['u32', '...'], [RET])})
    return next(r for r in verdict.table(program, None, program.names, rows, lambda n: '', {}) if r[0] == 'user')


BR, TRAP = 0xd61f0100, 0xd4200020
table = [SAVE, 0x7100041f, 0x54000108, BR, same, SEVEN, TWO, CALL, REST, RET, REST, RET]
assert 'no way to the call at +0x1c was found' in variadic.lacks(table, ['u32'], [7], None)
assert variadic.lacks(table, ['u32'], [7], None, {3: [4, 10]}) == ''
assert 'nothing sets word 3' in variadic.lacks([THREE if w == TWO else w for w in table], ['u32'], [7], None, {3: [4, 10]})
assert GIVEN in variadic.lacks(table, ['u32'] * 3, [7], None, {3: [4, 5]})
assert 'no way to the call' in variadic.lacks([SAVE, REST, RET, same, SEVEN, TWO, CALL], ['u32'], [6], None)


def aim(text, *more):
    toks = source.Source('u32 f(u32 n, ...) { ' + text + ' }').toks
    at = next(k for k, t in enumerate(toks) if t[1] == '{')
    return variadic.aimed(toks[at + 1:-1], {'n', 'x', 'y', 'a'}, {*source.KEYWORDS, *variadic.MACROS, 'u32', *more})


for text in ('x = y & 5; y = x * n; if (x & y) x = (y) * n;', '__builtin_va_start(a, n); x = __builtin_va_arg(a, u32); __builtin_va_end(a); return x;', 'x = 4 * n; goto out; out: return x;', 'x = n < y ? 1 : 2;'):
    assert aim(text) == '', text
for text in ('(&x)[1] = 4;', '*(&x + 1) = 4;', 'x = (u32[2]){ n, 2 }[2];', 'x = (u32<:2:>){ n, 2 }<:2:>;', 'x = *(u32 *)n;', 'if (n) *&x = 4;', 'x = -*&y;', 'return *&x;', 'x = y->y;', 'x = (u32)&y;', 'x = (n) & (y); x = (u32) & y;', 'if (n) *((u32) { n } + 2) = 1;', 'while (x < y) *(u32 *)(u32)x = 4;'):
    assert 'takes an address' in aim(text), text
assert 'the name z' in aim('x = z;') and 'the name asm' in aim('asm("nop");') and 'calls u32' in aim('x = u32(n);')


fine, few = told(same, SEVEN, TWO, CALL), told(same, SEVEN, THREE, CALL)
assert (fine[3], fine[4]) == ('yes', 'proved') and 'words:list' in fine[10].split(',')
assert (few[3], few[4]) == ('no', 'unknown') and 'words:list' in few[10].split(',') and 'what the caller itself was given' in few[12]


def held(rows, bind=(0, 0, 0), relocs=(), most=2, kind=1, **codes):
    program = Program({n: (args, code) for n, (args, code) in codes.items()})
    program.syms, program.binds, program.kind = [(n, 2, d.section, d.value, d.size) for n, d in program.names.items()], list(bind), kind
    program.sec, program.section = [('', 0, 0), ('.text', 1, 6, 0, 0, sum(map(len, program.words.values())) * 4), ('.data', 1, 3, 0, 0, 8)], ['', '.text', '.data'].__getitem__
    program.relocs = {2: {0: relocs}} if relocs else {}
    whole = b''.join(w.to_bytes(4, 'little') for at in sorted(program.words) for w in program.words[at])
    program.data = lambda section, value, size: whole[value:value + size]
    text = f'takes at most the first {most} words of the list' if most else 'reads the words'
    found = variadic.calls(program, program.names, {'list': {'one', 'two'}}, {'list': [['list', '', 'whole', 'proved', '', text, '']], **rows}, {'list', 'one', 'two'})
    return {n: '; '.join(why for c, why in found.get(n, ()) if why) for n in ('list', 'one', 'two')}


def body(at, *code):
    code = [SAVE, *code, REST, RET]
    return ['u32'], [0x94000000 | -(at + k) & 0x3ffffff if w == CALL else w for k, w in enumerate(code)]


LISTED = ['u32', '...'], [RET]
one, two, bad = body(1, same, SEVEN, TWO, CALL), body(8, same, SEVEN, TWO, CALL), body(8, same, TWO, CALL, REST)
assert held({}, list=LISTED, one=one, two=two) == {'list': '', 'one': '', 'two': ''}
short = held({}, list=LISTED, one=one, two=bad)
assert 'nothing sets word 2' in short['two'] and 'nothing sets word 2' in short['list'] and not short['one']
assert 'outside of this object' in held({}, bind=(1, 0, 0), list=LISTED, one=one, two=two)['list']
assert 'outside of this object' in held({}, kind=3, list=LISTED, one=one, two=two)['list']
assert 'more than calls' in held({}, relocs=(257, 0, 0), list=LISTED, one=one, two=two)['list']
assert 'more than calls' in held({}, list=LISTED, one=one, two=body(8, same, SEVEN, TWO, CALL, 0x10fffe60))['list']
assert 'was not looked at' in held({}, list=LISTED, one=one, other=two)['list']
assert held({}, most=0, bind=(1, 0, 0), relocs=(257, 0, 0), list=LISTED, one=one, two=two)['list'] == ''
far = [['two', '', 'outside', 'proved', '', 'assumes of list: it returns; [assume callee:list]', '']]
assert 'through a pointer' in held({'two': far}, list=LISTED, one=one, two=body(8, same, SEVEN, TWO, 0xd63f0100))['two']
assert 'through a pointer' in held({'two': far}, list=LISTED, one=one, two=(['u32'], [same, SEVEN, TWO, BR]))['two']


def copied(name, *shapes):
    program = Program({name: (['u32'], [RET])})
    program.debug = types.SimpleNamespace(functions={(1, 0): ({name}, *shapes)})
    return variadic.cloned(program, program.names[name])


for kept in (True, (False, [('x', 0)]), None):
    assert copied('sum.constprop.0', ['u32', '...'], 'u32', kept) and not copied('sum.constprop.0', ['u32'], 'u32', kept) and not copied('sum', ['u32', '...'], 'u32', kept)
assert verdict.named('words:list') and not verdict.named('words:') and not verdict.named('words')

def check_astray(src, is_c):
    d = objects.Def('/x.o', 'v', 1, 0, 4, 1)
    v = types.SimpleNamespace(name='n', one=True, points=False, type=('scalar', 4))
    f = types.SimpleNamespace(vars=[v], said=[('v', 4)], c=is_c)
    s = source.Source(src)
    dbg = types.SimpleNamespace(frames={(1, 0): f}, position=lambda sec, val: ('/x.c', 4), source=lambda p: s, given=set(), values={}, leans={})
    prog = types.SimpleNamespace(objects={'/x.o': types.SimpleNamespace(debug=dbg)})
    return variadic.astray(prog, d)

wrapped_c = '#ifdef __cplusplus\nextern "C" {\n#endif\nu32 v(u32 n, ...) { return n; }\n#ifdef __cplusplus\n}\n#endif\n'
assert check_astray(wrapped_c, True) == ''
assert 'the C text is not there' in check_astray(wrapped_c, False)
print('variadic: the calls that pass too few words, or pass one by chance, and the functions that take words nobody passes, are refused')
