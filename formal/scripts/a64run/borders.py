#!/usr/bin/env python3
import hashlib, json, os, sys, tempfile, types

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path[:0] = [os.path.join(HERE, '..', '..', 'A64Run'), os.path.join(HERE, '..', '..', 'A64Stave')]
import border, dwarf, source

wrong = []


def same(what, have, want):
    if have != want:
        wrong.append(f'{what}: {have} instead of {want}')


def kind(t):
    return None if t is None else tuple(t[:2]) if t[0] == 'scalar' else ('array', t[1], kind(t[2])) if t[0] == 'array' else ('struct', t[1], {k: (at, kind(x)) for k, (at, x) in t[2].items()})


class Var:
    def __init__(self, **x):
        self.__dict__.update(x)


class Told:
    def __init__(self, x, text):
        self.x, self.values, self.known, self.elf = x, {}, {'u32', 'u8', 'S', 'ext', x['name']}, types.SimpleNamespace(jumps={})
        self.src, self.given = source.Source(text) if text else None, set()

    def position(self, section, at):
        line, col = [r[1:] for r in self.x['at'] if r[0] <= at // 4][-1]
        return ('a.c', line, col) if line else ('', 0, 0)

    def source(self, path):
        return self.src

    def touched(self, section, value, n):
        return {}

    def calls(self, section, value, n):
        return self.x['calls']


def run(x, text=None, words=None):
    code = b''.join(int(w, 16).to_bytes(4, 'little') for w in (words or x['words']).split())
    vs = [Var(name=n, line=l, type=kind(t), array=a, home=h and tuple(h), size=z, one=o, firm=f, place=None, own=more[0] if more else True, param=more[1] if more else l == x['at'][0][1] and not a, points=more[2] if more else n in ('p', 'q')) for n, l, t, a, h, z, o, f, *more in x['vars']]
    f = types.SimpleNamespace(vars=vs, arrays=True, plain=x['plain'], said=[(x['name'], next(k for k, l in enumerate(x['text'].split(chr(10)), 1) if f"{x['name']}(" in l))])
    down, fp, _ = border.steps(code)
    return border.Proof(Told(x, x['text'] if text is None else text), 0, 0, code, f, down, fp).all()


with open(os.path.join(HERE, 'borders.json')) as f:
    cases = {(x['name'], x['level']): x for x in json.load(f)}

ODD = {('bad_fix', 'O0'): [2, 3, 20], ('bad_mac', 'O0'): [2, 3, 20], ('bad_ptr', 'O0'): [6], ('bad_ptr2', 'O0'): [7], ('bad_cast', 'O0'): [2, 3], ('bad_row', 'O2'): [2, 4, 6, 7, 10, 11, 14, 15, 17],
       **{(n, 'O1'): [11, 12] for n in ('bad_walk', 'bad_first', 'bad_int', 'bad_addr', 'bad_field', 'bad_par')}, ('bad_name', 'O1'): [16, 17, 22], ('bad_cond', 'O1'): [16], ('bad_reload', 'O0'): [11, 15]}
for key, x in cases.items():
    same(' '.join(key), run(x)[1], ODD.get(key, []))

two = cases['ok_two', 'O2']
same('store counted from the array below', run(cases['bad_next', 'O2'])[0][15], (32, 16, border.READ))
same('two arrays without the text', run(two, '')[1], [4, 6, 7, 8, 10, 11, 15, 16, 24, 25])
same('one array without the text', run(cases['ok_str', 'O2'], '')[1], [])
same('a place of the wrong array', run(two, two['text'].replace('t[i] = n * i; u[i]', 'u[i] = n * i; t[i]'))[1] != [], True)
same('no text', run(cases['ok_sum', 'O0'], '')[1] != [], True)
ROW = ('array', 8, ('scalar', 4))
KINDS = {'t': ROW, 'm': ('array', 2, ROW), 's': ('struct', 36, {'a': (0, ROW), 'n': (32, ('scalar', 4))})}


def reads(line, calls={}):
    text = source.Source('#define N 8\n#define AT(x, k) x[k]\n#define LAST(x) AT(x, N)\n#define HIDE(x, k) x##k\nu32 f(u32 n) {\n u32 t[8];\n ' + line + '\n}\n')
    world = types.SimpleNamespace(vars={'t', 'm', 's', 'n', 'i', 'p', 'q', 'k'}, arrays={n: [Var(type=t, place=-64)] for n, t in KINDS.items()}, fixed={'k'}, made={'t': {(6, 6)}}, values={'SIX': 6, 'TEN': 10}, known={'u32', 'u8', 'f'}, mixed=set(), outer={'o': frozenset(), 'w': frozenset(['t'])})
    r = source.read(text, text.around(7, 2), world, calls)
    return 'wild' if r.wild else r.bad


for line in ('t[i] = n', 't[7] = n', 't[N - 1] = n', '*(t + i) = n', '*(t + 7) = n', '*t = n', 't[(n + i) % 8] = 1', 'i = n + sizeof(t) / sizeof(t[0])', 'm[1][7] = n', 'm[i][n & 7] = n', 's.n = s.a[7]', 'p = t', 'p = &t[i]',
             'i = f(t, 8) + 1', 'AT(t, 7) = n', 'AT(t, i) = n', 't[SIX] = 1', 'if (n < 8) t[n] = 1', 'p[8] = 1', 'i = p - t', 'i = __builtin_ctzl(n)', 't[__builtin_clz(n) & 7] = __builtin_popcountll(t[7])', 't[n > 3] = n', 'u32 *q[2] = { t, t + 4 }',
             'memset(t, 0, sizeof(t))', 'memset(t, 0, 32)', 'memcpy(t, p, 32)', 'memcpy(&t[4], p, 16)', 'memset(m[1], 0, sizeof m[1])', 'i = (u32)t[i] + 1', 'n = sizeof(u32) + t[7]', 't[i < 8 ? i : 0] = n'):
    same(line, reads(line), [])
for line in ('t[8] = n', 't[N] = n', 'LAST(t) = n', '*(t + 8) = n', '*(t - 1) = n', 't[-1] = n', 't[TEN] = n', 'p = t + 8', 'p = &t[8]', 'm[0][8] = n', 'm[2][0] = n', 's.a[8] = n', 'if (n) t[8] = 1', 'i = n + t[8]', 'i = __builtin_ctz(t[8])', 'i = __builtin_bswap32(*(t + 8))', 'n = (u32)t[8]'):
    same(line, reads(line) not in ('wild', []), True)
same('t[8]', reads('t[8] = n'), [(-32, -28)])
same('m[1][8]', reads('m[1][8] = n'), [(0, 4)])
for line in ('*(8 + t) = n', 'HIDE(t, 8) = n', 'OTHER(t) = n', '((u8 *)t)[32] = n', '*(u32 *)((u8 *)t + 32) = n', '*(&t[0] + 8) = n', '(t)[8] = n', '(&t[0])[8] = n', 'memset(t, 0, 40)', 'memset(t, 0, sizeof(t) + 4)', 'memcpy(&t[4], p, 20)', 'memset(m[1], 0, 36)', 'memset(t, 0, n)', 'memcpy(p, t, 36)', '__builtin_memcpy(t, p, 40)', '__builtin_ctz_copy(t)', 't[__builtin_ctz(8) + 8] = n', '__builtin_bswap32(((u32 *)&t)[8])',
             't[0 * i + 8] = n', 't[i * 0 + 8] = n', 't[i - i + 8] = n', 't[k] = n', 't[i ? 8 : 8] = n', 't[1 ? 8 : i] = n', 't[i ? i : 8] = n', 't[i * 0 ? 8 : i] = n', 'm[i][8] = n', 'asm("" : "=m"(t))', 't[f(8)] = n', '(&s)->a[8] = n', '((t))[8] = n', '(t + 4)[4] = n', '(m[1])[8] = n', '((u8 *)(t))[32] = n', '((t) + 8)[0] = n'):
    same(line, reads(line), 'wild')
same('memset that stays a call', reads('memset(t, 0, 40)', {'memset': 1}), [])
same('one of two stays a call', reads('memset(t, 0, 40), memset(t, 0, 4)', {'memset': 1}), 'wild')


def loose(line):
    text = source.Source('u32 f(u32 n) {\n u32 t[8], m[2][8];\n ' + line + '\n}\n')
    world = types.SimpleNamespace(vars={'t', 'm', 'n', 'i', 'p', 'w'}, arrays={n: [Var(type=KINDS[n], place=-64)] for n in ('t', 'm')}, fixed=set(), made={}, values={}, known={'u32', 'f'}, mixed=set(), outer={'w': frozenset(['t'])})
    r = source.read(text, text.around(3, 2), world, {})
    return sorted(r.names), sorted(r.loose), r.through


same('fixed indexes are tight', loose('t[1] = m[0][3]'), (['m', 't'], [], False))
same('an array with a free index is loose', loose('t[1] = m[0][i]'), (['m', 't'], ['m'], False))
same('a pointer whose array is known', loose('*w = n'), (['t'], ['t'], False))
same('a pointer whose array is not known', loose('*p = n')[2], True)
same('an integer before the pointer', loose('*(i + w) = n')[2], True)
same('a pointer loaded through a pointer', loose('**w = n')[2], True)
SAVE = ('stp x29, x30', 'a9be7bfd'), ('cbz w0', '34000060'), ('str x19', 'f9000bf3'), ('ldr x19', 'f9400bf3'), ('ldp', 'a8c27bfd'), ('ret', 'd65f03c0')


def kept(words, plain=False):
    f = types.SimpleNamespace(vars=[Var(name='t', line=2, type=ROW, array=True, home=('s', 24), size=8, one=False, firm=False, place=None, own=True, param=False, points=False)], arrays=True, plain=plain, said=[('f', 1)])
    x = {'name': 'f', 'at': [[0, 0, 0]], 'calls': []}
    code = b''.join(int(w, 16).to_bytes(4, 'little') for w in words)
    down, fp, _ = border.steps(code)
    return border.Proof(Told(x, ''), 0, 0, code, f, down, fp).saves()[0]


words = [w for _, w in SAVE]
same('a register saved after a branch', kept(words), {0, 2})
same('a register that was written is not saved', kept([*words[:1], 'd2800013', *words[1:]]), {0})

with tempfile.TemporaryDirectory() as top:
    os.makedirs(os.path.join(top, 'root', 'src'))
    for where, text in (('root/src/a.c', 'int f(void);\n'), ('out.c', 'int g(void);\n')):
        with open(os.path.join(top, where), 'w') as f:
            f.write(text)

    def found(path, root='root', sums={}):
        d = dwarf.Debug.__new__(dwarf.Debug)
        d.elf, d.root, d.given, d.sums, d.folders, d.texts = types.SimpleNamespace(path=os.path.join(top, 'a.o')), root and os.path.join(top, root), set(), sums, {os.path.join(top, 'gone')}, {}
        return d.source(path) is not None, path in d.given
    digest = hashlib.md5(b'int f(void);\n').digest()
    same('without the option nothing is found', found('src/a.c', None), (False, False))
    same('the folder that was given', found('src/a.c'), (True, True))
    same('a path below the recorded folder', found(os.path.join(top, 'gone', 'src', 'a.c')), (True, True))
    same('the digest agrees', found('src/a.c', sums={'src/a.c': digest}), (True, True))
    same('another digest', found('src/a.c', sums={'src/a.c': digest[::-1]}), (False, False))
    same('a path that leaves the folder', found('../out.c'), (False, False))

words = two['words'].split()
at = words.index('290403ff')
same('a store that meets two arrays', at in run(two, words=' '.join([*words[:at], f'{int("290403ff", 16) - (1 << 15):x}', *words[at + 1:]]))[1], True)

for w in wrong:
    print('WRONG', w)
print(f'{len(cases)} functions, {len(wrong)} wrong')
sys.exit(bool(wrong))
