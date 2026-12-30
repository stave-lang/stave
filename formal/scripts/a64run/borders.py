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
        self.__dict__.update({'lent': x.get('param', False), **x})


class Told:
    def __init__(self, x, text):
        self.x, self.values, self.known, self.elf = x, {}, {'u32', 'u8', 'S', 'ext', x['name']}, types.SimpleNamespace(jumps={}, relocs={0: {4 * i: (283, k, 0) for k, (i, _) in enumerate(x['calls'])}}, syms=[(n, 2, 1, 256 * k, 4) for k, (_, n) in enumerate(x['calls'])], data=lambda section, at, n: bytes(n))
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


def run(x, text=None, words=None, c=True):
    code = b''.join(int(w, 16).to_bytes(4, 'little') for w in (words or x['words']).split())
    vs = [Var(name=n, line=l, type=kind(t), array=a, home=h and tuple(h), stays=not h, grain=None, size=z, one=o, firm=f, place=None, own=more[0] if more else True, param=more[1] if more else l == x['at'][0][1] and not a, points=more[2] if more else n in ('p', 'q')) for n, l, t, a, h, z, o, f, *more in x['vars']]
    f = types.SimpleNamespace(vars=vs, arrays=True, inside=set(), times={}, plain=x['plain'], c=c, said=[(x['name'], next(k for k, l in enumerate(x['text'].split(chr(10)), 1) if f"{x['name']}(" in l))])
    down, fp, _ = border.steps(code)
    return border.Proof(Told(x, x['text'] if text is None else text), 0, 0, code, f, down, fp).all()


with open(os.path.join(HERE, 'borders.json')) as f:
    cases = {(x['name'], x['level']): x for x in json.load(f)}

ODD = {('bad_fix', 'O0'): [2, 3, 20], ('bad_mac', 'O0'): [2, 3, 20], ('bad_ptr', 'O0'): [6], ('bad_ptr2', 'O0'): [7], ('bad_cast', 'O0'): [2, 3], ('bad_row', 'O2'): [0, 2, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17], ('ok_two', 'O2'): [6, 8, 11, 16, 25], ('ok_walk', 'O1'): [20],
       **{(n, 'O1'): [11, 12, 16] for n in ('bad_walk', 'bad_first', 'bad_int', 'bad_addr')}, **{(n, 'O1'): [11, 12] for n in ('bad_field', 'bad_par')}, ('bad_name', 'O1'): [16, 17, 22], ('bad_cond', 'O1'): [16, 20], ('bad_reload', 'O0'): [11, 15],
       ('bad_swap', 'O0'): [26, 27, 32, 34, 39, 41], ('bad_mask', 'O0'): [26, 27, 32, 34, 39, 41], ('bad_and', 'O0'): [26, 27, 32, 34, 39, 41], ('bad_wrap', 'O0'): [28, 29, 33, 37], ('bad_undef', 'O0'): [26, 27, 32, 34, 39, 41], ('bad_if', 'O0'): [28, 29, 33, 37], ('bad_part', 'O0'): [28, 29, 33, 37], ('bad_lit', 'O0'): [28, 29, 30, 31, 32, 33, 37, 41], ('bad_sole', 'O0'): [14], ('bad_hdr', 'O0'): [40, 41, 42, 43]}
for key, x in cases.items():
    same(' '.join(key), run(x)[1], ODD.get(key, []))

two = cases['ok_two', 'O2']
same('store counted from the array below', run(cases['bad_next', 'O2'])[0][15], (32, 16, border.READ))
same('two arrays without the text', run(two, '')[1], [4, 6, 7, 8, 10, 11, 15, 16, 24, 25])
same('one array without the text', run(cases['ok_str', 'O2'], '')[1], [])
same('a place of the wrong array', run(two, two['text'].replace('t[i] = n * i; u[i]', 'u[i] = n * i; t[i]'))[1] != [], True)
same('no text', run(cases['ok_sum', 'O0'], '')[1] != [], True)
for key in (('ok_two', 'O2'), ('ok_sum', 'O0')):
    same(f'{key[0]} in a unit that is not C', run(cases[key], c=False), run(cases[key], ''))
ROW = ('array', 8, ('scalar', 4))
KINDS = {'t': ROW, 'm': ('array', 2, ROW), 's': ('struct', 36, {'a': (0, ROW), 'n': (32, ('scalar', 4))})}


def reads(line, calls={}, exact=False):
    text = source.Source('#define N 8\n#define AT(x, k) x[k]\n#define LAST(x) AT(x, N)\n#define HIDE(x, k) x##k\nu32 f(u32 n) {\n u32 t[8];\n ' + line + '\n}\n').of_c()
    world = types.SimpleNamespace(vars={'t', 'm', 's', 'n', 'i', 'p', 'q', 'k'}, arrays={n: [Var(type=t, place=-64)] for n, t in KINDS.items()}, fixed={'k'}, made={'t': {(6, 6)}}, values={'SIX': 6, 'TEN': 10}, known={'u32', 'u8', 'f'}, mixed=set(), outer={'o': frozenset(), 'w': frozenset(['t'])}, sizes={'u32': 4, 'u8': 1, 'u64': 8}, grains={'n': 127, 'i': 127, 'p': ('to', 127, False)},
                                  own={**{n: [Var(type=t, place=-64)] for n, t in KINDS.items()}, 'n': [Var(type=('scalar', 4), size=4, place=-4)]})
    r = source.read(text, text.around(7, 2), world, calls)
    return 'wild' if r.wild else r.exact if exact else r.bad


for line in ('t[i] = n', 't[7] = n', 't[N - 1] = n', '*(t + i) = n', '*(t + 7) = n', '*t = n', 't[(n + i) % 8] = 1', 'i = n + sizeof(t) / sizeof(t[0])', 'm[1][7] = n', 'm[i][n & 7] = n', 's.n = s.a[7]', 'p = t', 'p = &t[i]',
             'i = f(t, 8) + 1', 'AT(t, 7) = n', 'AT(t, i) = n', 't[SIX] = 1', 'if (n < 8) t[n] = 1', 'p[8] = 1', 'i = p - t', 'i = __builtin_ctzl(n)', 't[__builtin_clz(n) & 7] = __builtin_popcountll(t[7])', 'u32 *q[2] = { t, t + 4 }',
             'memset(t, 0, sizeof(t))', 'memset(t, 0, 32)', 'memcpy(t, p, 32)', 'memcpy(&t[4], p, 16)', 'memset(m[1], 0, sizeof m[1])', 'i = (u32)t[i] + 1', 'n = sizeof(u32) + t[7]', 't[(i & ~1) & 7] = n', 't[(n & 3) + 4] = n', 't[p[i] & 7] = n', 't[i++] = n', 't[(u32)i] = n', '*t = *t + 8', '*(u32 *)t = n', '*(u32 *)(t) = n', 'i = n & t[7]', 'p = (u32 *)&t[4]', 'f(&n)'):
    same(line, reads(line), [])
same('the order of an atomic access', reads('i = t[7] + __ATOMIC_RELAXED'), [])
for line in ('i = t[7] + __ATOMIC_OTHER', 't[__ATOMIC_RELAXED] = n', 'i = __atomic_load_n(t + 8, __ATOMIC_RELAXED)', 'i = __atomic_load_n(&t[i], __ATOMIC_SEQ_CST)', '__atomic_store_n(&n, i, k), __atomic_store_n(t, i, k)'):
    same(line, reads(line), 'wild')
same('an atomic store to a variable', reads('__atomic_store_n(&n, t[1], __ATOMIC_RELEASE)', exact=True), [(-4, 0), (-60, -56)])
for line in ('t[8] = n', 't[N] = n', 'LAST(t) = n', '*(t + 8) = n', '*(t - 1) = n', 't[-1] = n', 't[TEN] = n', 'p = t + 8', 'p = &t[8]', 'm[0][8] = n', 'm[2][0] = n', 's.a[8] = n', 'if (n) t[8] = 1', 'i = n + t[8]', 'i = __builtin_ctz(t[8])', 'i = __builtin_bswap32(*(t + 8))', 'n = (u32)t[8]'):
    same(line, reads(line) not in ('wild', []), True)
same('t[8]', reads('t[8] = n'), [(-32, -28)])
same('m[1][8]', reads('m[1][8] = n'), [(0, 4)])
for line in ('*(8 + t) = n', 'HIDE(t, 8) = n', 'OTHER(t) = n', '((u8 *)t)[32] = n', '*(u32 *)((u8 *)t + 32) = n', '*(&t[0] + 8) = n', '(t)[8] = n', '(&t[0])[8] = n', 'memset(t, 0, 40)', 'memset(t, 0, sizeof(t) + 4)', 'memcpy(&t[4], p, 20)', 'memset(m[1], 0, 36)', 'memset(t, 0, n)', 'memcpy(p, t, 36)', '__builtin_memcpy(t, p, 40)', '__builtin_ctz_copy(t)', 't[__builtin_ctz(8) + 8] = n', '__builtin_bswap32(((u32 *)&t)[8])',
             't[0 * i + 8] = n', 't[i * 0 + 8] = n', 't[i - i + 8] = n', 't[k] = n', 't[i ? 8 : 8] = n', 't[1 ? 8 : i] = n', 't[i ? i : 8] = n', 't[i * 0 ? 8 : i] = n', 'm[i][8] = n', 'asm("" : "=m"(t))', 't[f(8)] = n', '(&s)->a[8] = n', '((t))[8] = n', '(t + 4)[4] = n', '(m[1])[8] = n', '((u8 *)(t))[32] = n', '((t) + 8)[0] = n',
             't[n > 3] = n', 't[i < 8 ? i : 0] = n', 't[6 + (n && 0)] = n', 't[!n] = n', 't[6 + ((n & 1) & 2)] = n', 't[(n | 6) & 6] = n', 't[6 + (n >> 31)] = n', 't[n ^ n] = n', 't[0xffffffffu + 7u] = n', 't[2 - 3] = n', 't[n = 6] = n', '6[t] = n', 'n[t + 1] = n', '*(&(t[2]) + 4) = n',
             '(&n)[1] = n', '*(1 + &n) = n', '*(struct hdr *)t = q[0]', '*(struct hdr *)&n = q[0]', '*(u64 *)&t[7] = n', 'i = (u32[2]){ n, n }[3]', 'f(n).a[9] = n', '(s).a[9] = n', 'memset(&n, 0, 8)'):
    same(line, reads(line), 'wild')
for line, want in (('t[2] = i', [(-56, -52)]), ('*t = i', [(-64, -60)]), ('t[2] = n', [(-56, -52), (-4, 0)]), ('p = t', []), ('t[i] = 1', []), ('m[1] [2] = 1', [(-24, -20)]), ('s.n = 1', [(-32, -28)]), ('memset(&t[1], 0, 8)', [(-60, -52)]), ('*(u8 *)t = 1', [(-64, -63)])):
    same(f'the place of {line}', reads(line, exact=True), want)
half = source.Source('u32 f(u32 n) {\n (u32[2]){ n, n }[3] = 1;\n}\n')
same('a value in braces that begins a statement', bool(source.read(half, half.around(2, 22), types.SimpleNamespace(vars={'n'}, arrays={}, fixed=set(), made={}, values={}, known={'u32'}, mixed=set(), outer={}), {}).wild), True)
same('memset that stays a call', reads('memset(t, 0, 40)', {'memset': 1}), [])
same('one of two stays a call', reads('memset(t, 0, 40), memset(t, 0, 4)', {'memset': 1}), 'wild')


FIELDS = ('struct', 24, {'lock': (0, ('scalar', 4)), 'word': (8, ('scalar', 8)), 'row': (16, ('array', 4, ('scalar', 2)))})


def atoms(line, more=''):
    text = source.Source('typedef unsigned char u8; typedef unsigned int u32; typedef unsigned long u64;\nu8 g[6]; static u64 h = 0; extern u32 e; u32 *a; struct s { u32 g; } z;\n' + more + 'void f(u32 h);\nvoid put(void) {\n u8 e;\n}\nu32 f(u32 n) {\n ' + line + '\n}\n')
    own = {'x': [Var(type=('scalar', 4))], 'y': [Var(type=('scalar', 8))], 'b': [Var(type=('scalar', 1))], 't': [Var(type=ROW)], 'q': [Var(type=('scalar', 8), aim=FIELDS)], 'p': [Var(type=('scalar', 8), aim=('scalar', 4))], 'v': [Var(type=('scalar', 8))], 'w': [Var(type=('scalar', 8), aim=('scalar', 4))]}
    world = types.SimpleNamespace(vars={*own, 'i'}, own=own, arrays={'t': own['t']}, outer={'w': frozenset(['t'])})
    return ' '.join(t[1] for t in source.atomics([t for t in source.scan(line)], world, text))


for line, want in (('__atomic_load_n(&x, 0)', '( x , 0 )'), ('__atomic_fetch_add(&g[i], 1, 0)', '( g [ i ] , 1 , 0 )'), ('i = __atomic_compare_exchange_n(&q->lock, &x, 1, 0, 5, 5)', 'i = ( q -> lock , x , 1 , 0 , 5 , 5 )'), ('__atomic_exchange_n(p, 1, 0)', '( * p , 1 , 0 )'),
                   ('__atomic_compare_exchange_n(&g[0], &b, 1, 0, 5, 5)', '( g [ 0 ] , b , 1 , 0 , 5 , 5 )'), ('__atomic_load(&q->row[2], &x, 0)', '( q -> row [ 2 ] , x , 0 )'), ('__atomic_compare_exchange(&h, &y, &y, 0, 5, 5)', '( h , y , y , 0 , 5 , 5 )'), ('__atomic_store_n(&v, 0, 0)', '( v , 0 , 0 )'),
                   ('__atomic_store_n(&x, __atomic_load_n(&e, 0), 0)', '( x , ( e , 0 ) , 0 )')):
    same(line, atoms(line), want)
for line in ('__atomic_compare_exchange_n(&h, &x, 1, 0, 5, 5)', '__atomic_compare_exchange_n(&q->word, &x, 1, 0, 5, 5)', '__atomic_compare_exchange_n(&y, p, 1, 0, 5, 5)', '__atomic_load(&y, &x, 0)', '__atomic_exchange(&x, &x, &b, 0)', '__atomic_compare_exchange(&x, &x, &b, 0, 5, 5)', '__atomic_store_n((u64 *)&x, 1, 0)',
             '__atomic_store_n(&x + 1, 1, 0)', '__atomic_store_n(p + 1, 1, 0)', '__atomic_store_n(v, 1, 0)', '__atomic_store_n(&t[1], 1, 0)', '__atomic_store_n(t, 1, 0)', '__atomic_store_n(w, 1, 0)', '__atomic_store_n(&*p, 1, 0)', '__atomic_store_n(&q->none, 1, 0)', '__atomic_store_n(&q->row, 1, 0)', '__atomic_store_n(i, 1, 0)',
             '__atomic_store_n(&a, 1, 0)', '__atomic_store_n(&z.g, 1, 0)', '__atomic_store_n(&put, 1, 0)', '__atomic_store_n(&none, 1, 0)', '__atomic_test_and_set(&x, 0)', '__sync_fetch_and_add(&x, 1)', '__atomic_load_n(x ? &x : &y, 0)'):
    same(line, atoms(line), ' '.join(t[1] for t in source.scan(line)))
for more in ('#define u32 u64\n', '#if X\nu64 e;\n#endif\n', '#if X\ntypedef u64 u32;\n#endif\n', '#undef e\n'):
    same(f'an atomic load after {more!r}', atoms('__atomic_load_n(&e, 0)', more), '__atomic_load_n ( & e , 0 )')


def loose(line, hits=None):
    text = source.Source('u32 f(u32 n) {\n u32 t[8], m[2][8];\n ' + line + '\n}\n')
    world = types.SimpleNamespace(vars={'t', 'm', 'n', 'i', 'p', 'w'}, arrays={n: [Var(type=KINDS[n], place=-64)] for n in ('t', 'm')}, fixed=set(), made={}, values={}, known={'u32', 'f'}, mixed=set(), outer={'w': frozenset(['t'])})
    r = source.read(text, text.around(3, 2), world, {})
    return (sorted(r.names), sorted(r.loose), r.through) if hits is None else [sorted(x) for x in r.hits] if hits else sum('t' in x for x in r.every)


same('fixed indexes are tight', loose('t[1] = m[0][3]'), (['m', 't'], [], False))
same('an array with a free index is loose', loose('t[1] = m[0][i]'), (['m', 't'], ['m'], False))
same('a pointer whose array is known', loose('*w = n'), (['t'], ['t'], False))
same('a pointer whose array is not known', loose('*p = n')[2], True)
same('an integer before the pointer', loose('*(i + w) = n')[2], True)
for line, want in (('u32 i = 1, *w = t', []), ('unsigned *p = t, *w = p', []), ('n = 1, *w = 2', [['t']]), ('u32 i = (n, *w)', [['t']]), ('u32 i = f(n, *w)', [['t']]), ('n, *w = 2', [['t']]), ('return n, *w', [['t']])):
    same(f'the accesses of {line!r}', loose(line, True), want)
for line, want in (('t[i] = n', 1), ('t[i] += n', 2), ('t[i]++', 2), ('++t[i]', 2), ('*w += 1', 2), ('(*w)++', 2), ('++*w', 2), ('w[1] -= 1', 2), ('*w++ = 1', 1), ('*++w = 1', 1), ('i += t[1]', 1), ('n = i++ + t[i]', 1), ('t[1] = t[i] + t[2]', 3), ('t[i] += *w', 3), ('p = t', 0), ('p = &t[i]', 0), ('i = t[1] == t[2]', 2)):
    same(f'the number of accesses of {line!r}', loose(line, False), want)
same('a pointer loaded through a pointer', loose('**w = n')[2], True)
for text, want in (('#define N 2\nu32 a;', '2'), ('#define N 2\n#define N 6\nu32 a;', None), ('#define N 2\n#undef N\nu32 a;', None), ('#if X\n#define N 2\n#endif\nu32 a;', None), ('/*\n#define N 2\n*/\nu32 a;', 'N')):
    said = source.Source(text)
    got = said.expand([('name', 'N', 9, 1)])
    same(f'the macro of {text!r}', got and got[0][1], want)
same('a macro after its use', source.Source('u32 a;\n#define N 2').expand([('name', 'N', 1, 1)]), None)
for text in ('#line 1\nu32 a;', '#if X\nvoid f() {\n#endif\n}', 'u32 a[\n#if X\n2\n#else\n6\n#endif\n];', 'u32 a<\\\n:2:>;', 'u32 a??(2:>;', 'u32 a<<:2:>;', '%:line 1\nu32 a;', '%:if X\nvoid f() {\n%:endif\n}', '%:define N 2 /*\n*/ + 1\nu32 a;'):
    same(f'a text that is not read: {text!r}', source.Source(text).of_c().torn, True)
same('signs of two characters outside of C', source.Source('u32 a<:2:>;').torn, True)
for text, want in (('u32 a<:2:> = <% 1, 2 %>;', 'u32 a[ 2]  = {  1, 2 } ;'), ('%:if X\nu32 a;\n  %:  endif', '# if X\nu32 a;\n  #   endif'), ('%:define N 2\nu32 a;', '# define N 2\nu32 a;'), ('u32 a<::>;', 'u32 a[ ] ;'), ('u32 a<:b<:1:>:>;', 'u32 a[ b[ 1] ] ;')):
    same(f'the signs of {text!r}', [(t.torn, t.toks, t.macros) for t in (source.Source(text).of_c(),)], [(False, source.Source(want).toks, source.Source(want).macros)])
for text in ('c = "a<:8:>";', "c = '%:';", 'c = "<%\\"%>";', 'c = a < b ? "<:" : ":>";'):
    same(f'the text in {text!r}', ''.join(t[1] for t in source.Source(text).of_c().toks).replace(' ', ''), text.replace(' ', ''))
for line in ('t<:8:> = n', '*(t + 8) = n<%', 'm[0]<:8:> = n'):
    same(line, reads(line) not in ('wild', []), True)
for end in ('\\\n', '\\ \n', '\\\t \n', '\\\r\n'):
    same(f'a macro over two lines, {end!r}', source.Source(f'#define A x {end} t[9]\nu32 a;').macros, {'A': (None, [('name', 'x'), ('name', 't'), ('op', '['), ('num', '9'), ('op', ']')])})
    same(f'a remark over two lines, {end!r}', [t[1] for t in source.Source(f'u32 a; // x {end} t[9] = 1;\nu32 b;').toks], ['u32', 'a', ';', 'u32', 'b', ';'])
for text in ('/\\\n/ u32 a;', 'u32 a = b +\\\n+ c;', 'u3\\\n2 a;', 'u32 a;\ru32 b;'):
    same(f'a text that is not read: {text!r}', source.Source(text).torn, True)
same('optimize in the text', [source.Source(t).tuned for t in ('__attribute__((optimize("O2"))) void f(void);', '#pragma GCC optimize ("O2")', 'void f(void);')], [True, True, False])
SAVE = ('stp x29, x30', 'a9be7bfd'), ('cbz w0', '34000060'), ('str x19', 'f9000bf3'), ('ldr x19', 'f9400bf3'), ('ldp', 'a8c27bfd'), ('ret', 'd65f03c0')


def kept(words, plain=False):
    f = types.SimpleNamespace(vars=[Var(name='t', line=2, type=ROW, array=True, home=('s', 24), stays=False, grain=None, size=8, one=False, firm=False, place=None, own=True, param=False, points=False)], arrays=True, inside=set(), times={}, plain=plain, c=True, said=[('f', 1)])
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
    with open(os.path.join(top, 'wide.c'), 'wb') as f:
        f.write(b'\xef\xbb\xbfint a;\r\n/* \xc3\xbc\xe2\x82\xac */ int b;\r\n')
    same('a column counts bytes', [t[1:] for t in source.load(os.path.join(top, 'wide.c'), None).toks], [('int', 1, 1), ('a', 1, 5), (';', 1, 6), ('int', 2, 13), ('b', 2, 17), (';', 2, 18)])

words = two['words'].split()
at = words.index('290403ff')
same('a store that meets two arrays', at in run(two, words=' '.join([*words[:at], f'{int("290403ff", 16) - (1 << 15):x}', *words[at + 1:]]))[1], True)

with open(os.path.join(HERE, 'places.json')) as f:
    lent = json.load(f)
NEED = {'fill2': [8], 'fill4': [16], 'mix': [4, 4]}


def handed(x, text=None, flat=False):
    vs = [Var(name=n, line=l, type=t and kind(t), array=a, home=h and tuple(h), stays=not h, grain=None, size=z, one=o, firm=f, place=None, own=own, param=param, points=points) for n, l, t, a, h, z, o, f, own, param, points in x['vars']]
    f = types.SimpleNamespace(vars=vs, arrays=any(v.array for v in vs), inside=set(x.get('inside', ())), times={}, plain=x['plain'], c=True, said=[(x['name'], next(k for k, l in enumerate(lent['text'].split(chr(10)), 1) if f"{x['name']}(" in l))])
    told, names = Told(x, lent['text'] if text is None else text), [n for _, n in x['calls']]
    told.known = {'u32', 'u8', 'u64', 'in', *NEED}
    told.elf = types.SimpleNamespace(jumps={}, relocs={0: {4 * i: (283, k, 0) for k, (i, _) in enumerate(x['calls'])}}, syms=[(n, 2, 1, 256 * sorted(NEED).index(n), 4) for n in names])
    told.frames = {(1, 256 * k): types.SimpleNamespace(flat=flat or n != 'mix') for k, n in enumerate(sorted(NEED))}
    code = b''.join(int(w, 16).to_bytes(4, 'little') for w in x['words'].split())
    down, fp, _ = border.steps(code)
    p = border.Proof(told, 0, 0, code, f, down, fp)
    said = p.lends()

    def fits(i, r, need):
        return (i, r) in said and all(v and v[1] is not None and said[i, r][0] <= v[1] and v[1] + need <= said[i, r][0] + said[i, r][1] for v in p.walk.given[i][r])
    return [f'@{i}:{r}:{-at}:{n}' + f':{max(how)}' * (max(how) > 0) for (i, r), (at, n, how) in said.items()], all(fits(i, r, need) for i, n in x['calls'] for r, need in enumerate(NEED[n]))


for x in lent['cases']:
    same(f'handed over in {x["name"]} {x["level"]}', handed(x), (x['said'], x['name'].endswith('_ok')))
    if x['name'].endswith('_bad') and x['name'] != 'part_bad':
        same(f'handed over in {x["name"]} {x["level"]} without the text', handed(x, '')[1], False)
shown = {(x['name'], x['level']): x for x in lent['cases']}
same('the only variable of the frame, without the text', handed(shown['ptr_ok', 'O1'], ''), (['@7:0:48:16'], True))
same('a scalar in memory beside the variable, without the text', handed(shown['part_bad', 'O0'], ''), ([], False))
same('two scalars, without the text', handed(shown['one_bad', 'O0'], '')[0], [])
same('a call that the text does not show', handed(shown['mid_ok', 'O0'], lent['text'].replace('fill2(a); fill2(&a[2])', 'copy2(a); copy2(&a[2])')), ([], False))
same('a float moves the registers', handed(shown['mix_bad', 'O0'], flat=True)[1], False)

taken, moved = lent['taken'], lent['moved']


def started(x, text=None, inside=None, said=True, taken=taken):
    vs = [Var(name=n, line=l, type=t and kind(t), array=a, home=h and tuple(h), stays=not h, grain=None, size=z, one=o, firm=f, place=None, own=own, param=param, points=points) for n, l, t, a, h, z, o, f, own, param, points in x['vars']]
    line = next(k for k, l in enumerate(taken['text'].split(chr(10)), 1) if f"{x['name']}(" in l)
    told = Told(x, taken['text'] if text is None else text)
    told.known, told.leans = {'u32', 'u64', 'duo', 'put', 'two', 'one', x['name']}, {}
    told.frames = {(0, 0): types.SimpleNamespace(vars=vs if said else [], arrays=any(v.array for v in vs), inside=set(x.get('inside', ()) if inside is None else inside), times={}, plain=x['plain'], c=True, said=[(x['name'], line)])}
    code = b''.join(int(w, 16).to_bytes(4, 'little') for w in x['words'].split())
    t = border.tokens(told, 0, 0, code)
    if taken is moved:
        return [k for k in t if k[:2] in ('&=', '&-', '&@')]
    return [int(k[3:]) for k in t if k.startswith('&-:')], '&*' in t, border.unsure(told, 0, 0), border.busy(code, {})


for x in taken['cases']:
    name, plain = f'the frame of {x["name"]} {x["level"]}', x['name'] == 'plain_ok'
    odd, armed, unsure, busy = started(x)
    same(name, (odd, armed, unsure), (x['odd'], not plain, bool(x['odd'])))
    same(f'{name} is wrong', bool(odd), x['name'].endswith('_bad'))
    if x['level'] == 'O0':
        same(f'{name} without the text', bool(started(x, '')[0]), True)
        same(f'{name} is used', busy, True)
    same(f'{name} without the variables', started(x, said=False)[:3], ([], False, False))
shown = {(x['name'], x['level']): x for x in taken['cases']}
same('a macro that the text does not hold', bool(started(shown['read_ok', 'O0'], taken['text'].replace('u32 r = p[0]', 'u32 r = PEEK(0)'))[0]), True)
same('the address goes to a function that returns a pointer', bool(started(shown['call_ok', 'O1'], taken['text'].replace('void put(', 'u32 *put('))[0]), True)

for order in ('__ATOMIC_RELAXED', '__ATOMIC_SEQ_CST', '__ATOMIC_OTHER'):
    for x in taken['cases']:
        if x['name'] in ('atom_ok', 'atom_bad'):
            line = next(l for l in taken['text'].split(chr(10)) if f"{x['name']}(" in l)
            at, more = line.index('3, 0)') + 3, len(order) - 1
            here = {**x, 'at': [[i, n, col + more * (col > at + 1)] for i, n, col in x['at']]}
            odd = started(here, taken['text'].replace(line, line.replace('3, 0)', f'3, {order})')))[0]
            same(f'{x["name"]} {x["level"]} with {order}', bool(odd) if order == '__ATOMIC_OTHER' else odd, True if order == '__ATOMIC_OTHER' else x['odd'])

for x in moved['cases']:
    same(f'the places of {x["name"]} {x["level"]}', started(x, taken=moved), x['said'])
shown = {x['name']: x['said'] for x in moved['cases']}
same('an array of a parameter is an array', ['&-:3' in shown[n] for n in ('given_bad', 'given_ok')], [True, False])
same('the array that the statement names, not the one that had the slot before', '&=14:32:16:1' in shown['slot_bad'], True)
same('an access that stands in a later line', [any(k.startswith('&-:') for k in shown[n]) for n in ('walk_bad', 'later_bad', 'base_bad', 'put_bad', 'mask_ok', 'slot_ok')], [True] * 4 + [False] * 2)

HEAD, TAIL = '#ifdef __cplusplus\nextern "C" {\n#endif\n', '\n#ifdef __cplusplus\n}\n#endif\n'


def wrapped(x, text, head=HEAD, tail=TAIL):
    n = head.count('\n')
    return {**x, 'text': head + text + tail, 'at': [[i, line and line + n, col] for i, line, col in x['at']], 'vars': [[v[0], v[1] + n, *v[2:]] for v in x['vars']]}


for key in (('ok_sum', 'O0'), ('ok_two', 'O2'), ('bad_fix', 'O0'), ('bad_mac', 'O0'), ('bad_ptr', 'O0'), ('bad_row', 'O2')):
    x = cases[key]
    same(f'{key[0]} below extern "C"', run(wrapped(x, x['text'])), run(x))
    same(f'{key[0]} below extern "C" in C++', run(wrapped(x, x['text']), c=False), run(x, ''))
for head, tail, read in ((HEAD, TAIL, True), ('#if defined(__cplusplus)\nextern "C"\n{\n#endif /* C */\n', '\n# if defined ( __cplusplus )\n} // extern "C"\n# endif\n', True), ('#if defined __cplusplus\nextern "C" {\n#endif\n', TAIL, True),
                         (HEAD, '', False), ('', TAIL, False), (TAIL, HEAD, False), (HEAD + HEAD, TAIL + TAIL, False), (HEAD, TAIL + HEAD + TAIL, True), ('#define __cplusplus 1\n' + HEAD, TAIL, False), (HEAD, '\n#undef __cplusplus' + TAIL, False),
                         ('#ifdef __CPLUSPLUS\nextern "C" {\n#endif\n', TAIL, False), ('#ifndef __cplusplus\nextern "C" {\n#endif\n', TAIL, False), ('#ifdef __cplusplus\nextern "C" {\n#else\n#endif\n', TAIL, False),
                         ('#ifdef __cplusplus\nextern "C" {\n#define N 9\n#endif\n', TAIL, False), ('#ifdef __cplusplus\nextern "C" { u32 g;\n#endif\n', TAIL, False), ('#if defined(__cplusplus) && X\nextern "C" {\n#endif\n', TAIL, False),
                         ('#ifdef __cplusplus\nnamespace a {\n#endif\n', TAIL, False), (HEAD, '\n}\n', False)):
    text = head + 'u32 f(u32 n) {\n return n;\n}' + tail
    got = source.Source(text)
    same(f'{text!r} is read as C', (got.torn, got.of_c().torn), (True, not read))
    if read:
        same(f'the function in {text!r}', got.of_c().body('f', head.count('\n') + 1) is not None, True)
for text in ('u32 f(u32 n) {\n' + HEAD + ' }' + TAIL + ' return n;\n}\n', 'u32 f(u32 n) {\n if (n) {' + TAIL + ' n = 1; }' + HEAD + ' return n;\n}\n', HEAD + 'u32 f(u32 n) {\n if (n) {' + TAIL + ' n = 1; }\n return n;\n}\n'):
    same(f'{text!r} is not read', source.Source(text).of_c().torn, True)

far_unk_code = b''.join(w.to_bytes(4, 'little') for w in (0x34000060, 0x910043e9, 0x14000002, 0x52800029, 0xb8696800, 0xd65f03c0))
far_unk_walk = border.Walk(far_unk_code, set(), {}, lambda a: None)
same('register-offset load with FAR + unknown stays unknown', None in far_unk_walk.seen.get(4, set()), True)

for w in wrong:
    print('WRONG', w)
print(f'{len(cases) + len(lent["cases"]) + len(taken["cases"]) + len(moved["cases"])} functions, {len(wrong)} wrong')
sys.exit(bool(wrong))
