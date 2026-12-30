import json
import random
import re
import struct

VERSION = 3
FAMS = {}
GROUP = {}
for g, ks in {'A': 'read write null freed freed_twice unwritten div0 min_div shift contract nullfn end', 'B': 'align float_int const_write dangling heap_unwritten falls stack format',
              'C': 'signed ptr_arith inner bool no_return vla unreachable builtin0 nonnull fn_type', 'D': 'restrict unseq'}.items():
    for k in ks.split():
        GROUP[k] = g
NEVER = ['race', 'alias', 'longjmp']
def counts(m):
    return m['level'] == 'O0' if m['group'] == 'C' and m['build'] == 'checked' else m['core'] == '1'


def beside(m):
    return m['group'] == 'C' and m['build'] == 'checked' and m['level'] != 'O0' and m['core'] == '1'


SIZE = {'u8': 1, 'i8': 1, 'bool': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'f32': 4, 'u64': 8, 'i64': 8, 'f64': 8}
MARK = '\x01'

TYPES = '''typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long u64;
typedef signed char i8;
typedef short i16;
typedef int i32;
typedef long i64;
typedef float f32;
typedef double f64;
'''
PROTO = {
    'memcpy': 'void *memcpy(void *, const void *, u64) __attribute__((nonnull(1, 2)));', 'memmove': 'void *memmove(void *, const void *, u64) __attribute__((nonnull(1, 2)));',
    'memset': 'void *memset(void *, int, u64) __attribute__((nonnull(1)));', 'strlen': 'u64 strlen(const char *) __attribute__((nonnull(1)));',
    'strcpy': 'char *strcpy(char *, const char *) __attribute__((nonnull(1, 2)));', 'strncpy': 'char *strncpy(char *, const char *, u64) __attribute__((nonnull(1, 2)));',
    'malloc': 'void *malloc(u64);', 'calloc': 'void *calloc(u64, u64);', 'realloc': 'void *realloc(void *, u64);', 'free': 'void free(void *);',
    'snprintf': 'int snprintf(char *, u64, const char *, ...);', 'printf': 'int printf(const char *, ...);',
    'ext_get': 'u32 ext_get(u32);', 'ext_put': 'void ext_put(u32);', 'ext_sum': 'u32 ext_sum(const u8 *, u64);', 'ext_log': 'void ext_log(const char *, ...);',
    'ext_fail': 'void ext_fail(void) __attribute__((noreturn));',
}
CONTRACT = {
    'memcpy': 'C standard', 'memmove': 'C standard', 'memset': 'C standard', 'strlen': 'C standard', 'strcpy': 'C standard', 'strncpy': 'C standard', 'malloc': 'C standard, may give null',
    'calloc': 'C standard, may give null', 'realloc': 'C standard, may give null', 'free': 'C standard', 'snprintf': 'C standard', 'printf': 'C standard',
    'ext_get': 'any value, touches nothing of the caller', 'ext_put': 'touches nothing of the caller', 'ext_sum': 'reads n bytes from p on', 'ext_log': 'reads the text f', 'ext_fail': 'never returns',
}


LOW = {'i32': '(-2147483647 - 1)', 'i64': '(-9223372036854775807l - 1)'}
BIG = {'i32': (1 << 31) - 1, 'i64': (1 << 63) - 1}


def word(r, n):
    return ''.join(r.choice('abcdefghiklmnoprstu') for _ in range(n))


def table(r, n, hole):
    names = [f'$n_f{i}_ok' for i in range(n)]
    ops = r.sample(['x + 3', 'x * 5', 'x ^ 77', 'x - 9', 'x >> 3', '~x', 'x | 1', 'x << 2'], n)
    text = ''.join(f'\nstatic __attribute__((noinline)) u32 {a}(u32 x)\n{{\n  return {o};\n}}\n' for a, o in zip(names, ops))
    ent = ['0' if i == hole else a for i, a in enumerate(names)]
    text += f'\nstatic u32 (*const $n_tab[{n}])(u32) = {{{", ".join(ent)}}};\n'
    return text.replace(f'\nstatic __attribute__((noinline)) u32 {names[hole]}(u32 x)\n{{\n  return {ops[hole]};\n}}\n', '') if hole is not None else text


def fam(kind, cxx=False):
    def reg(f):
        assert kind in GROUP and f.__name__ not in FAMS, f.__name__
        f.kind, f.cxx = kind, cxx
        FAMS[f.__name__] = f
        return f
    return reg


def fill(text, var):
    for _ in range(8):
        def one(m):
            for n in range(len(m[1]), 0, -1):
                if m[1][:n] in var:
                    return str(var[m[1][:n]]) + m[1][n:]
            raise KeyError(m[1])
        new = re.sub(r'\$([a-z]+)', one, text)
        if new == text:
            return text
        text = new
    raise ValueError(text)


def fillall(x, var):
    if isinstance(x, str):
        return fill(x, var)
    if isinstance(x, dict):
        return {k: fillall(v, var) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [fillall(v, var) for v in x]
    return x


def arg(s):
    if not isinstance(s, str) or '*' not in s:
        return s
    m = re.fullmatch(r'(\w+)\*(?:@(\d+)|#(\d+)|(0))(\??)(\^?)', s)
    d = {'ptr': m[1]}
    if m[2]:
        d['len'] = int(m[2])
    elif m[3]:
        d['count'] = int(m[3])
    else:
        d['zero'] = True
    if m[5]:
        d['null'] = True
    if m[6]:
        d['out'] = True
    return d


class Inst:
    pass


def make(name, nr, seed):
    f = FAMS[name]
    r = random.Random(f'{seed}:{name}:{nr}')
    d = f(r)
    o = Inst()
    o.family, o.nr, o.kind, o.group, o.cxx = name, nr, f.kind, GROUP[f.kind], f.cxx
    o.prefix = f'{name}{nr}'
    o.trigger, o.basis = d['trigger'], d.get('text', '')
    o.limit = d.get('limit', 200000)
    base = dict(d.get('v', {}), n=o.prefix, m=MARK)
    var = {w: dict(base, w=w, **d.get(w, {})) for w in ('ok', 'bad')}
    out = []
    head = d.get('head', '')
    if head:
        out += [fill(head, dict(var[w], w=w)).strip('\n') for w in (('ok', 'bad') if '$w' in head else ('ok',))]
    for w in ('ok', 'bad'):
        for t in (d.get('mid'), d.get('twins') or d.get(w + 't')):
            if t:
                out.append(fill(t, var[w]).strip('\n'))
    text = '\n\n'.join(out) + '\n'
    use = [u for u in PROTO if re.search(r'\b' + u + r'\(', text)]
    assert set(d.get('use', use)) == set(use), (name, use)
    pre = ''.join(PROTO[u] + '\n' for u in use)
    if f.cxx:
        text = '#ifdef __cplusplus\nextern "C" {\n#endif\n\n' + pre + '\n' * bool(pre) + text + '\n#ifdef __cplusplus\n}\n#endif\n'
    else:
        text = pre + '\n' * bool(pre) + text
    text = TYPES + '\n' + text
    lines, o.marks = [], []
    for i, l in enumerate(text.split('\n'), 1):
        if MARK in l:
            l = l.replace(MARK, '')
            o.marks.append(i)
        lines.append(l.rstrip())
    o.text = '\n'.join(lines)
    o.funcs = []

    def add(suffix, args, ret, role, w):
        fn = f'{o.prefix}_{suffix}'
        o.funcs.append(dict(name=fn, args=[arg(a) for a in fillall(args, var[w])], ret=arg(fillall(ret, var[w])), role=role, twin='bad' if suffix.endswith('bad') else 'ok'))
    for k, (a, t) in d.get('helpers', {}).items():
        add(k, a, t, 'helper', 'ok')
    for w in ('ok', 'bad'):
        for k, (a, t) in d.get('midfn', {}).items():
            add(f'{k}_{w}', a, t, 'helper', w)
    for w in ('ok', 'bad'):
        add(w, d['args'], d['ret'], 'main', w)

    def num(x):
        return int(x) if isinstance(x, str) else x
    o.tries = [{k: num(v) for k, v in fillall(t, var['ok']).items()} for t in d.get('tries', [])]
    for q in o.funcs:
        m = [x for x in re.finditer(r'^[^\n;{}#=]*\b' + q['name'] + r'\([^;{}]*\)\s*\{', o.text, re.M)]
        assert m, (q['name'], 'no text')
        a = o.text.count('\n', 0, m[0].start()) + 1
        b = o.text.count('\n', 0, o.text.index('\n}', m[0].end() - 1)) + 2
        q['lines'] = (a, b)
        q['line'] = next((x for x in o.marks if a <= x <= b), 0)
    return o


def sig(q, obj):
    return {'name': q['name'], 'object': obj, 'args': q['args'], 'ret': q['ret']}


def dump(x):
    return json.dumps(x, separators=(', ', ': '))


def symbols(path):
    b = open(path, 'rb').read()
    off, num = struct.unpack_from('<Q', b, 40)[0], struct.unpack_from('<H', b, 60)[0]
    secs = [struct.unpack_from('<IIQQQQIIQQ', b, off + 64 * i) for i in range(num)]
    out = []
    for s in secs:
        if s[1] == 2:
            names = secs[s[6]][4]
            for k in range(s[5] // 24):
                n, info, _, shn, val, size = struct.unpack_from('<IBBHQQ', b, s[4] + 24 * k)
                a = names + n
                out.append((b[a:b.index(b'\0', a)].decode(), info & 15, info >> 4, shn, val, size))
    return out
