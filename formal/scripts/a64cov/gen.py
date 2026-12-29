import argparse, json, os, random, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
SIZE = {'u8': 1, 'i8': 1, 'bool': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'f32': 4, 'enum': 4, 'u64': 8, 'i64': 8, 'f64': 8}
INT = ['u8', 'i8', 'u16', 'i16', 'u32', 'i32', 'u64', 'i64']
GROUP = {'int': INT, 'uint': INT[::2], 'sint': INT[1::2], 'small': INT[:4], 'flt': ['f32', 'f64'], 'any': INT + ['f32', 'f64'], 'all': INT + ['f32', 'f64', 'bool', 'enum']}
SUM = {'f32': 'f32', 'f64': 'f64', 'u64': 'u64', 'i64': 'u64'}
TWINS = ['ok', 'bad', 'bad2']
AXES = {
    'el': INT + ['bool', 'enum', 'bits', 'f32', 'f64', 'struct', 'ptr'],
    'pl': ['arglen', 'argfix', 'local', 'global', 'const', 'field', 'nested', 'node', 'heap', '2d'],
    'ac': ['index', 'walk', 'end', 'stride', 'offset', 'mask', 'clamp', 'sentinel', 'table2'],
    'ct': ['straight', 'ifs', 'switchs', 'switchl', 'for', 'while', 'do', 'nest', 'exit', 'goto', 'rec', 'tail', 'short'],
    'ca': ['none', 'own', 'unknown', 'lib', 'fnptr', 'variadic', 'noret'],
    'id': ['parser', 'token', 'checksum', 'hash', 'sort', 'search', 'strbuild', 'numtext', 'bignum', 'ring', 'bitmap', 'base64', 'utf8', 'matrix', 'filter', 'alloc', 'state', 'packet', 'runlen', 'dates'],
}
MISTAKES = {'offbyone', 'nocheck', 'elemsize', 'signedcmp', 'sizeoverflow', 'unterminated', 'divzero', 'shift', 'uninit', 'uaf', 'doublefree', 'nonull', 'endless'}
LEVELS = ['O0', 'O1', 'O2', 'O3', 'Os']
COMPILERS = ['gcc', 'clang']
FLAGS = ['ssp', 'bti', 'pic', 'noat', 'v82']
PRELUDE = '''typedef unsigned char u8; typedef signed char i8; typedef unsigned short u16; typedef short i16; typedef unsigned int u32; typedef int i32;
typedef unsigned long u64; typedef long i64; typedef float f32; typedef double f64; typedef _Bool bool; typedef __builtin_va_list va_list;
typedef enum { QA, QB, QC, QD } en;
void *memcpy(void *, const void *, u64); void *memmove(void *, const void *, u64); void *memset(void *, int, u64); int memcmp(const void *, const void *, u64);
u64 strlen(const char *); char *strcpy(char *, const char *); char *strncpy(char *, const char *, u64); int strcmp(const char *, const char *); char *strchr(const char *, int);
void *malloc(u64); void *calloc(u64, u64); void *realloc(void *, u64); void free(void *); int snprintf(char *, u64, const char *, ...);
void abort(void) __attribute__((noreturn)); void exit(int) __attribute__((noreturn)); void ext_fail(void) __attribute__((noreturn));
u32 ext_get(u32); void ext_put(u32); i64 ext_read(u8 *, u64); u32 ext_sum(const u8 *, u64); void ext_log(const char *, ...);
'''
HEAD = 'object function family inst twin role mistake compiler level flag el pl ac ct ca id src'.split()


def load(path):
    out = []
    with open(path) as f:
        blocks = re.split(r'^== ', f.read(), flags=re.M)[1:]
    for b in blocks:
        head, *lines = b.rstrip('\n').split('\n')
        name, given, axes, wrong = [x.strip() for x in head.split('|')]
        fam = {'name': name, 'vars': given, 'axes': dict(x.split('=') for x in axes.split()), 'wrong': wrong.split(' ')[0].split('¦'), 'sigs': [], 'code': []}
        fam['flags'] = wrong.partition(' fl=')[2].split('+') if ' fl=' in wrong else []
        for l in lines:
            if l.startswith('@@'):
                fam['vars'] += ' ' + l[2:]
            elif m := re.match(r'sig( \S+)?: (.*)', l):
                fam['sigs'].append(((m[1] or '@').strip(), m[2]))
            else:
                fam['code'].append(l)
        for m in fam['wrong']:
            if m not in MISTAKES:
                raise SystemExit(f'{name}: no mistake is called {m}')
        out.append(fam)
    return out


def pick(text, twin):
    def one(m):
        a = m[1].split('¦')
        return a[twin] if twin < len(a) else a[0]
    return re.sub('«([^«»]*)»', one, text)


def number(text):
    return int(eval(text, {'__builtins__': {}}))


def typed(t):
    t = t.strip()
    if t.startswith('j:'):
        return eval(t[2:], {'__builtins__': {}})
    null = t.startswith('?')
    t = t.lstrip('?')
    if t.startswith('z:'):
        d = {'ptr': t[2:], 'zero': True}
    elif t.startswith('p:'):
        t, _, name = t[2:].partition('!')
        ptr, how, rest = re.fullmatch(r'(\w+)([@*%]?)(.*)', t).groups()
        d = {'ptr': ptr}
        if how == '@':
            d['len'] = int(rest)
        elif how == '*':
            d['count'] = number(rest)
        elif how == '%':
            args, mul, add = re.fullmatch(r'([\d,]+)\*(\d+)\+(\d+)', rest).groups()
            args = [int(x) for x in args.split(',')]
            if mul == '1' and add == '0' and len(args) == 1:
                d['len'] = args[0]
            else:
                d['size'] = {'args': args, 'mul': int(mul), 'add': int(add)}
        if name:
            d['type'] = 'struct ' + name
    else:
        d = t
    if null:
        d['null'] = True
    return d


def signature(text):
    if isinstance(text, tuple):
        return text
    args, ret = text.rsplit('->', 1)
    return [typed(x) for x in args.split(';') if x.strip()], typed(ret)


def instance(fam, seed, nr, name=None):
    rng = random.Random(f'{seed}:{fam["name"]}:{nr}')
    name = name or f'{fam["name"]}{nr}'
    var = {}
    for w in fam['vars'].split():
        k, v = w.split(':')
        var[k] = rng.choice([x for y in v.split(',') for x in GROUP.get(y, [y])])
    t = var.get('T')
    c, s = dict(var), dict(var)
    if t:
        for d in (c, s):
            d.update(A=SUM.get(t, 'u32'), Z=str(SIZE[t]), W=str(8 * SIZE[t]))
        c['T'], s['T'] = 'en' if t == 'enum' else t, 'u32' if t == 'enum' else t

    def fill(text, d):
        return re.sub(r'\$([A-Z])', lambda m: d[m[1]], text)
    code = '\n'.join(fam['code'])
    shared, _, each = code.partition('\n--\n') if '\n--\n' in code else ('', '', code)
    text, funs = [PRELUDE, fill(shared, c).replace('#', name)], []
    for i in range(len(fam['wrong']) + 1):
        mine = f'{name}_{TWINS[i]}'
        text.append(pick(fill(each, c), i).replace('#', name).replace('@', mine))
        for who, sig in fam['sigs']:
            args, ret = signature(sig if isinstance(sig, tuple) else pick(fill(sig, s), i))
            funs.append({'name': who.replace('@', mine), 'twin': TWINS[i], 'role': 'main' if who == '@' else 'helper', 'mistake': fam['wrong'][i - 1] if i else '-', 'args': args, 'ret': ret})
    axes = {k: v.replace('$T', t or '') for k, v in fam['axes'].items()}
    for k, v in axes.items():
        if bad := [x for x in v.split('+') if x not in AXES[k]]:
            raise SystemExit(f'{name}: {k} has no value {bad}')
    return {'family': fam['name'], 'inst': name, 'text': '\n'.join(x for x in text if x) + '\n', 'funs': funs, 'axes': axes}


def configs(i, full, extra, flags):
    every = [(c, l, '-') for l in LEVELS for c in COMPILERS]
    out = every if full else [every[(3 * i + k * 7) % 10] for k in range(extra)]
    if full:
        c, l, _ = every[(7 * i + i // 10) % 10]
        out = out + [(c, l, FLAGS[i % 5])]
        out += [x for x in ((c, l, f) for f in flags for c, l in (('gcc', 'O0'), ('gcc', 'O2'), ('clang', 'O2'))) if x not in out]
    elif i % 4 == 0:
        c, l, _ = out[0]
        out = [(c, l, FLAGS[i // 4 % 5])] + out[1:]
    return out


def write(out, made):
    os.makedirs(os.path.join(out, 'src'), exist_ok=True)
    plan, meta = [], {}
    for x, cs in made:
        with open(os.path.join(out, 'src', x['inst'] + '.c'), 'w') as f:
            f.write(x['text'])
        if x['inst'] in meta:
            raise SystemExit(f'{x["inst"]}: made twice')
        meta[x['inst']] = {k: x[k] for k in ('family', 'funs', 'axes')}
        plan += [(x['inst'], *c) for c in cs]
    with open(os.path.join(out, 'plan.tsv'), 'w') as f:
        f.writelines('\t'.join(p) + '\n' for p in plan)
    with open(os.path.join(out, 'meta.json'), 'w') as f:
        json.dump(meta, f, indent=0, sort_keys=True)
    print(f'{len(made)} sources, {len(plan)} objects, {len({x["family"] for x, _ in made})} families')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('--seed', type=int, default=20261229)
    ap.add_argument('--families', nargs='+', default=[os.path.join(HERE, 'gen_open.txt')], help='files of families; each gets all levels of both compilers')
    ap.add_argument('--again', nargs='*', default=[], help='files of families that get new parameters and three builds each')
    ap.add_argument('--first', type=int, default=1, help='number of the first instance')
    ap.add_argument('--variants', type=int, default=1)
    ap.add_argument('--mix', type=int, default=0, help='at most this many functions of the pair table; 0 is all that the pairs need')
    a = ap.parse_args()
    sys.path.insert(0, HERE)
    sys.dont_write_bytecode = True
    import gen_mix
    made = []
    for files, full in ((a.families, True), (a.again, False)):
        for p in files:
            for fam in load(p):
                for v in range(a.variants):
                    made.append((instance(fam, a.seed, a.first + v), configs(len(made), full, 3, fam['flags'])))
    for i, fam in enumerate(gen_mix.families(a.seed, a.mix)):
        made.append((instance(fam, a.seed, a.first, fam['name'] + str(i + 1000 * a.first)), configs(i, False, 1, [])))
    write(a.out, made)


if __name__ == '__main__':
    main()
