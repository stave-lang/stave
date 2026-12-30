import itertools, random

import gen

KERNEL = {
    'parser': ('', "if (v - '0' < 10) h = h * 10 + (v - '0'); else h ^= 1;", None),
    'token': ('u32 cnt = 0; bool in = 0;', 'if (v == 32) { cnt++; in = 0; } else if (!in) { in = 1; h += cnt; }', None),
    'checksum': ('u32 lo = 1;', 'lo = (lo + (v & 255)) % 65521; h = (h + lo) % 65521;', None),
    'hash': ('u32 bk[8] = { 0 };', 'bk[v & «7¦15»] += 1; h = h * 31 ^ bk[v & 7];', 'offbyone'),
    'sort': ('u32 top[4] = { 0 };', 'if (v > top[3]) { u32 j = 3; while («j > 0 && ¦»top[j - 1] < v) { top[j] = top[j - 1]; j--; } top[j] = v; } h ^= top[0];', 'nocheck'),
    'search': ('u32 at = 0;', 'at++; if (v == k) h = at;', None),
    'strbuild': ('u8 s[16] = { 0 }; u32 sl = 0;', "if (sl < «15¦16») s[sl++] = 'a' + (v & 15); s[sl] = 0; h ^= s[sl / 2];", 'offbyone'),
    'numtext': ('', "{ u8 t[«10¦8»]; u32 m = 0, d = v; do { t[m++] = '0' + d % 10; d /= 10; } while (d); h += t[m - 1]; }", 'offbyone'),
    'bignum': ('u32 big[2] = { 0 };', '{ u64 c = (u64)big[0] * 31 + v; big[0] = (u32)c; big[1] = big[1] * 31 + (u32)(c >> 32); h = big[1] ^ big[0]; }', None),
    'ring': ('u32 rg[4] = { 0 }, rp = 0;', 'h += v - rg[rp & 3]; rg[rp++ & «3¦7»] = v;', 'offbyone'),
    'bitmap': ('u32 bm[4] = { 0 };', 'bm[v >> 5 & 3] |= 1u << «(v & 31)¦v»; h ^= bm[v & 3];', 'shift'),
    'base64': ('', 'h = h * 3 + b6#[«v & 63¦v»];', 'nocheck'),
    'utf8': ('u32 need = 0;', 'if (need) { need--; h = h << 6 | (v & 63); } else if (v >= 192) { need = v >= 224 ? 2 : 1; h = v & 31; } else h += v;', None),
    'matrix': ('u32 mt[2][2] = { { 1, 0 }, { 0, 1 } };', 'mt[v & 1][h & «1¦3»] += v; h ^= mt[0][0] * mt[1][1];', 'offbyone'),
    'filter': ('u32 z = 0;', 'z = (z * 3 + v * 5) >> 2; h += «z¦z / (v & 7)»;', 'divzero'),
    'alloc': ('u32 pool[8], used = 0;', 'if (used «+ 2 <= 8¦< 8») { pool[used] = v; pool[used + «1¦2»] = h; used += «2¦3»; h ^= pool[0]; }', 'offbyone'),
    'state': ('u32 st = 0;', 'switch (st) { case 0: st = v & 1 ? 1 : 2; break; case 1: st = v & 2 ? 0 : 2; h++; break; default: st = 0; h ^= v; } h += st;', None),
    'packet': ('', 'h = h << 8 | (v & 255); if ((v >> 4 & 15) == 4) h = __builtin_bswap32(h);', None),
    'runlen': ('u32 run = 0, prev = 0;', 'if (v == prev) run++; else { h = h * 7 + run; run = 1; prev = v; }', None),
    'dates': ('', 'h += md#[v % «12¦13»] + (v % 4 == 0);', 'offbyone'),
}
TABLES = {
    'base64': 'static const u8 b6#[64] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";',
    'dates': 'static const u8 md#[12] = { 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 };',
}


def element(el):
    if el == 'enum':
        return dict(c='enum ek#', decl='enum ek# { EA#, EB#, EC#, ED# };', val=lambda e: f'(u32){e}', put=lambda e, v: f'{e} = (enum ek#)(({v}) & 3);', const='EC#', size=4, unit='u32', per=1)
    if el == 'bits':
        return dict(c='struct bt#', decl='struct bt# { u32 lo : 5, hi : 11, on : 1; };', val=lambda e: f'({e}.on ? {e}.lo : {e}.hi)',
                    put=lambda e, v: f'{e} = (struct bt#){{ ({v}) & 31, ({v}) >> 5 & 2047, ({v}) & 1 }};', const='{ 3, 9, 1 }', size=4, unit='u32', per=1)
    if el == 'struct':
        return dict(c='struct el#', decl='struct el# { u16 a; u8 c; u32 b; };', val=lambda e: f'({e}.a ^ {e}.b)', put=lambda e, v: f'{e}.a = (u16)({v}); {e}.c = 1; {e}.b = ({v}) * 3;', const='{ 7, 1, 70000 }', size=8, unit='u32', per=2)
    if el == 'ptr':
        return dict(c='u32 *', decl='u32 tg#[8];', val=lambda e: f'{e}[1]', put=lambda e, v: f'{e} = &tg#[({v}) & 3];', const='tg# + 2', size=8, unit={'ptr': 'u32', 'count': 2}, per=1)
    if el in ('f32', 'f64'):
        return dict(c=el, decl='', val=lambda e: f'((u32)({e} * 2 > 5) + (u32)({e} < 0) * 2)', put=lambda e, v: f'{e} = ({el})({v}) / 8;', const='2.75', size=gen.SIZE[el], unit=el, per=1)
    if el == 'bool':
        return dict(c='bool', decl='', val=lambda e: f'(u32){e}', put=lambda e, v: f'{e} = ({v}) & 1;', const='1', size=1, unit='bool', per=1)
    return dict(c=el, decl='', val=lambda e: f'(u32){e}', put=lambda e, v: f'{e} = ({el})({v});', const='5', size=gen.SIZE[el], unit=el, per=1)


def inside(e, n, at):
    return [{'at': at + 8 * i, 'ptr': 'u32', 'count': 2} for i in range(n)] if isinstance(e['unit'], dict) else []


def block(size, align, name, fields, **more):
    unit = 8 if align == 8 else 4
    d = {'ptr': f'u{8 * unit}', 'count': size // unit, 'type': f'struct {name}', **more}
    if fields:
        d['fields'] = fields
    return d


def up(n, a):
    return (n + a - 1) // a * a


def place(pl, e, n, wrong):
    t, per = e['c'], e['per']
    many = lambda k: {'ptr': e['unit'], 'count': k * per}
    init = lambda stop: f'for (u32 j = 0; j < {stop}; j++) {{ {e["put"]("a[j]", "k * (j + 3)")} }}'
    al = max(4, min(8, e['size']) if e['size'] != 8 or e['per'] == 1 else 4)
    p = dict(decl='', args=[], sig=[], pre='', post='', len=str(n), at=lambda i: f'a[{i}]', open='', shut='', tail='')
    if pl == 'arglen':
        sig = {'ptr': e['unit'], 'len': 1} if per == 1 else {'ptr': e['unit'], 'size': {'args': [1], 'mul': per, 'add': 0}, 'type': 'struct el'}
        p.update(args=[f'const {t} *a' if e['size'] != 8 or t != 'u32 *' else 'u32 **a', 'u32 n'], pass_=['a', 'n'], sig=[sig, 'u32'], len='n')
    elif pl == 'argfix':
        p.update(args=[f'{t} *a'], pass_=['a'], sig=[many(n)])
    elif pl == 'local':
        p.update(pre=f'{t} a[{n}]; ' + init(f'{n} «¦- 1»' if wrong == 'uninit' else n))
    elif pl == 'global':
        first = f'static {t}gl#[{n}] = {{ ' + ', '.join([e['const']] * n) + ' };' if t == 'u32 *' else f'{t} gl#[{n}];'
        p.update(decl=first, at=lambda i: f'gl#[{i}]')
    elif pl == 'const':
        kind = 'static u32 *const ' if t == 'u32 *' else f'static const {t} '
        p.update(decl=f'{kind}ko#[{n}] = {{ ' + ', '.join([e['const']] * n) + ' };', at=lambda i: f'ko#[{i}]')
    elif pl == 'field':
        off = up(4, al)
        p.update(decl=f'struct fs# {{ u32 tag; {t} d[{n}]; }};', args=['struct fs# *p'], pass_=['p'], sig=[block(up(off + n * e['size'], al), al, 'fs', inside(e, n, off))], at=lambda i: f'p->d[{i}]')
    elif pl == 'nested':
        off = up(8, al)
        p.update(decl=f'struct ns# {{ struct {{ u32 z, tag; {t} d[{n}]; }} in; }};', args=['struct ns# *p'], pass_=['p'],
                 sig=[block(up(off + n * e['size'], al), al, 'ns', inside(e, n, off))], at=lambda i: f'p->in.d[{i}]')
    elif pl == 'node':
        p.update(decl=f'struct nd# {{ struct nd# *next; {t} d[{n}]; }};', args=['struct nd# *l'], pass_=['l'], sig=[block(up(8 + n * e['size'], 8), 8, 'nd', inside(e, n, 8), link=[0], null=True)],
                 at=lambda i: f'w->d[{i}]')
        if wrong == 'nonull':
            p.update(open='struct nd# *w = l; «while (w) {¦do {»', shut='w = w->next; } «¦while (w);»')
        else:
            p.update(open='for (struct nd# *w = l; w; w = w->next) {', shut='}')
    elif pl == 'heap':
        test = '«if (!a) return 0;¦»' if wrong == 'nonull' else 'if (!a) return 0;'
        size = f'{n} * sizeof({"«" + t + "¦u8»" if wrong == "elemsize" else t})'
        p.update(pre=f'{t} *a = malloc({size}); {test} ' + init(n), post='«h += ' + e['val']('a[1]') + '; free(a);¦free(a); h += ' + e['val']('a[1]') + ';»' if wrong == 'uaf' else 'free(a);')
    elif pl == '2d':
        p.update(args=[f'{t} (*a)[4]'], pass_=['a'], sig=[many(n)], at=lambda i: f'a[({i}) / 4][({i}) % 4]')
    p.setdefault('pass_', [])
    return p


def build(tup, name, rng):
    el, pl, ac, ct, ca, idiom = tup
    e, n = element(el), rng.choice([8, 16])
    state, step, kwrong = KERNEL[idiom]
    loops = ct in ('for', 'while', 'do', 'nest', 'exit', 'goto', 'rec', 'tail', 'short', 'switchl')
    can = [{'mask': 'nocheck', 'clamp': 'nocheck', 'sentinel': 'nocheck', 'table2': 'nocheck'}.get(ac, 'offbyone')] * 2
    can += {'local': ['uninit'], 'heap': ['nonull', 'uaf'] + ['elemsize'] * (e['size'] > 1), 'node': ['nonull'] * 2}.get(pl, [])
    turned = ca in ('own', 'unknown', 'fnptr', 'variadic')
    large = turned or pl != 'const' and el not in ('bool', 'enum', 'f32', 'f64')
    huge = turned or pl != 'const' and el in ('i8', 'i16', 'u32', 'i32', 'u64', 'i64', 'struct', 'ptr')
    turns = loops and ac not in ('stride', 'offset') and ct != 'exit'
    seen = {'hash': large, 'strbuild': turns and n == 16, 'numtext': huge, 'ring': turns, 'bitmap': large, 'base64': large, 'alloc': turns, 'dates': large}
    if kwrong and seen.get(idiom, True):
        can.append('kernel')
    wrong = rng.choice(can)
    reach = wrong == can[0]
    if wrong != 'kernel':
        step = gen.pick(step, 0)
    p = place(pl, e, n, wrong)
    size, arg = p['len'], pl == 'arglen'
    alt = lambda a, b: f'«{a}¦{b}»' if reach else a
    count, ix, pre = size, 'i', ''
    if ac == 'end':
        ix = f'{size} - 1 - i'
    elif ac == 'stride':
        count, ix = f'{size} / 2', 'i * 2'
    elif ac == 'offset':
        count, ix = '(n ? n - 1 : 0)' if arg else str(n - 1), 'i + 1'
    elif ac == 'mask':
        ix = f'(i * 5 + h) % {alt("n", "(n + 1)")}' if arg else f'(i * 5 + h) & {alt(str(n - 1), str(2 * n - 1))}'
    elif ac == 'clamp':
        ix = alt(f'(h > {size} - 1 ? {size} - 1 : h)', 'h')
    elif ac == 'table2':
        ix = f'ix_@[i & 7]{alt(" % n", "")}' if arg else 'ix_@[i & 7]'
        row = [3, 1, n - 1, 0, 5, 2, 6, 4]
        pre = 'static const u8 ix_@[8] = { ' + ', '.join(alt(str(x), str(n)) if i == 6 and not arg else str(x) for i, x in enumerate(row)) + ' };\n'
    plain = ac in ('index', 'walk', 'end', 'stride', 'offset')
    lt = alt('<', '<=') if plain else '<'
    test = f'i {lt} {count}' if ac != 'sentinel' else alt(f'i < {count}', '1')
    item = p['at'](ix)
    helpers, sigs = [], []

    def own(who):
        body = {'ow': 'return a * 5 ^ b >> 3;', 'ox': 'return a - b * 9;'}[who]
        helpers.append(f'static __attribute__((noinline)) u32 {who}_@(u32 a, u32 b) {{ {body} }}')
        sigs.append((f'{who}_@', (['u32', 'u32'], 'u32')))
    ready, call = '', ''
    if ca == 'own':
        own('ow')
        call = 'v = ow_@(v, h);'
    elif ca == 'unknown':
        call = 'v ^= ext_get(h);'
    elif ca == 'lib':
        ready, call = 'u8 cp[16];', 'memset(cp, (i32)v, (h & 15) + 1); v += cp[0];'
    elif ca == 'fnptr':
        own('ow')
        own('ox')
        helpers.append('static u32 (*const ft_@[2])(u32, u32) = { ow_@, ox_@ };')
        call = 'v = ft_@[h & 1](v, h);'
    elif ca == 'variadic':
        helpers.append('static __attribute__((noinline)) u32 vs_@(u32 n, ...) { va_list a; u32 s = 0; __builtin_va_start(a, n); for (u32 i = 0; i < n; i++) s = s * 3 + __builtin_va_arg(a, u32); __builtin_va_end(a); return s; }')
        sigs.append(('vs_@', (['u32', '...'], 'u32')))
        call = 'v = vs_@(2, v, h);'
    elif ca == 'noret':
        call = 'if (v == 48879) ext_fail();'
    ptr = f'{e["c"]} *' if e['c'] == 'u32 *' else f'const {e["c"]} *'
    if e['c'] == 'u32 *':
        ptr = 'u32 *const *'
    q = ''
    if ac == 'walk':
        q = f'{ptr}q = &{p["at"]("0")};'
        item = '(*q)' if loops else 'q[i]'
    back = ' ' + p['post'] if p['post'] else ''
    stop = 'if (v == 0) goto out; ' if ac == 'sentinel' and loops else ''
    body = f'u32 v = {e["val"](item)}; {stop}{call} {step}' + (' q++;' if ac == 'walk' and loops else '')
    none = f'if ({count} == 0) goto out; ' if arg else ''
    if ac == 'sentinel':
        first = f'u32 i = 0; while ({test} && {e["val"](item)} != 0) i++; if (i >= {count}) goto out;' if reach is False else f'u32 i = 0; while («i < {count} && ¦»{e["val"](item)} != 0) i++; «if (i == {count}) goto out;¦»'
    else:
        first = f'{none}u32 i = k % ' + (alt(f'({count})', f'({count} + 1)') if plain else f'({count})') + ';'
    last, sign = 'return h;', p['sig'] + ['u32']
    if ct == 'straight':
        core = f'{first} {body}'
    elif ct == 'ifs':
        core = f'if (k & 256) {{ if (k > 300) {{ {first} {body} }} else h += 3; }} else h ^= k;'
    elif ct == 'switchs':
        core = f'{first} switch (k >> 4 & 3) {{ case 0: {{ {body} break; }} case 1: h += i; break; default: h ^= k; }}'
    elif ct == 'switchl':
        core = f'for (u32 i = 0; {test}; i++) {{ {body} switch (h & 15) {{ case 0: h += 5; break; case 1: h = h * h; break; case 2: h ^= v; break; case 3: h = ~h; break; case 4: h -= i; break; case 5: h = h << 3 | 1; break; case 6: h /= 3; break; case 7: h += 1000; break; case 8: h = h >> 5 ^ v; break; case 9: h *= 7; break; case 10: h -= v; break; case 11: h ^= h >> 13; break; default: h |= 256; }} }}'
    elif ct in ('for', 'rec', 'tail'):
        core = f'for (u32 i = 0; {test}; i++) {{ {body} }}'
    elif ct == 'while':
        core = f'u32 i = 0; while ({test}) {{ {body} i++; }}'
    elif ct == 'do':
        core = f'if ({count} != 0) {{ u32 i = 0; do {{ {body} }} while ({test.replace("i ", "++i ", 1) if "i " in test else "++i"}); }}'
        if ac == 'sentinel' and reach:
            core = f'if ({count} != 0) {{ u32 i = 0; do {{ {body} }} while («++i < {count}¦++i»); }}'
    elif ct == 'nest':
        core = f'for (u32 r = 0; r < 2; r++) {{ {q} for (u32 i = 0; {test}; i++) {{ {body} }} }}'
        q = ''
    elif ct == 'exit':
        core = f'for (u32 i = 0; {test}; i++) {{ {body} if (h == k) {{{back} return i; }} }}'
    elif ct == 'goto':
        core = f'u32 i = 0; again: if ({test}) {{ {body} i++; goto again; }}'
    elif ct == 'short':
        core = f'for (u32 i = 0; {test} && ((h & 255) != 77 || k > 9); i++) {{ {body} }}'
    if ct == 'rec':
        last = 'if (k > 0 && k < 12) h += @(' + ', '.join(p['pass_'] + ['k - 1']) + '); return h;'
    elif ct == 'tail':
        helpers.append('static __attribute__((noinline)) u32 fi_@(u32 h, u32 k) { return h ^ h >> 15 ^ k; }')
        sigs.append(('fi_@', (['u32', 'u32'], 'u32')))
        last = 'return fi_@(h, k);'
    main = f'u32 @({", ".join(p["args"] + ["u32 k"])}) {{ u32 h = k * 7; {state} {ready} {p["pre"]} {p["open"]} {q} {core} {p["shut"]} out: ;{back} {last} }}'
    each = pre + '\n'.join(helpers + [main])
    shared = '\n'.join(x for x in (TABLES.get(idiom, ''), e['decl'], p['decl']) if x)
    return {'name': name, 'vars': '', 'axes': dict(zip(gen.AXES, tup)), 'wrong': [kwrong if wrong == 'kernel' else wrong], 'sigs': [('@', (sign, 'u32'))] + sigs, 'code': ((shared + '\n--\n') if shared else '') .split('\n')[:-1] + each.split('\n')}


def table(seed):
    rng, axes = random.Random(f'{seed}:pairs'), list(gen.AXES.values())
    left = {(i, a, j, b) for i, j in itertools.combinations(range(6), 2) for a in axes[i] for b in axes[j]}
    rows = []
    while left:
        best, most = None, -1
        i, a, j, b = min(rng.sample(sorted(left), min(8, len(left))))
        for _ in range(60):
            t = [rng.choice(v) for v in axes]
            t[i], t[j] = a, b
            for x in rng.sample([x for x in range(6) if x not in (i, j)], 4):
                score = lambda v: sum((min(x, y), v if x < y else t[y], max(x, y), t[y] if x < y else v) in left for y in range(6) if y != x)
                t[x] = max(axes[x], key=lambda v: (score(v), rng.random()))
            got = sum((x, t[x], y, t[y]) in left for x, y in itertools.combinations(range(6), 2))
            if got > most:
                best, most = tuple(t), got
        rows.append(best)
        left -= {(x, best[x], y, best[y]) for x, y in itertools.combinations(range(6), 2)}
    return rows


def families(seed, limit):
    rows = table(seed)
    if limit:
        rows = rows[:limit]
    return [build(t, 'mix_' + t[5], random.Random(f'{seed}:mix:{i}')) for i, t in enumerate(rows)]
