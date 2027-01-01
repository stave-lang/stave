import objects

SIZE = {'bool': 1, 'u8': 1, 'i8': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'f32': 4, 'u64': 8, 'i64': 8, 'f64': 8}
WORD = {'f32': 'd', 'bool': 'w'}
NOTED = {'out', 'overlap'}
RANGED = {'end', 'end_of', 'cases'}
BASE = {'ptr', 'type', 'align'}
COUNTS = {'u8', 'u16', 'u32', 'u64'}
OPS = {'==': lambda a, b: a == b, '!=': lambda a, b: a != b, '<': lambda a, b: a < b, '<=': lambda a, b: a <= b, '>': lambda a, b: a > b, '>=': lambda a, b: a >= b}
TOP = 2 ** 32


def keys(args):
    return {k for t in args or () if isinstance(t, dict) for k in t}


def ranged(args):
    return bool(RANGED & keys(args))


def opaque(t):
    return isinstance(t, dict) and set(t) == {'ptr', 'any'} and t['ptr'] == 'void' and t['any'] is True


def bare(t):
    if opaque(t):
        return 'u64'
    if not isinstance(t, dict):
        return t
    if t.get('out'):
        t = {**{k: v for k, v in t.items() if k not in ('fields', 'link')}, 'ptr': 'u64' if isinstance(t.get('ptr'), dict) else t.get('ptr')}
    return {k: v for k, v in t.items() if k not in NOTED}


def plain(args):
    return [bare(t) for t in args]


def scalar(t):
    return objects.KIND[t] if objects.lifted(t) else WORD.get(t) if isinstance(t, str) else 'x' if opaque(t) else None


def unit(t):
    ptr = t.get('ptr')
    return SIZE.get(ptr) if isinstance(ptr, str) else 8 if isinstance(ptr, dict) and 'ptr' in ptr else None


def pieces(cases):
    if not isinstance(cases, list) or not cases or 'arg' in cases[-1]:
        return None
    args, cuts = set(), {0}
    for c in cases:
        if set(c) - {'arg', 'op', 'to', 'count'} or not isinstance(c.get('count'), int) or c['count'] < 0:
            return None
        if 'arg' in c:
            if c.get('op') not in OPS or not isinstance(c.get('to'), int) or not 0 <= c['to'] < TOP:
                return None
            args.add(c['arg'])
            cuts |= {c['to'], c['to'] + 1}
    if len(args) != 1:
        return None
    cuts, out = sorted(x for x in cuts if x < TOP), []
    for lo, hi in zip(cuts, [*(x - 1 for x in cuts[1:]), TOP - 1]):
        n = next(c['count'] for c in cases if 'arg' not in c or OPS[c['op']](lo, c['to']))
        if out and out[-1][2] == n:
            out[-1][1] = hi
        else:
            out.append([lo, hi, n])
    return args.pop(), out


def token(args, j):
    t = args[j]
    if not isinstance(t, dict) or 'ptr' not in t:
        return None
    z, more = unit(t), set(t) - BASE
    if z is None or isinstance(t['ptr'], dict):
        return None
    if more == {'len'} and isinstance(t['len'], int) and t['len'] < len(args) and args[t['len']] in COUNTS:
        return f'p{z}@{t["len"]}'
    if more == {'count'} and isinstance(t['count'], int):
        return f'p{z}*{t["count"]}'
    if more == {'end'} and isinstance(t['end'], int) and t['end'] < len(args):
        k = t['end']
        e = args[k]
        return f'e{z}@{k}' if isinstance(e, dict) and e.get('end_of') == j and e.get('ptr') == t['ptr'] and not set(e) - BASE - {'end_of'} else None
    if more == {'cases'}:
        cut = pieces(t['cases'])
        return cut and args[cut[0]] == 'u32' and f'c{z}@{cut[0]}:' + ','.join(f'{a}-{b}*{n}' for a, b, n in cut[1]) or None
    return None


def tail(args, j):
    t = args[j]
    return isinstance(t, dict) and 'end_of' in t and any(isinstance(u, dict) and u.get('end') == j and token(args, i) for i, u in enumerate(args))


def region(args):
    args = plain(args)
    out = [scalar(t) or token(args, j) or ('x' if tail(args, j) else None) for j, t in enumerate(args)]
    return None if None in out else out


def veil(args):
    seen, out = plain(args), []
    for j, t in enumerate(args):
        if isinstance(t, dict) and t.get('out'):
            out.append('o')
        elif word := scalar(t):
            out.append(word)
        elif isinstance(t, dict) and 'ptr' in t:
            known = {k: v for k, v in t.items() if k in BASE | {'count', 'len', 'end', 'cases'}}
            known = {**known, 'ptr': 'u64'} if isinstance(t['ptr'], dict) else known
            loose = t.get('null') or tail(seen, j) or not {'count', 'len', 'end', 'cases'} & set(t)
            out.append('x' if loose else token([*seen[:j], known, *seen[j + 1:]], j) or 'x')
        elif isinstance(t, dict) and 'fn' in t:
            out.append('x')
        else:
            return None
    return out


def nested(args):
    out = set()

    def walk(t, deep):
        if isinstance(t, dict):
            if deep:
                out.update(k for k, v in t.items() if v is not False)
            for k, v in t.items():
                if k not in ('cases', 'size'):
                    walk(v, True)
        elif isinstance(t, (list, tuple)):
            for v in t:
                walk(v, deep)
    walk(list(args or ()), False)
    return out


def used(args, rows):
    return [t for t in rows if t[2:5] == ['unread', 'proved', 'unread']][:'out' in keys(args)]


def left(args, rows, names):
    odd, deep = (NOTED | RANGED) & keys(args), nested(args)
    done = {(t[2], t[4]) for t in rows if t[3] == 'proved'}
    if used(args, rows):
        odd.discard('out')
    if ('outside', 'regions') in done and ('whole', 'settled') in done:
        odd -= RANGED
    if 'objects:apart' not in names:
        odd.discard('overlap')
    return sorted(odd | (NOTED | RANGED) & deep)


def rest(args):
    return [{k: v for k, v in t.items() if k not in RANGED} if isinstance(t, dict) else t for t in plain(args or ())]
