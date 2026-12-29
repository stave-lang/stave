import struct
from bisect import bisect_right

import objects, safety

SIZE = {'u8': 1, 'i8': 1, 'bool': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'f32': 4, 'u64': 8, 'i64': 8, 'f64': 8, 'usize': 8, 'isize': 8}
GIVEN = {'count', 'len', 'size', 'end', 'end_of', 'zero', 'cases', 'len_at', 'end_at'}
OTHER = {'ptr', 'type', 'null', 'heap', 'out', 'link', 'fields', 'at', 'mul', 'len_type', 'overlap', 'align'}
PLAIN = {'ptr', 'type', 'null', 'align'}
FLIP = {'==': ('ie', 0, 0), '!=': ('ie', 0, 1), '<=': ('il', 0, 0), '>': ('il', 0, 1), '<': ('il', 1, 0), '>=': ('il', 1, 1)}


def number(args, j):
    return ('s' if args[j] in ('i8', 'i16', 'i32', 'i64', 'isize') else 'a') + str(j)


def times(n, t):
    return t if n == 1 else f'*,l{n},{t}'


def integer(t):
    return isinstance(t, str) and t[:1] in 'iu' and t in SIZE


def bytes_of(args, i, t, size, deep=0, at=0):
    if set(t) - GIVEN - OTHER or len(GIVEN & set(t)) != 1 or 'len_at' not in t and {'mul', 'len_type'} & set(t):
        return None
    if 'cases' in t:
        out = None
        for c in reversed(t['cases']):
            a = bytes_of(args, i, {k: v for k, v in c.items() if k not in ('arg', 'op', 'to')}, size, deep, at)
            if a is None:
                return None
            if 'arg' in c:
                op, more, swap = FLIP[c['op']]
                x = number(args, c['arg'])
                x = f'+,{x},l1' if more else x
                a, b = (out or 'l0', a) if swap else (a, out or 'l0')
                a = f'{op},{x},l{c["to"]},{a},{b}'
            out = a
        return out
    if 'count' in t:
        return f'l{size * t["count"]}'
    if 'len' in t:
        return times(size, number(args, t['len']))
    if 'size' in t:
        s = t['size']
        if set(s) - {'add', 'args', 'mul', 'text'}:
            return None
        n = None
        for a in s.get('args', []):
            n = number(args, a) if n is None else f'*,{n},{number(args, a)}'
        if n is not None and s.get('mul', 1) != 1:
            n = f'*,l{s["mul"]},{n}'
        for a in s.get('text', []):
            n = f't{a}' if n is None else f'+,{n},t{a}'
        if s.get('add', 0):
            n = f'l{s["add"]}' if n is None else f'+,{n},l{s["add"]}'
        return n and times(size, n)
    if 'end' in t:
        return f'-,a{t["end"]},c{at}.8' if deep else f'g{t["end"]}.{i}'
    if 'end_at' in t:
        return f'-,c{t["end_at"]}.8,c{at}.8' if deep else None
    if 'end_of' in t:
        return 'l0'
    if 'zero' in t:
        return times(size, '+,z,l1')
    if 'len_at' in t:
        kind = t.get('len_type', 'u32')
        c = f'c{t["len_at"]}.{SIZE[kind]}'
        n = times(size * t.get('mul', 1), c)
        return f'il,{c},l{2 ** (8 * SIZE[kind] - 1) - 1},{n},l0' if kind[0] == 'i' else n
    return None


def guess(args, i, size):
    near = []
    for j in range(i + 1, len(args)):
        if integer(args[j]):
            near.append(j)
        elif near and isinstance(args[j], dict):
            break
    if near:
        return times(size, number(args, near[0])) if len(near) == 1 else None
    return '+,z,l1' if size == 1 else f'l{size}'


def words(args, i, t, path, deep=0, at=0):
    if not isinstance(t, dict) or 'ptr' not in t or deep > 3:
        return []
    inner = t['ptr']
    size = 8 if isinstance(inner, dict) else SIZE.get(inner)
    if size is None:
        return []
    how = guess(args, i, size) if not deep and set(t) <= PLAIN else bytes_of(args, i, t, size, deep, at)
    if how is None:
        return []
    out = [f'{path}{"?" if t.get("null") else ""}={how}']
    out += [f'{path}~{k}' for k in t.get('link', [])] + [f'{path}^{k}' for k in t.get('overlap', [])]
    if isinstance(inner, dict):
        for k in range(min(t['count'], 16) if isinstance(t.get('count'), int) else 16):
            out += words(args, i, inner, f'{path}+{8 * k}', deep + 1, 8 * k)
    for f in t.get('fields', []):
        if isinstance(f, dict) and 'at' in f:
            out += words(args, i, f, f'{path}+{f["at"]}', deep + 1, f['at'])
    return out


def line(name, args, who=None):
    known = [] if who is None else ['@' + ','.join(sorted(who))]
    return ' '.join([name] + known + [w for i, t in enumerate(args) for w in words(args, i, t, str(i))])


ALLOC, EXEC = 2, 4
CALLS = {279, 280, 282, 283}
UNWIND = {'.eh_frame', '.gcc_except_table'}
ANY = '*'


def signed(v, bits):
    return v - (1 << bits) if v >> (bits - 1) & 1 else v


def aim(w):
    if w >> 26 & 31 == 5:
        return 4 * signed(w & 0x3ffffff, 26), True
    if w >> 24 & 0x7e == 0x34 or w >> 24 & 0xfe == 0x54:
        return 4 * signed(w >> 5 & 0x7ffff, 19), True
    if w >> 24 & 0x7e == 0x36:
        return 4 * signed(w >> 5 & 0x3fff, 14), True
    if w >> 24 & 0x9f == 0x10:
        return signed((w >> 5 & 0x7ffff) << 2 | w >> 29 & 3, 21), False
    return None


def callers(program):
    out, asked = {}, []
    for o in program.objects.values():
        if o.elf.kind != 1:
            continue
        for ds in o.at.values():
            out.update({objects.place(d): set() for d in ds})
        starts = {}
        for d in sorted(o.defs, key=lambda d: d.value):
            starts.setdefault(d.section, []).append(d)
        first = {k: [d.value for d in l] for k, l in starts.items()}

        def owner(section, at):
            k = bisect_right(first.get(section, []), at)
            d = starts[section][k - 1] if k else None
            return objects.place(d) if d and at < d.value + d.size else None

        def goal(sym, add):
            name, _, section, value, _ = o.elf.syms[sym]
            if section:
                return [(o.path, section, value + add)]
            return list(program.named.get(name, {}))
        for section, rel in o.elf.relocs.items():
            if not o.elf.sec[section][2] & ALLOC or o.elf.sec_names[section] in UNWIND:
                continue
            for at, (kind, sym, add) in rel.items():
                asked += [(owner(section, at) if kind in CALLS else None, to) for to in goal(sym, add)]
        for section, row in enumerate(o.elf.sec):
            if row[1] != 1 or not row[2] & EXEC:
                continue
            code, rel = o.elf.data(section, 0, row[5]), o.elf.relocs.get(section, {})
            for at in range(0, len(code) - 3, 4):
                found = at not in rel and aim(struct.unpack_from('<I', code, at)[0])
                if found:
                    asked.append((owner(section, at) if found[1] else None, (o.path, section, at + found[0])))
    names = {objects.place(ds[0]): o.local_at(*at) for o in program.objects.values() for at, ds in o.at.items()}
    for by, to in asked:
        if to in out and by != to:
            out[to].add(ANY if by is None else program.key(names[by]))
    return out


def table(program, who):
    calls, out = callers(program), []
    for name, d in who.items():
        if d is None:
            continue
        _, args, _ = program.said.get(objects.place(d), (d, None, None))
        if args is not None:
            out.append(line(safety.old_name(name), args, calls.get(objects.place(d))) + '\n')
    return ''.join(out)
