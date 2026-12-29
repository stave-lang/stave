import re, struct

import objects, safety

TOOL = 'a64var'
NAME = 'words:'
MOST = re.compile(r'takes at most the first (\d+) words of the list')
FLOATS = ('f32', 'f64', 'float', 'double')


def counted(args):
    return list(args or []) == ['u32', '...']


def words(program, d):
    code = program.objects[d.path].elf.data(d.section, d.value, d.size)
    return [w for w, in struct.iter_unpack('<I', code[:len(code) // 4 * 4])]


def request(program, d):
    _, args, _ = program.said.get(objects.place(d), (d, None, None))
    rel = program.objects[d.path].elf.relocs.get(d.section, {})
    if not counted(args) or d.size % 4 or any(d.value <= at < d.value + d.size for at in rel):
        return None
    return ' '.join(['var', safety.old_name(program.key(d)), *(f'{w:x}' for w in words(program, d))])


def bits(w, hi, lo):
    return w >> lo & (1 << hi - lo + 1) - 1


def signed(v, n):
    return v - (1 << n) if v >> n - 1 else v


def leads(w):
    if bits(w, 30, 26) == 5:
        return signed(bits(w, 25, 0), 26), w >> 31 == 0
    if w >> 24 == 0x54 or bits(w, 30, 25) == 0x1a:
        return signed(bits(w, 23, 5), 19), False
    if bits(w, 30, 25) == 0x1b:
        return signed(bits(w, 18, 5), 14), False
    return None, w >> 25 == 0x6b and not called(w)


def writes(w):
    top, rd = bits(w, 28, 25), w & 31
    if top in (8, 9):
        keeps = bits(w, 28, 23) == 0x25 and bits(w, 30, 29) == 3 or bits(w, 28, 23) == 0x26 and bits(w, 30, 29) == 1
        return [] if keeps else [rd]
    if top in (5, 13):
        return [] if bits(w, 28, 21) == 0xd2 else [rd]
    if top in (4, 6, 12, 14) and not bits(w, 26, 26):
        if bits(w, 29, 27) == 5:
            return [rd, bits(w, 14, 10)] if bits(w, 22, 22) else []
        if bits(w, 29, 27) == 7:
            return [rd] if bits(w, 23, 22) and not (w >> 30 == 3 and bits(w, 23, 22) == 2) else []
        if bits(w, 29, 27) == 3:
            return [rd] if w >> 30 != 3 else []
    if w & 0x5f20fc00 == 0x1e200000 and bits(w, 18, 16) in (0, 1, 4, 5, 6) or w & 0x5f200000 == 0x1e000000 and bits(w, 18, 16) in (0, 1):
        return [rd]
    if w & 0xbfe08400 == 0x0e000400 and bits(w, 14, 11) in (5, 7) or w >> 21 == 0x6a9:
        return [rd]
    return []


def called(w):
    return bits(w, 30, 26) == 5 and w >> 31 == 1 or w & 0xfe600000 == 0xd6200000


def returns(w):
    return w & 0xfe600000 == 0xd6400000


def one_register(w):
    return bits(w, 29, 27) == 7 and (bits(w, 24, 24) == 1 or bits(w, 21, 21) == 0 or bits(w, 11, 10) == 2)


def changes(w):
    top, rd, rn = bits(w, 28, 25), w & 31, bits(w, 9, 5)
    out = set(range(19)) if called(w) else set(writes(w))
    if top in (4, 6, 12, 14):
        vector, plain = bits(w, 26, 26), bits(w, 29, 27)
        if not vector and plain not in (3, 5) and not one_register(w):
            out |= {rd, bits(w, 14, 10), bits(w, 20, 16)}
        if plain == 5 and bits(w, 23, 23) or plain == 7 and not bits(w, 24, 24) and not bits(w, 21, 21) and bits(w, 10, 10) or vector and plain in (1, 5) or plain not in (3, 5, 7):
            out.add(rn)
    return out - {31}


def reads(w):
    top, rd, rn, ra, rm = bits(w, 28, 25), w & 31, bits(w, 9, 5), bits(w, 14, 10), bits(w, 20, 16)
    vector, kind, opc = bits(w, 26, 26), bits(w, 29, 27), bits(w, 30, 29)
    if top in (8, 9):
        form = bits(w, 28, 23)
        out = [] if form in (0x20, 0x21) or form == 0x25 and opc != 3 else [rd] if form == 0x25 else [rn, *[rd] * (form == 0x26 and opc == 1), *[rm] * (form == 0x27)]
    elif top in (5, 13):
        one = bits(w, 28, 21) == 0xd6 and bits(w, 30, 30) or bits(w, 28, 21) == 0xd2 and bits(w, 11, 11)
        out = [rn] if one else [rn, rm, *[ra] * (bits(w, 28, 24) == 0x1b)]
    elif top in (4, 6, 12, 14):
        if kind == 3:
            out = []
        elif kind == 5:
            out = [rn, *[rd, ra] * (not vector and not bits(w, 22, 22))]
        elif one_register(w):
            out = [rn, *[rd] * (not vector and not bits(w, 23, 22)), *[rm] * (not bits(w, 24, 24) and bits(w, 21, 21))]
        else:
            out = [rn, rm] if vector else [rd, rn, ra, rm]
    elif top in (10, 11):
        out = [rd] if bits(w, 30, 25) in (0x1a, 0x1b) or w >> 21 == 0x6a8 else [rn, rd] if w >> 25 == 0x6b else []
    elif top in (7, 15):
        out = [rn] if w & 0x5f20fc00 == 0x1e200000 and bits(w, 18, 16) in (2, 3, 7) or w & 0x5f200000 == 0x1e000000 and bits(w, 18, 16) in (2, 3) or w & 0x9fe08400 == 0x0e000400 else []
    else:
        out = range(31)
    return set(out) - {31}


def for_flags(w):
    return bits(w, 28, 24) in (0x11, 0x0b) and bits(w, 29, 29) == 1 or bits(w, 28, 23) == 0x24 and bits(w, 30, 29) == 3 or \
        bits(w, 28, 24) == 0x0a and bits(w, 30, 29) == 3 or bits(w, 28, 21) == 0xd0 and bits(w, 29, 29) == 1


def nexts(code, i):
    to, stops = leads(code[i])
    out = [] if stops else [i + 1]
    if to is not None and not called(code[i]):
        return [*out, i + to], to == 0 or not 0 <= i + to < len(code) or out == [len(code)]
    return out, not returns(code[i]) if stops else i + 1 == len(code)


def setters(code, i, r):
    back = {}
    for k in range(len(code)):
        for j in nexts(code, k)[0]:
            back.setdefault(j, []).append(k)
    out, seen, todo = set(), set(), [i]
    while todo:
        k = todo.pop()
        if k == 0:
            return None
        for j in back.get(k, []):
            if j not in seen:
                seen.add(j)
                if r in changes(code[j]):
                    out.add(j)
                else:
                    todo.append(j)
    return out


def shared(code, i, r, j):
    if r not in writes(code[j]) or for_flags(code[j]) or called(code[j]):
        return True
    seen, todo = set(), [(j, False, True)]
    while todo:
        k, past, first = todo.pop()
        if not first:
            if (k, past) in seen or not 0 <= k < len(code):
                continue
            seen.add((k, past))
            if k == i and not past:
                past = True
            else:
                if r in reads(code[k]):
                    return True
                if called(code[k]) and not past:
                    return True
                if r in changes(code[k]):
                    continue
        on, leaves = nexts(code, k)
        if leaves and not past:
            return True
        todo += [(n, past, False) for n in on]
    return False


def chance(code, i, r):
    where = setters(code, i, r)
    if where is None:
        return f'is what the caller itself was given in that register, and no instruction sets it for the call at +0x{4 * i:x}'
    odd = sorted(j for j in where if shared(code, i, r, j))
    return f'is set at +0x{4 * odd[0]:x} for something else than the call at +0x{4 * i:x}' if odd else ''


def step(w, have):
    if called(w):
        return {r: v for r, v in have.items() if r > 18} | {0: None}
    out = dict(have)
    copy = w & 0x7fe0ffe0 == 0x2a0003e0
    if copy and bits(w, 20, 16) != 31:
        out.pop(w & 31, None)
        if bits(w, 20, 16) in have:
            out[w & 31] = have[bits(w, 20, 16)]
        return out
    for r in writes(w):
        out[r] = bits(w, 20, 5) if w & 0x7fe00000 == 0x52800000 else 0 if copy else None
    return out


def meet(a, b):
    return {r: a[r] if a[r] == b[r] else None for r in a if r in b}


def before(code, args):
    first = [a for a in args if a not in FLOATS]
    seen, todo = {0: {r: None for r in range(min(8, len(first)))}}, [0]
    while todo:
        i = todo.pop()
        out, (to, stops) = step(code[i], seen[i]), leads(code[i])
        for j in ([] if stops else [i + 1]) + ([i + to] if to is not None and bits(code[i], 31, 26) != 0x25 else []):
            if 0 <= j < len(code):
                new = meet(seen[j], out) if j in seen else out
                if new != seen.get(j):
                    seen[j] = new
                    todo.append(j)
    return seen


def lacks(code, args, sites, most):
    seen = before(code, args)
    for i in sites:
        have = seen.get(i)
        if have is None:
            continue
        need = have.get(0) if most is None else most
        if need is None:
            return f'the count of the words is not a constant at +0x{4 * i:x}'
        if need > 7:
            return f'more than seven words are passed at +0x{4 * i:x}'
        lost = [r for r in range(1, need + 1) if r not in have]
        if lost:
            return f'nothing sets word {lost[0]} of the {need} that are read before the call at +0x{4 * i:x}'
        for r in range(1, need + 1):
            if why := chance(code, i, r):
                return f'word {r} of the {need} that are read {why}'
    return ''


def sites(program, d, c):
    elf, out = program.objects[d.path].elf, []
    rel = elf.relocs.get(d.section, {})
    for k, w in enumerate(words(program, d)):
        pc = d.value + 4 * k
        if pc in rel:
            name, _, section, value, _ = elf.syms[rel[pc][1]]
            hit = section == 0 and name == c.name or (d.path, section, value + rel[pc][2]) == objects.place(c)
        else:
            hit = bits(w, 30, 26) == 5 and (d.path, d.section, pc + 4 * signed(bits(w, 25, 0), 26)) == objects.place(c)
        out += [k] * hit
    return out


def open_call(program, d, c, rows):
    args = program.said.get(objects.place(d), (d, None, None))[1]
    said = [m for t in rows if t[2] == 'whole' and t[3] == 'proved' for m in MOST.findall(t[5])]
    at = sites(program, d, c)
    why = lacks(words(program, d), args or [], at, int(said[0]) if said else None) if at else 'the call was not found in its code'
    return why and f'calls {c.name}: {why}'


def calls(program, whole, above, rows_of, good):
    out = {}
    for c, l in above.items():
        if c in whole and counted(program.said.get(objects.place(whole[c]), (0, None))[1]):
            for n in l:
                if n in good and n in whole:
                    out.setdefault(n, []).append((c, open_call(program, whole[n], whole[c], rows_of.get(c, []))))
    return out
