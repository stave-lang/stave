import os, re, struct

import border, objects, safety, source

TOOL = 'a64var'
NAME = 'words:'
MOST = re.compile(r'takes at most the first (\d+) words of the list')
OTHERS = re.compile(r'; by its own callees \[assume [^\]]*\]')
FLOATS = ('f32', 'f64', 'float', 'double')
LIST = {'__stack', '__gr_top', '__vr_top', '__gr_offs', '__vr_offs'}
MACROS = {p + n for p in ('', '__builtin_') for n in ('va_list', 'va_start', 'va_arg', 'va_end', 'va_copy')}
WORDS = {'return', 'case', 'else', 'do', 'sizeof'}
HEADS = {'if', 'while', 'for', 'switch'}


def counted(args):
    return list(args or []) == ['u32', '...']


def words(program, d):
    code = program.objects[d.path].elf.data(d.section, d.value, d.size)
    return [w for w, in struct.iter_unpack('<I', code[:len(code) // 4 * 4])]


def macros_of(debug, path):
    full = debug.moved(path) if path in debug.given else path if os.path.isabs(path) or len(debug.folders) != 1 else os.path.join(*debug.folders, path)
    try:
        with open(full, encoding='utf-8') as f:
            text = f.read()
    except (OSError, TypeError, UnicodeDecodeError):
        return None
    said = [(text.count('\n', 0, m.start()) + 1, re.match(r'\s*#\s*(\w*)\s*(\w*)', m[0])) for m in source.DIRECTIVE.finditer(text)]
    said = [(line, m[1], m[2]) for line, m in said if m]
    named = [n for _, how, n in said if how in ('define', 'undef')]
    return [line for line, _, _ in said], {n for n in named if named.count(n) > 1 or any(how.startswith(('if', 'el')) for _, how, _ in said)}


def before_it(toks, k, names):
    if k == 0 or toks[k - 1][0] == 'op' and toks[k - 1][1] not in (')', ']') or toks[k - 1][1] in WORDS:
        return True
    if toks[k - 1][1] != ')':
        return False
    deep, j = 0, k - 1
    while j >= 0:
        deep += (toks[j][1] == ')') - (toks[j][1] == '(')
        if deep == 0:
            break
        j -= 1
    return j > 0 and toks[j - 1][1] in HEADS or all(t[1] == '*' or t[0] == 'name' and t[1] not in names for t in toks[j + 1:k - 1])


def aimed(toks, names, known):
    for k, t in enumerate(toks):
        s, last = t[1], k + 1 == len(toks)
        if s in ('[', '->') or s == '<' and not last and toks[k + 1][1] == ':' or s in ('&', '*') and before_it(toks, k, names):
            return f'the C text takes an address or follows one in line {t[2]}'
        if t[0] == 'name' and s not in names and s not in known:
            if not (not last and toks[k + 1][1] == ':' or k and toks[k - 1][1] == 'goto'):
                return f'the name {s} in line {t[2]} of the C text is not read'
        if t[0] == 'name' and not last and toks[k + 1][1] == '(' and s not in MACROS and s not in source.KEYWORDS:
            return f'the C text calls {s} in line {t[2]}'
    return ''


def astray(program, d):
    debug = program.objects[d.path].debug
    f = getattr(debug, 'frames', {}).get((d.section, d.value))
    if f is None or not f.vars:
        return ''
    held = 'nothing shows that each access to the own frame stays inside its variable: '
    for v in f.vars:
        if (not v.one or v.points) and not (v.type and v.type[0] == 'struct' and v.type[1] == 32 and set(v.type[2]) == LIST):
            return f'{held}{v.name} is no plain number'
    path = debug.position(d.section, d.value)[0]
    text = debug.source(path) if path else None
    if text and path in debug.given and not text.fits(f.said):
        text = None
    body, macros = text and text.body(*f.said[0]), text and macros_of(debug, path)
    if not body or macros is None:
        return held + 'the C text is not there'
    toks, names = text.toks[body[0] + 1:body[1]], {v.name for v in f.vars}
    if any(text.toks[body[0]][2] <= line <= text.toks[body[1]][2] for line in macros[0]):
        return held + 'a line for the preprocessor stands in the C text'
    if odd := next((t[1] for t in toks if t[1] in macros[1]), None):
        return f'{held}the macro {odd} has more than one text'
    toks = text.expand(toks)
    if toks is None:
        return held + 'a macro of the C text is not read'
    known = {*source.KEYWORDS, *MACROS, *debug.values, *text.types}
    if why := aimed(toks, names, known):
        return held + why
    debug.leans[d.section, d.value] = {*debug.leans.get((d.section, d.value), ()), border.GIVEN if path in debug.given else border.READ}
    return ''


def request(program, d):
    _, args, _ = program.said.get(objects.place(d), (d, None, None))
    rel = program.objects[d.path].elf.relocs.get(d.section, {})
    if not counted(args) or d.size % 4 or any(d.value <= at < d.value + d.size for at in rel):
        return None
    name = safety.old_name(program.key(d))
    if why := astray(program, d):
        return f'varnot {name} {why}'
    return ' '.join(['var', name, *(f'{w:x}' for w in words(program, d))])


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


def nexts(code, i, jumps={}):
    if i in jumps:
        return list(jumps[i]), any(not 0 <= j < len(code) for j in jumps[i])
    to, stops = leads(code[i])
    out = [] if stops else [i + 1]
    if to is not None and not called(code[i]):
        return [*out, i + to], to == 0 or not 0 <= i + to < len(code) or out == [len(code)]
    return out, not returns(code[i]) if stops else i + 1 == len(code)


def setters(code, i, r, jumps={}):
    back = {}
    for k in range(len(code)):
        for j in nexts(code, k, jumps)[0]:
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


def shared(code, i, r, j, jumps={}):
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
        on, leaves = nexts(code, k, jumps)
        if leaves and not past:
            return True
        todo += [(n, past, False) for n in on]
    return False


def chance(code, i, r, jumps={}):
    where = setters(code, i, r, jumps)
    if where is None:
        return f'is what the caller itself was given in that register, and no instruction sets it for the call at +0x{4 * i:x}'
    odd = sorted(j for j in where if shared(code, i, r, j, jumps))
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


def before(code, args, jumps={}):
    first = [a for a in args if a not in FLOATS]
    seen, todo = {0: {r: None for r in range(min(8, len(first)))}}, [0]
    while todo:
        i = todo.pop()
        out = step(code[i], seen[i])
        for j in nexts(code, i, jumps)[0]:
            if 0 <= j < len(code):
                new = meet(seen[j], out) if j in seen else out
                if new != seen.get(j):
                    seen[j] = new
                    todo.append(j)
    return seen


def lacks(code, args, sites, most, jumps={}):
    seen = before(code, args, jumps)
    for i in sites:
        have = seen.get(i)
        if have is None:
            return f'no way to the call at +0x{4 * i:x} was found, so what it passes was not looked at'
        need = have.get(0) if most is None else most
        if need is None:
            return f'the count of the words is not a constant at +0x{4 * i:x}'
        if need > 7:
            return f'more than seven words are passed at +0x{4 * i:x}'
        lost = [r for r in range(1, need + 1) if r not in have]
        if lost:
            return f'nothing sets word {lost[0]} of the {need} that are read before the call at +0x{4 * i:x}'
        for r in range(1, need + 1):
            if why := chance(code, i, r, jumps):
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


def jumps_of(program, d):
    return getattr(program.objects[d.path].elf, 'jumps', {}).get((d.section, d.value), {})


def signature(program, d):
    return program.said.get(objects.place(d), (d, None, None))[1]


def cloned(program, d):
    m = objects.CLONE.fullmatch(d.name)
    if not m:
        return False
    debug, rows = getattr(program.objects[d.path], 'debug', None), program.types.rows.get(m[1])
    known = [r[1] for r in rows] if isinstance(rows, list) else []
    known += [args for at, (names, args, *_) in getattr(debug, 'functions', {}).items() if at == (d.section, d.value) or m[1] in names]
    return not known or any('...' in args for args in known)


def deep(code, jumps={}):
    for i, w in enumerate(code):
        top, wide = bits(w, 28, 25), w >> 31 == 1 or bits(w, 28, 25) in (7, 15) and bits(w, 28, 24) != 0x1e
        used = reads(w) if wide or top not in (5, 7, 8, 9, 10, 11, 13, 15) or w >> 25 == 0x6b and not returns(w) else set()
        if top in (4, 6, 12, 14):
            kind, loads = bits(w, 29, 27), bits(w, 22, 22) if bits(w, 29, 27) == 5 else bits(w, 23, 22) != 0
            if kind not in (3, 5, 7) or kind != 3 and loads and (bits(w, 26, 26) or (wide if kind == 5 else w >> 30 == 3)):
                return True
            used = {bits(w, 9, 5), *[bits(w, 20, 16)] * (kind == 7 and not bits(w, 24, 24) and bits(w, 21, 21))} if kind != 3 else set()
        if called(w):
            used = set(range(1, 8)) | used
        if any(setters(code, i, r, jumps) is None for r in used if 1 <= r <= 7):
            return True
    return False


def reads_list(program, d):
    return counted(signature(program, d)) or cloned(program, d)


def taken(program, d, rows):
    if not counted(signature(program, d)):
        return max(0, len(signature(program, d) or []) - 1)
    said = [m for t in rows if t[2] == 'whole' and t[3] == 'proved' for m in MOST.findall(t[5])]
    return int(said[0]) if said else None


def open_call(program, d, c, rows):
    at = sites(program, d, c)
    if cloned(program, c) and any(a in FLOATS for a in signature(program, c) or []):
        return f'calls {c.name}: it reads d registers, and what the call leaves there was not looked at'
    jumps = jumps_of(program, d)
    if cloned(program, c) and deep(words(program, c), jumps_of(program, c)):
        return f'calls {c.name}: it may read all 8 bytes of a word, of which a caller sets 4'
    why = lacks(words(program, d), signature(program, d) or [], at, taken(program, c, rows), jumps) if at else 'the call was not found in its code'
    return why and f'calls {c.name}: {why}'


def by_pointer(program, d):
    jumps = jumps_of(program, d)
    return any(w >> 25 == 0x6b and not returns(w) and i not in jumps for i, w in enumerate(words(program, d)))


def mentioned(rows, names):
    text = ' '.join(OTHERS.sub('', t[5]) for t in rows if t[3] == 'proved')
    return [c for c in names if re.search(r'(?<![\w.$])' + re.escape(c) + r'(?![\w.$])', text)]


def lent_out(program, d, users, rows):
    elf, most = program.objects[d.path].elf, taken(program, d, rows)
    held = f'it reads {most} word{"s" * (most > 1)} of the list whatever a0 says, and '
    alike = [k for k, t in enumerate(elf.syms) if t[2:4] == (d.section, d.value) and t[0] and t[1] != objects.SECTION]
    if elf.kind != 1 or not alike or any(elf.binds[k] != objects.LOCAL for k in alike):
        return held + 'a caller outside of this object may pass fewer'
    users, calls = [u for u in users if u.path == d.path], set()
    for section, rel in elf.relocs.items():
        if elf.sec[section][2] & 2 and elf.section(section) != '.eh_frame':
            for at, (kind, sym, add) in rel.items():
                _, _, to, value, _ = elf.syms[sym]
                if to == d.section and d.value <= value + add < d.value + d.size:
                    if kind not in (282, 283) or value + add != d.value:
                        return held + 'its address is used for more than calls'
                    calls.add((section, at))
    code, rel = elf.data(d.section, 0, elf.sec[d.section][5]), elf.relocs.get(d.section, {})
    for k, (w,) in enumerate(struct.iter_unpack('<I', code[:len(code) // 4 * 4])):
        if w >> 24 & 0x9f == 0x10 and 4 * k not in rel and d.value <= 4 * k + (signed(bits(w, 23, 5), 19) << 2 | bits(w, 30, 29)) < d.value + d.size:
            return held + 'its address is used for more than calls'
        to = signed(bits(w, 25, 0), 26) if bits(w, 30, 26) == 5 else leads(w)[0]
        if to is not None and 4 * k not in rel and 4 * (k + to) == d.value and not d.value <= 4 * k < d.value + d.size:
            calls.add((d.section, 4 * k))
    if not calls or calls - {(u.section, u.value + 4 * k) for u in users for k in sites(program, u, d)}:
        return held + 'a call of it was not looked at' if calls else held + 'no call of it was found'
    return next((f'{held}{why}' for u in users if (why := open_call(program, u, d, rows))), '')


def calls(program, whole, above, rows_of, good):
    out, lists = {}, sorted(c for c in whole if reads_list(program, whole[c]))
    for c in lists:
        for n in above.get(c, ()):
            if n in good and n in whole:
                out.setdefault(n, []).append((c, open_call(program, whole[n], whole[c], rows_of.get(c, []))))
    for n in good if lists else ():
        if n in whole and by_pointer(program, whole[n]):
            for c in mentioned(rows_of.get(n, []), lists):
                out.setdefault(n, []).append((c, f'calls {c} through a pointer, and what it passes was not looked at'))
        if n in lists and taken(program, whole[n], rows_of.get(n, [])):
            out.setdefault(n, []).append((n, lent_out(program, whole[n], [whole[u] for u in sorted(above.get(n, ())) if u in whole], rows_of.get(n, []))))
    return out
