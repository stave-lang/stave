import os, re, struct

import atomics, border, fresh, objects, outside, regions, results, safety, variadic

HEAD = ['function', 'object', 'symbol', 'covered', 'verdict', 'basis', 'class', 'kind', 'address', 'theorem', 'assumes', 'open', 'cause', 'detail', 'source', 'silent']
CLASS = {'outside': 'stops', 'access': 'stops', 'null': 'stops', 'brk': 'stops', 'trap': 'stops', 'unwritten': 'unwritten', 'freed': 'heap', 'freed_twice': 'heap',
         'contract': 'contract', 'end': 'endless', 'div0': 'hides', 'min_div': 'hides', 'shift': 'hides', 'const_write': 'stops', 'falls': 'stops', 'stack': 'stops', 'dangling': 'heap',
         'heap_unwritten': 'unwritten', 'format': 'contract', 'align': 'hides', 'float_int': 'hides'}
ORDER = ['stops', 'heap', 'contract', 'unwritten', 'endless', 'other', 'hides']
LIBRARY = set('memcpy memmove memset memcmp memchr strlen strnlen strcpy strncpy strcat strncat strcmp strncmp strchr strrchr strstr malloc calloc realloc free abort exit '
              'printf fprintf sprintf snprintf vsnprintf puts ext_read ext_sum ext_log ext_fail'.split())
SILENT = ('const_write', 'falls', 'stack', 'dangling', 'heap_unwritten', 'format', 'align', 'float_int')
CUTS = ('shift', 'align', 'float_int')
NAMED = set('types:debug types:sigs types:clone len:debug len:sigs buffers globals fields links objects:apart one_thread no_pac floats_ok fpcr0 border:debug border:source source:given isa:wide aligned:atomic excl_ends len:ptrdiff top_byte guard:fixed got:fixed tls:block lifecycle:arena lifecycle:bailout'.split())
NEVER = {'border:base', 'globals:section', 'aligned:offset', 'heap:written'}
NAMED_OF = ('need', 'words')
STANDARD = set('memcpy memmove memset memcmp memchr strlen strnlen strcpy strncpy strcat strncat strcmp strncmp strchr strrchr strstr malloc calloc realloc aligned_alloc reallocarray free abort exit '
               'printf fprintf sprintf snprintf vsnprintf puts __stack_chk_fail'.split())
ATOMIC = re.compile(r'__aarch64_(?:cas|swp|ldadd|ldclr|ldeor|ldset)[1248]_(?:relax|acq|rel|acq_rel|sync)')
NAMED_ARG = ('not_null', 'ends')
STACK = 8 << 20
FIXED = re.compile(r'\.(?:rodata|data\.rel\.ro)(?:\.\S+)?')
READ = {'ptr', 'len', 'count', 'fields', 'at', 'type', 'align', 'zero', 'overlap'}
GIVEN, POINTER = 'given:', 'pointer:'
INWARD = 'only code of this object calls it, and the compiler may have dropped a test that none of these calls needs'
STATED, POINTED = 'covered under the stated contract of a foreign function', 'proved under the stated contract of a function that a pointer leads to'
BY_ALL = ('all', 'whole', 'model', 'outside', 'unwritten', 'access', 'frame', 'callee', 'div0', 'min_div', 'shift', 'end', 'brk')
SETTLED = ('proved', 'absent')
LANES = 'shift of a vector by a register'
PASSED = '; by its own callees'
PART, OWN = 'need', 'own'
TAG = re.compile(r';? ?\[assume ([^\]]*)\]')
OTHER = re.compile(r'(?:reaches|that) \S+ (?:\+0x[0-9a-f]+ )?(\w+)')
PASS = ('it takes a pointer, and nothing proves what the call gives it', 'is recursive, and nothing proves that the calls end')
CUT = 'the machine cuts a shift amount, and the words do not say whether the C text masks it'
ODD = 'the machine gives a result, and the words do not say whether the C text allows it'
TEXTS = [(re.compile(r'assumes a CPU without pointer authentication'), 'no_pac'), (re.compile(r'valid pointer slots holding mapped buffers'), 'fields'),
         (re.compile(r'is a whole section of|no symbol gives the size of'), 'globals:section'), (re.compile(r'FloatsOk'), 'floats_ok')]
HOLLOW = re.compile(r'load of 100000 bytes .*rests on the contract of [^;]*\b(?:strcpy|strncpy|snprintf)\b')
INVENTED = re.compile(r'invented answer|assumes of [^:;]+: it returns')
STRANGE = re.compile(r'assumes of ([^:;]+): it returns')
AIMED = {'the function that a pointer leads to': 'pointer'}
LENT = re.compile(r'assumes of ([^:;]+): mapped for the whole length')


def own_part(detail):
    return re.sub(re.escape(PASSED) + r' \[assume [^\]]*\]', '', detail)


def names_of(detail):
    out = [n for m in TAG.finditer(detail) for n in m[1].split()]
    out += [n for rx, n in TEXTS if rx.search(detail)]
    for m in STRANGE.finditer(detail):
        out += [f'callee:{AIMED.get(n.strip(), n.strip())}' for n in m[1].split(',')]
    for m in LENT.finditer(detail):
        l = [n.strip() for n in m[1].split(',')]
        out += ['buffers'] * any(n.startswith('a') for n in l) + ['globals'] * any(n.startswith('g') for n in l)
    return out


def bare(detail):
    return TAG.sub('', detail)


def class_of(t):
    kind = t[2]
    if kind == 'callee' and (m := OTHER.search(t[5])):
        kind = m[1]
    return CLASS.get(kind, 'other')


def marks(words):
    out = []
    for k, s in enumerate(words):
        if re.fullmatch(r'[0-9a-f]{1,8}', s):
            w = int(s, 16) & 0x7fe0fc00
            kind = {0x1ac00800: 'div0', 0x1ac00c00: 'div0', 0x1ac02000: 'shift', 0x1ac02400: 'shift', 0x1ac02800: 'shift'}.get(w)
            if kind:
                out.append((f'+0x{4 * k:x}', kind))
    return out


def real(w):
    if w >> 24 & 0x5f in (0x1e, 0x1f):
        return True
    if w >> 31 or w >> 25 & 7 != 7:
        return False
    odd, upper, op = w >> 10 & 1, w >> 21 & 1, w >> 12 & 31
    if w >> 24 & 1:
        return bool(not w >> 23 & 1 and w >> 19 & 15 and w >> 11 & 31 in (0x1c, 0x1f)) if odd else op & 15 in ((1, 3, 5, 7, 8, 9, 12) if w >> 29 & 1 else (0, 1, 4, 5, 9, 15))
    if odd:
        return w >> 14 & 3 == 3 or not upper and w >> 22 & 1 == 1 and w >> 14 & 3 == 0
    kind = w >> 17 & 31 if w >> 10 & 3 == 2 else 0
    return kind in (0b10000, 0b11100) and (12 <= op < 16 or op > 21) or kind == 0b11000 and 12 <= op < 16


def floats(words):
    return any(re.fullmatch(r'[0-9a-f]{1,8}', s) and real(int(s, 16)) for s in words)


def lanes(words):
    return [f'+0x{4 * k:x}' for k, s in enumerate(words) if re.fullmatch(r'[0-9a-f]{1,8}', s) and (int(s, 16) & 0x9f20fc00 == 0x0e204400 or int(s, 16) & 0xdf20fc00 == 0x5e204400)]


def settles(t):
    return t[2] in BY_ALL and not (t[2] == 'shift' and t[3] not in SETTLED and LANES in t[5])


def place(t):
    return t[2] + ('@' + t[1].split(',')[0] if t[1] else '')


def bordered(t, good):
    return t[2] in ('beside', 'crosses') and t[3] != 'input' and any(g[0] == t[0] and g[2] in ('beside', 'crosses', 'border') and g[1].split(',')[0] in ('', t[1].split(',')[0]) for g in good)


def without(table, done, settled=()):
    good = [t for t in settled if t[3] == 'proved' and t[4]]
    return [t for t in table if not (t[0] in done and (t[3] == 'unknown' and settles(t) or bordered(t, good)))]


def closed(table):
    kinds = {}
    for t in table:
        if t[3] == 'proved' and t[4]:
            kinds.setdefault(t[0], set()).add(t[2])
    return {n for n, l in kinds.items() if {'outside', 'whole'} <= l}


def proof_of(rows, words):
    good = [t for t in rows if t[3] == 'proved' and t[4] and t[2] != PART]
    under = [t for t in good if t[2] == 'outside']
    if not under and any(t[2] == 'whole' for t in good):
        good = [t for t in good if t[2] != 'whole']
        rows = [t for t in rows if t[2] != 'whole'] + [[rows[0][0], '', 'outside', 'unknown', '', 'no proof that the accesses stay inside the buffers', '']]
    full = [t for t in good if t[2] == 'all'] or [t for t in good if t[2] == 'whole'] + under * any(t[2] == 'whole' for t in good)
    if full:
        beside = [t for t in rows if t[3] == 'proved' and t[2] not in (*BY_ALL, PART)]
        return full + beside, [t for t in rows if not settles(t) and t[3] not in SETTLED and not bordered(t, good)]
    left = [t for t in rows if t[3] not in SETTLED and not bordered(t, good)]
    if any(t[2] == 'model' for t in rows) and {'outside', 'end'} <= {t[2] for t in good}:
        have = {(t[1].split(',')[0], t[2]) for t in good}
        left = [t for t in left if t[2] != 'model']
        left += [[rows[0][0], at, kind, 'unknown', '', 'no row about this instruction', ''] for at, kind in marks(words) if (at, kind) not in have and ('', kind) not in have]
    elif not any(t[2:5] == ['none', 'proved', 'strict'] for t in good) and {t[2] for t in good if t[2] in BY_ALL} <= {'outside', 'access'}:
        left.append([rows[0][0], '', 'end', 'unknown', '', 'no row about divisions, shifts, the own frame and the end of the run', ''])
    return good, left


def named(n):
    head, _, rest = n.partition(':')
    if n in NAMED or n in NEVER:
        return n in NAMED
    if head in NAMED_OF:
        return bool(rest)
    if head == GIVEN[:-1]:
        return bool(rest)
    if head == 'contract':
        return rest in STANDARD or bool(ATOMIC.fullmatch(rest))
    if head == 'stack':
        return rest.isdecimal() and int(rest) <= STACK
    if head == 'table':
        return rest.startswith('fixed:') and bool(FIXED.fullmatch(rest[6:]))
    return head in NAMED_ARG and bool(re.fullmatch(r'a[0-9]+', rest))


def beyond(names, own=()):
    return [n for n in sorted(names) if not (named(n) or n.startswith('callee:') and n[7:] in own)]


def against(names, args):
    if args is None:
        return ''
    if 'objects:apart' in names and any(isinstance(t, dict) and t.get('overlap') for t in args):
        return 'the proof takes the buffers as apart, the signature allows them to overlap'
    for n in sorted(names):
        head, _, rest = n.partition(':')
        if head in NAMED_ARG and named(n):
            t = args[int(rest[1:])] if int(rest[1:]) < len(args) else None
            t = t if isinstance(t, dict) else {}
            if head == 'not_null' and (not t or t.get('null')):
                return f'the proof takes argument {rest[1:]} as not null, the signature allows null'
            if head == 'ends' and not t.get('zero'):
                return f'the proof takes argument {rest[1:]} as a text that ends, the signature does not say so'
    return ''


def pointed(names, fine):
    out = set(names)
    while odd := {n for n in out if any(not x.startswith(POINTER) for x in beyond(names[n], fine | out))}:
        out -= odd
    return out


def pile(names):
    said = sorted(x[6:] for x in names if x.startswith('stack:'))
    odd = [x for x in said if not x.isdecimal()]
    return odd[0] if odd else max(map(int, said), default=0)


def handed(own, under, names=None):
    deep = {}

    def stack(n, above):
        if n in above:
            return '?'
        if n not in deep:
            said = [stack(x[7:], {*above, n}) for x in own[n] if x.startswith('callee:') and x[7:] in own]
            odd = [x for x in [pile(own[n]), *said] if isinstance(x, str)]
            deep[n] = odd[0] if odd else pile(own[n]) + max(said, default=0)
        return deep[n]

    def below(n):
        out, todo = set(), [n]
        while todo:
            c = todo.pop()
            if c not in out:
                out.add(c)
                todo += [*under(c), *(x[7:] for x in own.get(c, ()) if x.startswith('callee:'))]
        return out - {n}
    out = {}
    for n in own if names is None else names:
        got = {x for c in below(n) for x in own.get(c, ()) if x.partition(':')[0] not in (PART, 'stack', *NAMED_ARG)}
        size = stack(n, set())
        out[n] = {x for x in own[n] | got if not x.startswith('stack:')} | ({f'stack:{size}'} if size else set())
    return out


def rested(rows):
    return {x for t in rows if t[3] in ('proved', safety.ONE_ARRAY) and t[4] or t[2] in ('border', 'weak') and t[3] == 'hint' for x in names_of(own_part(t[5]))}


def through(table, under=lambda n: ()):
    rows = {}
    for t in table:
        rows.setdefault(t[0], []).append(t)
    own = {n: rested(l) for n, l in rows.items()}
    full = handed(own, under)
    for t in table:
        if t[3] in ('proved', safety.ONE_ARRAY) and t[4] and t[2] != PART and (more := full[t[0]] - own[t[0]]):
            t[5] += f'{PASSED} [assume {" ".join(sorted(more))}]'


def forbidden(t, args):
    if t[3] != 'input' or not args:
        return t
    said = {int(k): 0 if v == 'null' else int(v) for k, v in re.findall(r'\ba(\d+) = (null|\d+)', t[5])}
    flat = re.search(r'; arguments (\d+(?:, \d+)*)(?:;|$)', t[5])
    if not said and flat:
        said = dict(enumerate(int(v) for v in flat[1].split(', ')))
    for k, v in sorted(said.items()):
        if k >= len(args):
            continue
        if args[k] == 'bool' and v & 255 > 1:
            return [*t[:3], 'unknown', '', f'seen only with the value {v} for argument {k}, which is a bool', *t[6:]]
        if isinstance(args[k], dict) and 'fn' in args[k]:
            if v == 0 and not args[k].get('null'):
                return [*t[:3], 'unknown', '', f'seen only with null for argument {k}, which is a non-null function pointer', *t[6:]]
            if v != 0:
                return [*t[:3], 'unknown', '', f'seen only with the made-up address {v} for argument {k}, which is a function pointer', *t[6:]]
    return t


def silent(rows):
    said = {}
    for t in rows:
        if t[2] in SILENT and t[3] not in (*SETTLED, 'hint'):
            said[t[2]] = 'input' if 'input' in (t[3], said.get(t[2])) else t[3]
    return ','.join(f'{k}:{v}' for k, v in sorted(said.items()))


def judge(rows, words):
    told = [[*t[:3], 'unknown', '', 'seen only with an invented answer of a callee', *t[6:]] if t[3] == 'input' and not t[4] and INVENTED.search(t[5]) else t for t in rows if t[3] != 'hint']
    told = [[*t[:3], 'unknown', '', 'seen only in a text whose bytes the contract of a callee leaves open', *t[6:]] if t[3] == 'input' and not t[4] and HOLLOW.search(t[5]) else t for t in told]
    told = [t for t in told if t[2] not in SILENT or t[3] == 'input' and t[2] not in CUTS]
    if not told:
        return dict(verdict='unknown', cause='no row for this function', detail=next((t[5] for t in rows if t[2:4] == ['all', 'hint']), ''))
    hits = sorted((t for t in told if t[3] == 'input'), key=lambda t: (ORDER.index(class_of(t)), not t[4]))
    sure = [t for t in hits if t[4]]
    real = [t for t in sure if t[2] not in CUTS]
    if real:
        t = real[0]
        return dict(covered='yes', verdict='input', basis='theorem', cls=class_of(t), row=t, used=[t])
    proof, left = proof_of(told, words)
    open_ = list(dict.fromkeys(place(t) for t in left))
    if proof and not left:
        return dict(covered='yes', verdict='proved', basis='theorem', row=proof[0], used=proof)
    if hits:
        t = (sure or hits)[0]
        why = CUT if t[4] or t[2] == 'shift' else 'an input was seen in a run of the model, without a theorem'
        return dict(verdict='input', basis='theorem' if t[4] else 'run', cls=class_of(t), row=t, used=[t], open=open_, cause=why)
    if proof and all(t[3] == safety.ONE_ARRAY for t in left):
        return dict(verdict=safety.ONE_ARRAY, basis='theorem', row=left[0], used=proof + left, open=open_, cause='the border between arrays of the own frame is a guess')
    model = [t for t in left if t[2] == 'model']
    tried = [t for t in told if t[2] != 'model' and not t[5].startswith('not lifted')]
    if model and not tried:
        lost = [t for t in told if t[5].startswith('not lifted')]
        return dict(verdict='refused', row=(lost or model)[0], open=open_)
    if not left:
        return dict(verdict='unknown', row=told[0], cause='only the need of the pointers is proved, nothing about the rest of the function')
    rest = [t for t in left if t[2] != 'model' and t[3] == 'unknown'] or left
    own = [t for t in rest if t[2] == 'all'] or [t for t in rest if t[2] != 'callee'] or rest
    return dict(verdict='unknown', row=own[0], open=open_)


def spots(rows):
    good = [t for t in rows if t[3] == 'proved' and t[4]]
    return [t for t in rows if t[3] not in (*SETTLED, 'hint') and not settles(t) and t[2] not in (*SILENT, PART) and not bordered(t, good)]


def beneath(above):
    calls = {}
    for c, l in above.items():
        for n in l:
            calls.setdefault(n, set()).add(c)

    def under(n):
        out, todo = set(), [n]
        while todo:
            for c in calls.get(todo.pop(), ()):
                if c not in out:
                    out.add(c)
                    todo.append(c)
        return sorted(out - {n})
    return under


def sick(under, rows_of):
    for c in under:
        if not rows_of.get(c):
            return f'calls {c}, and nothing was said about it'
        if bad := spots(rows_of[c]):
            return f'calls {c}, where a place of kind {bad[0][2]} is open'
    return ''


def origin(program, d, args):
    fit, rows = getattr(program.types, 'fit', None), program.types.rows.get(d.name)
    given = bool(any(fit(d)) if fit else rows) or objects.place(d) in program.types.given
    out = ['types:sigs' if given else 'types:clone' if objects.CLONE.fullmatch(d.name) else 'types:debug'] if args is not None else []
    if any(isinstance(t, dict) and 'ptr' in t for t in args or []):
        out.append('len:sigs' if given else 'len:debug')
    if out and objects.place(d) in getattr(program, 'shrunk', ()):
        out.append('types:clone')
    return out


def vague(program, d):
    o = program.objects[d.path]
    debug = getattr(o, 'debug', None)
    frame = getattr(debug, 'frames', {}).get((d.section, d.value))
    code = o.elf.data(d.section, d.value, d.size)
    if frame is not None and frame.vars:
        border.tokens(debug, d.section, d.value, code)
        return border.unsure(debug, d.section, d.value)
    return border.busy(code, getattr(o.elf, 'jumps', {}).get((d.section, d.value), {}))


def narrowed(program, d):
    frame = getattr(getattr(program.objects[d.path], 'debug', None), 'frames', {}).get((d.section, d.value))
    return d.bind == objects.LOCAL and not getattr(frame, 'slow', False)


def lends(program, d, rows):
    return border.hands(getattr(program.objects[d.path], 'debug', None), d.section, d.value) and not any(t[2:4] == ['whole', 'proved'] and t[4] for t in rows)


def about(program, d, words, args):
    return {*origin(program, d, args), *(f'weak:{w}' for w in objects.weakly(program, d)), *(['fpcr0'] if floats(words) else []), *(['border:base'] if vague(program, d) else [])}


def unread(args):
    out = set()

    def walk(t):
        if isinstance(t, dict) and 'fn' in t and not set(t) - {'fn', 'ret', 'null'}:
            return
        if isinstance(t, dict):
            out.update(k for k, v in t.items() if k not in READ and v is not False)
            if isinstance(t.get('len'), int) and t['len'] < len(args) and str(args[t['len']]).startswith('i'):
                out.add('signed len')
            for v in t.values():
                walk(v)
        elif isinstance(t, (list, tuple)):
            for v in t:
                walk(v)
    shapes = getattr(outside, 'shapes', None)
    if not (shapes and args and shapes.new(args) and shapes.tokens(args) is not None):
        walk(list(args or []))
    return sorted(out)


def raw(program, d):
    code = program.objects[d.path].elf.data(d.section, d.value, d.size)
    return [f'{w:x}' for w, in struct.iter_unpack('<I', code[:len(code) // 4 * 4])]


def rests(found):
    memo = {}

    def why(n, above):
        if n in above:
            return f'{n} {PASS[1]}'
        if n not in memo:
            j, args, calls = found[n]
            memo[n] = '' if j['verdict'] == 'proved' else 'it is not proved'
            for c in calls if not memo[n] else ():
                if c in LIBRARY:
                    memo[n] = f'the contract of {c} is not used'
                elif c in found:
                    w = why(c, [*above, n])
                    if w or found[c][1] is None or any(isinstance(t, dict) for t in found[c][1]):
                        memo[n] = f'calls {c}: {w or PASS[0]}'
                if memo[n]:
                    break
        return memo[n]
    return why


def other_types(program, d):
    said = program.said.get(objects.place(d))
    rows = program.types.rows.get(d.name)
    if not said or said[0].name == d.name or not isinstance(rows, list):
        return False
    base = os.path.basename(d.path)
    mine = [r for r in rows if r[0] == base] or [r for r in rows if r[0] is None]
    return any(list(r[1]) != list(said[1] or []) or r[2] != said[2] for r in mine)


def callers(program, todo):
    out, at = {}, {(d.path, d.section, d.value): n for n, d in todo}
    for n, d in todo:
        elf = program.objects[d.path].elf
        rel = elf.relocs.get(d.section, {})
        for k, w in enumerate(raw(program, d)):
            w, pc = int(w, 16), d.value + 4 * k
            if pc in rel:
                sym, add = rel[pc][1:3]
                name, _, section, value, _ = elf.syms[sym]
                hit = at.get((d.path, section, value + add)) or next((m for m, x in todo if section == 0 and x.name == name), None)
            elif w >> 26 & 31 == 5:
                hit = at.get((d.path, d.section, pc + 4 * ((w & 0x3ffffff ^ 0x2000000) - 0x2000000)))
            else:
                continue
            if hit and hit != n:
                out.setdefault(hit, set()).add(n)
    return out


def owned(rows, t, why):
    said = next((x[5] for x in rows if x[2:4] == [OWN, 'hint']), '')
    return said if said and (why.endswith(PASS) if why else t is not None and settles(t)) else ''


def heap(n, under, rows_of):
    for c in (n, *under(n)):
        if why := fresh.lost(rows_of.get(c, [])):
            return ': ' + (why if c == n else f'{c}: {why}')
    return ''


def graph(program, names):
    whole = {n: d for n, d in names.items() if d is not None}
    for o in program.objects.values():
        for ds in o.at.values():
            for d in ds:
                whole.setdefault(program.key(d), d)
    return whole, callers(program, list(whole.items()))


def table(program, paths, names, rows_of, where, loose):
    if paths is None:
        todo = [(n, d) for n, d in names.items() if d is not None]
    else:
        todo = [(program.key(d), d) for o in (program.objects[os.path.realpath(p)] for p in paths) for d in [*(d for ds in o.at.values() for d in ds), *o.labels]]
    found, used = {}, {}
    for n, d in todo:
        if n in found:
            continue
        words, args = raw(program, d), program.said.get(objects.place(d), (d, None, None))[1]
        rows = [forbidden(t, args) for t in rows_of.get(n, [])]
        rows += [[n, at, 'shift', 'unknown', '', f'{LANES}: nothing says that each amount is below the width', ''] for at in lanes(words) if rows and not any(t[2] == 'shift' and t[1].split(',')[0] == at for t in rows)]
        j = judge(rows, words)
        a = {x for t in [*j.get('used', []), *(regions.used(args, rows) if j['verdict'] == 'proved' else [])] for x in names_of(own_part(t[5]))}
        odd = [*regions.left(args, rows, a), *unread(regions.rest(args))]
        if j['verdict'] == 'proved' and odd:
            j.update(covered='no', verdict='unknown', cause=f'the signature says {", ".join(odd)}, which the search does not read')
        if j['verdict'] == 'proved' and (why := against(a, args)):
            j.update(covered='no', verdict='unknown', cause=why)
        if j['verdict'] in ('proved', safety.ONE_ARRAY):
            a |= {x for t in rows_of.get(n, []) if t[2] in ('border', 'weak') and t[3] == 'hint' for x in names_of(t[5])}
            if fresh.asks(a):
                a |= {x for t in rows_of.get(n, []) if fresh.shown([t]) for x in names_of(t[5])} if fresh.shown(rows_of.get(n, [])) and not fresh.unread(a) else {fresh.OPEN}
            a |= {*about(program, d, words, args), *(f'weak:{w}' for w in loose.get(n, ())), *(['border:base'] if lends(program, d, rows) else [])}
        found[n], used[n] = (j, args, sorted(x[7:] for x in a if x.startswith('callee:'))), a
    whole, above = graph(program, dict(todo))
    why, under = rests(found), beneath(above)
    for n, l in variadic.calls(program, whole, above, rows_of, {n for n, (j, _, _) in found.items() if j['verdict'] == 'proved'}).items():
        used[n] |= {variadic.NAME + c for c, _ in l}
        if why_not := next((w for _, w in l if w), ''):
            found[n][0].update(covered='no', verdict='unknown', cause=why_not)
    held = [n for n, (j, _, _) in found.items() if j['verdict'] in ('proved', safety.ONE_ARRAY)]
    below = {c for n in held for c in under(n) if c not in held}
    empty = results.open_(program, whole, [*held, *below])
    for n in held:
        if found[n][0]['verdict'] == 'proved' and (at := next((c for c in [n, *sorted(under(n))] if c in empty), None)):
            found[n][0].update(covered='no', verdict='unknown', cause=empty[at] if at == n else f'calls {at}: {empty[at]}')
    names = {**{c: rested(rows_of.get(c, [])) | about(program, whole[c], raw(program, whole[c]), program.said.get(objects.place(whole[c]), (0, None))[1]) for c in below}, **{n: used[n] for n in held}}
    for n in atomics.open_(program, whole, under, names, variadic.signature):
        names[n] = names[n] | {atomics.OPEN}
    used.update(handed(names, under, held))
    for n in held:
        if found[n][0]['verdict'] == 'proved' and (late := against(used[n], found[n][1])):
            found[n][0].update(covered='no', verdict='unknown', cause=late)
    lost = {n: w for n, (j, _, _) in found.items() if j['verdict'] == 'proved' and (w := why(n, []) or sick(under(n), rows_of))}
    for n, (j, _, _) in found.items():
        if j['verdict'] == 'proved' and n not in lost:
            needs = [x[5:] for x in used[n] if x.startswith('need:')]
            open_ = sorted(c for x in needs for c in above.get(x, ()) if c != n and (c not in found or found[c][0]['verdict'] != 'proved' or c in lost))
            if open_:
                lost[n] = f'the need of {", ".join(needs)} is not shown for the caller {open_[0]}'
    fine = {n for n, (j, _, _) in found.items() if j['verdict'] == 'proved' and n not in lost}
    while odd := {n: l for n in sorted(fine) if (l := beyond(used[n], fine))}:
        for n, l in odd.items():
            found[n][0].update(covered='no', cause='it rests on ' + ', '.join(l) + (heap(n, under, rows_of) if fresh.OPEN in l else ''))
        fine -= set(odd)
    for n in fine:
        if any(x.startswith(GIVEN) for x in used[n]):
            found[n][0].update(cls='given')
    for n in pointed({n: used[n] for n, (j, _, _) in found.items() if j['verdict'] == 'proved' and n not in lost and n not in fine}, fine):
        found[n][0].update(cls='pointer', cause=POINTED)
    for n, (j, _, _) in found.items():
        if j['verdict'] == 'input' and j.get('covered') == 'yes' and (l := beyond(used[n], fine)):
            j.update(covered='no', cause='it rests on ' + ', '.join(l))
    for n, (j, _, _) in found.items():
        if j['verdict'] == 'input' and j.get('covered') == 'yes' and above.get(n, set()) - {n} and narrowed(program, whole[n]):
            j.update(covered='no', verdict='unknown', cause=INWARD)
    out = []
    for n, d in todo:
        j = found[n][0]
        if n in lost:
            j = {**j, 'covered': 'no', 'verdict': 'unknown', 'cause': lost[n]}
        if j['verdict'] in ('proved', 'input', safety.ONE_ARRAY) and other_types(program, d):
            j = {**j, 'covered': 'no', 'verdict': 'unknown', 'cause': 'two names of one code with different signatures, and only the first was looked at'}
        t = j.get('row')
        yes = j.get('covered') == 'yes'
        cause = '' if yes else safety.plain(j['cause'], found) if j.get('cause') else (f'{t[2]}: ' if t[2] not in ('model', 'outside') else '') + safety.plain(bare(t[5]), found)
        if j['verdict'] in ('unknown', 'refused') and (more := owned(rows_of.get(n, []), t, j.get('cause', ''))):
            cause = f'{cause}; ' * bool(j.get('cause')) + f'{OWN}: ' + safety.plain(bare(more), found)
        out.append([n, os.path.basename(d.path), d.name, j.get('covered', 'no'), j['verdict'], j.get('basis', 'none'), j.get('cls', ''),
                    t[2] if t else '', t[1].split(',')[0] if t else '', t[4] if t else '', ','.join(sorted(used[n])), ','.join(j.get('open', [])),
                    cause, bare(t[5]) if t else j['detail'], where(n), silent(rows_of.get(n, []))])
    return out


def write(path, rows):
    with open(path + '.part', 'w') as f:
        f.write(''.join('\t'.join(str(x).replace('\t', ' ').replace('\n', ' ') for x in r) + '\n' for r in [HEAD, *rows]))
    os.replace(path + '.part', path)


def summary(rows):
    yes = [r for r in rows if r[3] == 'yes']
    count = {}
    for r in rows:
        count[r[4]] = count.get(r[4], 0) + 1
    lines = [['covered', len(yes), len(rows), '', f'{100 * len(yes) / max(1, len(rows)):.1f} percent of all functions', '']]
    lines += [['verdict ' + v, k, '', '', '', ''] for v, k in sorted(count.items(), key=lambda x: -x[1])]
    under = sum(any(x.startswith(GIVEN) for x in r[10].split(',')) for r in yes)
    if under:
        lines[1:1] = [[STATED, under, len(rows), '', '', ''], ['covered without such a contract', len(yes) - under, len(rows), '', f'{100 * (len(yes) - under) / len(rows):.1f} percent of all functions', '']]
    apart = [r for r in rows if r[4] == 'proved' and r[3] != 'yes' and r[6] == 'pointer']
    if apart:
        lines.append([POINTED, len(apart), '', '', '', ''])
    more = [r for r in rows if r[4] == 'proved' and r[3] != 'yes' and r[6] != 'pointer']
    if more:
        lines.append(['proved, but it rests on a name that does not count', len(more), '', '', '', ''])
    left = [r for r in yes if r[15]]
    if left:
        lines.append(['covered, but a silent kind is open', len(left), '', '', '', ''])
    why = {}
    for r in rows:
        if r[3] != 'yes':
            why.setdefault((r[7], r[12]), []).append(r[0])
    return lines + [['why not covered', len(l), '', k, w, min(l, key=len)] for (k, w), l in sorted(why.items(), key=lambda x: (-len(x[1]), x[0]))]
