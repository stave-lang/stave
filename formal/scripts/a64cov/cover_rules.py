import collections, re

PLAIN = set('types:debug types:sigs types:clone len:debug len:sigs buffers globals fields links objects:apart no_pac floats_ok fpcr0 border:debug'.split())
WORDS = ['isa:wide', 'one_thread', 'aligned:atomic', 'excl_ends', 'len:ptrdiff']
FACTS = ['top_byte', 'guard:fixed', 'got:fixed', 'tls:block', 'border:source', 'source:given']
SYSTEM = ['stack:N', *FACTS, 'table:fixed:SECTION', 'words:F', 'given:F']
CHECKED = {'addresses'}
OF_KIND = {'stack:8M': 'stack', 'aligned:args': 'align', 'aligned:loaded': 'align', 'aligned:heap': 'align', 'quad_elems': 'align', 'args_writable': 'const_write', 'loaded_writable': 'const_write', 'loaded_alive': 'dangling'}
BESIDE_OUTSIDE = {'stores_outside_frame', 'in_bounds'}
OF_CHECKS = {'sanitizer', *CHECKED}
REFUSED = set('globals:section border:base effects:table callee:pointer blocks malloc:noreuse free:mapped page_zero aligned:offset heap:written'.split())
APART = WORDS + SYSTEM
NAMED = PLAIN | set(WORDS) | set(FACTS)
OF = ('need', 'words')
STANDARD = set('memcpy memmove memset memcmp memchr strlen strnlen strcpy strncpy strcat strncat strcmp strncmp strchr strrchr strstr malloc calloc realloc aligned_alloc reallocarray free abort exit '
               'printf fprintf sprintf snprintf vsnprintf puts __stack_chk_fail'.split())
ATOMIC = re.compile(r'__aarch64_(?:cas|swp|ldadd|ldclr|ldeor|ldset)[1248]_(?:relax|acq|rel|acq_rel|sync)')
OF_ARGUMENT = ('not_null', 'ends')
STACK = 8 << 20
FIXED = re.compile(r'\.(?:rodata|data\.rel\.ro)(?:\.\S+)?')
OWN = 'callee'
SETTLES = {'all', 'whole', 'model', 'outside', 'unwritten', 'access', 'frame', 'callee', 'div0', 'min_div', 'shift', 'end', 'brk'}
ACCESS = {'read', 'write', 'outside', 'null', 'freed', 'readonly', 'const_write', 'dangling', 'contract', 'crosses', 'signal', 'bad_free', 'call'}
FRAME = {'read', 'write', 'dangling', 'crosses', 'outside', 'return_address', 'canary'}
MEANS = {'outside': ACCESS, 'access': ACCESS, 'crosses': FRAME, 'beside': FRAME, 'frame': FRAME | {'unwritten'}, 'unwritten': {'unwritten', 'heap_unwritten', 'format'}, 'end': {'end', 'stack'},
         'contract': {'contract', 'call', 'format', 'freed_twice', 'bad_free', 'read', 'write', 'outside', 'null'}, 'null': {'null', 'nullfn', 'nonnull', 'jump'}, 'callee': {'nullfn', 'contract', 'call', 'jump'}, 'freed_twice': {'freed_twice', 'bad_free'},
         'heap': {'freed', 'freed_twice', 'heap_unwritten'}, 'falls': {'falls'}, 'brk': {'trap', 'unreachable'}, 'need': {'call', 'contract'},
         'signed_overflow': {'signed', 'min_div'}, 'div': {'div0', 'min_div'}, 'object': {'null', 'align', 'read', 'write', 'freed', 'dangling'}, 'bounds': {'read', 'write', 'inner'}, 'local_bounds': {'read', 'write', 'inner'}, 'pointer': {'ptr_arith'},
         'bool_enum': {'bool'}, 'missing_return': {'no_return'}, 'builtin_zero': {'builtin0'}, 'function_type': {'fn_type'}, 'float_cast': {'float_int'}, 'unreachable': {'unreachable', 'falls'}}
CLASSES = {'stops': ACCESS | FRAME | {'trap', 'jump', 'nullfn', 'falls'}, 'unwritten': {'unwritten', 'heap_unwritten'}, 'endless': {'end', 'stack'}, 'hides': {'div0', 'min_div', 'shift'}, 'contract': {'contract', 'call'}, 'heap': {'freed', 'freed_twice', 'bad_free'}}
SEEN = set('read write null freed freed_twice unwritten heap_unwritten div0 min_div shift contract nullfn end'.split())
RESULT = 'result'
TRUTH = {'end': 'falls', 'endless': 'end'}
SIZE = {'u8': 1, 'i8': 1, 'bool': 1, 'void': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'f32': 4, 'u64': 8, 'i64': 8, 'f64': 8}
OPS = {'==': lambda a, b: a == b, '!=': lambda a, b: a != b, '<': lambda a, b: a < b, '<=': lambda a, b: a <= b, '>': lambda a, b: a > b, '>=': lambda a, b: a >= b}


def named(row):
    text = ' '.join([row.get('assumes') or '', *re.findall(r'\[assume ([^\]]*)\]', row.get('detail') or '')])
    return {x for x in re.split(r'[\s,;]+', text) if x}


def label(name):
    head, _, rest = name.partition(':')
    if name in NAMED:
        return name
    if head == 'contract' and (rest in STANDARD or ATOMIC.fullmatch(rest)):
        return head
    if head == 'stack' and rest.isdecimal() and int(rest) <= STACK:
        return 'stack:N'
    if head == 'table' and rest.startswith('fixed:') and FIXED.fullmatch(rest[6:]):
        return 'table:fixed:SECTION'
    if head in OF_ARGUMENT and re.fullmatch(r'a[0-9]+', rest):
        return head
    if head in ('words', 'given') and rest:
        return head + ':F'
    return ''


def strange(names, own=(), kind='', inside=False, checks=False):
    out = set()
    for x in names:
        head, _, rest = x.partition(':')
        if x in REFUSED or not (label(x) or rest and head in OF or head == OWN and rest in own or OF_KIND.get(x, '-') == kind or inside and x in BESIDE_OUTSIDE or checks and x in OF_CHECKS):
            out.add(x)
    return out


def system(names):
    return {'stack:N' if x == 'stack:8M' else l for x in names if (l := label(x)) in SYSTEM or x == 'stack:8M'} | CHECKED & set(names)


def apart(kinds, group=''):
    return bool(kinds) and (kinds <= {RESULT} or bool(group) and not kinds & SEEN)


def lets(t, key):
    if isinstance(t, dict):
        return bool(t.get(key)) or any(lets(v, key) for v in t.values())
    return isinstance(t, (list, tuple)) and any(lets(v, key) for v in t)


def denied(names, args):
    if args is None:
        return ''
    if 'objects:apart' in names and lets(args, 'overlap'):
        return 'the proof takes the buffers as apart, the signature allows them to overlap'
    for x in sorted(names):
        head, _, rest = x.partition(':')
        if head not in OF_ARGUMENT or not label(x):
            continue
        k = int(rest[1:])
        t = args[k] if k < len(args) else None
        if head == 'not_null' and (not isinstance(t, dict) or t.get('null') or t.get('any')):
            return f'the proof takes argument {k} as not null, the signature allows null'
        if head == 'ends' and (not isinstance(t, dict) or not t.get('zero')):
            return f'the proof takes argument {k} as a text that ends, the signature does not say so'
    return ''


def rests(names, me):
    out = {x.partition(':')[2] for x in names if x.partition(':')[0] in (OWN, 'need')}
    return out - {me} if OWN + ':' + me not in names else out


def firm(deps, good):
    good = set(good)
    while more := {k for k in deps if k not in good and deps[k] and deps[k] <= good}:
        good |= more
    return good


def fits(kind, kinds, cls=''):
    return kind in kinds or bool(MEANS.get(kind, set()) & kinds) or kind in ('callee', 'all', 'whole') and bool(CLASSES.get(cls, set()) & kinds)


def value(v, t):
    if t not in SIZE or t[0] not in 'uib':
        return None
    n = 8 * SIZE[t]
    v &= (1 << n) - 1
    return v - (1 << n) if t[0] == 'i' and v >> n - 1 else v


def breaks(args, detail):
    said = dict((int(a), (how, v)) for a, how, v in re.findall(r'\ba(\d+) (=|->) (null|\d+|object)', detail))
    flat = re.search(r'; arguments (\d+(?:, \d+)*)(?:;|$)', detail)
    if not said and flat:
        said = {k: ('=', v) for k, v in enumerate(flat[1].split(', '))}
    if not said or not args:
        return None
    vals = {k: value(int(v), args[k]) for k, (how, v) in said.items() if how == '=' and v.isdigit() and k < len(args) and isinstance(args[k], str)}
    known = 0
    for k, (how, v) in sorted(said.items()):
        if k >= len(args):
            return f'argument {k} is not in the signature'
        t = args[k]
        if isinstance(t, str):
            if t == 'bool' and v.isdigit() and int(v) & 255 > 1:
                return f'argument {k} is a bool with the value {v}'
            known += 1
            continue
        if 'fn' in t:
            if v in ('null', '0'):
                if not t.get('null'):
                    return f'argument {k} is null, the signature forbids it'
            known += 1
            continue
        if t.get('any'):
            known += 1
            continue
        el = t.get('ptr')
        unit = 8 if isinstance(el, dict) else SIZE.get(el)
        want = None
        is_struct = 'fields' in t or 'link' in t
        whole = not any(x in t for x in ('zero', 'end', 'link', 'any', 'end_of', 'fields')) and not isinstance(el, dict)
        if 'len' in t:
            want = vals.get(t['len'])
        elif 'size' in t:
            l = [vals.get(i) for i in t['size']['args']]
            if None not in l:
                want = t['size'].get('mul', 1)
                for x in l:
                    want *= x
                want += t['size'].get('add', 0)
        elif 'cases' in t and isinstance(t['cases'], list):
            for c in t['cases']:
                if not isinstance(c, dict) or not isinstance(c.get('count'), int):
                    break
                if 'arg' not in c:
                    want = c['count']
                    break
                av = vals.get(c['arg'])
                op = OPS.get(c.get('op'))
                if av is None or op is None or not isinstance(c.get('to'), int):
                    break
                if op(av, c['to']):
                    want = c['count']
                    break
        elif whole or is_struct:
            want = t.get('count', 1)
        if v == 'null' or how == '=' and v == '0':
            if not (t.get('null') or t.get('any')):
                return f'argument {k} is null, the signature forbids it'
            if ('len' in t or 'size' in t or 'cases' in t) and want is not None and want > 0:
                return f'argument {k} is null with a length above 0'
            known += 1
        elif how == '->' and v == 'object':
            known += 1
        elif how == '->' and v.isdigit() and unit:
            nbytes = int(v)
            if t.get('zero'):
                if nbytes < unit:
                    return f'argument {k} has {v} bytes, the signature says at least {unit}'
                known += 1
            elif 'end' in t:
                if nbytes % unit != 0:
                    return f'argument {k} has {v} bytes, not a multiple of {unit}'
                known += 1
            elif 'end_of' in t:
                known += 1
            elif is_struct:
                if want is not None:
                    need = max(0, want) * unit
                    if nbytes < need:
                        return f'argument {k} has {v} bytes, the signature says {need}'
                    known += 1
            elif want is not None:
                need = max(0, want) * unit
                if nbytes != need:
                    return f'argument {k} has {v} bytes, the signature says {need}'
                known += whole
        elif how == '=' and v.isdigit() and v != '0':
            if 'end' in t and isinstance(t['end'], int):
                end_s = said.get(t['end'])
                if end_s and end_s[0] == '=' and end_s[1].isdigit() and end_s[1] != '0':
                    diff = int(end_s[1]) - int(v)
                    if diff < 0:
                        return f'argument {t["end"]} is before argument {k}'
                    if unit and diff % unit != 0:
                        return f'argument {k} has {diff} bytes, not a multiple of {unit}'
                    known += 1
            elif 'end_of' in t and isinstance(t['end_of'], int):
                start_s = said.get(t['end_of'])
                if start_s:
                    if start_s[1] == 'null' or start_s == ('=', '0'):
                        return f'argument {k} is non-null while argument {t["end_of"]} is null'
                    if start_s[0] == '=' and start_s[1].isdigit() and start_s[1] != '0':
                        if int(v) < int(start_s[1]):
                            return f'argument {k} is before argument {t["end_of"]}'
                        known += 1
    return '' if known == len(args) else None


WRONG = re.compile(r'(\w+)_bad\d*\b')


def items(text):
    text = re.sub(r'^#ifdef __cplusplus\n.*?^#endif$', '', text, flags=re.S | re.M)
    flat = re.sub(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'', lambda m: ' ' * len(m[0]), text, flags=re.S)
    out, deep, at, head = [], 0, 0, None
    for i, c in enumerate(flat):
        if c == '#' and not deep and not flat[at:i].strip():
            end = re.compile(r'(?<!\\)\n|\Z').search(flat, i).start()
            out.append((text[i:end], text[i:end]))
            flat = flat[:i] + ' ' * (end - i) + flat[end:]
            at = end
        elif i < at:
            continue
        elif c in '{([':
            if c == '{' and not deep and head is None:
                head = i
            deep += 1
        elif c in '})]':
            deep -= 1
            if c == '}' and not deep and head is not None and flat[at:head].rstrip().endswith(')') and '=' not in flat[at:head]:
                out.append((flat[at:head], text[at:i + 1]))
                at, head = i + 1, None
        elif c == ';' and not deep:
            part = flat[at:i]
            out.append((part.split('=')[0], text[at:i]))
            at, head = i + 1, None
    return out


def alike(text):
    parts = collections.defaultdict(list)
    for head, body in items(text):
        for n in set(re.findall(r'\w+_(?:ok|bad\d*)\b', head)):
            parts[n].append(body)

    def plain(n):
        return sorted(' '.join(WRONG.sub(r'\1_ok', b).split()) for b in parts[n])
    wrong = {n for n in parts if WRONG.fullmatch(n)}
    same = {n for n in wrong if plain(n) == plain(WRONG.sub(r'\1_ok', n))}
    while less := {n for n in same if {m[0] for b in parts[n] for m in WRONG.finditer(b)} - same}:
        same -= less
    return same


def went_wrong(truth):
    return {('.chk' in t['object'], t['function']) for t in truth if t['verdict'] == 'bad' and t['basis'] != 'text'}


def gone(m, wrong):
    return m['group'] in ('A', 'B') and m['kind'] not in ('read', 'write') and ('.chk' in m['object'], m['function'].split('.')[0]) in wrong


def side(twin, same, leads, removed, elsewhere):
    if twin in ('ok', 'right', ''):
        return 'right', ''
    if same:
        return 'same', ''
    if elsewhere and not leads:
        return '', 'the planted error shows in another function of the object, whether this one is right is not known'
    if removed:
        return 'erased', ''
    return '', 'neither the text nor the machine code showed the planted error in this function, or the runs of this build cannot show its kind'
