import re

PLAIN = set('types:debug types:sigs types:clone len:debug len:sigs buffers globals fields links objects:apart no_pac floats_ok fpcr0 border:debug'.split())
WORDS = ['isa:wide', 'one_thread', 'aligned:atomic', 'excl_ends', 'len:ptrdiff']
FACTS = ['top_byte', 'guard:fixed', 'got:fixed', 'tls:block', 'border:source', 'source:given']
SYSTEM = ['stack:N', *FACTS, 'table:fixed:SECTION', 'words:F', 'given:F']
CHECKED = {'addresses'}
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
SEEN = set('read write null freed freed_twice unwritten div0 min_div shift contract nullfn end'.split())
TRUTH = {'end': 'falls', 'endless': 'end'}
SIZE = {'u8': 1, 'i8': 1, 'bool': 1, 'void': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'f32': 4, 'u64': 8, 'i64': 8, 'f64': 8}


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


def strange(names, own=()):
    out = set()
    for x in names:
        head, _, rest = x.partition(':')
        if not (label(x) or rest and head in OF or head == OWN and rest in own):
            out.add(x)
    return out


def system(names):
    return {l for x in names if (l := label(x)) in SYSTEM} | CHECKED & set(names)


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
            continue
        el = t.get('ptr')
        unit = 8 if isinstance(el, dict) else SIZE.get(el)
        want = None
        whole = not any(x in t for x in ('zero', 'end', 'cases', 'link', 'any', 'end_of', 'fields')) and not isinstance(el, dict)
        if 'len' in t:
            want = vals.get(t['len'])
        elif 'size' in t:
            l = [vals.get(i) for i in t['size']['args']]
            if None not in l:
                want = t['size'].get('mul', 1)
                for x in l:
                    want *= x
                want += t['size'].get('add', 0)
        elif whole:
            want = t.get('count', 1)
        if v == 'null' or how == '=' and v == '0':
            if not (t.get('null') or t.get('any')):
                return f'argument {k} is null, the signature forbids it'
            if ('len' in t or 'size' in t) and want is not None and want > 0:
                return f'argument {k} is null with a length above 0'
            known += 1
        elif how == '->' and v.isdigit() and want is not None and unit:
            if int(v) != max(0, want) * unit:
                return f'argument {k} has {v} bytes, the signature says {max(0, want) * unit}'
            known += whole
    return '' if known == len(args) else None
