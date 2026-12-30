import json, os, random, re, sys

PRELUDE = '''typedef unsigned char u8; typedef unsigned short u16; typedef unsigned int u32; typedef unsigned long u64;
typedef signed char i8; typedef short i16; typedef int i32; typedef long i64; typedef float f32; typedef double f64;
'''
SCALARS = {'u8', 'u16', 'u32', 'u64', 'i8', 'i16', 'i32', 'i64', 'f32', 'f64', 'bool', 'void'}
EXTERNS = {
    'memcpy': 'void *memcpy(void *, const void *, u64);', 'memmove': 'void *memmove(void *, const void *, u64);',
    'memset': 'void *memset(void *, int, u64);', 'memcmp': 'int memcmp(const void *, const void *, u64);',
    'strlen': 'u64 strlen(const char *);', 'malloc': 'void *malloc(u64);', 'calloc': 'void *calloc(u64, u64);',
    'realloc': 'void *realloc(void *, u64);', 'free': 'void free(void *);', 'ext_get': 'u32 ext_get(u32);', 'ext_put': 'void ext_put(u32);',
    'ext_read': 'i64 ext_read(u8 *, u64);', 'ext_sum': 'u32 ext_sum(const u8 *, u64);', 'ext_fail': '__attribute__((noreturn)) void ext_fail(void);',
}
KINDS = {'off1': 'offbyone', 'signed': 'signedcmp', 'overflow': 'sizeoverflow', 'unterm': 'unterminated', 'div0': 'divzero', 'unwritten': 'uninit', 'freed': 'uaf', 'freed_twice': 'doublefree', 'null': 'nonull'}
AXES = {
    'el': {'float': 'f64'}, 'pl': {'arg': 'arglen', 'list': 'node', 'tree': 'node', 'table': 'const'}, 'ac': {'fromend': 'end', 'masked': 'mask', 'tables': 'table2', 'field': 'offset', 'direct': 'offset'},
    'ct': {'nested': 'nest', 'recursion': 'rec', 'if': 'ifs', 'switch': 'switchs'}, 'ca': {'library': 'lib', 'callback': 'fnptr'},
    'id': {'string': 'strbuild', 'number': 'numtext', 'tokenizer': 'token', 'hashtable': 'hash', 'ringbuffer': 'ring', 'runlength': 'runlen', 'allocator': 'alloc', 'buffer': 'alloc', 'trim': 'strbuild'},
}
CALLER = {'short', 'count', 'dangling', 'overlap', 'swap', 'offset', 'nullfn', 'stale'}
MORE = ['where', 'touch', 'calls']
CHOICE = re.compile(r'<%(\^?)([a-z0-9_]+)(\.\d)?:(.*?)%%(.*?)%>', re.S)


class Fault(Exception):
    pass


def split(text):
    out, deep, cur = [], 0, ''
    for c in text:
        deep += (c in '{[(') - (c in '}])')
        if c == ',' and not deep:
            out.append(cur.strip())
            cur = ''
        else:
            cur += c
    return [x for x in [*out, cur.strip()] if x]


def contract(text):
    if text.startswith('{'):
        return json.loads(text)
    head, *flags = text.split('/')
    m = re.fullmatch(r'(\w+)(?:([@*><])(\d+)|(~))?', head)
    if not m or m[1] not in SCALARS:
        raise Fault(f'contract {text!r}')
    if not m[2] and not m[4] and not flags:
        return m[1]
    out = {'ptr': m[1]}
    if m[2]:
        out[{'@': 'len', '*': 'count', '>': 'end', '<': 'end_of'}[m[2]]] = int(m[3])
    if m[4]:
        out['zero'] = True
    for f in flags:
        if f in ('null', 'heap', 'out', 'any'):
            out[f] = True
        elif f[:2] == 'ov':
            out.setdefault('overlap', []).append(int(f[2:]))
        elif f[:2] == 'in':
            out['in'] = int(f[2:])
        elif f[:2] == 't:':
            out['type'] = f[2:]
        elif f:
            raise Fault(f'flag {f!r}')
    return out


class Unit:
    def __init__(self, kind, name, args, ret):
        self.kind, self.name, self.args, self.ret, self.text = kind, name, args, ret, ''


class Family:
    def __init__(self, name, where):
        self.name, self.where, self.axes, self.params, self.common, self.units = name, where, {}, {}, '', []


def read(path):
    out, unit, common = [], None, False
    with open(path) as f:
        for nr, l in enumerate(f, 1):
            if m := re.match(r'family (\w+)$', l):
                out.append(Family(m[1], f'{os.path.basename(path)}:{nr}'))
                unit, common = None, False
            elif m := re.match(r'axes: (.*)$', l):
                out[-1].axes = dict(x.split('=') for x in m[1].split())
            elif re.match(r'common:$', l):
                unit, common = None, True
            elif m := re.match(r'(helper|main) (\w+): (.*) -> (.*)$', l):
                unit, common = Unit(m[1], m[2], m[3], m[4]), False
                out[-1].units.append(unit)
            elif m := re.match(r'data (\w+):$', l):
                unit, common = Unit('data', m[1], '', ''), False
                out[-1].units.append(unit)
            elif unit is None and not common and (m := re.match(r'([A-Z]\w*): (.*)$', l)):
                out[-1].params[m[1]] = m[2].split()
            elif unit is not None:
                unit.text += l
            elif common:
                out[-1].common += l
            elif l.strip():
                raise Fault(f'{path}:{nr}: {l.strip()!r} stands nowhere')
    return out


def fill(text, given):
    def one(m):
        if m[1]:
            return str(given[m[1]])
        return str(eval(m[2], {'__builtins__': {}}, {'max': max, 'min': min, 'size': size, **given}))
    return re.sub(r'\$(?:(\w+)|\{([^{}]*)\})', one, text)


def size(t):
    return int(t[1:]) // 8


def header(text):
    depth = 0
    for i, c in enumerate(text):
        if c == '{' and not depth:
            return text[:i].strip()
        depth += (c == '(') - (c == ')')
    raise Fault('no body')


class Instance:
    def __init__(self, fam, inst, seed):
        self.fam, self.inst, self.base = fam, inst, f'{fam.name}{inst}'
        r = random.Random(f'{seed}/{fam.name}/{inst}')
        self.given = {}
        for k, v in fam.params.items():
            x = v[(r.randrange(len(v)) + inst) % len(v)]
            self.given[k] = int(x) if re.fullmatch(r'-?\d+', x) else x
        self.keep = r.random() < 0.75 or inst == 0
        self.funs = []
        self.axes = {k: AXES[k].get(fam.axes[k], fam.axes[k]) for k in AXES}
        if self.axes['el'] == 'int':
            self.axes['el'] = str(self.given.get('T', 'u32'))
        self.write()

    def write(self):
        fam = self.fam
        units = {u.name: u for u in fam.units}
        text = {u.name: fill(u.text, self.given) for u in fam.units}
        labels = []
        for u in fam.units:
            for m in CHOICE.finditer(text[u.name]):
                if (m[2], m[3] or '') not in labels:
                    labels.append((m[2], m[3] or ''))
        uses = {n: [x for x in dict.fromkeys(re.findall(r'@(\w+)', t)) if x != n] for n, t in text.items()}
        for n, l in uses.items():
            for x in l:
                if x not in units:
                    raise Fault(f'{fam.where}: @{x} is not known')

        def pick(t, label):
            return CHOICE.sub(lambda m: m[5] if (m[2], m[3] or '') == label else m[4], t)

        def real(n, seen=()):
            out = []
            for x in uses[n]:
                if units[x].kind == 'data':
                    if x not in seen:
                        out += real(x, (*seen, x))
                else:
                    out.append(x)
            return list(dict.fromkeys(out))
        called = {x for n in units if units[n].kind != 'data' for x in real(n)}
        for l in {x for n in units if units[n].kind == 'data' for x in uses[n]}:
            called.add(l)
        emit = []
        for k, label in enumerate([None, *labels]):
            tail = 'ok' if not k else 'bad' if k == 1 else f'bad{k}'
            own = {n for n in units if label and any((m[2], m[3] or '') == label for m in CHOICE.finditer(text[n]))}
            touched = set(own) if label else set(units)
            while label and (more := {n for n in units if n not in touched and set(uses[n]) & touched}):
                touched |= more
            owner = next((n for n in units if n in own), None)
            forced = label and any(m[1] for n in own for m in CHOICE.finditer(text[n]) if (m[2], m[3] or '') == label)
            place = '' if not label else 'caller' if forced or label[0] in CALLER or owner not in called and units[owner].kind != 'data' else 'callee'
            for u in fam.units:
                if u.name not in touched:
                    continue
                name = lambda x: f'{self.base}_{x}_{tail if x in touched else "ok"}'
                body = re.sub(r'@(\w+)', lambda m: name(m[1]), pick(text[u.name], label)).strip()
                if u.kind == 'data':
                    emit.append((True, body))
                    continue
                if u.kind == 'helper' and self.keep:
                    body = '__attribute__((noinline)) ' + body
                emit.append((False, body))
                self.funs.append({
                    'name': name(u.name), 'twin': tail, 'role': u.kind, 'mistake': KINDS.get(label[0], label[0]) if label else '-',
                    'args': [contract(x) for x in split(fill(u.args, self.given))], 'ret': contract(fill(u.ret, self.given)),
                    'where': place, 'touch': '' if not label else 'own' if u.name in own else 'below',
                    'calls': [name(x) for x in real(u.name)], 'root': u.name not in called})
            if label and not own:
                raise Fault(f'{fam.where}: {label} changes nothing')
        common = fill(fam.common, self.given)
        whole = common + ''.join(t for _, t in emit)
        need = [p for n, p in EXTERNS.items() if re.search(rf"\b{n}\b", whole)]
        heads = [header(t) + ';' for data, t in emit if not data]
        self.text = PRELUDE + '\n'.join(need) + ('\n' if need else '') + common + '\n'.join([*heads, *(t for _, t in emit)]) + '\n'


def families(folder):
    out = []
    for f in sorted(os.listdir(folder)):
        if f.startswith('ptr_') and f.endswith('.fam'):
            out += read(os.path.join(folder, f))
    names = [f.name for f in out]
    if len(set(names)) != len(names):
        raise Fault('a family name occurs twice')
    return out
