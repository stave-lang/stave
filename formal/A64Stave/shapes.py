import objects

SIZE = {'bool': 1, 'u8': 1, 'i8': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'f32': 4, 'u64': 8, 'i64': 8, 'f64': 8}
KNOWN = {'ptr', 'len', 'count', 'size', 'null', 'type', 'fields', 'link', 'heap', 'len_at', 'len_type', 'mul', 'at', 'acyclic', 'align'}
LENGTH = {'len', 'count', 'size', 'len_at'}
WORD = {'f32': 'd', 'bool': 'w'}
HEAP = {'malloc', 'calloc', 'free'}
NEW = {'null', 'size', 'fields', 'link', 'heap'}


class Odd(Exception):
    pass


def unit(t):
    ptr = t.get('ptr')
    if isinstance(ptr, str) and ptr in SIZE:
        return SIZE[ptr]
    if isinstance(ptr, dict) and 'ptr' in ptr:
        return 8
    raise Odd(f'signature with a pointer to {ptr if isinstance(ptr, str) else "something without a size"}')


def only(t):
    more = set(t) - KNOWN
    if more:
        raise Odd(f'signature says {", ".join(sorted(more))}')
    if t.get('acyclic', True) is not True:
        raise Odd('signature says acyclic: false, so following the links may come back to a node')
    if len(LENGTH & set(t)) > 1:
        raise Odd(f'signature says {" and ".join(sorted(LENGTH & set(t)))} for one pointer')
    if 'len_at' not in t and {'mul', 'len_type'} & set(t):
        raise Odd(f'signature says {", ".join(sorted({"mul", "len_type"} & set(t)))} without len_at')


class Shapes:
    def __init__(self, args):
        self.args, self.done = args, []

    def signed(self, k):
        t = self.args[k]
        if t not in ('u32', 'i32', 'u64', 'i64', 'u8', 'u16'):
            raise Odd('signature with a length argument that is no integer')
        return 's' if t[0] == 'i' else ''

    def length(self, t):
        z = unit(t)
        if 'len' in t:
            return z, [t['len']], 0
        if 'count' in t:
            return 0, [], z * t['count']
        if 'size' in t:
            s = t['size']
            if set(s) - {'args', 'mul', 'add'}:
                raise Odd(f'signature says {", ".join(sorted(set(s) - {"args", "mul", "add"}))} in size')
            return z * s.get('mul', 1), list(s['args']), z * s.get('add', 0)
        raise Odd('signature with a pointer without a length')

    def deep(self, t):
        return 'fields' in t or 'link' in t or isinstance(t.get('ptr'), dict) or bool(t.get('heap')) and 'count' in t

    def slot(self, t):
        inner = t['ptr']
        return dict(ptr='u64', count=1, fields=[dict(at=0, **inner)])

    def shape(self, t, whole):
        only(t)
        n = len(self.done)
        self.done.append(None)
        cells, bufs, counts, j = [], [], {}, 0
        loose = any(f.get('heap') for f in t.get('fields', []))
        for o in t.get('link', []):
            cells.append(f'{o}.L.{n}.1.1.-')
        for f in t.get('fields', []):
            only(f)
            null, at = int(bool(f.get('null'))), f['at']
            if self.deep(f):
                m, a, c = self.length(f)
                if isinstance(f['ptr'], dict):
                    if (m, a, c) != (0, [], 8):
                        raise Odd('signature with a field that leads to an array of pointers')
                    f = self.slot(f)
                elif a:
                    raise Odd('signature with a field that leads to an array of structs')
                u = self.shape({k: v for k, v in f.items() if k != 'at'}, c)
                cells.append(f'{at}.L.{u}.{null}.1.{j}')
                j += 1
                continue
            cells.append(f'{at}.V.8.{j}')
            mine, j = j, j + 1
            if 'len_at' in f:
                k = (f['len_at'], f.get('len_type', 'u64'))
                if k[1] not in ('u8', 'u16', 'u32', 'u64', 'bool'):
                    raise Odd('signature with a signed length field')
                if k not in counts:
                    counts[k] = j
                    cells.append(f'{k[0]}.V.{SIZE[k[1]]}.{j}')
                    j += 1
                bufs.append(f'{mine}.{null}.0.{unit(f) * f.get("mul", 1)}*{counts[k]}.-')
            else:
                m, a, c = self.length(f)
                if len(a) > 1 or a and self.signed(a[0]):
                    raise Odd('signature with a field whose length has two or signed arguments')
                bufs.append(f'{mine}.{null}.{c}.-.{f"{m}*{a[0]}" if a else "-"}')
        spans = sorted((int(c.split('.')[0]), 8 if c.split('.')[1] == 'L' else int(c.split('.')[2])) for c in cells)
        if any(at < 0 or at + size > whole for at, size in spans):
            raise Odd('signature with a field outside its object')
        if any(a + size > b for (a, size), (b, _) in zip(spans, spans[1:])):
            raise Odd('signature with two fields at one place')
        self.done[n] = f'~{whole}:{",".join(cells) or "-"}:{",".join(bufs) or "-"}{":H" if t.get("heap") else ""}{":F" if loose else ""}'
        return n

    def argument(self, t):
        if objects.lifted(t):
            return objects.KIND[t]
        if isinstance(t, str) and t in WORD:
            return WORD[t]
        if isinstance(t, dict) and 'fn' in t:
            if t.get('null'):
                return 'x'
            raise Odd('signature with a non-null function pointer')
        if not isinstance(t, dict) or 'ptr' not in t:
            raise Odd('signature with a type that is not read')
        only(t)
        null = int(bool(t.get('null')))
        m, a, c = self.length(t)
        names = ','.join(f'{k}{self.signed(k)}' for k in a) or '-'
        if not self.deep(t):
            return f'{"P" if t.get("heap") else "B"}:{m}:{c}:{names}:{2 if null and a and not c else null}'
        if isinstance(t['ptr'], dict):
            u, step = self.shape(self.slot(t), 8), 8
        elif a:
            if len(a) != 1 or c:
                raise Odd('signature with an array of structs of two lengths')
            u, step = self.shape(t, m), m
        else:
            return f'O:{self.shape(t, c)}:{null}'
        if (m, a, c) == (0, [], 8):
            return f'O:{u}:{null}'
        if null:
            raise Odd('signature with an array of objects that may be null')
        return f'R:{u}:{m}:{c}:{names}'


def new(args):
    def one(t):
        if not isinstance(t, dict) or 'ptr' not in t:
            return False
        k = t.get('len')
        return bool(NEW & set(t)) or isinstance(t['ptr'], dict) or k is not None and str(args[k])[0] == 'i'
    return any(one(t) for t in args)


def read(args, heap=False):
    if not heap and not new(args):
        return None, ''
    s = Shapes(args)
    try:
        return ([s.argument(t) for t in args], s.done), ''
    except Odd as e:
        return None, str(e)
    except (IndexError, KeyError, TypeError, ValueError):
        return None, 'signature with a part that cannot be read'


def tokens(args, heap=False):
    return read(args, heap)[0]


def odd(args, heap=False):
    return read(args, heap)[1]
