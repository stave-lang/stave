import json, re

SIZE = {'bool': 1, 'u8': 1, 'i8': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'f32': 4, 'u64': 8, 'i64': 8, 'f64': 8}
TABLE = set('memcpy memmove memset memcmp strlen strcpy strncpy strcmp strchr malloc calloc free abort exit __stack_chk_fail snprintf'.split())
PREFIX = '__aarch64_'
MARK, POINTER = 'given:', 'pointer:'
PARTS = [('gone', r'never returns'), ('any', r'any value'), ('quiet', r'touches nothing(?: the caller can see| of the caller)?'), ('reads', r'reads n bytes(?: from p on)?'),
         ('texts', r'reads the text, and one text for each %s'), ('text', r'reads the text(?: f)?'), ('signed', r'result r in -1 \.\. n'),
         ('fills', r'for r > 0 the first r bytes are written, nothing else')]
PARTS = [(k, re.compile(rx)) for k, rx in PARTS]
SCOPE = ('quiet', 'reads', 'texts', 'text', 'fills')
FORM = re.compile(r'[a-z0-9=:;.,?-]+')


class Odd(Exception):
    pass


class Contract:
    def __init__(self, form, words, shown, slots=None):
        self.form, self.words, self.shown, self.slots = form, words, shown, slots


def width(t):
    if isinstance(t, dict):
        return 'x'
    if t not in SIZE:
        raise Odd(f'type {t}')
    return '' if t[0] == 'f' else 'x' if SIZE[t] == 8 else 'w'


def registers(args):
    out, x, d = [], 0, 0
    for t in args:
        w = width(t)
        out.append((x, w) if w else (d, ''))
        x, d = x + bool(w), d + (not w)
    if x > 8 or d > 8:
        raise Odd('an argument on the stack')
    return out


def number(args, regs, k):
    if not isinstance(k, int) or not 0 <= k < len(args) or not regs[k][1] or isinstance(args[k], dict):
        raise Odd('a length that is no number argument')
    return ('s' if args[k][0] == 'i' else 'a') + str(regs[k][0])


def bytes_of(args, regs, t):
    unit = SIZE.get(t['ptr']) if isinstance(t['ptr'], str) else None
    if unit is None:
        raise Odd('a pointer to something that is no number')
    if set(t) - {'ptr', 'len', 'count', 'null'} or ('len' in t) == ('count' in t):
        raise Odd('a pointer without one length')
    if 'count' in t:
        return str(unit * t['count'])
    n = number(args, regs, t['len'])
    return n if unit == 1 else f'mul.{unit}.{n}'


def kind(t):
    if isinstance(t, dict):
        more = 'n' if 'len' in t else str(t.get('count', '')) if 'count' in t else 'text' if t.get('zero') else ''
        return f'{t["ptr"] if isinstance(t["ptr"], str) else "pointer"}[{more}]' + ' or null' * bool(t.get('null'))
    return t


def shown(args, ret):
    return f'({", ".join(kind(t) for t in args)}) -> {ret if isinstance(ret, str) else "pointer"}'


def parts(words):
    out = []
    for p in words.split(';'):
        found = [k for k, rx in PARTS if rx.fullmatch(p.strip())]
        if not found:
            raise Odd(f'"{p.strip()}" has no meaning for the search')
        out += found
    if len(set(out)) != len(out):
        raise Odd('a part said twice')
    return out


def contract(e):
    if not isinstance(e, dict) or not isinstance(e.get('args'), list) or 'ret' not in e or not isinstance(e.get('contract'), str):
        raise Odd('no types, or no contract')
    args, ret, words = list(e['args']), e['ret'], ' '.join(e['contract'].split())
    look = shown(args, ret)
    if e.get('form'):
        if not FORM.fullmatch(e['form']):
            raise Odd('a form with odd signs')
        taken = ''.join(p[2:] for p in e['form'].split(';') if p.startswith('a='))
        if args[-1:] == ['...'] or not ''.join(w for _, w in registers(args)).startswith(taken):
            raise Odd('a form with other arguments than the types')
        return Contract(e['form'], f'{words}, taken as {e["form"]}', look)
    many = bool(args) and args[-1] == '...'
    args = args[:-1] if many else args
    regs, said = registers(args), parts(words)
    if ret != 'void' and not isinstance(ret, dict):
        width(ret)
    scope = [k for k in said if k in SCOPE]
    if len(scope) != 1 and not (said == ['gone'] and not any(isinstance(t, dict) for t in args)):
        raise Odd('the contract does not say what the function touches')
    scope = scope[0] if scope else ''
    at = [i for i, t in enumerate(args) if isinstance(t, dict)]
    if any(set(args[i]) - {'ptr', 'len', 'count', 'null', 'zero'} for i in at):
        raise Odd('a pointer to something with a shape')
    spans, back = [], []
    if many and scope != 'texts':
        raise Odd('any number of arguments, and nothing says what they are')
    if scope == 'quiet' and any('len' in args[i] or 'count' in args[i] or args[i].get('zero') for i in at):
        raise Odd('a buffer that nobody touches')
    if scope in ('text', 'texts'):
        if not at or any(set(args[i]) != {'ptr', 'zero'} or SIZE.get(args[i]['ptr']) != 1 for i in at):
            raise Odd('a text without its zero')
        spans = [f'r{regs[i][0]}:t{regs[i][0]}:z' for i in at]
    if scope == 'reads':
        if not at:
            raise Odd('no pointer to read from')
        spans = [f'r{regs[i][0]}:{bytes_of(args, regs, args[i])}' + ':n' * bool(args[i].get('null')) for i in at]
    if ('signed' in said) != (scope == 'fills') or 'signed' in said and ('any' in said or 'gone' in said):
        raise Odd('a result and written bytes that do not belong together')
    if scope == 'fills':
        if len(at) != 1 or args[at[0]].get('null') or 'len' not in args[at[0]] or SIZE.get(args[at[0]]['ptr']) != 1 or ret not in ('i32', 'i64'):
            raise Odd('written bytes without one buffer of bytes')
        n, p = bytes_of(args, regs, args[at[0]]), regs[at[0]][0]
        spans, back = [f'w{p}:{n}:fmul.ret.sub.1.min.1.sub.ret.{n}'], [f'ret=signed.{width(ret)}.{n}']
    widths = ''.join(w for _, w in regs)
    if scope == 'texts':
        if len(widths) != len(args):
            raise Odd('a number of text form that is no word')
        return Contract(';'.join([f'a={widths}{{}}', *spans]) + '{};tidy', words, look, (at[-1], len(args)))
    return Contract(';'.join([*([f'a={widths}'] if widths else []), *spans, *back, *(['gone'] if 'gone' in said else ['tidy'])]), words, look)


class Given:
    def __init__(self):
        self.names, self.pointers, self.holds, self.words, self.refused = {}, {}, {}, {}, {}
        self.arena_alloc, self.arena_reset, self.may_bailout, self.shutdown = {}, {}, set(), set()

    def read(self, paths):
        self.__init__()
        for path in paths:
            with open(path) as f:
                rows = json.load(f)
            if not isinstance(rows, dict):
                raise SystemExit(f'{path}: an object with one entry for each name is wanted')
            for name, e in rows.items():
                if name in TABLE or name.startswith(PREFIX):
                    continue
                for e in e if name == '*' and isinstance(e, list) else [e]:
                    self.take(name, e)

    def take(self, name, e):
        if isinstance(e, dict) and name != '*':
            if e.get('arena_alloc'):
                self.arena_alloc[name] = str(e['arena_alloc'])
            if e.get('arena_reset'):
                self.arena_reset[name] = str(e['arena_reset'])
            if e.get('may_bailout'):
                self.may_bailout.add(name)
            if e.get('shutdown'):
                self.shutdown.add(name)
            if 'contract' not in e and 'holds' not in e and any(k in e for k in ('arena_alloc', 'arena_reset', 'may_bailout', 'shutdown')):
                return
        held = isinstance(e, dict) and isinstance(e.get('holds'), dict)
        try:
            c = contract(e['holds'] if held else e)
            if (name == '*' or held) and (c.slots or '...' in (e['holds'] if held else e)['args']):
                raise Odd('a pointer to a function with any number of arguments')
        except Odd as why:
            self.refused[name] = str(why)
            return
        words = c.words.replace(';', ',')
        if held:
            self.holds[name] = f'{POINTER}{name}|{c.form}'
            self.words[name] = f'each word is null or a function {c.shown}: {words}, and only code outside changes it, to such a value'
        elif name == '*':
            name = c.shown.replace(' ', '')
            self.pointers[name] = c
            self.words[name] = words
        else:
            self.names[name] = c
            self.words[name] = f'{c.shown}: {words}'

    def pointer(self, t):
        if not isinstance(t, dict) or set(t) - {'fn', 'ret', 'null'} or not isinstance(t.get('fn'), list):
            return ''
        name = shown(t['fn'], t.get('ret', 'void')).replace(' ', '')
        return f'{POINTER}{name}|{self.pointers[name].form}' if name in self.pointers else ''

    def tell(self, names):
        out = []
        for n in sorted({n.partition(':')[2] for n in names if n.startswith((MARK, POINTER))}):
            if n in self.words:
                out.append(f'{n} says: {self.words[n]}')
        return '; stated in a file and not proved: ' + ', and '.join(out) if out else ''
