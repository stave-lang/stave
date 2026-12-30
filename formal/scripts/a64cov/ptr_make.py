import re

SIZE = {'u8': 1, 'i8': 1, 'bool': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'f32': 4, 'u64': 8, 'i64': 8, 'f64': 8, 'void': 1}


def unit(t):
    p = t['ptr']
    return SIZE[p] if isinstance(p, str) else 8


def kind(p):
    return 2 if p == 'bool' else 1 if p in ('f32', 'f64') else 0


class Maker:
    def __init__(self):
        self.n, self.text = 0, []

    def name(self, stem):
        self.n += 1
        return f'{stem}{self.n}'

    def scalar(self, t):
        return f'pm_scalar({SIZE[t]}, {kind(t)}, {int(t[0] == "i")})'

    def value(self, t, args, me):
        if isinstance(t, str):
            return self.scalar(t)
        if 'fn' in t:
            return self.call(t)
        if t.get('any') or t.get('end_of') is not None:
            return 'pm_any()'
        return f'{self.pointer(t, args, me)}(depth + 1, s)'

    def number(self, i, args):
        t = args[i]
        return f'pm_len(pm_args[{i}], {SIZE[t]}, {int(t[0] == "i")})'

    def count(self, t, args, me):
        if 'cases' in t:
            out = '0'
            for c in reversed(t['cases']):
                out = f'(pm_args[{c["arg"]}] {c["op"]} {c["to"]} ? {c["count"]} : {out})' if 'arg' in c else str(c['count'])
            return out
        if 'count' in t:
            return str(t['count'])
        if 'len' in t:
            return self.number(t['len'], args)
        if 'len_at' in t:
            return f'{t.get("mul", 1)} * (i64)pm_get(s + {t["len_at"]}, {SIZE[t["len_type"]]})'
        if 'size' in t and 'args' in t['size']:
            return f'{t["size"]["mul"]} * ' + ' * '.join(self.number(i, args) for i in t['size']['args']) + f' + {t["size"]["add"]}'
        if 'size' in t:
            return ' + '.join('own' if i == me else f'pm_text(pm_args[{i}])' for i in t['size']['text']) + f' + {t["size"]["add"]}'
        if 'end' in t or 'end_at' in t:
            return 'pm_small()'
        return 'pm_small() + 1' if t.get('zero') else '1'

    def pointer(self, t, args, me):
        name, u, body = self.name('pm_make'), unit(t), []
        nil = '  if (pm_rnd() % 3 == 0) return 0;\n' if t.get('null') else ''
        text = 'size' in t and t.get('zero')
        body.append(f'  i64 own = {"pm_small()" if text else 0}, n = {self.count(t, args, me)};\n  u64 p = pm_lend((u64)n * {u}, {int(bool(t.get("heap")))}, {-1 if me is None else me});\n  (void)own;\n  if (!p) return 0;\n')
        if isinstance(t['ptr'], dict):
            inner = self.value(t['ptr'], args, None)
            last = ' - 1' if t.get('zero') else ''
            body.append(f'  for (i64 i = 0; i < n{last}; i++) pm_put(p + 8 * i, pm_deep(depth) ? {inner} : 0, 8);\n')
            if last:
                body.append('  pm_put(p + 8 * (n - 1), 0, 8);\n')
        else:
            body.append(f'  pm_fill(p, n, {u}, {kind(t["ptr"])}, {int(bool(t.get("zero")) and not text)});\n')
            if text:
                body.append(f'  for (i64 i = 0; i < own; i++) if (!pm_get(p + i * {u}, {u})) pm_put(p + i * {u}, 65, {u});\n  pm_put(p + own * {u}, 0, {u});\n')
        if 'end' in t:
            body.append(f'  pm_args[{t["end"]}] = p + (u64)n * {u};\n')
        if 'end_at' in t:
            body.append(f'  pm_put(s + {t["end_at"]}, p + (u64)n * {u}, 8);\n')
        lens, held = {}, set()
        for f in t.get('fields', []):
            held |= {f['at'], f['at'] + 4}
            if 'end_at' in f:
                held |= {f['end_at'], f['end_at'] + 4}
            if 'len_at' in f:
                lens[f['len_at']] = SIZE[f['len_type']]
        for at in t.get('link', []):
            held |= {at, at + 4}
        if t.get('fields') or t.get('link'):
            body.append('  s = p;\n')
        for at, w in lens.items():
            held |= {at, at + w - 4}
            body.append(f'  pm_put(p + {at}, pm_small(), {w});\n')
        if lens:
            at, w = next(iter(lens.items()))
            for o in range(0, u * t['count'], 4):
                if o not in held and o + 4 <= u * t['count']:
                    body.append(f'  if (pm_rnd() % 4) pm_put(p + {o}, pm_get(p + {at}, 4) + pm_rnd() % 3 - 1, 4);\n')
                    if w == 8 or any(f.get('len_type') == 'u64' for f in t['fields']):
                        body.append(f'  if ({o} % 8 == 4) pm_put(p + {o}, 0, 4);\n')
        for f in t.get('fields', []):
            body.append(f'  pm_put(p + {f["at"]}, {self.value(f, args, None)}, 8);\n')
        for at in t.get('link', []):
            body.append(f'  pm_put(p + {at}, pm_more() ? {name}_(depth, s) : 0, 8);\n')
        if t.get('link'):
            self.text.append(f'static u64 {name}_(int depth, u64 s);\n')
            self.text.append(f'static u64 {name}(int depth, u64 s) {{\n{nil}  return {name}_(depth, s);\n}}\n')
            self.text.append(f'static u64 {name}_(int depth, u64 s) {{\n' + ''.join(body) + '  return p;\n}\n')
        else:
            self.text.append(f'static u64 {name}(int depth, u64 s) {{\n{nil}' + ''.join(body) + '  return p;\n}\n')
        return name

    def call(self, t):
        name, body, args = self.name('pm_call'), '', t['fn']
        for i, x in enumerate(args):
            if isinstance(x, dict) and 'ctx' not in x:
                n = str(x['count']) if 'count' in x else f'(a{x["len"]} & {hex(2 ** (8 * SIZE[args[x["len"]]]) - 1)})'
                body += f'  pm_touch(a{i}, (u64){n} * {unit(x)}, {int(bool(x.get("out")))});\n'
        ret = '' if t['ret'] == 'void' else f'  return {self.scalar(t["ret"])};\n'
        self.text.append(f'static {"void" if t["ret"] == "void" else "u64"} {name}(' + ', '.join(f'u64 a{i}' for i in range(len(args))) + f') {{\n{body}{ret}}}\n')
        got = f'(u64){name}'
        return f'(pm_rnd() % 3 ? {got} : 0)' if t.get('null') else got

    def function(self, f):
        args, name = f['args'], self.name('pm_inputs')
        lens = set()

        def look(t):
            if isinstance(t, dict):
                if 'len' in t:
                    lens.add(t['len'])
                lens.update(t.get('size', {}).get('args', []))
                for x in [t.get('ptr'), *t.get('fields', [])]:
                    look(x)
        for t in args:
            look(t)
        two = {i for t in args if isinstance(t, dict) for i in t.get('size', {}).get('args', []) if len(t['size']['args']) > 1}
        body = '  int depth = 0;\n  u64 s = 0;\n  (void)depth;\n  (void)s;\n'
        for i, t in enumerate(args):
            if isinstance(t, str):
                body += f'  pm_args[{i}] = ' + (f'pm_rnd() % 9' if i in two else f'pm_count({SIZE[t]}, {int(t[0] == "i")})' if i in lens else self.scalar(t)) + ';\n'
        whole = [i for i, t in enumerate(args) if isinstance(t, str) and t[0] in 'iu']
        for i in whole:
            for j in whole:
                if i not in lens and i != j and (i > j or j in lens):
                    body += f'  if (pm_rnd() % {2 * len(whole)} == 0) pm_args[{i}] = pm_mask(pm_near(pm_args[{j}]), {SIZE[args[i]]});\n'
        order = [i for i, t in enumerate(args) if isinstance(t, dict) and 'end_of' not in t]
        order.sort(key=lambda i: 'text' in args[i].get('size', {}))
        for i in order:
            body += f'  pm_args[{i}] = {self.value(args[i], args, i)};\n'
        for i in order:
            for k in args[i].get('overlap', []):
                if k < i:
                    body += f'  if (pm_rnd() % 2) pm_args[{i}] = pm_args[{k}];\n'
        self.text.append(f'static void {name}(void) {{\n{body}}}\n')
        return name


class Needs(Maker):
    def value(self, t, args, me):
        raise TypeError

    def scan(self, t, args, me):
        u = unit(t)
        if 'end' in t:
            return f'pm_gap(pm_args[{t["end"]}], p, {u})'
        if 'end_at' in t:
            return f'pm_gap(pm_get(s + {t["end_at"]}, 8), p, {u})'
        if t.get('zero') and 'size' not in t:
            return f'pm_until(p, {u})'
        if t.get('zero'):
            return self.count(t, args, me).replace('own', 'pm_text(p)')
        return self.count(t, args, me)

    def check(self, t, args, me):
        name = self.name('pm_need')
        if 'fn' in t:
            self.text.append(f'static void {name}(u64 p, u64 s, int arg) {{ (void)s; if (!p && {int(not t.get("null"))}) pm_broken(arg, 1); }}\n')
            return name
        if t.get('any') or 'end_of' in t:
            self.text.append(f'static void {name}(u64 p, u64 s, int arg) {{ (void)p; (void)s; (void)arg; }}\n')
            return name
        u = unit(t)
        body = f'  if (!p) {{\n    if ({int(not t.get("null"))}) pm_broken(arg, 1);\n    return;\n  }}\n'
        if t.get('zero'):
            body += f'  if (pm_until(p, {u}) < 0) {{\n    pm_broken(arg, 2);\n    return;\n  }}\n'
        body += f'  i64 n = {self.scan(t, args, me)};\n  if (n < 0) {{\n    pm_broken(arg, 3);\n    return;\n  }}\n  if (!n) return;\n  if (!pm_holds(p, (u64)n * {u}, {int(bool(t.get("heap")))})) {{\n    pm_broken(arg, 0);\n    return;\n  }}\n'
        if not t.get('out'):
            if isinstance(t['ptr'], dict):
                inner = self.check(t['ptr'], args, None)
                body += f'  for (i64 i = 0; i < n && i < 64; i++) if (pm_get(p + 8 * i, 8) || {int(not t.get("zero"))}) {inner}(pm_get(p + 8 * i, 8), s, arg);\n'
            for f in t.get('fields', []):
                body += f'  {self.check(f, args, None)}(pm_get(p + {f["at"]}, 8), p, arg);\n'
            for at in t.get('link', []):
                body += f'  if (pm_get(p + {at}, 8) && pm_more()) {name}(pm_get(p + {at}, 8), s, arg);\n'
        self.text.append(f'static void {name}(u64 p, u64 s, int arg) {{\n{body}}}\n')
        return name

    def function(self, f):
        args, name, body = f['args'], self.name('pm_entry'), ''
        if len(args) > 8:
            return '0'
        flat = 0
        for i, t in enumerate(args):
            if isinstance(t, str) and t[0] == 'f':
                flat = 1
                continue
            body += f'  pm_args[{i}] = ' + (f'pm_mask(x[{i}], {SIZE[t]})' if isinstance(t, str) else f'x[{i}]') + ';\n'
        if flat:
            return '0'
        body += '  pm_budget = 40;\n'
        for i, t in enumerate(args):
            if isinstance(t, dict):
                body += f'  {self.check(t, args, i)}(x[{i}], 0, {i});\n'
        self.text.append(f'static void {name}(u64 *x) {{\n{body}}}\n')
        return name


def words(text):
    out = {int(x, 0) & 2 ** 64 - 1 for x in re.findall(r'(?<![\w.])(0x[0-9a-fA-F]+|\d+)', text.split('typedef double f64;')[-1])}
    return sorted(out | {ord(x) for x in re.findall(r"'(.)'", text)})[:60] or [0]


def ctype(t):
    return t if isinstance(t, str) else 'u64'
