import importlib.util, json, os, struct
from collections import namedtuple

HERE = os.path.dirname(os.path.abspath(__file__))
LOCAL, WEAK = 0, 2
FUNC, SECTION = 2, 3
CALL26 = 283

Def = namedtuple('Def', 'path name section value size bind')


class Refused(Exception):
    pass


def lifter():
    spec = importlib.util.spec_from_file_location('a64run_lift', os.path.join(HERE, '..', 'A64Run', 'lift.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


LIFT = lifter()
KIND = LIFT.KIND


def place(d):
    return d.path, d.section, d.value


def said(d):
    return f'{os.path.basename(d.path)} at section {d.section} +{d.value:#x}'


class Object:
    def __init__(self, path):
        self.path = path
        self.elf = o = LIFT.Obj(path)
        self.bind = []
        for s in o.sec:
            if s[1] == 2 or (s[1] == 11 and not any(t[1] == 2 for t in o.sec)):
                self.bind += [o.b[at + 4] >> 4 for at in range(s[4], s[4] + s[5], 24)]
        self.defs, self.at = [], {}
        for (name, kind, section, value, size), bind in zip(o.syms, self.bind):
            if kind == FUNC and 0 < section < 0xff00:
                d = Def(path, name, section, value, size, bind)
                self.defs.append(d)
                self.at.setdefault((section, value), []).append(d)

    def local_at(self, section, value):
        ds = self.at.get((section, value), [])
        return max(ds, key=lambda d: d.bind != LOCAL) if ds else None


class Types:
    def __init__(self, path):
        self.rows, self.given = {}, {}
        if path:
            with open(path) as f:
                d = json.load(f)
            for x in d['functions'] if isinstance(d, dict) else d:
                self.rows.setdefault(x['name'], []).append((x.get('object'), tuple(x['args']), x['ret']))

    def give(self, d, args, ret):
        self.given[place(d)] = (tuple(args), ret)

    def of(self, d, same):
        if place(d) in self.given:
            args, ret = self.given[place(d)]
        else:
            rows = self.rows.get(d.name, [])
            exact = [r for r in rows if r[0] == os.path.basename(d.path)]
            found = {r[1:] for r in exact or rows}
            if not found:
                raise Refused(f'{d.name}: no signature')
            if len(found) > 1 or len([x for x in same if x.path == d.path]) > 1 or (len(same) > 1 and not exact):
                raise Refused(f'{d.name}: the list of types does not say which function of this name it means')
            args, ret = found.pop()
        bad = sorted({t for t in (*args, ret) if t not in KIND})
        if bad:
            raise Refused(f'{d.name}: the signature has a type that is not lifted: {", ".join(bad)}')
        return args, ret


class Program:
    def __init__(self, paths, types):
        self.types, self.objects, self.named = types, {}, {}
        for p in paths:
            p = os.path.realpath(p)
            if p not in self.objects:
                self.objects[p] = o = Object(p)
                for d in o.defs:
                    self.named.setdefault(d.name, {})[place(d)] = d

    def one(self, name, ds):
        if len({place(d) for d in ds}) > 1:
            raise Refused(f'{name}: more than one function of this name, {" and ".join(sorted(said(d) for d in ds))}')
        return ds[0]

    def linked(self, name):
        ds = [d for d in self.named.get(name, {}).values() if d.bind != LOCAL]
        if not ds:
            raise Refused(f'{name}: no such function in the given objects')
        return self.one(name, [d for d in ds if d.bind != WEAK] or ds)

    def pick(self, name, path):
        ds = list(self.named.get(name, {}).values())
        near = [d for d in ds if d.path == os.path.realpath(path)]
        if not ds:
            raise Refused(f'{name}: no such function in the given objects')
        return self.one(name, near or ds)

    def slots(self, d):
        o = self.objects[d.path]
        code = o.elf.data(d.section, d.value, d.size)
        rel = o.elf.relocs.get(d.section, {})
        out, calls = [], []
        known, vals = LIFT.constants(o.elf, code, d.value, rel)
        for i in range(0, d.size, 4):
            w, = struct.unpack_from('<I', code, i)
            if i in known:
                out.append(known[i])
                continue
            r = rel.get(d.value + i)
            target = None
            if r is not None:
                kind, sym, add = r
                name, what, section, value, _ = o.elf.syms[sym]
                if kind != CALL26:
                    out.append(LIFT.odd(kind, name or (o.elf.at.get((section, value + add)) or f'section_{section}+{value + add:#x}')))
                    continue
                if o.bind[sym] == LOCAL:
                    target = o.local_at(section, value + add)
                elif add == 0:
                    target = self.linked(name)
            elif w >> 26 == 0b100101:
                target = o.local_at(d.section, d.value + i + 4 * LIFT.sext(w & 0x3ffffff, 26))
            else:
                out.append(f'{w:x}')
                continue
            if target is None:
                out.append('!call')
                continue
            if target not in calls:
                calls.append(target)
            out.append(f'@{calls.index(target)}')
        return out + vals, calls

    def closure(self, d, order):
        order = dict(order)
        self.add(d, order, [])
        return order

    def add(self, d, order, above):
        old = order.get(d.name)
        if old is not None:
            self.one(d.name, [old[0], d])
            return
        if place(d) in above:
            raise Refused(f'{d.name}: recursive calls are not supported')
        args, ret = self.types.of(d, list(self.named[d.name].values()))
        types = [KIND[t] for t in args], KIND[ret]
        words, calls = self.slots(d)
        for c in calls:
            self.add(c, order, [*above, place(d)])
        order[d.name] = (d, types, words, [c.name for c in calls], (args, ret))


def request(order):
    return [' '.join(['fn', n, ret, str(len(args)), *args, str(len(calls)), *calls, *words])
            for n, (_, (args, ret), words, calls, _) in order.items()]
