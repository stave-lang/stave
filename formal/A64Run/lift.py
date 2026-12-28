#!/usr/bin/env python3
import argparse, json, os, re, signal, struct, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
KIND = {'u8': 'w', 'u16': 'w', 'u32': 'w', 'u64': 'x', 'i8': 'w', 'i16': 'w', 'i32': 'w', 'i64': 'x', 'f64': 'd'}

ADRP, ADD_LO12, LDST64_LO12 = (275, 276), 277, 286
DATA = (*ADRP, ADD_LO12, 278, 284, 285, LDST64_LO12, 299)
LOCAL, GLOBAL = 0, 1


class Obj:
    def __init__(self, path):
        self.path = path
        with open(path, 'rb') as f:
            self.b = b = f.read()
        if b[:6] != b'\x7fELF\x02\x01' or struct.unpack_from('<H', b, 18)[0] != 183:
            raise SystemExit(f'{path}: not a little-endian AArch64 ELF file')
        self.kind = struct.unpack_from('<H', b, 16)[0]
        shoff, = struct.unpack_from('<Q', b, 40)
        shentsize, shnum, _ = struct.unpack_from('<HHH', b, 58)
        self.sec = [struct.unpack_from('<IIQQQQIIQQ', b, shoff + i * shentsize) for i in range(shnum)]
        self.syms, self.binds, self.relocs = [], [], {}
        for s in self.sec:
            if s[1] == 2 or (s[1] == 11 and not any(t[1] == 2 for t in self.sec)):
                strtab = self.sec[s[6]]
                for o in range(s[4], s[4] + s[5], 24):
                    name, info, _, shndx, value, size = struct.unpack_from('<IBBHQQ', b, o)
                    e = b.index(b'\0', strtab[4] + name)
                    self.syms.append((b[strtab[4] + name:e].decode(), info & 15, shndx, value, size))
                    self.binds.append(info >> 4)
        if self.kind == 1:
            for s in self.sec:
                if s[1] == 9 and self.sec[s[7]][2] & 2:
                    raise SystemExit(f'{path}: relocations without addends (SHT_REL) are not read')
                if s[1] == 4:
                    for o in range(s[4], s[4] + s[5], 24):
                        off, info, add = struct.unpack_from('<QQq', b, o)
                        self.relocs.setdefault(s[7], {})[off] = (info & 0xffffffff, info >> 32, add)
        self.funcs, self.twice = {}, set()
        for n, t, x, v, z in self.syms:
            if t == 2 and x != 0:
                if self.funcs.setdefault(n, (x, v, z)) != (x, v, z):
                    self.twice.add(n)
        self.at = {(x, v): n for n, (x, v, z) in self.funcs.items()}

    def section(self, shndx):
        names = self.sec[struct.unpack_from('<H', self.b, 62)[0]][4]
        at = names + self.sec[shndx][0]
        return self.b[at:self.b.index(b'\0', at)].decode()

    def data(self, shndx, value, size):
        s = self.sec[shndx]
        off = s[4] + value - (s[3] if self.kind != 1 else 0)
        return self.b[off:off + size]


def sext(v, bits):
    return v - (1 << bits) if v >> (bits - 1) & 1 else v


def odd(kind, name):
    name = re.sub(r'\s|:', '_', name)
    if kind in (279, 280, 282):
        return f'!tail:{name}'
    if 257 <= kind <= 278 or kind in (284, 285, 286, 299) or 309 <= kind <= 313:
        return f'!data:{name}'
    return f'!reloc{kind}'


def datum(obj, sym, add, bad):
    name, _, section, value, _ = obj.syms[sym]
    at = value + add
    plain = 0 < section < 0xff00
    said = re.sub(r'\s|:', '_', (name or obj.section(section) if plain else name) + (f'+{add:#x}' if add else ''))
    if not plain or obj.binds[sym] not in (LOCAL, GLOBAL):
        return None, f'!other:{said}'
    kind, flags, size, align = (obj.sec[section][i] for i in (1, 2, 5, 8))
    if flags & 1:
        return None, f'!write:{said}'
    if any(at - 8 < off < at + 8 for off in obj.relocs.get(section, {})):
        return None, f'!moved:{said}'
    if bad or kind != 1 or not flags & 2 or at % 8 or align % 8 or not 0 <= at <= size - 8:
        return None, f'!{bad or "wide"}:{said}'
    return (section, at), struct.unpack('<Q', obj.data(section, at, 8))[0]


def constants(obj, code, start, rel):
    used = {}
    for i in range(0, len(code), 4):
        kind, sym, add = rel.get(start + i, (0, 0, 0))
        if kind in DATA:
            _, _, section, value, _ = obj.syms[sym]
            used.setdefault((section, value + add) if 0 < section < 0xff00 else (sym, add, section), []).append((i, kind, sym, add, *struct.unpack_from('<I', code, i)))
    out, vals = {}, []
    for uses in used.values():
        bad = 'table' if any(u[1] == ADD_LO12 for u in uses) else 'wide' if any(
            u[1] not in ADRP and (u[1] != LDST64_LO12 or u[4] & 0xffc00000 != 0xfd400000) for u in uses) else None
        read = [datum(obj, sym, add, bad) for _, _, sym, add, _ in uses]
        reason = next((val for key, val in read if key is None), None)
        for i, kind, _, _, w in uses:
            k = len(vals)
            out[i] = reason or (f'%page:{w & 31}:{k}' if kind in ADRP else f'%ldrd:{w & 31}:{w >> 5 & 31}:{k}')
        if reason is None:
            vals.append(f'={read[0][1]:x}')
    return out, vals


def slots(obj, name):
    shndx, value, size = obj.funcs[name]
    code = obj.data(shndx, value, size)
    rel = obj.relocs.get(shndx, {})
    out, calls = [], []
    known, vals = constants(obj, code, value, rel)
    for i in range(0, size, 4):
        w, = struct.unpack_from('<I', code, i)
        r = rel.get(value + i)
        target = None
        if i in known:
            out.append(known[i])
            continue
        if r is not None:
            kind, sym, add = r
            to, _, section, at, _ = obj.syms[sym]
            if kind == 283:
                target = to if to and add == 0 else obj.at.get((section, at + add))
                if target is None:
                    out.append('!call')
                    continue
            else:
                out.append(odd(kind, to or obj.at.get((section, at + add)) or f'section_{section}+{at + add:#x}'))
                continue
        elif w >> 26 == 0b100101:
            target = obj.at.get((shndx, value + i + 4 * sext(w & 0x3ffffff, 26)))
            if target is None:
                out.append('!call')
                continue
        if target is None:
            out.append(f'{w:x}')
        else:
            if target not in calls:
                calls.append(target)
            out.append(f'@{calls.index(target)}')
    return out + vals, calls


class Program:
    def __init__(self, objects, sigs):
        self.sigs, self.where, self.objs, self.origin = sigs, {}, {}, {}
        for p in objects:
            o = self.objs[p] = Obj(p)
            for n in o.funcs:
                self.where.setdefault(n, []).append(p)

    def find(self, name, near=None):
        ps = self.where.get(name, [])
        return near if near in ps else (ps[0] if ps else None)

    def closure(self, name, near=None, order=None, state=None):
        order = {} if order is None else order
        state = {} if state is None else state
        p = self.find(name, near)
        if p is not None and (name in self.objs[p].twice or self.origin.setdefault(name, p) != p):
            raise SystemExit(f'{name}: more than one function of this name; formal/A64Stave/chain.py tells them apart by object')
        if name in order:
            return order
        if state.get(name):
            raise SystemExit(f'{name}: recursive calls are not supported')
        state[name] = True
        if p is None:
            raise SystemExit(f'{name}: no such function in the given objects')
        if name not in self.sigs:
            raise SystemExit(f'{name}: no signature')
        s, calls = slots(self.objs[p], name)
        for c in calls:
            self.closure(c, p, order, state)
        order[name] = (s, calls)
        return order


def load_sigs(path):
    with open(path) as f:
        d = json.load(f)
    fs = d['functions'] if isinstance(d, dict) else d
    out = {}
    for f in fs:
        if all(a in KIND for a in f['args']) and f['ret'] in KIND:
            out[f['name']] = ([KIND[a] for a in f['args']], KIND[f['ret']])
    return out


def request(order, sigs):
    lines = []
    for n, (s, calls) in order.items():
        args, ret = sigs[n]
        lines.append(' '.join(['fn', n, ret, str(len(args)), *args, str(len(calls)), *calls, *s]))
    return lines


def run_lifter(lines, out):
    exe = os.path.join(HERE, '..', '.lake', 'build', 'bin', 'a64lift')
    r = subprocess.run([exe, out], input='\n'.join(lines) + '\n', capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(r.stderr or 'a64lift failed')
    return r.stdout


def check(path, symbol, limit):
    with open(path) as f:
        src = f.read() + f'\n#print axioms {symbol}.correct\n'
    root = os.path.join(HERE, '..')
    p = subprocess.Popen(['lake', 'env', 'lean', '--stdin'], cwd=root, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, start_new_session=True)
    try:
        out, _ = p.communicate(src, timeout=limit)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.wait()
        print(f'not checked: no answer in {limit:g} s')
        return 1
    m = re.search(r'depends on axioms: \[([^\]]*)\]', out)
    known = {'propext', 'Classical.choice', 'Quot.sound'}
    ok = p.returncode == 0 and m and set(m.group(1).replace(',', ' ').split()) <= known
    print(out.strip()[:2000] if not ok else f'checked: {symbol}.correct, axioms {m.group(1)}')
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser(description='lift a function of an AArch64 object file to a Lean definition with a theorem')
    ap.add_argument('object')
    ap.add_argument('symbol')
    ap.add_argument('--sigs', help='functions.json with argument and result types')
    ap.add_argument('--args', help='argument types, for example u32,u64')
    ap.add_argument('--ret', help='result type')
    ap.add_argument('--with', dest='more', action='append', default=[], help='more object files for callees')
    ap.add_argument('--out', default='.')
    ap.add_argument('--check', type=float, metavar='SECONDS', help='let Lean check the file, with this time limit')
    a = ap.parse_args()
    sigs = load_sigs(a.sigs) if a.sigs else {}
    if a.ret:
        sigs[a.symbol] = ([KIND[t] for t in (a.args or '').split(',') if t], KIND[a.ret])
    pr = Program([a.object, *a.more], sigs)
    order = pr.closure(a.symbol, a.object)
    names = ','.join(order)
    path = os.path.join(a.out, a.symbol + '.lean')
    if os.path.exists(path):
        os.remove(path)
    sys.stdout.write(run_lifter(request(order, sigs) + [f'write {a.symbol}.lean {names}'], a.out))
    if not os.path.exists(path):
        raise SystemExit(1)
    print(path)
    if a.check:
        raise SystemExit(check(path, a.symbol, a.check))


if __name__ == '__main__':
    main()
