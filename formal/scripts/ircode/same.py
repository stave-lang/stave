#!/usr/bin/env python3
import re
import sys

OPS = {
    "add.wrap": ".total .addWrap", "mul.wrap": ".total .mulWrap", "mul.wide": ".total .mulWide", "lt": ".total .lt", "ge": ".total .ge",
    "eq": ".total .eq", "ne": ".total .ne", "not": ".total .not", "and": ".total .and", "or": ".total .or", "shl.wrap": ".total .shlWrap", "add": ".arith .add", "sub": ".arith .sub",
    "shl": ".arith .shl", "shr": ".arith .shr", "cast": ".cast .exact", "cast.wrap": ".cast .wrap", "get": ".get", "make": ".make",
    "enum.tag": ".enumTag", "load": ".load", "store": ".store", "addr.elem": ".addrElem", "check.bounds": ".checkBounds",
    "thread_block": ".threadBlock", "intrinsic.thread_block": ".threadBlock",
}
KINDS = ("bool", "str", "ref", "ptr", "tuple", "slice", "array", "adt")


def need(ok, *what):
    if not ok:
        sys.exit("other: " + " | ".join(map(str, what)))


def parts(s):
    out, deep, now = [], 0, ""
    for c in s:
        deep += (c in "([{") - (c in ")]}")
        if c == "," and deep == 0:
            out.append(now.strip())
            now = ""
        else:
            now += c
    return out + [now.strip()] if now.strip() else out


class Same:
    def __init__(self, text, lean):
        self.text, self.count = text, 0
        self.types = dict(m.groups() for m in (re.match(r"type (t\d+) (.*)", x) for x in text) if m)
        self.strs = dict(m.groups() for m in (re.match(r'str (s\d+) "(.*)"$', x) for x in text) if m)
        self.keys = [k.strip() for k in re.search(r"keys := #\[\n(.*?)\]\n", lean, re.S)[1].split(",\n")]
        self.words = re.findall(r'    ascii "(.*?)"', lean)
        self.there, self.back = {}, {}
        self.at, self.paths = {}, {}
        for k, x in enumerate(text):
            m = re.match(r"fn @([\d.a-z]+) ([\w.]+)(?:<([^>]*)>)?\((.*?)\)(?: -> (t\d+))?( known)? site \d+ \{$", x)
            if m:
                path = m[2] + self.instance([self.types.get(t, t) for t in m[3].split(",")] if m[3] else [])
                self.at.setdefault(path, []).append((k, m))
                self.paths[m[1]] = path
        self.fns = {}
        for part in re.split(r"\n(?=def wcheck\.)", lean):
            m = re.match(r'def wcheck\.\S+ : Fn :=\n  (?:fn|made) (\d+) "([^"]+)"(?: \[(\..*?)\])? \[(.*?)\] (none|\(some \d+\)) (\w+) (\d+) #\[\n(.*)\]\n', part, re.S)
            if m:
                path = m[2] + self.instance([self.argument(x) for x in m[3].split(", ")] if m[3] else [])
                self.fns[int(m[1])] = (path, m[4].split(", ") if m[4] else [], None if m[5] == "none" else m[5][6:-1], m[6] == "true", m[8])

    def instance(self, args):
        return "<" + ", ".join(args) + ">" if args else ""

    def argument(self, x):
        kind, n = x.split()
        if kind == ".num":
            return n
        m = re.fullmatch(r"\.int (true|false) \.(?:w(\d+)|size)", self.keys[int(n)])
        need(m, "type argument", x)
        return f"int {'s' if m[1] == 'true' else 'u'} {m[2] or 'size'}"

    def ty(self, a, b):
        b = int(b)
        need(self.there.setdefault(a, b) == b and self.back.setdefault(b, a) == a, "type", a, b)
        x, y = self.types[a].split(), self.keys[b]
        if x[0] == "int":
            need(y == f".int {'true' if x[1] == 's' else 'false'} .{'size' if x[2] == 'size' else 'w' + x[2]}", "type", x, y)
        else:
            need(x[0] in KINDS and y.split()[0] == "." + x[0], "type", x, y)
            need(x[0] not in ("ref", "ptr") or ("mut" in x) == (y.split()[1] == "true"), "type", x, y)

    def opnd(self, a, b, where):
        if a.startswith("%"):
            ok = b == ".val " + a[1:]
        elif re.fullmatch(r"-?\d+", a):
            m = re.match(r"\.int \(?(-?\d+)\)?", b)
            ok = bool(m) and int(m[1]) == int(a)
        else:
            ok = a in self.strs and b.startswith(".str ") and self.words[int(b[5:])] == self.strs[a]
        need(ok, "operand", a, b, where)

    def opnds(self, a, b, where):
        need(len(a) == len(b), "number of operands", where, a, b)
        for x, y in zip(a, b):
            self.opnd(x, y, where)

    def inst(self, a, b):
        x = re.match(r"(?:%(\d+) = )?(\S+)(?: (t\d+|\(\)))?(.*?)(?: !(\d+))?$", a)
        y = re.match(r"⟨(none|some \d+), (.*?), (none|some \d+), \[(.*?)\], \[(.*?)\], (none|some \d+)⟩", b)
        need(y, "line", a, b)
        need(y[1] == ("none" if x[1] is None else "some " + x[1]), "result", a, b)
        need((x[5] is None) == (y[6] == "none"), "place", a, b)
        if x[3] in (None, "()"):
            need(y[3] == "none", "result type", a, b)
        else:
            self.ty(x[3], y[3][5:])
        rest, args, op = x[4].split(), parts(y[4]), x[2]
        if op == "call":
            path = self.fns[int(re.match(r"\.call (\d+)", y[2])[1])][0]
            need(self.paths[rest.pop(0)[1:]] == path, "callee", a, b)
            if path.startswith("runtime.errtrace."):
                return
        elif op == "addr.field":
            need(y[2] == ".addrField " + rest.pop(1), "field", a, b)
        elif op == "enum.make":
            need(y[2] == ".enumMake " + rest.pop(0), "variant", a, b)
        elif op == "enum.get":
            need(y[2] == f".enumGet {rest[1]} {rest[2]}", "variant", a, b)
            rest = rest[:1]
        else:
            need(OPS.get(op) == y[2], "operation", a, b)
        self.opnds(rest, args, a)

    def target(self, a, b):
        x, y = re.match(r"b(\d+)\((.*)\)$", a), re.match(r"⟨(\d+), \[(.*)\]⟩$", b)
        need(x and y and x[1] == y[1], "target", a, b)
        self.opnds(parts(x[2]), parts(y[2]), a)

    def term(self, a, b):
        if a.startswith("cbr "):
            x = re.match(r"cbr (\S+) (b\d+\(.*?\)) (b\d+\(.*?\))$", a)
            y = re.match(r"\.cbr \((.*?)\) (⟨.*?\]⟩) (⟨.*?\]⟩)$", b)
            need(y, "end", a, b)
            self.opnd(x[1], y[1], a)
            self.target(x[2], y[2])
            self.target(x[3], y[3])
        elif a.startswith("br "):
            need(b.startswith(".br "), "end", a, b)
            self.target(a[3:], b[4:])
        elif a.startswith("ret "):
            y = re.match(r"\.ret \(some \((.*)\)\)$", b)
            need(y, "end", a, b)
            self.opnd(a[4:], y[1], a)
        else:
            need(b == {"ret": ".ret none", "unreachable": ".unreachable"}.get(a), "end", a, b)

    def fn(self, path, params, ret, known, body):
        here = [x for x in self.at.get(path, []) if "u" not in x[1][1]]
        need(len(here) == 1, "functions of this name", path, len(here))
        k, m = here[0]
        kinds = m[4].split(", ") if m[4] else []
        need(len(kinds) == len(params) and (m[5] is None) == (ret is None) and bool(m[6]) == known, "header", path)
        for a, b in list(zip(kinds, params)) + ([(m[5], ret)] if ret else []):
            self.ty(a, b)
        blocks = []
        for x in self.text[k + 1: self.text.index("}", k)]:
            if x.startswith(" "):
                blocks[-1][1].append(x.strip())
            else:
                blocks.append((x, []))
        bodies = [x for x in re.split(r"\n    (?=⟨)", body.lstrip(" ").rstrip()) if x]
        need(len(blocks) == len(bodies), "number of blocks", path)
        for (head, lines), b in zip(blocks, bodies):
            names = re.findall(r"%(\d+): (t\d+)", head)
            others = re.findall(r"\((\d+), (\d+)\)", re.match(r"⟨\[(.*?)\], #\[", b)[1])
            need([x[0] for x in names] == [x[0] for x in others], "block parameters", path, head)
            for (_, t), (_, u) in zip(names, others):
                self.ty(t, u)
            insts = [x for x in (y.strip() for y in b.split("\n")) if x.startswith(("⟨some", "⟨none"))]
            need(len(insts) == len(lines) - 1, "number of instructions", path, head)
            for x, y in zip(lines, insts):
                self.inst(x, y)
            self.term(lines[-1], re.search(r"\], (\.(?:br|cbr|ret|unreachable).*)⟩$", b.rstrip(","), re.S)[1])
            self.count += len(lines)


def main():
    with open(sys.argv[1], encoding="utf-8") as f:
        text = f.read().split("\n")
    with open(sys.argv[2], encoding="utf-8") as f:
        same = Same(text, f.read())
    need(same.fns, "no function in the tracked file")
    for x in same.fns.values():
        same.fn(*x)
    print(f"same: {len(same.fns)} functions, {same.count} instructions and jumps, {len(same.there)} types")


if __name__ == "__main__":
    main()
