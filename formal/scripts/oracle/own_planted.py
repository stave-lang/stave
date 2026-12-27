import argparse
import hashlib
import re
import sys
import tempfile
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from own import Compiler, difference, execute, plan

KINDS = [
    "drop left out", "drop twice", "drop early", "drop before the last use", "two drops swapped", "part of the glue forgotten",
    "write behind a reference without the drop", "drop flag not read", "comparison off by one",
    "arms swapped", "store left out", "wrong returned value", "wrong length of a sub-slice",
]
NEXT = {"lt": "le", "le": "lt", "gt": "ge", "ge": "gt"}
CALL = re.compile(r"  call \(\) (@\S+) (%\d+)(?: !\d+)?$")
SOME = re.compile(r"  (?:%\d+ = )?call \S+ (@\S+)")
STORE = re.compile(r"  store \(\) (\S+) (\S+)(?: !\d+)?$")
MADE = re.compile(r"  (%\d+) = (\S+)(?: (.*?))?(?: !\d+)?$")
CBR = re.compile(r"  cbr (\S+) (\S+\(.*?\)) (\S+\(.*?\))$")
HEAD = re.compile(r"fn (@\S+) (\S+?)(?:<(.*?)>)?\((.*?)\)(?: -> (\S+))?.* \{$")
TRAP = "  check.bounds () 1 1"
TELLS = {"comparison off by one": "never equal", "drop flag not read": "always set"}


class Fn:
    def __init__(self, start, end, head, lines):
        self.start, self.end = start, end
        self.id, self.path, self.args, params, self.ret = head.groups()
        self.params = [p for p in params.split(", ") if p]
        self.body = range(start + 1, end)
        self.made = {}
        for k in self.body:
            m = MADE.match(lines[k])
            if m:
                self.made[m[1]] = (m[2], (m[3] or "").split())

    def root(self, v):
        while v in self.made and self.made[v][0].startswith(("addr.", "cast")):
            v = self.made[v][1][1]
        return v

    def behind(self, v):
        return self.made.get(self.root(v), ("param",))[0] != "slot"

    def place(self, v):
        op = self.made.get(v)
        if op is None or not op[0].startswith(("addr.", "cast")):
            return v
        return (op[0], self.place(op[1][1]), *op[1][2:])


class Module:
    def __init__(self, text):
        self.lines = text.splitlines()
        self.types, self.decls, self.fns, start = {}, {}, [], None
        for k, line in enumerate(self.lines):
            word = line.split(" ", 1)[0]
            if word == "type":
                _, t, key = line.split(" ", 2)
                self.types[t] = key.split()
            elif word == "decl":
                _, d, _, path = line.split(" ", 3)
                self.decls[d] = path
            elif word == "fn":
                head, start = HEAD.match(line), k
            elif line == "}" and head:
                self.fns.append(Fn(start, k, head, self.lines))
                head = None
        self.user = {t for t in self.types if self.mine(t)}
        self.glue = {f.id for f in self.fns if f.path == "drop_glue" and f.args in self.user}
        self.impls = {f.id for f in self.fns if re.fullmatch(r"main\.\w+\.drop", f.path)}
        self.drops = self.glue | self.impls
        self.source = [f for f in self.fns if f.path.startswith("main.") and f.id not in self.impls]
        self.loud = {f.id for f in self.fns if f.path in ("std.io.print", "std.io.println")}
        calls = {f.id: {m[1] for m in (SOME.match(self.lines[k]) for k in f.body) if m}
                 for f in self.fns if f.path.startswith("main.") or f.id in self.glue}
        while more := {i for i, called in calls.items() if i not in self.loud and called & self.loud}:
            self.loud |= more

    def mine(self, t):
        key = self.types[t]
        if key[0] == "adt" and self.decls[key[1]].startswith("main."):
            return True
        inner = key[1:2] if key[0] == "array" else key[2:] if key[0] == "adt" else []
        return any(x in self.types and self.mine(x) for x in inner)

    def scalar(self, t):
        return self.types.get(t, [""])[0]

    def flag(self, f, v):
        made = f.made.get(v)
        return made is not None and made[0] == "slot" and self.scalar(self.types[made[1][0]][-1]) == "bool"

    def drop(self, k):
        m = CALL.match(self.lines[k])
        return m if m and m[1] in self.drops else None

    def shown(self, k):
        m = SOME.match(self.lines[k])
        return m is not None and m[1] in self.loud

    def faults(self):
        for f in self.source + [f for f in self.fns if f.id in self.glue]:
            inside = f.id in self.glue
            for k in f.body:
                line = self.lines[k]
                m = self.drop(k)
                if m:
                    yield from self.of_drop(f, k, m, inside)
                elif not inside:
                    yield from self.of_line(f, k, line)

    def of_drop(self, f, k, m, inside):
        line = self.lines[k]
        if inside:
            yield "part of the glue forgotten", f, k, {k: []}
        else:
            s = next((STORE.match(self.lines[j]) for j in (k + 1, k + 2) if STORE.match(self.lines[j])), None)
            over = s is not None and f.place(s[1]) == f.place(m[2])
            yield ("write behind a reference without the drop" if over and f.behind(m[2]) else "drop left out"), f, k, {k: []}
            yield "drop twice", f, k, {k: [line, line]}
            j = k - 1
            while j > f.start and self.lines[j].startswith("  ") and not self.shown(j):
                j -= 1
            fresh = f.root(m[2])
            named = {v for x in range(j, k) for v in re.findall(r"%\d+", self.lines[x])}
            if self.lines[j].startswith("  ") and fresh not in named:
                yield "drop early", f, k, {j: [line, self.lines[j]], k: []}
            j = k - 1
            while self.lines[j].startswith("  ") and not self.uses(f, j, fresh):
                j -= 1
            s = STORE.match(self.lines[j])
            if self.lines[j].startswith("  ") and m[2] == fresh and not (s and f.root(s[1]) == fresh):
                yield "drop before the last use", f, k, {j: [line, self.lines[j]], k: []}
        j = k + 1
        while re.match(r"  %\d+ = (addr\.|cast )", self.lines[j]):
            j += 1
        if self.drop(j) and self.lines[j] != line:
            yield "two drops swapped", f, k, {k: [], j: [self.lines[j], line]}

    def uses(self, f, k, slot):
        m = MADE.match(self.lines[k])
        if m and m[2].startswith(("addr.", "cast")):
            return False
        return any(f.root(v) == slot for v in re.findall(r"%\d+", self.lines[k]))

    def of_line(self, f, k, line):
        m = MADE.match(line)
        if m and m[2] in NEXT:
            yield "comparison off by one", f, k, {k: [line.replace(f"= {m[2]} ", f"= {NEXT[m[2]]} ", 1)]}
        if m and m[2] == "slice.make":
            t, p, n = m[3].split()
            if f.made.get(p, ("",))[0] == "addr.elem":
                if n.isdigit():
                    yield "wrong length of a sub-slice", f, k, {k: [f"  {m[1]} = slice.make {t} {p} {int(n) + 1}"]}
                else:
                    size = next((x for x, key in self.types.items() if key == ["int", "u", "64"]), None)
                    size = next((x for x, key in self.types.items() if key == ["int", "u", "size"]), size)
                    yield "wrong length of a sub-slice", f, k, {
                        k: [f"  %999999 = add.wrap {size} {n} 1", f"  {m[1]} = slice.make {t} {p} %999999"]}
        m = CBR.match(line)
        if m:
            read = f.made.get(m[1], ("", []))
            if read[0] == "load" and self.flag(f, read[1][1]):
                if any(self.drop(j) for j in self.block(f, m[2])):
                    yield "drop flag not read", f, k, {k: [f"  br {m[2]}"]}
            else:
                yield "arms swapped", f, k, {k: [f"  cbr {m[1]} {m[3]} {m[2]}"]}
        m = STORE.match(line)
        if m and not self.flag(f, m[1]) and not self.hidden(f, m[1]):
            yield "store left out", f, k, {k: []}
        m = re.match(r"  ret (\S+)$", line)
        kind = self.scalar(f.ret) if m else ""
        if kind == "int":
            yield "wrong returned value", f, k, {k: [f"  %999999 = add.wrap {f.ret} {m[1]} 1", "  ret %999999"]}
        elif kind == "bool":
            yield "wrong returned value", f, k, {k: [f"  %999999 = not {f.ret} {m[1]}", "  ret %999999"]}

    def hidden(self, f, v):
        made = f.made.get(v)
        return made is not None and made[0] == "slot" and self.types[made[1][0]][-1] not in self.user and \
            self.scalar(self.types[made[1][0]][-1]) == "adt"

    def block(self, f, target):
        name = target.split("(")[0]
        at = next(k for k in f.body if self.lines[k].startswith(f"{name}("))
        while at + 1 < f.end and self.lines[at + 1].startswith("  "):
            at += 1
            yield at

    def text(self, change):
        out = []
        for k, line in enumerate(self.lines):
            out.extend(change.get(k, [line]))
        return "\n".join(out) + "\n"

    def probe(self, k, kind=""):
        site = next(line.split()[1] for line in self.lines if line.startswith("site ") and line.endswith(" main.main"))
        if kind not in TELLS:
            return self.text({k: [f"{TRAP} !{site}", self.lines[k]]})
        if kind == "drop flag not read":
            flag = next(t for t, key in self.types.items() if key == ["bool"])
            test = f"not {flag} {CBR.match(self.lines[k])[1]}"
        else:
            test = "eq " + MADE.match(self.lines[k])[3]
        size = next(t for t, key in self.types.items() if key == ["int", "u", "size"])
        return self.text({k: [
            f"  %999998 = {test}", f"  %999997 = cast {size} %999998",
            f"  check.bounds () %999997 1 !{site}", self.lines[k]]})


def plant(compiler, source, want, most, folder):
    folder = Path(folder)
    code, out, err = compiler.call("check", source, "--dump=lir", "--dump-dir", folder)
    text = folder / "lir.txt"
    if code != 0 or not text.exists():
        return [("not dumped", source.stem, "", (out + err)[-200:])]
    module = Module(text.read_text())

    def run(body, name):
        file, binary = folder / f"{name}.ir", folder / name
        file.write_text(body)
        code, out, err = compiler.call("ir", "build", file, "-o", binary)
        file.unlink()
        if code != 0:
            return None, (out + err).strip().split("\n")[0][-160:]
        got = execute(binary, compiler.limit)
        binary.unlink()
        return got, ""

    clean, why = run(module.text({}), source.stem)
    last = want.splitlines()[-1]
    if clean is None or difference(want, clean.replace(" of lir.txt", "")):
        return [("not the same without a fault", source.stem, "", why or difference(want, clean))]
    chosen = defaultdict(list)
    for kind, f, k, change in module.faults():
        chosen[kind].append((f, k, change))
    rows = []
    for kind, found in chosen.items():
        found.sort(key=lambda x: hashlib.sha256(f"{source.stem} {kind} {x[1]}".encode()).digest())
        for f, k, change in found[:most or None]:
            place = f"{f.path}{f'<{f.args}>' if f.args else ''} {module.lines[k].strip()}"
            got, why = run(module.text(change), source.stem)
            if got is None:
                rows.append((kind, "refused", place, why))
            elif got != clean:
                rows.append((kind, "seen", place, difference(clean, got)))
            else:
                probed, why = run(module.probe(k), source.stem)
                if probed is None:
                    raise SystemExit(f"{source.stem}: the probe is refused: {why}")
                verdict = "never runs" if probed == clean else "runs, same output"
                if verdict != "never runs" and kind in TELLS:
                    probed, why = run(module.probe(k, kind), source.stem)
                    if probed is None:
                        raise SystemExit(f"{source.stem}: the probe is refused: {why}")
                    verdict = TELLS[kind] if probed == clean else verdict
                if verdict != "never runs" and module.drop(k):
                    for j in {k, max(change)}:
                        if run(module.text({j: []}), source.stem)[0] == clean:
                            verdict = "prints nothing"
                rows.append((kind, verdict, place, last))
    return rows


def main():
    p = argparse.ArgumentParser(prog="own_planted.py")
    p.add_argument("stave")
    p.add_argument("std", type=Path)
    p.add_argument("dir", type=Path)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--timeout", type=int, default=10)
    p.add_argument("--most", type=int, default=0, metavar="PER_KIND_AND_PROGRAM")
    p.add_argument("--show", action="append", default=[], metavar="VERDICT")
    a = p.parse_args()
    compiler = Compiler(a.stave, a.std, a.timeout)

    def one(name):
        source = a.dir / f"{name}.stv"
        with tempfile.TemporaryDirectory() as folder:
            return name, plant(compiler, source, source.with_suffix(".expect").read_text(), a.most, folder)

    table, broken = defaultdict(Counter), 0
    names = plan(a.dir)
    with ThreadPoolExecutor(a.jobs) as pool:
        for name, rows in pool.map(one, names):
            for kind, verdict, place, text in rows:
                if kind not in KINDS:
                    broken += 1
                    print(f"{name}: {kind}: {text}", flush=True)
                    continue
                table[kind][verdict] += 1
                if verdict in a.show or "all" in a.show:
                    print(f"{verdict}: {name}: {kind}: {place}: {text}", flush=True)
    columns = ["seen", "refused", "never runs", "never equal", "always set", "prints nothing", "runs, same output"]
    print("| Fault | planted | " + " | ".join(columns) + " |")
    print("|---|" + "---|" * (len(columns) + 1))
    for kind in KINDS:
        row = table[kind]
        print(f"| {kind} | {sum(row.values())} | " + " | ".join(str(row[c]) for c in columns) + " |")
    blind = [kind for kind in KINDS if not table[kind]["seen"]]
    print(f"{len(names)} programs, {sum(sum(r.values()) for r in table.values())} faults, "
          f"{broken} programs left out" + (f"; never seen: {', '.join(blind)}" if blind else ""))
    raise SystemExit(1 if blind or broken else 0)


if __name__ == "__main__":
    sys.stdout.reconfigure(line_buffering=True)
    main()
