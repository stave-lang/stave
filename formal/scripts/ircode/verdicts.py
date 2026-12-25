#!/usr/bin/env python3
import argparse
import collections
import os
import random
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
WCHECK = "compiler/ir/src/wcheck.stv"
OPS = (
    "KW_ADD KW_SUB SUB_DOT_SAT KW_AND KW_REM KW_SHR KW_CAST CAST_DOT_WRAP CAST_DOT_SAT KW_LT KW_GE KW_LE KW_GT KW_EQ KW_NE KW_NOT "
    "SLICE_DOT_LEN SLICE_DOT_MAKE ADDR_DOT_FIELD KW_LOAD CHECK_DOT_BOUNDS KW_CALL"
).split()


def columns(source, name):
    body = source[source.index(f"pub struct {name} {{"):]
    return re.findall(r"pub (\w+): vec\.Vec<u(\d+)>", body[: body.index("\n}")])


IMPORTS = (
    "ir.bprove ir.bytes ir.known ir.load ir.model ir.wcheck ir.witness std.env std.idx std.io std.mem std.string std.vec"
).split()
CALLS = {"wcheck.check_func(": "recorded(", "wcheck.check_module(": "recorded_all(", "debug.assert(": "unasked("}


def by_hand(tree):
    with open(os.path.join(tree, "compiler/ir/src/test_wcheck.stv"), encoding="utf-8") as f:
        source = f.read()
    imports = re.findall(r"^import (\S+)( as \w+)?;$", source, re.M)
    source = re.sub(r"^(import .*;|const NONE: .*)$", "", source, flags=re.M)
    names = [m[1] for m in re.finditer(r"^test fn (\w+)\(\) \{$(.*?)^\}$", source, re.M | re.S) if re.search(r"err_why|entry_edge_why|check_func|check_module", m[2])]
    source = re.sub(r"^test fn ", "fn ", source, flags=re.M)
    for old, new in CALLS.items():
        source = source.replace(old, new)
    every = {f"import {n if n.startswith('std.') else 'ir.' + n}{a};" for n, a in imports} | {f"import {n};" for n in IMPORTS}
    return "\n".join(sorted(every)), source, names


def program(tree):
    with open(os.path.join(tree, "compiler/ir/src/witness.stv"), encoding="utf-8") as f:
        source = f.read()
    witness = columns(source, "FnWitness")
    put = "    put_n(o, {0}.{1}.len() as u64); for i in 0..{0}.{1}.len() {{ put_n(o, {0}.{1}.as_slice()[i] as u64); }}"
    get = "    let n_{0} = r.next() as% usize; for _ in 0..n_{0} {{ w.{0}.push(r.next() as% u{1}); }}"
    imports, tests, names = by_hand(tree)
    parts = {
        "%IMPORTS%": [imports],
        "%TESTS%": [tests],
        "%HAND%": [f"        if which.as_bytes().eq(mem.str_bytes(\"{n}\")) {{ {n}(); return 0; }}" for n in names],
        "%OPS%": [f"    if op == ops.IR_T_{o} {{ return {i}; }}" for i, o in enumerate(OPS)],
        "%PUT%": [put.format("w", n) for n, _ in witness],
        "%GET%": [get.format(n, bits) for n, bits in witness],
        "%VERDICT%": [put.format("c", n) for n, _ in columns(source, "Checked")],
    }
    with open(os.path.join(HERE, "check.stv.in"), encoding="utf-8") as f:
        text = f.read()
    for key, lines in parts.items():
        text = text.replace(key, "\n".join(lines))
    return text, [(n, int(bits)) for n, bits in witness], names


def build(args, tree, probe):
    text, fields, names = program(tree)
    os.makedirs(os.path.join(probe, "src"), exist_ok=True)
    with open(os.path.join(probe, "src/main.stv"), "w", encoding="utf-8") as f:
        f.write(text)
    path = os.path.relpath(os.path.join(tree, "compiler/ir"), probe)
    with open(os.path.join(probe, "stave.toml"), "w", encoding="utf-8") as f:
        f.write(f'name = "probe"\nkind = "bin"\n\n[dependencies]\nir = {{ path = "{path}" }}\n')
    out = subprocess.run(
        [args.compiler, "build", ".", "--release", "--target", "x86_64-linux-v2", "--dump=ir", "--dump-dir", "text", "-o", "probe"],
        cwd=probe, env=dict(os.environ, STAVE_STD_DIR=tree), capture_output=True, timeout=args.limit)
    if out.returncode != 0:
        sys.exit("the program around check_func does not build\n" + out.stderr.decode()[-2000:] + out.stdout.decode()[-2000:])
    return fields, names


def planted(args, tree, old, new):
    package = os.path.join(tree, "compiler/ir")
    if not os.path.isdir(package):
        os.makedirs(os.path.join(tree, "compiler"))
        for part in ("", "compiler"):
            for name in os.listdir(os.path.join(args.tree, part)):
                if (part, name) not in (("", "compiler"), ("compiler", "ir")):
                    os.symlink(os.path.join(args.tree, part, name), os.path.join(tree, part, name))
        shutil.copytree(os.path.join(args.tree, "compiler/ir"), package)
    with open(os.path.join(args.tree, WCHECK), encoding="utf-8") as f:
        source = f.read()
    if source.count(old) == 0:
        return False
    with open(os.path.join(tree, WCHECK), "w", encoding="utf-8") as f:
        f.write(source.replace(old, new))
    return True


def said(func, columns):
    return " ".join([str(func)] + [" ".join(map(str, [len(c)] + c)) for c in columns])


ROWS = "rm rf e pre ent sf post pa cp cg cr".split()


def moved(columns, fields, pick):
    at = {n: k for k, (n, _) in enumerate(fields)}
    groups = {r: [at[n] for n, _ in fields if n.startswith(r + "_")] for r in ROWS}
    full = [r for r in ROWS if columns[groups[r][0]]]
    if not full:
        return None
    row = pick.choice(full)
    k = pick.randrange(len(columns[groups[row][0]]))
    way = pick.randrange(4)
    if way == 0 and "rm" in full:
        k = pick.randrange(len(columns[at["rm_inst"]]))
        for n in ("inst", "site", "elo", "en"):
            columns[at["rf_" + n]].append(columns[at["rm_" + n]][k])
        columns[at["rf_half"]].append(0)
    elif way == 1:
        for c in groups[row]:
            del columns[c][k]
    elif way == 2 and len(columns[groups[row][0]]) > 1:
        j = pick.randrange(len(columns[groups[row][0]]))
        for c in groups[row]:
            columns[c][k], columns[c][j] = columns[c][j], columns[c][k]
    else:
        for c in groups[row]:
            columns[c].insert(k, columns[c][k])
    return columns


def spoiled(columns, fields, pick):
    columns = [list(c) for c in columns]
    if pick.random() < 0.1:
        return moved(columns, fields, pick)
    every = [(i, j) for i, c in enumerate(columns) for j in range(len(c)) if not fields[i][0].endswith("_site")]
    near = [(i, j) for i, j in every if fields[i][0] != "dom"]
    sizes = [(i, j) for i, j in near if fields[i][0].endswith(("_en", "_an", "_n"))]
    pool = sizes if sizes and pick.random() < 0.2 else near if near and pick.random() < 0.85 else every
    if not pool:
        return None
    i, j = pick.choice(pool)
    bits = fields[i][1]
    top = 2**bits - 1
    old = columns[i][j]
    columns[i][j] = pick.choice(
        [(old + 1) & top, (old - 1) & top, pick.choice([0, 1, 2, 3, top]), pick.choice(columns[i]), old ^ (1 << pick.randrange(min(bits, 6)))])
    return columns


SWAPS = {
    "lt": ("le", "ge", "gt"), "le": ("lt", "gt"), "gt": ("ge", "lt"), "ge": ("gt", "le"), "eq": ("ne", "le"), "ne": ("eq", "lt"),
    "add": ("add.wrap", "sub"), "sub": ("sub.wrap", "sub.sat"), "sub.sat": ("sub.wrap", "sub"), "and": ("or", "rem"), "rem": ("and", "div"),
    "shr": ("shl", "and"), "cast": ("cast.wrap", "cast.sat"), "not": ("neg",), "add.wrap": ("add", "sub.wrap"), "or": ("and",),
}
FACTS = re.compile(r"  (check\.bounds|cbr|br|%\d+ = (lt|le|gt|ge|eq|ne|cast\S*|rem|and|shr|sub\S*|add\S*|slice\.\S+) )")


def other_line(line, values, types, bare, pick):
    ways = []
    op = re.match(r"(  %\d+ = )(\S+)( .*)", line)
    if op and op[2] in SWAPS:
        ways += [op[1] + new + op[3] for new in SWAPS[op[2]]]
    if op and op[2].startswith("cast"):
        ways += [re.sub(r"(= \S+ )t\d+", rf"\1{t}", line) for t in types]
    for m in re.finditer(r"(?<=[ (])-?\d+(?=[ ,)]|$)", line):
        old = int(m[0])
        ways += [line[: m.start()] + str(new) + line[m.end():] for new in {max(old - 1, 0), old + 1, old * 2, 1 << pick.randrange(1, 32)} - {old}]
    for m in re.finditer(r"%\d+", line):
        if m.start() > 2:
            kinds = types if op and op[2].startswith("cast") else [values.get(m[0])]
            same = [v for v in values if values[v] in kinds and v != m[0]]
            ways += [line[: m.start()] + v + line[m.end():] for v in same]
    turn = re.fullmatch(r"(  cbr %\d+ )(b\d+\(.*?\)) (b\d+\(.*?\))", line)
    if turn:
        ways.append(f"{turn[1]}{turn[3]} {turn[2]}")
    if re.match("  c?br ", line):
        ways += [line[: m.start()] + b + line[m.end():] for m in re.finditer(r"b\d+\(.*?\)", line) for b in bare]
    ways = [w for w in ways if w != line]
    return pick.choice(ways) if ways else None


def other_text(lines, funcs, pick):
    types = [m[1] for m in (re.match(r"type (t\d+) int ", x) for x in lines) if m]
    out, at = list(lines), 0
    while at < len(lines):
        if not lines[at].startswith("fn @"):
            at += 1
            continue
        end = at + 1
        while lines[end] != "}":
            end += 1
        func = int(re.match(r"fn @(\d+)", lines[at])[1])
        body = [k for k in range(at + 1, end) if func in funcs and lines[k].startswith("  ")]
        values = {a or b: c or d for a, c, b, d in re.findall(r"(%\d+): (t\d+)|(%\d+) = \S+ (t\d+)", "\n".join(lines[at:end]))}
        bare = [x[:-1] for x in lines[at + 2:end] if re.fullmatch(r"b\d+\(\):", x)]
        near = [k for k in body if FACTS.match(lines[k])]
        turns = [k for k in body if re.match("  c?br ", lines[k])]
        for _ in range(4 if body else 0):
            k = pick.choice(turns if turns and pick.random() < 0.3 else near if near and pick.random() < 0.9 else body)
            new = other_line(out[k], values, types, bare, pick) if values else None
            if new:
                out[k] = new
                break
        at = end
    return out


def witnesses(numbers, fields):
    out = []
    with open(numbers, encoding="utf-8") as f:
        for line in f:
            if not line.startswith("W "):
                continue
            words = [int(w) for w in line.split()[1:]]
            at, columns = 1, []
            for _ in fields:
                n = words[at]
                columns.append(words[at + 1: at + 1 + n])
                at += 1 + n
            assert at == len(words)
            if len(line) <= 4000:
                out.append((words[0], columns))
    return out


def far_weights(columns, fields):
    hi, lo = ([n for n, _ in fields].index(n) for n in ("e_whi", "e_wlo"))
    for j in range(min(len(columns[hi]), 4)):
        for weight in (2**127 - 1, 2**127):
            other = [list(c) for c in columns]
            other[hi][j], other[lo][j] = weight >> 64, weight % 2**64
            yield other


def spoiled_all(real, fields, per, pick):
    out = []
    for func, columns in real:
        if sum(map(len, columns[1:])) == 0 and pick.random() < 0.7:
            continue
        out.append(said(func, columns))
        out += [said(func, other) for other in far_weights(columns, fields)]
        for _ in range(per):
            other = spoiled(columns, fields, pick)
            if other is not None:
                out.append(said(func, other))
    return out


class Fault(Exception):
    pass


def run(args, command, out):
    with open(out, "wb") as f:
        done = subprocess.run(command, stdout=f, stderr=subprocess.DEVNULL, timeout=args.limit)
    with open(out, encoding="utf-8") as f:
        return done.returncode, f.read().split("\n")[:-1]


def modeled(args, base, count):
    code, model = run(args, [args.ircode, "--verdicts", base + ".m", base + ".w"], base + ".model")
    if code != 0 or len(model) != count:
        raise Fault(f"exit {code} of the model, {len(model)} answers for {count} witnesses")
    return model


def compared(args, native, model, seen, where):
    for k, (x, y) in enumerate(zip(native, model)):
        seen["accepted" if x.startswith("ok") else "refused " + x.split()[1]] += 1
        if x == y.removesuffix("beyond"):
            seen["equal"] += 1
        elif y.endswith("beyond"):
            seen["beyond the model"] += 1
        else:
            seen["different"] += 1
            seen["more"] += x.startswith("ok")
            if seen["different"] <= 3 and not args.quiet:
                print(f"different: {where}, witness {k}: check_func says {x[:60]!r}, the model {y[:60]!r}")


def answers(args, probe, base, text, lines, seen):
    exe = os.path.join(probe, "probe")
    with open(base + ".w", "w", encoding="utf-8") as f:
        f.write(f"{len(lines)}\n" + "\n".join(lines) + "\n")
    code, native = run(args, [exe, "check", text, base + ".w"], base + ".native")
    if code != 0 or len(native) != len(lines):
        raise Fault(f"exit {code} of check_func, {len(native)} answers for {len(lines)} witnesses")
    compared(args, native, modeled(args, base, len(lines)), seen, text)
    return native


def replayed(args, probe, name):
    base, seen = os.path.join(args.out, name), collections.Counter()
    try:
        _, lines = run(args, [os.path.join(probe, "probe"), "hand", name, "-"], base + ".hand")
        groups = []
        for m, w, v in zip(lines[::3], lines[1::3], lines[2::3]):
            if not groups or groups[-1][0] != m:
                groups.append((m, []))
            groups[-1][1].append((w[2:], v))
        if not groups:
            raise Fault("no witness")
        for m, asked in groups:
            with open(base + ".m", "w", encoding="utf-8") as f:
                f.write(m + "\n")
            with open(base + ".w", "w", encoding="utf-8") as f:
                f.write(f"{len(asked)}\n" + "\n".join(w for w, _ in asked) + "\n")
            compared(args, [v for _, v in asked], modeled(args, base, len(asked)), seen, name)
    except Fault as fault:
        return name, seen, str(fault)
    clean(args, base)
    return name, seen, None


KINDS = {name: k for k, name in enumerate(
    "branch assert check arith slice_len slice_make sub_sat range bits cast field_load getter requires ensures arg".split())}
ZERO, VAL, LEN, FIELD = range(4)
EDGE_AT_LEAST = 5


def modules(path):
    with open(path, encoding="utf-8") as f:
        for part in ("\n" + f.read()).split("\n== ")[1:]:
            head, text = part.split("\n", 1)
            name, *rest = head.split(" | ")
            yield name, dict((x.split(" ", 1) + [""])[:2] for x in rest), text


def body_of(text, func):
    lines = text.split("\n")
    at = next(k for k, x in enumerate(lines) if x.startswith(f"fn @{func} "))
    return lines[at:lines.index("}", at)]


def one_edge(args, probe, fields, name, about, text):
    base, seen = os.path.join(args.out, "edge " + name), collections.Counter()
    func, target = int(about["func"]), int(about["at"])
    dom = [int(x) for x in about["dom"].split()]
    body = body_of(text, func)
    types = dict(re.findall(r"^type (t\d+) (.*)$", text, re.M))
    typed = {int(a or b): c or d for a, c, b, d in re.findall(r"%(\d+): (t\d+)|^  %(\d+) = \S+ (t\d+)", "\n".join(body), re.M)}
    insts = [x for x in body if x.startswith("  ") and not re.match(r"  (c?br|ret|switch|unreachable)\b", x)]
    defined = {int(m[1]): x for x in insts if (m := re.match(r"  %(\d+) = ", x))}

    def nodes(v):
        kind = types[typed[v]].split()
        inner = types[kind[-1]].split()[0] if kind[0] == "ref" else ""
        return [(VAL, v, 0)] if kind[0] == "int" else [(LEN, v, 0)] if inner == "slice" else [(FIELD, v, k) for k in (0, 1)] if inner else []

    def used(line):
        return {int(v) for v in re.findall(r"%(\d+)", line)}

    def around(source):
        kind, sa, _ = source
        if kind == KINDS["branch"]:
            lines = [x for x in body if re.match(r"  cbr .*\bb%d\(" % sa, x)]
        else:
            lines = [insts[sa]] if kind != KINDS["range"] and sa < len(insts) else []
        for _ in range(3):
            lines += [defined[v] for x in list(lines) for v in used(x) if v in defined and defined[v] not in lines]
        near = {sa} if kind == KINDS["range"] else {v for x in lines for v in used(x)}
        near = [(ZERO, 0, 0)] + [n for v in sorted(near) for n in nodes(v)]
        consts = {0} | {int(x) for line in lines for x in re.findall(r"(?<![%\w@.])-?\d+\b(?!\S* = )", line[2:])}
        weights = {s * (c + d) for c in consts for d in (-1, 0, 1) for s in (1, -1)} | {(2**b - 1) >> c for b in (8, 64) for c in consts if 0 < c < b}
        if kind == KINDS["range"]:
            weights |= {x for b in (8, 31, 32, 63, 64) for x in (2**b, 2**b - 1, -(2**b))}
        return near, sorted(weights)

    names = [n for n, _ in fields]

    def said_of(edge, frm, to, weight, pre):
        kind, sa, sb = edge
        two = weight % 2**128
        w = {n: [] for n in names}
        w["dom"] = dom
        w["rm_inst"], w["rm_site"], w["rm_elo"], w["rm_en"], w["rm_alo"], w["rm_an"] = [target], [2**32 - 1], [0], [1], [0], [0]
        for n, x in zip("fk fa fb tk ta tb whi wlo sk sa sb mul".split(), (*frm, *to, two >> 64, two % 2**64, kind, sa, sb, 1)):
            w["e_" + n] = [x]
        if pre:
            for n, x in zip("ak ai bk bi whi wlo entry half".split(), (1, 1, 1, 2, 2**64 - 1, 2**64 - 1, 2**32 - 1, 0)):
                w["pre_" + n] = [x]
        return said(func, [w[n] for n in names])

    sources = [(kind, sa, sb) for kind in KINDS.values() for sa in range(max(len(insts), max(typed) + 1, len(dom)) + 1)
               for sb in range(2 if kind in (KINDS["assert"], KINDS["ensures"], KINDS["arg"]) else 1)]
    path = base + ".ir"
    try:
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        if subprocess.run([os.path.join(probe, "probe"), "gen", path, base + ".m"], capture_output=True, timeout=args.limit).returncode != 0:
            raise Fault("the compiler does not read the text")
        first = [(s, pre) for s in sources for pre in (False, True)]
        got = answers(args, probe, base, path, [said_of(s, (ZERO, 0, 0), (ZERO, 0, 0), 0, pre) for s, pre in first], seen)
        there = [s for (s, pre), x in zip(first, got) if not pre and x.startswith("no ") and int(x.split()[1]) >= EDGE_AT_LEAST and int(x.split()[1]) != 6]
        if not there:
            raise Fault("no source states anything")
        pick = random.Random(args.seed)
        asked = [(s, a, b, w) for s in there for near, weights in [around(s)] for a in near for b in near if a != b for w in weights]
        asked = pick.sample(asked, min(len(asked), args.edges))
        far = [(k, v, 0) for v in typed for k in (VAL, LEN)]
        asked += [(pick.choice(there), pick.choice(far), pick.choice(far), pick.choice(around(there[0])[1])) for _ in range(args.edges // 10)]
        answers(args, probe, base, path, [said_of(*x, False) for x in asked], seen)
        seen["sources of one edge"] += len(there)
        if subprocess.run([os.path.join(probe, "probe"), "gen", path, base + ".m"], capture_output=True, timeout=args.limit).returncode != 0:
            raise Fault("no witnesses")
        real = witnesses(base + ".m", fields)
        lines = spoiled_all(real, fields, args.rows, pick)
        if "also" in about:
            who, *edits = about["also"].split()
            columns = [list(c) for f, cs in real if f == int(who) for c in cs]
            for n, k, x in zip(edits[::3], edits[1::3], edits[2::3]):
                columns[names.index(n)][int(k)] = int(x)
            lines.append(said(int(who), columns))
        answers(args, probe, base, path, lines, seen)
    except Fault as fault:
        return "edge " + name, seen, str(fault)
    clean(args, base)
    return "edge " + name, seen, None


def clean(args, base):
    if not args.keep:
        for x in (".m", ".w", ".native", ".model", ".meant", ".ir", ".hand"):
            if os.path.exists(base + x):
                os.unlink(base + x)


def one(args, probe, fields, number, text):
    base = os.path.join(args.out, f"{number}")
    pick = random.Random(args.seed * 1000003 + number)
    seen = collections.Counter()
    exe = os.path.join(probe, "probe")

    def make(text):
        return subprocess.run([exe, "gen", text, base + ".m"], capture_output=True, timeout=args.limit).returncode

    try:
        if make(text) != 0:
            raise Fault("no witnesses")
        real = witnesses(base + ".m", fields)
        native = answers(args, probe, base, text, spoiled_all(real, fields, args.per, pick), seen)
        if number < args.meaning:
            with open(base + ".meant", "wb") as f:
                ir = os.path.join(probe, "text", "ir.txt")
                code = subprocess.run([args.irrun, "--steps", "100000000000", "--files", ir, "check", text, base + ".w"],
                                      stdout=f, stderr=subprocess.DEVNULL, timeout=args.limit).returncode
            with open(base + ".meant", encoding="utf-8") as f:
                if code != 0 or f.read().split("\n")[:-1] != native:
                    raise Fault(f"the IR of check_func gives other answers than the program, exit {code}")
            seen["equal in the meaning"] += len(native)
        with open(text, encoding="utf-8") as f:
            lines = f.read().split("\n")
        full = [said(f, c) for f, c in real if sum(map(len, c[1:])) > 0]
        funcs = [f for f, c in real if sum(map(len, c[1:])) > 0]
        for _ in range(args.rounds if full else 0):
            some = pick.sample(funcs, min(len(funcs), pick.randrange(1, 4)))
            with open(base + ".ir", "w", encoding="utf-8") as f:
                f.write("\n".join(other_text(lines, some, pick)))
            if make(base + ".ir") != 0:
                seen["unreadable texts"] += 1
                continue
            seen["changed texts"] += 1
            fresh = [said(f, c) for f, c in witnesses(base + ".m", fields) if sum(map(len, c[1:])) > 0]
            answers(args, probe, base, base + ".ir", [x for x in full + fresh if int(x.split()[0]) in some], seen)
    except Fault as fault:
        return text, seen, str(fault)
    clean(args, base)
    return text, seen, None


def compare(args, tree, probe, texts):
    fields, names = build(args, tree, probe)
    total, bad = collections.Counter(), 0
    with ThreadPoolExecutor(args.jobs) as pool:
        work = [pool.submit(replayed, args, probe, n) for n in names]
        work += [pool.submit(one_edge, args, probe, fields, *m) for m in modules(args.modules)]
        work += [pool.submit(one, args, probe, fields, k, t) for k, t in enumerate(texts)]
        for name, seen, fault in (x.result() for x in work):
            if fault:
                print(f"{name}: {fault}")
                bad += 1
            else:
                total += seen
    return total, bad


def reasons(tree):
    with open(os.path.join(tree, WCHECK), encoding="utf-8") as f:
        used = set(re.findall(r"witness\.(RJ_\w+)", f.read()))
    with open(os.path.join(tree, "compiler/ir/src/witness.stv"), encoding="utf-8") as f:
        numbers = dict(re.findall(r"pub const (RJ_\w+): u8 = (\d+);", f.read()))
    return {name: int(numbers[name]) for name in used}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("texts", nargs="*")
    p.add_argument("--compiler", required=True)
    p.add_argument("--tree", required=True)
    p.add_argument("--ircode", required=True)
    p.add_argument("--irrun")
    p.add_argument("--out", required=True)
    p.add_argument("--per", type=int, default=30)
    p.add_argument("--rounds", type=int, default=6)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--jobs", type=int, default=3)
    p.add_argument("--limit", type=int, default=280)
    p.add_argument("--meaning", type=int, default=0)
    p.add_argument("--keep", action="store_true")
    p.add_argument("--quiet", action="store_true")
    p.add_argument("--faults")
    p.add_argument("--modules", default=os.path.join(HERE, "modules.txt"))
    p.add_argument("--edges", type=int, default=20000)
    p.add_argument("--rows", type=int, default=2000)
    p.add_argument("--unasked", default="RJ_REPEATED")
    args = p.parse_args()
    for name in ("compiler", "tree", "ircode", "irrun", "out"):
        if getattr(args, name):
            setattr(args, name, os.path.abspath(getattr(args, name)))
    if args.meaning and not args.irrun:
        p.error("--meaning needs --irrun")
    texts = [os.path.abspath(t) for t in args.texts]
    if not args.faults:
        total, bad = compare(args, args.tree, os.path.join(args.out, "probe"), texts)
        print(f"{len(texts)} programs: " + ", ".join(f"{v} {k}" for k, v in sorted(total.items(), key=lambda x: -x[1])))
        never = [n for n, k in reasons(args.tree).items() if not total[f"refused {k}"] and n not in args.unasked.split(",")]
        if never:
            print("reasons that never occur: " + ", ".join(sorted(never)))
        return 1 if bad or never or total["different"] or not total["equal"] or not total["accepted"] else 0
    tree, missed = os.path.join(args.out, "tree"), 0
    with open(args.faults, encoding="utf-8") as f:
        faults = [x.split("\n") for x in f.read().strip().split("\n\n")]
    args.quiet = True
    for name, old, new in faults:
        if not planted(args, tree, old, new):
            print(f"no place: {name}")
            missed += 1
            continue
        total, bad = compare(args, tree, os.path.join(args.out, "faulty"), texts)
        found = total["different"]
        missed += found == 0 or bad > 0
        print(f"{'found' if found else 'MISSED'}: {name}: {found} of {found + total['equal']} answers differ, {total['more']} of them accept more", flush=True)
    return 1 if missed else 0


if __name__ == "__main__":
    sys.exit(main())
