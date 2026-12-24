import collections, glob, json, os, re, sys, tomllib

KEYS = {"name": str, "contract": str, "files": list, "core": list, "sites": int, "lines": int, "outside": bool, "basis": str, "theorems": list, "assumes": list}
KINDS = ("block", "expr", "fn", "impl", "trait", "extern")
WAYS = ("text", "pointer", "number", "index", "field")
RUNTIMES = ("runtime", "runtime-wasm", "runtime-gpu")
NAMING = ("effects.stv", "lib_check.stv", "lw_known.stv", "mono.stv", "traits.stv")


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def exists(root, name):
    path = os.path.join(root, name)
    return os.path.isdir(path) if name.endswith("/") else os.path.isfile(path)


def table_errors(table, root):
    bad = []
    names = [p.get("name") for p in table.get("primitive", [])]
    if not names:
        bad.append("the table has no primitive")
    for key in table:
        if key not in ("words", "primitive", "trusting", "known_paths", "cost"):
            bad.append("`%s` is no key of the table" % key)
    taken = {}
    for p in table.get("primitive", []):
        name = p.get("name", "?")
        for key, kind in KEYS.items():
            if type(p.get(key)) is not kind:
                bad.append("%s: `%s` is missing or no %s" % (name, key, kind.__name__))
        bad += ["%s: `%s` is no key of a primitive" % (name, k) for k in p if k not in KEYS and k != "default"]
        if any(type(p.get(k)) is not t for k, t in KEYS.items()):
            continue
        if not re.fullmatch(r"[a-z][a-z0-9-]*", name) or names.count(name) > 1 or name in table.get("words", []):
            bad.append("%s: a name is lower case, stands once, and is not in `words`" % name)
        if not p["contract"].endswith(".") or ". " in p["contract"]:
            bad.append("%s: the contract is one sentence" % name)
        bad += ["%s: `%s` is below 0" % (name, k) for k in ("sites", "lines") if p[k] < 0]
        bad += ["%s: %s does not exist" % (name, f) for f in p["files"] if not exists(root, f)]
        bad += ["%s: core file %s is not in `files`" % (name, f) for f in p["core"] if f not in p["files"]]
        for d in p.get("default", []):
            file, _, kind = d.partition(":")
            if file not in p["files"] or (kind and kind not in KINDS):
                bad.append("%s: default %s names no file of `files` or no kind" % (name, d))
            if d in taken:
                bad.append("%s: default %s is also one of %s" % (name, d, taken[d]))
            taken[d] = name
        if p["basis"] not in ("lean", "assumption", "author"):
            bad.append("%s: basis is lean, assumption, or author" % name)
        if p["basis"] == "lean" and not p["theorems"]:
            bad.append("%s: basis lean needs `theorems`" % name)
        if p["basis"] == "assumption" and not p["assumes"]:
            bad.append("%s: basis assumption needs `assumes`" % name)
    return bad


def marker_errors(report):
    return ["%s:%d: %s: \"%s\"" % (m["file"], m["line"], m["problem"], m["text"]) for m in report["markers"] if "problem" in m]


def site_errors(report, table):
    bad, low = [], []
    now = {p["name"]: p for p in report["primitives"]}
    for p in table.get("primitive", []):
        for key in ("sites", "lines"):
            have, limit = now.get(p.get("name"), {}).get(key, 0), p.get(key, 0)
            text = "%s has %d %s, its number is %d" % (p.get("name"), have, "sites" if key == "sites" else "lines inside markers", limit)
            if have > limit:
                bad.append(text)
            elif have < limit:
                low.append(text + ": lower it (STAVE_BLESS=1)")
    return bad, low


def trusting_row(t):
    return " ".join(filter(None, (t["fn"], t["how"], t.get("param"))))


def trusting_errors(report, table):
    now = collections.Counter((t["file"], trusting_row(t)) for t in report["trusting"])
    where = {(t["file"], trusting_row(t)): t for t in reversed(report["trusting"])}
    known = collections.Counter()
    bad = []
    for file, rows in table.get("trusting", {}).items():
        for row in rows:
            known[file, row] += 1
            fn, way, *param = row.split(" ") + [""]
            if way not in WAYS or (len(param) == 2) == (way in ("text", "field")):
                bad.append("trusting: %s: `%s` is `<fn> text`, `<struct>.<name> field`, or `<fn> pointer|number|index <param>`" % (file, row))
    for key in sorted(now - known):
        t = where[key]
        if t["how"] == "field":
            bad.append("%s:%d: anyone can set the raw pointer %s: make the field private, or the struct a view" % (t["file"], t["line"], t["fn"]))
            continue
        bad.append("%s:%d: safe fn %s trusts its caller (%s, line %d): make it an unsafe fn, or give it a type" % (t["file"], t["line"], t["fn"], " ".join(filter(None, (t["how"], t.get("param")))), t["at"]))
    low = ["%s: %s no longer trusts its caller: take it off the list (STAVE_BLESS=1)" % key for key in sorted(known - now)]
    return bad, low


def lean_code(text):
    out, depth = [], 0
    for part in re.split(r"(/-|-/|--[^\n]*)", text):
        if part == "/-":
            depth += 1
        elif part == "-/":
            depth = max(depth - 1, 0)
        elif depth == 0 and not part.startswith("--"):
            out.append(part)
    return "".join(out)


def theorem_errors(table, root):
    bad, seen = [], {}
    for p in table.get("primitive", []):
        for t in p.get("theorems", []):
            module, _, name = t.partition(".")
            path = os.path.join(root, "formal", module + ".lean")
            if path not in seen:
                seen[path] = lean_code(read(path)) if os.path.isfile(path) else ""
            if not re.search(r"^(?:@\[[^\]]*\]\s*)?theorem\s+%s(?![\w.'])" % re.escape(name), seen[path], re.M):
                bad.append("%s: theorem %s is not in formal/%s.lean" % (p["name"], name, module))
    return bad


def stave_code(text):
    return re.sub(r'("(?:\\.|[^"\\\n])*")|//[^\n]*', lambda m: m[1] or "", text)


def items_of(text):
    text = re.sub(r"'(?:\\.|[^'\\\n])'|\"(?:\\.|[^\"\\\n])*\"", "0", stave_code(text))
    out, depth, owner = set(), 0, None
    for m in re.finditer(r"[{}]|\bimpl\b([^{;]*)|\b(?:fn|struct|enum|trait|const|type|static(?:\s+mut)?)\s+(\w+)", text):
        if m[0] == "{":
            depth += 1
        elif m[0] == "}":
            depth -= 1
            owner = owner if depth else None
        elif m[1] is not None:
            if depth == 0:
                named = re.search(r"\b([A-Z]\w*)", re.split(r"\bfor\b", re.sub(r"^\s*<.*?>(?=\s+\w)", "", m[1]))[-1])
                owner = named and named[1]
        elif depth == 0:
            out.add(m[2])
        elif depth == 1 and owner:
            out.add("%s.%s" % (owner, m[2]))
    return out


def named_in(text, module_of):
    out = []
    lists = re.compile(r"\blet (\w*)mods = \[([^\]]*)\]")
    for m in re.finditer(r'"((?:std|runtime)(?:\.\w+)+)(?<!_)"(?:,\s*(?:mem\.str_bytes\()?"(\w+)")?', lists.sub("", text)):
        if m[2]:
            out.append((m[1], m[2]))
        elif module_of(m[1]):
            out.append(module_of(m[1]))
    for m in lists.finditer(text):
        items = re.search(r"\blet %sitems = \[([^\]]*)\]" % m[1], text[m.end():])
        out += zip(re.findall(r'"([^"]*)"', m[2]), re.findall(r'"([^"]*)"', items[1]) if items else [])
    return out


def known_names(root):
    def module_of(path):
        parts = path.split(".")
        for k in range(len(parts) - 1, 1, -1):
            file = "/".join(parts[1:k]) + ".stv"
            if any(exists(root, "%s/%s" % (tree, file)) for tree in trees_of(path)):
                return ".".join(parts[:k]), ".".join(parts[k:])
        return (".".join(parts[:2]), ".".join(parts[2:])) if len(parts) > 2 else None

    out = {}
    for path in sorted(glob.glob(os.path.join(root, "compiler", "src", "*.stv"))):
        base = os.path.basename(path)
        pairs = [] if base.startswith("test_") else named_in(stave_code(read(path)), module_of)
        if pairs or base in NAMING:
            out["compiler/src/" + base] = pairs
    table = tomllib.loads(read(os.path.join(root, "contracts", "tables", "known.toml")))
    out["contracts/tables/known.toml"] = [(i["module"], ".".join(filter(None, (i["name"], i.get("method"))))) for i in table.get("item", [])]
    return out


def trees_of(module):
    return ("std",) if module.startswith("std.") else RUNTIMES


def path_errors(table, root):
    bad, who = [], {}
    for source, pairs in known_names(root).items():
        if not pairs:
            bad.append("%s: found no fn named by its path" % source)
        for pair in pairs:
            who.setdefault(pair, source)
    lists = table.get("known_paths", {})
    alone = {}
    for tree, names in lists.items():
        if tree != "absent" and tree not in RUNTIMES:
            bad.append("known_paths: `%s` is `absent` or a runtime" % tree)
        for name in names:
            alone.setdefault(name, set()).add(tree)
            if name not in ("%s.%s" % pair for pair in who):
                bad.append("known_paths: the compiler does not name %s" % name)
    items = {}
    for (module, name), source in sorted(who.items()):
        full = "%s.%s" % (module, name)
        for tree in trees_of(module):
            path = "%s/%s.stv" % (tree, module.partition(".")[2].replace(".", "/"))
            if path not in items:
                items[path] = items_of(read(os.path.join(root, path))) if exists(root, path) else set()
            wanted = tree in alone.get(full, {tree})
            if name in items[path] and not wanted:
                bad.append("known_paths: %s has %s: take it off `%s`" % (path, full, "`, `".join(sorted(alone[full]))))
            elif wanted and name not in items[path]:
                bad.append("%s names %s, which is not in %s" % (source, full, path))
    return bad


def syscall_errors(root):
    path = os.path.join(root, "runtime", "syscalls.list")
    if not os.path.isfile(path):
        return ["runtime/syscalls.list does not exist"]
    rows = [line.split() for line in read(path).splitlines()]
    bad = []
    for file in sorted(glob.glob(os.path.join(root, "runtime", "*", "sys.stv"))):
        arch = os.path.basename(os.path.dirname(file))
        want = {row[0] for row in rows if len(row) == 1 or row[1] == arch}
        have = {n.lower() for n in re.findall(r"\bconst NR_(\w+)", stave_code(read(file)))}
        bad += ["runtime/%s/sys.stv has no NR_%s, which runtime/syscalls.list names" % (arch, n.upper()) for n in sorted(want - have)]
        bad += ["runtime/%s/sys.stv: NR_%s is not in runtime/syscalls.list" % (arch, n.upper()) for n in sorted(have - want)]
    return bad


def cost_errors(table, measured):
    bad, hints = [], []
    cost = table.get("cost", {})
    for kind in ("bodies", "instructions"):
        want = cost.get(kind, {})
        percent = cost.get(kind + "_percent", 0)
        for name, have in measured.get(kind, {}).items():
            if name not in want:
                bad.append("cost: %s of %s has no number (measured %d)" % (kind, name, have))
                continue
            text = "%s of %s: %d, its number is %d (%+.2f%%, limit +%s%%)" % (kind, name, have, want[name], 100.0 * (have - want[name]) / want[name], percent)
            if have * 1000 > want[name] * (1000 + round(percent * 10)):
                bad.append("cost: " + text)
            else:
                hints.append(text)
    for name in cost.get("bodies", {}):
        if name not in measured.get("bodies", {}):
            bad.append("cost: bodies of %s were not measured" % name)
    return bad, hints


def measured_of(text):
    out = {}
    for line in text.splitlines():
        kind, name, n = line.split()
        out.setdefault(kind, {})[name] = int(n)
    return out


def listed(rows):
    line = "[%s]" % ", ".join(json.dumps(r) for r in rows)
    return line if len(line) <= 88 else "[\n%s]" % "".join("    %s,\n" % json.dumps(r) for r in rows)


def lowered(text, report, table, measured):
    now = {p["name"]: p for p in report["primitives"]}
    head, *blocks = re.split(r"(?m)^(?=\[)", text)
    out = [head]
    for block in blocks:
        title = block.partition("\n")[0]
        if title == "[[primitive]]":
            name = tomllib.loads(block)["primitive"][0]["name"]
            block = re.sub(r"(?m)^(sites|lines) = (\d+)$", lambda m: "%s = %d" % (m[1], min(int(m[2]), now.get(name, {}).get(m[1], 0))), block)
        elif title == "[trusting]":
            left = collections.Counter((t["file"], trusting_row(t)) for t in report["trusting"])
            block = "[trusting]\n"
            for file, rows in table["trusting"].items():
                kept = []
                for row in rows:
                    if left[file, row] > 0:
                        left[file, row] -= 1
                        kept.append(row)
                if kept:
                    block += "%s = %s\n" % (json.dumps(file), listed(kept))
            block += "\n"
        elif title in ("[cost.bodies]", "[cost.instructions]"):
            have = measured.get(title[6:-1], {})
            block = re.sub(r"(?m)^(\w+) = (\d+)$", lambda m: "%s = %d" % (m[1], min(int(m[2]), have.get(m[1], int(m[2])))), block)
        out.append(block)
    return "".join(out)


def check(root, table_path, report, measured, strict=False):
    table = tomllib.loads(read(table_path))
    bad = table_errors(table, root) + marker_errors(report)
    costs, hints = cost_errors(table, measured)
    for more, low in (site_errors(report, table), trusting_errors(report, table)):
        bad += more + (low if strict else [])
        hints += [] if strict else low
    bad += costs + theorem_errors(table, root) + path_errors(table, root) + syscall_errors(root)
    return table, bad, hints


def main():
    root, table_path, report_path, measured_path = sys.argv[1:5]
    report = json.loads(read(report_path))
    measured = measured_of(read(measured_path))
    table, bad, hints = check(root, table_path, report, measured, bool(os.environ.get("CI")))
    if os.environ.get("STAVE_BLESS") and not bad:
        text = read(table_path)
        new = lowered(text, report, table, measured)
        if new != text:
            with open(table_path, "w", encoding="utf-8") as f:
                f.write(new)
            hints = ["%s: numbers lowered" % os.path.relpath(table_path, root)]
    for line in bad:
        print("bad " + line)
    for line in hints:
        print("note " + line)
    total = report["total"]
    print("note %d sites, %d different texts, %d lines, %d lines of core" % (total["sites"], total["texts"], total["lines"], total["core"]))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
