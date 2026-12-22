import json, re, sys, tomllib

registry, outputs = sys.argv[1], sys.argv[2]


def holes(text):
    return re.sub(r"\{\{|\}\}|\{([^{}]*)\}", lambda m: "<%s>" % m[1] if m[1] is not None else m[0][0], text)


def shape(case, base, own):
    entry = {**{k: base[k] for k in ("message", "labels", "fix", "help") if k in base}, **own}
    fix = entry.get("fix")
    out = {"case": case, "message": entry["message"], "labels": entry.get("labels", [])}
    if fix is not None:
        out["fix"] = {
            "description": fix["description"],
            "applicability": fix.get("applicability", "maybe" if fix.get("edits") else "placeholder"),
            "edits": fix.get("edits", []),
        }
        if "preserves" in fix:
            out["fix"]["preserves"] = fix["preserves"]
    if entry.get("help"):
        out["help"] = entry["help"]
    return out


def quoted(text):
    return json.dumps(text, ensure_ascii=False)


def lines(entry, found):
    code = entry["code"]
    if entry.get("retired"):
        return [code + ": retired", "rule: " + entry["rule"].removeprefix("retired: ")]
    out = ["%s: %s (%s)" % (code, entry["severity"], entry["area"]), "rule: " + entry["rule"]]
    if not entry.get("located", True):
        out.append("location: none")
    for h in hole_list(entry):
        one_of = ", one of " + ", ".join(quoted(c) for c in h["choices"]) if h["choices"] else ""
        out.append("hole <%s>: %s%s" % (h["name"], h["kind"], one_of))
    for s in found:
        out += ["", "case " + s["case"] if s["case"] else "base shape", "  message: " + holes(s["message"])]
        out += ["  label at %s: %s" % (l["at"], holes(l["text"])) for l in s["labels"]]
        if "fix" in s:
            kept = ", preserves " + s["fix"]["preserves"] if "preserves" in s["fix"] else ""
            out.append("  fix (%s%s): %s" % (s["fix"]["applicability"], kept, holes(s["fix"]["description"])))
            out += ["  edit at %s: %s" % (e["at"], quoted(holes(e["replacement"]))) for e in s["fix"]["edits"]]
        if "help" in s:
            out.append("  help: " + holes(s["help"]))
    return out


def hole_list(entry):
    kinds, choices = entry.get("holes", {}), entry.get("choices", {})
    return [{"name": n, "kind": kinds[n], "choices": choices.get(n, [])} for n in sorted(kinds)]


bad = 0


def differ(code, what, want, got):
    global bad
    bad += 1
    print("BROKEN explain %s: %s is %.160r, contracts/diagnostics.toml has %.160r" % (code, what, got, want))


with open(registry, "rb") as f:
    entries = tomllib.load(f)["diag"]
for e in entries:
    code = e["code"]
    text = open("%s/%s.txt" % (outputs, code), encoding="utf-8").read().split("\n")
    found = json.load(open("%s/%s.json" % (outputs, code), encoding="utf-8"))
    shapes = []
    want = {"code": code, "retired": e.get("retired", False), "rule": e["rule"]}
    if not e.get("retired"):
        shapes = [shape("", e, {})] + [shape(c, e, e["cases"][c]) for c in sorted(e.get("cases", {}))]
        want.update(severity=e["severity"], area=e["area"], located=e.get("located", True))
        want.update(holes=hole_list(e), shapes=shapes)
    for key in sorted(set(want) | set(found)):
        if want.get(key) != found.get(key):
            differ(code, "--json " + key, want.get(key), found.get(key))
    full = lines(e, shapes) + [""]
    if text != full:
        k = next((i for i, (a, b) in enumerate(zip(full, text)) if a != b), min(len(full), len(text)))
        differ(code, "text line %d" % (k + 1), (full + [None])[k], (text + [None])[k])
sys.exit(1 if bad else 0)
