import collections
import sys

FLAGS = "cpazso"
KINDS = ["same", "diff", "guess", "lax", "unmodeled"]


def fields(tokens):
    return dict(t.split("=", 1) for t in tokens)


def judge(case, cpu, model):
    undef = fields(case[2:]).get("u", "")
    skipped = 0
    if model[0] == "unmodeled":
        return "unmodeled", "", 0
    if model[0] == "fault" or cpu[0] == "fault":
        kinds = {"gp": ("misaligned", "unmapped"), "ss": ("unmapped",)}.get(cpu[1], (cpu[1],))
        if model[0] == cpu[0] and model[1] in kinds and cpu[2:] == model[2:]:
            return "same", "", 0
        return "diff", "fault", 0
    want, got = fields(cpu[1:]), fields(model[1:])
    guess, lax, bad = [], [], []
    if "R" in undef:
        guess.append("result")
    fw, fg = want.pop("f"), got.pop("f")
    for i, name in enumerate(FLAGS):
        if fg[i] == "?":
            skipped += 1
            if name not in undef and "?" not in undef:
                lax.append(name + "f")
        elif name in undef:
            guess.append(name + "f")
        elif fg[i] != fw[i]:
            bad.append(name + "f")
    if "R" not in undef:
        bad += sorted(k for k in set(want) | set(got) if want.get(k) != got.get(k))
    for kind, what in (("diff", bad), ("guess", guess), ("lax", lax)):
        if what:
            return kind, ",".join(what), skipped
    return "same", "", skipped


def main():
    show, unmodeled = 3, None
    args = sys.argv[1:]
    while args[0] in ("-n", "-u"):
        if args[0] == "-n":
            show = int(args[1])
        else:
            unmodeled = args[1]
        args = args[2:]
    table = collections.defaultdict(collections.Counter)
    total = collections.Counter()
    examples = collections.defaultdict(list)
    with open(args[0]) as a, open(args[1]) as b, open(args[2]) as c:
        lines = [[x.split() for x in f if x.strip()] for f in (a, b, c)]
    if len({len(x) for x in lines}) != 1:
        sys.exit("compare: line counts differ: %s" % [len(x) for x in lines])
    for case, cpu, model in zip(*lines):
        kind, what, skipped = judge(case, cpu, model)
        parts = case[0].split(".")
        key = (fields(case[2:])["g"], parts[0] + "." + parts[1] if len(parts) > 1 else parts[0])
        table[key][kind] += 1
        table[key]["skipped"] += skipped
        total[kind] += 1
        total["skipped"] += skipped
        if kind != "same" and kind != "unmodeled":
            examples[kind, case[0], what].append((case, cpu, model))
    if unmodeled:
        with open(unmodeled, "w") as f:
            for (_, name), row in sorted(table.items(), key=lambda x: x[0][1]):
                if row["unmodeled"]:
                    print(name, row["unmodeled"], file=f)
    for (group, name), row in sorted(table.items()):
        if any(row[k] for k in KINDS[1:]):
            print("%s %-22s %s" % (group, name, " ".join("%s=%d" % (k, row[k]) for k in KINDS + ["skipped"] if row[k])))
    for (kind, name, what), rows in sorted(examples.items()):
        print("%s %s [%s] %d" % (kind, name, what, len(rows)))
        for case, cpu, model in rows[:show]:
            print("  case  " + " ".join(case[1:]))
            print("  cpu   " + " ".join(cpu))
            print("  model " + " ".join(model))
    print("x64: %d cases, %s flags undefined and skipped=%d" % (
        len(lines[0]), " ".join("%s=%d" % (k, total[k]) for k in KINDS), total["skipped"]))
    if total["diff"] or total["guess"]:
        sys.exit(1)


main()
