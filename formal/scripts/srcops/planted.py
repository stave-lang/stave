import argparse
import collections
import re
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import check

SAMPLE = Path(__file__).resolve().parents[2] / "gate/source/planted.stv"
FAULTS = [
    ("left out", "add", "add_narrow"),
    ("left out", "add", "add_field"),
    ("left out", "sub", "sub_size"),
    ("left out", "mul", "mul_signed"),
    ("left out", "shl", "shl_word"),
    ("left out", "check.bounds", "index_slice"),
    ("left out", "check.bounds", "index_array"),
    ("left out", "check.bounds", "index_loop"),
    ("left out", "panic.bounds", "part_slice"),
    ("another kind", "add", "add_narrow"),
    ("another kind", "sub", "sub_size"),
    ("another kind", "div", "div_signed"),
    ("another kind", "rem", "rem_byte"),
    ("another kind", "shr", "shr_signed"),
    ("another kind", "check.bounds", "index_slice"),
    ("another kind", "panic.bounds", "part_slice"),
    ("another line", "add", "add_twice<t1>"),
    ("another line", "sub", "sub_size"),
    ("another line", "neg", "neg_short"),
    ("another line", "div", "div_signed"),
    ("another line", "check.bounds", "index_loop"),
    ("another line", "panic.bounds", "part_slice"),
    ("wider type", "add", "add_narrow"),
    ("other sign", "shr", "shr_signed"),
    ("one too many", "add.wrap", "index_loop"),
]
OTHER = {"add": "sub", "sub": "add", "div": "rem", "rem": "div", "shr": "shl"}
TYPES = {"wider type": ("int u 32", "int u 64"), "other sign": ("int s 32", "int u 32")}
INST = re.compile(r"(  (?:%\d+ = )?)(\S+)( .*?)?(?: !(\d+))?$")


def sites(lines):
    found = {}
    for line in lines:
        m = re.match(r'site (\d+) "([^"]*)" (\d+) (\d+) ', line)
        if m:
            found[int(m[1])] = (m[2], int(m[3]), int(m[4]))
    return found


def body(lines, fn):
    start = [k for k, line in enumerate(lines) if re.match(rf"fn @\d+ main\.{re.escape(fn)}\(", line)]
    if len(start) != 1:
        raise SystemExit(f"{fn}: {len(start)} functions in the text")
    return range(start[0] + 1, lines.index("}", start[0]))


def plant(lines, what, op, fn):
    at = sites(lines)
    here = body(lines, fn)
    k, m = next(((k, m) for k in here for m in [INST.match(lines[k])] if m and m[2] == op), (None, None))
    if m is None:
        raise SystemExit(f"main.{fn} has no {op} in the first IR text: when lowering changed, this row and formal/SrcOps/Dump.lean follow it")
    rest = m[3] or ""
    known = next(int(s[1]) for i in here for s in [re.search(r" !(\d+)$", lines[i])] if s)
    n = int(m[4] or known)
    if what == "left out":
        new = [] if op.endswith(".bounds") else [f"{m[1]}{op}.wrap{rest}"]
    elif what == "another kind":
        new = [f"{m[1]}{OTHER.get(op, 'panic.overflow')}{rest if op in OTHER else ' ()'} !{n}"]
    elif what == "another line":
        other = min(s for s in at if at[s][0] == at[n][0] and at[s][1] != at[n][1])
        new = [f"{m[1]}{op}{rest} !{other}"]
    elif what == "one too many":
        new = [f"{m[1]}{op.removesuffix('.wrap')}{rest} !{n}"]
    else:
        old, wanted = (next(x[1] for x in (re.match(rf"type (t\d+) {t}$", line) for line in lines) if x) for t in TYPES[what])
        if not rest.startswith(f" {old} "):
            raise SystemExit(f"{fn}: {op} is not of type {TYPES[what][0]}")
        new = [f"{m[1]}{op} {wanted}{rest.removeprefix(f' {old}')} !{n}"]
    return lines[:k] + new + lines[k + 1:], at[n]


def verdict(a, folder, lines):
    with tempfile.TemporaryDirectory() as new:
        for f in folder.iterdir():
            if f.name != "lir.txt":
                Path(new, f.name).symlink_to(f)
        Path(new, "lir.txt").write_text("\n".join(lines) + "\n")
        v = check.judge(a.srcops, a.tree, SAMPLE, new)
    if v.broken:
        raise SystemExit("\n".join(v.broken))
    return v


def wrong(before, after, fn, place):
    name = "main." + fn.partition("<")[0]
    lost = collections.Counter(x[0] for x in before.accepted) - collections.Counter(x[0] for x in after.accepted)
    if not lost:
        return "ACCEPTED"
    new, gone = check.compare(check.places([("", after)]), {k: len(at) for k, (at, _) in check.places([("", before)]).items()})
    if lost != {name: 1} or gone or {k[0] for k in new} != {name}:
        return f"changes the verdict on {dict(lost)}, with {sorted(new)}"
    file, row, col = place
    if not any(k[3] == file and f"{row}:{col}" in at for k, (at, _) in new.items()):
        return f"refused, but not at {file}:{row}:{col}: {sorted(new)}"
    return None


def main():
    p = argparse.ArgumentParser()
    p.add_argument("stave", type=Path)
    p.add_argument("srcops", type=Path)
    p.add_argument("tree", type=Path)
    a = p.parse_args()
    a.stave, a.srcops, a.tree = a.stave.resolve(), a.srcops.resolve(), a.tree.resolve()
    with tempfile.TemporaryDirectory() as folder:
        status, err = check.dump(a.stave, a.tree, SAMPLE, "x86_64-linux", folder)
        if status != 0:
            raise SystemExit(f"the compiler exits {status}: {err}")
        lines = Path(folder, "lir.txt").read_text().splitlines()
        before = verdict(a, Path(folder), lines)
        bad = sorted({k[0] for k, _ in before.refused if k[0].startswith("main.")})
        if bad:
            raise SystemExit(f"refused without a fault: {', '.join(bad)}")

        def one(row):
            text, place = plant(lines, *row)
            return wrong(before, verdict(a, Path(folder), text), row[2], place), place

        with ThreadPoolExecutor(4) as pool:
            done = list(pool.map(one, FAULTS))
    for n, ((what, op, fn), (why, place)) in enumerate(zip(FAULTS, done), 1):
        print(f"{n:2} {what}: {op} in {fn}, line {place[1]}: {why or 'refused'}")
    missed = sum(why is not None for why, _ in done)
    print(f"{len(FAULTS)} faults, {len(FAULTS) - missed} refused at their place, {missed} not")
    raise SystemExit(1 if missed else 0)


if __name__ == "__main__":
    main()
