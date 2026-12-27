import argparse
import collections
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

DUMPS = "tokens,ast,types,items,strings,sigs,names,lir"
MUST_FAIL = re.compile(r"~[v^]* *(ERROR|PARSE-ONLY)")
FAULT = re.compile(r"(\S+): \[(.*?)\] (.*) at (?:no place|(\S+):(\d+):(\d+))$")
SHOWN = 60

Verdicts = collections.namedtuple("Verdicts", "accepted silent refused total planted through broken")


def pairs(text):
    return collections.Counter({k: int(n) for k, n in re.findall(r"\(([^,()]+), (\d+)\)", text)})


def read(lines):
    v = Verdicts([], [], [], collections.Counter(), collections.Counter(), [], [])
    ended = False
    for line in lines:
        word, _, rest = line.partition(" ")
        rest = rest.partition(": ")[2]
        fault = FAULT.match(rest)
        if word == "accepted" and rest:
            v.accepted.append((*rest.rsplit(" ", 2),))
        elif word == "nosource" and rest:
            name, checks = rest.rsplit(" ", 1)
            v.silent.append((name, checks))
            if checks != "0":
                v.refused.append(((name, "without a source", f"{checks} checked operations", "-"), "-"))
        elif word == "refused" and fault:
            name, why, what, file, row, col = fault.groups()
            v.refused.append(((name, why, what, file or "-"), f"{row}:{col}" if file else "-"))
        elif word == "total" and rest:
            head, _, tail = rest.partition(" kinds ")
            v.total.update({k: int(n) for k, n in re.findall(r"([a-z-]+) (\d+)", head)})
            v.total.update({f"wants {k}": n for k, n in pairs(tail.partition(" wants ")[2]).items()})
            ended = True
        elif word == "planted" and rest:
            made, _, passed = rest.partition(" accepted ")
            v.planted.update(pairs(made))
            v.total.update({f"through {k}": n for k, n in pairs(passed).items()})
            ended = True
        elif word == "through" and rest:
            v.through.append(rest)
        else:
            v.broken.append(line)
    if not ended:
        v.broken.append("srcops ends without a total")
    return v


def dump(stave, tree, program, target, folder):
    cmd = [stave, "check", program, "--target", target, f"--dump={DUMPS}", "--dump-dir", folder]
    out = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, timeout=300, env={**os.environ, "STAVE_STD_DIR": str(tree)})
    return out.returncode, out.stderr


def judge(srcops, tree, program, folder, *mode):
    out = subprocess.run([str(c) for c in (srcops, *(mode or ("check",)), tree, program, folder)], capture_output=True, text=True, timeout=600)
    v = read(out.stdout.splitlines())
    if out.returncode not in (0, 1):
        v.broken.append(f"srcops exits {out.returncode}: {out.stderr[-200:].strip()}")
    return v


def one(a, program, target):
    try:
        with tempfile.TemporaryDirectory() as folder:
            status, err = dump(a.stave, a.tree, program, target, folder)
            if status == 0:
                return judge(a.srcops, a.tree, program, folder, *(("plant", str(a.plant)) if a.plant else ()))
            if status in (1, 2) and program.is_file() and MUST_FAIL.search(program.read_text()):
                return None
            return read([])._replace(broken=[f"the compiler exits {status}: {err[:200].strip()}"])
    except subprocess.TimeoutExpired as late:
        return read([])._replace(broken=[f"no end after {late.timeout:.0f} s: {Path(late.cmd[0]).name}"])


def places(runs):
    rows = collections.defaultdict(lambda: (set(), set()))
    for name, v in runs:
        for key, at in v.refused:
            rows[key][0].add(at)
            rows[key][1].add(name)
    return dict(rows)


def compare(rows, known):
    new = {k: v for k, v in rows.items() if len(v[0]) > known.get(k, 0)}
    gone = {k: n for k, n in known.items() if len(rows.get(k, ((),))[0]) < n}
    return new, gone


def load(path):
    known = {}
    for line in path.read_text().splitlines():
        *key, n = line.split("\t")
        known[(*key,)] = int(n)
    return known


def table(head, rows):
    out = ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
    out += ["| " + " | ".join(str(x).replace("|", "\\|") for x in row) + " |" for row in rows[:SHOWN]]
    return out + ([f"\n{len(rows) - SHOWN} more rows are not shown."] if len(rows) > SHOWN else []) + [""]


def refusals(rows):
    lines = []
    for (name, why, what, file), (at, programs) in sorted(rows.items()):
        where = ", ".join(sorted(at)[:4]) + (", .." if len(at) > 4 else "")
        first = min(programs)
        lines.append([f"`{name}`", why, what, f"`{file}` {where}", len(at), first if len(programs) == 1 else f"{first} and {len(programs) - 1} more"])
    return table(["function", "reason", "fault", "where", "places", "programs"], lines)


def gate(a):
    roots = [line.split("\t") for line in (a.gate / "roots.txt").read_text().splitlines()]
    jobs = [(k, p, r[1]) for k, r in enumerate(roots) for p in sorted(a.tree.glob(r[0]))]
    with ThreadPoolExecutor(a.jobs) as pool:
        done = list(pool.map(lambda j: one(a, j[1], j[2]), jobs))
    runs, broken, sums = [], [], [collections.Counter() for _ in roots]
    for (k, program, target), v in zip(jobs, done):
        name = f"{program.relative_to(a.tree)} {target}"
        if v is None:
            sums[k]["without a text"] += 1
            continue
        broken += [f"{name}: {why}" for why in v.broken]
        sums[k].update(v.total)
        sums[k]["programs"] += not v.broken
        runs.append((name, v))
    for (root, target, *least), got in zip(roots, sums):
        for what, n, m in zip(("programs", "accepted", "operations"), least, (got["programs"], got["accepted"], got["hard"] + got["soft"])):
            if m < int(n):
                broken.append(f"{root} {target}: {m} {what} where at least {n} are expected")
    rows, listed = places(runs), a.gate / "refused.txt"
    if a.write:
        if broken:
            raise SystemExit("\n".join(broken))
        listed.write_text("".join("\t".join((*key, str(len(at)))) + "\n" for key, (at, _) in sorted(rows.items())))
    new, gone = compare(rows, load(listed))
    print("## Checked operations of the source against the first IR text (report only)\n")
    if broken:
        print(f"**This report is not whole:** {len(broken)} faults of the run itself.\n")
        print("\n".join(f"- {line}" for line in broken[:SHOWN]) + "\n")
    print("\n".join(table(["programs", "target", "read", "must not compile", "functions accepted", "refused", "without a source", "operations matched", "not decided"],
          [[f"`{root}`", target, c["programs"], c["without a text"], c["accepted"], c["refused"], c["nosource"], c["hard"] + c["soft"], c["constant-untested"] + c["unchecked"]]
           for (root, target, *_), c in zip(roots, sums)])))
    if new:
        print(f"### New refusals: {len(new)}\n")
        print("A check of the source has no instruction, or an instruction that traps has no place in the source. It is no proof of a fault: read the source line and the IR.\n")
        print("\n".join(refusals(new)))
    else:
        print("No new refusal.\n")
    if gone and not broken:
        print(f"### Listed refusals that are gone: {len(gone)}\n")
        print("\n".join(table(["function", "reason", "fault", "file", "places listed", "places now"],
              [[f"`{k[0]}`", *k[1:], n, len(rows.get(k, ((),))[0])] for k, n in sorted(gone.items())])))
    old = {k: v for k, v in rows.items() if k not in new}
    if old:
        print(f"### Refusals that the list has: {len(old)}\n")
        print("\n".join(refusals(old)))
    raise SystemExit(2 if broken else 0)


def survey(a):
    tests = a.tree / "tests/conformance"
    run = sorted((tests / "run").glob("*.stv"), key=lambda f: hashlib.sha256(f.name.encode()).hexdigest())[: a.run]
    programs = [p.resolve() for p in a.programs] or [*sorted((tests / "std").glob("*.stv")), *run]
    with ThreadPoolExecutor(a.jobs) as pool:
        done = list(zip(programs, pool.map(lambda p: one(a, p, a.target), programs)))
    runs = [(p.name, v) for p, v in done if v is not None]
    sums, planted, names, broken = collections.Counter(), collections.Counter(), collections.defaultdict(set), 0
    for name, v in runs:
        sums.update(v.total)
        planted.update(v.planted)
        for kind, l in (("accepted", v.accepted), ("without a source", v.silent)):
            names[kind].update((name, *x) if x[0].startswith("main.") else x for x in l)
        for line in v.broken:
            broken += 1
            print(f"broken {name}: {line}", file=sys.stderr)
        for line in v.through:
            print(f"a planted fault is accepted: {name}: {line}")
    print(f"{len(runs)} programs, {len(done) - len(runs)} without a text")
    print(dict(sums))
    if a.plant:
        print("planted", dict(planted))
    else:
        print("different functions:", ", ".join(f"{len(l)} {kind}" for kind, l in names.items()))
        print("\n".join(refusals(places(runs))))
    raise SystemExit(2 if broken else 0)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("stave")
    p.add_argument("srcops")
    p.add_argument("tree", type=Path)
    p.add_argument("programs", nargs="*", type=Path)
    p.add_argument("--gate", type=Path, help="run roots.txt of this directory and say as markdown what differs from its refused.txt")
    p.add_argument("--write", action="store_true", help="with --gate: write refused.txt from this run")
    p.add_argument("--target", default="x86_64-linux")
    p.add_argument("--run", type=int, default=100, help="how many programs of tests/conformance/run, chosen by the hash of the name")
    p.add_argument("--plant", type=int, default=0, help="plant every n-th fault in place of a check")
    p.add_argument("--jobs", type=int, default=4)
    a = p.parse_args()
    a.stave, a.srcops, a.tree = Path(a.stave).resolve(), Path(a.srcops).resolve(), a.tree.resolve()
    if a.gate:
        a.gate = a.gate.resolve()
        gate(a)
    survey(a)


if __name__ == "__main__":
    main()
