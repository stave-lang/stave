#!/usr/bin/env python3
import argparse
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

import copies

STEPS = (("calls1", "inline1"), ("clean1", "clean1"), ("calls", "inline"), ("arms", "clean"), ("base", "opt"))


def run(command, **options):
    return subprocess.run(command, capture_output=True, timeout=300, **options)


def written(path, text):
    with open(path, "wb") as f:
        f.write(text)
    return path


def read(path):
    with open(path, "rb") as f:
        return f.read()


def lowered(compiler, case, release, work):
    dumps = os.path.dirname(case)
    lib = "_lib_kinds" if os.path.basename(case).startswith(copies.KINDS) else "_lib"
    command = [compiler, "check", os.path.join(case, "input"), "--target", "x86_64-linux", *(["--release"] if release else []),
               "--dump=lir,ir", "--dump-dir", work]
    run(command, env={**os.environ, "STAVE_STD_DIR": os.path.join(dumps, lib)})
    return os.path.join(work, "lir.txt"), os.path.join(work, "ir.txt")


def optimized(compiler, given, work, limits):
    steps = STEPS[2:] if "rounds=1" in limits else STEPS
    out = [given]
    for _, name in steps:
        done = run([compiler, "ir", "opt", *([] if name == "opt" else ["--dump-phase=" + name]), *limits, given])
        out.append(written(os.path.join(work, name + ".txt"), done.stdout))
    return tuple(step for step, _ in steps), out


def chain(options, path, work):
    full = os.path.join(options.tree, path)
    case, name = os.path.split(full)
    if name == "output.ir":
        given = os.path.join(case, "input.ir")
        limits = []
        if os.path.exists(os.path.join(case, "limits")):
            limits = [w for line in read(os.path.join(case, "limits")).decode().splitlines() if line for w in ("--limit", line)]
        if os.path.exists(os.path.join(case, "passes")):
            passes = read(os.path.join(case, "passes")).decode().strip()
            done = run([options.compiler, "ir", "opt", "--passes=" + passes, *limits, given])
            return ("base",), [given, written(os.path.join(work, "opt.txt"), done.stdout)]
        return optimized(options.compiler, given, work, limits)
    lir, ir = lowered(options.compiler, case, ".release." in name, work)
    if name.startswith("ir."):
        return ("elide",), [lir, ir]
    done = run([options.compiler, "ir", "opt", "--passes=base", ir])
    return ("base",), [ir, written(os.path.join(work, "opt.txt"), done.stdout)]


def look(options, row):
    path = row[1]
    full = os.path.join(options.tree, path)
    if not os.path.exists(full):
        return [row[0], path, *row[2:]], "the file is gone"
    golden = read(full)
    with tempfile.TemporaryDirectory() as work:
        steps, texts = chain(options, path, work)
        if read(texts[-1]) != golden:
            return [row[0], path, *row[2:]], "the compiler makes another text"
        said = run([options.irproof, ",".join(steps), "--name", path, *texts]).stdout.decode()
        refused = []
        for line in said.splitlines():
            part = line.split("\t")
            if part[0] == "refused":
                refused.append(f"{part[2]} ({part[3]}, {part[4]})")
        planted = accepted = differ = 0
        for step, a, b in zip(steps, texts, texts[1:]):
            out = run([options.irproof, "spoil", "--quiet", "1", step, a, b]).stdout.decode()
            found = re.search(r" functions, (\d+) faults .* (\d+) no longer a well-formed text, (\d+) accepted .* (\d+) of them differ", out)
            if found:
                planted += int(found[1]) - int(found[3])
                accepted += int(found[3])
                differ += int(found[4])
    text = re.sub(r" Refused: .*", "", row[6])
    state = row[0]
    fault = f"{differ} changes that run in another way are accepted" if differ else None
    if refused:
        state, text = "refused", f"{text} Refused: {', '.join(refused)}."
    elif state == "refused":
        fault = fault or "no function is refused any more: a person has to say what the text guards"
    return [state, path, str(len(golden)), "+".join(steps), str(planted), str(accepted), text], fault


def main():
    parser = argparse.ArgumentParser(description="measure again what the checkers say about every golden text they could replace")
    parser.add_argument("--compiler", required=True)
    parser.add_argument("--irproof", required=True)
    parser.add_argument("--tree", required=True)
    parser.add_argument("--list", required=True)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    with open(options.list, encoding="utf-8") as f:
        head, *rows = [line.rstrip("\n").split("\t") for line in f]
    with ThreadPoolExecutor(options.jobs) as pool:
        done = list(pool.map(lambda row: look(options, row), rows))
    count = {}
    faults = moved = 0
    for old, (new, fault) in zip(rows, done):
        count[new[0]] = count.get(new[0], 0) + 1
        if fault:
            faults += 1
            print(f"WRONG\t{new[1]}\t{fault}")
        elif old != new:
            moved += 1
            print(f"moved\t{new[1]}\t{' '.join(old[:1] + old[2:6])} -> {' '.join(new[:1] + new[2:6])}")
    if options.write and not faults:
        with open(options.list, "w", encoding="utf-8") as f:
            f.writelines("\t".join(row) + "\n" for row in [head, *(new for new, _ in done)])
    print(f"{len(rows)} texts: {', '.join(f'{n} {state}' for state, n in count.items())}; {moved} moved, {faults} faults")
    sys.exit(1 if faults else 0)


if __name__ == "__main__":
    main()
