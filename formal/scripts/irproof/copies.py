#!/usr/bin/env python3
import argparse
import os
import subprocess
import sys
import tempfile

BESIDE = {
    "ir.txt": ("lir.txt", b" lowered", b" checked"),
    "ir.release.txt": ("ir.txt", b" debug ", b" release "),
    "opt.release.txt": ("ir.release.txt", b" checked", b" opt"),
}
KINDS = ("kinds_", "mir_", "flow_", "ir_drop_flags")


def derived(text, old, new):
    head, mark, rest = text.partition(b"\n")
    if not mark or not head.startswith(b"stave.ir ") or head.count(old) != 1:
        return None
    return head.replace(old, new) + mark + rest


def made(compiler, case, name, work):
    dumps = os.path.dirname(case)
    lib = "_lib_kinds" if os.path.basename(case).startswith(KINDS) else "_lib"
    environment = {**os.environ, "STAVE_STD_DIR": os.path.join(dumps, lib)}
    release = ["--release"] if ".release." in name else []
    command = [compiler, "check", os.path.join(case, "input"), "--target", "x86_64-linux", *release, "--dump=ir", "--dump-dir", work]
    subprocess.run(command, env=environment, capture_output=True, timeout=300)
    text = os.path.join(work, "ir.txt")
    if name.startswith("opt."):
        done = subprocess.run([compiler, "ir", "opt", "--passes=base", text], capture_output=True, timeout=300)
        return done.stdout
    with open(text, "rb") as f:
        return f.read()


def main():
    parser = argparse.ArgumentParser(description="show that a golden text listed as a copy adds only another first line to the text beside it")
    parser.add_argument("--compiler", required=True)
    parser.add_argument("--tree", required=True)
    parser.add_argument("--list", required=True)
    options = parser.parse_args()
    with open(options.list, encoding="utf-8") as f:
        rows = [line.rstrip("\n").split("\t") for line in f][1:]
    states = {row[1]: row[0] for row in rows}
    bad = there = 0
    copies = [path for path, state in states.items() if state == "copy"]

    def wrong(path, why):
        nonlocal bad
        bad += 1
        print(f"WRONG\t{path}\t{why}")

    for path in copies:
        case, name = os.path.split(os.path.join(options.tree, path))
        neighbour, old, new = BESIDE[name]
        beside = os.path.join(os.path.dirname(path), neighbour)
        if states.get(beside) == "copy":
            wrong(path, f"{neighbour} is a copy too")
            continue
        with open(os.path.join(case, neighbour), "rb") as f:
            text = f.read()
        want = derived(text, old, new)
        if want is None:
            wrong(path, f"the first line of {neighbour} is not the one of a text")
            continue
        if os.path.exists(os.path.join(case, name)):
            there += 1
            with open(os.path.join(case, name), "rb") as f:
                if f.read() != want:
                    wrong(path, f"it differs from {neighbour} in more than the first line")
        with tempfile.TemporaryDirectory() as work:
            have = made(options.compiler, case, name, work)
        if have != want:
            wrong(path, f"the compiler does not make {neighbour} with another first line")
        if states.get(beside) not in (None, "alone"):
            print(f"needs\t{path}\t{beside} has to stay while this one is gone")
    print(f"{len(copies)} copies, {there} of them still there, {bad} faults")
    sys.exit(1 if bad or not copies else 0)


if __name__ == "__main__":
    main()
