#!/usr/bin/env python3
import argparse
import importlib.util
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def load(machine):
    spec = importlib.util.spec_from_file_location("corpus", os.path.join(HERE, "..", machine + "leaf", "corpus.py"))
    corpus = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(corpus)
    return corpus


def row(text, name):
    m = re.search(rf"^(closed|closed-above|open|refuse) {re.escape(name)} ", text, re.M)
    return m[1] if m else None


def signed_high(machine, code):
    if machine == "x64":
        for i in range(len(code) - 2):
            if code[i] in (0x48, 0x49) and code[i + 1] == 0xF7 and 0xE0 <= code[i + 2] <= 0xE7:
                return code[:i + 2] + bytes([code[i + 2] | 8]) + code[i + 3:]
        return None
    for i in range(0, len(code) - 3, 4):
        w = int.from_bytes(code[i:i + 4], "little")
        if w & 0xFFE0FC00 == 0x9BC07C00:
            return code[:i] + (w & ~(1 << 23)).to_bytes(4, "little") + code[i + 4:]
    return None


def low_for_high(machine, code):
    if machine == "x64":
        for i in range(len(code) - 2):
            if code[i] in (0x48, 0x49) and code[i + 1] == 0xF7 and 0xE0 <= code[i + 2] <= 0xE7:
                for j in range(i + 3, min(i + 16, len(code) - 3)):
                    if code[j] == 0x48 and code[j + 1] == 0x89 and code[j + 2] & 0xF8 == 0x50:
                        return code[:j + 2] + bytes([code[j + 2] & 0xC7]) + code[j + 3:]
        return None
    for i in range(0, len(code) - 3, 4):
        w = int.from_bytes(code[i:i + 4], "little")
        if w & 0xFFE0FC00 == 0x9BC07C00:
            return code[:i] + (w & ~0x00E00000).to_bytes(4, "little") + code[i + 4:]
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("machine", choices=("x64", "a64"))
    ap.add_argument("closeset")
    ap.add_argument("stave")
    ap.add_argument("out")
    args = ap.parse_args()
    corpus = load(args.machine)
    corpus.build(args.stave, os.path.join(HERE, "call_suite.stv"), args.out, False)
    inputs = corpus.prepare(args.out)
    even, odd, leaf = "main.call_even", "main.call_odd", "runtime.panic.trap"
    pair = ["--rows", "--fn", even, "--fn", odd]
    failed = []

    def run(changed, extra):
        words = [changed.get(k, w) for k, w in zip([None] + inputs[:-1], inputs)]
        r = subprocess.run([args.closeset, args.machine] + words + extra, capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr

    def want(name, ok, text):
        print(f"{'ok' if ok else 'FAILED'} {name}", flush=True)
        if not ok:
            failed.append(name)
            print(text[-2000:])

    def copy(option, suffix):
        path = os.path.join(args.out, suffix)
        shutil.copy(inputs[inputs.index(option) + 1], path)
        return path

    code, text = run({}, pair)
    want("unchanged", code == 0 and row(text, even) == "closed" and row(text, odd) == "closed", text)

    code, text = run({}, ["--rows", "--fn", even])
    want("callee_outside", code == 0 and row(text, even) == "open", text)

    code, text = run({}, ["--rows", "--fn", even, "--also", odd])
    want("callee_given", code == 0 and row(text, even) == "closed-above" and f"given {odd} " in text, text)

    code, text = run({}, ["--rows", "--fn", even, "--ask", odd])
    want("callee_asked", code == 0 and row(text, even) == "open" and f"ask {odd}: +1 functions" in text, text)

    path = copy("--map", "map_planted.txt")
    with open(path) as f:
        lines = f.read().splitlines(keepends=True)
    at = next(i for i, l in enumerate(lines) if re.match(rf"fn @\d+ {re.escape(odd)} ", l))
    lo, hi = (int(x, 16) for x in re.search(r"text \[0x([0-9a-f]+), 0x([0-9a-f]+)\)", lines[at]).groups())

    planted = copy("--code", "text_planted.bin")
    with open(planted, "r+b") as f:
        f.seek(lo)
        f.write(bytes(hi - lo))
    code, text = run({"--code": planted}, pair)
    want("callee_changed", code == 0 and row(text, odd) == "refuse" and row(text, even) == "open", text)

    with open(path, "w") as f:
        f.writelines(lines[:at] + [lines[at].replace(odd, even + "x", 1)] + lines[at + 1:])
    code, text = run({"--map": path}, pair)
    want("map_of_another_program", code == 2, text)

    size = os.path.getsize(inputs[inputs.index("--code") + 1])
    with open(path, "w") as f:
        f.writelines(lines[:at] + [lines[at].replace(f"0x{hi:x})", f"0x{size + 64:x})", 1)] + lines[at + 1:])
    code, text = run({"--map": path}, pair)
    want("callee_past_the_code", code == 2 or row(text, odd) == "refuse" and row(text, even) != "closed", text)

    alone = "runtime.block.me"
    code, text = run({}, ["--rows", "--fn", alone])
    want("leaf_unchanged", code == 0 and row(text, alone) == "closed", text)
    first = next(i for i, l in enumerate(lines) if re.match(rf"fn @\d+ {re.escape(alone)} ", l))
    first += next(i for i, l in enumerate(lines[first:]) if l.startswith("frame "))
    larger = re.sub(r"frame (\d+) locals (\d+)", lambda m: f"frame {int(m[1]) + 4080} locals {int(m[2]) + 4080}", lines[first])
    with open(path, "w") as f:
        f.writelines(lines[:first] + [larger] + lines[first + 1:])
    code, text = run({"--map": path}, ["--rows", "--fn", alone])
    want("leaf_frame_larger", larger != lines[first] and code == 0 and row(text, alone) == "refuse", text)

    table = os.path.join(args.out, "table_planted.txt")
    with open(table, "w") as f:
        f.write("stub 0x10 stack_overflow\n")
    code, text = run({}, pair + ["--trap-table", table])
    want("overflow_without_site", code == 2, text)

    grow = "std.vec.grow_buf"
    wide = ["--rows", "--fn", grow, "--fn", "std.vec.oom", "--fn", "runtime.panic.user_site"]
    code, text = run({}, wide)
    want("wide_unchanged", code == 0 and row(text, grow) == "closed-above", text)
    at = next(i for i, l in enumerate(lines) if re.match(rf"fn @\d+ {re.escape(grow)} ", l))
    lo, hi = (int(x, 16) for x in re.search(r"text \[0x([0-9a-f]+), 0x([0-9a-f]+)\)", lines[at]).groups())
    with open(inputs[inputs.index("--code") + 1], "rb") as f:
        whole = f.read()
    for name, change in (("wide_signed", signed_high), ("wide_low_half", low_for_high)):
        body = change(args.machine, whole[lo:hi])
        if body is None:
            want(name, False, f"no wide product in {grow}")
            continue
        with open(planted, "wb") as f:
            f.write(whole[:lo] + body + whole[hi:])
        code, text = run({"--code": planted}, wide)
        want(name, code == 0 and row(text, grow) == "refuse", text)

    caller = "std.vec.oom"
    with open(inputs[inputs.index("--map") + 1]) as f:
        present = re.search(rf"^fn @\d+ {re.escape(caller)} ", f.read(), re.M)
    if present:
        code, text = run({}, ["--rows", "--bare", "--fn", caller, "--fn", "runtime.panic.user_site"])
        want("list_left_out", code == 0 and row(text, caller) == "open" and f"given {leaf} " not in text, text)
    else:
        print(f"not run: list_left_out, no {caller} in the suite")
    if failed:
        sys.exit("closed_planted: " + ", ".join(failed))


if __name__ == "__main__":
    main()
