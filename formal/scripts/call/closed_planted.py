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


def mapped(path):
    out = {}
    with open(path) as f:
        for i, line in enumerate(f.read().splitlines(keepends=True)):
            if line.startswith("fn "):
                _, _, name, _, lo, hi, *_ = line.split()
                out[name] = here = {"lo": int(lo[3:-1], 16), "hi": int(hi[2:-1], 16), "calls": {}}
            elif line.startswith("reloc "):
                _, at, kind, to, _ = line.split()
                if kind == "a64_branch26":
                    here["calls"][int(at, 16)] = (to, i)
    return out


def macos_cases(inputs, run, want, copy):
    given = "runtime.panic.trap"
    wide = ["--rows"] + [w for name in ("std.vec.grow_buf", "std.vec.oom", "runtime.panic.user_site") for w in ("--fn", name)]
    fns, base = mapped(inputs[inputs.index("--map") + 1]), int(inputs[inputs.index("--base") + 1], 16)
    with open(inputs[inputs.index("--stubs") + 1]) as f:
        stubs = {line.split()[2]: int(line.split()[1], 16) for line in f if line.startswith("stub ")}
    under, todo = [given], [given]
    while todo:
        for to, _ in fns[todo.pop()]["calls"].values():
            if to in fns and to not in under:
                under.append(to)
                todo.append(to)

    code, text = run({}, wide)
    want("macos_unchanged", code == 0 and row(text, "std.vec.grow_buf") == "closed-above" and "needs a premise" not in text and
         "given C function write " in text and "above a function that needs such a premise 0\n" in text, text)

    def planted(at, word):
        path = copy("--code", "text_planted.bin")
        with open(path, "r+b") as f:
            f.seek(at)
            f.write((word & 0xFFFFFFFF).to_bytes(4, "little"))
        return path

    def branch(at, to, link=1 << 31):
        return link | 0x14000000 | (to - base - at) // 4 & 0x3FFFFFF

    def free(name):
        return next(at for at in range(4, fns[name]["hi"] - fns[name]["lo"], 4) if at not in fns[name]["calls"]) + fns[name]["lo"]

    for name, place, word, why in (("given_writes_x18", given, 0xAA0003F2, "names x18"), ("callee_of_given_writes_x28", under[-1], 0xAA0003FC, "writes x28"),
                                   ("given_has_svc", given, 0xD4001001, "is svc"), ("callee_of_given_reads_tpidr_el0", under[-1], 0xD53BD049, "names tpidr_el0"),
                                   ("callee_of_given_xpaci_x18", under[-1], 0xDAC143F2, "names x18")):
        code, text = run({"--code": planted(free(place), word)}, wide)
        want(name, code == 0 and re.search(rf"^needs a premise: {re.escape(given)} reaches {re.escape(place)}, where the instruction at 0x[0-9a-f]+ {why}", text, re.M)
             and re.search(r"^above a function that needs such a premise [1-9]", text, re.M), text)

    caller = next(name for name in under if any(to == "write" for to, _ in fns[name]["calls"].values()))
    off, line = next((off, line) for off, (to, line) in fns[caller]["calls"].items() if to == "write")
    at = fns[caller]["lo"] + off
    other = next(name for name in stubs if all(to != name for to, _ in fns[caller]["calls"].values()))
    path = copy("--map", "map_planted.txt")
    with open(path) as f:
        lines = f.read().splitlines(keepends=True)
    lines[line] = lines[line].replace(" write ", f" {other} ")
    with open(path, "w") as f:
        f.writelines(lines)
    code, text = run({"--map": path, "--code": planted(at, branch(at, stubs[other]))}, wide)
    want("given_calls_another_c_function", code == 2 and f"{caller}: the code calls the C function {other}, the IR calls" in text, text)

    code, text = run({"--code": planted(at, branch(at, base))}, wide)
    want("given_c_call_into_the_text", code == 2 and "leads into the text" in text and "the map says the C function write" in text, text)

    for name, link in (("given_calls_a_stub_without_a_line", 1 << 31), ("given_jumps_to_a_stub_without_a_line", 0)):
        code, text = run({"--code": planted(free(given), branch(free(given), stubs["write"], link))}, wide)
        want(name, code == 2 and f"{given}: the branch at" in text and "the map names no function for it" in text, text)

    code, text = run({}, wide)
    unreached = next(name for name in stubs if f"given C function {name} " not in text)
    code, text = run({}, wide + ["--also", unreached, "--also", "write"])
    want("also_a_c_function", code == 0 and f"listed {unreached}: a C function that no given function reaches" in text and "listed write:" not in text, text)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("machine", choices=("x64", "a64"))
    ap.add_argument("closeset")
    ap.add_argument("stave")
    ap.add_argument("out")
    ap.add_argument("--macos", action="store_true")
    args = ap.parse_args()
    if args.macos and args.machine != "a64":
        ap.error("--macos goes with a64")
    corpus = load(args.machine)
    corpus.build(args.stave, os.path.join(HERE, "call_suite.stv"), args.out, False, *(["aarch64-macos"] if args.macos else []))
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

    if args.macos:
        macos_cases(inputs, run, want, copy)
        sys.exit("closed_planted: " + ", ".join(failed) if failed else 0)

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
