#!/usr/bin/env python3
import argparse
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

DUMPED = ("lir", "ir", "opt", "late")
LEVELS = (*DUMPED, "tidy", "load", "loops", "load2", "scalar2")
NOTES = (b"irrun: held: ", b"irrun: changed behind a shared reference: ", b"irrun: aimed: ", b"irrun: entered by an indirect call: ",
         b"irrun: housed: ", b"irrun: a reference without its place: ", b"irrun: a private slot is touched by another name: ",
         b"irrun: the outside gets a place in a private slot: ", b"irrun: the outside changed a private slot: ",
         b"irrun: the outside goes past the regions it may know: ", b"irrun: worded: ",
         b"irrun: the word of the call-site store is not where the store puts it: ", b"irrun: the word of the call-site store is read under another name: ",
         b"irrun: the word of the call-site store is written under another name: ", b"irrun: the outside gets the place of the word of the call-site store: ",
         b"irrun: the outside may use the word of the call-site store: ", b"irrun: an indirect call enters a function whose address the text never takes: ")
BAD = ("differs", "wrong", "types", "changed behind a shared reference", "entered by an indirect call", "a reference without its place",
       "a private slot is touched by another name", "the outside gets a place in a private slot", "the outside changed a private slot",
       "the outside goes past the regions it may know", "the word of the call-site store is not where the store puts it",
       "the word of the call-site store is read under another name", "the word of the call-site store is written under another name",
       "the outside gets the place of the word of the call-site store", "the outside may use the word of the call-site store",
       "an indirect call enters a function whose address the text never takes")
UNPLANNED = ("no function that stores or reads it was entered", "no call-site store")
RUNNERS = {"x86_64": [], "aarch64": ["qemu-aarch64"], "wasm32": ["node", os.path.join(os.path.dirname(os.path.abspath(__file__)), "wasm.js")]}


def run(command, limit, **options):
    try:
        return subprocess.run(command, capture_output=True, stdin=subprocess.DEVNULL, timeout=limit, **options)
    except subprocess.TimeoutExpired:
        return None


def header(root):
    main = os.path.join(root, "src/main.stv") if os.path.isdir(root) else root
    with open(main, encoding="utf-8", errors="replace") as f:
        words = [w for line in f if line.startswith("//~ ARGS ") for w in line.split()[2:]]
    return [w for w in words if w != "--release" and not w.startswith("--suggest")]


def split(meaning):
    lines = meaning.stderr.split(b"\n")
    notes = [line.decode("utf-8", "replace") for line in lines if line.startswith(NOTES)]
    return b"\n".join(line for line in lines if not line.startswith(NOTES)), notes


def linear(native, meaning, said):
    if said.startswith("returned "):
        if native.returncode != 0:
            return "differs", f"{said}, compiled program {native.returncode}"
        return "equal" if said.startswith(("returned (", "returned 0 ")) else "unseen", said
    if said.startswith("trap "):
        kind, place = re.match(r"trap (\w+) at (.*) \(\d+ steps", said).groups()
        reports = [f"panic: {kind} at {p} (thread".encode() for p in (place, "<unknown>:0:0 in <unknown>")]
        if native.returncode != 101 or not native.stderr.startswith(tuple(reports)):
            return "differs", f"{said}, compiled program {native.returncode}"
        return "equal", said
    if not said.startswith("stopped "):
        return said.split(" ")[0], said
    ours, theirs = (x.partition(b"\n") for x in (meaning.stderr[: meaning.stderr.rfind(b"irrun: ")], native.stderr))
    lost = b" at <unknown>:0:0 in <unknown> (thread"
    same = ours[0] == theirs[0] or lost in theirs[0] and ours[0].split(b" at ")[0] == theirs[0].split(b" at ")[0]
    trace = [re.sub(rb"(?m)^(  \w+) .* in .*$", rb"\1", x[2]) if lost in theirs[0] else x[2] for x in (ours, theirs)]
    if native.returncode != 101 or not same or trace[0] != trace[1] or not ours[0].startswith(b"panic: "):
        return "differs", f"{said}, compiled program {native.returncode} {theirs[0].decode('utf-8', 'replace')}"
    return "equal", said


def verdict(native, meaning, wasm):
    meaning.stderr, _ = split(meaning)
    lines = meaning.stderr.split(b"\n")
    last = [line for line in lines if line.startswith(b"irrun: ")]
    if not last:
        return "crash", str(meaning.returncode)
    said = last[-1].decode("utf-8", "replace")[7:]
    if wasm:
        return linear(native, meaning, said)
    printed = meaning.stderr[: meaning.stderr.rfind(b"irrun: ")]
    if said.startswith("exit "):
        if int(said.split()[1]) != native.returncode:
            return "differs", f"{said}, compiled program {native.returncode}"
        if meaning.stdout != native.stdout or printed != native.stderr:
            return "differs", "output"
        return "equal", said
    if said.startswith("trap "):
        kind, place = re.match(r"trap (\w+) at (.*) \(\d+ steps", said).groups()
        report = printed + f"panic: {kind} at {place} (thread".encode()
        if native.returncode != 101 or meaning.stdout != native.stdout or not native.stderr.startswith(report):
            return "differs", f"{said}, compiled program {native.returncode}"
        return "equal", said
    return said.split(" ")[0], said


def compare(options, root):
    with tempfile.TemporaryDirectory() as work:
        binary = os.path.join(work, "program")
        levels = options.levels.split(",")
        build = [options.compiler, "build", root, "-o", binary, "--target", options.target, *header(root)]
        phases = [level for level in levels if level not in DUMPED]
        dumps = [level for level in levels if level in DUMPED]
        if phases:
            dumps = [*dict.fromkeys([*dumps, "ir", "off"])]
        text = [options.compiler, "check", root, "--dump=" + ",".join(dumps), "--dump-dir", work, "--target", options.target, *header(root)]
        if options.release:
            build.append("--release")
            text.append("--release")
        built = run(build, options.limit)
        if built is None or built.returncode != 0:
            return [(root, "-", "unbuilt", "")]
        dumped = run(text, options.limit)
        if dumped is None or dumped.returncode != 0:
            return [(root, "-", "undumped", "")]
        for phase in phases:
            printed = run([options.compiler, "ir", "opt", "--dump-phase=" + phase, "--off", os.path.join(work, "off.txt"), os.path.join(work, "ir.txt")], options.limit)
            if printed is None or printed.returncode != 0:
                return [(root, phase, "undumped", "")]
            with open(os.path.join(work, phase + ".txt"), "wb") as f:
                f.write(printed.stdout)
        arch = re.split(r"[-+]", options.target)[0]
        native = run([*RUNNERS[arch], binary], options.limit, cwd=work, env=dict(PATH="/usr/local/bin:/usr/bin:/bin") if RUNNERS[arch] else {})
        if native is None:
            return [(root, "-", "endless", "")]
        rows = []
        for level in levels:
            here = [option for at, _, option in (x.partition("=") for x in options.at) if at == level]
            meaning = run([options.irrun, *options.option, *here, os.path.join(work, level + ".txt")], options.limit)
            for note in [] if meaning is None else split(meaning)[1]:
                rows.append((root, level, *note.removeprefix("irrun: ").split(": ", 1)))
            rows.append((root, level, *(("timeout", "") if meaning is None else verdict(native, meaning, arch == "wasm32"))))
        return rows


def main():
    parser = argparse.ArgumentParser(description="run programs compiled and through the meaning of their IR text, and compare")
    parser.add_argument("--compiler", required=True)
    parser.add_argument("--irrun", required=True)
    parser.add_argument("--target", default="x86_64-linux")
    parser.add_argument("--levels", default="lir,ir")
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--limit", type=float, default=60)
    parser.add_argument("--option", action="append", default=[], help="an option for irrun, such as --option=--types")
    parser.add_argument("--at", action="append", default=[], metavar="LEVEL=OPTION", help="an option for irrun on the texts of one level only")
    parser.add_argument("--least", type=int, default=1, help="exit 3 unless this many runs gave a result on both sides")
    parser.add_argument("roots", nargs="+")
    options = parser.parse_args()
    if any(level not in LEVELS for level in options.levels.split(",")):
        parser.error("levels are " + ", ".join(LEVELS))
    if not options.release and any(level not in ("lir", "ir") for level in options.levels.split(",")):
        parser.error("only a release build has the levels behind ir")
    count = {}
    held, aimed, housed, worded, idle, blind = [0, 0, 0, 0], [0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], 0, 0
    with ThreadPoolExecutor(options.jobs) as pool:
        for rows in pool.map(lambda root: compare(options, root), options.roots):
            for root, level, result, detail in rows:
                if result == "held":
                    held = [a + int(b) for a, b in zip(held, re.findall(r"\d+", detail))]
                    continue
                if result == "aimed":
                    aimed = [a + int(b) for a, b in zip(aimed, re.findall(r"\d+", detail))]
                    continue
                if result == "housed":
                    housed = [a + int(b) for a, b in zip(housed, re.findall(r"\d+", detail))]
                    continue
                if result == "worded":
                    worded = [a + int(b) for a, b in zip(worded, re.findall(r"\d+", detail))]
                    if detail.startswith("0 states "):
                        why = detail.partition(" found, ")[2].removeprefix("unsupported: ")
                        idle += 1
                        blind += not options.target.startswith("wasm32") and why not in UNPLANNED
                        print("idle", level, root, why, sep="\t")
                    continue
                count[result] = count.get(result, 0) + 1
                if result != "equal":
                    print("bad" if result in BAD else "none", result, level, root, detail, sep="\t")
    if any(held):
        print("held: {} entered shared references, {} integers read behind one, {} of them again, {} changed".format(*held))
    if any(aimed):
        print("aimed: {} indirect calls, {} closed functions entered by one".format(*aimed))
    if any(housed):
        print("housed: {} references entered, {} private slots, {} steps beside one, {} questions beside one, {} ranges of the outside, {} found".format(*housed))
    if any(worded) or idle:
        print("worded: {} states that need the word in its place, {} steps that may not touch it, {} of them questions, {} indirect calls, {} found, {} texts not watched, {} of them for want of a plan".format(*worded, idle, blind))
    print(", ".join(f"{n} {result}" for result, n in sorted(count.items())))
    bad = sum(count.get(result, 0) for result in BAD)
    if count.get("equal", 0) + bad < options.least:
        print(f"only {count.get('equal', 0) + bad} runs gave a result on both sides, {options.least} are asked for")
        sys.exit(3)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
