#!/usr/bin/env python3
import argparse
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
RUN = os.path.join(ROOT, "tests/conformance/run")
SAME_CPU = {
    "x86_64-windows": {"x86_64-linux", "x86_64-linux-v2"},
    "aarch64-windows": {"aarch64-linux"},
}
OTHER_TEXT = {
    ("aarch64-windows", "fault_signal_misaligned"): {" (thread 0), address 0x": " (thread 0), address unknown, pc 0x"},
}
ESCAPES = {"\\\\": "\\", '\\"': '"', "\\n": "\n", "\\t": "\t"}


def entries(top):
    for name in sorted(os.listdir(top)):
        path = os.path.join(top, name)
        if name[0] in "._":
            continue
        if os.path.isdir(path):
            if os.path.exists(os.path.join(path, "stave.toml")):
                yield path
            else:
                yield from entries(path)
        elif name.endswith(".stv"):
            yield path


def spec(path):
    package = os.path.isdir(path)
    source = path
    if package:
        source = os.path.join(path, "src/main.stv")
        if not os.path.exists(source):
            source = os.path.join(path, "src/lib.stv")
    text = open(source, encoding="utf-8", errors="surrogateescape").read()
    s = {"path": path, "package": package, "code": None, "out": None, "err": [], "targets": [], "args": [], "skip": ""}
    if package and source.endswith("lib.stv"):
        s["skip"] = "is a library"
    for word, rest in re.findall(r"//~\^* ?([A-Z-]+) ?(.*)$", text, re.M):
        rest = rest.strip()
        if word == "EXIT":
            s["code"] = int(rest)
        elif word == "STDOUT":
            s["out"] = os.path.join(os.path.dirname(source), rest)
        elif word == "STDERR-CONTAINS":
            s["err"].append(re.sub(r'\\[\\"nt]', lambda m: ESCAPES[m.group(0)], rest[1:-1]))
        elif word == "TARGET":
            s["targets"].append(rest)
        elif word == "ARGS":
            s["args"] = rest.split()
        elif word in ("CHECK-ONLY", "PARSE-ONLY"):
            s["skip"] = "is checked, not built"
        elif word == "ERROR" or (word == "NOLOC" and rest.startswith("ERROR")):
            s["skip"] = "is meant to be refused"
    if package:
        for name, key in (("expected.exit", "code"), ("expected.stdout", "out")):
            file = os.path.join(path, name)
            if os.path.exists(file):
                s[key] = file if key == "out" else int(open(file).read())
    if not s["skip"] and s["code"] is None and s["out"] is None and not s["err"]:
        s["skip"] = "states no result"
    return s


def first_error(log):
    lines = [line for line in log.splitlines() if line.strip()]
    for line in lines:
        if "error" in line.lower():
            return line.strip()[:300]
    return lines[-1].strip()[:300] if lines else "no message"


def one(s, mode, opts):
    name = os.path.relpath(s["path"], RUN).removesuffix(".stv").replace(os.sep, "+")
    label = f"{name}.{mode}"
    skip = s["skip"]
    if not skip and s["targets"] and not SAME_CPU[opts.target] & set(s["targets"]):
        skip = "names only " + ", ".join(s["targets"])
    if not skip and mode == "debug" and "--release" in s["args"]:
        skip = "asks for --release"
    if skip:
        return label, "skip", skip
    exe = os.path.join(opts.out, "run", label + ".exe")
    args = [a for a in s["args"] if a != "--release"] + (["--release"] if mode == "release" else [])
    try:
        r = subprocess.run([opts.stave, "build", s["path"], *args, "--target", opts.target, "-o", exe], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    except subprocess.TimeoutExpired:
        return label, "build", "no end after 300 seconds"
    if r.returncode != 0 or not os.path.exists(exe):
        return label, "build", first_error(r.stdout.decode(errors="replace"))
    return label, "built", ""


def expect(s, opts):
    name = os.path.relpath(s["path"], RUN).removesuffix(".stv").replace(os.sep, "+")
    base = os.path.join(opts.out, "run", name)
    other = OTHER_TEXT.get((opts.target, name), {})
    if not other.keys() <= set(s["err"]):
        sys.exit(f"corpus.py: {name} no longer wants a text that OTHER_TEXT replaces")
    open(base + ".code", "w").write(f"{s['code'] or 0}\n")
    if s["out"]:
        shutil.copyfile(s["out"], base + ".out")
    for k, text in enumerate(s["err"]):
        open(f"{base}.has{k}", "w", encoding="utf-8", newline="").write(other.get(text, text))
    if s["package"]:
        shutil.copytree(s["path"], base + ".files", dirs_exist_ok=True)


def main():
    p = argparse.ArgumentParser(description="Builds tests/conformance/run for a Windows target, for run.ps1")
    p.add_argument("stave")
    p.add_argument("target", choices=sorted(SAME_CPU))
    p.add_argument("out")
    p.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    p.add_argument("--only", default="")
    p.add_argument("--every", type=int, default=1)
    opts = p.parse_args()
    folder = os.path.join(opts.out, "run")
    if os.path.isdir(folder) and os.listdir(folder):
        sys.exit(f"corpus.py: {folder} is not empty")
    os.makedirs(folder, exist_ok=True)
    os.environ.setdefault("STAVE_STD_DIR", ROOT)
    specs = [spec(path) for path in entries(RUN) if re.search(opts.only, os.path.relpath(path, RUN))][:: opts.every]
    jobs = [(s, mode) for s in specs for mode in ("debug", "release")]
    with concurrent.futures.ThreadPoolExecutor(opts.jobs) as pool:
        results = list(pool.map(lambda j: one(j[0], j[1], opts), jobs))
    count = {"built": 0, "build": 0, "skip": 0}
    with open(os.path.join(folder, "left_out.tsv"), "w", encoding="utf-8") as left:
        for label, state, reason in results:
            count[state] += 1
            if state != "built":
                left.write(f"{label}\t{state}\t{reason}\n")
            if state == "build":
                print(f"does not build: {label}: {reason}")
    for s in specs:
        if not s["skip"]:
            expect(s, opts)
    print(f"{len(jobs)} runs: {count['built']} built, {count['build']} do not build, {count['skip']} left out")
    if count["built"] == 0:
        sys.exit(1)


main()
