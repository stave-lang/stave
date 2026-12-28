#!/usr/bin/env python3
import argparse
import concurrent.futures
import os
import re
import struct
import subprocess
import sys
import tempfile
import time

TRACE = "__stave_pc_table"
STACK = "__stave_stack_table"


def build(stave, src, target, out, extra):
    os.makedirs(out, exist_ok=True)
    cmd = [stave, "build", src, "--release", "--target", target, "-o", os.path.join(out, "bin"),
           "--dump=opt,map", "--dump-dir", out] + extra
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"irdrop: build of {src} for {target} failed ({r.returncode})\n{r.stdout[-4000:]}{r.stderr[-4000:]}")


def table(path, wanted, head):
    with open(path, "rb") as f:
        data = f.read()
    if data[:6] != b"\x7fELF\x02\x01":
        sys.exit(f"irdrop: {path} is not a little-endian ELF64 file")
    shoff = struct.unpack_from("<Q", data, 0x28)[0]
    shentsize, shnum = struct.unpack_from("<HH", data, 0x3A)
    headers = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shentsize) for i in range(shnum)]
    for h in headers:
        if h[1] != 2:
            continue
        strings = headers[h[6]][4]
        for name, _, _, _, value, _ in struct.iter_unpack("<IBBHQQ", data[h[4]:h[4] + h[5]]):
            end = data.index(b"\0", strings + name)
            if data[strings + name:end] != wanted.encode():
                continue
            for s in headers:
                if s[1] == 1 and s[3] <= value < s[3] + s[5]:
                    at = s[4] + value - s[3]
                    count = struct.unpack_from("<Q", data, at + head - 8)[0]
                    return data[at:at + head + 16 * count]
    sys.exit(f"irdrop: {path} has no {wanted}")


def loose(args, said):
    m = re.search(r"kept-but-not-reachable (\d+)", said)
    return args.tight and (not m or m[1] != "0")


def run(irdrop, words):
    started = time.time()
    r = subprocess.run([irdrop] + words, capture_output=True, text=True)
    for line in (r.stdout + r.stderr).splitlines():
        print(f"  {line}")
    print(f"  {words[0]} exit {r.returncode}, {time.time() - started:.1f} s", flush=True)
    return r.returncode, r.stdout


def judge(args, name, out, work):
    print(name, flush=True)
    trace = os.path.join(work, "pc_table.bin")
    stack = os.path.join(work, "stack_table.bin")
    for path, wanted, head in ((trace, TRACE, 8), (stack, STACK, 24)):
        with open(path, "wb") as f:
            f.write(table(os.path.join(out, "bin"), wanted, head))
    files = [os.path.join(out, "opt.txt"), os.path.join(out, "map.txt")]
    code, said = run(args.irdrop, ["map", "--quiet", "--table", trace, "--stack", stack] + files)
    if code == 0 and loose(args, said):
        print("  refused: a function that nothing reaches is still there")
        return 1
    if code == 0 and args.plant:
        code, _ = run(args.irdrop, ["plant", "--step", str(args.plant), "--table", trace, "--stack", stack] + files)
    return code


def sweep_one(args, src, target):
    with tempfile.TemporaryDirectory() as td:
        cmd = [args.stave, "build", src, "--release", "--target", target, "-o", os.path.join(td, "bin"),
               "--dump=opt,map", "--dump-dir", td] + args.extra
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired:
            return src, target, None, "the build took more than 120 s"
        if r.returncode != 0:
            return src, target, None, f"build exit {r.returncode}"
        words = ["map", "--quiet"]
        for flag, wanted, head in (("--table", TRACE, 8), ("--stack", STACK, 24)):
            path = os.path.join(td, wanted)
            with open(path, "wb") as f:
                f.write(table(os.path.join(td, "bin"), wanted, head))
            words += [flag, path]
        r = subprocess.run([args.irdrop] + words + [os.path.join(td, "opt.txt"), os.path.join(td, "map.txt")],
                           capture_output=True, text=True)
        return src, target, r.returncode, (r.stdout + r.stderr).strip()


def sweep(args, targets):
    judged = unbuilt = 0
    sums = [0, 0, 0, 0]
    bad = []
    with concurrent.futures.ThreadPoolExecutor(args.sweep) as pool:
        for src, target, code, said in pool.map(lambda x: sweep_one(args, *x), [(s, t) for s in args.sources for t in targets]):
            if code is None:
                unbuilt += 1
                continue
            judged += 1
            m = re.search(r"functions (\d+) kept (\d+) removed (\d+) kept-but-not-reachable (\d+)", said)
            if code != 0 or not m or loose(args, said):
                bad.append(f"{src} {target}: {said}")
            else:
                sums = [a + int(b) for a, b in zip(sums, m.groups())]
    for line in bad:
        print(line)
    print(f"{judged} programs judged, {unbuilt} not built, {len(bad)} refused; functions {sums[0]} kept {sums[1]} "
          f"removed {sums[2]} kept-but-not-reachable {sums[3]}")
    return 1 if bad else 0 if judged else 2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("sources", nargs="*")
    ap.add_argument("--irdrop", required=True)
    ap.add_argument("--stave")
    ap.add_argument("--target", action="append")
    ap.add_argument("--built", action="append", default=[])
    ap.add_argument("--plant", type=int, default=0)
    ap.add_argument("--tight", action="store_true")
    ap.add_argument("--sweep", type=int, default=0)
    ap.add_argument("--extra", action="append", default=[])
    args = ap.parse_args()
    if not args.sources and not args.built or args.sources and not args.stave:
        ap.error("give --built DIR, or --stave and a source")
    targets = args.target or ["x86_64-linux", "aarch64-linux"]
    if args.sweep:
        sys.exit(sweep(args, targets))
    worst = 0
    for d in args.built:
        with tempfile.TemporaryDirectory() as td:
            worst = max(worst, judge(args, d, d, td))
    for src in args.sources:
        for target in targets:
            with tempfile.TemporaryDirectory() as td:
                build(args.stave, src, target, td, args.extra)
                worst = max(worst, judge(args, f"{src} {target}", td, td))
    sys.exit(worst)


if __name__ == "__main__":
    main()
