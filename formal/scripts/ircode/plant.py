#!/usr/bin/env python3
import argparse
import os
import re
import subprocess
import sys
import time

SWAPS = {
    ".total .addWrap": ".total .subWrap", ".total .and": ".total .or", ".total .eq": ".total .ne", ".total .ne": ".total .eq",
    ".total .ge": ".total .gt", ".total .lt": ".total .le", ".total .mulWrap": ".total .addWrap", ".arith .add": ".arith .sub",
    ".arith .sub": ".arith .add", ".arith .shr": ".arith .shl", ".arith .shl": ".arith .shr", ".cast .wrap": ".cast .sat",
    ".enumMake 0": ".enumMake 1", ".enumMake 1": ".enumMake 0", ".call 0,": ".call 2,", ".call 2,": ".call 0,",
}


def changes(line):
    for old, new in SWAPS.items():
        if old in line:
            yield f"{old} to {new}", line.replace(old, new, 1)
    for m in re.finditer(r"\.int (\d+) \(some (\d+)\)", line):
        n = int(m[1])
        new = 1 - n if n < 2 and (".get" in line or ".cbr" in line or ".br" in line or ".ret" in line) else n - 1 if n == 2**64 - 1 else n + 1
        yield f"{n} to {new}", line[: m.start()] + f".int {new} (some {m[2]})" + line[m.end():]
    m = re.search(r"\.cbr (\(.*?\)) (⟨\d+, \[.*?\]⟩) (⟨\d+, \[.*?\]⟩)", line)
    if m:
        yield "branches swapped", line[: m.start()] + f".cbr {m[1]} {m[3]} {m[2]}" + line[m.end():]
    m = re.search(r"(\.total \.lt|\.arith \.sub)(.*?)\[(\.val \d+), (\.val \d+)\]", line)
    if m and m[3] != m[4]:
        yield "operands swapped", line[: m.start()] + f"{m[1]}{m[2]}[{m[4]}, {m[3]}]" + line[m.end():]
    m = re.search(r"\.addrField (\d+)", line)
    if m:
        yield "another field", line[: m.start()] + f".addrField {(int(m[1]) + 1) % 4}" + line[m.end():]
    m = re.search(r"\.ret \(some \(\.str (\d+)\)\)", line)
    if m:
        yield "another text", line.replace(f".str {m[1]}", f".str {(int(m[1]) + 1) % 15}")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("formal", help="a built copy of formal/; its IrCode/Wcheck.lean is changed and put back")
    p.add_argument("--only", nargs="*", help="functions, as in wcheck.NAME")
    p.add_argument("--limit", type=int, default=280)
    args = p.parse_args()
    path = os.path.join(args.formal, "IrCode/Wcheck.lean")
    with open(path, encoding="utf-8") as f:
        good = f.read()
    lines, function, alive, total = good.split("\n"), None, 0, 0
    try:
        for k, line in enumerate(lines):
            m = re.match(r"def wcheck\.(\S+) : (\S+)", line)
            if m:
                function = m[1] if m[2] == "Fn" else None
                continue
            if function is None or args.only and function not in args.only:
                continue
            for what, new in changes(line):
                start = time.time()
                with open(path, "w", encoding="utf-8") as f:
                    f.write("\n".join(lines[:k] + [new] + lines[k + 1:]))
                done = subprocess.run(["lake", "build", "IrCode.Final"], cwd=args.formal, capture_output=True, text=True, timeout=args.limit)
                total += 1
                alive += done.returncode == 0
                at = sorted(set(re.findall(r"error: (IrCode/\w+)\.lean:\d+", done.stdout + done.stderr)))
                print(f"{'found' if done.returncode else 'STILL PROVED'}: {function}, line {k + 1}, {what}: {', '.join(at)} {time.time() - start:.1f} s", flush=True)
    finally:
        with open(path, "w", encoding="utf-8") as f:
            f.write(good)
    print(f"{total} changes, {alive} still proved")
    return 0 if total else 1


if __name__ == "__main__":
    sys.exit(main())
