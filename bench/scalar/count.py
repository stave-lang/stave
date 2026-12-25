#!/usr/bin/env python3
import bisect
import os
import subprocess
import sys

TOP = 6


def symbols(exe):
    out = []
    for line in subprocess.run(["nm", "-n", exe], capture_output=True, text=True).stdout.splitlines():
        part = line.split()
        if len(part) == 3 and part[1] in "tTwW":
            out.append((int(part[0], 16), part[2]))
    return out


def main():
    steps, exe, args = sys.argv[1], sys.argv[2], sys.argv[3:]
    syms = symbols(exe)
    addr = [a for a, _ in syms]
    out = subprocess.run([steps, exe] + args, capture_output=True, text=True).stdout.splitlines()
    first = next(i for i, line in enumerate(out) if line.startswith("steps "))
    print(os.path.basename(exe), out[first])
    by_fn = {}
    for line in out[first + 1 :]:
        part = line.split()
        if len(part) != 2:
            continue
        k = bisect.bisect_right(addr, int(part[0], 16)) - 1
        name = syms[k][1] if k >= 0 else "?"
        by_fn[name] = by_fn.get(name, 0) + int(part[1])
    for name, n in sorted(by_fn.items(), key=lambda x: -x[1])[:TOP]:
        print("  %10d %s" % (n, name))


main()
