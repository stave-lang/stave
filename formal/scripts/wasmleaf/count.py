#!/usr/bin/env python3
import argparse
import collections
import concurrent.futures
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from module import Module


def main():
    a = argparse.ArgumentParser()
    a.add_argument("wasmleaf")
    a.add_argument("folder")
    a.add_argument("names", nargs="*")
    a.add_argument("--jobs", type=int, default=4)
    a.add_argument("--limit", type=int, default=600)
    a.add_argument("--least", type=int, default=1, help="fewest functions that must be accepted")
    a.add_argument("--list", help="write the accepted functions, one per line, to this file")
    args = a.parse_args()
    names = args.names or sorted(n[:-5] for n in os.listdir(args.folder) if n.endswith(".wasm"))
    if not names:
        sys.exit(f"count.py: no program in {args.folder}")

    def run(name):
        text = os.path.join(args.folder, name + ".opt.txt")
        cut = os.path.join(args.folder, name + "-cut.opt.txt")
        r = subprocess.run([args.wasmleaf, "--records", cut if os.path.exists(cut) else text, os.path.join(args.folder, name + ".wasm")],
                           capture_output=True, text=True, timeout=args.limit)
        with open(os.path.join(args.folder, name + ".wasm"), "rb") as f:
            module = Module(f.read())
        return r, module

    total = collections.Counter()
    seen = {}
    parts = []
    broken = []
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        for name, (r, module) in zip(names, pool.map(run, names)):
            rows = [line.split("\t") for line in r.stdout.splitlines()]
            fns = [x for x in rows if x[0] == "fn"]
            if r.returncode not in (0, 1) or not fns:
                broken.append(f"{name}: exit {r.returncode}: {r.stderr.strip()[-200:]}")
                continue
            here = collections.Counter()
            for x in fns:
                size = int(x[4])
                for key, yes in (("all", True), ("accepted", x[7] == "accepted"), ("closed", x[8] == "closed")):
                    if yes:
                        here[key] += 1
                        here[key + " bytes"] += size
                seen.setdefault((x[3], module.bodies[int(x[2])]), (x[7], re.sub(r"[@%b]?\d+", "N", x[9])))
            parts += [f"{name}: {x[1]}: {x[3]}" for x in rows if x[0] == "module" and x[2] != "accepted"]
            parts += [f"{name}: helper {x[1]}: {x[3]}" for x in rows if x[0] == "helper" and x[2] != "accepted"]
            total += here
            print(f"{name:20s} {here['accepted']:4d} of {here['all']:4d} accepted, {here['closed']:4d} closed, "
                  f"{here['closed bytes']:6d} of {here['all bytes']:6d} bytes closed")
    why = collections.Counter(reason for word, reason in seen.values() if word != "accepted")
    good = sum(word == "accepted" for word, _ in seen.values())
    print(f"distinct functions {len(seen)}, accepted {good}")
    for reason, n in why.most_common():
        print(f"{n:5d} {reason}")
    for x in parts:
        print(f"PART REFUSED {x}")
    for x in broken:
        print(f"BROKEN {x}")
    print(f"count.py: {len(names)} programs, functions {total['all']} accepted {total['accepted']} closed {total['closed']}, "
          f"bytes {total['all bytes']} accepted {total['accepted bytes']} closed {total['closed bytes']}")
    if args.list:
        with open(args.list, "w") as f:
            f.writelines(sorted({path + "\n" for (path, _), (word, _) in seen.items() if word == "accepted"}))
    if total["accepted"] < args.least:
        print(f"count.py: {total['accepted']} functions accepted, at least {args.least} are needed")
        return 1
    return 1 if broken or parts else 0


if __name__ == "__main__":
    sys.exit(main())
