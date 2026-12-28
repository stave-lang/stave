#!/usr/bin/env python3
import re
import sys

REF = re.compile(r"@\d+(?:\.\d+)*(?:\.u)?")


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: cut.py IR OUT")
    refs, roots, now = {}, set(), None
    with open(sys.argv[1]) as f:
        for line in f:
            if line.startswith("fn @"):
                now = line.split()[1]
                refs[now] = set()
                if (" symbol " in line and line.rstrip().endswith("{")) or line.split()[2].startswith("runtime.panic.trap("):
                    roots.add(now)
                if not line.rstrip().endswith("{"):
                    now = None
            elif line.startswith("}"):
                now = None
            elif now is not None and "@" in line:
                refs[now].update(REF.findall(line))
            elif line.startswith("main "):
                roots.add(line.split()[1])
    kept, work = set(roots), list(roots)
    while work:
        for g in refs.get(work.pop(), ()):
            if g in refs and g not in kept:
                kept.add(g)
                work.append(g)
    keep = True
    with open(sys.argv[1]) as f, open(sys.argv[2], "w") as out:
        for line in f:
            if line.startswith(("fn @", "claim @")):
                keep = line.split()[1] in kept
            if keep:
                out.write(line)
            if line.startswith("}"):
                keep = True
    print(f"cut.py: {len(kept)} of {len(refs)} functions kept")


if __name__ == "__main__":
    main()
