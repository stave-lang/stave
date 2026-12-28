#!/usr/bin/env python3
import argparse
import collections
import glob
import os
import re
import sys

STEPS = {"elide": "removed checks", "calls1": "expanded calls, first round", "clean1": "clean-up, first round", "calls": "expanded calls", "tidy": "clean-up before the steps", "load": "repeated loads", "slot": "slots that go", "mem": "parts of values",
         "scalar": "tests and jumps", "unroll": "unrolled loops", "unswitch": "loops made two", "hoist": "work moved out of loops", "loops": "loops with their checks in front", "load2": "repeated loads, again",
         "slot2": "slots that go, again", "mem2": "parts of values, again", "scalar2": "tests and jumps, again", "site": "calls at one place", "arms": "clean-up",
         "base": "slices and repeated work", "late": "checks that can not fail", "swept": "rows behind the proofs", "reader": "the reader"}
NEVER = ("differs", "noReason", "text")
OFTEN = {("late", "differs"), ("late", "noReason")}
KEYS = ("instructions", "checks", "calls", "selects", "loads", "stores")
SHOWN = 60


class Run:
    def __init__(self, folder):
        self.shards, self.ends, self.ran = {}, {}, {}
        self.steps = collections.defaultdict(lambda: [0, 0, 0])
        self.refused, self.under, self.mute, self.counts, self.found = {}, {}, {}, {}, {}
        self.rooms, self.roomed, self.slow = {}, {}, {}
        for path in sorted(glob.glob(os.path.join(folder, "*-of-*.txt"))) if folder else []:
            self.read(path)
        self.sizes = {n for _, n in self.shards}

    def read(self, path):
        shard = None
        with open(path, encoding="utf-8", errors="replace") as f:
            for line in f:
                word, *part = line.rstrip("\n").split("\t")
                if word == "shard" and len(part) == 3:
                    shard = (int(part[0]), int(part[1]))
                    self.shards[shard] = part[2]
                elif word == "end":
                    self.ends[shard] = part[0]
                elif word == "program":
                    self.ran[part[0]] = part[1]
                elif word == "stage":
                    for k in range(3):
                        self.steps[part[1]][k] += int(part[2 + k].split()[0])
                elif word == "refused":
                    self.refused[(*part[:4],)] = (part[4], part[5])
                elif word == "roomed":
                    self.roomed[(*part[:4],)] = (part[4], part[5])
                elif word == "rooms":
                    self.rooms[part[0]] = (part[1].split(" under ")[0], int(part[2].split()[0]))
                elif word == "slow":
                    self.slow[(*part[:3],)] = part[3]
                elif word == "under":
                    self.under[(*part[:4],)] = ""
                elif word == "mute":
                    self.mute[(part[0], part[1])] = ""
                elif word == "count":
                    self.counts[(part[0], part[1])] = [int(x) for x in part[2].split()[1::2]]
                elif word == "found":
                    self.found[(part[0], part[1])] = part[2]

    def missing(self):
        if len(self.sizes) != 1:
            return ["the results of runs that were split in different ways" if self.sizes else "every result"]
        n = next(iter(self.sizes))
        gone = [k for k in range(1, n + 1) if (k, n) not in self.shards]
        return [f"{'shard' if len(gone) == 1 else 'shards'} {', '.join(map(str, gone))} of {n}"] if gone else []

    def broken(self):
        return [f"shard {k} of {n}" for k, n in sorted(self.shards) if self.ends.get((k, n)) != "passed"]


def root_of(chain):
    return chain.split(" ")[0]


def plain(reason):
    reason = re.sub(r"[(]text \d+, line \d+[)]", "", reason)
    reason = re.sub(r"\b(input|output) (f\d+ )?b\d+(\.\d+)?\b", r"\1", reason)
    reason = re.sub(r"\b(call|fnMake|staticAddr) \d+\b", r"\1", reason)
    return re.sub(r"\s+", " ", re.sub(r"\bb\d+(, place \d+)?: ", "", reason)).strip()


def news(head, base, ran):
    known = {(root_of(key[0]), *key[1:]) for key in base}
    return {key: head[key] for key in head if key not in base and (key[0] in ran or (root_of(key[0]), *key[1:]) not in known)}


def grouped(rows, label):
    groups = collections.OrderedDict()
    for key in sorted(rows, key=lambda key: (*key[1:], key[0])):
        groups.setdefault(label(key, rows[key]), []).append(key[0])
    return sorted(groups.items(), key=lambda x: (-len(x[1]), x[0]))


def where(chains):
    roots = sorted({root_of(c) for c in chains})
    builds = sorted({c.split(" ", 1)[1] for c in chains if " " in c})
    names = ", ".join(f"`{r}`" for r in roots[:3]) + (f" and {len(roots) - 3} more" if len(roots) > 3 else "")
    return f"{names} ({', '.join(builds[:4])}{', ..' if len(builds) > 4 else ''})" if builds else names


def table(head, rows, out):
    out.append("| " + " | ".join(head) + " |")
    out.append("|" + "---|" * len(head))
    out += ["| " + " | ".join(str(x).replace("|", "\\|") for x in row) + " |" for row in rows[:SHOWN]]
    if len(rows) > SHOWN:
        out.append(f"\n{len(rows) - SHOWN} more rows are in the lists.")
    out.append("")


def refusals(rows, out):
    lines = [[f"`{fn}`", step, kind, why, len(at), where(at)] for (fn, step, kind, why), at in
             grouped(rows, lambda key, value: (key[1], key[2], key[3], plain(value[1])))]
    table(["function", "step", "class", "reason", "chains", "where"], lines, out)


def leanings(rows, out):
    lines = [[f"`{fn}`", step, names, len(at), where(at)] for (fn, step, names), at in grouped(rows, lambda key, value: key[1:])]
    table(["function", "step", "assumption", "chains", "where"], lines, out)


def counted(head, base, out):
    moved = [(name, text, base.counts[name, text], new) for (name, text), new in sorted(head.counts.items())
             if (name, text) in base.counts and base.counts[name, text] != new]
    if not moved:
        if any(key in base.counts for key in head.counts):
            out += ["No count of instructions changed.", ""]
        return
    total = [sum(new[k] - old[k] for _, _, old, new in moved) for k in range(len(KEYS))]
    out.append(f"### Instruction counts: {len(moved)} texts changed")
    out.append("")
    out.append("Sum of the changes: " + ", ".join(f"{d:+} {k}" for k, d in zip(KEYS, total) if d) + "." if any(total) else "The changes add up to 0.")
    out.append("")
    moved.sort(key=lambda x: -abs(x[3][0] - x[2][0]))
    table(["program", "text", *KEYS], [[f"`{name}`", text, *(f"{b}" if a == b else f"{a} -> {b}" for a, b in zip(old, new))] for name, text, old, new in moved], out)


def report(head, base, strict):
    out, ran = [], base.ran
    new = news(head.refused, base.refused, ran)
    found = {key: head.found[key] for key in sorted(head.found) if key not in base.found}
    roomed = news(head.roomed, base.roomed, base.rooms)
    bad = strict and (new or roomed or found or not base.ran or head.missing() or head.broken())
    if head.missing():
        out += [f"**This report is not whole:** {', '.join(head.missing())} missing.", ""]
    if head.broken():
        out += [f"**The gate itself failed** in {', '.join(head.broken())}: its log says why, and what is below can lack programs.", ""]
    if not ran:
        out += ["There is no earlier run to compare with: everything counts as new.", ""]
    if strict:
        out += ["A new refusal, a new difference and a run that is not whole fail this report." + (" **It fails.**" if bad else ""), ""]
    states = collections.Counter("whole" if s == "whole" else "in parts" if s == "in parts" else "under an assumption" for s in head.ran.values())
    out += [f"{len(head.ran)} chains of texts: {states['whole']} whole, {states['under an assumption']} whole under an assumption, {states['in parts']} in parts.", ""]
    names = [s for s in STEPS if s in head.steps] + sorted(set(head.steps) - set(STEPS))
    table(["step", "functions equal", "accepted", "refused"], [[STEPS.get(s, s), *head.steps[s]] for s in names], out)
    if head.rooms:
        whole = [n for word, n in head.rooms.values() if word == "whole"]
        out += [f"Judged once more with a spare region for each slot that goes: {len(head.rooms)} chains, {len(whole)} whole, {sum(n for _, n in head.rooms.values())} refusals.", ""]
    if found:
        out += [f"### New differences: {len(found)}", "", "The checked text, the meaning of the text, or the compiler's own judge no longer fits what is built or run. Read these first.", ""]
        table(["what", "where", "difference"], [[kind, f"`{at}`", why] for (kind, at), why in found.items()], out)
    if new:
        out += [f"### New refusals: {len(new)}", "", "The checker did not accept what a step made of a function. It is no proof of a fault: read the two bodies.", ""]
        worst = {k: v for k, v in new.items() if k[3] in NEVER and (k[2], k[3]) not in OFTEN}
        if worst:
            out += [f"{len(worst)} of them are of a class that no healthy compiler has shown so far ({', '.join(NEVER)}):", ""]
            refusals(worst, out)
        if len(worst) < len(new):
            refusals({k: v for k, v in new.items() if k not in worst}, out)
    elif head.ran:
        out += [f"No new refusal{'; ' + str(len(head.refused)) + ' known ones' if head.refused else ''}.", ""]
    if roomed:
        out += [f"### New refusals that only the run with a spare region tells: {len(roomed)}", ""]
        refusals(roomed, out)
    if head.slow:
        out += [f"### Checks of one function that took longer than 10 s: {len(head.slow)}", "", "The time depends on the machine and its load, so this is no difference and fails nothing.", ""]
        table(["function", "step", "chain", "time", "before"], [[f"`{fn}`", step, f"`{chain}`", took, base.slow.get((chain, fn, step), "-")] for (chain, fn, step), took in sorted(head.slow.items())], out)
    gone = {k: v for k, v in base.refused.items() if k not in head.refused and k[0] in head.ran}
    if gone:
        out += [f"### Refusals that are gone: {len(gone)}", ""]
        refusals(gone, out)
    other = [k for k in head.refused if k in base.refused and head.refused[k][0] != base.refused[k][0]]
    if other:
        out += [f"{len(other)} known refusals are about another body than before. A second fault in one of these functions would not show here: {where([k[0] for k in other])}.", ""]
    for title, rows in (("New functions that rest on an assumption", news(head.under, base.under, ran)),
                        ("Functions that no longer rest on one", {k: v for k, v in base.under.items() if k not in head.under and k[0] in head.ran})):
        if rows:
            out += [f"### {title}: {len(rows)}", ""]
            leanings(rows, out)
    for title, rows in (("Programs without a text for a target, new", {k for k in head.mute if k not in base.mute and (k[0] in ran or not ran)}),
                        ("Programs that have a text for a target again", {k for k in base.mute if k not in head.mute and k[0] in head.ran})):
        if rows:
            out += [f"### {title}: {len(rows)}", "", where([k[0] for k in rows]) if len(rows) > SHOWN else ", ".join(f"`{k[0]}`" for k in sorted(rows)), ""]
    counted(head, base, out)
    return out, bad


def lists(run, folder):
    os.makedirs(folder, exist_ok=True)
    rows = {
        "refused.txt": ["\t".join((*key, *value)) for key, value in run.refused.items()],
        "rests.txt": ["\t".join(key) for key in run.under],
        "notext.txt": ["\t".join(key) for key in run.mute],
        "counts.txt": ["\t".join((*key, " ".join(f"{k} {v}" for k, v in zip(KEYS, value)))) for key, value in run.counts.items()],
        "found.txt": ["\t".join((*key, value)) for key, value in run.found.items()],
    }
    for name, lines in rows.items():
        with open(os.path.join(folder, name), "w", encoding="utf-8") as f:
            f.writelines(line + "\n" for line in sorted(lines))


def main():
    parser = argparse.ArgumentParser(description="say how the results of proof-gate.sh in HEAD differ from those in BASE, as markdown")
    parser.add_argument("--strict", action="store_true", help="exit 1 when something is refused or differs that is not in BASE, when BASE is empty, or when HEAD is not whole")
    parser.add_argument("--whole", action="store_true", help="only exit 0 when the one directory given has every shard and each passed")
    parser.add_argument("--lists", help="write what is refused, assumed, missing and counted in HEAD into this directory")
    parser.add_argument("folders", nargs="+", metavar="BASE HEAD")
    options = parser.parse_args()
    if len(options.folders) != (1 if options.whole else 2):
        parser.error("one directory with --whole, else BASE and HEAD")
    head = Run(options.folders[-1])
    if options.whole:
        faults = [f"{x} missing" for x in head.missing()] + [f"{x} failed" for x in head.broken()]
        print(", ".join(faults) or "whole")
        sys.exit(1 if faults else 0)
    if not head.shards:
        print(f"There is no result in {options.folders[-1]}.")
        sys.exit(2)
    if options.lists:
        lists(head, options.lists)
    out, bad = report(head, Run(options.folders[0]), options.strict)
    print("\n".join(out))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
