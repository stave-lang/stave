#!/usr/bin/env python3
import argparse
import collections
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys

CONF = "tests/conformance"
ARM = "aarch64-linux"
KINDS = {
    "Bounds": "bounds",
    "Overflow": "overflow",
    "DivByZero": "div-by-zero",
    "Assert": "assert",
    "OutOfMemory": "out-of-memory",
    "StackOverflow": "stack-overflow",
    "Unwrap": "unwrap",
    "UnsupportedCpu": "unsupported-cpu",
    "Deadlock": "deadlock",
    "Contract": "contract",
    "Poisoned": "poisoned",
}
SAFE = ("guarded", "by-type", "unreached")
FAULTS = ("silent trap: ", "wrong label: ")
CORPUS = ("run", "std", "simd", "wasm", "borrow", "effects", "suggest", "views", "dispatch", "driver")
STUBS = ("run", "std", "simd", "wasm")
BUILT_IN = re.compile(r"(std|runtime([-_]\w+)?)/")
HEADER = re.compile(r"^\s*//~ ([A-Z-]+)(?: (.*))?$")
PANIC = re.compile(r"^panic: (\w+) at (.+):(\d+):(\d+) in (.*) \(thread \d+\)$", re.M)
SITE = re.compile(r'^site (\d+) "((?:[^"\\]|\\.)*)" (\d+) (\d+) (.+)$')
FN = re.compile(r"^fn @(\d+)(?:\.\d+)*(?:\.u)? (.*?)\(")
REF = re.compile(r"(?<![\w.])@(\d+)(?:\.\d+)*(?:\.u)?\b")
CALL = re.compile(r"\bcall (?:t\d+|\(\)) @(\d+)(?:\.\d+)*(?:\.u)?(?: (\d+))?")
AT = re.compile(r" !(\d+)$")
TRAP = re.compile(r"^trap 0x[0-9a-f]+ -> 0x[0-9a-f]+ (\w+) site (\d+) ")
STRINGS = re.compile(r'"(?:[^"\\]|\\.)*"')
LIMIT = 120
HEAVY_LIMIT = 900


def outside(file):
    return BUILT_IN.match(file) is not None


def spec_of(path):
    main = path
    if os.path.isdir(path):
        main = os.path.join(path, "src", "main.stv")
    said = collections.defaultdict(list)
    if os.path.isfile(main):
        with open(main, encoding="utf-8", errors="replace") as f:
            for line in f:
                m = HEADER.match(line.rstrip("\n"))
                if m:
                    said[m.group(1)].append((m.group(2) or "").strip())
    return said


def programs(root, parts):
    out = []
    for part in parts:
        for here, dirs, files in os.walk(os.path.join(root, CONF, part)):
            dirs.sort()
            if "stave.toml" in files:
                out.append(os.path.relpath(here, root))
                dirs[:] = []
                continue
            out += [os.path.relpath(os.path.join(here, f), root) for f in sorted(files) if f.endswith(".stv")]
    return out


def headers(root):
    out = set()
    for path in programs(root, sorted(os.listdir(os.path.join(root, CONF)))):
        if path.startswith(CONF + "/_selftest/"):
            continue
        if "101" in spec_of(os.path.join(root, path))["EXIT"]:
            out.add(path)
    return out


class Tool:
    def __init__(self, root, stave, out):
        self.root, self.stave, self.out = root, stave, out
        self.env = dict(os.environ, STAVE_STD_DIR=root, XDG_CACHE_HOME=os.path.join(root, "target", "stave-cache"))

    def run(self, args, limit=LIMIT):
        try:
            r = subprocess.run([self.stave] + args, cwd=self.root, env=self.env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=limit)
        except subprocess.TimeoutExpired:
            return 124, "", "over the time limit of %d s" % limit
        return r.returncode, r.stdout.decode("utf-8", "replace"), r.stderr.decode("utf-8", "replace")


class Rows:
    def __init__(self, text):
        self.own = collections.defaultdict(list)
        self.calls = []
        self.at_call = collections.defaultdict(list)
        self.fns = {}
        self.proved = set()
        self.skipped = collections.defaultdict(set)
        self.checks = None
        for line in text.splitlines():
            r = json.loads(line)
            if "summary" in r:
                self.checks = r["checks"]
                continue
            place = (r["file"], r["line"], r["col"])
            if r.get("proved_row"):
                self.proved.add((r["kind"],) + place)
            elif r.get("fn_row"):
                if r["can_trap"] is None:
                    self.skipped[r["not_looked_at"]].add(place + (r["fn"],))
                else:
                    self.fns[place + (r["fn"],)] = r["can_trap"]
            elif r["kind"] is not None:
                if not r["entry"] or r["kind"] != "contract":
                    self.own[(r["kind"],) + place].append(r)
            else:
                self.calls.append(r)
                for k in r["at_call"]:
                    self.at_call[(k,) + place].append(r)


class Code:
    def __init__(self, text):
        self.sites, self.name, self.refs, self.uses = {}, {}, collections.defaultdict(set), collections.defaultdict(set)
        self.placed = collections.defaultdict(list)
        self.taken = set()
        given = []
        cur = None
        for line in text.splitlines():
            if line.startswith("site "):
                m = SITE.match(line)
                self.sites[int(m.group(1))] = (m.group(2), int(m.group(3)), int(m.group(4)), m.group(5))
            elif line.startswith("fn "):
                m = FN.match(line)
                cur = int(m.group(1))
                self.name[cur] = m.group(2)
            elif line.startswith("}"):
                cur = None
            elif cur is not None and line.startswith("  "):
                line = STRINGS.sub("", line)
                at = AT.search(line)
                refs = {int(x) for x in REF.findall(line)}
                self.refs[cur] |= refs
                called = CALL.search(line)
                self.taken |= refs - ({int(called.group(1))} if called else set())
                if called and called.group(2):
                    given.append((int(called.group(1)), int(called.group(2))))
                if at:
                    site = int(at.group(1))
                    self.uses[site].add(cur)
                    self.placed[self.sites[site][:3]].append((cur, refs, " call.ind " in line))

        self.stored = {self.sites[n][:3] for f, n in given if self.name.get(f) == "runtime.panic.set_user_site" and n in self.sites}

    def reach(self, start):
        seen, work = set(start), list(start)
        while work:
            for n in self.refs.get(work.pop(), ()):
                if n not in seen:
                    seen.add(n)
                    work.append(n)
        return seen

    def fns_at(self, place):
        return {f for f, _, _ in self.placed.get(place, ())}


def label_of(rows):
    whys = {r["why"] for r in rows}
    if whys & set(SAFE):
        return "wrong label" if whys <= set(SAFE) else "one of two labels is wrong", whys
    return None, whys


def judge_run(rows, code, said):
    kind, place, fn = KINDS.get(said[0]), (said[1], said[2], said[3]), said[4]
    if kind is None:
        return "missed", "the report has no kind %s" % said[0], None
    own = rows.own.get((kind,) + place, [])
    calls = rows.at_call.get((kind,) + place, [])
    if place[0] == "<unknown>":
        if any(kind in r["at_call"] + r["inside"] for r in rows.calls if not outside(r["file"])):
            return "unplaced", "the panic has no place; a call row has the kind", None
        return "missed", "the panic has no place and no call row has the kind", None
    if kind == "stack-overflow" and not calls:
        heads = {f for r in rows.calls if r["form"] == "cycle" for f, n in code.name.items() if plain(n) == plain(r["fn"])}
        if any(plain(code.name[f]) == plain(fn) for f in code.reach(heads) if f in code.name):
            return "below a cycle", "", None
        return "missed", "%s is on no cycle and below none" % fn, None
    if not own and not calls:
        if (kind,) + place in rows.proved:
            return "missed", "the report has a proof that this place never traps", None
        for r in rows.calls:
            if r["place"] != "may-differ" or kind not in r["at_call"] or place not in code.stored:
                continue
            here = code.placed.get((r["file"], r["line"], r["col"]), [])
            start = {f for f, _, _ in here}
            if code.reach(start) & code.fns_at(place):
                return "call row of another place", "by the call at %s:%d:%d" % (r["file"], r["line"], r["col"]), {r["why"]}
        near = sorted({k[0] for k in list(rows.own) + list(rows.at_call) if k[1:] == place})
        return "missed", "no row of kind %s there%s" % (kind, "; rows of kind " + ", ".join(near) if near else ""), None
    wrong, whys = label_of(own) if own else (None, {r["why"] for r in calls})
    if wrong:
        return "label", "%s: %s" % (wrong, ", ".join(sorted(whys))), whys
    if own and all(r["entry"] for r in own):
        if not any(r["form"] == "requires" and kind in r["inside"] and plain(r["to"].get(kind, "")) == plain(own[0]["fn"]) for r in rows.calls):
            return "missed", "a row for the clause, but no call row says that the kind is inside", None
    copies = max([r["copies"] for r in own] or [1])
    if not outside(place[0]):
        return ("own row" if own else "call row"), "copies %d" % copies, whys
    goal = code.fns_at(place)
    if not goal:
        return "missed", "no fn of the checked IR has the place", None
    loose = False
    for r in rows.calls:
        if outside(r["file"]) or kind not in r["at_call"] + r["inside"]:
            continue
        here = code.placed.get((r["file"], r["line"], r["col"]), [])
        start = set()
        for f, refs, ind in here:
            start |= refs
            loose = loose or ind
        if code.reach(start) & goal:
            return "inside", "by the call at %s:%d:%d" % (r["file"], r["line"], r["col"]), whys
    if loose and code.reach(code.taken) & goal:
        return "inside a fn value", "", whys
    return "missed", "a row in %s, but no call row of the program with the kind leads there" % place[0], None


def plain(name):
    return re.sub(r"<.*", "", name)


def judge_stubs(rows, code, text, stats):
    bad = set()
    for line in text.splitlines():
        m = TRAP.match(line)
        if not m:
            continue
        kind = m.group(1).replace("_", "-")
        site = code.sites.get(int(m.group(2)))
        if site is None:
            bad.add((kind, "no such site", 0, 0, m.group(2)))
            continue
        stats["stubs"] += 1
        key = (kind,) + site[:3]
        stats["stubs " + kind] += 1
        stats["stubs outside std and runtime"] += not outside(site[0])
        if key in rows.own:
            rows.own[key][0]["stub"] = True
        elif key in rows.at_call:
            continue
        elif key in rows.proved:
            stats["stubs of proved arithmetic"] += 1
        else:
            bad.add((kind,) + site)
    seen = set()
    for key, rs in rows.own.items():
        if not any("stub" in r for r in rs):
            seen.add(key)
    stats["rows without a stub"] += len(seen)
    for key in seen:
        stats["rows without a stub, " + key[0]] += 1
    return bad


def work(job):
    root, stave, out, path, host, parts, runner = job
    tool = Tool(root, stave, out)
    full = os.path.join(root, path)
    said = spec_of(full)
    res = {"path": path, "bad": [], "stats": collections.Counter(), "run": None}
    box = os.path.join(out, re.sub(r"[^\w.]", "_", path[len(CONF) + 1 :] if path.startswith(CONF) else path))
    shutil.rmtree(box, ignore_errors=True)
    os.makedirs(box)
    limit = HEAVY_LIMIT if path == "compiler" else LIMIT
    reports = {}
    every = [] if parts == {"names"} else ["--all"]

    def report(target):
        if target not in reports:
            rc, text, err = tool.run(["trap-report", path, "--target", target, "--unknown", "--json"] + every, limit)
            reports[target] = (rc, Rows(text) if rc == 0 else None, err)
        return reports[target]

    def built(target, release, name):
        d = os.path.join(box, name)
        dump = "ir,map" if target == ARM else "ir"
        args = ["build", path, "--target", target, "--dump=" + dump, "--dump-dir", d, "-o", d + ".bin"]
        rc, _, err = tool.run(args + (["--release"] if release else []), limit)
        if rc != 0:
            return None, err
        with open(os.path.join(d, "ir.txt"), encoding="utf-8", errors="replace") as f:
            return Code(f.read()), d

    release = any("--release" in a.split() for a in said["ARGS"])
    kept = {}
    if "run" in parts:
        target = (said["TARGET"] or [host])[0]
        code, d = built(target, release, "run")
        res["run"] = judge_one(res, path, target, code, d, report, runner, host, box)
        if code is not None and target == ARM:
            kept[release] = (code, d)
    if "names" in parts:
        judge_names(res, path, host, tool, report, limit)
    if "stubs" in parts:
        for fast in [False] + [True] * release:
            tag = "release " if fast else ""
            code, d = kept.get(fast) or built(ARM, fast, "arm" + tag.strip())
            if code is None:
                res["stats"][tag + "not built"] += 1
                continue
            rc, rows, err = report(ARM)
            if rows is None:
                res["bad"].append(("stubs", "no report: exit %d: %s" % (rc, err.strip()[:200])))
                continue
            with open(os.path.join(d, "map.txt"), encoding="utf-8", errors="replace") as f:
                stats = collections.Counter()
                gone = judge_stubs(rows, code, f.read(), stats)
            res["stats"][tag + "programs with stubs looked at"] += 1
            for k, v in stats.items():
                if not (fast and k.startswith("rows")):
                    res["stats"][tag + k] += v
            for b in sorted(gone, key=str):
                res["bad"].append(("stubs", "%sa stub of kind %s at %s:%s:%s in %s has no row" % (tag, b[0], b[1], b[2], b[3], b[4])))
    for target, (rc, rows, _) in reports.items():
        if rows is not None:
            res["stats"]["reports"] += 1
            wrong = {k: v for k, v in rows.checks.items() if v != 0}
            if wrong:
                res["bad"].append(("names", "the report's own checks: %s" % wrong))
    shutil.rmtree(box, ignore_errors=True)
    return res


def judge_one(res, path, target, code, d, report, runner, host, box):
    if code is None:
        res["bad"].append(("run", "does not build for %s: %s" % (target, d.strip()[-300:])))
        return ("not run", "")
    how = []
    if target.startswith("gpu"):
        return ("not run", "the trap is in a kernel, which the report counts as not looked at")
    if target.split("-")[0] != host.split("-")[0]:
        if not runner:
            return ("not run", "target %s does not run here" % target)
        how = runner.split()
    try:
        r = subprocess.run(how + [d + ".bin"], cwd=box, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
    except subprocess.TimeoutExpired:
        return ("not run", "over the time limit")
    except OSError as e:
        return ("not run", "target %s does not run here: %s" % (target, e.strerror))
    err = r.stderr.decode("utf-8", "replace")
    m = PANIC.search(err)
    if r.returncode != 101 or not m:
        res["bad"].append(("run", "exit %d without a panic: %s" % (r.returncode, err.strip()[:200])))
        return ("no panic", "")
    said = (m.group(1), m.group(2), int(m.group(3)), int(m.group(4)), m.group(5))
    rc, rows, why = report(target)
    if rows is None:
        res["bad"].append(("run", "no report: exit %d: %s" % (rc, why.strip()[:200])))
        return ("missed", "")
    how, note, whys = judge_run(rows, code, said)
    text = "%s at %s:%d:%d in %s" % said
    if how in ("missed", "label"):
        res["bad"].append(("run", "%s: %s: %s" % ("silent trap" if how == "missed" else "wrong label", text, note)))
    return (how, text + ("; " + note if note else ""), said[0], sorted(whys or ()))


def judge_names(res, path, host, tool, report, limit):
    rc, text, err = tool.run(["effects", path, "--json"], limit)
    got, rows, why = report(host)
    if rc != 0 or got != 0:
        res["stats"]["programs refused by both" if rc != 0 and got != 0 else "programs refused by one"] += 1
        if (rc != 0) != (got != 0):
            res["bad"].append(("names", "effects exits %d, trap-report %d: %s" % (rc, got, (err or why).strip()[:200])))
        return
    want = {}
    for line in text.splitlines():
        r = json.loads(line)
        want[(r["file"], r["line"], r["col"], r["fn"])] = "trap" in r["effects"]
    have = {k: v for k, v in rows.fns.items() if not outside(k[0])}
    left = set().union(*rows.skipped.values()) if rows.skipped else set()
    res["stats"]["programs compared"] += 1
    res["stats"]["fns compared"] += len(want)
    res["stats"]["fns that trap"] += sum(want.values())
    for k in sorted(want):
        name = "%s:%d:%d %s" % k
        if want[k] and not have.get(k):
            res["bad"].append(("names", "%s traps by `stave effects`, the report %s" % (name, "does not look at it" if k in left else "has no row for it")))
        elif not want[k] and have.get(k):
            res["bad"].append(("names", "%s does not trap by `stave effects`, the report says it does" % name))
    for k in sorted(have):
        if have[k] and k not in want:
            res["bad"].append(("names", "%s:%d:%d %s is not in the list of `stave effects`" % k))


def read_known(path):
    known = {}
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line:
                continue
            words = line.split(" ", 2)
            if len(words) != 3 or words[0] not in ("run", "names", "stubs") or not words[2].strip():
                sys.exit("trap-gate: %s:%d: a line is `run|names|stubs PROGRAM REASON`" % (path, n))
            known[(words[0], words[1])] = words[2]
    return known


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--stave", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--known", required=True)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--runner", default="")
    ap.add_argument("--floor", type=int, default=0)
    ap.add_argument("only", nargs="*")
    a = ap.parse_args()
    host = "aarch64-linux" if os.uname().machine in ("aarch64", "arm64") else "x86_64-linux"
    known = read_known(a.known)
    traps = headers(a.root)
    parts = collections.defaultdict(set)
    for p in traps:
        parts[p].add("run")
    for p in programs(a.root, CORPUS):
        if not spec_of(os.path.join(a.root, p))["TARGET"]:
            parts[p].add("names")
    for p in programs(a.root, STUBS):
        if not spec_of(os.path.join(a.root, p))["TARGET"]:
            parts[p].add("stubs")
    parts["compiler"] |= {"names", "stubs"}
    if a.only:
        parts = {p: s for p, s in parts.items() if any(o == p or o == p[len(CONF) + 1 :] or (o.endswith("/") and p[len(CONF) + 1 :].startswith(o)) for o in a.only)}
        if not parts:
            sys.exit("trap-gate: no program has such a name")
    order = sorted(parts, key=lambda p: (p != "compiler", p))
    stats, how, why, by_kind = collections.Counter(), collections.Counter(), collections.Counter(), collections.Counter()
    fail, used, seen, aside = 0, set(), [], []
    pool = concurrent.futures.ProcessPoolExecutor(min(a.jobs, 6))
    jobs = [pool.submit(work, (a.root, a.stave, a.out, p, host, parts[p], a.runner)) for p in order]
    for job in jobs[1:] + jobs[:1]:
        r = job.result()
        stats.update(r["stats"])
        if r["run"]:
            how[r["run"][0]] += 1
            seen.append("%s: %s: %s" % (r["path"], r["run"][0], r["run"][1]))
            if r["run"][0] in ("not run", "unplaced"):
                aside.append("trap-gate: run: %s: %s: %s" % (r["run"][0], r["path"], r["run"][1]))
            if len(r["run"]) > 2:
                by_kind[r["run"][2]] += 1
                why.update(r["run"][3])
        for part, text in r["bad"]:
            key = (part, r["path"][len(CONF) + 1 :] if r["path"].startswith(CONF) else r["path"])
            if key in known and not text.startswith(FAULTS):
                used.add(key)
                continue
            fail += 1
            print("trap-gate: %s: %s: %s" % (part, r["path"], text), flush=True)
    with open(os.path.join(a.out, "run.txt"), "w", encoding="utf-8") as f:
        f.write("\n".join(sorted(seen)) + "\n")
    if not a.only:
        for key in sorted(set(known) - used):
            print("trap-gate: %s %s passes: remove it from tools/ci-step/trap-gate-known.txt" % key)
            fail += 1
    say = lambda c: ", ".join("%s %d" % (k, v) for k, v in sorted(c.items(), key=lambda x: (-x[1], x[0]))) or "none"
    print("trap-gate: run: %d programs with EXIT 101 on %s: %s" % (sum(how.values()), host, say(how)))
    print("trap-gate: run: kinds: %s" % say(by_kind))
    print("trap-gate: run: classes of the places that trapped: %s" % say(why))
    for title, words in (("names", ("programs", "fns", "reports")), ("stubs", ("stubs", "release", "rows", "not built"))):
        part = {k: v for k, v in stats.items() if k.startswith(words) and (title != "names" or "stubs" not in k)}
        print("trap-gate: %s: %s" % (title, say(part)))
    for line in aside:
        print(line)
    print("trap-gate: known cases: %d" % len(used))
    judged = sum(how[k] for k in ("own row", "call row", "call row of another place", "inside", "inside a fn value", "below a cycle"))
    if not a.only and judged < a.floor:
        print("trap-gate: only %d traps have a row, the floor is %d" % (judged, a.floor))
        fail += 1
    if fail:
        print("trap-gate: FAILED: %d faults" % fail)
        return 1
    print("trap-gate: ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
