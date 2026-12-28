#!/usr/bin/env python3
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, "target", "opt-mutants")
FILTERS = ("test_fill", "test_blocks", "test_w13_zero", "test_memfacts")
LIMIT = 300


def rows(path):
    out = []
    names = set()
    with open(path) as f:
        for n, line in enumerate(f, 1):
            cells = line.rstrip("\n").split("\t")
            if cells == [""]:
                continue
            if len(cells) < 4 or len(cells) % 3 != 1 or cells[0] in names:
                sys.exit(f"opt-mutants: {path}:{n}: a new name, then file, old text, new text for each change")
            names.add(cells[0])
            out.append((cells[0], [tuple(c.replace("\\n", "\n") for c in cells[k:k + 3]) for k in range(1, len(cells), 3)]))
    return out


def tree(name, changes):
    top = os.path.join(OUT, name)
    shutil.rmtree(top, ignore_errors=True)
    os.makedirs(top)
    src = os.path.join(ROOT, "compiler")
    shutil.copytree(os.path.join(src, "opt"), os.path.join(top, "opt"))
    for d in ("ir", "prims"):
        os.symlink(os.path.join(src, d), os.path.join(top, d))
    for file, old, new in changes:
        path = os.path.join(top, "opt", "src", file)
        with open(path) as f:
            text = f.read()
        if text.count(old) != 1:
            return None, f"{file} holds the old text {text.count(old)} times: {old}"
        with open(path, "w") as f:
            f.write(text.replace(old, new))
    return os.path.join(top, "opt"), None


def run(package, word):
    env = dict(os.environ, STAVE_STD_DIR=ROOT, XDG_CACHE_HOME=os.path.join(ROOT, "target", "stave-cache"))
    cmd = [os.environ["STAVE_STAGE1_BIN"], "test", package, "--filter", word, "--timeout", "60", "-j", "2"]
    try:
        r = subprocess.run(cmd, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return False, [], "no end"
    text = r.stdout.decode(errors="replace")
    done = re.search(r"^test fns: (\d+) passed, (\d+) failed", text, re.M)
    if not done or int(done.group(1)) + int(done.group(2)) == 0:
        return False, [], text
    bad = int(done.group(2))
    if (r.returncode != 0) != (bad > 0):
        return False, [], text
    return True, re.findall(r"^FAILED +test (\S+)", text, re.M) or ["a test that does not end"] * bad, text


def judge(row):
    name, changes = row
    package, why = tree(name, changes)
    if why:
        return name, "broken", why
    for word in FILTERS:
        built, failed, text = run(package, word)
        if not built:
            return name, "broken", "\n".join(text.splitlines()[-12:])
        if failed:
            return name, "caught", " ".join(failed)
    return name, "missed", ""


def main():
    if len(sys.argv) != 2 or "STAVE_STAGE1_BIN" not in os.environ:
        sys.exit("usage: STAVE_STAGE1_BIN=PATH opt-mutants.py LIST")
    todo = rows(sys.argv[1])
    name, verdict, text = judge(("unchanged", []))
    if verdict != "missed":
        sys.exit(f"opt-mutants: the unchanged package fails: {text}")
    jobs = int(os.environ.get("STAVE_JOBS") or len(os.sched_getaffinity(0)))
    count = {"caught": 0, "missed": 0, "broken": 0}
    with concurrent.futures.ThreadPoolExecutor(max(1, jobs // 2)) as pool:
        for name, verdict, text in pool.map(judge, todo):
            count[verdict] += 1
            print(f"{verdict:8}{name}: {text}", flush=True)
    print(f"opt-mutants: {len(todo)} changes, {count['caught']} caught, {count['missed']} missed, {count['broken']} broken")
    sys.exit(0 if count["caught"] == len(todo) and todo else 1)


main()
