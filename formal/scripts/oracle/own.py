import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

MODES = {"debug": [], "release": ["--release"]}
PANIC = re.compile(r"panic: (\w+) at (\S+):(\d+):\d+ in ")
CODE = re.compile(r"error\[(E\d+)\]")
LIMITED = 'ulimit -t "$1"; ulimit -f 8192; ulimit -c 0; shift; exec "$@"'


def command(args, limit, env=None):
    try:
        r = subprocess.run(
            [str(a) for a in args], stdin=subprocess.DEVNULL, capture_output=True, timeout=limit, env=env)
        return r.returncode, r.stdout.decode(errors="replace"), r.stderr.decode(errors="replace")
    except subprocess.TimeoutExpired:
        return None, "", ""


def execute(binary, limit):
    out, err = Path(f"{binary}.out"), Path(f"{binary}.err")
    with open(out, "wb") as o, open(err, "wb") as e:
        try:
            code = subprocess.run(
                ["sh", "-c", LIMITED, "sh", str(limit), str(binary)],
                stdin=subprocess.DEVNULL, stdout=o, stderr=e, timeout=limit).returncode
        except subprocess.TimeoutExpired:
            code = None
    lines, said = out.read_text(errors="replace"), err.read_text(errors="replace")
    out.unlink()
    err.unlink()
    return lines + ending(code, said, Path(binary).name.split(".")[0])


def ending(code, said, name):
    m = PANIC.match(said)
    if code is None:
        return "timeout\n"
    if code == 101 and m:
        file = "" if Path(m[2]).stem == name else f" of {m[2]}"
        return f"panic {m[1]} {m[3]}{file}\n"
    if code < 0 or code > 128:
        return f"signal {-code if code < 0 else code - 128}\n"
    first = said.split("\n", 1)[0][:160]
    return f"exit {code}" + (f", stderr: {first}" if first else "") + "\n"


def difference(want, got):
    if want == got:
        return ""
    a, b = want.splitlines(), got.splitlines()
    for k in range(max(len(a), len(b))):
        x, y = a[k] if k < len(a) else "nothing", b[k] if k < len(b) else "nothing"
        if x != y:
            return f"line {k + 1} is '{y}', the model says '{x}'"
    return "the ends of the lines differ"


class Compiler:
    def __init__(self, stave, std, limit=10, build_limit=120):
        self.stave, self.limit, self.build_limit = stave, limit, build_limit
        self.env = dict(os.environ, STAVE_STD_DIR=str(std))

    def call(self, *args):
        return command([self.stave, *args], self.build_limit, self.env)

    def build(self, source, binary, mode):
        code, out, err = self.call("build", source, *MODES[mode], "-o", binary)
        if code == 0:
            return "ok", ""
        codes = sorted(set(CODE.findall(out + err)))
        if code is None:
            return "crash", "the compiler does not end"
        if code != 1 or not codes or "internal compiler error" in out + err:
            text = next((s for s in (out + err).splitlines() if "error" in s), f"the compiler ends with {code}")
            return "crash", text[:200]
        text = next(s for s in (out + err).splitlines() if CODE.search(s))
        return "refused", " ".join(codes) + ": " + text.split(": ", 2)[-1][:160]

    def verdict(self, source, want, folder, mode):
        binary = Path(folder) / f"{source.stem}.{mode}"
        kind, text = self.build(source, binary, mode)
        if kind != "ok":
            return kind, text
        got = execute(binary, self.limit)
        binary.unlink()
        text = difference(want, got)
        return ("wrong", text) if text else ("ok", "")


def plan(folder):
    names, expects, bad = ({f.stem for f in folder.glob(f"*.{end}")} for end in ("stv", "expect", "bad"))
    if bad:
        raise SystemExit(f"own.py: the generator could not use {len(bad)} programs, the first is {min(bad)}.bad")
    if not names:
        raise SystemExit(f"own.py: no program in {folder}")
    for name in sorted(names ^ expects):
        raise SystemExit(f"own.py: {name} has no {'.expect' if name in names else '.stv'} in {folder}")
    return sorted(names)


class Tally:
    def __init__(self):
        self.programs, self.kinds, self.codes, self.ends, self.bad = 0, Counter(), Counter(), Counter(), {}
        self.refused = []

    def add(self, name, want, seen):
        self.programs += 1
        self.ends[want.splitlines()[-1].rsplit(" ", 1)[0]] += 1
        for mode, (kind, text) in seen.items():
            self.kinds[kind] += 1
            if kind in ("wrong", "crash"):
                print(f"DIFFERENT {name} {mode}: {text}", flush=True)
                self.bad.setdefault(name, []).append(mode)
        if {k for k, _ in seen.values()} == {"refused"}:
            text = next(iter(seen.values()))[1]
            self.codes[text.split(":")[0]] += 1
            self.refused.append(name)
            print(f"REFUSED {name}: {text}", flush=True)

    def finish(self, refused_max):
        refused, different = sum(self.codes.values()), self.kinds["wrong"] + self.kinds["crash"]
        print(f"programs {self.programs}, runs {sum(self.kinds.values())}, ok {self.kinds['ok']}, "
              f"different {different} in {len(self.bad)} programs, refused {refused} programs")
        print("ends: " + ", ".join(f"{k} {n}" for k, n in sorted(self.ends.items())))
        if self.codes:
            print("refused: " + ", ".join(f"{k} {n}" for k, n in self.codes.most_common()))
        if not self.programs:
            print("own.py: nothing was compared")
        return self.programs > 0 and not self.bad and 100 * refused <= refused_max * self.programs


def compare(compiler, folder, modes, jobs, delete, tally):
    names = plan(folder)

    def one(name):
        source = folder / f"{name}.stv"
        want = source.with_suffix(".expect").read_text()
        with tempfile.TemporaryDirectory() as work:
            seen = {m: compiler.verdict(source, want, work, m) for m in modes}
        if len(set(seen.values())) > 1 and any(k == "refused" for k, _ in seen.values()):
            seen = {m: ("wrong", f"refused in one mode only: {t}") if k == "refused" else (k, t)
                    for m, (k, t) in seen.items()}
        if delete and all(k == "ok" for k, _ in seen.values()):
            source.unlink()
            source.with_suffix(".expect").unlink()
        return name, want, seen

    with ThreadPoolExecutor(jobs) as pool:
        for row in pool.map(one, names):
            tally.add(*row)


def check(a):
    tally = Tally()
    compare(Compiler(a.stave, a.std, a.timeout), a.dir, a.mode or list(MODES), a.jobs, a.delete_passed, tally)
    if not tally.finish(a.refused_max):
        raise SystemExit(1)


def search(a):
    compiler, tally = Compiler(a.stave, a.std, a.timeout), Tally()
    for first in range(a.first, a.first + a.n, a.chunk):
        folder = a.out / f"seed-{a.seed}-{first}"
        code, out, err = command(
            [a.exe, "gen", *a.gen.split(), "--seed", a.seed, "--first", first,
             "--n", min(a.chunk, a.first + a.n - first), "--out", folder], 600)
        if code != 0:
            raise SystemExit(f"own.py: {a.exe} gen: {(out + err)[-400:]}")
        compare(compiler, folder, a.mode or list(MODES), a.jobs, True, tally)
    good = tally.finish(a.refused_max)
    groups = {}
    for name, modes in [*tally.bad.items(), *((n, a.mode or list(MODES)) for n in tally.refused)][:a.shrink]:
        print(f"--- seed {a.seed} index {int(name)}; the whole program: {a.exe} gen "
              + "".join(f"{x} " for x in a.gen.split()) + f"--seed {a.seed} --first {int(name)} --n 1 --out DIR", flush=True)
        a.index, a.mode, out, a.out = int(name), modes[:1], a.out, a.out / f"small-{a.seed}-{int(name)}"
        try:
            shrink(a, compiler)
            groups.setdefault((a.out / "small.stv").read_text(), []).append(int(name))
        except SystemExit as e:
            print(e, flush=True)
        a.out = out
    for text, found in sorted(groups.items(), key=lambda g: -len(g[1])):
        print(f"=== the same small program from seed {a.seed}, index {', '.join(map(str, found))}\n{text}", end="")
    if not good:
        raise SystemExit(1)


def shrink(a, compiler=None):
    compiler = compiler or Compiler(a.stave, a.std, a.timeout)
    modes = a.mode or list(MODES)
    a.out.mkdir(parents=True, exist_ok=True)

    def offers(path, start, count, folder):
        code, out, err = command(
            [a.exe, "shrink", *a.gen.split(), "--seed", a.seed, "--index", a.index, "--path", ",".join(map(str, path)) or "-",
             "--from", start, "--count", count, "--out", folder], 300)
        m = re.search(r"candidates (\d+) next (\d+)", out)
        if code != 0 or not m:
            raise SystemExit(f"own.py: {a.exe} shrink: {(out + err)[-400:]}")
        found = sorted(Path(folder).glob("*.stv"), key=lambda f: int(f.stem[1:]))
        return int(m[1]), int(m[2]), found

    def judged(source, folder):
        want = source.with_suffix(".expect").read_text()
        for m in modes:
            kind, text = compiler.verdict(source, want, folder, m)
            if kind != "ok":
                key = f"refused {text.split(':')[0]}" if kind == "refused" else kind
                return key, f"{m}: {text}"
        return "ok", ""

    path, at, tried = [], 0, 0
    with tempfile.TemporaryDirectory() as folder:
        _, _, found = offers(path, 0, 0, folder)
        kind, text = judged(found[0], folder)
        if kind == "ok":
            raise SystemExit("own.py: this program shows no difference")
        print(f"the program has {len(found[0].read_text().splitlines())} lines; {text}", flush=True)
        keep(found[0], a.out)
    since = 0
    with ThreadPoolExecutor(a.jobs) as pool:
        while tried < a.tries:
            with tempfile.TemporaryDirectory() as folder:
                total, following, found = offers(path, at, 4 * a.jobs, folder)
                if total == 0:
                    break
                waiting = [(f, pool.submit(judged, f, folder)) for f in found]
                hit = None
                for f, result in waiting:
                    tried += 1
                    if result.result()[0] == kind:
                        hit, text = f, result.result()[1]
                        break
                for _, result in waiting:
                    if not result.cancel():
                        result.exception()
                if hit is None:
                    since += following - at
                    at = following if following < total else 0
                    if since >= total:
                        break
                    continue
                at, since = int(hit.stem[1:]), 0
                path.append(at)
                keep(hit, a.out)
    size = len((a.out / "small.stv").read_text().splitlines())
    print(f"{len(path)} steps, {tried} programs tried, {size} lines left in {a.out / 'small.stv'}")
    print(f"path {','.join(map(str, path)) or '-'}; {text}")


def keep(source, out):
    shutil.copy(source, out / "small.stv")
    shutil.copy(source.with_suffix(".expect"), out / "small.expect")


def options():
    p = argparse.ArgumentParser(prog="own.py")
    sub = p.add_subparsers(dest="what", required=True)
    for name in ("check", "shrink", "search"):
        q = sub.add_parser(name)
        q.add_argument("stave")
        q.add_argument("std", type=Path)
        q.add_argument("dir" if name == "check" else "exe", type=Path)
        q.add_argument("--jobs", type=int, default=4)
        q.add_argument("--mode", action="append", choices=list(MODES))
        q.add_argument("--timeout", type=int, default=10)
        if name != "shrink":
            q.add_argument("--refused-max", type=float, default=0, metavar="PERCENT")
        if name == "check":
            q.add_argument("--delete-passed", action="store_true")
            continue
        q.add_argument("--gen", default="", help="options of ownoracle gen, as --gen='--risky 9'")
        q.add_argument("--seed", type=int, required=True)
        q.add_argument("--tries", type=int, default=4000)
        q.add_argument("--out", type=Path, required=True)
        if name == "shrink":
            q.add_argument("--index", type=int, required=True)
        else:
            q.add_argument("--n", type=int, required=True)
            q.add_argument("--first", type=int, default=0)
            q.add_argument("--chunk", type=int, default=200)
            q.add_argument("--shrink", type=int, default=20, metavar="PROGRAMS")
    return p.parse_args()


if __name__ == "__main__":
    sys.stdout.reconfigure(line_buffering=True)
    args = options()
    {"check": check, "shrink": shrink, "search": search}[args.what](args)
