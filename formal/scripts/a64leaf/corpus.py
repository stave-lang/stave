#!/usr/bin/env python3
import argparse
import collections
import importlib.util
import os
import queue
import re
import struct
import subprocess
import sys
import tempfile
import threading
import time

TARGET = "aarch64-linux"
MACOS = "aarch64-macos"
HANDLER = "runtime.panic.trap"


def beside(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(os.path.dirname(os.path.abspath(__file__)), name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def build(stave, src, out, all_fns, target=TARGET):
    os.makedirs(out, exist_ok=True)
    cmd = [stave, "build", src, "--release", "--target", target, "-o", os.path.join(out, "bin"),
           "--dump=opt,map", "--dump-dir", out] + (["--all-fns"] if all_fns else [])
    started = time.time()
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"corpus: build of {src} failed ({r.returncode})\n{r.stdout[-4000:]}{r.stderr[-4000:]}")
    print(f"built {src} in {time.time() - started:.0f} s", flush=True)


def sections(path):
    with open(path, "rb") as f:
        data = f.read()
    if data[:6] != b"\x7fELF\x02\x01":
        sys.exit(f"corpus: {path} is not a little-endian ELF64 file")
    shoff = struct.unpack_from("<Q", data, 0x28)[0]
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 0x3A)
    headers = [struct.unpack_from("<IIQQQQII", data, shoff + i * shentsize) for i in range(shnum)]
    names = headers[shstrndx][4]
    return data, headers, {data[names + h[0]:data.index(b"\0", names + h[0])].decode(): h for h in headers}


def section(path, named, name):
    if name not in named:
        sys.exit(f"corpus: {path} has no {name} section")
    return named[name]


def functions(path, data, headers, named):
    _, _, _, _, off, size, link, _ = section(path, named, ".symtab")
    strings = headers[link][4]
    out = {}
    for name, info, _, _, value, length in struct.iter_unpack("<IBBHQQ", data[off:off + size]):
        if info & 15 == 2:
            sym = data[strings + name:data.index(b"\0", strings + name)].decode()
            if out.setdefault(sym, (value, length)) != (value, length):
                sys.exit(f"corpus: {path} has two functions {sym}")
    return out


def target_of(out):
    with open(os.path.join(out, "map.txt")) as f:
        head = [f.readline().split() for _ in range(2)][1]
    if len(head) != 2 or head[0] != "target":
        sys.exit(f"corpus: {os.path.join(out, 'map.txt')} names no target")
    return head[1]


def prepare_macos(out):
    macho = beside("macho")
    try:
        return macho.prepare(out)
    except macho.Wrong as e:
        sys.exit(f"corpus: {os.path.join(out, 'bin')}: {e}")


def prepare(out):
    if target_of(out) == MACOS:
        return prepare_macos(out)
    path = os.path.join(out, "bin")
    data, headers, named = sections(path)
    _, _, _, addr, off, size, _, _ = section(path, named, ".text")
    syms = functions(path, data, headers, named)
    if HANDLER not in syms:
        sys.exit(f"corpus: {path} has no function {HANDLER}")
    base = None
    with open(os.path.join(out, "map.txt")) as f:
        for line in f:
            if line.startswith("text_vaddr "):
                base = int(line.split()[1], 16)
            elif line.startswith("fn @"):
                m = re.match(r"fn @\d+ (\S+) text \[0x([0-9a-f]+), 0x([0-9a-f]+)\) ", line)
                lo, hi = int(m[2], 16), int(m[3], 16)
                if m[1] not in syms:
                    sys.exit(f"corpus: {m[1]} is in the map and not in the symbol table of the image")
                if syms[m[1]] != (base + lo, hi - lo):
                    sys.exit(f"corpus: the map puts {m[1]} at 0x{base + lo:x} with {hi - lo} bytes, "
                             f"the symbol table of the image at 0x{syms[m[1]][0]:x} with {syms[m[1]][1]}")
    if base is None or not addr <= base <= addr + size:
        sys.exit(f"corpus: text_vaddr {base} outside .text at 0x{addr:x}")
    code = os.path.join(out, "text.bin")
    with open(code, "wb") as f:
        f.write(data[off + base - addr:off + size])
    return ["--ir", os.path.join(out, "opt.txt"), "--code", code, "--base", f"0x{base:x}",
            "--map", os.path.join(out, "map.txt"), "--linked", f"0x{syms[HANDLER][0]:x}"]


def record(fields, seconds):
    keys = ("id", "sym", "cand", "call", "status", "tag", "detail", "extra", "blockers")
    rec = dict(zip(keys, fields + [""] * (len(keys) - len(fields))))
    rec["id"] = int(rec["id"])
    rec["cand"] = rec["cand"] == "1"
    rec["call"] = rec["call"] == "1"
    rec["blockers"] = [b for b in rec["blockers"].split(";") if b]
    rec["seconds"] = seconds
    return rec


def check(a64leaf, inputs, idle, deadline):
    records = []
    start = 0
    stopped = None
    while True:
        cmd = [a64leaf] + inputs + ["--records", "--from", str(start)]
        with tempfile.TemporaryFile() as errors:
            p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=errors, text=True)
            lines = queue.Queue()

            def pump(stream=p.stdout, sink=lines):
                for line in stream:
                    sink.put(line)
                sink.put(None)

            threading.Thread(target=pump, daemon=True).start()
            current = None
            began = time.time()
            why = None
            while True:
                if deadline and time.time() > deadline:
                    why = "deadline"
                    break
                try:
                    line = lines.get(timeout=idle if current is not None else max(idle, 600))
                except queue.Empty:
                    why = "timeout"
                    break
                if line is None:
                    break
                fields = line.rstrip("\n").split("\t")
                if fields[0] == "begin":
                    current = int(fields[1])
                    began = time.time()
                elif fields[0] == "fn":
                    records.append(record(fields[1:], time.time() - began if current is not None else 0.0))
                    current = None
            if why:
                p.kill()
            code = p.wait()
            errors.seek(0)
            message = errors.read().decode(errors="replace")[-2000:]
        if why == "deadline":
            stopped = f"deadline reached after function {records[-1]['id'] if records else -1}"
            break
        if why is None and code == 0:
            break
        if current is None:
            sys.exit(f"corpus: a64leaf failed ({why or code}) outside a function\n{message}")
        kind = why or ("killed" if code < 0 or code in (134, 137, 139) else f"exit{code}")
        print(f"a64leaf: function @{current}: {kind}", flush=True)
        records.append(record([str(current), f"@{current}", "0", "0", "crash", kind], time.time() - began))
        start = current + 1
    return records, stopped


def group_of(sym):
    head = re.split(r"[.:]", sym.lstrip("_"), maxsplit=1)[0]
    if head in ("std", "core"):
        return "std"
    if head.startswith("runtime"):
        return "runtime"
    if sym.startswith("drop_glue"):
        return "drop_glue"
    return "program"


def general(blocker):
    if blocker.startswith("a64:"):
        return "a64:" + blocker[4:].replace("A64.Instr.", "").split()[0]
    if blocker.startswith("irop:"):
        words = re.sub(r"Ir\.\w+\.", "", blocker[5:]).replace("(", " ").replace(")", " ").split()
        return "irop:" + " ".join(words[:2])
    for prefix in ("irtype:", "abi:param:", "abi:return:"):
        if blocker.startswith(prefix):
            return prefix + blocker[len(prefix):].replace("Ir.TyKey.", "").split()[0]
    return blocker


def reason(rec):
    text = rec["detail"]
    if rec["tag"] == "unsupportedIrOp":
        return f"{rec['tag']} {general('irop:' + rec['extra'])[5:]}"
    if rec["tag"] == "unsupportedA64":
        return f"{rec['tag']} {general('a64:' + rec['extra'])[4:]}"
    inner = re.sub(r"^\w+\(|\)$", "", text)
    inner = re.sub(r"0x[0-9a-f]+", "_", inner)
    inner = re.sub(r"%\d+|\bb\d+\b|\bi\d+\b|\d+", "_", inner)
    return f"{rec['tag']} {inner}".strip()


def report(records, lines):
    emitted = [r for r in records if r["status"] != "not_emitted"]
    lines.append(f"functions in IR {len(records)}, emitted {len(emitted)}, not emitted {len(records) - len(emitted)}")
    lines.append("")
    lines.append("group      emitted  no_call  ir_cand  accepted  refused  crash")
    for g in ("std", "runtime", "drop_glue", "program", "all"):
        rs = [r for r in emitted if g == "all" or group_of(r["sym"]) == g]
        lines.append(f"{g:10} {len(rs):7} {sum(not r['call'] for r in rs):8} {sum(r['cand'] for r in rs):8} "
                     f"{sum(r['status'] == 'accept' for r in rs):9} {sum(r['status'] == 'refuse' for r in rs):8} "
                     f"{sum(r['status'] == 'crash' for r in rs):6}")
    nocall = [r for r in emitted if not r["call"] and r["status"] != "accept"]
    for title, rs in (("refused, all", [r for r in emitted if r["status"] == "refuse"]),
                      ("refused, no call", [r for r in nocall if r["status"] == "refuse"])):
        lines.append("")
        lines.append(f"{title} ({len(rs)}), by first reason of the checker")
        tags = collections.Counter(r["tag"] for r in rs)
        for tag, n in tags.most_common():
            lines.append(f"  {n:6}  {tag}")
        lines.append(f"{title}: most common causes")
        causes = collections.Counter(reason(r) for r in rs)
        for cause, n in causes.most_common(8):
            ex = min((r for r in rs if reason(r) == cause), key=lambda r: len(r["sym"]))
            lines.append(f"  {n:6}  {cause}  e.g. {ex['sym']} (@{ex['id']}): {ex['detail'][:160]}")
    pool = [r for r in emitted if r["status"] != "accept"]
    sets = []
    for r in pool:
        sets.append((r, frozenset(general(b) for b in r["blockers"])))
    lines.append("")
    lines.append("static blockers of functions not accepted (a function counts under each of its own)")
    every = collections.Counter(b for _, s in sets for b in s)
    alone = collections.Counter(next(iter(s)) for _, s in sets if len(s) == 1)
    lines.append("  have    only_this  blocker")
    for b, n in every.most_common(30):
        lines.append(f"  {n:6}  {alone[b]:9}  {b}")
    free = [r for r, s in sets if not s]
    lines.append("")
    lines.append(f"not accepted with no static blocker: {len(free)}")
    for tag, n in collections.Counter(reason(r) for r in free).most_common(10):
        ex = min((r for r in free if reason(r) == tag), key=lambda r: len(r["sym"]))
        lines.append(f"  {n:6}  {tag}  e.g. {ex['sym']} (@{ex['id']})")
    lines.append("")
    lines.append("greedy order: learn this next, functions whose static blockers are then all gone (upper bound)")
    have = set()
    remaining = [s for _, s in sets if s]
    total = 0
    for _ in range(15):
        gain = collections.Counter()
        for s in remaining:
            missing = s - have
            if len(missing) == 1:
                gain[next(iter(missing))] += 1
        if gain:
            best, n = gain.most_common(1)[0]
            step = [best]
        else:
            pairs = collections.Counter(frozenset(s - have) for s in remaining if len(s - have) == 2)
            if not pairs:
                break
            best, n = pairs.most_common(1)[0]
            step = sorted(best)
        have.update(step)
        total += n
        remaining = [s for s in remaining if s - have]
        lines.append(f"  +{n:5}  total {total:6}  {' with '.join(step)}")
    return lines


def required(path):
    groups = [(None, [])]
    with open(path) as f:
        for words in filter(None, (l.split() for l in f)):
            if words[0] == "source":
                groups.append((os.path.join(os.path.dirname(path), words[1]), []))
            elif len(words) > 2 or len(words) == 2 and words[1] not in ("by=calls", "by=leaf"):
                sys.exit(f"corpus: {path}: {' '.join(words)}")
            else:
                groups[-1][1].append((words[0], words[1] if len(words) == 2 else None))
    return groups


def ways(checker, inputs, names):
    if not names:
        return {}
    with tempfile.NamedTemporaryFile("w") as f:
        f.write("\n".join(names) + "\n")
        f.flush()
        r = subprocess.run([checker] + inputs + ["--names", f.name], capture_output=True, text=True)
    if r.returncode not in (0, 1):
        sys.exit(f"corpus: the checker ended with {r.returncode} on the named functions\n{r.stderr[-2000:]}")
    return dict(re.findall(r"^ok (\S+) .*(by=\w+)$", r.stdout, re.M))


def missing_required(records, names, found_ways):
    accepted = {r["sym"] for r in records if r["status"] == "accept"}
    out = []
    for name, way in names:
        if name in accepted and way and found_ways.get(name) != way:
            out.append(f"{name}: accepted {found_ways.get(name, 'in no known way')}, not {way}, so it is lost for the contract")
        if name not in accepted:
            found = [r for r in records if r["sym"] == name]
            out.append(f"{name}: {found[0]['status']} {found[0]['detail']}" if found else f"{name}: no such function")
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("source")
    ap.add_argument("--stave", required=True)
    ap.add_argument("--a64leaf", required=True)
    ap.add_argument("--target", choices=(TARGET, MACOS), default=TARGET)
    ap.add_argument("--out")
    ap.add_argument("--require")
    ap.add_argument("--idle", type=float, default=30)
    ap.add_argument("--budget", type=float, default=0)
    args = ap.parse_args()
    if args.require:
        groups, bad, failed = required(args.require), [], False
        for source, names in groups:
            with tempfile.TemporaryDirectory() as td:
                build(args.stave, source or args.source, td, source is None, args.target)
                inputs = prepare(td)
                records, stopped = check(args.a64leaf, inputs, args.idle, None)
                found_ways = ways(args.a64leaf, inputs, [name for name, way in names if way])
            failed = failed or bool(stopped) or not names or any(r["status"] == "crash" for r in records)
            bad += missing_required(records, names, found_ways)
        for line in bad:
            print(f"NOT ACCEPTED {line}")
        print(f"required {sum(len(names) for _, names in groups)}, not accepted {len(bad)}")
        if bad:
            print(f"the checker must accept every function named in {args.require}: look at the new code first. "
                  f"If it is right, teach formal/A64Leaf/Check.lean the new form, or take the name out of the list "
                  f"and say so in the pull request")
        sys.exit(1 if bad or failed else 0)
    with tempfile.TemporaryDirectory() as td:
        out = args.out or td
        build(args.stave, args.source, out, False, args.target)
        deadline = time.time() + args.budget if args.budget else None
        records, stopped = check(args.a64leaf, prepare(out), args.idle, deadline)
        if args.out:
            with open(os.path.join(out, "records.tsv"), "w") as f:
                for r in records:
                    f.write("\t".join(str(v) for v in (r["id"], r["sym"], int(r["cand"]), int(r["call"]), r["status"],
                                                       r["tag"], r["detail"], r["extra"], ";".join(r["blockers"]),
                                                       f"{r['seconds']:.2f}")) + "\n")
        failed = bool(stopped) or not records or any(r["status"] == "crash" for r in records)
        lines = [f"stopped early: {stopped}"] if stopped else []
        print("\n".join(report(records, lines)))
        sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
