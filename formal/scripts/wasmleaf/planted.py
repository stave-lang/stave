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
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from module import Module, signed, unsigned

I32, I64 = 0x7f, 0x7e
SWAP = {
    0x46: 0x47, 0x47: 0x46, 0x51: 0x52, 0x52: 0x51, 0x45: 0x68, 0x50: 0xa7,
    0x48: 0x49, 0x49: 0x4b, 0x4a: 0x4b, 0x4b: 0x4d, 0x4c: 0x4a, 0x4d: 0x4b, 0x4e: 0x4f, 0x4f: 0x49,
    0x53: 0x54, 0x54: 0x56, 0x55: 0x56, 0x56: 0x58, 0x57: 0x55, 0x58: 0x56, 0x59: 0x5a, 0x5a: 0x54,
    0x6a: 0x6b, 0x6b: 0x6a, 0x6c: 0x6a, 0x6d: 0x6e, 0x6e: 0x70, 0x6f: 0x70, 0x70: 0x6e, 0x71: 0x72, 0x72: 0x71, 0x73: 0x72,
    0x74: 0x76, 0x75: 0x76, 0x76: 0x74, 0x77: 0x78, 0x78: 0x77,
    0x7c: 0x7d, 0x7d: 0x7c, 0x7e: 0x7c, 0x7f: 0x80, 0x80: 0x82, 0x81: 0x82, 0x82: 0x80, 0x83: 0x84, 0x84: 0x83, 0x85: 0x84,
    0x86: 0x88, 0x87: 0x88, 0x88: 0x86, 0x89: 0x8a, 0x8a: 0x89, 0x79: 0x7a, 0x7a: 0x79,
    0x92: 0x93, 0x93: 0x92, 0x94: 0x92, 0x95: 0x94, 0xa0: 0xa1, 0xa1: 0xa0, 0xa2: 0xa0, 0xa3: 0xa2,
    0xac: 0xad, 0xad: 0xac,
    0x2c: 0x2d, 0x2d: 0x2c, 0x2e: 0x2f, 0x2f: 0x2e,
}
DROP = b"\x1a"
SECONDS = 60
LARGE = 1 << 20


def never(code):
    out, stack, dead = [], [], False
    for op, _, _ in code:
        out.append(dead)
        if op in (0x02, 0x03, 0x04):
            stack.append(dead)
        elif op == 0x05:
            dead = stack[-1]
        elif op == 0x0b:
            dead = stack.pop() if stack else False
        elif op in (0x00, 0x0c, 0x0e, 0x0f):
            dead = True
    return out


def heads(path):
    kinds, out = {}, []
    with open(path) as f:
        for line in f:
            if line.startswith("type "):
                _, t, what, *rest = line.split()
                if what == "int":
                    bits = 64 if rest[1] == "size" else int(rest[1])
                    kinds[t] = {"is": "int", "bits": bits, "signed": rest[0] == "s"} if bits <= 64 else {"is": "address"}
                elif what in ("ref", "ptr"):
                    kinds[t] = {"is": "to", "type": rest[-1]}
                else:
                    kinds[t] = {"is": what}
            elif line.startswith("fn @"):
                m = re.match(r"fn @\S+ ([^(<]+)(?:<[^>]*>)?\(([^)]*)\)", line)
                out.append((m[1], [t for t in m[2].split(", ") if t]) if m else None)

    def kind(t):
        k = kinds.get(t, {"is": "address"})
        if k["is"] == "to":
            return {"is": "wide" if kinds.get(k["type"], {}).get("is") in ("slice", "str") else "address"}
        return k if k["is"] in ("int", "bool") else {"is": "wide" if k["is"] == "fn" else "address"}
    return [h and (h[0], [kind(t) for t in h[1]]) for h in out]


def same(tmp, module, w, at, new, params, runs):
    wide = sum(2 if p["is"] == "wide" else 1 for p in params)
    count = len(module.types[module.funcs[w]][0])
    if count - wide not in (0, 1):
        return "different", "the parameters do not fit the IR", False
    head, code = module.code(w)
    mark = head + b"".join(c[2] for c in code[:at]) + b"\0" + b"".join(c[2] for c in code[at:])
    folder = tempfile.mkdtemp(dir=tmp)
    name = "planted.function"
    for file, body in (("plain", module.bodies[w]), ("changed", new), ("marked", mark)):
        with open(os.path.join(folder, file + ".wasm"), "wb") as f:
            f.write(Module(module.with_body(w, body)).with_export(name.encode(), w))
    with open(os.path.join(folder, "job.json"), "w") as f:
        json.dump({"name": name, "out": count - wide == 1, "params": params, "stack": module.stack()}, f)
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(folder, "log"), "w+") as log:
        try:
            r = subprocess.run(["node", os.path.join(here, "same.mjs"), folder, str(runs), "1", str(SECONDS)],
                               stdout=log, stderr=subprocess.PIPE, text=True, timeout=5 * SECONDS)
            code_, err = r.returncode, r.stderr
        except subprocess.TimeoutExpired:
            code_, err = 1, f"node gives no answer in {5 * SECONDS} s"
        log.seek(0)
        lines = log.read().split("\n")[:-1]
    shutil.rmtree(folder)
    if code_ != 0 or not lines:
        return "different", lines[-1] if lines and lines[-1].startswith("different") else (err.strip().split("\n")[-1] or "no run ended"), False
    done, reached, frames, endless = map(int, lines[-1].split())
    if done == 0:
        return "different", f"no run of the function as it was ended, {endless} were stopped", False
    text = f"{done} runs, {reached} reach it, {frames} leave other bytes in the frame that ended"
    if endless:
        text += f", {endless} more not compared because the function as it was does not end in time"
    return "same" if reached else "far", text, done + endless < runs


def endless(tmp, module, w, params):
    head, code = module.code(w)
    new = head + b"\x03\x40\x0c\0\x0b" + b"".join(c[2] for c in code)
    return "changed no end" in same(tmp, module, w, 0, new, params, 1)[1]


def faults(module, w, handler, types):
    head, code = module.code(w)
    result = module.types[module.funcs[w]][1]
    seen = collections.Counter()

    def body(k, new, n=1):
        return head + b"".join(c[2] for c in code[:k]) + new + b"".join(c[2] for c in code[k + n:])

    lost = never(code)
    framed = len(code) > 9 and code[0][:2] == (0x23, 0) and code[1][0] == 0x41 and code[2][0] == 0x49
    for k, (op, arg, raw) in enumerate(code):
        if lost[k]:
            continue

        def out(kind, new, n=1):
            return kind, k, body(k, new, n)
        trap = op == 0x10 and arg == handler and k >= 2 and code[k - 2][0] == 0x41
        if trap:
            yield "trap kind", k - 2, body(k - 2, b"\x41" + signed((code[k - 2][1] + 1) % 10))
            yield out("trap lost", DROP + DROP)
        if op == 0x0f or (k == len(code) - 1 and op == 0x0b):
            if result == bytes([I32]):
                yield out("result", b"\x41\x01\x73" + raw)
            elif result == bytes([I64]):
                yield out("result", b"\x42\x01\x85" + raw)
        if framed and k == 1:
            yield "frame test", 1, body(1, b"\x41" + signed(0)) if arg else None
        if framed and k == 1 and code[4][:2] == (0x41, arg):
            large = b"\x41" + signed(LARGE - 32)
            yield "frame size raised", 1, head + b"".join(
                large if x[:2] == (0x41, arg) and (n in (1, 4) or (code[n + 1][0] == 0x6a and code[n + 2][:2] == (0x24, 0))) else x[2]
                for n, x in enumerate(code))
        if framed and k == 4:
            yield out("frame size", b"\x41" + signed(arg - 16))
        if framed and k == 7:
            yield out("frame floor", b"\x41" + signed(0))
            yield out("frame floor raised", b"\x41" + signed(module.stack()))
        if framed and k < 10:
            continue
        if op in SWAP:
            yield out(f"operator {op:#x}", bytes([SWAP[op]]) + raw[1:])
        if op == 0x24 and arg == 0:
            yield out("stack pointer", DROP)
        if op == 0x21:
            yield out("local lost", DROP)
        if op == 0x0d:
            yield out("branch lost", DROP)
        if op == 0x04:
            yield out("condition", b"\x45" + raw)
        if op == 0x10 and arg != handler:
            same = [g for g in range(len(module.funcs)) if g != arg and module.funcs[g] == module.funcs[arg]]
            if same:
                yield out("callee", b"\x10" + unsigned(same[0]))
        if isinstance(op, int) and 0x28 <= op <= 0x35:
            yield out("load offset", bytes([op]) + unsigned(arg[0]) + unsigned(arg[1] + 1))
        if isinstance(op, int) and 0x36 <= op <= 0x3e:
            yield out("store offset", bytes([op]) + unsigned(arg[0]) + unsigned(arg[1] + 1))
        if op == 0x42 and not trap:
            yield out("constant", b"\x42" + signed(arg ^ 1))


def pick(found, most):
    kinds = collections.defaultdict(list)
    for kind, at, new in found:
        kinds[kind].append((at, new))
    for kind, all_ in kinds.items():
        step = max(1, len(all_) // most)
        for at, new in all_[::step][:most]:
            yield kind, at, new


def module_faults(module, pieces):
    base, start = module.data()
    data = module.section(11)
    for kind, at, size in pieces:
        for k in {0, size - 1}:
            i = start + at - base + k
            yield f"byte of a {kind}", "data", module.with_section(11, data[:i] + bytes([data[i] ^ 0x40]) + data[i + 1:])
    elems = module.section(9)
    if elems is not None:
        table = module.rows(9, lambda c: (c.byte(), c.byte(), c.signed(), c.byte(), [c.unsigned() for _ in range(c.unsigned())]))
        fs = table[0][4]
        for a in range(len(fs) - 1):
            swapped = fs[:a] + [fs[a + 1], fs[a]] + fs[a + 2:]
            yield "two table entries", None, module.with_section(9, b"\1\0\x41" + signed(table[0][2]) + b"\x0b" +
                                                                     unsigned(len(fs)) + b"".join(map(unsigned, swapped)))
    for by in (16, -16):
        yield "stack pointer at the start", "stack pointer", module.with_section(6, b"\1\x7f\1\x41" + signed(base + by) + b"\x0b")
    yield "a function without a name", "names", module.with_names({k: n for k, n in module.names.items() if k != 0})
    yield "a name that no function has", "names", module.with_names({**module.names, 0: b"no.such.function"})
    for w, name in module.names.items():
        if b"#" not in name and name != b"_start":
            continue
        head, code = module.code(w)
        for k, (op, arg, _) in enumerate(code):
            if op != 0x10:
                continue
            rest = b"".join(c[2] for c in code[k + 1:])
            before = head + b"".join(c[2] for c in code[:k])
            other = next((g for g in range(len(module.funcs)) if g != arg and module.funcs[g] == module.funcs[arg]), None)
            if other is not None:
                yield "helper calls another function", "helper " + name.decode(), module.with_body(w, before + b"\x10" + unsigned(other) + rest)
            yield "helper calls twice", "helper " + name.decode(), module.with_body(w, before + code[k][2] * 2 + rest)
    exports = module.rows(7, lambda c: (c.name(), c.byte(), c.unsigned()))

    def exporting(rows):
        return module.with_section(7, unsigned(len(rows)) + b"".join(unsigned(len(n)) + n + bytes([k]) + unsigned(i) for n, k, i in rows))
    main = next(w for w, n in module.names.items() if n == b"main.main")
    for k, (name, what, w) in enumerate(exports):
        yield "a missing export", "exports", exporting(exports[:k] + exports[k + 1:])
        yield "an export with another name", "exports", exporting(exports[:k] + [(name + b"_", what, w)] + exports[k + 1:])
        if what == 0:
            yield "an export of another function", "exports", exporting(exports[:k] + [(name, what, main)] + exports[k + 1:])
            twin = next((j for j in range(k + 1, len(exports)) if exports[j][1] == 0 and module.funcs[exports[j][2]] == module.funcs[w]), None)
            if twin is not None:
                rows = list(exports)
                rows[k], rows[twin] = (name, 0, exports[twin][2]), (exports[twin][0], 0, w)
                yield "two exports exchanged", "exports", exporting(rows)
    handler = next(w for w, n in module.names.items() if n == b"runtime.panic.trap")
    head, code = module.code(handler)
    yield "a trap handler that returns", "handler", module.with_body(handler, b"\0\x0b")
    yield "a trap handler that takes kind and place the other way round", "handler", module.with_body(
        handler, head + b"".join(b"\x20" + unsigned(1 - x[1]) if x[0] == 0x20 and x[1] < 2 else x[2] for x in code))
    memory = module.rows(5, lambda c: (c.byte(), c.unsigned(), c.unsigned()))
    yield "a small memory", "data", module.with_section(5, b"\1\1" + unsigned(base // 65536) + unsigned(memory[0][2]))


def users(folder, name, plain):
    ids = {r[1]: r[2] for r in plain if r[0] == "fn"}
    out = set()
    now = None
    with open(os.path.join(folder, name + ".opt.txt")) as f:
        for line in f:
            if line.startswith("fn @"):
                now = line.split()[2].split("(")[0].split("<")[0]
            elif " fn.make " in line or (line.startswith("  ") and re.search(r"[ (]@\d+\b", re.sub(r"\bcall (t\d+ )?@\d+", "", line))):
                out |= {r[2] for r in plain if r[0] == "fn" and r[3] == now}
    return out & set(ids.values())


def main():
    a = argparse.ArgumentParser()
    a.add_argument("wasmleaf")
    a.add_argument("folder")
    a.add_argument("names", nargs="+")
    a.add_argument("--functions", type=int, default=30, help="fewest accepted functions that must be tried")
    a.add_argument("--module-only", action="store_true")
    a.add_argument("--each", type=int, default=3, help="most faults of one kind in one function")
    a.add_argument("--jobs", type=int, default=4)
    a.add_argument("--limit", type=int, default=600, help="seconds for one answer of wasmleaf")
    a.add_argument("--runs", type=int, default=2000, help="runs in node of a changed function that was accepted")
    args = a.parse_args()
    tmp = tempfile.mkdtemp(prefix="wasmleaf-planted-")
    tried = collections.Counter()
    skipped = collections.Counter()
    survived = []
    unread = 0
    paths = {}
    quiet = {}
    used = 0
    distinct = set()
    controlled = False

    def check(name, data, fn):
        fd, path = tempfile.mkstemp(suffix=".wasm", dir=tmp)
        with os.fdopen(fd, "wb") as f:
            f.write(data)
        try:
            r = subprocess.run([args.wasmleaf, "--records"] + (["--fn", fn] if fn else []) + [os.path.join(args.folder, name + ".opt.txt"), path],
                               capture_output=True, text=True, timeout=args.limit)
        except subprocess.TimeoutExpired:
            return "slow"
        finally:
            os.unlink(path)
        if r.returncode == 2 and ": byte " in r.stderr:
            return None
        if r.returncode not in (0, 1):
            sys.exit(f"planted.py: {name}: exit {r.returncode}: {r.stderr[-300:]}")
        return [line.split("\t") for line in r.stdout.splitlines()]

    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        for name in args.names:
            with open(os.path.join(args.folder, name + ".wasm"), "rb") as f:
                raw = f.read()
            module = Module(raw)
            if module.write(module.sections) != raw:
                sys.exit(f"planted.py: {name}: the module is not written back as it was")
            plain = check(name, raw, None)
            if plain is None or plain == "slow" or any(r[0] == "module" and r[2] != "accepted" for r in plain):
                sys.exit(f"planted.py: {name}: refused without a fault")
            jobs = []
            pieces = [(r[1], int(r[2]), int(r[3])) for r in plain if r[0] == "piece" and int(r[3]) > 0]
            good = {r[2] for r in plain if r[0] == "fn" and r[7] == "accepted"}
            for kind, part, data in module_faults(module, pieces):
                if part is None and not good & users(args.folder, name, plain):
                    skipped[kind] += 1
                    continue
                tried[kind] += 1
                jobs.append((pool.submit(check, name, data, "-" if part not in (None, "handler") else None), name, kind, part or good, None, 0))
            if not args.module_only:
                handler = next(k for k, n in module.names.items() if n == b"runtime.panic.trap")
                for r in plain:
                    if r[0] != "fn" or r[7] != "accepted" or (r[3], module.bodies[int(r[2])]) in distinct:
                        continue
                    w = int(r[2])
                    found = [x for x in faults(module, w, handler, module.types) if x and x[2]]
                    if not found:
                        continue
                    distinct.add((r[3], module.bodies[w]))
                    paths[name, w] = r[3]
                    used += 1
                    for kind, at, new in pick(found, args.each):
                        tried[kind] += 1
                        jobs.append((pool.submit(check, name, module.with_body(w, new), r[3]), name, kind, new, w, at))
            shapes = heads(os.path.join(args.folder, name + ".opt.txt"))
            ids = {int(r[2]): int(r[1]) for r in plain if r[0] == "fn"}
            if not controlled and not args.module_only:
                w = next(w for w in ids if shapes[ids[w]] and shapes[ids[w]][0] == "runtime.panic.buf_byte")
                if not endless(tmp, module, w, shapes[ids[w]][1]):
                    sys.exit("planted.py: the comparison in node does not notice a function that never ends")
                controlled = True
            for job, name, kind, part, w, at in jobs:
                rows = job.result()
                if rows is None:
                    unread += 1
                    continue
                if rows == "slow":
                    bad, kind = True, kind + f" (no answer in {args.limit} s)"
                elif isinstance(part, set):
                    bad = not any(r[0] == "fn" and r[2] in part and r[7] == "refused" for r in rows)
                elif isinstance(part, str) and part.startswith("helper "):
                    bad = not any(r[0] == "helper" and r[1] == part[7:] and r[2] == "refused" for r in rows)
                elif isinstance(part, str):
                    bad = not any(r[0] == "module" and r[1] == part and r[2] == "refused" for r in rows)
                else:
                    mine = [r for r in rows if r[0] == "fn" and int(r[2]) == w]
                    bad = len(mine) != 1 or mine[0][7] == "accepted"
                if bad and isinstance(part, bytes) and rows != "slow":
                    f = shapes[ids[w]]
                    if f is None or f[0] != paths[name, w]:
                        sys.exit(f"planted.py: {name}: function {ids[w]} of the IR text is not {paths[name, w]}")
                    quiet[f"{name}: {kind} in {paths[name, w]} at instruction {at}"] = pool.submit(same, tmp, module, w, at, part, f[1], args.runs)
                    continue
                if bad:
                    survived.append(f"{name}: {kind} in {part if isinstance(part, str) else paths.get((name, w), "the users of the table")} at instruction {at}")
        verdicts = collections.defaultdict(list)
        short = 0
        for where, job in quiet.items():
            word, text, stopped = job.result()
            verdicts[word].append(f"{where}: {text}")
            short += stopped
    os.rmdir(tmp)
    survived += verdicts["different"]
    for kind, n in sorted(tried.items()):
        print(f"{n:6d} {kind}")
    for kind, n in sorted(skipped.items()):
        print(f"{n:6d} {kind}: not tried, no accepted function takes the address of a function")
    for s in verdicts["same"]:
        print(f"no effect {s}")
    for s in verdicts["far"]:
        print(f"never reached {s}")
    for s in survived:
        print(f"NOT REFUSED {s}")
    print(f"planted.py: {sum(tried.values())} faults, {used} functions, {len(survived)} not refused, "
          f"{len(verdicts['same'])} accepted without effect in node, {len(verdicts['far'])} accepted at a place that no run reached, {unread} refused as a module that is not valid")
    print(f"planted.py: {short} of the comparisons in node ended after {SECONDS} s with fewer than {args.runs} runs")
    if not tried or (not args.module_only and used < args.functions):
        print(f"planted.py: {used} accepted functions were tried, at least {args.functions} are needed")
        return 1
    return 1 if survived else 0


if __name__ == "__main__":
    sys.exit(main())
