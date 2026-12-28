#!/usr/bin/env python3
import collections
import concurrent.futures
import importlib.util
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PAIRS = [("rdi", "rsi"), ("rdx", "rcx"), ("r8", "r9")]
SAVED = ("rbx", "r12", "r13", "r14", "r15")
FORMS = ("wrong_callee", "callee_inside", "callee_unknown", "arguments_swapped", "saved_register_not_saved",
         "saved_register_not_restored", "saved_over_caller", "return_address_overwritten", "frame_smaller", "result_register_changed",
         "trap_in_place_of_call", "frame_address_returned", "map_frame_larger", "map_frame_smaller", "stack_argument_left_out")


def load(name, *path):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, "..", *path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


arith = load("arithplanted", "arith", "planted.py")
Fault = collections.namedtuple("Fault", "name edits map table")


def is_call(ins):
    return len(ins) == 5 and ins[0] == 0xE8


def callee_of(vaddr, at, ins):
    return vaddr + at + 5 + int.from_bytes(ins[1:], "little", signed=True)


def put(ins, at, value):
    return ins[:at] + bytes([value & 0xFF]) + ins[at + 1:]


def nops(ins):
    return b"\x90" * len(ins)


def moved_to(ins, text):
    m = re.match(r"mov\s+(.*),%(\w+)$", text)
    if m is None or len(ins) < 3 or not 0x48 <= ins[0] <= 0x4F:
        return None
    return (m[1], m[2]) if ins[1] in (0x89, 0x8B) else None


def with_target(ins, shift):
    if ins[1] == 0x89:
        return put(ins, 2, ins[2] ^ shift)
    return put(ins, 2, ins[2] ^ shift << 3)


def reads_result(ins):
    k = 1 if 0x40 <= ins[0] <= 0x4F else 0
    if len(ins) != k + 2 or ins[k + 1] >> 6 != 3:
        return None
    op, modrm, rex = ins[k], ins[k + 1], ins[0] if k else 0x40
    if op in (0x89, 0x01, 0x31, 0x29, 0x21, 0x09, 0x39, 0x85) and modrm >> 3 & 7 == 0 and not rex & 4:
        return put(ins, k + 1, modrm ^ 0x10)
    if op in (0x01, 0x31, 0x29, 0x21, 0x09, 0x39, 0x85) and modrm & 7 == 0 and not rex & 1:
        return put(ins, k + 1, modrm ^ 2)
    if op in (0x8B, 0x03, 0x33, 0x2B, 0x23, 0x0B, 0x3B) and modrm & 7 == 0 and not rex & 1:
        return put(ins, k + 1, modrm ^ 2)
    return None


def call_faults(code, vaddr, k, others):
    at, ins, _, _ = code[k]
    target = callee_of(vaddr, at, ins)
    out = [Fault("callee_inside", [(at, ins[:1] + (target + 4 - vaddr - at - 5).to_bytes(4, "little", signed=True))], None, None),
           Fault("trap_in_place_of_call", [(at, b"\x0f\x0b" + b"\x90" * 3)], None, f"stub 0x{vaddr + at:x} stack_overflow\n")]
    for other in others:
        if other != target:
            out.append(Fault("wrong_callee", [(at, ins[:1] + (other - vaddr - at - 5).to_bytes(4, "little", signed=True))], None, None))
            break
    window = {}
    for i in range(k - 1, max(-1, k - 16), -1):
        if re.match(r"call|j|ret|leave", code[i][2]):
            break
        moved = moved_to(code[i][1], code[i][2])
        if moved and moved[1] not in window:
            window[moved[1]] = (i, moved[0])
    for a, b in PAIRS:
        if a in window and b in window and window[a][1] != window[b][1]:
            shift = 3 if a == "rdx" else 1
            edits = [(code[i][0], with_target(code[i][1], shift)) for i in (window[a][0], window[b][0])]
            out.append(Fault("arguments_swapped", edits, None, None))
    for i in range(k + 1, min(len(code), k + 4)):
        if re.match(r"call|j|ret|leave", code[i][2]):
            break
        changed = reads_result(code[i][1])
        if changed:
            out.append(Fault("result_register_changed", [(code[i][0], changed)], None, None))
            break
    return out


def frame_faults(code, k):
    at, ins, text, _ = code[k]
    out = []
    store = re.match(r"mov\s+%(\w+),-0x[0-9a-f]+\(%rbp\)$", text)
    fetch = re.match(r"mov\s+-0x[0-9a-f]+\(%rbp\),%(\w+)$", text)
    if store and store[1] in SAVED and len(ins) == 4:
        out.append(Fault("saved_register_not_saved", [(at, nops(ins))], None, None))
        out.append(Fault("saved_over_caller", [(at, put(ins, 3, 0x10))], None, None))
        out.append(Fault("return_address_overwritten", [(at, put(ins, 3, 8))], None, None))
    if fetch and fetch[1] in SAVED:
        out.append(Fault("saved_register_not_restored", [(at, nops(ins))], None, None))
    if len(ins) == 4 and ins[:3] == b"\x48\x83\xec" and ins[3] >= 16:
        out.append(Fault("frame_smaller", [(at, put(ins, 3, ins[3] - 16))], None, None))
    if len(ins) == 4 and ins[1] == 0x89 and ins[2] & 0xC7 == 0x04 and ins[3] == 0x24:
        out.append(Fault("stack_argument_left_out", [(at, nops(ins))], None, None))
    if len(ins) == 3 and re.match(r"mov\s+%\w+,%rax$", text) and any(c[2].startswith("leave") for c in code[k + 1:k + 8]):
        out.append(Fault("frame_address_returned", [(at, b"\x48\x89\xe8")], None, None))
    return out


def test_faults(code, k):
    at, ins, text, _ = code[k]
    if not text.startswith("set") or k == 0 or not re.match(r"cmp|test", code[k - 1][2]):
        return []
    return [Fault("bool_test_left_out", [(code[k - 1][0], nops(code[k - 1][1])), (at, nops(ins))], None, None)]


def entries(lines):
    out, name = {}, None
    for i, line in enumerate(lines):
        if line.startswith("fn @"):
            name = line.split()[2]
            out[name] = [i, i]
        if name is not None:
            out[name][1] = i + 1
    return out


def map_faults(lines, where, name, callees):
    out = []
    lo, hi = where[name]
    for i in range(lo, hi):
        m = re.match(r"frame (\d+) locals (\d+) below (\d+)$", lines[i])
        if m is None:
            continue
        total, locals_, below = (int(v) for v in m.groups())
        for fault, step in (("map_frame_larger", 16), ("map_frame_smaller", -16)):
            if locals_ + step >= 0:
                line = f"frame {total + step} locals {locals_ + step} below {below}"
                out.append(Fault(fault, [], "\n".join(lines[:i] + [line] + lines[i + 1:]) + "\n", None))
    for callee in callees:
        if callee != name:
            a, b = where[callee]
            out.append(Fault("callee_unknown", [], "\n".join(lines[:a] + lines[b:]) + "\n", None))
    return out


def main():
    if len(sys.argv) not in (4, 5) or sys.argv[1] != "x64":
        sys.exit("usage: planted.py x64 CHECKER CORPUS_OUT_DIR [NAME_PATTERN]")
    exe, directory = sys.argv[2:4]
    wanted = re.compile(sys.argv[4] if len(sys.argv) == 5 else r"main\.call_")
    lines = open(os.path.join(directory, "map.txt")).read().splitlines()
    base = next(l for l in lines if l.startswith("text_vaddr ")).split()[1]
    text = open(os.path.join(directory, "text.bin"), "rb").read()
    spans, where = arith.spans(lines), entries(lines)
    named = {vaddr: name for name, (_, vaddr, _) in spans.items()}
    handler = f"0x{spans['runtime.panic.trap'][1]:x}"
    with open(os.path.join(directory, "records.tsv")) as f:
        rows = [l.rstrip("\n").split("\t") for l in f]
    names = [r[1] for r in rows if r[4] == "accept" and wanted.search(r[1])]
    codes = {name: arith.x64_code(directory, *spans[name][1:]) for name in names}
    names = [name for name in names if any(is_call(c[1]) and callee_of(spans[name][1], c[0], c[1]) != int(handler, 16) for c in codes[name])]
    if not names:
        sys.exit(f"planted: no accepted function with a call in {directory} matches")
    others = [spans[name][1] for name in names]
    jobs = []
    for name in names:
        lo, vaddr, size = spans[name]
        code = codes[name]
        if b"".join(c[1] for c in code) != text[lo:lo + size]:
            sys.exit(f"planted: objdump and text.bin differ in {name}")
        faults, callees = [Fault("unchanged", [], None, None)], []
        for k, (at, ins, _, _) in enumerate(code):
            if is_call(ins) and callee_of(vaddr, at, ins) != int(handler, 16):
                callees.append(named[callee_of(vaddr, at, ins)])
                faults += call_faults(code, vaddr, k, others)
                faults.append(Fault("unchanged", [], None, f"stub 0x{vaddr + at:x} stack_overflow\n"))
            faults += frame_faults(code, k) + test_faults(code, k)
        faults += map_faults(lines, where, name, sorted(set(callees)))
        jobs += [(name, lo, fault) for fault in faults]

    def run(job):
        name, lo, fault = job
        with tempfile.TemporaryDirectory() as td:
            def keep(file, data):
                path = os.path.join(td, file)
                with open(path, "wb") as f:
                    f.write(data)
                return path

            changed = bytearray(text)
            for at, new in fault.edits:
                changed[lo + at:lo + at + len(new)] = new
            if fault.name != "unchanged" and changed == text and fault.map is None:
                sys.exit(f"planted: {name} {fault.name} changes nothing")
            args = ["--ir", os.path.join(directory, "opt.txt"), "--code", keep("text.bin", bytes(changed)), "--base", base,
                    "--map", keep("map.txt", fault.map.encode()) if fault.map else os.path.join(directory, "map.txt"),
                    "--linked", handler, "--fn", name, "--calls"]
            if fault.table:
                args += ["--trap-table", keep("table.txt", fault.table.encode())]
            r = subprocess.run([exe] + args, capture_output=True, text=True, timeout=120)
        out = r.stdout + r.stderr
        if not out.startswith({0: "ACCEPT", 1: "REFUSE"}.get(r.returncode, "\n")):
            return job, None, out
        return job, r.returncode == 0, out

    kinds, tried = collections.Counter(), collections.Counter()
    refused, accepted, broken = 0, [], []
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", "6"))) as pool:
        for (name, _, fault), ok, out in pool.map(run, jobs):
            place = " ".join(f"0x{at:x}->{new.hex()}" for at, new in fault.edits)
            if ok is None:
                broken.append(f"{name} {fault.name} {place}: {out[-300:]}")
            elif fault.name == "unchanged":
                if not ok:
                    broken.append(f"{name} is accepted in the corpus and refused alone: {out[-300:]}")
                elif not re.search(rf"^ok {re.escape(name)} calls=\S+ size=[1-9]\d* own=[1-9]\d* by=calls$", out, re.M):
                    broken.append(f"{name} is accepted without its calls and sizes: {out[-300:]}")
            else:
                kinds[fault.name] += 1
                tried[name] += 1
                refused += not ok
                if ok:
                    accepted.append(f"{name} {fault.name} {place}")
    broken += [f"{name} has no planted fault" for name in names if not tried[name]]
    broken += [f"no {fault} was planted" for fault in FORMS if not kinds[fault]] if len(sys.argv) == 4 else []
    for kind, n in kinds.most_common():
        print(f"KIND {kind} {n}")
    for line in broken:
        print(f"BROKEN {line}")
    for line in accepted:
        print(f"ACCEPTED_FAULT {line}")
    print(f"CALL_SUMMARY machine=x64 functions={len(names)} refused={refused} total={sum(kinds.values())}")
    if accepted or broken:
        sys.exit(1)


if __name__ == "__main__":
    main()
