#!/usr/bin/env python3
import collections
import concurrent.futures
import importlib.util
import os
import re
import struct
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
NOP_A64 = 0xD503201F


def x64_mutations():
    spec = importlib.util.spec_from_file_location("x64planted", os.path.join(HERE, "..", "x64leaf", "planted.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.mutations


def x64_faults(ins, shared):
    out = list(shared(ins))
    k = 0
    while k < len(ins) - 1 and (ins[k] in (0x66, 0xF2, 0xF3) or 0x40 <= ins[k] <= 0x4F):
        k += 1
    op = ins[k]

    def put(name, at, value):
        out.append((name, ins[:at] + bytes([value & 0xFF]) + ins[at + 1:]))

    if op in (0xC1, 0xD3, 0xD1):
        reg = (ins[k + 1] >> 3) & 7
        put("shift_kind_changed", k + 1, ins[k + 1] ^ (0x10 if reg in (5, 7) else 0x08))
    if op == 0xC1:
        put("shift_count_changed", k + 2, ins[k + 2] ^ 1)
    if op == 0xF7:
        reg = (ins[k + 1] >> 3) & 7
        if reg in (4, 5, 6, 7):
            put("signedness_changed", k + 1, ins[k + 1] ^ 0x08)
        if reg == 3:
            put("neg_to_not", k + 1, ins[k + 1] ^ 0x08)
    if op in (0x83, 0x81, 0x69, 0x6B, 0xB8) and len(ins) - k > 2:
        first = {0x83: k + 2, 0x81: k + 2, 0x69: k + 2, 0x6B: k + 2}.get(op, k + 1)
        put("constant_changed", first, ins[first] ^ 1)
    if op == 0x0F and ins[k + 1] in (0xBE, 0xBF, 0xB6, 0xB7):
        put("extension_changed", k + 1, ins[k + 1] ^ 0x08)
    if ins not in (b"\x0f\x0b", b"\xc3") and not 0x70 <= op <= 0x7F:
        out.append(("dropped", b"\x90" * len(ins)))
    return out


def a64_faults(w):
    out = []

    def put(name, value):
        out.append((name, value & 0xFFFFFFFF))

    if w & 0xFF000010 == 0x54000000:
        put("condition_inverted", w ^ 1)
    if w & 0x1FE00000 == 0x1A800000:
        put("select_condition_inverted", w ^ 0x1000)
    if w & 0x1F000000 in (0x0B000000, 0x11000000):
        put("add_sub_swapped", w ^ 0x40000000)
    if w & 0x1F000000 == 0x11000000:
        put("constant_changed", w ^ 0x400)
    if w & 0x7F800000 in (0x53000000, 0x13000000):
        put("signedness_changed", w ^ 0x40000000)
        put("shift_count_changed", w ^ 0x10000)
    if w & 0x7FE0F000 == 0x1AC02000:
        put("shift_kind_changed", w ^ 0x400)
    if w & 0x7FE0F800 == 0x1AC00800:
        put("signedness_changed", w ^ 0x400)
    if w & 0x7FE00000 == 0x1B000000:
        put("madd_msub_swapped", w ^ 0x8000)
    if w & 0xFF60FC00 == 0x9B407C00:
        put("high_half_signedness_changed", w ^ 0x800000)
    if w & 0x7F000000 == 0x34000000 or w & 0x7F000000 == 0x35000000:
        put("branch_inverted", w ^ 0x1000000)
    if w & 0xFFE00000 != 0xD4200000 and w != 0xD65F03C0:
        put("dropped", NOP_A64)
    return out


def full_copy(w):
    return w & 0x7F800000 in (0x53000000, 0x13000000) and (w >> 16) & 63 == 0 and (w >> 10) & 63 == (63 if w >> 31 else 31)


def a64_same(fault, w):
    if fault == "add_sub_swapped":
        return w & 0x3F000000 == 0x11000000 and w & 0x3FFC00 == 0
    if fault == "signedness_changed":
        return full_copy(w)
    if fault == "dropped":
        return w == NOP_A64 or (full_copy(w) and w >> 31 == 1 and w & 31 == (w >> 5) & 31)
    return False


def spans(lines):
    out = {}
    for l in lines:
        m = re.match(r"fn @\d+ (\S+) text \[0x([0-9a-f]+), 0x([0-9a-f]+)\) vaddr 0x([0-9a-f]+) size (\d+)", l)
        if m:
            out[m[1]] = (int(m[2], 16), int(m[4], 16), int(m[5]))
    return out


FAMILIES = [("rax", "eax", "ax", "al"), ("rbx", "ebx", "bx", "bl"), ("rcx", "ecx", "cx", "cl"), ("rdx", "edx", "dx", "dl"),
            ("rsi", "esi", "si", "sil"), ("rdi", "edi", "di", "dil")] + [
                (f"r{k}", f"r{k}d", f"r{k}w", f"r{k}b") for k in range(8, 16)]


def family(name):
    return next((f for f in FAMILIES if name in f), (name,))


def after(code, k):
    index = {c[0]: i for i, c in enumerate(code)}
    seen, todo = set(), [k + 1]
    while todo:
        i = todo.pop()
        if i in seen or i >= len(code):
            continue
        seen.add(i)
        if code[i][3] in index:
            todo.append(index[code[i][3]])
        if not re.match(r"jmp|ret|ud2", code[i][2]):
            todo.append(i + 1)
    return seen


HIDDEN = [(r"ret", ("rax", "rdx", "rbx", "rbp", "rsp", "r12", "r13", "r14", "r15")), (r"call", ("rdi", "rsi")),
          (r"(cqto|cltd|cwtd|cltq|cwtl|cbtw)\b", ("rax",)), (r"(i?div|i?mul)[bwlq]?\s+[^,]+$", ("rax", "rdx"))]


def mentions(text):
    return set(re.findall(r"%(\w+)", text)).union(*(regs for form, regs in HIDDEN if re.match(form, text)))


def x64_same(fault, code, k):
    ins, text = code[k][1], code[k][2]
    if fault == "operation_swapped" and text.startswith("cmp"):
        m = re.search(r"%(\w+)$", text)
        if m is None or "(" in text:
            return False
        names = family(m[1])
        zero = re.match(r"cmp\s+%(\w+),", text)
        entered = any(c[3] == code[k][0] for c in code)
        if zero and k and not entered and m[1] == names[0] and re.match(r"mov\s+\$0x0,%(\w+)$", code[k - 1][2]) and family(code[k - 1][2].split("%")[-1]) == family(zero[1]):
            return True
        return not any(n in names for i in after(code, k) for n in mentions(code[i][2]))
    if fault == "extension_changed" and k and code[k - 1][2].startswith("set"):
        source = re.search(r"%(\w+),", text)
        return source is not None and code[k - 1][2].split("%")[-1] == source[1]
    if fault == "dropped" and text.startswith("jmp"):
        return below_tests(code, k)
    return False


def tested(text):
    m = re.match(r"cmp\s+\$(0x[0-9a-f]+),%\w+$", text)
    return None if m is None else (int(m[1], 16) ^ 1 << 63) - (1 << 63)


def below_tests(code, k):
    start = code[k + 1][0]
    bounds = [tested(code[i - 2][2]) for i in range(2, k) if re.match(r"j[lb]\s", code[i][2]) and code[i][3] == start]
    if len(bounds) != 1 or bounds[0] is None:
        return False
    for at, _, text, _ in code[k + 1:]:
        if at == code[k][3]:
            return True
        c = tested(text)
        if not text.startswith("je") and (c is None or c >= bounds[0]):
            return False
    return False


def x64_code(directory, vaddr, size):
    listing = subprocess.check_output(
        ["objdump", "-d", "--insn-width=15", f"--start-address=0x{vaddr:x}", f"--stop-address=0x{vaddr + size:x}",
         os.path.join(directory, "bin")], text=True)
    def target(text):
        m = re.match(r"j\w+\s+([0-9a-f]+)", text)
        return int(m[1], 16) - vaddr if m else None

    return [(int(m[1], 16) - vaddr, bytes.fromhex(m[2].replace(" ", "")), re.sub(r"\s*[#<].*", "", m[3]).strip(), target(m[3]))
            for m in re.finditer(r"^\s*([0-9a-f]+):\t((?:[0-9a-f]{2} )+)\s*\t?(.*)$", listing, re.M)]


def main():
    if len(sys.argv) not in (4, 5) or sys.argv[1] not in ("x64", "a64"):
        sys.exit("usage: planted.py x64|a64 CHECKER CORPUS_OUT_DIR [NAME_PATTERN]")
    machine, exe, directory = sys.argv[1:4]
    wanted = re.compile(sys.argv[4] if len(sys.argv) == 5 else "")
    lines = open(os.path.join(directory, "map.txt")).read().splitlines()
    base = next(l for l in lines if l.startswith("text_vaddr ")).split()[1]
    text = open(os.path.join(directory, "text.bin"), "rb").read()
    where = spans(lines)
    handler = f"0x{where['runtime.panic.trap'][1]:x}"
    with open(os.path.join(directory, "records.tsv")) as f:
        rows = [l.rstrip("\n").split("\t") for l in f]
    names = [r[1] for r in rows if r[4] == "accept" and r[1].startswith("main.") and r[1] != "main.main" and wanted.search(r[1])]
    if not names:
        sys.exit(f"planted: no accepted function in {directory} matches")
    shared = x64_mutations() if machine == "x64" else None
    jobs, same = [], collections.Counter()
    for name in names:
        lo, vaddr, size = where[name]
        jobs.append((name, "unchanged", lo, b"", 0))
        if machine == "x64":
            code = x64_code(directory, vaddr, size)
            if b"".join(c[1] for c in code) != text[lo:lo + size]:
                sys.exit(f"planted: objdump and text.bin differ in {name}")
            for k, (at, ins, _, _) in enumerate(code):
                for fault, new in x64_faults(ins, shared):
                    if x64_same(fault, code, k):
                        same[fault] += 1
                        continue
                    jobs.append((name, fault, lo + at, new, vaddr + at))
        else:
            for at in range(0, size, 4):
                w = struct.unpack_from("<I", text, lo + at)[0]
                for fault, new in a64_faults(w):
                    if a64_same(fault, w):
                        same[fault] += 1
                        continue
                    jobs.append((name, fault, lo + at, struct.pack("<I", new), vaddr + at))

    def run(job):
        name, fault, at, new, pc = job
        if new and text[at:at + len(new)] == new:
            sys.exit(f"planted: {name} {fault} at 0x{pc:x} changes nothing")
        with tempfile.NamedTemporaryFile() as code:
            code.write(text[:at] + new + text[at + len(new):])
            code.flush()
            r = subprocess.run([exe, "--ir", os.path.join(directory, "opt.txt"), "--code", code.name, "--base", base, "--map",
                                os.path.join(directory, "map.txt"), "--linked", handler, "--fn", name],
                               capture_output=True, text=True, timeout=120)
        out = r.stdout + r.stderr
        if not out.startswith({0: "ACCEPT", 1: "REFUSE"}.get(r.returncode, "\n")):
            return job, None, out
        return job, r.returncode == 0, out

    total = refused = 0
    accepted, broken = [], []
    kinds, tried = collections.Counter(), collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", "6"))) as pool:
        for (name, fault, at, new, pc), ok, out in pool.map(run, jobs):
            if ok is None:
                broken.append(f"{name} {fault} at 0x{pc:x}: {out[-300:]}")
            elif fault == "unchanged":
                if not ok:
                    broken.append(f"{name} is accepted in the corpus and refused alone: {out[-300:]}")
            else:
                total += 1
                kinds[fault] += 1
                tried[name] += 1
                refused += not ok
                if ok:
                    accepted.append(f"{name} {fault} at 0x{pc:x} -> {new.hex()}")
    broken += [f"{name} has no planted fault" for name in names if not tried[name]]
    for k, n in kinds.most_common():
        print(f"KIND {k} {n}")
    for k, n in same.most_common():
        print(f"LEFT_OUT {k} {n}")
    for l in broken:
        print(f"BROKEN {l}")
    for l in accepted:
        print(f"ACCEPTED_FAULT {l}")
    print(f"ARITH_SUMMARY machine={machine} functions={len(names)} refused={refused} total={total} same_meaning={sum(same.values())}")
    if accepted or broken:
        sys.exit(1)


if __name__ == "__main__":
    main()
