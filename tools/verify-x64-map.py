#!/usr/bin/env python3
import bisect
import importlib.util
import os
import re
import subprocess
import sys


def load_shared():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "verify-a64-map.py")
    spec = importlib.util.spec_from_file_location("verify_a64_map", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


A = load_shared()
RE_INSN = re.compile(r"^\s*([0-9a-f]+):\t((?:[0-9a-f]{2} )+)\s*(?:\t(.*))?$")
LOW_REGS = ("rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi")


def disassemble(elf, tool):
    out = subprocess.check_output([tool, "-d", "-w", "-M", "intel", "--section=.text", elf], text=True, stderr=subprocess.DEVNULL)
    insns = {}
    for ln in out.splitlines():
        m = RE_INSN.match(ln)
        if m:
            insns[int(m.group(1), 16)] = (len(m.group(2).split()), (m.group(3) or "").strip())
    return insns


GPR = {}
for _k, _names in enumerate(
    ("rax eax ax al ah", "rcx ecx cx cl ch", "rdx edx dx dl dh", "rbx ebx bx bl bh", "rsp esp sp spl", "rbp ebp bp bpl", "rsi esi si sil", "rdi edi di dil")
):
    GPR.update(dict.fromkeys(_names.split(), _k))
for _k in range(8, 16):
    GPR.update(dict.fromkeys((f"r{_k}", f"r{_k}d", f"r{_k}w", f"r{_k}b"), _k))
XMM = 100
SIZES = {"BYTE": 1, "WORD": 2, "DWORD": 4, "QWORD": 8, "XMMWORD": 16, "YMMWORD": 32, "ZMMWORD": 64}
CALLER_SAVED = {0, 1, 2, 6, 7, 8, 9, 10, 11} | {XMM + k for k in range(16)}
NO_WRITE = ("cmp", "test", "push", "j", "ucomis", "comis", "bt ", "ret", "leave", "ud2", "int3", "nop", "prefetch", "lfence", "mfence", "sfence", "endbr")
FIXED = {"syscall": {0, 1, 11}, "cqo": {2}, "cdq": {2}, "div": {0, 2}, "idiv": {0, 2}, "mul": {0, 2}, "cpuid": {0, 1, 2, 3}, "rdtsc": {0, 2}, "rdtscp": {0, 1, 2}, "xgetbv": {0, 2}}
RE_RELOAD = re.compile(r"^(?:mov|movs[sd]|movdqu|movups|vmov\w+)\s+\w+,.*\[rbp[+-]")


def written(asm):
    rep = asm.startswith("rep")
    asm = re.sub(r"^(?:lock|rep|repz|repnz|notrack|data16)\s+", "", asm)
    op, _, args = asm.partition(" ")
    args = [x.strip() for x in args.split(",")]
    if op == "call":
        return CALLER_SAVED, None
    if rep or op.startswith("stos"):
        return {1, 6, 7}, None
    if op in FIXED:
        return FIXED[op], None
    if op == "imul" and len(args) == 1:
        return {0, 2}, None
    if asm.startswith(NO_WRITE):
        return set(), None
    regs = set()
    if op.startswith("cmpxchg"):
        regs.add(0)
    dest = args[:2] if op in ("xchg", "xadd", "mulx") else args[:1]
    regs.update(GPR[x] for x in dest if x in GPR)
    m = re.match(r"^[xyz]mm(\d+)", args[0])
    if m:
        regs.add(XMM + int(m.group(1)))
    m = re.match(r"^(\w+) PTR \[rbp([+-])0x([0-9a-f]+)\]", args[0])
    if not m:
        return regs, None
    off = int(m.group(3), 16) * (1 if m.group(2) == "+" else -1)
    return regs, (off, off + SIZES[m.group(1)])


def read_ir(path):
    fns = []
    with open(path, encoding="utf-8") as f:
        for ln in f:
            if ln.startswith("fn @"):
                fns.append(({}, set()))
            elif fns and (m := re.match(r"^b(\d+)\((.*)\):", ln)):
                block = fns[-1][0][int(m.group(1))] = {int(x) for x in re.findall(r"%(\d+):", m.group(2))}
            elif fns and (m := re.match(r"^  %(\d+) = (\S+)", ln)):
                block.add(int(m.group(1)))
                if m.group(2) == "slot" or m.group(2).startswith("addr"):
                    fns[-1][1].add(int(m.group(1)))
    return fns


def key_of(place):
    if place.startswith(("reg x", "reg w")):
        return int(place[5:])
    if place.startswith("reg v"):
        return XMM + int(place[5:])
    m = re.match(r"^slot \[x29([+-]\d+)\] (\d+)$", place)
    return int(m.group(1)), int(m.group(1)) + int(m.group(2))


def verify_flow(funcs, insns, ir):
    n = dict.fromkeys(["ranges", "arrivals", "skipped at a shared pc"], 0)
    for fn in funcs:
        if not fn["locs"]:
            continue
        defined, addresses = ir[fn["id"]]
        vaddr = fn["vaddr"]
        pcs = []
        pc = 0
        while pc < fn["size"] and vaddr + pc in insns:
            pcs.append(pc)
            pc += insns[vaddr + pc][0]
        writes = [written(insns[vaddr + p][1]) for p in pcs]
        by_reg = {}
        stores = []
        for i, (regs, mem) in enumerate(writes):
            for r in regs:
                by_reg.setdefault(r, []).append(i)
            if mem:
                stores.append((i, mem))
        blocks = {}
        for b, p in fn["blocks"]:
            if p is not None:
                blocks.setdefault(p, []).append(b)
        starts = sorted(blocks)
        marks = sorted({x for loc in fn["locs"] for x in loc[2:]} | set(blocks))
        copies = [(e[2], e[3]) for e in fn["edges"]]
        spans = {}
        for v, place, lo, hi in fn["locs"]:
            n["ranges"] += 1
            key = key_of(place)
            spans.setdefault((v, key), []).append((lo, hi))
            if isinstance(key, int):
                hits = by_reg.get(key, [])
            elif v in addresses:
                continue
            else:
                hits = [i for i, m in stores if m[0] < key[1] and key[0] < m[1]]
            for at in range(bisect.bisect_left(hits, bisect.bisect_left(pcs, lo)), len(hits)):
                p = pcs[hits[at]]
                if p >= hi:
                    break
                k = bisect.bisect_left(marks, p + insns[vaddr + p][0])
                if k == len(marks) or marks[k] >= hi or any(a <= p < b for a, b in copies):
                    continue
                after = bisect.bisect_right(starts, p)
                if after < len(starts) and marks[k] >= starts[after]:
                    continue
                last = [i for i in hits[at:] if pcs[i] < marks[k]][-1]
                need(isinstance(key, int) and RE_RELOAD.match(insns[vaddr + pcs[last]][1]), fn, f"%{v} in {place}: overwritten at {hex(p)}")
        via = {}
        for p, bs in blocks.items():
            asm = insns[vaddr + p][1]
            if asm.startswith("jmp") and rel_target(asm) is not None:
                via.setdefault(rel_target(asm) - vaddr, set()).update(*(defined[b] for b in bs))
        at_block = {p: [k for k, rows in spans.items() if any(lo <= p < hi for lo, hi in rows)] for p in starts}
        for i, p in enumerate(pcs):
            size, asm = insns[vaddr + p]
            to = []
            if re.match(r"^j\w+\s", asm) and rel_target(asm) is not None:
                to.append(rel_target(asm) - vaddr)
            if not asm.startswith(("jmp", "ret", "ud2", "int3")):
                to.append(p + size)
            for q in to:
                if q not in blocks or q <= fn["entry"]:
                    continue
                if len(blocks[q]) > 1:
                    n["skipped at a shared pc"] += len(at_block[q])
                    continue
                for v, key in at_block[q]:
                    if v in defined[blocks[q][0]] or v in via.get(q, ()):
                        continue
                    n["arrivals"] += 1
                    fresh = q == p + size and any(lo == q for lo, _ in spans[(v, key)])
                    need(fresh or any(lo <= p < hi for lo, hi in spans[(v, key)]), fn, f"%{v} is not in its place on the way {hex(p)} to {hex(q)}")
    print("flow ok: " + ", ".join(f"{v} {k}" for k, v in n.items()))


def need(ok, fn, what):
    if not ok:
        raise AssertionError(f"{fn['sym']}: {what}")


def rel_target(asm):
    m = re.match(r"^\S+\s+([0-9a-f]+)\b", asm)
    return int(m.group(1), 16) if m else None


def imm_of(asm, reg):
    m = re.match(rf"^mov\s+{reg},0x([0-9a-f]+)$", asm)
    return int(m.group(1), 16) if m else None


def verify(map_path, elf_path, tool, ir_path=None):
    mode, text_vaddr, funcs = A.parse_map(map_path)
    with open(map_path, encoding="utf-8") as f:
        f.readline()
        if not f.readline().startswith("target x86_64-"):
            raise AssertionError("not a map of an x86-64 target")
    sec_addr, code = A.read_text_section(elf_path)
    if text_vaddr != sec_addr:
        raise AssertionError(f"text_vaddr {hex(text_vaddr)} is not {hex(sec_addr)}")
    insns = disassemble(elf_path, tool)
    n = dict.fromkeys(["blocks", "bypassed", "edges", "locs", "traps", "dropped jumps", "relocs", "epilogues", "saved", "probes", "without blocks"], 0)
    for fn in funcs:
        lo, size, vaddr = fn["text_lo"], fn["size"], fn["vaddr"]
        need(fn["text_hi"] - lo == size and vaddr == text_vaddr + lo and fn["text_hi"] <= len(code), fn, "range")

        def at(pc):
            return insns.get(vaddr + pc)

        def text(pc):
            got = at(pc)
            need(got is not None, fn, f"{hex(pc)} is not the start of an instruction")
            return got[1]

        need(not fn["frameless"], fn, "frameless")
        need(fn["entry"] <= size, fn, "entry")
        text(fn["entry"])
        total, locals_b, below = fn["frame"]
        need(total >= 16 + locals_b + below and total - 16 - locals_b - below in (0, 32, 64), fn, f"frame {fn['frame']}")
        need(fn["saved"][0] == ("x5", 0), fn, "rbp is not the first saved register")
        body = []
        pc = 0
        while pc < fn["entry"]:
            body.append((pc, text(pc)))
            pc += at(pc)[0]
        need(pc == fn["entry"], fn, "entry is inside an instruction")
        asms = [a for _, a in body]
        need(any(re.match(r"^push\s+rbp$", a) for a in asms) and any(re.match(r"^mov\s+rbp,rsp$", a) for a in asms), fn, "prologue")
        if locals_b and not any(p[0] == "fixed" for p in fn["probes"]):
            need(any(re.match(rf"^sub\s+rsp,{hex(locals_b)}$", a) for a in asms), fn, f"no sub rsp, {hex(locals_b)}")
        for reg, off in fn["saved"][1:]:
            n["saved"] += 1
            name = LOW_REGS[int(reg[1:])] if int(reg[1:]) < 8 else f"r{reg[1:]}"
            need(off < 0 and any(re.match(rf"^mov\s+QWORD PTR \[rbp-{hex(-off)}\],{name}$", a) for a in asms), fn, f"no save of {name} at {off}")
        for e in fn["epilogues"]:
            n["epilogues"] += 1
            pc = e
            while text(pc) != "ret":
                need(re.match(r"^(mov|leave|lea|pop|vzeroupper|mov\w*|add)\b", text(pc)), fn, f"epilogue {hex(e)}: {text(pc)}")
                pc += at(pc)[0]
        for p in fn["probes"]:
            n["probes"] += 1
            need(0 <= p[-2] < p[-1] <= fn["entry"], fn, "probe range")
            text(p[-2])
            text(p[-1])
            if p[0] == "fixed":
                need(p[2] * 4096 + p[3] == locals_b, fn, "probe pages")
        if not fn["blocks"]:
            n["without blocks"] += 1
            need(not fn["locs"] and not fn["edges"], fn, "places without blocks")
        else:
            need(fn["blocks"][0][1] == fn["entry"], fn, "entry is not b0")
        for k, (blk, pc) in enumerate(fn["blocks"]):
            n["blocks"] += 1
            need(blk == k, fn, "block order")
            if pc is None:
                n["bypassed"] += 1
                continue
            text(pc)
        for _, _, a, b in fn["edges"]:
            n["edges"] += 1
            need(0 <= a < b <= size, fn, "edge range")
            text(a)
            text(b)
        for _, place, a, b in fn["locs"]:
            n["locs"] += 1
            need(0 <= a < b <= size, fn, "loc range")
            text(a)
            need(not place.startswith("slot [sp") and not place.startswith("const") and place != "reg sp", fn, f"place {place}")
            if place.startswith("slot"):
                m = re.match(r"^slot \[x29([+-]\d+)\] (\d+)$", place)
                off, sz = int(m.group(1)), int(m.group(2))
                need(off >= 0 or (-off <= total and off + sz <= 0), fn, f"slot {place} outside the frame")
        for bpc, spc, kind, site, _ in fn["traps"]:
            n["traps"] += 1
            if bpc == spc:
                n["dropped jumps"] += 1
            else:
                need(re.match(r"^j\w+\s", text(bpc)) and rel_target(text(bpc)) == vaddr + spc, fn, f"trap at {hex(bpc)}: {text(bpc)}")
            pc = spc
            regs = {}
            for _ in range(8):
                for r in ("edi", "esi"):
                    got = imm_of(text(pc), r)
                    if got is not None:
                        regs[r] = got
                if text(pc).startswith(("call", "ud2", "int3")):
                    break
                pc += at(pc)[0]
            if text(pc).startswith("call"):
                need(regs == {"edi": A.TRAP_KINDS[kind], "esi": site}, fn, f"stub {hex(spc)} has {regs}, not {kind} {site}")
                need(text(pc + at(pc)[0]) == "ud2", fn, "no ud2 after the call")
        for off, kind, _, _ in fn["relocs"]:
            n["relocs"] += 1
            need(0 <= off < size and kind in ("x86_pc32", "abs64"), fn, f"reloc {kind}")
    print(f"verify-x64-map ok ({mode}): {len(funcs)} funcs, " + ", ".join(f"{v} {k}" for k, v in n.items()))
    if ir_path:
        verify_flow(funcs, insns, read_ir(ir_path))


if __name__ == "__main__":
    if len(sys.argv) not in (4, 5):
        print("usage: verify-x64-map.py MAP.TXT BINARY OBJDUMP [IR.TXT]", file=sys.stderr)
        sys.exit(2)
    verify(*sys.argv[1:])
