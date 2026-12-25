#!/usr/bin/env python3
import argparse
import bisect
import concurrent.futures
import json
import math
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

CARDS_DIR = Path(__file__).resolve().parent
REPO_ROOT = CARDS_DIR.parent.parent

A64_LDST = {
    "ldr", "ldrb", "ldrh", "ldrsb", "ldrsh", "ldrsw",
    "ldur", "ldurb", "ldurh", "ldursb", "ldursh", "ldursw",
    "ldp", "ldpsw", "ldxr", "ldxrb", "ldxrh", "ldaxr", "ldar", "ldarb", "ldarh",
    "str", "strb", "strh", "stur", "sturb", "sturh",
    "stp", "stxr", "stxrb", "stxrh", "stlxr", "stlr", "stlrb", "stlrh",
    "ld1", "ld1r", "ld2", "ld3", "ld4", "st1", "st2", "st3", "st4",
}

A64_CBRANCH = {
    "cbz", "cbnz", "tbz", "tbnz",
}

A64_CALL = {"bl", "blr"}

X64_CALL = {"call"}

X64_CBRANCH = {
    "je", "jne", "jz", "jnz", "ja", "jae", "jb", "jbe",
    "jg", "jge", "jl", "jle", "js", "jns", "jo", "jno",
    "jp", "jnp", "jpe", "jpo", "jcxz", "jecxz", "jrcxz",
}

X64_STACK_REF = re.compile(r"\[[^\]]*\b(?:rsp|rbp|esp|ebp)\b|\(%(?:rsp|rbp|esp|ebp)\)")
A64_STACK_REF = re.compile(r"\[\s*(?:sp|x29)\b")
TRACE_RE = re.compile(r"\[[^/\]]+/([0-9a-fA-F]+)/")
A64_DIS_RE = re.compile(r"^\s*([0-9a-fA-F]+):\s+([a-z][a-z0-9.]*)\s*(.*)$")
X64_DIS_RE = re.compile(r"^\s*([0-9a-fA-F]+):\s+([a-z][a-z0-9]*)\s*(.*)$")
HEX_ADDR_RE = re.compile(r"\b(?:0x)?([0-9a-fA-F]{4,})\b")


def host_target():
    m = platform.machine().lower()
    if m in ("aarch64", "arm64"):
        return "aarch64-linux"
    return "x86_64-linux"


def resolve_stave():
    s = os.environ.get("STAVE_STAGE1_BIN")
    if s:
        return s
    cand = REPO_ROOT / "target/seed/verify/release/B"
    if cand.is_file() and os.access(cand, os.X_OK):
        return str(cand)
    return "stave"


def resolve_betool():
    b = os.environ.get("STAVE_BETOOL_BIN")
    if b:
        return b
    cand = REPO_ROOT / "target/seed/verify/release/betool"
    if cand.is_file() and os.access(cand, os.X_OK):
        return str(cand)
    return "betool"


def resolve_tool(target, kind):
    if target == "aarch64-linux":
        cands = {
            "nm": ["aarch64-linux-gnu-nm", "llvm-nm-19", "llvm-nm", "nm"],
            "objdump": ["aarch64-linux-gnu-objdump", "llvm-objdump-19", "llvm-objdump", "objdump"],
            "addr2line": ["aarch64-linux-gnu-addr2line", "llvm-addr2line-19", "llvm-addr2line", "addr2line"],
        }[kind]
    else:
        cands = {
            "nm": ["nm", "llvm-nm-19", "llvm-nm"],
            "objdump": ["objdump", "llvm-objdump-19", "llvm-objdump"],
            "addr2line": ["llvm-addr2line-19", "llvm-addr2line", "addr2line"],
        }[kind]
    for c in cands:
        p = shutil.which(c)
        if p:
            return p
    raise RuntimeError(f"missing tool {kind} for {target}")


def resolve_cc(target, cc_pref):
    if target == "aarch64-linux":
        cross_gcc = shutil.which("aarch64-linux-gnu-gcc")
        if host_target() == "aarch64-linux":
            if cc_pref == "clang":
                return ["clang", "-fuse-ld=lld"], "clang"
            return ["gcc"], "gcc"
        if cc_pref == "gcc":
            if cross_gcc:
                return [cross_gcc], "gcc"
            clang = shutil.which("clang")
            if not clang:
                raise RuntimeError("neither aarch64-linux-gnu-gcc nor clang found")
            return [clang, "--target=aarch64-linux-gnu", "-fuse-ld=lld"], "clang(fallback-for-gcc)"
        clang = shutil.which("clang")
        if not clang:
            if cross_gcc:
                return [cross_gcc], "gcc(fallback-for-clang)"
            raise RuntimeError("clang not found for aarch64-linux cross build")
        return [clang, "--target=aarch64-linux-gnu", "-fuse-ld=lld"], "clang"
    if cc_pref == "clang":
        clang = shutil.which("clang")
        if not clang:
            raise RuntimeError("clang not found")
        return [clang], "clang"
    gcc = shutil.which("gcc")
    if not gcc:
        raise RuntimeError("gcc not found")
    return [gcc], "gcc"


def load_cards(selected):
    cards = []
    if selected:
        for name in selected:
            d = CARDS_DIR / name
            if not (d / "card.toml").is_file():
                raise RuntimeError(f"card not found: {name}")
            cards.append(d)
    else:
        for entry in sorted(CARDS_DIR.iterdir()):
            if entry.is_dir() and (entry / "card.toml").is_file():
                cards.append(entry)
    return cards


def build_icount(work_dir, target):
    out = work_dir / f"icount_{target}"
    if out.is_file():
        return str(out)
    cc_cmd, _ = resolve_cc(target, "gcc" if shutil.which("gcc") else "clang")
    cmd = cc_cmd + ["-O2", "-o", str(out), str(CARDS_DIR / "icount.c")]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if r.returncode != 0:
        raise RuntimeError(f"failed to build icount: {r.stderr}")
    return str(out)


def pick_tracer(target, tracer_opt, work_dir):
    if tracer_opt == "qemu":
        return "qemu", None
    if tracer_opt == "ptrace":
        return "ptrace", build_icount(work_dir, target)
    if target == host_target():
        try:
            p = build_icount(work_dir, target)
            return "ptrace", p
        except Exception:
            return "qemu", None
    return "qemu", None


def parse_symbols(nm_tool, exe_path):
    r = subprocess.run([nm_tool, "-n", str(exe_path)], capture_output=True, text=True, timeout=30)
    if r.returncode != 0:
        raise RuntimeError(f"nm failed on {exe_path}: {r.stderr}")
    syms = []
    for line in r.stdout.splitlines():
        parts = line.split()
        if len(parts) >= 3:
            try:
                addr = int(parts[0], 16)
            except ValueError:
                continue
            sym_type = parts[1]
            name = parts[2]
            if sym_type in ("T", "t", "W", "w"):
                syms.append((addr, name))
    syms.sort()
    return syms


def sym_bounds(syms, targets):
    for i, (addr, name) in enumerate(syms):
        if name in targets:
            end = syms[i + 1][0] if i + 1 < len(syms) else addr + 0x10000
            return name, addr, end
    for i, (addr, name) in enumerate(syms):
        for t in targets:
            if name.endswith("." + t):
                end = syms[i + 1][0] if i + 1 < len(syms) else addr + 0x10000
                return name, addr, end
    return None, 0, 0


def sym_ranges(syms, is_stave, include_main=False):
    out = []
    skip_c = {"_start", "memcpy", "memset", "memmove", "memcmp"}
    if not include_main:
        skip_c.add("main")
    for i, (addr, name) in enumerate(syms):
        end = syms[i + 1][0] if i + 1 < len(syms) else addr + 0x10000
        if end <= addr:
            continue
        if is_stave:
            if name.startswith("main.") and (include_main or name != "main.main"):
                out.append((name, addr, end))
        else:
            if name in skip_c or name.startswith("card_") or name.startswith("write_") or name.startswith("sys_"):
                continue
            if name.startswith("_"):
                continue
            out.append((name, addr, end))
    return out


def parse_disasm(objdump_tool, target, exe_path, start, end):
    cmd = [objdump_tool, "-d", "--no-show-raw-insn"]
    if target == "x86_64-linux":
        cmd += ["-M", "intel"]
    cmd += [f"--start-address={hex(start)}", f"--stop-address={hex(end)}", str(exe_path)]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
    if r.returncode != 0:
        raise RuntimeError(f"objdump failed: {r.stderr}")
    insns = []
    pat = A64_DIS_RE if target == "aarch64-linux" else X64_DIS_RE
    for line in r.stdout.splitlines():
        m = pat.match(line)
        if not m:
            continue
        addr = int(m.group(1), 16)
        op = m.group(2)
        if target == "aarch64-linux":
            ops = m.group(3).split("//")[0].strip()
        else:
            ops = m.group(3).split("#")[0].strip()
        insns.append((addr, op, ops))
    return insns


def is_cbranch(target, op):
    if target == "aarch64-linux":
        return op in A64_CBRANCH or op.startswith("b.")
    return op in X64_CBRANCH


def is_call(target, op):
    if target == "aarch64-linux":
        return op in A64_CALL
    return op in X64_CALL


def is_frame_mem(target, op, ops):
    if target == "aarch64-linux":
        return op in A64_LDST and bool(A64_STACK_REF.search(ops))
    if not X64_STACK_REF.search(ops):
        return False
    if op in ("lea", "push", "pop", "add", "sub", "mov", "cmp", "test", "xor", "and", "or", "imul", "shl", "shr", "sar", "movzx", "movsx", "movsxd", "movss", "movsd", "movaps", "movups", "movdqa", "movdqu", "vmovaps", "vmovups", "vmovdqa", "vmovdqu", "vmovss", "vmovsd", "addss", "addsd", "subss", "subsd", "mulss", "mulsd", "divss", "divsd", "comiss", "comisd", "ucomiss", "ucomisd", "inc", "dec", "neg", "not", "setne", "sete", "setg", "setl", "setge", "setle", "seta", "setb", "setae", "setbe", "cmove", "cmovne", "cmovg", "cmovl", "cmovge", "cmovle", "cmova", "cmovb", "cmovae", "cmovbe", "pxor", "paddd", "paddq", "paddb", "paddw", "movd", "movq", "adc", "sbb", "xchg", "lock"):
        return True
    return op.startswith("mov") or op.startswith("vmov") or op.startswith("add") or op.startswith("sub")


def branch_target(target, ops, cur_start, cur_end):
    matches = HEX_ADDR_RE.findall(ops)
    if not matches:
        return None
    for s in reversed(matches):
        try:
            a = int(s, 16)
        except ValueError:
            continue
        if a >= 0x1000:
            return a
    return None


def addr_to_sym(syms, addrs, pc):
    i = bisect.bisect_right(addrs, pc) - 1
    if i >= 0:
        return syms[i][1]
    return ""


def is_cold_sym(name):
    if not name:
        return False
    low = name.lower()
    return ("panic" in low) or ("trap" in low) or ("bounds" in low) or ("overflow" in low) or ("fail" in low) or ("abort" in low) or ("unwrap" in low)


def run_and_trace(exe_path, target, tracer_mode, icount_bin, trace_file, pin_cpu=None):
    clean_env = {}
    if tracer_mode == "ptrace":
        cmd = [icount_bin, "-o", str(trace_file)]
        if pin_cpu is not None:
            cmd += ["-c", str(pin_cpu)]
        cmd += ["--", str(exe_path)]
        r = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=120,
            env=clean_env,
        )
        if r.returncode != 0:
            raise RuntimeError(f"exec failed ({r.returncode}) for {exe_path}: {r.stderr}")
        counts = {}
        total = 0
        with open(trace_file, "r", encoding="utf-8", errors="replace") as f:
            for line in f:
                parts = line.split()
                if len(parts) == 2 and parts[0] == "total":
                    total = int(parts[1])
                elif len(parts) == 2:
                    pc = int(parts[0], 16)
                    counts[pc] = int(parts[1])
        return r.stdout, total, counts
    qemu_name = "qemu-aarch64" if target == "aarch64-linux" else "qemu-x86_64"
    qemu = shutil.which(qemu_name)
    if not qemu:
        raise RuntimeError(f"missing emulator {qemu_name} for {target}")
    with open(trace_file, "wb") as tf:
        r = subprocess.run(
            [qemu, "-one-insn-per-tb", "-d", "exec,nochain", str(exe_path)],
            stdout=subprocess.PIPE,
            stderr=tf,
            timeout=180,
            env=clean_env,
        )
    if r.returncode != 0:
        raise RuntimeError(f"{qemu_name} failed ({r.returncode}) for {exe_path}")
    counts = {}
    total = 0
    with open(trace_file, "r", encoding="utf-8", errors="replace") as f:
        for line in f:
            if line.startswith("Trace "):
                m = TRACE_RE.search(line)
                if m:
                    pc = int(m.group(1), 16)
                    counts[pc] = counts.get(pc, 0) + 1
                    total += 1
    return r.stdout.decode("utf-8", errors="replace"), total, counts


def analyze_hot(target, objdump_tool, nm_tool, exe_path, counts, hot_names, is_stave=False):
    syms = parse_symbols(nm_tool, exe_path)
    addrs = [s[0] for s in syms]
    sym_name, hstart, hend = sym_bounds(syms, hot_names)
    hot_hit = False
    if sym_name is not None:
        for pc, cnt in counts.items():
            if hstart <= pc < hend and cnt > 0:
                hot_hit = True
                break
    ranges = sym_ranges(syms, is_stave, include_main=(not hot_hit))
    disasm_cache = {}

    def get_disasm(start, end):
        key = (start, end)
        if key not in disasm_cache:
            disasm_cache[key] = parse_disasm(objdump_tool, target, exe_path, start, end)
        return disasm_cache[key]

    if is_stave and (sym_name is not None or ranges):
        sym_map = {}
        for i, (addr, name) in enumerate(syms):
            end = syms[i + 1][0] if i + 1 < len(syms) else addr + 0x10000
            if end > addr:
                sym_map[name] = (addr, end)
        included = {r[0] for r in ranges}
        roots = [sym_name] if (hot_hit and sym_name in sym_map) else [r[0] for r in ranges]
        visited = set(roots)
        queue = list(roots)
        while queue:
            cur = queue.pop()
            bounds = sym_map.get(cur)
            if bounds is None:
                continue
            s, e = bounds
            for _, op, ops in get_disasm(s, e):
                if is_call(target, op):
                    tgt = branch_target(target, ops, s, e)
                    if tgt is None:
                        continue
                    tsym = addr_to_sym(syms, addrs, tgt)
                    if not tsym or tsym in visited:
                        continue
                    if tsym == "main.main" and hot_hit:
                        continue
                    if tsym.startswith("main.") or tsym.startswith("std."):
                        visited.add(tsym)
                        queue.append(tsym)
                        if tsym not in included and tsym in sym_map:
                            ts, te = sym_map[tsym]
                            ranges.append((tsym, ts, te))
                            included.add(tsym)
    if sym_name is None and not ranges:
        return {
            "sym": None,
            "hot_insns": 0,
            "hot_static": 0,
            "frame": 0,
            "checks": 0,
            "calls": 0,
            "rows": [],
            "max_cnt": 0,
        }
    all_insns = []
    for rname, start, end in ranges:
        for addr, op, ops in get_disasm(start, end):
            all_insns.append((addr, op, ops, rname, start, end))
    max_cnt = 0
    for addr, _, _, _, _, _ in all_insns:
        c = counts.get(addr, 0)
        if c > max_cnt:
            max_cnt = c
    if max_cnt == 0:
        return {
            "sym": sym_name or (ranges[0][0] if ranges else None),
            "hot_insns": 0,
            "hot_static": 0,
            "frame": 0,
            "checks": 0,
            "calls": 0,
            "rows": [],
            "max_cnt": 0,
        }
    thresh = 0.05 * max_cnt
    cold_thresh = 0.01 * max_cnt
    hot_insns = 0
    hot_static = 0
    frame = 0
    checks = 0
    calls = 0
    rows = []
    for addr, op, ops, rname, start, end in all_insns:
        c = counts.get(addr, 0)
        if c >= thresh:
            hot_static += 1
            hot_insns += c
            if is_frame_mem(target, op, ops):
                frame += 1
            if is_call(target, op):
                calls += 1
            if is_cbranch(target, op):
                tgt = branch_target(target, ops, start, end)
                if tgt is not None:
                    tsym = addr_to_sym(syms, addrs, tgt)
                    tcnt = counts.get(tgt, 0)
                    if is_cold_sym(tsym) or tcnt < cold_thresh:
                        checks += 1
            rows.append((addr, c, op, ops))
    return {
        "sym": sym_name or (ranges[0][0] if ranges else None),
        "hot_insns": hot_insns,
        "hot_static": hot_static,
        "frame": frame,
        "checks": checks,
        "calls": calls,
        "rows": rows,
        "max_cnt": max_cnt,
    }


def build_stave(card_dir, work_dir, target, stave_bin, betool_bin):
    stv_src = card_dir / "card.stv"
    elf_out = work_dir / "stv.elf"
    env = os.environ.copy()
    env.setdefault("STAVE_STD_DIR", str(REPO_ROOT))
    cmd = [
        stave_bin,
        "build",
        "--release",
        "--names",
        "--target",
        target,
        "--dump=opt",
        f"--dump-dir={work_dir}",
        "-o",
        str(elf_out),
        str(stv_src),
    ]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=180, env=env)
    if r.returncode != 0:
        raise RuntimeError(f"stave build failed for {card_dir.name}:\n{r.stderr}\n{r.stdout}")
    return elf_out


def build_c(card_dir, work_dir, target, cc_cmd, no_vec):
    c_src = card_dir / "card.c"
    elf_out = work_dir / "c.elf"
    cmd = cc_cmd + [
        f"-I{CARDS_DIR}",
        "-nostdlib",
        "-static",
        "-ffreestanding",
        "-fno-builtin",
        "-fno-stack-protector",
        "-ffp-contract=off",
        "-O2",
        "-g",
    ]
    if no_vec:
        cmd.append("-fno-tree-vectorize")
    if target == "x86_64-linux":
        cmd += ["-no-pie"]
    cmd += [str(c_src), "-o", str(elf_out)]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    if r.returncode != 0:
        raise RuntimeError(f"C build failed for {card_dir.name}:\n{r.stderr}\n{r.stdout}")
    return elf_out


def addr2line_map(tool, exe_path, addrs):
    if not addrs:
        return {}
    cmd = [tool, "-e", str(exe_path), "-f", "-s"] + [hex(a) for a in addrs]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
    if r.returncode != 0:
        return {}
    lines = r.stdout.splitlines()
    out = {}
    for i, a in enumerate(addrs):
        idx = i * 2 + 1
        if idx < len(lines):
            out[a] = lines[idx].strip()
    return out


def eval_card(card_dir, target, cc_cmd, no_vec, tracer_mode, icount_bin, stave_bin, betool_bin, base_tmp, pin_cpu=None):
    name = card_dir.name
    with open(card_dir / "card.toml", "rb") as f:
        cfg = tomllib.load(f)
    group = cfg.get("group", "unknown")
    limits = cfg.get(target, {})
    work_dir = Path(tempfile.mkdtemp(prefix=f"{name}_", dir=base_tmp))
    try:
        nm_tool = resolve_tool(target, "nm")
        objdump_tool = resolve_tool(target, "objdump")
        stv_elf = build_stave(card_dir, work_dir, target, stave_bin, betool_bin)
        c_elf = build_c(card_dir, work_dir, target, cc_cmd, no_vec)
        stv_out, stv_total, stv_counts = run_and_trace(stv_elf, target, tracer_mode, icount_bin, work_dir / "stv.trace", pin_cpu=pin_cpu)
        c_out, c_total, c_counts = run_and_trace(c_elf, target, tracer_mode, icount_bin, work_dir / "c.trace", pin_cpu=pin_cpu)
        stv_hot = analyze_hot(target, objdump_tool, nm_tool, stv_elf, stv_counts, ("main.hot", "hot", "card.hot"), is_stave=True)
        c_hot = analyze_hot(target, objdump_tool, nm_tool, c_elf, c_counts, ("hot",), is_stave=False)
        reasons = []
        if stv_out != c_out:
            reasons.append(f"stdout mismatch: stave={stv_out.strip()!r} c={c_out.strip()!r}")
        if stv_hot["sym"] is None:
            reasons.append("missing stave hot symbol")
        if c_hot["sym"] is None:
            reasons.append("missing c hot symbol")
        if "max_hot_insns" in limits and stv_hot["hot_insns"] > limits["max_hot_insns"]:
            reasons.append(f"max_hot_insns {stv_hot['hot_insns']} > {limits['max_hot_insns']}")
        if "max_frame" in limits and stv_hot["frame"] > limits["max_frame"]:
            reasons.append(f"max_frame {stv_hot['frame']} > {limits['max_frame']}")
        if "max_checks" in limits and stv_hot["checks"] > limits["max_checks"]:
            reasons.append(f"max_checks {stv_hot['checks']} > {limits['max_checks']}")
        if "max_calls" in limits and stv_hot["calls"] > limits["max_calls"]:
            reasons.append(f"max_calls {stv_hot['calls']} > {limits['max_calls']}")
        ratio = (stv_total / c_total) if c_total > 0 else 0.0
        hot_ratio = (stv_hot["hot_insns"] / c_hot["hot_insns"]) if c_hot["hot_insns"] > 0 else 0.0
        return {
            "name": name,
            "group": group,
            "status": "PASS" if not reasons else "FAIL",
            "reasons": reasons,
            "stdout": stv_out.strip(),
            "stave_total": stv_total,
            "c_total": c_total,
            "ratio": ratio,
            "stave_hot": stv_hot["hot_insns"],
            "c_hot": c_hot["hot_insns"],
            "hot_ratio": hot_ratio,
            "stave_hot_static": stv_hot["hot_static"],
            "c_hot_static": c_hot["hot_static"],
            "frame": stv_hot["frame"],
            "c_frame": c_hot["frame"],
            "checks": stv_hot["checks"],
            "c_checks": c_hot["checks"],
            "calls": stv_hot["calls"],
            "c_calls": c_hot["calls"],
            "limits": limits,
            "stave_rows": stv_hot["rows"],
            "c_rows": c_hot["rows"],
            "stv_elf": str(stv_elf),
            "c_elf": str(c_elf),
            "work_dir": str(work_dir),
        }
    except Exception as e:
        return {
            "name": name,
            "group": group,
            "status": "FAIL",
            "reasons": [str(e)],
            "stdout": "",
            "stave_total": 0,
            "c_total": 0,
            "ratio": 0.0,
            "stave_hot": 0,
            "c_hot": 0,
            "hot_ratio": 0.0,
            "stave_hot_static": 0,
            "c_hot_static": 0,
            "frame": 0,
            "c_frame": 0,
            "checks": 0,
            "c_checks": 0,
            "calls": 0,
            "c_calls": 0,
            "limits": limits,
            "work_dir": str(work_dir),
        }


def cleanup_dir(p):
    if not p or not os.path.exists(p):
        return
    for root, dirs, files in os.walk(p, topdown=False):
        for fn in files:
            try:
                os.unlink(os.path.join(root, fn))
            except OSError:
                pass
        for dn in dirs:
            try:
                os.rmdir(os.path.join(root, dn))
            except OSError:
                pass
    try:
        os.rmdir(p)
    except OSError:
        pass


def geomean(vals):
    pos = [v for v in vals if v > 0]
    if not pos:
        return 0.0
    return math.exp(sum(math.log(v) for v in pos) / len(pos))


def print_pair(res, target):
    a2l = resolve_tool(target, "addr2line")
    s_addrs = [r[0] for r in res.get("stave_rows", [])]
    c_addrs = [r[0] for r in res.get("c_rows", [])]
    c_lines = addr2line_map(a2l, res["c_elf"], c_addrs) if "c_elf" in res else {}
    s_lines = addr2line_map(a2l, res["stv_elf"], s_addrs) if "stv_elf" in res else {}
    print(f"PAIR {res['name']} target={target} status={res['status']}")
    print(
        f"STAVE hot_dyn={res['stave_hot']} static={res['stave_hot_static']} "
        f"frame={res['frame']} checks={res['checks']} calls={res['calls']} total={res['stave_total']}"
    )
    print(
        f"C     hot_dyn={res['c_hot']} static={res['c_hot_static']} "
        f"frame={res['c_frame']} checks={res['c_checks']} calls={res['c_calls']} total={res['c_total']}"
    )
    s_fmt = []
    for addr, cnt, op, ops in res.get("stave_rows", []):
        loc = s_lines.get(addr, "")
        if loc in ("??:0", "??:?"):
            loc = ""
        text = f"{cnt:6d}  {addr:x}: {op} {ops}".rstrip()
        if loc:
            text += f"  [{loc}]"
        s_fmt.append(text)
    c_fmt = []
    for addr, cnt, op, ops in res.get("c_rows", []):
        loc = c_lines.get(addr, "")
        if loc in ("??:0", "??:?"):
            loc = ""
        text = f"{cnt:6d}  {addr:x}: {op} {ops}".rstrip()
        if loc:
            text += f"  [{loc}]"
        c_fmt.append(text)
    width = max(
        60,
        max((len(x) for x in s_fmt), default=0),
        max((len(x) for x in c_fmt), default=0),
    )
    print("-" * (width * 2 + 3))
    print(f"{'STAVE HOT LOOP':<{width}} | {'C HOT LOOP':<{width}}")
    print("-" * (width * 2 + 3))
    n = max(len(s_fmt), len(c_fmt))
    for i in range(n):
        left = s_fmt[i] if i < len(s_fmt) else ""
        right = c_fmt[i] if i < len(c_fmt) else ""
        print(f"{left:<{width}} | {right:<{width}}")
    print("-" * (width * 2 + 3))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("names", nargs="*")
    ap.add_argument("--target", default=host_target())
    ap.add_argument("--cc", default="clang" if host_target() != "x86_64-linux" else "gcc", choices=["gcc", "clang"])
    ap.add_argument("--no-vec", action="store_true")
    ap.add_argument("--pair", default=None)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--json", dest="json_path", default=None)
    ap.add_argument("--tracer", default="auto", choices=["auto", "qemu", "ptrace"])
    args = ap.parse_args()

    target = args.target
    if target not in ("aarch64-linux", "x86_64-linux"):
        print(f"unsupported target: {target}", file=sys.stderr)
        return 2

    cc_cmd, cc_desc = resolve_cc(target, args.cc)
    if "fallback" in cc_desc:
        print(f"note: requested --cc {args.cc} for {target}, using {cc_desc}: {' '.join(cc_cmd)}", file=sys.stderr)

    stave_bin = resolve_stave()
    betool_bin = resolve_betool()

    base_tmp = Path(tempfile.mkdtemp(prefix="stave_cards_"))
    try:
        tracer_mode, icount_bin = pick_tracer(target, args.tracer, base_tmp)
        if args.pair:
            cards = load_cards([args.pair])
            res = eval_card(cards[0], target, cc_cmd, args.no_vec, tracer_mode, icount_bin, stave_bin, betool_bin, base_tmp)
            print_pair(res, target)
            return 0 if res["status"] == "PASS" else 1

        cards = load_cards(args.names)
        allowed_cpus = sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else []
        results = []
        if args.jobs <= 1 or len(cards) <= 1:
            for i, c in enumerate(cards):
                pin_cpu = allowed_cpus[i % len(allowed_cpus)] if allowed_cpus else None
                r = eval_card(c, target, cc_cmd, args.no_vec, tracer_mode, icount_bin, stave_bin, betool_bin, base_tmp, pin_cpu=pin_cpu)
                cleanup_dir(r.pop("work_dir", None))
                r.pop("stave_rows", None)
                r.pop("c_rows", None)
                r.pop("stv_elf", None)
                r.pop("c_elf", None)
                results.append(r)
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
                futs = [
                    ex.submit(
                        eval_card,
                        c,
                        target,
                        cc_cmd,
                        args.no_vec,
                        tracer_mode,
                        icount_bin,
                        stave_bin,
                        betool_bin,
                        base_tmp,
                        allowed_cpus[i % len(allowed_cpus)] if allowed_cpus else None,
                    )
                    for i, c in enumerate(cards)
                ]
                for fut in futs:
                    r = fut.result()
                    cleanup_dir(r.pop("work_dir", None))
                    r.pop("stave_rows", None)
                    r.pop("c_rows", None)
                    r.pop("stv_elf", None)
                    r.pop("c_elf", None)
                    results.append(r)

        print(
            f"{'CARD':<14} {'GROUP':<8} {'STAVE_TOT':>10} {'C_TOT':>10} {'RATIO':>6} "
            f"{'STAVE_HOT':>10} {'C_HOT':>10} {'HRAT':>6} {'FRM':>4} {'CHK':>4} {'CLL':>4} {'STATUS':<6}"
        )
        passed = 0
        failed = 0
        for r in results:
            if r["status"] == "PASS":
                passed += 1
            else:
                failed += 1
            print(
                f"{r['name']:<14} {r['group']:<8} {r['stave_total']:>10d} {r['c_total']:>10d} {r['ratio']:>6.2f} "
                f"{r['stave_hot']:>10d} {r['c_hot']:>10d} {r['hot_ratio']:>6.2f} "
                f"{r['frame']:>4d} {r['checks']:>4d} {r['calls']:>4d} {r['status']:<6}"
            )
            for reason in r["reasons"]:
                print(f"  FAIL {r['name']}: {reason}")

        groups = {}
        for r in results:
            groups.setdefault(r["group"], []).append(r)
        print(
            f"SUMMARY {passed}/{len(results)} PASS target={target} cc={cc_desc} "
            f"vec={'off' if args.no_vec else 'on'} tracer={tracer_mode} "
            f"geomean_total={geomean([r['ratio'] for r in results]):.3f} "
            f"geomean_hot={geomean([r['hot_ratio'] for r in results]):.3f}"
        )
        for g in ("scalar", "native", "programs"):
            if g in groups:
                gr = groups[g]
                print(
                    f"GROUP {g:<8} n={len(gr):<2d} "
                    f"geomean_total={geomean([r['ratio'] for r in gr]):.3f} "
                    f"geomean_hot={geomean([r['hot_ratio'] for r in gr]):.3f}"
                )

        if args.json_path:
            payload = {
                "target": target,
                "cc": cc_desc,
                "no_vec": args.no_vec,
                "tracer": tracer_mode,
                "passed": passed,
                "failed": failed,
                "geomean_total": geomean([r["ratio"] for r in results]),
                "geomean_hot": geomean([r["hot_ratio"] for r in results]),
                "cards": results,
            }
            Path(args.json_path).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

        return 0 if failed == 0 else 1
    finally:
        cleanup_dir(str(base_tmp))


if __name__ == "__main__":
    sys.exit(main())
