#!/usr/bin/env python3
import importlib.util
import os
import re
import struct
import subprocess
import sys
import tempfile


TRAP_KINDS = {
    "bounds": 0,
    "overflow": 1,
    "div_by_zero": 2,
    "assert": 3,
    "out_of_memory": 4,
    "stack_overflow": 5,
    "unwrap": 6,
    "unsupported_cpu": 7,
    "deadlock": 8,
    "contract": 9,
}

RE_FN = re.compile(
    r"^fn @(\d+) (\S+) text \[0x([0-9a-f]+), 0x([0-9a-f]+)\) vaddr 0x([0-9a-f]+) size (\d+) entry 0x([0-9a-f]+) frameless ([01])"
    r"(?: stub 0x([0-9a-f]+))?(?: alt_entry \[0x([0-9a-f]+), 0x([0-9a-f]+)\))?$"
)
RE_EPI = re.compile(r"^epilogue (none|(?:0x[0-9a-f]+(?: 0x[0-9a-f]+)*))$")
RE_FRAME = re.compile(r"^frame (\d+) locals (\d+) below (\d+)$")
RE_SAVED = re.compile(r"^saved ([xd]\d+) \[x29([+-]\d+)\]$")
RE_PROBE_FIXED = re.compile(r"^probe fixed (unroll|loop) pages (\d+) rest (\d+) pc \[0x([0-9a-f]+), 0x([0-9a-f]+)\)$")
RE_PROBE_RES = re.compile(r"^probe reserve slot (\d+) off ([+-]\d+) below (\d+) stride (\d+) pc \[0x([0-9a-f]+), 0x([0-9a-f]+)\)$")
RE_BLOCK = re.compile(r"^block b(\d+) (bypassed|0x[0-9a-f]+)$")
RE_EDGE = re.compile(r"^edge b(\d+) -> b(\d+) \[0x([0-9a-f]+), 0x([0-9a-f]+)\)$")
RE_LOC = re.compile(
    r"^loc %(\d+) (reg [wx]\d+|reg sp|reg v\d+|slot \[sp\+\d+\] \d+|slot \[x29[+-]\d+\] \d+|const 0x[0-9a-f]+) \[0x([0-9a-f]+), 0x([0-9a-f]+)\)$"
)
RE_TRAP = re.compile(
    r"^trap 0x([0-9a-f]+) -> 0x([0-9a-f]+) (\S+) site (\d+) (-|b\d+ i\d+)$"
)
RE_RELOC = re.compile(r"^reloc 0x([0-9a-f]+) (\S+) (\S+) ([+-]\d+)$")


def parse_map(path):
    with open(path, "r", encoding="utf-8") as f:
        return parse_lines([ln.rstrip("\n") for ln in f])


def parse_lines(lines):
    if len(lines) < 4:
        raise ValueError("map too short")
    if lines[0] != "stave.map 1":
        raise ValueError(f"bad header: {lines[0]}")
    if not lines[1].startswith("target "):
        raise ValueError(f"bad target line: {lines[1]}")
    if lines[2] not in ("mode debug", "mode release"):
        raise ValueError(f"bad mode line: {lines[2]}")
    m_tv = re.match(r"^text_vaddr 0x([0-9a-f]+)$", lines[3])
    if not m_tv:
        raise ValueError(f"bad text_vaddr line: {lines[3]}")
    text_vaddr = int(m_tv.group(1), 16)
    mode = lines[2].split()[1]
    funcs = []
    cur = None
    for ln in lines[4:]:
        if ln == "":
            continue
        m = RE_FN.match(ln)
        if m:
            cur = {
                "id": int(m.group(1)),
                "sym": m.group(2),
                "text_lo": int(m.group(3), 16),
                "text_hi": int(m.group(4), 16),
                "vaddr": int(m.group(5), 16),
                "size": int(m.group(6)),
                "entry": int(m.group(7), 16),
                "frameless": m.group(8) == "1",
                "stub": int(m.group(9), 16) if m.group(9) is not None else None,
                "alt": (int(m.group(10), 16), int(m.group(11), 16)) if m.group(10) is not None else None,
                "epilogues": [],
                "frame": None,
                "saved": [],
                "probes": [],
                "blocks": [],
                "edges": [],
                "locs": [],
                "traps": [],
                "relocs": [],
            }
            funcs.append(cur)
            continue
        if cur is None:
            raise ValueError(f"line before fn: {ln}")
        if m := RE_EPI.match(ln):
            if m.group(1) != "none":
                cur["epilogues"] = [int(x, 16) for x in m.group(1).split()]
        elif m := RE_FRAME.match(ln):
            cur["frame"] = (int(m.group(1)), int(m.group(2)), int(m.group(3)))
        elif m := RE_SAVED.match(ln):
            cur["saved"].append((m.group(1), int(m.group(2))))
        elif m := RE_PROBE_FIXED.match(ln):
            cur["probes"].append(("fixed", m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4), 16), int(m.group(5), 16)))
        elif m := RE_PROBE_RES.match(ln):
            cur["probes"].append(("reserve", int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5), 16), int(m.group(6), 16)))
        elif m := RE_BLOCK.match(ln):
            val = None if m.group(2) == "bypassed" else int(m.group(2), 16)
            cur["blocks"].append((int(m.group(1)), val))
        elif m := RE_EDGE.match(ln):
            cur["edges"].append((int(m.group(1)), int(m.group(2)), int(m.group(3), 16), int(m.group(4), 16)))
        elif m := RE_LOC.match(ln):
            cur["locs"].append((int(m.group(1)), m.group(2), int(m.group(3), 16), int(m.group(4), 16)))
        elif m := RE_TRAP.match(ln):
            cur["traps"].append((int(m.group(1), 16), int(m.group(2), 16), m.group(3), int(m.group(4)), m.group(5)))
        elif m := RE_RELOC.match(ln):
            cur["relocs"].append((int(m.group(1), 16), m.group(2), m.group(3), int(m.group(4))))
        else:
            raise ValueError(f"unrecognized line: {ln}")
    return mode, text_vaddr, funcs


def read_text_section(elf_path):
    with open(elf_path, "rb") as f:
        data = f.read()
    if data[:4] != b"\x7fELF":
        raise ValueError("not an ELF")
    e_shoff = struct.unpack_from("<Q", data, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
    shstr_off = struct.unpack_from("<Q", data, e_shoff + e_shstrndx * e_shentsize + 24)[0]
    shstr_sz = struct.unpack_from("<Q", data, e_shoff + e_shstrndx * e_shentsize + 32)[0]
    shstr = data[shstr_off:shstr_off + shstr_sz]
    for i in range(e_shnum):
        base = e_shoff + i * e_shentsize
        sh_name = struct.unpack_from("<I", data, base)[0]
        end = shstr.index(b"\x00", sh_name)
        name = shstr[sh_name:end].decode("ascii", errors="replace")
        if name == ".text":
            sh_addr = struct.unpack_from("<Q", data, base + 16)[0]
            sh_offset = struct.unpack_from("<Q", data, base + 24)[0]
            sh_size = struct.unpack_from("<Q", data, base + 32)[0]
            return sh_addr, data[sh_offset:sh_offset + sh_size]
    raise ValueError("no .text section")


def load_macho():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "formal", "scripts", "a64leaf", "macho.py")
    spec = importlib.util.spec_from_file_location("macho", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read_program(map_path, path):
    macho = load_macho()
    with open(path, "rb") as f:
        if not macho.is_macho(f.read(4)):
            return parse_map(map_path), read_text_section(path), None
    with open(map_path, "r", encoding="utf-8") as f:
        fitted = macho.load(path, f.read())
    for line in fitted.summary():
        print(line)
    return parse_lines(fitted.map.split("\n")), (fitted.base, fitted.code()), fitted


def disassemble(path, objdump_bin, macho_text):
    if macho_text is None or "LLVM" in subprocess.check_output([objdump_bin, "--version"], text=True):
        return objdump_insns([objdump_bin, "-d", path])
    base, code = macho_text
    with tempfile.NamedTemporaryFile() as raw:
        raw.write(code)
        raw.flush()
        return objdump_insns([objdump_bin, "-D", "-z", "-b", "binary", "-m", "aarch64", f"--adjust-vma=0x{base:x}", raw.name])


def decode_branch_target(word, pc):
    if (word & 0x7C000000) == 0x14000000:
        imm = word & 0x03FFFFFF
        if imm & 0x02000000:
            imm -= 0x04000000
        return pc + imm * 4
    if (word & 0xFF000010) == 0x54000000 or (word & 0x7E000000) == 0x34000000:
        imm = (word >> 5) & 0x7FFFF
        if imm & 0x40000:
            imm -= 0x80000
        return pc + imm * 4
    if (word & 0x7E000000) == 0x36000000:
        imm = (word >> 5) & 0x3FFF
        if imm & 0x2000:
            imm -= 0x4000
        return pc + imm * 4
    return None


def objdump_insns(command):
    out = subprocess.check_output(command, text=True, stderr=subprocess.PIPE)
    insns = {}
    re_line = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(.+)$")
    for ln in out.splitlines():
        m = re_line.match(ln)
        if m:
            insns[int(m.group(1), 16)] = (int(m.group(2), 16), m.group(3).strip())
    return insns


def loc_sort_key(v, place, llo, lhi):
    if place.startswith(("reg x", "reg w")):
        return (v, 0, int(place[5:]), 0, 0, llo, lhi)
    if place == "reg sp":
        return (v, 1, 0, 0, 0, llo, lhi)
    if place.startswith("reg v"):
        return (v, 2, int(place[5:]), 0, 0, llo, lhi)
    if place.startswith("slot [sp+"):
        m = re.match(r"^slot \[sp\+(\d+)\] (\d+)$", place)
        return (v, 3, 0, int(m.group(2)), int(m.group(1)), llo, lhi)
    if place.startswith("slot [x29"):
        m = re.match(r"^slot \[x29([+-]\d+)\] (\d+)$", place)
        return (v, 4, 0, int(m.group(2)), int(m.group(1)), llo, lhi)
    return (v, 5, 0, 0, int(place.split()[1], 16), llo, lhi)


def verify(map_path, elf_path, objdump_bin):
    (mode, text_vaddr, funcs), (sec_addr, sec_bytes), fitted = read_program(map_path, elf_path)
    if text_vaddr != sec_addr:
        raise AssertionError(f"text_vaddr mismatch: map {hex(text_vaddr)} vs ELF {hex(sec_addr)}")
    insns = disassemble(elf_path, objdump_bin, fitted and (sec_addr, sec_bytes))

    stats = {
        "funcs": len(funcs),
        "blocks": 0,
        "edges": 0,
        "locs": 0,
        "traps": 0,
        "relocs": 0,
        "epilogues": 0,
        "probes": 0,
    }

    for fn in funcs:
        lo, hi, sz, vaddr = fn["text_lo"], fn["text_hi"], fn["size"], fn["vaddr"]
        assert hi - lo == sz, f"{fn['sym']}: hi-lo != size"
        assert vaddr == text_vaddr + lo, f"{fn['sym']}: vaddr mismatch"
        assert hi <= len(sec_bytes), f"{fn['sym']}: past .text end"
        assert fn["entry"] <= sz and (fn["entry"] & 3) == 0, f"{fn['sym']}: bad entry"
        code = sec_bytes[lo:hi]

        if fn["stub"] is not None:
            stub_off = fn["stub"]
            assert stub_off + 4 <= len(sec_bytes), f"{fn['sym']}: stub out of .text"
            sw = struct.unpack_from("<I", sec_bytes, stub_off)[0]
            if sw == 0xD503245F:
                assert stub_off + 8 <= len(sec_bytes), f"{fn['sym']}: bti stub out of .text"
                bw = struct.unpack_from("<I", sec_bytes, stub_off + 4)[0]
                assert (bw & 0xFC000000) == 0x14000000, f"{fn['sym']}: bti stub is not B"
                stgt = decode_branch_target(bw, stub_off + 4)
            else:
                assert (sw & 0xFC000000) == 0x14000000, f"{fn['sym']}: stub is not B"
                stgt = decode_branch_target(sw, stub_off)
            assert stgt == lo, f"{fn['sym']}: stub targets {hex(stgt)} != {hex(lo)}"

        if fn["frame"] is None:
            raise AssertionError(f"{fn['sym']}: missing frame line")
        total, locals_b, below = fn["frame"]
        if fn["frameless"]:
            assert total == 0, f"{fn['sym']}: frameless total != 0"
            assert not fn["saved"], f"{fn['sym']}: frameless has saved regs"
        else:
            assert total == 16 + locals_b + below, f"{fn['sym']}: frame total mismatch"
            assert fn["saved"][0] == ("x29", 0) and fn["saved"][1] == ("x30", 8), f"{fn['sym']}: missing x29/x30 save"
            if fn["alt"] is None:
                p_off = 0
                for _ in range(2):
                    if p_off >= fn["entry"]:
                        break
                    wp, asmp = insns.get(vaddr + p_off, (None, ""))
                    if wp is not None and (asmp.startswith("bti") or asmp == "paciasp" or wp in (0xD503245F, 0xD503233F)):
                        p_off += 4
                        continue
                    break
                w0, asm0 = insns.get(vaddr + p_off, (None, ""))
                assert w0 is not None and asm0.startswith("stp") and "x29, x30" in asm0, (
                    f"{fn['sym']}: expected stp x29, x30 at {hex(vaddr + p_off)}, got {asm0}"
                )

        for ep in fn["epilogues"]:
            stats["epilogues"] += 1
            assert ep < sz and (ep & 3) == 0, f"{fn['sym']}: bad epilogue {hex(ep)}"
            ea = vaddr + ep
            assert ea in insns, f"{fn['sym']}: epilogue {hex(ea)} missing in objdump"
            found_ret = False
            for step in range(ep, min(sz, ep + 128), 4):
                _, asm_t = insns.get(vaddr + step, (None, ""))
                if asm_t == "ret":
                    found_ret = True
                    break
            assert found_ret, f"{fn['sym']}: no ret found starting at epilogue {hex(ea)}"

        for p in fn["probes"]:
            stats["probes"] += 1
            plo, phi = p[-2], p[-1]
            assert 0 <= plo < phi <= fn["entry"], f"{fn['sym']}: bad probe pc range"
            if p[0] == "fixed":
                assert any(
                    insns.get(vaddr + off, (0, ""))[0] == 0xD14007FF
                    for off in range(plo, phi, 4)
                ), (
                    f"{fn['sym']}: fixed probe missing sub sp, sp, #4096"
                )
            else:
                assert any("adrp" in insns.get(vaddr + off, (0, ""))[1] for off in range(plo, phi, 4)), (
                    f"{fn['sym']}: reserve probe missing adrp"
                )

        for idx, (blk, bpc) in enumerate(fn["blocks"]):
            assert blk == idx, f"{fn['sym']}: blocks out of order"
            stats["blocks"] += 1
            if bpc is not None:
                assert 0 <= bpc <= sz and (bpc & 3) == 0, f"{fn['sym']}: bad block pc"
                if bpc < sz:
                    assert (vaddr + bpc) in insns or bpc >= fn["entry"], f"{fn['sym']}: block pc not in objdump"

        for fb, tb, elo, ehi in fn["edges"]:
            stats["edges"] += 1
            assert 0 <= elo < ehi <= sz and (elo & 3) == 0 and (ehi & 3) == 0, f"{fn['sym']}: bad edge range"

        prev_loc = None
        for v, place, llo, lhi in fn["locs"]:
            stats["locs"] += 1
            assert 0 <= llo < lhi <= sz, f"{fn['sym']}: bad loc range"
            key = loc_sort_key(v, place, llo, lhi)
            if prev_loc is not None:
                assert prev_loc <= key, f"{fn['sym']}: locs not sorted: {prev_loc} > {key}"
                if prev_loc[:5] == key[:5]:
                    assert llo > prev_loc[6], f"{fn['sym']}: locs not coalesced: {prev_loc} vs {key}"
            prev_loc = key

        for bpc, spc, kind, site, blk_ref in fn["traps"]:
            stats["traps"] += 1
            assert kind in TRAP_KINDS, f"{fn['sym']}: unknown trap kind {kind}"
            assert 0 <= bpc < sz and 0 <= spc < sz, f"{fn['sym']}: trap pc out of range"
            bw = struct.unpack_from("<I", code, bpc)[0]
            tgt = decode_branch_target(bw, bpc)
            assert tgt == spc, f"{fn['sym']}: trap branch {hex(bpc)} targets {tgt} != {hex(spc)}"
            sw_stub, sasm = insns.get(vaddr + spc, (0, ""))
            assert sasm.startswith("mov\tw0,") or sasm.startswith("brk") or sasm.startswith("udf") or sw_stub == 0, (
                f"{fn['sym']}: trap stub {hex(vaddr + spc)} unexpected insn: {sasm}"
            )

        for roff, rkind, rsym, radd in fn["relocs"]:
            stats["relocs"] += 1
            assert 0 <= roff < sz and (roff & 3) == 0, f"{fn['sym']}: bad reloc offset"
            _, rasm = insns.get(vaddr + roff, (0, ""))
            if rkind == "a64_branch26":
                assert rasm.startswith("bl\t") or rasm.startswith("b\t"), f"{fn['sym']}: bad branch26 insn {rasm}"
            elif rkind == "a64_adr_page21":
                assert rasm.startswith("adrp\t"), f"{fn['sym']}: bad adrp insn {rasm}"
            elif rkind == "a64_add_lo12":
                assert rasm.startswith("add\t"), f"{fn['sym']}: bad add_lo12 insn {rasm}"
            elif rkind.startswith("a64_ldst_lo12_"):
                assert rasm.startswith("ldr") or rasm.startswith("str"), f"{fn['sym']}: bad ldst_lo12 insn {rasm}"

    print(
        f"verify-a64-map ok ({mode}): {stats['funcs']} funcs, {stats['blocks']} blocks, "
        f"{stats['edges']} edges, {stats['locs']} locs, {stats['traps']} traps, "
        f"{stats['relocs']} relocs, {stats['epilogues']} epilogues, {stats['probes']} probes"
    )


if __name__ == "__main__":
    if len(sys.argv) != 4:
        print("usage: verify-a64-map.py MAP.TXT BINARY OBJDUMP", file=sys.stderr)
        sys.exit(2)
    verify(sys.argv[1], sys.argv[2], sys.argv[3])
