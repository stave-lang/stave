#!/usr/bin/env python3
import os
import struct
import subprocess
import sys
import tempfile


def le32(w):
    return struct.pack("<I", w & 0xFFFFFFFF)


def encode_add_reg(sf, rd, rn, rm):
    return (sf << 31) | 0x0B000000 | (rm << 16) | (rn << 5) | rd


def encode_sub_reg(sf, rd, rn, rm):
    return (sf << 31) | 0x4B000000 | (rm << 16) | (rn << 5) | rd


def encode_add_imm(sf, rd, rn, imm12):
    return (sf << 31) | 0x11000000 | ((imm12 & 0xFFF) << 10) | (rn << 5) | rd


def encode_sub_imm(sf, rd, rn, imm12):
    return (sf << 31) | 0x51000000 | ((imm12 & 0xFFF) << 10) | (rn << 5) | rd


def encode_and_reg(sf, rd, rn, rm):
    return (sf << 31) | 0x0A000000 | (rm << 16) | (rn << 5) | rd


def encode_orr_reg(sf, rd, rn, rm):
    return (sf << 31) | 0x2A000000 | (rm << 16) | (rn << 5) | rd


def encode_eor_reg(sf, rd, rn, rm):
    return (sf << 31) | 0x4A000000 | (rm << 16) | (rn << 5) | rd


def encode_lsl_imm(sf, rd, rn, amt):
    bits = 64 if sf else 32
    immr = (-amt) % bits
    imms = bits - 1 - amt
    n = sf
    return (sf << 31) | 0x53000000 | (n << 22) | (immr << 16) | (imms << 10) | (rn << 5) | rd


def encode_lsr_reg(sf, rd, rn, rm):
    return (sf << 31) | 0x1AC02400 | (rm << 16) | (rn << 5) | rd


def encode_asr_reg(sf, rd, rn, rm):
    return (sf << 31) | 0x1AC02800 | (rm << 16) | (rn << 5) | rd


def encode_movz(sf, rd, imm16):
    return (sf << 31) | 0x52800000 | ((imm16 & 0xFFFF) << 5) | rd


def encode_csel(sf, rd, rn, rm, cond):
    return (sf << 31) | 0x1A800000 | (rm << 16) | ((cond & 0xF) << 12) | (rn << 5) | rd


def encode_cmp_reg(sf, rn, rm):
    return (sf << 31) | 0x6B00001F | (rm << 16) | (rn << 5)


def encode_ldr_uoff(size, rd, rn, imm12):
    return (size << 30) | 0x39400000 | ((imm12 & 0xFFF) << 10) | (rn << 5) | rd


def encode_ldrs_uoff(size, rd, rn, imm12):
    return (size << 30) | 0x39800000 | ((imm12 & 0xFFF) << 10) | (rn << 5) | rd


def encode_str_uoff(size, rt, rn, imm12):
    return (size << 30) | 0x39000000 | ((imm12 & 0xFFF) << 10) | (rn << 5) | rt


def encode_ret(rn=30):
    return 0xD65F0000 | (rn << 5)


def encode_bcond(cond, off_words):
    return 0x54000000 | ((off_words & 0x7FFFF) << 5) | (cond & 0xF)


def encode_brk(imm16):
    return 0xD4200000 | ((imm16 & 0xFFFF) << 5)


def encode_bl(off_words):
    return 0x94000000 | (off_words & 0x3FFFFFF)


def encode_sxtb(sf, rd, rn):
    return (sf << 31) | 0x13001C00 | (sf << 22) | (rn << 5) | rd


def encode_sxtw(rd, rn):
    return 0x93407C00 | (rn << 5) | rd


def encode_b(off_words):
    return 0x14000000 | (off_words & 0x3FFFFFF)


def encode_cbz(sf, rt, off_words):
    return (sf << 31) | 0x34000000 | ((off_words & 0x7FFFF) << 5) | rt


def encode_str_preidx(size, rt, rn, imm9):
    return (size << 30) | 0x38000C00 | ((imm9 & 0x1FF) << 12) | (rn << 5) | rt


def encode_cbnz(sf, rt, off_words):
    return (sf << 31) | 0x35000000 | ((off_words & 0x7FFFF) << 5) | rt


def encode_uxtb(rd, rn):
    return 0x53001C00 | (rn << 5) | rd


def encode_sxth(sf, rd, rn):
    return (sf << 31) | 0x13003C00 | (sf << 22) | (rn << 5) | rd


def encode_uxth(rd, rn):
    return 0x53003C00 | (rn << 5) | rd


def run_checker(exe, ir_path, code_bytes, map_text=None, trap_text=None, base="0x1000"):
    with tempfile.TemporaryDirectory() as td:
        bin_path = os.path.join(td, "code.bin")
        with open(bin_path, "wb") as f:
            f.write(code_bytes)
        cmd = [exe, "--ir", ir_path, "--code", bin_path, "--base", base, "--fn", "0"]
        if map_text is not None:
            map_path = os.path.join(td, "code.map")
            with open(map_path, "w") as f:
                f.write(map_text)
            cmd.extend(["--map", map_path])
        if trap_text is not None:
            trap_path = os.path.join(td, "trap.tbl")
            with open(trap_path, "w") as f:
                f.write(trap_text)
            cmd.extend(["--trap-table", trap_path])
        r = subprocess.run(cmd, capture_output=True, text=True)
        out = (r.stdout + r.stderr).strip()
        return r.returncode == 0, out


def make_ir(fn_text, types_text="type t0 int s 64", extra=""):
    lines = ['stave.ir 4 "aarch64-linux" release opt', types_text]
    if extra:
        lines.append(extra)
    lines.append(fn_text)
    return "\n".join(lines) + "\n"


def make_map(sym, size, entry_off=0, blocks=None, locs=None, frameless=True, locals_sz=0):
    lines = [
        "stave.map 1",
        "target aarch64-none",
        "mode release",
        "text_vaddr 0x1000",
        f"fn @0 {sym} text [0x0, 0x{size:x}) vaddr 0x1000 size {size} entry 0x{entry_off:x} frameless {'1' if frameless else '0'}",
        "epilogue none",
        f"frame {0 if frameless else 16 + locals_sz} locals {locals_sz} below 0",
    ]
    for b in (blocks or []):
        lines.append(b)
    for l in (locs or []):
        lines.append(l)
    return "\n".join(lines) + "\n"


def main():
    if len(sys.argv) < 2:
        sys.exit(2)
    exe = sys.argv[1]
    nop = 0xD503201F
    ret = encode_ret(30)
    stp_fp_lr = 0xA9BF7BFD
    mov_fp_sp = 0x910003FD
    ldp_fp_lr = 0xA8C17BFD
    dmb_ish = 0xD5033BBF
    mrs_tpidr = 0xD53BD040

    cases = [
        ("add_i64", make_ir("fn @0 add_i64(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = add.wrap t0 %0 %1\n  ret %2\n}"),
         b"".join(le32(x) for x in [encode_add_reg(1, 0, 0, 1), ret]),
         make_map("add_i64", 8), None,
         [
             ("wrong_alu_op_add_to_sub", lambda bs: le32(encode_sub_reg(1, 0, 0, 1)) + bs[4:], None),
             ("wrong_alu_op_add_to_and", lambda bs: le32(encode_and_reg(1, 0, 0, 1)) + bs[4:], None),
             ("wrong_alu_op_add_to_orr", lambda bs: le32(encode_orr_reg(1, 0, 0, 1)) + bs[4:], None),
             ("wrong_alu_op_add_to_eor", lambda bs: le32(encode_eor_reg(1, 0, 0, 1)) + bs[4:], None),
             ("wrong_width_x_to_w", lambda bs: le32(encode_add_reg(0, 0, 0, 1)) + bs[4:], None),
             ("wrong_return_reg", lambda bs: le32(encode_add_reg(1, 2, 0, 1)) + bs[4:], None),
             ("wrong_ret_reg", lambda bs: bs[:4] + le32(encode_ret(0)), None),
             ("dropped_ret_to_nop", lambda bs: bs[:4] + le32(nop), None),
             ("dropped_alu_to_nop", lambda bs: le32(nop) + bs[4:], None),
             ("illegal_opcode", lambda bs: le32(0xDEADBEEF) + bs[4:], None),
             ("system_op_mrs", lambda bs: le32(mrs_tpidr) + bs[4:], None),
             ("direct_call_bl", lambda bs: le32(encode_bl(4)) + bs[4:], None),
             ("atomic_barrier_dmb", lambda bs: le32(dmb_ish) + bs[4:], None),
             ("clobbered_callee_saved_x19", lambda bs: le32(encode_orr_reg(1, 19, 31, 0)) + bs[4:], None),
             ("wrong_src_reg", lambda bs: le32(encode_add_reg(1, 0, 0, 2)) + bs[4:], None),
             ("bad_map_entry_off", lambda bs: bs, make_map("add_i64", 8, entry_off=4)),
             ("bad_map_entry_unaligned", lambda bs: bs, make_map("add_i64", 8, entry_off=2)),
             ("bad_map_entry_oob", lambda bs: bs, make_map("add_i64", 8, entry_off=16)),
         ]),
        ("sub_i64", make_ir("fn @0 sub_i64(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = sub.wrap t0 %0 %1\n  ret %2\n}"),
         b"".join(le32(x) for x in [encode_sub_reg(1, 0, 0, 1), ret]),
         make_map("sub_i64", 8), None,
         [
             ("swapped_operands_sub", lambda bs: le32(encode_sub_reg(1, 0, 1, 0)) + bs[4:], None),
         ]),
        ("inc_i64", make_ir("fn @0 inc_i64(t0) -> t0 {\nb0(%0: t0):\n  %1 = add.wrap t0 %0 1\n  ret %1\n}"),
         b"".join(le32(x) for x in [encode_add_imm(1, 0, 0, 1), ret]),
         make_map("inc_i64", 8), None,
         [
             ("wrong_imm_add", lambda bs: le32(encode_add_imm(1, 0, 0, 2)) + bs[4:], None),
             ("flipped_add_sub_imm", lambda bs: le32(encode_sub_imm(1, 0, 0, 1)) + bs[4:], None),
         ]),
        ("shl3_i64", make_ir("fn @0 shl3_i64(t0) -> t0 {\nb0(%0: t0):\n  %1 = shl.wrap t0 %0 3\n  ret %1\n}"),
         b"".join(le32(x) for x in [encode_lsl_imm(1, 0, 0, 3), ret]),
         make_map("shl3_i64", 8), None,
         [
             ("wrong_shift_amount", lambda bs: le32(encode_lsl_imm(1, 0, 0, 4)) + bs[4:], None),
         ]),
        ("shr_u64", make_ir("fn @0 shr_u64(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = shr.wrap t0 %0 %1\n  ret %2\n}", "type t0 int u 64"),
         b"".join(le32(x) for x in [encode_lsr_reg(1, 0, 0, 1), ret]),
         make_map("shr_u64", 8), None,
         [
             ("wrong_shift_kind_lsr_to_asr", lambda bs: le32(encode_asr_reg(1, 0, 0, 1)) + bs[4:], None),
         ]),
        ("sext_i8", make_ir("fn @0 sext_i8(t1) -> t0 {\nb0(%0: t1):\n  %1 = cast t0 %0\n  ret %1\n}", "type t0 int s 64\ntype t1 int s 8"),
         b"".join(le32(x) for x in [encode_sxtb(1, 0, 0), ret]),
         make_map("sext_i8", 8), None,
         [
             ("wrong_sign_ext_sxtb_to_uxtb", lambda bs: le32(encode_uxtb(0, 0)) + bs[4:], None),
         ]),
        ("zext_u16", make_ir("fn @0 zext_u16(t1) -> t0 {\nb0(%0: t1):\n  %1 = cast t0 %0\n  ret %1\n}", "type t0 int u 64\ntype t1 int u 16"),
         b"".join(le32(x) for x in [encode_uxth(0, 0), ret]),
         make_map("zext_u16", 8), None,
         [
             ("wrong_zero_ext_uxth_to_sxth", lambda bs: le32(encode_sxth(1, 0, 0)) + bs[4:], None),
         ]),
        ("const_i64", make_ir("fn @0 const_i64() -> t0 {\nb0():\n  ret 42\n}"),
         b"".join(le32(x) for x in [encode_movz(1, 0, 42), ret]),
         make_map("const_i64", 8), None,
         [
             ("wrong_const_movz", lambda bs: le32(encode_movz(1, 0, 43)) + bs[4:], None),
         ]),
        ("max_i64", make_ir("fn @0 max_i64(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = lt t1 %0 %1\n  %3 = select t0 %2 %1 %0\n  ret %3\n}", "type t0 int s 64\ntype t1 bool"),
         b"".join(le32(x) for x in [encode_cmp_reg(1, 0, 1), encode_csel(1, 0, 1, 0, 0xB), ret]),
         make_map("max_i64", 12), None,
         [
             ("flipped_cond_lt_to_ge", lambda bs: bs[:4] + le32(encode_csel(1, 0, 1, 0, 0xA)) + bs[8:], None),
             ("wrong_cmp_signed_to_unsigned", lambda bs: bs[:4] + le32(encode_csel(1, 0, 1, 0, 0x3)) + bs[8:], None),
         ]),
        ("load_u32", make_ir("fn @0 load_u32(t1) -> t0 {\nb0(%0: t1):\n  %1 = load t0 %0\n  ret %1\n}", "type t0 int u 32\ntype t1 ptr const t0"),
         b"".join(le32(x) for x in [encode_ldr_uoff(2, 0, 0, 0), ret]),
         make_map("load_u32", 8), None,
         [
             ("wrong_load_width_w_to_x", lambda bs: le32(encode_ldr_uoff(3, 0, 0, 0)) + bs[4:], None),
             ("wrong_load_signed_w_to_sw", lambda bs: le32(encode_ldrs_uoff(2, 0, 0, 0)) + bs[4:], None),
             ("wrong_mem_offset", lambda bs: le32(encode_ldr_uoff(2, 0, 0, 1)) + bs[4:], None),
         ]),
        ("store_u32", make_ir("fn @0 store_u32(t1, t0) {\nb0(%0: t1, %1: t0):\n  store () %0 %1\n  ret\n}", "type t0 int u 32\ntype t1 ptr mut t0"),
         b"".join(le32(x) for x in [encode_str_uoff(2, 1, 0, 0), ret]),
         make_map("store_u32", 8), None,
         [
             ("wrong_store_width_w_to_x", lambda bs: le32(encode_str_uoff(3, 1, 0, 0)) + bs[4:], None),
             ("dropped_store", lambda bs: le32(nop) + bs[4:], None),
             ("wrong_store_value", lambda bs: le32(encode_str_uoff(2, 2, 0, 0)) + bs[4:], None),
         ]),
        ("checked_add", make_ir("fn @0 checked_add(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = add t0 %0 %1 !0\n  ret %2\n}", "type t0 int s 64", "site 0 \"a.stv\" 1 1 checked_add"),
         b"".join(le32(x) for x in [
             stp_fp_lr, mov_fp_sp,
             0xAB010000,
             encode_bcond(0x6, 3),
             ldp_fp_lr, ret,
             encode_brk(0x101),
         ]),
         make_map("checked_add", 28, entry_off=8, frameless=False, locals_sz=0),
         "stub 0x1018 overflow 0\n",
         [
             ("dropped_trap_to_nop", lambda bs: bs[:12] + le32(nop) + bs[16:], None),
             ("wrong_trap_kind_brk", lambda bs: bs[:24] + le32(encode_brk(0x100)) + bs[28:], None),
             ("flipped_trap_branch_cond", lambda bs: bs[:12] + le32(encode_bcond(0x7, 3)) + bs[16:], None),
             ("wrong_branch_target_trap", lambda bs: bs[:12] + le32(encode_bcond(0x6, 2)) + bs[16:], None),
             ("missing_epilogue_ldp", lambda bs: bs[:16] + le32(nop) + bs[20:], None),
         ]),
        ("add_wrap_i32", make_ir("fn @0 add_wrap_i32(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = add.wrap t0 %0 %1\n  ret %2\n}", "type t0 int s 32"),
         b"".join(le32(x) for x in [encode_add_reg(0, 0, 0, 1), encode_sxtw(0, 0), ret]),
         make_map("add_wrap_i32", 12), None,
         [
             ("add_wrap_i32_missing_sxtw", lambda bs: bs[:4] + le32(ret) + bs[8:], None),
         ]),
        ("and_i8", make_ir("fn @0 and_i8(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = and t0 %0 %1\n  ret %2\n}", "type t0 int s 8"),
         b"".join(le32(x) for x in [encode_and_reg(0, 0, 0, 1), encode_sxtb(1, 0, 0), ret]),
         make_map("and_i8", 12), None,
         [
             ("and_i8_missing_sxtb", lambda bs: bs[:4] + le32(ret) + bs[8:], None),
         ]),
        ("load_i32", make_ir("fn @0 load_i32(t1) -> t0 {\nb0(%0: t1):\n  %1 = load t0 %0\n  ret %1\n}", "type t0 int s 32\ntype t1 ptr const t0"),
         b"".join(le32(x) for x in [encode_ldrs_uoff(2, 0, 0, 0), ret]),
         make_map("load_i32", 8), None,
         [
             ("load_i32_unsigned_ldr", lambda bs: le32(encode_ldr_uoff(2, 0, 0, 0)) + bs[4:], None),
         ]),
        ("leaf_prologue_mov", make_ir("fn @0 leaf_prologue_mov(t0) -> t0 {\nb0(%0: t0):\n  ret %0\n}", "type t0 int s 64"),
         b"".join(le32(x) for x in [
             stp_fp_lr, mov_fp_sp,
             encode_orr_reg(1, 10, 31, 0),
             encode_orr_reg(1, 0, 31, 10),
             ldp_fp_lr, ret,
         ]),
         make_map("leaf_prologue_mov", 24, entry_off=12, frameless=False, locals_sz=0),
         None,
         [
             ("prologue_bad_target_fp", lambda bs: bs[:8] + le32(encode_orr_reg(1, 29, 31, 0)) + bs[12:], None),
             ("prologue_bad_target_lr", lambda bs: bs[:8] + le32(encode_orr_reg(1, 30, 31, 0)) + bs[12:], None),
         ]),
        ("leaf_prologue_spill", make_ir("fn @0 leaf_prologue_spill(t0) -> t0 {\nb0(%0: t0):\n  ret %0\n}", "type t0 int s 64"),
         b"".join(le32(x) for x in [
             stp_fp_lr, mov_fp_sp,
             encode_sub_imm(1, 31, 31, 16),
             encode_str_uoff(3, 0, 31, 0),
             encode_ldr_uoff(3, 0, 31, 0),
             encode_add_imm(1, 31, 31, 16),
             ldp_fp_lr, ret,
         ]),
         make_map("leaf_prologue_spill", 32, entry_off=16, frameless=False, locals_sz=16),
         None,
         [
             ("prologue_bad_str_base", lambda bs: bs[:12] + le32(encode_str_uoff(3, 0, 0, 0)) + bs[16:], None),
             ("prologue_bad_str_writeback", lambda bs: bs[:12] + le32(encode_str_preidx(3, 0, 31, -16)) + bs[16:], None),
         ]),
    ]

    reentry_cases = [
        ("prologue_reentry_mov",
         make_ir("fn @0 reentry_mov(t0) -> t0 {\nb0(%0: t0):\n  br b0(%0)\n}", "type t0 int s 64"),
         b"".join(le32(x) for x in [
             stp_fp_lr, mov_fp_sp,
             encode_orr_reg(1, 10, 31, 0),
             encode_b(0),
             ldp_fp_lr, ret,
         ]),
         make_map("reentry_mov", 24, entry_off=12, frameless=False, locals_sz=0),
         None),
        ("prologue_reentry_spill",
         make_ir("fn @0 reentry_spill(t0) -> t0 {\nb0(%0: t0):\n  br b0(%0)\n}", "type t0 int s 64"),
         b"".join(le32(x) for x in [
             stp_fp_lr, mov_fp_sp,
             encode_sub_imm(1, 31, 31, 16),
             encode_str_uoff(3, 0, 31, 0),
             encode_b(0),
             encode_ldr_uoff(3, 0, 31, 0),
             encode_add_imm(1, 31, 31, 16),
             ldp_fp_lr, ret,
         ]),
         make_map("reentry_spill", 36, entry_off=16, frameless=False, locals_sz=16),
         None),
    ]

    total = 0
    refused = 0
    passed_clean = 0
    with tempfile.TemporaryDirectory() as td:
        for name, ir_text, code_bytes, map_text, trap_text, mutations in cases:
            ir_path = os.path.join(td, f"{name}.ir")
            with open(ir_path, "w") as f:
                f.write(ir_text)
            ok, out = run_checker(exe, ir_path, code_bytes, map_text, trap_text)
            if ok:
                passed_clean += 1
            print(f"BASE {name} {'OK' if ok else 'SKIP'} {out}")
            for mut_name, mut_fn, mut_map in mutations:
                total += 1
                m_bytes = mut_fn(code_bytes)
                m_map = mut_map if mut_map is not None else map_text
                mok, mout = run_checker(exe, ir_path, m_bytes, m_map, trap_text)
                if not mok:
                    refused += 1
                    print(f"PLANTED {mut_name} REFUSED {mout}")
                else:
                    print(f"PLANTED {mut_name} ACCEPTED {mout}")
        for rname, ir_text, code_bytes, map_text, trap_text in reentry_cases:
            total += 1
            ir_path = os.path.join(td, f"{rname}.ir")
            with open(ir_path, "w") as f:
                f.write(ir_text)
            mok, mout = run_checker(exe, ir_path, code_bytes, map_text, trap_text)
            if not mok and "badBranchTarget" in mout:
                refused += 1
                print(f"PLANTED {rname} REFUSED {mout}")
            else:
                print(f"PLANTED {rname} ACCEPTED {mout}")
    print(f"PLANTED_SUMMARY refused={refused} total={total} base_ok={passed_clean}/{len(cases)}")
    if refused != total or passed_clean != len(cases):
        sys.exit(1)


if __name__ == "__main__":
    main()
