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


def words(ws):
    return b"".join(le32(w) for w in ws)


def patch(edits):
    def run(bs):
        ws = list(struct.unpack(f"<{len(bs) // 4}I", bs))
        for i, w in edits.items():
            ws[i] = w
        return words(ws)
    return run


VERDICTS = {
    0: ("ACCEPT ",),
    1: ("REFUSE ", "refused: readerRefused("),
    2: ("error: map of another program: ", "error: bad map file: ", "error: bad trap table: "),
}


def run_checker(exe, ir_path, code_bytes, map_text=None, trap_text=None, base="0x1000", handler=None):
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
        if handler is not None:
            cmd.extend(["--linked", handler])
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        out = (r.stdout + r.stderr).strip()
        if not out.startswith(VERDICTS.get(r.returncode, ())):
            sys.exit(f"planted: a64leaf ended with {r.returncode} on {os.path.basename(ir_path)}\n{out[-2000:]}")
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
             ("map_text_past_the_file", lambda bs: bs, make_map("add_i64", 64)),
             ("map_text_empty", lambda bs: bs, make_map("add_i64", 0)),
             ("map_vaddr_elsewhere", lambda bs: bs, make_map("add_i64", 8).replace("vaddr 0x1000 size", "vaddr 0x2000 size")),
             ("map_without_the_function", lambda bs: bs, make_map("add_i64", 8).replace("fn @0", "fn @1")),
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

    loop_blocks = ["block b1 0x8", "block b2 0x14", "block b3 0x20"]
    loop_locs = [
        "loc %1 reg x0 [0x8, 0x14)", "loc %2 reg x1 [0x8, 0x14)", "loc %3 reg x2 [0x8, 0x14)",
        "loc %5 reg x0 [0x14, 0x20)", "loc %6 reg x1 [0x14, 0x20)", "loc %7 reg x2 [0x14, 0x20)",
        "loc %10 reg x2 [0x20, 0x28)",
    ]
    fill_blocks = ["block b1 0x4", "block b2 0x8", "block b3 0x18"]
    fill_locs = [
        "loc %3 reg x0 [0x4, 0x8)", "loc %4 reg x1 [0x4, 0x8)", "loc %5 reg x2 [0x4, 0x8)",
        "loc %6 reg x0 [0x8, 0x18)", "loc %7 reg x1 [0x8, 0x18)", "loc %8 reg x2 [0x8, 0x18)",
    ]
    diamond_blocks = ["block b1 0x4", "block b2 0xc", "block b3 0x10"]
    diamond_locs = [
        "loc %3 reg x1 [0x4, 0xc)", "loc %4 reg x2 [0x4, 0xc)",
        "loc %6 reg x1 [0xc, 0x10)", "loc %7 reg x2 [0xc, 0x10)", "loc %9 reg x0 [0x10, 0x18)",
    ]

    cases += [
        ("loop", make_ir("fn @0 loop(t0) -> t0 {\nb0(%0: t0):\n  br b1(%0, 0, 0)\nb1(%1: t0, %2: t0, %3: t0):\n  %4 = sub.wrap t0 %2 %1\n  cbr %4 b2(%1, %2, %3) b3(%3)\nb2(%5: t0, %6: t0, %7: t0):\n  %8 = add.wrap t0 %7 %6\n  %9 = add.wrap t0 %6 1\n  br b1(%5, %9, %8)\nb3(%10: t0):\n  ret %10\n}", "type t0 int u 64"),
         words([
             0xD2800001, 0xD2800002, 0xCB000023, 0xB5000043, 0x14000004, 0x8B010042, 0x91000421, 0x17FFFFFB,
             0xAA0203E0, 0xD65F03C0,
         ]),
         make_map("loop", 40, blocks=loop_blocks, locs=loop_locs), None,
         [
             ("loop_wrong_counter_start", patch({0: 0xD2800021}), None),
             ("loop_wrong_sum_start", patch({1: 0xD2800022}), None),
             ("loop_exit_sense_flipped", patch({3: 0xB4000043}), None),
             ("loop_exit_test_32_bit", patch({3: 0x35000043}), None),
             ("loop_wrong_step", patch({6: 0x91000821}), None),
             ("loop_step_32_bit", patch({6: 0x11000421}), None),
             ("loop_step_dropped", patch({6: 0xD503201F}), None),
             ("loop_step_before_use", patch({5: 0x91000421, 6: 0x8B010042}), None),
             ("loop_back_edge_skips_test", patch({7: 0x17FFFFFE}), None),
             ("loop_back_edge_to_entry", patch({7: 0x17FFFFF9}), None),
             ("loop_exit_into_body", patch({4: 0x14000001}), None),
             ("loop_returns_counter", patch({8: 0xAA0103E0}), None),
             ("loop_limit_clobbered", patch({5: 0x8B010040}), None),
             ("loop_locs_swapped", lambda bs: bs, make_map("loop", 40, blocks=loop_blocks, locs=[loop_locs[0], "loc %2 reg x2 [0x8, 0x14)", "loc %3 reg x1 [0x8, 0x14)"] + loop_locs[3:])),
             ("loop_block_pc_late", lambda bs: bs, make_map("loop", 40, blocks=["block b1 0xc"] + loop_blocks[1:], locs=loop_locs)),
             ("loop_block_pc_early", lambda bs: bs, make_map("loop", 40, blocks=["block b1 0x4"] + loop_blocks[1:], locs=loop_locs)),
             ("loop_block_not_in_map", lambda bs: bs, make_map("loop", 40, blocks=[loop_blocks[0], loop_blocks[2]], locs=loop_locs)),
             ("loop_two_blocks_one_pc", lambda bs: bs, make_map("loop", 40, blocks=loop_blocks[:2] + ["block b3 0x14"], locs=loop_locs)),
         ]),
        ("fill", make_ir("fn @0 fill(t1, t0, t0) {\nb0(%0: t1, %1: t0, %2: t0):\n  br b1(%0, %1, %2)\nb1(%3: t1, %4: t0, %5: t0):\n  cbr %4 b2(%3, %4, %5) b3()\nb2(%6: t1, %7: t0, %8: t0):\n  store () %6 %8\n  %9 = add.wrap t0 %8 1\n  %10 = sub.wrap t0 %7 1\n  br b1(%6, %10, %9)\nb3():\n  ret\n}", "type t0 int u 64\ntype t1 ptr mut t0"),
         words([
             0xD503201F, 0xB40000A1, 0xF9000002, 0x91000442, 0xD1000421, 0x17FFFFFC, 0xD65F03C0,
         ]),
         make_map("fill", 28, blocks=fill_blocks, locs=fill_locs), None,
         [
             ("loop_store_dropped", patch({2: 0xD503201F}), None),
             ("loop_store_narrow", patch({2: 0xB9000002}), None),
             ("loop_store_after_step", patch({2: 0x91000442, 3: 0xF9000002}), None),
             ("loop_store_next_word", patch({2: 0xF9000402}), None),
             ("loop_store_moves_pointer", patch({2: 0xF8008402}), None),
         ]),
        ("pairs", make_ir("fn @0 pairs(t1, t0) -> t0 {\nb0(%0: t1, %1: t0):\n  %2 = load t0 %0\n  %3 = addr.elem t1 %0 1\n  %4 = load t0 %3\n  store () %0 %4\n  store () %3 %2\n  %5 = add.wrap t0 %2 %1\n  ret %5\n}", "type t0 int u 64\ntype t1 ptr mut t0"),
         words([
             0xA9401003, 0xA9000C04, 0x8B010060, 0xD65F03C0,
         ]),
         make_map("pairs", 16), None,
         [
             ("pair_load_swapped", patch({0: 0xA9400C04}), None),
             ("pair_store_swapped", patch({1: 0xA9001003}), None),
             ("pair_load_offset", patch({0: 0xA9409003}), None),
             ("pair_store_offset", patch({1: 0xA93F8C04}), None),
             ("pair_load_32_bit", patch({0: 0x29401003}), None),
             ("pair_store_same_value", patch({1: 0xA9001004}), None),
             ("pair_store_zero", patch({1: 0xA9007C04}), None),
             ("pair_result_other_half", patch({2: 0x8B010080}), None),
         ]),
        ("dead_loads", make_ir("fn @0 dead(t1, t0) -> t0 {\nb0(%0: t1, %1: t0):\n  %2 = load t0 %0\n  %3 = addr.elem t1 %0 1\n  %4 = load t0 %3\n  ret %1\n}", "type t0 int u 64\ntype t1 ptr mut t0"),
         words([
             0xA9401003, 0xAA0103E0, 0xD65F03C0,
         ]),
         make_map("dead", 12), None,
         [
             ("pair_load_two_xzr", patch({0: 0xA9407C1F}), None),
             ("pair_load_one_register_twice", patch({0: 0xA9400C03}), None),
             ("pair_load_writeback_on_base", patch({0: 0xA8C10003}), None),
         ]),
        ("div", make_ir("fn @0 div(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = div t0 %0 %1 !0\n  ret %2\n}", "type t0 int u 64", "site 0 \"a.stv\" 1 1 div"),
         words([
             0xA9BF7BFD, 0x910003FD, 0xB4000081, 0x9AC10800, 0xA8C17BFD, 0xD65F03C0, 0xD4202040,
         ]),
         make_map("div", 28, entry_off=8, frameless=False), "stub 0x1018 div_by_zero 0\n",
         [
             ("div_zero_check_dropped", patch({2: 0xD503201F}), None),
             ("div_zero_check_other_operand", patch({2: 0xB4000080}), None),
             ("div_zero_check_32_bit", patch({2: 0x34000081}), None),
             ("div_zero_check_flipped", patch({2: 0xB5000081}), None),
             ("div_signed", patch({3: 0x9AC10C00}), None),
             ("div_swapped", patch({3: 0x9AC00820}), None),
             ("div_wrong_trap_kind", patch({6: 0xD4202020}), None),
             ("div_trap_into_epilogue", patch({2: 0xB4000041}), None),
         ]),
        ("diamond", make_ir("fn @0 diamond(t1, t0, t0) -> t0 {\nb0(%0: t1, %1: t0, %2: t0):\n  cbr %0 b1(%1, %2) b2(%1, %2)\nb1(%3: t0, %4: t0):\n  %5 = mul.wrap t0 %3 %4\n  br b3(%5)\nb2(%6: t0, %7: t0):\n  %8 = shr.wrap t0 %6 %7\n  br b3(%8)\nb3(%9: t0):\n  %10 = not t0 %9\n  ret %10\n}", "type t0 int u 64\ntype t1 bool"),
         words([
             0xB4000060, 0x9B027C20, 0x14000002, 0x9AC22420, 0xAA2003E0, 0xD65F03C0,
         ]),
         make_map("diamond", 24, blocks=diamond_blocks, locs=diamond_locs), None,
         [
             ("diamond_arms_flipped", patch({0: 0xB5000060}), None),
             ("diamond_join_missed", patch({2: 0xD503201F}), None),
             ("diamond_join_skipped", patch({2: 0x14000003}), None),
             ("diamond_arm_arithmetic_shift", patch({3: 0x9AC22820}), None),
             ("diamond_both_arms_same", patch({0: 0xD503201F}), None),
         ]),
        ("spill", make_ir("fn @0 spill(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = sub.wrap t0 %0 %1\n  ret %2\n}", "type t0 int u 64"),
         words([
             0xA9BF7BFD, 0x910003FD, 0xD10043FF, 0xF90003E0, 0xF90007E1, 0xF94003E9, 0xF94007EA, 0xCB0A0120,
             0x910043FF, 0xA8C17BFD, 0xD65F03C0,
         ]),
         make_map("spill", 44, entry_off=20, frameless=False, locals_sz=16), None,
         [
             ("spill_slots_swapped", patch({3: 0xF90003E1, 4: 0xF90007E0}), None),
             ("spill_slots_overlap", patch({4: 0xF80043E1}), None),
             ("spill_reload_narrow", patch({5: 0xB94003E9}), None),
             ("spill_reload_other_slot", patch({6: 0xF94003EA}), None),
             ("spill_over_saved_fp", patch({4: 0xF9000BE1}), None),
             ("spill_over_saved_lr", patch({4: 0xF9000FE1}), None),
             ("spill_below_sp", patch({4: 0xF81F83E1}), None),
             ("spill_reload_after_locals_released", patch({5: 0x910003BF, 6: 0xF85F03A9, 7: 0xF85F83AA, 8: 0xCB0A0120}), None),
             ("spill_reload_after_frame_released", patch({5: 0x910003BF, 6: 0xA8C17BFD, 7: 0xF85E03E9, 8: 0xF85E83EA, 9: 0xCB0A0120}), None),
             ("sp_not_restored", patch({8: 0xD503201F}), None),
             ("sp_restored_short", patch({8: 0x910023FF}), None),
             ("fp_and_lr_swapped", patch({9: 0xA8C177FE}), None),
             ("frame_popped_twice", patch({9: 0xA8C27BFD}), None),
             ("fp_used_as_scratch", patch({7: 0xCB0A013D}), None),
             ("map_locals_too_small", lambda bs: bs, make_map("spill", 44, entry_off=20, frameless=False, locals_sz=0)),
             ("map_locals_too_big", lambda bs: bs, make_map("spill", 44, entry_off=20, frameless=False, locals_sz=32)),
             ("map_claims_frameless", lambda bs: bs, make_map("spill", 44, entry_off=20)),
         ]),
        ("spill_by_fp", make_ir("fn @0 spill(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = sub.wrap t0 %0 %1\n  ret %2\n}", "type t0 int u 64"),
         words([
             0xA9BF7BFD, 0x910003FD, 0xD10083FF, 0xF90003E0, 0xF9000BE1, 0xF85E03A9, 0x910043FF, 0xF85F03AA,
             0xCB0A0120, 0x910003BF, 0xA8C17BFD, 0xD65F03C0,
         ]),
         make_map("spill", 48, entry_off=20, frameless=False, locals_sz=32), None,
         [
             ("spill_reload_of_a_released_slot", patch({5: 0xF85F03AA, 7: 0xF85E03A9}), None),
             ("spill_reload_after_sp_moved_past_it", patch({6: 0x910083FF}), None),
         ]),
    ]

    trap_ir = make_ir(
        "fn @0 checked_add(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = add t0 %0 %1 !0\n  ret %2\n}\n"
        "fn @1 runtime.panic.trap(t1, t1) {\nb0(%0: t1, %1: t1):\n  ret\n}\n"
        "fn @2 app.other(t1, t1) {\nb0(%0: t1, %1: t1):\n  ret\n}",
        "type t0 int s 64\ntype t1 int u 32", "site 0 \"a.stv\" 1 1 checked_add")
    trap_code = words([
        stp_fp_lr, mov_fp_sp, 0xAB010000, encode_bcond(0x6, 3), ldp_fp_lr, ret,
        encode_movz(0, 0, 1), encode_movz(0, 1, 0), encode_bl(1), ret, ret,
    ])

    def trap_map(names=("checked_add", "runtime.panic.trap", "app.other"), ids=(1, 2), more=""):
        text = make_map(names[0], 36, entry_off=8, frameless=False)
        for k, name in enumerate(names[1:]):
            lo = 36 + 4 * k
            text += (f"fn @{ids[k]} {name} text [0x{lo:x}, 0x{lo + 4:x}) vaddr 0x{0x1000 + lo:x} size 4 entry 0x0 frameless 1\n"
                     "epilogue none\nframe 0 locals 0 below 0\n")
        return text + more

    calls_other = patch({8: encode_bl(2)})
    linked_cases = [
        ("linked_trap_calls_another_function", calls_other, trap_map(), "0x1024"),
        ("linked_trap_calls_another_function_and_names_swapped", calls_other, trap_map(("checked_add", "app.other", "runtime.panic.trap")), "0x1024"),
        ("linked_trap_calls_another_function_and_ranges_swapped", calls_other, trap_map(("checked_add", "app.other", "runtime.panic.trap"), (2, 1)), "0x1024"),
        ("linked_handler_elsewhere", patch({}), trap_map(), "0x1028"),
        ("linked_wrong_trap_kind", patch({6: encode_movz(0, 0, 2)}), trap_map(), "0x1024"),
        ("linked_wrong_trap_site", patch({7: encode_movz(0, 1, 1)}), trap_map(), "0x1024"),
        ("linked_kind_and_site_registers_swapped", patch({6: encode_movz(0, 1, 1), 7: encode_movz(0, 0, 0)}), trap_map(), "0x1024"),
        ("linked_trap_call_dropped", patch({8: nop}), trap_map(), "0x1024"),
        ("linked_overflow_test_dropped", patch({3: nop}), trap_map(), "0x1024"),
        ("linked_names_swapped", patch({}), trap_map(("app.other", "runtime.panic.trap", "checked_add")), "0x1024"),
        ("linked_function_the_ir_has_not", patch({}), trap_map(more="fn @3 x text [0x24, 0x28) vaddr 0x1024 size 4 entry 0x0 frameless 1\nepilogue none\nframe 0 locals 0 below 0\n"), "0x1024"),
    ]

    u64_u32 = "type t0 int u 64\ntype t1 int u 32\ntype t2 bool\ntype t3 ptr mut t0"
    add_x = [0x8B010000, ret]
    typed_cases = [
        ("operand_of_other_type", u64_u32, add_x,
         "(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = add.wrap t0 %0 %1\n  ret %2\n}",
         "(t0, t1) -> t0 {\nb0(%0: t0, %1: t1):\n  %2 = add.wrap t0 %0 %1\n  ret %2\n}"),
        ("return_of_other_type", u64_u32, add_x,
         "(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = add.wrap t0 %0 %1\n  ret %2\n}",
         "(t0, t0) -> t1 {\nb0(%0: t0, %1: t0):\n  %2 = add.wrap t0 %0 %1\n  ret %2\n}"),
        ("block_argument_of_other_type", u64_u32, add_x,
         "(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = add.wrap t0 %0 %1\n  br b1(%2)\nb1(%3: t0):\n  ret %3\n}",
         "(t0, t0) -> t1 {\nb0(%0: t0, %1: t0):\n  %2 = add.wrap t0 %0 %1\n  br b1(%2)\nb1(%3: t1):\n  ret %3\n}"),
        ("select_arm_of_other_type", u64_u32, [0xEB01001F, 0x9A813000, ret],
         "(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = lt t2 %0 %1\n  %3 = select t0 %2 %0 %1\n  ret %3\n}",
         "(t0, t0, t1) -> t0 {\nb0(%0: t0, %1: t0, %2: t1):\n  %3 = lt t2 %0 %1\n  %4 = select t0 %3 %0 %2\n  ret %4\n}"),
        ("stored_value_of_other_type", u64_u32, [0xF9000001, ret],
         "(t3, t0) {\nb0(%0: t3, %1: t0):\n  store () %0 %1\n  ret\n}",
         "(t3, t1) {\nb0(%0: t3, %1: t1):\n  store () %0 %1\n  ret\n}"),
        ("comparison_of_two_types", u64_u32, [0xEB02001F, 0x9A813000, ret],
         "(t0, t0, t0) -> t0 {\nb0(%0: t0, %1: t0, %2: t0):\n  %3 = lt t2 %0 %2\n  %4 = select t0 %3 %0 %1\n  ret %4\n}",
         "(t0, t0, t1) -> t0 {\nb0(%0: t0, %1: t0, %2: t1):\n  %3 = lt t2 %0 %2\n  %4 = select t0 %3 %0 %1\n  ret %4\n}"),
        ("comparison_of_two_literals", u64_u32, [0xD2800020, ret],
         "() -> t0 {\nb0():\n  ret 1\n}",
         "() -> t0 {\nb0():\n  %0 = lt t2 1 2\n  %1 = cast t0 %0\n  ret %1\n}"),
        ("store_through_an_integer", u64_u32, [0xF9000001, ret],
         "(t3, t0) {\nb0(%0: t3, %1: t0):\n  store () %0 %1\n  ret\n}",
         "(t0, t0) {\nb0(%0: t0, %1: t0):\n  store () %0 %1\n  ret\n}"),
        ("widening_cast_result_kept_narrow", u64_u32, [0x2A0003E0, ret],
         "(t1) -> t0 {\nb0(%0: t1):\n  %1 = cast t0 %0\n  ret %1\n}",
         "(t1) -> t0 {\nb0(%0: t1):\n  %1 = cast t0 %0\n  ret %0\n}"),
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
    bases = len(cases) + len(typed_cases) + 1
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
        for name, types_text, ws, good, bad in typed_cases:
            blocks = ["block b1 0x4"] if "b1(" in good else None
            locs = ["loc %3 reg x0 [0x4, 0x8)"] if "b1(" in good else None
            t_map = make_map("typed", 4 * len(ws), blocks=blocks, locs=locs)
            outs = []
            for i, text in enumerate([good, bad]):
                ir_path = os.path.join(td, f"{name}.{i}.ir")
                with open(ir_path, "w") as f:
                    f.write(make_ir("fn @0 typed" + text, types_text))
                outs.append(run_checker(exe, ir_path, words(ws), t_map))
            (ok, out), (mok, mout) = outs
            if ok:
                passed_clean += 1
            print(f"BASE {name} {'OK' if ok else 'SKIP'} {out}")
            total += 1
            if not mok and "readerRefused" not in mout:
                refused += 1
                print(f"PLANTED {name} REFUSED {mout}")
            else:
                print(f"PLANTED {name} ACCEPTED {mout}")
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
        ir_path = os.path.join(td, "linked.ir")
        with open(ir_path, "w") as f:
            f.write(trap_ir)
        ok, out = run_checker(exe, ir_path, trap_code, trap_map(), handler="0x1024")
        if ok:
            passed_clean += 1
        print(f"BASE linked_checked_add {'OK' if ok else 'SKIP'} {out}")
        for name, change, map_text, handler in linked_cases:
            total += 1
            mok, mout = run_checker(exe, ir_path, change(trap_code), map_text, handler=handler)
            if not mok:
                refused += 1
                print(f"PLANTED {name} REFUSED {mout}")
            else:
                print(f"PLANTED {name} ACCEPTED {mout}")
    print(f"PLANTED_SUMMARY refused={refused} total={total} base_ok={passed_clean}/{bases}")
    if refused != total or passed_clean != bases:
        sys.exit(1)


if __name__ == "__main__":
    main()
