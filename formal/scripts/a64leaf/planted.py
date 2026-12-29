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


def encode_stur(rt, rn, off):
    return 0xF8000000 | ((off & 0x1FF) << 12) | (rn << 5) | rt


def encode_ldur(rt, rn, off):
    return 0xF8400000 | ((off & 0x1FF) << 12) | (rn << 5) | rt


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
    2: ("error: map of another program: ", "error: bad map file: ", "error: bad trap table: ", "error: bad stub table: ",
        "error: --stubs needs --linked"),
}


def run_checker(exe, ir_path, code_bytes, map_text=None, trap_text=None, base="0x1000", handler=None, calls=False, stubs=None):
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
        if stubs is not None:
            stubs_path = os.path.join(td, "stubs.txt")
            with open(stubs_path, "w") as f:
                f.write(stubs)
            cmd.extend(["--stubs", stubs_path])
        if calls:
            cmd.append("--calls")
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


SPLIT_TYPES = "\n".join([
    "type t0 int u 8", "type t1 int u size", "type t2 bool", "type t3 ptr const t2", "type t4 ptr const t0",
    "type t5 slice t0", "type t6 ref t5", "type t7 tuple t1 t1",
    "type t8 ptr const t1", "type t9 tuple t1 t1 t1",
])


def split_cases():
    nop = 0xD503201F
    ret = encode_ret(30)
    cset_ne = 0x1A9F07E0
    cset_eq = 0x1A9F17E0

    def move(rd, rm):
        return encode_orr_reg(1, rd, 31, rm)

    def case(name, text, ws, faults):
        return (name, make_ir(f"fn @0 {name}" + text, SPLIT_TYPES), words(ws), make_map(name, 4 * len(ws)), None,
                [(fault, patch(edits), None) for fault, edits in faults])

    return [
        case("load_bool", "(t3) -> t2 {\nb0(%0: t3):\n  %1 = load t2 %0\n  ret %1\n}",
             [encode_ldr_uoff(0, 9, 0, 0), 0x7100013F, cset_ne, ret], [
                 ("bool_compare_left_out", {0: encode_ldr_uoff(0, 0, 0, 0), 1: nop, 2: nop}),
                 ("bool_condition_inverted", {2: cset_eq}),
                 ("bool_compared_with_one", {1: 0x7100053F}),
                 ("bool_of_the_next_byte", {0: encode_ldr_uoff(0, 9, 0, 1)}),
                 ("bool_of_two_bytes", {0: encode_ldr_uoff(1, 9, 0, 0)}),
             ]),
        case("slice_len", "(t6) -> t1 {\nb0(%0: t6):\n  %1 = slice.len t1 %0\n  ret %1\n}", [move(0, 1), ret], [
            ("length_is_the_pointer", {0: nop}),
            ("length_from_a_free_register", {0: move(0, 2)}),
        ]),
        case("slice_of", "(t1, t4) -> t6 {\nb0(%0: t1, %1: t4):\n  %2 = slice.make t6 %1 %0\n  ret %2\n}",
             [move(9, 0), move(0, 1), move(1, 9), ret], [
                 ("result_words_swapped", {0: nop, 1: nop, 2: nop}),
                 ("result_length_lost", {2: nop}),
                 ("result_pointer_lost", {1: nop}),
                 ("result_length_from_a_free_register", {2: move(1, 2)}),
             ]),
        case("second_len", "(t6, t6) -> t1 {\nb0(%0: t6, %1: t6):\n  %2 = slice.len t1 %1\n  ret %2\n}", [move(0, 3), ret], [
            ("argument_of_the_first_slice", {0: move(0, 1)}),
            ("argument_pointer_for_length", {0: move(0, 2)}),
        ]),
        case("pair_second", "(t1, t1) -> t1 {\nb0(%0: t1, %1: t1):\n  %2 = make t7 %0 %1\n  %3 = get t1 %2 1\n  ret %3\n}",
             [move(0, 1), ret], [
                 ("field_zero_for_field_one", {0: nop}),
             ]),
        case("triple", "(t1, t1, t1) -> t9 {\nb0(%0: t1, %1: t1, %2: t1):\n  %3 = make t9 %0 %1 %2\n  ret %3\n}",
             [encode_str_uoff(3, 0, 8, 0), encode_str_uoff(3, 1, 8, 1), encode_str_uoff(3, 2, 8, 2), ret], [
                 ("stored_fields_swapped", {0: encode_str_uoff(3, 1, 8, 0), 1: encode_str_uoff(3, 0, 8, 1)}),
                 ("stored_field_left_out", {2: nop}),
                 ("stored_field_too_far", {2: encode_str_uoff(3, 2, 8, 3)}),
                 ("stored_field_too_narrow", {2: encode_str_uoff(2, 2, 8, 4)}),
                 ("stored_field_from_a_free_register", {2: encode_str_uoff(3, 3, 8, 2)}),
                 ("stored_through_an_argument", {0: encode_str_uoff(3, 0, 1, 0)}),
             ]),
    ]


FIELD_TYPES = "\n".join([
    "decl d0 struct main.Pair", "decl d1 enum main.Choice", "decl d2 struct main.Tagged",
    SPLIT_TYPES, "type t10 int u 32", "type t11 adt d0", "type t12 adt d1", "type t13 ptr const t7", "type t14 ptr mut t7",
    "type t15 adt d2", "type t16 ptr mut t10", "type t17 int u 16", "type t18 ptr mut t1",
    "shape t11 struct t10 t10", "shape t12 enum | | t10", "shape t15 struct t10 t12",
])


def field_cases():
    nop = 0xD503201F
    ret = encode_ret(30)
    ldr_x9_x0 = 0xF9400009
    mov_w0_w0 = encode_orr_reg(0, 0, 31, 0)
    lsr_x0_x9_32 = 0xD360FD20
    lsr_x0_x9_16 = 0xD350FD20
    lsr_x9_x9_32 = 0xD360FD29
    orr_x9_x10_lsl_32 = 0xAA0A8129
    cmp_w9_one = 0x7100053F
    cmp_w9_zero = 0x7100013F
    ldr_q31_x0 = 0x3DC0001F
    ldr_q31_x0_16 = 0x3DC0041F
    ldr_d31_x0 = 0xFD40001F
    str_q31_x1 = 0x3D80003F
    str_q31_x1_16 = 0x3D80043F
    str_q31_x0 = 0x3D80001F
    str_d31_x1 = 0xFD00003F

    def case(name, text, ws, faults, entry=0, blocks=None, locals_sz=None):
        frame = {} if locals_sz is None else {"frameless": False, "locals_sz": locals_sz}
        return (name, make_ir(f"fn @0 {name}" + text, FIELD_TYPES), words(ws),
                make_map(name, 4 * len(ws), entry_off=entry, blocks=blocks, **frame), None,
                [(fault, patch(edits), None) for fault, edits in faults])

    return [
        case("field_high", "(t11) -> t10 {\nb0(%0: t11):\n  %1 = get t10 %0 1\n  ret %1\n}", [ldr_x9_x0, lsr_x0_x9_32, mov_w0_w0, ret], [
            ("field_shift_left_out", {1: encode_orr_reg(0, 0, 31, 9)}),
            ("field_shift_by_two_bytes", {1: lsr_x0_x9_16}),
            ("field_word_from_the_next_place", {0: encode_ldr_uoff(3, 9, 0, 1)}),
            ("field_word_too_narrow", {0: encode_ldr_uoff(2, 9, 0, 0)}),
            ("field_through_a_free_register", {0: encode_ldr_uoff(3, 9, 1, 0)}),
            ("field_is_the_pointer", {0: encode_orr_reg(1, 9, 31, 0)}),
        ]),
        case("second_struct", "(t11, t11) -> t10 {\nb0(%0: t11, %1: t11):\n  %2 = get t10 %1 0\n  ret %2\n}",
             [encode_ldr_uoff(3, 9, 1, 0), encode_orr_reg(0, 0, 31, 9), ret], [
                 ("field_of_the_first_struct", {0: ldr_x9_x0}),
             ]),
        case("pack_pair", "(t10, t10) -> t11 {\nb0(%0: t10, %1: t10):\n  %2 = make t11 %0 %1\n  ret %2\n}",
             [encode_str_uoff(2, 0, 8, 0), encode_str_uoff(2, 1, 8, 1), ret], [
                 ("packed_fields_swapped", {0: encode_str_uoff(2, 1, 8, 0), 1: encode_str_uoff(2, 0, 8, 1)}),
                 ("packed_field_left_out", {1: nop}),
                 ("packed_field_too_narrow", {1: encode_str_uoff(1, 1, 8, 2)}),
                 ("packed_field_too_far", {1: encode_str_uoff(2, 1, 8, 2)}),
             ]),
        case("enum_tag", "(t12) -> t10 {\nb0(%0: t12):\n  %1 = enum.tag t10 %0\n  ret %1\n}",
             [ldr_x9_x0, encode_orr_reg(0, 0, 31, 9), ret], [
                 ("payload_for_the_tag", {1: lsr_x0_x9_32}),
                 ("tag_cut_to_a_byte", {1: encode_uxtb(0, 9)}),
             ]),
        case("enum_make", "(t10) -> t12 {\nb0(%0: t10):\n  %1 = enum.make t12 1 %0\n  ret %1\n}",
             [0xA9BF7BFD, 0x910003FD, encode_sub_imm(1, 31, 31, 16), encode_movz(0, 9, 1), encode_str_uoff(2, 9, 31, 0),
              encode_str_uoff(2, 0, 31, 1), encode_ldr_uoff(3, 9, 31, 0), encode_str_uoff(3, 9, 8, 0), encode_add_imm(1, 31, 31, 16),
              0xA8C17BFD, ret], [
                 ("tag_of_another_variant", {3: encode_movz(0, 9, 2)}),
                 ("tag_left_out", {4: nop}),
                 ("tag_too_narrow", {4: encode_str_uoff(1, 9, 31, 0)}),
                 ("payload_left_out", {5: nop}),
                 ("payload_over_the_tag", {5: encode_str_uoff(2, 0, 31, 0)}),
                 ("result_stored_by_half", {7: encode_str_uoff(2, 9, 8, 0)}),
             ], entry=12, locals_sz=16),
        case("enum_match", "(t12) -> t10 {\nb0(%0: t12):\n  %1 = enum.tag t10 %0\n  switch %1 1:b1() _:b2()\nb1():\n"
             "  %2 = enum.get t10 %0 1 0\n  ret %2\nb2():\n  ret 0\n}",
             [ldr_x9_x0, cmp_w9_one, encode_bcond(1, 4), lsr_x0_x9_32, mov_w0_w0, ret, encode_movz(0, 0, 0), ret], [
                 ("match_arms_swapped", {2: encode_bcond(0, 4)}),
                 ("match_on_another_tag", {1: cmp_w9_zero}),
                 ("match_payload_is_the_tag", {3: encode_orr_reg(0, 0, 31, 9)}),
             ], blocks=["block b0 0x0", "block b1 0xc", "block b2 0x18"]),
        case("nested_enum", "(t15) -> t12 {\nb0(%0: t15):\n  %1 = get t12 %0 1\n  ret %1\n}",
             [ldr_x9_x0, encode_ldr_uoff(2, 10, 0, 2), lsr_x9_x9_32, orr_x9_x10_lsl_32, encode_str_uoff(3, 9, 8, 0), ret], [
                 ("second_word_left_out", {3: nop}),
                 ("second_word_not_shifted", {3: encode_orr_reg(1, 9, 9, 10)}),
                 ("first_word_not_shifted", {2: nop}),
                 ("second_word_from_the_next_place", {1: encode_ldr_uoff(2, 10, 0, 3)}),
                 ("enum_stored_by_half", {4: encode_str_uoff(2, 9, 8, 0)}),
             ]),
        case("copy_whole", "(t13, t14) {\nb0(%0: t13, %1: t14):\n  %2 = load t7 %0\n  store () %1 %2\n  ret\n}",
             [ldr_q31_x0, str_q31_x1, ret], [
                 ("copy_loads_half", {0: ldr_d31_x0}),
                 ("copy_stores_half", {1: str_d31_x1}),
                 ("copy_from_the_next_place", {0: ldr_q31_x0_16}),
                 ("copy_to_the_next_place", {1: str_q31_x1_16}),
                 ("copy_to_its_source", {1: str_q31_x0}),
                 ("copy_left_out", {1: nop}),
             ]),
        case("pack_in_the_frame", "(t10, t10) -> t11 {\nb0(%0: t10, %1: t10):\n  %2 = make t11 %0 %1\n  ret %2\n}",
             [0xA9BF7BFD, 0x910003FD, encode_sub_imm(1, 31, 31, 16), encode_str_uoff(2, 0, 31, 0), encode_str_uoff(2, 1, 31, 1),
              encode_ldr_uoff(3, 9, 31, 0), encode_str_uoff(3, 9, 8, 0), encode_add_imm(1, 31, 31, 16), 0xA8C17BFD, ret], [
                 ("frame_pieces_swapped", {3: encode_str_uoff(2, 1, 31, 0), 4: encode_str_uoff(2, 0, 31, 1)}),
                 ("frame_piece_left_out", {4: nop}),
                 ("frame_piece_too_narrow", {4: encode_str_uoff(1, 1, 31, 2)}),
                 ("frame_piece_over_the_first", {4: encode_str_uoff(2, 1, 31, 0)}),
                 ("frame_word_from_the_next_place", {5: encode_ldr_uoff(3, 9, 31, 1)}),
             ], entry=12, locals_sz=16),
    ]


CALL_TYPES = "type t0 int u 64\ntype t1 bool"


def map_entry(fid, sym, lo, size, frame=None, saved=(), blocks=(), locs=(), entry=0):
    lines = [f"fn @{fid} {sym} text [0x{lo:x}, 0x{lo + size:x}) vaddr 0x{0x1000 + lo:x} size {size} entry 0x{entry:x} frameless {int(frame is None)}",
             "epilogue none", f"frame {0 if frame is None else 16 + frame} locals {frame or 0} below 0"]
    if frame is not None:
        lines += ["saved x29 [x29+0]", "saved x30 [x29+8]"] + [f"saved x{r} [x29-{off}]" for r, off in saved]
    return lines + [f"block b{b} 0x{at:x}" for b, at in blocks] + list(locs)


def map_text(*entries):
    head = ["stave.map 1", "target aarch64-none", "mode release", "text_vaddr 0x1000"]
    return "\n".join(head + [l for e in entries for l in e]) + "\n"


def call_cases():
    nop, ret = 0xD503201F, encode_ret(30)
    push, link, unlink, pop = 0xA9BF7BFD, 0x910003FD, 0x910003BF, 0xA8C17BFD
    table = "stub 0x{:x} stack_overflow\n"

    def move(rd, rm):
        return encode_orr_reg(1, rd, 31, rm)

    def less(n):
        return encode_sub_imm(1, 31, 31, n)

    def ldr(rd, at):
        return encode_ldr_uoff(3, rd, 31, at)

    def put(rt, at):
        return encode_str_uoff(3, rt, 31, at)

    small = [push, link, encode_add_reg(1, 0, 0, 1), pop, ret]
    down_ir = ("fn @{0} main.down(t0, t0) -> t0 {{\nb0(%0: t0, %1: t0):\n  %2 = eq t1 %0 0\n  cbr %2 b1() b2()\nb1():\n  ret %1\nb2():\n"
               "  %3 = sub.wrap t0 %0 1\n  %4 = add.wrap t0 %1 %0\n  %5 = call t0 @{0} %3 %4\n  %6 = xor t0 %5 %0\n  ret %6\n}}\n")
    pair_ir = "fn @{0} main.{1}(t0, t0) -> t0 {{\nb0(%0: t0, %1: t0):\n  %2 = add.wrap t0 %0 %1\n  ret %2\n}}\n"

    def small_at(fid, sym, lo):
        return map_entry(fid, sym, lo, 4 * len(small), frame=0, blocks=[(0, 8)], entry=8,
                         locs=["loc %0 reg x0 [0x8, 0xc)", "loc %1 reg x1 [0x8, 0xc)", "loc %2 reg x0 [0xc, 0x14)"])

    twice = [push, link, less(32), put(0, 0), put(1, 1), ldr(0, 0), ldr(1, 1), encode_bl(11), put(0, 2), move(1, 0), ldr(0, 1),
             encode_bl(7), ldr(9, 2), encode_add_reg(1, 10, 9, 0), move(0, 10), unlink, pop, ret]
    twice_ir = ("fn @0 main.twice(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = call t0 @1 %0 %1\n  %3 = call t0 @1 %1 %2\n"
                "  %4 = add.wrap t0 %2 %3\n  ret %4\n}\n" + pair_ir.format(1, "first") + pair_ir.format(2, "second"))

    def twice_map(frame=32, first=True):
        locs = ["loc %0 slot [sp+0] 8 [0x14, 0x48)", "loc %1 slot [sp+8] 8 [0x14, 0x48)", "loc %2 reg x0 [0x20, 0x30)", "loc %2 reg x9 [0x34, 0x38)",
                "loc %2 slot [sp+16] 8 [0x24, 0x48)", "loc %3 reg x0 [0x30, 0x38)", "loc %4 reg x10 [0x38, 0x48)"]
        own = map_entry(0, "main.twice", 0, 72, frame=frame, blocks=[(0, 0x14)], entry=0x14, locs=locs)
        return map_text(own, *([small_at(1, "main.first", 72)] if first else []), small_at(2, "main.second", 92))

    down = [push, link, less(16), encode_stur(19, 29, -8), move(19, 0), move(18, 1), encode_cbz(1, 19, 12), encode_sub_imm(1, 9, 19, 1),
            encode_add_reg(1, 10, 18, 19), move(0, 9), move(1, 10), encode_bl(-11), encode_eor_reg(1, 9, 0, 19), move(0, 9),
            encode_ldur(19, 29, -8), unlink, pop, ret, move(0, 18), encode_ldur(19, 29, -8), unlink, pop, ret]

    def down_map(frame=16, saved=((19, 8),)):
        locs = ["loc %0 reg x19 [0x18, 0x1c)", "loc %1 reg x18 [0x18, 0x1c)", "loc %3 reg x9 [0x20, 0x30)", "loc %4 reg x10 [0x24, 0x30)",
                "loc %5 reg x0 [0x30, 0x34)", "loc %6 reg x9 [0x34, 0x48)"]
        return map_text(map_entry(0, "main.down", 0, 92, frame=frame, saved=saved, blocks=[(0, 0x18), (1, 0x48), (2, 0x1C)], entry=0x18, locs=locs))

    nine_ir = ("fn @1 main.nine(" + ", ".join(["t0"] * 9) + ") -> t0 {\nb0(" + ", ".join(f"%{i}: t0" for i in range(9)) + "):\n  ret %8\n}\n")
    nine = [push, link, encode_ldr_uoff(3, 0, 29, 2), pop, ret]
    ten = [push, link, less(32), put(0, 2), put(1, 3), ldr(9, 2), ldr(10, 3), encode_add_reg(1, 11, 9, 10), put(11, 0), move(0, 9), move(1, 10)]
    ten += [encode_movz(1, i, i) for i in range(2, 8)]
    ten += [encode_bl(7), ldr(9, 3), encode_add_reg(1, 10, 0, 9), move(0, 10), unlink, pop, ret]
    ten_ir = ("fn @0 main.ten(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = add.wrap t0 %0 %1\n  %3 = call t0 @1 %0 %1 2 3 4 5 6 7 %2\n"
              "  %4 = add.wrap t0 %3 %1\n  ret %4\n}\n" + nine_ir)
    ten_map = map_text(
        map_entry(0, "main.ten", 0, 96, frame=32, blocks=[(0, 0x14)], entry=0x14, locs=[
            "loc %0 reg x9 [0x18, 0x48)", "loc %0 slot [sp+16] 8 [0x14, 0x60)", "loc %1 reg x9 [0x4c, 0x50)", "loc %1 reg x10 [0x1c, 0x48)",
            "loc %1 slot [sp+24] 8 [0x14, 0x60)", "loc %2 reg x11 [0x20, 0x48)", "loc %3 reg x0 [0x48, 0x50)", "loc %4 reg x10 [0x50, 0x60)"]),
        map_entry(1, "main.nine", 96, 20, frame=0, blocks=[(0, 8)], entry=8))

    flag = [push, link, less(16), encode_stur(19, 29, -8), move(19, 0), encode_add_reg(1, 0, 0, 1), encode_bl(9), encode_cmp_reg(1, 0, 19), 0x1A9F17E0,
            encode_ldur(19, 29, -8), unlink, pop, ret, nop, nop]
    flag_ir = ("fn @0 main.flag(t0, t0) -> t1 {\nb0(%0: t0, %1: t0):\n  %2 = add.wrap t0 %0 %1\n  %3 = call t0 @1 %2 %1\n  %4 = eq t1 %3 %0\n  ret %4\n}\n"
               + pair_ir.format(1, "first"))
    flag_map = map_text(
        map_entry(0, "main.flag", 0, 60, frame=16, saved=((19, 8),), blocks=[(0, 0x14)], entry=0x14, locs=[
            "loc %0 reg x19 [0x14, 0x24)", "loc %1 reg x1 [0x14, 0x1c)", "loc %2 reg x0 [0x18, 0x1c)", "loc %3 reg x0 [0x1c, 0x24)",
            "loc %4 reg x0 [0x24, 0x3c)"]),
        small_at(1, "main.first", 60))

    first = [push, link, less(16), encode_stur(19, 29, -8), move(19, 0), encode_bl(9), encode_eor_reg(1, 9, 0, 19), move(0, 9),
             encode_ldur(19, 29, -8), unlink, pop, ret, nop, nop]
    first_ir = ("fn @0 main.early(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = call t0 @1 %0 %1\n  %3 = xor t0 %2 %0\n  ret %3\n}\n"
                + pair_ir.format(1, "first"))
    first_map = map_text(
        map_entry(0, "main.early", 0, 56, frame=16, saved=((19, 8),), blocks=[(0, 0x14)], entry=0x14, locs=[
            "loc %0 reg x19 [0x14, 0x1c)", "loc %1 reg x1 [0x14, 0x18)", "loc %2 reg x0 [0x18, 0x1c)", "loc %3 reg x9 [0x1c, 0x38)"]),
        small_at(1, "main.first", 56))

    return [
        ("call_twice", make_ir(twice_ir.rstrip(), CALL_TYPES), words(twice + small + small), twice_map(), "calls=main.first size=48 own=48", [
            ("wrong_callee", {7: encode_bl(16)}, None, None),
            ("callee_inside", {7: encode_bl(12)}, None, None),
            ("callee_unknown", {}, twice_map(first=False), None),
            ("argument_registers_swapped", {5: ldr(1, 0), 6: ldr(0, 1)}, None, None),
            ("argument_left_out", {9: nop}, None, None),
            ("result_from_another_register", {8: put(1, 2)}, None, None),
            ("live_slot_overwritten", {8: put(0, 1)}, None, None),
            ("slot_over_the_frame_record", {3: put(0, 4), 5: ldr(0, 4)}, None, None),
            ("slot_over_the_frame_of_the_caller", {3: put(0, 6), 5: ldr(0, 6)}, None, None),
            ("frame_not_taken", {2: nop}, None, None),
            ("frame_smaller_than_the_map", {2: less(16)}, None, None),
            ("frame_larger_than_the_map", {2: less(48)}, None, None),
            ("map_frame_larger", {}, twice_map(frame=48), None),
            ("map_frame_smaller", {}, twice_map(frame=16), None),
            ("frame_address_returned", {14: move(0, 29)}, None, None),
            ("call_left_out", {11: nop}, None, None),
            ("trap_in_place_of_call", {7: encode_brk(0)}, None, table.format(0x101C)),
            ("undefined_in_place_of_call", {7: 0}, None, table.format(0x101C)),
        ]),
        ("call_down", make_ir(down_ir.format(0).rstrip(), CALL_TYPES), words(down), down_map(), "calls=main.down size=32 own=32", [
            ("saved_register_not_saved", {3: nop}, None, None),
            ("saved_register_not_restored", {14: nop}, None, None),
            ("saved_register_not_restored_on_the_other_way", {19: nop}, None, None),
            ("saved_register_restored_from_another_place", {14: encode_ldur(19, 29, -16)}, None, None),
            ("saved_over_the_frame_of_the_caller", {3: encode_stur(19, 29, 16), 14: encode_ldur(19, 29, 16), 19: encode_ldur(19, 29, 16)}, None, None),
            ("return_address_overwritten", {3: encode_stur(19, 29, 8)}, None, None),
            ("frame_pointer_overwritten", {3: encode_stur(19, 29, 0)}, None, None),
            ("live_value_in_a_register_of_the_callee", {4: move(17, 0), 6: encode_cbz(1, 17, 12), 7: encode_sub_imm(1, 9, 17, 1),
                                                        8: encode_add_reg(1, 10, 18, 17), 12: encode_eor_reg(1, 9, 0, 17)}, None, None),
            ("saved_register_not_in_the_map", {}, down_map(saved=()), None),
            ("result_from_another_register", {12: encode_eor_reg(1, 9, 1, 19)}, None, None),
            ("call_after_the_frame_is_given_back", {10: unlink}, None, None),
        ]),
        ("call_ten", make_ir(ten_ir.rstrip(), CALL_TYPES), words(ten + nine), ten_map, "calls=main.nine size=48 own=48", [
            ("stack_argument_left_out", {8: nop}, None, None),
            ("stack_argument_in_another_place", {8: put(11, 1)}, None, None),
            ("stack_argument_too_narrow", {8: encode_str_uoff(2, 11, 31, 0)}, None, None),
            ("stack_argument_of_another_value", {8: put(10, 0)}, None, None),
            ("live_slot_in_the_stack_arguments", {4: put(1, 0), 6: ldr(10, 0), 18: ldr(9, 0)}, None, None),
            ("callee_without_a_frame_record", {24: nop}, None, None),
        ]),
        ("call_early", make_ir(first_ir.rstrip(), CALL_TYPES), words(first + small), first_map, "calls=main.first size=32 own=32", [
            ("saved_register_not_saved", {3: nop}, None, None),
            ("saved_after_the_copy", {3: move(19, 0), 4: encode_stur(19, 29, -8)}, None, None),
            ("copy_of_the_other_argument", {4: move(19, 1)}, None, None),
            ("argument_overwritten_by_the_copy", {4: move(1, 0)}, None, None),
            ("return_address_overwritten", {3: encode_stur(19, 29, 8)}, None, None),
        ]),
        ("call_flag", make_ir(flag_ir.rstrip(), CALL_TYPES), words(flag + small), flag_map, "calls=main.first size=32 own=32", [
            ("bool_compare_left_out", {7: nop, 8: nop}, None, None),
            ("bool_condition_inverted", {8: 0x1A9F07E0}, None, None),
            ("bool_compared_with_another_value", {7: encode_cmp_reg(1, 0, 1)}, None, None),
            ("bool_compared_before_the_call", {5: encode_cmp_reg(1, 0, 19), 7: encode_add_reg(1, 0, 0, 1)}, None, None),
        ]),
    ]


MAC = "aarch64-macos"


def on_mac(text):
    return text.replace('stave.ir 4 "aarch64-linux"', f'stave.ir 4 "{MAC}"').replace("target aarch64-none", f"target {MAC}")


def mac_cases():
    ret = encode_ret(30)
    push, link, pop = 0xA9BF7BFD, 0x910003FD, 0xA8C17BFD
    mrs_x9 = 0xD53BD049

    def move(rd, rm):
        return encode_orr_reg(1, rd, 31, rm)

    thread_ir = make_ir("fn @0 word(t0) -> t0 {\nb0(%0: t0):\n  %1 = intrinsic.thread_block t1\n  %2 = cast t2 %1\n  %3 = cast t3 %2\n"
                        "  %4 = load t0 %3\n  ret %4\n}", "type t0 int u 64\ntype t1 int u size\ntype t2 ptr mut t0\ntype t3 ref mut t0")
    thread_map = make_map("word", 16)
    thread = [move(10, 0), move(9, 28), encode_ldr_uoff(3, 0, 9, 0), ret]
    system = "/usr/lib/libSystem.B.dylib"
    say_types = "type t0 int u 8\ntype t1 ptr const t0\ntype t2 int s 32"
    puts_ir = make_ir("fn @0 say(t1) -> t2 {\nb0(%0: t1):\n  %1 = call t2 @1 %0\n  ret %1\n}\n"
                      f'fn @1 puts(t1) -> t2 symbol "puts" library "{system}"\nfn @2 perror(t1) -> t2 symbol "perror" library "{system}"', say_types)
    printf_ir = make_ir("fn @0 say(t1, t2) -> t2 {\nb0(%0: t1, %1: t2):\n  %2 = call t2 @1 %0 %1\n  ret %2\n}\n"
                        f'fn @1 printf(t1) -> t2 symbol "printf" library "{system}" variadic', say_types)

    def table(*names):
        return "stave.stubs 1\n" + "".join(f"stub 0x{0x2000 + 12 * i:x} {n} {system}\n" for i, n in enumerate(names))

    def say_map(size, reloc):
        return make_map("say", size, entry_off=8, blocks=["block b0 0x8"], frameless=False) + reloc

    def bl(at, to):
        return encode_bl((to - 0x1000 - 4 * at) // 4)

    puts_map = say_map(20, "reloc 0x8 a64_branch26 puts +0\n")
    puts = [push, link, bl(2, 0x2000), pop, ret]
    printf = [push, link, encode_sub_imm(1, 31, 31, 16), encode_str_uoff(3, 1, 31, 0), bl(4, 0x2000), encode_add_imm(1, 31, 31, 16), pop, ret]
    printf_map = say_map(32, "reloc 0x10 a64_branch26 printf +0\n")
    good = [
        ("mac_thread_word", on_mac(thread_ir), thread, on_mac(thread_map)),
        ("linux_thread_word_beside_x18", thread_ir, [move(18, 0), mrs_x9] + thread[2:], thread_map),
        ("mac_word_behind_the_end", on_mac(thread_ir), thread + [0xDAC143EA], on_mac(make_map("word", 20))),
    ]
    bad = [
        ("mac_x18_written", {0: move(18, 0)}, "names x18"),
        ("mac_x18_written_by_a_load", {0: encode_ldr_uoff(3, 18, 0, 0)}, "names x18"),
        ("mac_x18_read", {0: move(10, 18)}, "names x18"),
        ("mac_x18_is_an_address", {0: encode_ldr_uoff(3, 10, 18, 0)}, "names x18"),
        ("mac_svc", {0: 0xD4001001}, "is svc"),
        ("mac_thread_from_tpidr_el0", {1: mrs_x9}, "names tpidr_el0"),
        ("mac_tpidr_el0_written", {0: 0xD51BD040}, "names tpidr_el0"),
        ("mac_x28_written", {0: move(28, 0)}, "writes x28"),
        ("mac_thread_from_x27", {1: move(9, 27)}, "REFUSE"),
        ("mac_one_word_changed", {2: encode_ldr_uoff(3, 0, 9, 1)}, "REFUSE"),
    ]
    faults = [(name, on_mac(thread_ir), patch(edits)(words(thread)), on_mac(thread_map), None, why) for name, edits, why in bad]
    faults += [(name, on_mac(thread_ir), words(thread + [word]), on_mac(make_map("word", 20)), None, why) for name, word, why in (
        ("mac_x18_by_xpaci_behind_the_end", 0xDAC143F2, "names x18"), ("mac_x28_by_xpaci_behind_the_end", 0xDAC143FC, "writes x28"))]
    c_faults = [
        ("mac_c_call", puts_ir, puts, puts_map, table("puts", "perror"), "calls the C functions puts"),
        ("mac_stub_of_another_name", puts_ir, puts, puts_map, table("perror", "puts"), "leads to the stub of perror, the map says puts"),
        ("mac_branch_to_another_stub", puts_ir, puts[:2] + [bl(2, 0x200C)] + puts[3:], puts_map, table("puts", "perror"),
         "leads to the stub of perror, the map says puts"),
        ("mac_branch_to_no_stub", puts_ir, puts[:2] + [bl(2, 0x2004)] + puts[3:], puts_map, table("puts", "perror"), "no stub is"),
        ("mac_branch_that_the_map_does_not_name", puts_ir, puts, say_map(20, ""), table("puts", "perror"), "the map names no function"),
        ("mac_c_call_into_the_text", puts_ir, puts[:2] + [bl(2, 0x1000)] + puts[3:], puts_map, table("puts"),
         "leads into the text to 0x1000, the map says the C function puts"),
        ("mac_jump_to_a_stub_that_the_map_does_not_name", puts_ir, puts[:4] + [encode_b((0x2000 - 0x1010) // 4)], puts_map, table("puts"),
         "leads out of the text to 0x2000, the map names no function"),
        ("mac_condition_leaves_the_text", puts_ir, puts[:3] + [encode_cbz(1, 0, (0x2000 - 0x100C) // 4), ret], puts_map, table("puts"),
         "leads out of the text to 0x2000, the map names no function"),
        ("mac_code_calls_another_c_function", puts_ir, puts[:2] + [bl(2, 0x200C)] + puts[3:], say_map(20, "reloc 0x8 a64_branch26 perror +0\n"),
         table("puts", "perror"), "the code calls the C function perror, the IR calls puts"),
        ("mac_c_call_only_in_the_ir", puts_ir, puts[:2] + [0xD503201F] + puts[3:], say_map(20, ""), table("puts"),
         "the IR calls the C function puts, the code has no branch"),
        ("mac_x18_beside_a_c_call", puts_ir, puts[:3] + [move(18, 0), ret], puts_map, table("puts"), "names x18"),
        ("mac_c_call_dropped", puts_ir, puts[:2] + [0xD503201F] + puts[3:], puts_map, table("puts", "perror"), "no branch to puts"),
        ("mac_stub_table_out_of_order", puts_ir, puts, puts_map, "stave.stubs 1\nstub 0x200c a b\nstub 0x2000 puts b\n", "bad stub table"),
        ("mac_two_stubs_of_one_name", puts_ir, puts, puts_map, table("puts", "puts"), "two stubs of one name"),
        ("mac_stub_of_another_library", puts_ir, puts, puts_map, table("puts").replace("libSystem.B", "libz.1"), "the IR says"),
        ("mac_variadic_argument_on_the_stack", printf_ir, printf, printf_map, table("printf"), "calls the C functions printf"),
        ("mac_variadic_argument_in_a_register", printf_ir, printf[:3] + [0xD503201F] + printf[4:], printf_map, table("printf"),
         "calls the C functions printf"),
    ]
    faults += [(name, on_mac(ir), words(ws), on_mac(m), stubs, why) for name, ir, ws, m, stubs, why in c_faults]
    faults.append(("mac_map_for_linux", on_mac(thread_ir), words(thread), thread_map, None, "map of another program"))
    faults.append(("linux_map_for_mac", thread_ir, words(thread), on_mac(thread_map), None, "map of another program"))
    for name, ir_text, code_bytes, call_map, _, _ in call_cases():
        if name == "call_down":
            faults.append(("mac_scratch_register_of_linux", on_mac(ir_text), code_bytes, on_mac(call_map), None, "names x18"))
    return good, faults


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
    u64_bool = "type t0 int u 64\ntype t1 int u 32\ntype t2 bool"
    s64_bool = "type t0 int s 64\ntype t1 int u 32\ntype t2 bool"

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
        ("value_of_other_block", make_ir("fn @0 kept(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = eq t2 %0 0\n  cbr %2 b1() b2()\nb1():\n  %3 = add.wrap t0 %1 1\n  ret %3\nb2():\n  %4 = sub.wrap t0 %1 %0\n  ret %4\n}", u64_bool),
         words([encode_cbnz(1, 0, 3), encode_add_imm(1, 0, 1, 1), ret, encode_sub_reg(1, 0, 1, 0), ret]),
         make_map("kept", 20, blocks=["block b1 0x4", "block b2 0xc"], locs=["loc %0 reg x0 [0x0, 0xc)", "loc %1 reg x1 [0x0, 0x14)", "loc %0 reg x0 [0xc, 0x10)"]), None,
         [
             ("kept_value_from_another_register", patch({1: encode_add_imm(1, 0, 2, 1)}), None),
             ("kept_value_operands_swapped", patch({3: encode_sub_reg(1, 0, 0, 1)}), None),
             ("kept_value_clobbered_by_the_branch_test", patch({0: encode_cbnz(1, 1, 3)}), None),
             ("map_kept_value_in_another_register", lambda bs: bs, make_map("kept", 20, blocks=["block b1 0x4", "block b2 0xc"], locs=["loc %0 reg x0 [0x0, 0xc)", "loc %1 reg x2 [0x4, 0x14)", "loc %0 reg x0 [0xc, 0x10)"])),
             ("map_kept_value_without_a_place", lambda bs: bs, make_map("kept", 20, blocks=["block b1 0x4", "block b2 0xc"], locs=["loc %0 reg x0 [0x0, 0x14)"])),
         ]),
        ("fact_at_a_cut", make_ir("fn @0 below(t0) -> t0 {\nb0(%0: t0):\n  %1 = lt t2 %0 100\n  cbr %1 b1() b2()\nb1():\n  %2 = add t0 %0 1 !0\n  ret %2\nb2():\n  ret 0\n}", u64_bool, "site 0 \"a.stv\" 1 1 below"),
         words([0xF101901F, encode_bcond(0x2, 3), encode_add_imm(1, 0, 0, 1), ret, encode_movz(1, 0, 0), ret]),
         make_map("below", 24, blocks=["block b1 0x8", "block b2 0x10"], locs=["loc %0 reg x0 [0x0, 0x10)"]), None,
         [
             ("fact_from_the_other_side", patch({1: encode_bcond(0x3, 3)}), None),
             ("fact_from_a_signed_test", patch({1: encode_bcond(0xA, 3)}), None),
             ("fact_from_another_register", patch({0: 0xF101903F}), None),
             ("fact_from_a_narrow_test", patch({0: 0x7101901F}), None),
             ("fact_without_the_test", patch({1: nop}), None),
         ]),
        ("blocks_without_code", make_ir("fn @0 pick(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = eq t2 %0 0\n  cbr %2 b1() b2()\nb1():\n  br b3(%1)\nb2():\n  br b3(%0)\nb3(%3: t0):\n  %4 = add.wrap t0 %3 1\n  ret %4\n}", u64_bool),
         words([0xF100001F, encode_csel(1, 0, 1, 0, 0x0), encode_add_imm(1, 0, 0, 1), ret]),
         make_map("pick", 16, blocks=["block b1 bypassed", "block b2 bypassed", "block b3 0x8"], locs=["loc %3 reg x0 [0x8, 0xc)"]), None,
         [
             ("bypassed_arms_swapped", patch({1: encode_csel(1, 0, 0, 1, 0x0)}), None),
             ("bypassed_test_flipped", patch({1: encode_csel(1, 0, 1, 0, 0x1)}), None),
             ("bypassed_select_dropped", patch({1: nop}), None),
         ]),
        ("empty_block_with_a_place", make_ir("fn @0 pick(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = eq t2 %0 0\n  cbr %2 b1() b2()\nb1():\n  br b3(%1)\nb2():\n  br b3(%0)\nb3(%3: t0):\n  %4 = add.wrap t0 %3 1\n  ret %4\n}", u64_bool),
         words([encode_cbnz(1, 0, 2), encode_orr_reg(1, 0, 31, 1), encode_add_imm(1, 0, 0, 1), ret]),
         make_map("pick", 16, blocks=["block b1 0x4", "block b2 0x8", "block b3 0x8"], locs=["loc %1 reg x1 [0x0, 0x8)", "loc %0 reg x0 [0x0, 0x4)", "loc %3 reg x0 [0x8, 0xc)"]), None,
         [
             ("empty_block_move_dropped", patch({1: nop}), None),
             ("empty_block_move_from_another_register", patch({1: encode_orr_reg(1, 0, 31, 2)}), None),
             ("empty_block_branch_flipped", patch({0: encode_cbz(1, 0, 2)}), None),
         ]),
        ("test_behind_a_test", make_ir("fn @0 both(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = eq t2 %0 0\n  cbr %2 b1() b3()\nb1():\n  %3 = eq t2 %1 0\n  cbr %3 b2() b3()\nb2():\n  ret 1\nb3():\n  ret %0\n}", u64_bool),
         words([0xF100001F, 0xFA400820, encode_bcond(0x1, 3), encode_movz(1, 0, 1), ret, ret]),
         make_map("both", 24, blocks=["block b1 bypassed", "block b2 0xc", "block b3 0x14"], locs=["loc %0 reg x0 [0x0, 0x18)"]), None,
         [
             ("second_test_of_another_register", patch({1: 0xFA400840}), None),
             ("second_test_dropped", patch({1: nop}), None),
             ("second_test_under_the_other_condition", patch({1: 0xFA401820}), None),
             ("second_test_joined_by_or", patch({1: 0xFA401824}), None),
         ]),
        ("panic_block", make_ir("fn @0 bound(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = lt t2 %0 %1\n  cbr %2 b1() b2()\nb1():\n  %3 = add.wrap t0 %0 %1\n  ret %3\nb2():\n  panic.bounds () !0\n  unreachable\n}", u64_bool, "site 0 \"a.stv\" 1 1 bound"),
         words([encode_cmp_reg(1, 0, 1), encode_bcond(0x2, 3), encode_add_reg(1, 0, 0, 1), ret, encode_brk(0x100)]),
         make_map("bound", 20, blocks=["block b1 0x8", "block b2 0x10"], locs=["loc %0 reg x0 [0x0, 0xc)", "loc %1 reg x1 [0x0, 0xc)"]), "stub 0x1010 bounds 0\n",
         [
             ("panic_of_another_kind", patch({4: encode_brk(0x101)}), None),
             ("panic_on_the_other_side", patch({1: encode_bcond(0x3, 3)}), None),
             ("panic_branch_dropped", patch({1: nop}), None),
             ("panic_replaced_by_a_return", patch({4: ret}), None),
         ]),
        ("place_missing_in_the_map", make_ir("fn @0 kept(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = eq t2 %0 0\n  cbr %2 b1() b2()\nb1():\n  %3 = add.wrap t0 %1 1\n  ret %3\nb2():\n  %4 = sub.wrap t0 %1 %0\n  ret %4\n}", u64_bool),
         words([encode_cbnz(1, 0, 3), encode_add_imm(1, 0, 1, 1), ret, encode_sub_reg(1, 0, 1, 0), ret]),
         make_map("kept", 20, blocks=["block b1 0x4", "block b2 0xc"], locs=["loc %0 reg x0 [0x0, 0x4)", "loc %1 reg x1 [0x0, 0x4)"]), None,
         [
             ("missing_place_of_a_value_from_another_register", patch({1: encode_add_imm(1, 0, 2, 1)}), None),
             ("missing_place_operands_swapped", patch({3: encode_sub_reg(1, 0, 0, 1)}), None),
             ("missing_place_near_a_wrong_one", lambda bs: bs, make_map("kept", 20, blocks=["block b1 0x4", "block b2 0xc"], locs=["loc %0 reg x0 [0x0, 0x4)", "loc %1 reg x1 [0x0, 0x4)", "loc %1 reg x2 [0x8, 0xc)"])),
         ]),
        ("equal_to_a_negative_constant", make_ir("fn @0 same(t0) -> t0 {\nb0(%0: t0):\n  %1 = eq t2 %0 -12\n  cbr %1 b1() b2()\nb1():\n  ret 1\nb2():\n  ret 0\n}", s64_bool),
         words([0xB100301F, encode_bcond(0x1, 3), encode_movz(1, 0, 1), ret, encode_movz(1, 0, 0), ret]),
         make_map("same", 24, blocks=["block b1 0x8", "block b2 0x10"], locs=["loc %0 reg x0 [0x0, 0x8)"]), None,
         [
             ("cmn_constant_off_by_one", patch({0: 0xB100341F}), None),
             ("cmn_changed_to_cmp", patch({0: 0xF100301F}), None),
             ("cmn_narrow", patch({0: 0x3100301F}), None),
             ("cmn_of_another_register", patch({0: 0xB100303F}), None),
             ("cmn_branch_flipped", patch({1: encode_bcond(0x0, 3)}), None),
         ]),
        ("less_than_a_negative_constant", make_ir("fn @0 low(t0) -> t0 {\nb0(%0: t0):\n  %1 = lt t2 %0 -128\n  cbr %1 b1() b2()\nb1():\n  ret 1\nb2():\n  ret 0\n}", s64_bool),
         words([0xB102001F, encode_bcond(0xA, 3), encode_movz(1, 0, 1), ret, encode_movz(1, 0, 0), ret]),
         make_map("low", 24, blocks=["block b1 0x8", "block b2 0x10"], locs=["loc %0 reg x0 [0x0, 0x8)"]), None,
         [
             ("cmn_unsigned_condition", patch({1: encode_bcond(0x2, 3)}), None),
             ("cmn_strict_condition", patch({1: encode_bcond(0xC, 3)}), None),
             ("cmn_sign_condition", patch({1: encode_bcond(0x5, 3)}), None),
             ("cmn_less_constant_off_by_one", patch({0: 0xB102041F}), None),
         ]),
        ("scaled_index", make_ir("fn @0 at(t1, t0) -> t0 {\nb0(%0: t1, %1: t0):\n  %2 = addr.elem t1 %0 %1\n  %3 = load t0 %2\n  ret %3\n}", "type t0 int u 64\ntype t1 ptr const t0"),
         words([0xF8617800, ret]), make_map("at", 8), None,
         [
             ("index_not_scaled", patch({0: 0xF8616800}), None),
             ("index_and_base_swapped", patch({0: 0xF8607820}), None),
             ("index_from_the_low_half", patch({0: 0xF861D800}), None),
             ("index_load_narrow", patch({0: 0xB8617800}), None),
             ("index_of_another_register", patch({0: 0xF8627800}), None),
         ]),
        ("index_below_a_limit", make_ir("fn @0 at(t1, t0) -> t0 {\nb0(%0: t1, %1: t0):\n  check.bounds () %1 512 !0\n  %2 = addr.elem t1 %0 %1\n  %3 = load t0 %2\n  ret %3\n}", "type t0 int u 64\ntype t1 ptr const t0", "site 0 \"a.stv\" 1 1 at"),
         words([0xF108003F, encode_bcond(0x2, 3), 0xF8617800, ret, encode_brk(0x100)]),
         make_map("at", 20), "stub 0x1010 bounds 0\n",
         [
             ("limit_off_by_one", patch({0: 0xF108043F}), None),
             ("limit_let_through", patch({1: encode_bcond(0x8, 3)}), None),
             ("limit_signed", patch({1: encode_bcond(0xA, 3)}), None),
             ("limit_test_narrow", patch({0: 0x7108003F}), None),
             ("limit_test_of_the_base", patch({0: 0xF108001F}), None),
             ("limit_branch_dropped", patch({1: nop}), None),
         ]),
        ("constant_kept_in_a_register", make_ir("fn @0 up(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  br b1(%0)\nb1(%2: t0):\n  %3 = lt t2 %2 %1\n  cbr %3 b2() b3()\nb2():\n  %4 = add.wrap t0 %2 7\n  br b1(%4)\nb3():\n  ret %2\n}", u64_bool),
         words([encode_movz(1, 9, 7), encode_cmp_reg(1, 0, 1), encode_bcond(0x2, 4), encode_add_reg(1, 0, 0, 9), nop, encode_b(-4), ret]),
         make_map("up", 28, blocks=["block b1 0x4", "block b2 0xc", "block b3 0x18"], locs=["loc %0 reg x0 [0x0, 0x4)", "loc %1 reg x1 [0x0, 0x18)", "loc %2 reg x0 [0x4, 0x1c)"]), None,
         [
             ("kept_constant_off_by_one", patch({0: encode_movz(1, 9, 8)}), None),
             ("kept_constant_never_set", patch({0: nop}), None),
             ("kept_constant_changed_in_the_loop", patch({4: encode_add_imm(1, 9, 9, 1)}), None),
             ("kept_constant_overwritten_in_the_loop", patch({4: encode_movz(1, 9, 6)}), None),
             ("kept_constant_read_from_another_register", patch({3: encode_add_reg(1, 0, 0, 10)}), None),
             ("kept_constant_overwritten_by_an_argument", patch({4: encode_orr_reg(1, 9, 31, 1)}), None),
         ]),
    ]

    thread_types = "type t0 int u 64\ntype t1 int u size\ntype t2 ptr mut t0\ntype t3 ref mut t0"
    thread_block = "  %1 = intrinsic.thread_block t1\n  %2 = cast t2 %1\n  %3 = cast t3 %2\n"
    mrs_x9 = mrs_tpidr | 9
    thread_faults = [
        ("thread_read_only_register", patch({0: 0xD53BD069}), None),
        ("thread_register_of_the_kernel", patch({0: 0xD538D089}), None),
        ("thread_flags_instead", patch({0: 0xD53B4209}), None),
        ("thread_counter_instead", patch({0: 0xD53BE049}), None),
        ("thread_register_written", patch({0: 0xD51BD049}), None),
        ("thread_read_into_another_register", patch({0: mrs_tpidr | 10}), None),
        ("thread_read_dropped", patch({0: nop}), None),
        ("thread_from_the_platform_register", patch({0: encode_orr_reg(1, 9, 31, 18)}), None),
    ]
    cases += [
        ("thread_word_get", make_ir("fn @0 thread_word_get(t0) -> t0 {\nb0(%0: t0):\n" + thread_block + "  %4 = load t0 %3\n  ret %4\n}", thread_types),
         words([mrs_x9, encode_ldr_uoff(3, 0, 9, 0), ret]), make_map("thread_word_get", 12), None, thread_faults + [
             ("thread_word_after_the_first", patch({1: encode_ldr_uoff(3, 0, 9, 1)}), None),
             ("thread_word_lower_half", patch({1: encode_ldr_uoff(2, 0, 9, 0)}), None),
             ("thread_address_returned", patch({1: encode_orr_reg(1, 0, 31, 9)}), None),
             ("thread_word_of_the_argument", patch({1: encode_ldr_uoff(3, 0, 0, 0)}), None),
         ]),
        ("thread_word_set", make_ir("fn @0 thread_word_set(t0) {\nb0(%0: t0):\n" + thread_block + "  store () %3 %0\n  ret\n}", thread_types),
         words([mrs_x9, encode_str_uoff(3, 0, 9, 0), ret]), make_map("thread_word_set", 12), None, thread_faults + [
             ("thread_store_dropped", patch({1: nop}), None),
             ("thread_store_to_the_second_word", patch({1: encode_str_uoff(3, 0, 9, 1)}), None),
             ("thread_store_narrow", patch({1: encode_str_uoff(2, 0, 9, 0)}), None),
             ("thread_store_of_the_address", patch({1: encode_str_uoff(3, 9, 9, 0)}), None),
         ]),
    ]

    x19_slot, x20_slot = "saved x19 [x29-8]", "saved x20 [x29-16]"

    def saved_map(*saved):
        return make_map("climb", 72, entry_off=20, blocks=["block b1 0x1c", "block b2 0x24", "block b3 0x30"],
                        locs=["loc %0 reg x0 [0x14, 0x18)", "loc %1 reg x1 [0x14, 0x1c)", "loc %1 reg x20 [0x1c, 0x30)", "loc %2 reg x19 [0x1c, 0x34)"] + list(saved),
                        frameless=False, locals_sz=16)

    cases.append(
        ("saved_registers_over_a_loop", make_ir("fn @0 climb(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  br b1(%0)\nb1(%2: t0):\n  %3 = lt t2 %2 %1\n  cbr %3 b2() b3()\nb2():\n  %4 = add.wrap t0 %2 7\n  br b1(%4)\nb3():\n  ret %2\n}", u64_bool),
         words([stp_fp_lr, mov_fp_sp, encode_sub_imm(1, 31, 31, 16), encode_stur(19, 29, -8), encode_stur(20, 29, -16),
                encode_orr_reg(1, 19, 31, 0), encode_orr_reg(1, 20, 31, 1),
                encode_cmp_reg(1, 19, 20), encode_bcond(0x2, 4), encode_add_imm(1, 19, 19, 7), nop, encode_b(-4),
                encode_orr_reg(1, 0, 31, 19), encode_ldur(19, 29, -8), encode_ldur(20, 29, -16), 0x910003BF, ldp_fp_lr, ret]),
         saved_map(x19_slot, x20_slot), None,
         [
             ("saved_register_not_restored", patch({13: nop}), None),
             ("second_saved_register_not_restored", patch({14: nop}), None),
             ("saved_register_restored_from_the_other_slot", patch({13: encode_ldur(19, 29, -16)}), None),
             ("saved_registers_restored_crosswise", patch({13: encode_ldur(19, 29, -16), 14: encode_ldur(20, 29, -8)}), None),
             ("saved_register_restored_from_the_link", patch({13: encode_ldur(19, 29, 8)}), None),
             ("saved_register_never_stored", patch({3: nop}), None),
             ("another_register_stored", patch({3: encode_stur(21, 29, -8)}), None),
             ("both_registers_stored_in_one_slot", patch({4: encode_stur(20, 29, -8)}), None),
             ("slot_overwritten_in_the_loop", patch({10: encode_stur(0, 29, -8)}), None),
             ("slot_half_overwritten_in_the_loop", patch({10: 0xB81F83A0}), None),
             ("register_without_a_slot_changed_in_the_loop", patch({10: encode_orr_reg(1, 21, 31, 0)}), None),
             ("saved_register_restored_in_the_loop", patch({10: encode_ldur(19, 29, -8)}), None),
             ("other_saved_register_restored_in_the_loop", patch({10: encode_ldur(20, 29, -16)}), None),
             ("map_with_the_slots_exchanged", patch({}), saved_map("saved x19 [x29-16]", "saved x20 [x29-8]")),
             ("map_without_a_saved_register", patch({}), saved_map(x19_slot)),
             ("map_without_saved_registers", patch({}), saved_map()),
             ("map_with_two_registers_in_one_slot", patch({}), saved_map(x19_slot, "saved x20 [x29-8]")),
             ("map_with_a_slot_below_the_frame", patch({}), saved_map(x19_slot, "saved x20 [x29-24]")),
             ("map_with_a_slot_between_two", patch({}), saved_map(x19_slot, "saved x20 [x29-12]")),
         ]))

    page, touch, rest = 0xD14007FF, 0xF90003FF, encode_sub_imm(1, 31, 31, 128)

    def deep_map(locals_sz=8320, pages=2, left=128):
        return make_map("deep", 44, entry_off=28, locs=[f"probe fixed unroll pages {pages} rest {left} pc [0x8, 0x1c)"],
                        frameless=False, locals_sz=locals_sz)

    cases.append(
        ("frame_with_a_probe_of_each_page", make_ir("fn @0 deep(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = add.wrap t0 %0 %1\n  ret %2\n}", "type t0 int u 64"),
         words([stp_fp_lr, mov_fp_sp, page, touch, page, touch, rest, encode_add_reg(1, 0, 0, 1), 0x910003BF, ldp_fp_lr, ret]),
         deep_map(), None,
         [
             ("first_probe_dropped", patch({3: nop}), None),
             ("second_probe_dropped", patch({5: nop}), None),
             ("frame_in_one_leap", patch({2: 0xD1400BFF, 3: nop, 4: nop, 5: nop}), None),
             ("frame_in_one_leap_and_one_probe", patch({2: 0xD1400BFF, 4: nop, 5: nop}), None),
             ("step_of_two_pages", patch({2: 0xD1400BFF}), None),
             ("step_up", patch({2: 0x914007FF}), None),
             ("probe_before_the_step", patch({2: touch, 3: page}), None),
             ("probe_of_another_address", patch({5: 0xF900001F}), None),
             ("rest_of_the_frame_dropped", patch({6: nop}), None),
             ("rest_of_the_frame_too_small", patch({6: encode_sub_imm(1, 31, 31, 112)}), None),
             ("probed_frame_not_opened", patch({0: nop}), None),
             ("probed_frame_not_released", patch({8: nop}), None),
             ("map_with_one_page_less", patch({}), deep_map(4224, 1)),
             ("map_with_one_page_more", patch({}), deep_map(12416, 3)),
         ]))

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
        ("comparison_of_two_literals", u64_u32, [0xD2800000, ret],
         "() -> t0 {\nb0():\n  ret 0\n}",
         "() -> t0 {\nb0():\n  %0 = lt t2 -1 2\n  %1 = cast t0 %0\n  ret %1\n}"),
        ("comparison_of_two_large_literals", u64_u32, [0xD2800020, ret],
         "() -> t0 {\nb0():\n  ret 1\n}",
         "() -> t0 {\nb0():\n  %0 = lt t2 18446744073709551615 2\n  %1 = cast t0 %0\n  ret %1\n}"),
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

    cases += split_cases() + field_cases()
    total = 0
    refused = 0
    passed_clean = 0
    with_calls = call_cases()
    mac_good, mac_faults = mac_cases()
    bases = len(cases) + len(typed_cases) + len(with_calls) + len(mac_good) + 1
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
        for name, ir_text, code_bytes, call_map, shown, faults in with_calls:
            ir_path = os.path.join(td, f"{name}.ir")
            with open(ir_path, "w") as f:
                f.write(ir_text)
            ok, out = run_checker(exe, ir_path, code_bytes, call_map, calls=True)
            ok = ok and out.endswith(shown + " by=calls")
            if ok:
                passed_clean += 1
            print(f"BASE {name} {'OK' if ok else 'SKIP'} {out}")
            for fault, edits, fault_map, traps in faults:
                total += 1
                changed = patch(edits)(code_bytes)
                if edits and changed == code_bytes:
                    sys.exit(f"planted: {name} {fault} changes nothing")
                mok, mout = run_checker(exe, ir_path, changed, fault_map or call_map, traps, calls=True)
                if not mok:
                    refused += 1
                    print(f"PLANTED {name}.{fault} REFUSED {mout}")
                else:
                    print(f"PLANTED {name}.{fault} ACCEPTED {mout}")
        ir_path = os.path.join(td, "mac.ir")
        for name, ir_text, ws, mac_map in mac_good:
            with open(ir_path, "w") as f:
                f.write(ir_text)
            ok, out = run_checker(exe, ir_path, words(ws), mac_map, handler="0x1ffc")
            if ok:
                passed_clean += 1
            print(f"BASE {name} {'OK' if ok else 'SKIP'} {out}")
        for name, ir_text, code_bytes, mac_map, stubs, why in mac_faults:
            total += 1
            with open(ir_path, "w") as f:
                f.write(ir_text)
            mok, mout = run_checker(exe, ir_path, code_bytes, mac_map, handler="0x1ffc", stubs=stubs)
            if not mok and why in mout:
                refused += 1
                print(f"PLANTED {name} REFUSED {mout}")
            else:
                print(f"PLANTED {name} {'ACCEPTED' if mok else 'REFUSED FOR ANOTHER REASON'} {mout}")
        total += 1
        name, ir_text, code_bytes, mac_map, stubs, _ = next(f for f in mac_faults if f[0] == "mac_c_call")
        with open(ir_path, "w") as f:
            f.write(ir_text)
        mok, mout = run_checker(exe, ir_path, code_bytes, mac_map, stubs=stubs)
        if not mok and mout == "error: --stubs needs --linked":
            refused += 1
            print(f"PLANTED mac_stubs_without_linked REFUSED {mout}")
        else:
            print(f"PLANTED mac_stubs_without_linked {'ACCEPTED' if mok else 'REFUSED FOR ANOTHER REASON'} {mout}")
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
    if total == 0 or refused != total or passed_clean != bases:
        sys.exit(1)


if __name__ == "__main__":
    main()
