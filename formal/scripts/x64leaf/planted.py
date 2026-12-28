#!/usr/bin/env python3
import os
import re
import subprocess
import sys
import tempfile

BASE = 0x1000
HANDLER = 0x2000
BOUNDS = 0


def hx(s):
    return bytes.fromhex(s.replace(" ", ""))


def make_ir(fn_text, types, site=None):
    lines = ['stave.ir 4 "x86_64-linux" release opt']
    lines += [f"type t{i} {t}" for i, t in enumerate(types)]
    if site:
        lines.append(f'site 0 "a.stv" 1 1 {site}')
    lines.append(fn_text)
    return "\n".join(lines) + "\n"


def make_map(sym, size, entry, blocks, locs, locals_sz=0, saved=(), epilogue=None, extra=()):
    lines = [
        "stave.map 1",
        "target x86_64-linux-v2",
        "mode release",
        f"text_vaddr 0x{BASE:x}",
        f"fn @0 {sym} text [0x0, 0x{size:x}) vaddr 0x{BASE:x} size {size} entry 0x{entry:x} frameless 0",
        f"epilogue 0x{epilogue:x}",
        f"frame {16 + locals_sz} locals {locals_sz} below 0",
        "saved x5 [x29+0]",
    ]
    lines += [f"saved x{reg} [x29-{off}]" for reg, off in saved]
    lines += [f"block b{b} 0x{pc:x}" for b, pc in blocks]
    lines += list(extra)
    lines += [f"loc %{v} reg {reg if isinstance(reg, str) else f'x{reg}'} [0x{lo:x}, 0x{hi:x})" for v, reg, lo, hi in locs]
    return "\n".join(lines) + "\n"


def stub(kind, site, at):
    rel = (HANDLER - (BASE + at + 15)) & 0xFFFFFFFF
    return (b"\xbf" + kind.to_bytes(4, "little") + b"\xbe" + site.to_bytes(4, "little")
            + b"\xe8" + rel.to_bytes(4, "little") + b"\x0f\x0b")


S64 = ["int s 64"]
RELOCS = {
    "add_wrap_i64": ("relocation_not_applied", "reloc 0x5 x86_pc32 main.table -4"),
    "checked_add_i64": ("trap_call_not_linked", "reloc 0x19 x86_pc32 runtime.panic.trap -4"),
}


def binop(name, ir_line, types, code, size, faults):
    ir = make_ir(f"fn @0 {name}(t0, t0) -> t0 {{\nb0(%0: t0, %1: t0):\n{ir_line}\n  ret %2\n}}", types)
    return (name, ir, hx(code), lambda: make_map(
        name, size, 4, [(0, 4)], [(0, 7, 4, 7), (1, 6, 4, 7), (2, 7, 7, size)], epilogue=size - 2), faults)


BASE_OF = {
    "restore_below_red_zone": "sum_to_u64_large_frame",
    "restore_from_released_frame": "sum_to_u64_large_frame",
    "needed_check_dropped": "fact_from_branch",
    "needed_check_of_two_values_dropped": "fact_from_two_values",
    "second_block_adds_two": "two_blocks_one_place",
    "second_block_subtracts": "two_blocks_one_place",
    "block_without_code_takes_other_value": "block_without_code",
    "frame_without_probe": "probed_frame",
    "frame_probed_once": "probed_frame",
    "sum_low_called_whole": "sum_low",
}
U32 = ["int u 32", "bool"]


def plain(name, params, blocks, types, site=None):
    args = ", ".join(t for t in params)
    names = ", ".join(f"%{i}: {t}" for i, t in enumerate(params))
    text = [f"fn @0 {name}({args}) -> t0 {{", f"b0({names}):"] + blocks + ["}"]
    return make_ir("\n".join(text), types, site and name)


def carried_facts():
    out = []

    def over(least):
        return plain("over_base", ["t0"], [
            f"  %1 = ge t1 %0 {least}", "  cbr %1 b1() b2()", "b1():", "  %2 = sub t0 %0 4096 !0", "  ret %2",
            "b2():", "  ret %0"], U32, True)

    def over_map():
        return make_map("over_base", 30, 4, [(0, 4), (1, 18), (2, 13)], [(0, 7, 4, 25), (2, 8, 25, 30)], epilogue=16)

    code = "55 4889e5 4881ff{} 7305 4889f8 c9 c3 448d8700f0ffff 4c89c0 c9 c3"
    out.append(("fact_from_branch", over(4096), hx(code.format("00100000")), over_map, [
        ("bound_too_low", 4, "4881ff00100000", "4881ffff0f0000"),
        ("bound_too_high", 4, "4881ff00100000", "4881ff01100000"),
        ("branch_inverted", 11, "7305", "7205"),
        ("branch_equal_lost", 11, "7305", "7705"),
        ("branch_dropped", 11, "7305", "6690"),
        ("difference_of_other_constant", 18, "448d8700f0ffff", "448d87fff0ffff"),
    ]))
    out.append(("needed_check_dropped", over(4095), hx(code.format("ff0f0000")), over_map, None))

    def last(op):
        return plain("last_node", ["t0", "t0"], [
            f"  %2 = {op} t1 %1 %0", "  cbr %2 b1() b2()", "b1():", "  %3 = sub t0 %1 1 !0", "  br b3(%3)",
            "b2():", "  br b3(%0)", "b3(%4: t0):", "  ret %4"], U32, True)

    def last_map():
        return make_map("last_node", 25, 4, [(0, 4), (1, 14), (2, 9), (3, 20)],
                        [(0, 7, 4, 20), (1, 6, 4, 17), (3, 6, 17, 20), (4, 9, 20, 25)], epilogue=23)

    code = "55 4889e5 4839fe {}05 4989f9 eb06 83ee01 4989f1 4c89c8 c9 c3"
    out.append(("fact_from_two_values", last("gt"), hx(code.format("77")), last_map, [
        ("branch_also_when_equal", 7, "7705", "7305"),
        ("branch_inverted", 7, "7705", "7605"),
        ("operands_swapped", 4, "4839fe", "4839f7"),
        ("subtract_two", 14, "83ee01", "83ee02"),
        ("move_dropped", 17, "4989f1", "0f1f00"),
    ]))
    out.append(("needed_check_of_two_values_dropped", last("ge"), hx(code.format("73")), last_map, None))
    return out


def shared_places():
    out = []
    ir = make_ir("fn @0 store_small(t2, t0) site 0 {\nb0(%0: t2, %1: t0):\n  %2 = ge t1 %1 32\n  cbr %2 b1() b2()\n"
                 "b1():\n  ret\nb2():\n  store () %0 %1\n  ret\n}",
                 ["int u 64", "bool", "ref mut t0"], "store_small")
    out.append(("empty_return", ir, hx("55 4889e5 4883fe20 7303 488937 c9 c3 ebfc"), lambda: make_map(
        "store_small", 17, 4, [(0, 4), (1, 15), (2, 10)], [(0, 7, 4, 13), (1, 6, 4, 13)], epilogue=13), [
        ("branch_inverted", 8, "7303", "7203"),
        ("branch_equal_lost", 8, "7303", "7703"),
        ("branch_dropped", 8, "7303", "6690"),
        ("branch_past_leave", 8, "7303", "7304"),
        ("store_dropped", 10, "488937", "0f1f00"),
        ("bound_off_by_one", 4, "4883fe20", "4883fe1f"),
    ]))

    ir = plain("pick", ["t0", "t0"], [
        "  %2 = lt t1 %0 %1", "  cbr %2 b1() b2()", "b1():", "  ret %0", "b2():", "  %3 = add.wrap t0 %0 %1",
        "  ret %3"], ["int u 64", "bool"])
    out.append(("empty_return_of_value", ir, hx("55 4889e5 4889f8 4839f7 7206 4801f7 4889f8 c9 c3"), lambda: make_map(
        "pick", 20, 4, [(0, 4), (1, 18), (2, 12)], [(0, 7, 4, 15), (1, 6, 4, 15), (3, 7, 15, 20)], epilogue=18), [
        ("other_value_returned", 4, "4889f8", "4889f0"),
        ("value_not_set", 4, "4889f8", "0f1f00"),
        ("branch_inverted", 10, "7206", "7306"),
        ("branch_dropped", 10, "7206", "6690"),
        ("branch_past_leave", 10, "7206", "7207"),
        ("sum_to_difference", 12, "4801f7", "4829f7"),
    ]))

    def merged(second):
        return plain("larger_next", ["t0", "t0"], [
            "  %2 = lt t1 %0 %1", "  cbr %2 b1(%1) b2(%0)", "b1(%3: t0):", "  %4 = add.wrap t0 %3 1", "  ret %4",
            "b2(%5: t0):", f"  %6 = {second}", "  ret %6"], ["int u 64", "bool"])

    def merged_map():
        return make_map("larger_next", 21, 4, [(0, 4), (1, 12), (2, 12)],
                        [(0, 7, 4, 12), (1, 6, 4, 12), (3, 6, 12, 16), (4, 6, 16, 21), (5, 6, 12, 16), (6, 6, 16, 21)],
                        epilogue=19)

    code = hx("55 4889e5 4839f7 7203 4889fe 4883c601 4889f0 c9 c3")
    out.append(("two_blocks_one_place", merged("add.wrap t0 %5 1"), code, merged_map, [
        ("value_of_second_block_not_moved", 9, "4889fe", "0f1f00"),
        ("branch_inverted", 7, "7203", "7303"),
        ("shared_add_of_two", 12, "4883c601", "4883c602"),
        ("shared_add_dropped", 12, "4883c601", "0f1f4000"),
        ("other_value_returned", 16, "4889f0", "4889f8"),
    ]))
    out.append(("second_block_adds_two", merged("add.wrap t0 %5 2"), code, merged_map, None))
    out.append(("second_block_subtracts", merged("sub.wrap t0 %5 1"), code, merged_map, None))

    def no_code(ir_line):
        return make_ir("fn @0 smaller_next(t0, t0) -> t2 {\nb0(%0: t0, %1: t0):\n  %2 = lt t1 %0 %1\n"
                       f"  cbr %2 b1() b3()\nb1():\n  %3 = {ir_line}\n  br b2(%3)\nb2(%4: t2):\n"
                       "  %5 = add.wrap t2 %4 1\n  ret %5\nb3():\n  %6 = cast t2 %1\n  br b2(%6)\n}",
                       ["int u 32", "bool", "int u 64"])

    def no_code_map():
        return make_map("smaller_next", 21, 4, [(0, 4), (1, 12), (2, 12), (3, 9)],
                        [(0, 7, 4, 13), (1, 6, 4, 13), (3, 7, 12, 12), (4, 7, 12, 16), (5, 7, 16, 21), (6, 7, 12, 12)],
                        epilogue=19)

    code = hx("55 4889e5 4839f7 7203 4889f7 4883c701 4889f8 c9 c3")
    out.append(("block_without_code", no_code("cast t2 %0"), code, no_code_map, [
        ("move_dropped", 9, "4889f7", "0f1f00"),
        ("branch_inverted", 7, "7203", "7303"),
        ("shared_add_of_two", 12, "4883c701", "4883c702"),
    ]))
    out.append(("block_without_code_takes_other_value", no_code("cast t2 %1"), code, no_code_map, None))

    ir = plain("at_most", ["t0", "t0"], [
        "  %2 = gt t1 %0 %1", "  cbr %2 b1() b2()", "b1():", "  panic.bounds () !0", "  unreachable", "b2():",
        "  ret %0"], ["int u 64", "bool"], True)
    code = hx("55 4889e5 4839f7 7705 4889f8 c9 c3") + stub(BOUNDS, 0, 14)
    out.append(("jump_to_panic_block", ir, code, lambda: make_map(
        "at_most", 31, 4, [(0, 4), (1, 14), (2, 9)], [(0, 7, 4, 12), (1, 6, 4, 9)], epilogue=12,
        extra=["trap 0x7 -> 0xe bounds site 0 b1 i0"]), [
        ("branch_inverted", 7, "7705", "7605"),
        ("branch_also_when_equal", 7, "7705", "7305"),
        ("branch_dropped", 7, "7705", "6690"),
        ("wrong_trap_kind", 14, f"bf{BOUNDS:02x}000000", "bf01000000"),
        ("wrong_trap_site", 19, "be00000000", "be01000000"),
        ("dropped_trap_call", 24, stub(BOUNDS, 0, 14)[10:15].hex(), "0f1f440000"),
    ]))
    return out


SPLIT = ["int u 8", "int u size", "bool", "ptr const t2", "ptr const t0", "slice t0", "ref t5", "tuple t1 t1",
         "ptr const t1", "tuple t1 t1 t1"]


def split_values():
    def case(name, text, code, faults):
        body = hx("55 4889e5" + code + "c9 c3")
        return (name, make_ir(f"fn @0 {name}" + text, SPLIT), body,
                lambda: make_map(name, len(body), 4, [(0, 4)], [], epilogue=len(body) - 2), faults)

    return [
        case("load_bool", "(t3) -> t2 {\nb0(%0: t3):\n  %1 = load t2 %0\n  ret %1\n}",
             "0fb637 85f6 400f95c6 400fb6f6 4889f0", [
                 ("bool_compare_left_out", 7, "85f6400f95c6400fb6f6", "90" * 10),
                 ("bool_condition_inverted", 9, "400f95c6", "400f94c6"),
                 ("bool_of_two_bytes", 4, "0fb637", "0fb737"),
             ]),
        case("slice_len", "(t6) -> t1 {\nb0(%0: t6):\n  %1 = slice.len t1 %0\n  ret %1\n}", "4889f0", [
            ("length_is_the_pointer", 4, "4889f0", "4889f8"),
            ("length_from_a_free_register", 4, "4889f0", "4889d0"),
        ]),
        case("slice_of", "(t1, t4) -> t6 {\nb0(%0: t1, %1: t4):\n  %2 = slice.make t6 %1 %0\n  ret %2\n}",
             "4889f0 4889fa", [
                 ("result_words_swapped", 4, "4889f04889fa", "4889f84889f2"),
                 ("result_length_lost", 7, "4889fa", "0f1f00"),
                 ("result_length_from_a_free_register", 7, "4889fa", "4889ca"),
             ]),
        case("second_len", "(t6, t6) -> t1 {\nb0(%0: t6, %1: t6):\n  %2 = slice.len t1 %1\n  ret %2\n}", "4889c8", [
            ("argument_of_the_first_slice", 4, "4889c8", "4889f0"),
            ("argument_pointer_for_length", 4, "4889c8", "4889d0"),
        ]),
        case("pair_second", "(t1, t1) -> t1 {\nb0(%0: t1, %1: t1):\n  %2 = make t7 %0 %1\n  %3 = get t1 %2 1\n  ret %3\n}",
             "4889f0", [
                 ("field_zero_for_field_one", 4, "4889f0", "4889f8"),
             ]),
        case("triple", "(t1, t1, t1) -> t9 {\nb0(%0: t1, %1: t1, %2: t1):\n  %3 = make t9 %0 %1 %2\n  ret %3\n}",
             "488937 48895708 48894f10 4889f8", [
                 ("stored_fields_swapped", 4, "48893748895708", "48891748897708"),
                 ("stored_field_left_out", 11, "48894f10", "90909090"),
                 ("stored_field_too_far", 11, "48894f10", "48894f18"),
                 ("stored_field_too_narrow", 11, "48894f10", "90894f10"),
                 ("stored_field_from_a_free_register", 11, "48894f10", "4c894710"),
                 ("result_pointer_not_returned", 15, "4889f8", "4889f0"),
                 ("result_pointer_cut_to_32_bits", 15, "4889f8", "89f890"),
             ]),
    ]


FIELDS = SPLIT + ["int u 32", "adt d0", "adt d1", "ptr const t7", "ptr mut t7", "adt d2", "ptr mut t10", "int u 16", "ptr mut t1"]
DECLS = "decl d0 struct main.Pair\ndecl d1 enum main.Choice\ndecl d2 struct main.Tagged\n"
SHAPES = "shape t11 struct t10 t10\nshape t12 enum | | t10\nshape t15 struct t10 t12\n"


def split_fields():
    def case(name, text, code, faults, blocks=(), locs=()):
        body = hx("55 4889e5" + code + "c9 c3")
        return (name, make_ir(f"{SHAPES}fn @0 {name}" + text, FIELDS).replace("type t0 ", f"{DECLS}type t0 ", 1), body,
                lambda: make_map(name, len(body), 4, [(0, 4), *blocks], locs, epilogue=len(body) - 2), faults)

    return [
        case("field_high", "(t11) -> t10 {\nb0(%0: t11):\n  %1 = get t10 %0 1\n  ret %1\n}", "4889f8 48c1e820", [
            ("field_shift_left_out", 7, "48c1e820", "0f1f4000"),
            ("field_shift_by_two_bytes", 7, "48c1e820", "48c1e810"),
            ("field_of_a_free_register", 4, "4889f8", "4889f0"),
        ]),
        case("pack_pair", "(t10, t10) -> t11 {\nb0(%0: t10, %1: t10):\n  %2 = make t11 %0 %1\n  ret %2\n}",
             "89f8 48c1e620 4809f0", [
                 ("packed_field_left_out", 10, "4809f0", "0f1f00"),
                 ("packed_field_shift_by_two_bytes", 6, "48c1e620", "48c1e610"),
                 ("packed_fields_masked", 10, "4809f0", "4821f0"),
                 ("packed_fields_swapped", 4, "89f848c1e6204809f0", "89f048c1e7204809f8"),
             ]),
        case("enum_tag", "(t12) -> t10 {\nb0(%0: t12):\n  %1 = enum.tag t10 %0\n  ret %1\n}", "89f8 0f1f440000", [
            ("payload_for_the_tag", 4, "89f80f1f440000", "4889f848c1e820"),
            ("tag_cut_to_a_byte", 4, "89f80f1f440000", "400fb6c70f1f00"),
            ("tag_from_a_free_register", 4, "89f8", "89f0"),
        ]),
        case("enum_make", "(t10) -> t12 {\nb0(%0: t10):\n  %1 = enum.make t12 1 %0\n  ret %1\n}",
             "4889f8 48c1e020 4883c801", [
                 ("tag_of_another_variant", 11, "4883c801", "4883c802"),
                 ("tag_left_out", 11, "4883c801", "0f1f4000"),
                 ("payload_shift_by_two_bytes", 7, "48c1e020", "48c1e010"),
                 ("payload_from_a_free_register", 4, "4889f8", "4889f0"),
             ]),
        case("enum_match", "(t12) -> t10 {\nb0(%0: t12):\n  %1 = enum.tag t10 %0\n  switch %1 1:b1() _:b2()\nb1():\n"
             "  %2 = enum.get t10 %0 1 0\n  ret %2\nb2():\n  ret 0\n}",
             "83ff01 7509 4889f8 48c1e820 eb02 31c0", [
                 ("match_arms_swapped", 7, "7509", "7409"),
                 ("match_on_another_tag", 4, "83ff01", "83ff00"),
                 ("match_payload_is_the_tag", 12, "48c1e820", "0f1f4000"),
             ], [(1, 9), (2, 18)], [(0, 7, 4, 20)]),
        case("nested_enum", "(t15) -> t12 {\nb0(%0: t15):\n  %1 = get t12 %0 1\n  ret %1\n}",
             "4889f8 48c1e820 48c1e620 4809f0", [
                 ("second_word_left_out", 15, "4809f0", "0f1f00"),
                 ("second_word_shift_by_two_bytes", 11, "48c1e620", "48c1e610"),
                 ("first_word_not_shifted", 7, "48c1e820", "0f1f4000"),
             ]),
        case("copy_whole", "(t13, t14) {\nb0(%0: t13, %1: t14):\n  %2 = load t7 %0\n  store () %1 %2\n  ret\n}",
             "f30f6f0790 f30f7f0690", [
                 ("copy_loads_half", 4, "f30f6f0790", "f30f7e0790"),
                 ("copy_stores_half", 9, "f30f7f0690", "660fd60690"),
                 ("copy_from_the_next_word", 4, "f30f6f0790", "f30f6f4708"),
                 ("copy_to_the_next_word", 9, "f30f7f0690", "f30f7f4608"),
                 ("copy_to_its_source", 9, "f30f7f0690", "f30f7f0790"),
                 ("copy_left_out", 9, "f30f7f0690", "9090909090"),
             ]),
    ]


def thread_and_stack():
    out = []
    types = ["int u 64", "int u size", "ptr mut t0", "ref mut t0"]
    block = ["  %1 = intrinsic.thread_block t1", "  %2 = cast t2 %1", "  %3 = cast t3 %2"]
    load = "64488b042500000000"
    base_faults = [
        ("word_after_the_first", 4, load, "64488b042508000000"),
        ("absolute_address", 4, load, "90488b042500000000"),
        ("other_segment", 4, load, "65488b042500000000"),
        ("lower_half", 4, load, "64408b042500000000"),
        ("into_other_register", 4, load, "64488b0c2500000000"),
        ("block_load_dropped", 4, load, "660f1f840000000000"),
    ]
    ir = make_ir("\n".join(["fn @0 thread_word_set(t0) {", "b0(%0: t0):"] + block + ["  store () %3 %0", "  ret", "}"]), types)
    out.append(("thread_word_set", ir, hx("55 4889e5" + load + "488938 c9 c3"), lambda: make_map(
        "thread_word_set", 18, 4, [(0, 4)], [(0, 7, 4, 16), (1, 0, 13, 16)], epilogue=16), base_faults + [
        ("store_dropped", 13, "488938", "0f1f00"),
        ("other_value_stored", 13, "488938", "488930"),
        ("store_to_other_address", 13, "488938", "48893b"),
        ("store_to_load", 13, "488938", "488b38"),
    ]))
    ir = make_ir("\n".join(["fn @0 thread_word_get(t0) -> t0 {", "b0(%0: t0):"] + block + ["  %4 = load t0 %3", "  ret %4", "}"]), types)
    out.append(("thread_word_get", ir, hx("55 4889e5" + load + "488b00 c9 c3"), lambda: make_map(
        "thread_word_get", 18, 4, [(0, 4)], [(0, 7, 4, 13), (1, 0, 13, 16), (4, 0, 16, 18)], epilogue=16), base_faults + [
        ("address_returned", 13, "488b00", "0f1f00"),
        ("lower_half_returned", 13, "488b00", "408b00"),
        ("argument_returned", 13, "488b00", "4889f8"),
    ]))

    ir = make_ir("fn @0 probed_frame(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = add.wrap t0 %0 %1\n  ret %2\n}", S64)
    page, touch, rest = "4881ec00100000", "48830c2400", "4881ec80000000"
    body = "4801f7 4889f8 c9 c3"

    def frame_map(at):
        return lambda: make_map("probed_frame", at + 8, at, [(0, at)], [(0, 7, 4, at + 3), (1, 6, 4, at + 3), (2, 7, at + 3, at + 8)],
                                locals_sz=8320, epilogue=at + 6,
                                extra=[f"probe fixed unroll pages 2 rest 128 pc [0x4, 0x{at:x})"])

    out.append(("probed_frame", ir, hx("55 4889e5" + 2 * (page + touch) + rest + body), frame_map(35), [
        ("first_probe_dropped", 11, touch, "0f1f440000"),
        ("second_probe_dropped", 23, touch, "0f1f440000"),
        ("step_of_two_pages", 4, page, "4881ec00200000"),
        ("step_up", 4, page, "4881c400100000"),
        ("probe_before_step", 4, page + touch, touch + page),
        ("probe_changes_memory", 11, touch, "48830c2401"),
        ("probe_of_other_address", 23, touch, "4883080090"),
        ("push_dropped", 0, "55", "90"),
        ("add_to_sub", 35, "4801f7", "4829f7"),
    ]))
    out.append(("frame_without_probe", ir, hx("55 4889e5 4881ec80200000" + body), frame_map(11), None))
    out.append(("frame_probed_once", ir, hx("55 4889e5" + page + touch + "4881ec80100000" + body), frame_map(23), None))
    return out


def cases():
    out = []

    add = binop("add_wrap_i64", "  %2 = add.wrap t0 %0 %1", S64, "55 4889e5 4801f7 4889f8 c9 c3", 12, [
        ("add_to_sub", 4, "4801f7", "4829f7"),
        ("add_to_and", 4, "4801f7", "4821f7"),
        ("add_to_or", 4, "4801f7", "4809f7"),
        ("add_to_xor", 4, "4801f7", "4831f7"),
        ("width_64_to_32", 4, "4801f7", "4001f7"),
        ("wrong_source_reg", 4, "4801f7", "4801d7"),
        ("dropped_add", 4, "4801f7", "0f1f00"),
        ("illegal_opcode", 4, "4801f7", "0f0b90"),
        ("unknown_instruction", 4, "4801f7", "0fa290"),
        ("wrong_return_source", 7, "4889f8", "4889f0"),
        ("wrong_return_dest", 7, "4889f8", "4889fa"),
        ("result_to_callee_saved_rbx", 7, "4889f8", "4889fb"),
        ("dropped_return_move", 7, "4889f8", "0f1f00"),
        ("dropped_push_rbp", 0, "55", "90"),
        ("push_wrong_reg", 0, "55", "53"),
        ("dropped_frame_pointer", 1, "4889e5", "0f1f00"),
        ("dropped_leave", 10, "c9", "90"),
        ("dropped_ret", 11, "c3", "90"),
        ("ret_to_int3", 11, "c3", "cc"),
    ])
    out.append(add)

    out.append(binop("sub_wrap_i64", "  %2 = sub.wrap t0 %0 %1", S64, "55 4889e5 4829f7 4889f8 c9 c3", 12, [
        ("swapped_operands", 4, "4829f7", "4829fe"),
        ("sub_to_cmp", 4, "4829f7", "4839f7"),
    ]))

    ir = make_ir("fn @0 checked_add(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = add t0 %0 %1 !0\n  ret %2\n}",
                 S64, "checked_add")
    code = hx("55 4889e5 4801f7 7005 4889f8 c9 c3") + stub(1, 0, 14)
    out.append(("checked_add_i64", ir, code, lambda: make_map(
        "checked_add", 31, 4, [(0, 4)], [(0, 7, 4, 9), (1, 6, 4, 9), (2, 7, 9, 14)], epilogue=12,
        extra=["trap 0x7 -> 0xe overflow site 0 b0 i0"]), [
        ("dropped_trap_branch", 7, "7005", "6690"),
        ("flipped_trap_cond", 7, "7005", "7105"),
        ("overflow_to_carry", 7, "7005", "7205"),
        ("trap_target_into_return", 7, "7005", "7000"),
        ("check_after_32_bit_add", 4, "4801f7", "4001f7"),
        ("add_to_sub", 4, "4801f7", "4829f7"),
        ("wrong_trap_kind", 14, "bf01000000", "bf02000000"),
        ("wrong_trap_site", 19, "be00000000", "be01000000"),
        ("wrong_trap_handler", 24, stub(1, 0, 14)[10:15].hex(), "e8" + bytes([stub(1, 0, 14)[11] ^ 1]).hex()
         + stub(1, 0, 14)[12:15].hex()),
        ("dropped_trap_call", 24, stub(1, 0, 14)[10:15].hex(), "0f1f440000"),
    ]))

    ir = make_ir("fn @0 checked_neg(t0) -> t0 {\nb0(%0: t0):\n  %1 = neg t0 %0 !0\n  ret %1\n}", S64, "checked_neg")
    code = hx("55 4889e5 48f7df 7005 4889f8 c9 c3") + stub(1, 0, 14)
    out.append(("checked_neg_i64", ir, code, lambda: make_map(
        "checked_neg", 31, 4, [(0, 4)], [(0, 7, 4, 7), (1, 7, 9, 14)], epilogue=12,
        extra=["trap 0x7 -> 0xe overflow site 0 b0 i0"]), [
        ("neg_to_not", 4, "48f7df", "48f7d7"),
        ("dropped_trap_branch", 7, "7005", "6690"),
        ("flipped_trap_cond", 7, "7005", "7105"),
    ]))

    ir = make_ir("fn @0 max_i64(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = gt t1 %0 %1\n  %3 = select t0 %2 %0 %1\n  ret %3\n}",
                 ["int s 64", "bool"])
    out.append(("max_i64", ir, hx("55 4889e5 4989f0 4839f7 4c0f4fc7 4c89c0 c9 c3"), lambda: make_map(
        "max_i64", 19, 4, [(0, 4)], [(0, 7, 4, 14), (1, 6, 4, 14), (3, 8, 14, 19)], epilogue=17), [
        ("signed_greater_to_less", 10, "4c0f4fc7", "4c0f4cc7"),
        ("signed_to_unsigned", 10, "4c0f4fc7", "4c0f47c7"),
        ("cmov_dropped", 10, "4c0f4fc7", "0f1f4000"),
        ("compare_swapped", 7, "4839f7", "4839fe"),
        ("compare_32_bit", 7, "4839f7", "4039f7"),
        ("compare_dropped", 7, "4839f7", "0f1f00"),
        ("first_move_dropped", 4, "4989f0", "0f1f00"),
    ]))

    ir = make_ir("fn @0 shr_wrap_i64(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = shr.wrap t0 %0 %1\n  ret %2\n}", S64)
    out.append(("shr_wrap_i64", ir, hx("55 4889e5 4889f1 48d3ff 4889f8 c9 c3"), lambda: make_map(
        "shr_wrap_i64", 15, 4, [(0, 4)], [(0, 7, 4, 10), (1, 6, 4, 10), (2, 7, 10, 15)], epilogue=13), [
        ("arithmetic_to_logical", 7, "48d3ff", "48d3ef"),
        ("right_to_left", 7, "48d3ff", "48d3e7"),
        ("count_from_wrong_reg", 4, "4889f1", "4889f9"),
        ("count_not_loaded", 4, "4889f1", "0f1f00"),
        ("shift_32_bit", 7, "48d3ff", "40d3ff"),
    ]))

    ir = make_ir("fn @0 checked_div(t0, t0) -> t0 {\nb0(%0: t0, %1: t0):\n  %2 = div t0 %0 %1 !0\n  ret %2\n}",
                 S64, "checked_div")
    code = (hx("55 4889e5 4885f6 741f 4883feff 750f 49bb0000000000000080 4c39df 741b 4889f8 4899 48f7fe c9 c3")
            + stub(2, 0, 40) + stub(1, 0, 57))
    out.append(("checked_div_i64", ir, code, lambda: make_map(
        "checked_div", 74, 4, [(0, 4)], [(0, 7, 4, 33), (1, 6, 4, 38), (2, 0, 38, 40)], epilogue=38,
        extra=["trap 0x7 -> 0x28 div_by_zero site 0 b0 i0", "trap 0x1c -> 0x39 overflow site 0 b0 i0"]), [
        ("zero_check_dropped", 7, "741f", "6690"),
        ("overflow_check_dropped", 13, "750f", "eb0f"),
        ("overflow_branch_dropped", 28, "741b", "6690"),
        ("wrong_min_constant", 15, "49bb0000000000000080", "49bb0100000000000080"),
        ("compare_divisor_with_zero", 9, "4883feff", "4883fe00"),
        ("dividend_from_divisor", 30, "4889f8", "4889f0"),
        ("sign_extension_to_zero", 33, "4899", "31d2"),
        ("signed_to_unsigned_div", 35, "48f7fe", "48f7f6"),
        ("division_32_bit", 35, "48f7fe", "40f7fe"),
        ("trap_kinds_swapped", 40, "bf02000000", "bf01000000"),
    ]))

    def one_param(name, ret_t, types, code, size, locs, faults):
        ir = make_ir(f"fn @0 {name}(t1) -> t0 {{\nb0(%0: t1):\n  %1 = {ret_t} t0 %0\n  ret %1\n}}", types)
        return (name, ir, hx(code), lambda: make_map(name, size, 4, [(0, 4)], locs, epilogue=size - 2), faults)

    out.append(one_param("load_u8", "load", ["int u 8", "ptr const t0"], "55 4889e5 0fb637 4889f0 c9 c3", 12,
                         [(0, 7, 4, 7), (1, 6, 7, 12)], [
        ("zero_extend_to_sign_extend", 4, "0fb637", "0fbe37"),
        ("load_two_bytes", 4, "0fb637", "0fb737"),
        ("load_wrong_address", 4, "0fb637", "0fb636"),
        ("load_at_offset", 4, "0fb637" "4889f0", "0fb67701" "6690"),
        ("load_dropped", 4, "0fb637", "0f1f00"),
    ]))

    ir = make_ir("fn @0 sext_i8(t1) -> t0 {\nb0(%0: t1):\n  %1 = cast t0 %0\n  ret %1\n}", ["int s 64", "int s 8"])
    out.append(("sext_i8_to_i64", ir, hx("55 4889e5 4889f8 c9 c3"), lambda: make_map(
        "sext_i8", 9, 4, [(0, 4)], [(0, 7, 4, 7)], epilogue=7), [
        ("sign_lost_at_32_bits", 4, "4889f8", "89f890"),
        ("zero_extend_low_byte", 4, "4889f8" "c9c3", "400fb6c7" "c9"),
    ]))

    ir = make_ir("fn @0 store_u32(t1, t0) {\nb0(%0: t1, %1: t0):\n  store () %0 %1\n  ret\n}",
                 ["int u 32", "ptr mut t0"])
    out.append(("store_u32", ir, hx("55 4889e5 8937 c9 c3"), lambda: make_map(
        "store_u32", 8, 4, [(0, 4)], [(0, 7, 4, 6), (1, 6, 4, 6)], epilogue=6), [
        ("store_one_byte", 4, "8937", "8837"),
        ("store_wrong_value", 4, "8937", "8917"),
        ("store_wrong_address", 4, "8937", "893e"),
        ("store_dropped", 4, "8937", "6690"),
        ("store_to_load", 4, "8937", "8b37"),
    ]))

    ir = make_ir("fn @0 load_add_store(t1, t0) -> t0 {\nb0(%0: t1, %1: t0):\n  %2 = load t0 %0\n  %3 = add.wrap t0 %2 %1\n  store () %0 %3\n  ret %3\n}",
                 ["int u 32", "ptr mut t0"])
    out.append(("load_add_store_u32", ir, hx("55 4889e5 448b07 4101f0 448907 4c89c0 c9 c3"), lambda: make_map(
        "load_add_store", 18, 4, [(0, 4)], [(0, 7, 4, 13), (1, 6, 4, 10), (2, 8, 7, 10), (3, 8, 10, 18)],
        epilogue=16), [
        ("load_eight_bytes", 4, "448b07", "4c8b07"),
        ("load_wrong_address", 4, "448b07", "448b06"),
        ("add_to_sub", 7, "4101f0", "4129f0"),
        ("store_eight_bytes", 10, "448907", "4c8907"),
        ("store_dropped", 10, "448907", "0f1f00"),
        ("store_wrong_register", 10, "448907", "44890f"),
        ("store_wrong_address", 10, "448907", "448906"),
        ("wrong_return", 13, "4c89c0", "4c89c8"),
    ]))

    ir = make_ir("fn @0 sum_to(t0) -> t0 {\nb0(%0: t0):\n  br b1(0, 0)\nb1(%1: t0, %2: t0):\n  %3 = lt t1 %1 %0\n  cbr %3 b2() b3()\nb2():\n  %4 = add.wrap t0 %2 %1\n  %5 = add.wrap t0 %1 1\n  br b1(%5, %4)\nb3():\n  ret %2\n}",
                 ["int u 64", "bool"])
    code = hx("55 4889e5 4883ec10 48895df8 4889fb 4531c9 4531c0 eb07 4d01c8 4983c101 4939d9 72f4 4c89c0 488b5df8 c9 c3")
    out.append(("sum_to_u64", ir, code, lambda: make_map(
        "sum_to", 44, 15, [(0, 15), (1, 30), (2, 23), (3, 35)],
        [(0, 3, 15, 35), (1, 9, 23, 35), (2, 8, 23, 26), (2, 8, 30, 44), (4, 8, 26, 30)],
        locals_sz=16, saved=[(3, 8)], epilogue=38, extra=["edge b0 -> b1 [0xf, 0x15)"]), [
        ("unsigned_to_signed_compare", 33, "72f4", "7cf4"),
        ("below_to_below_equal", 33, "72f4", "76f4"),
        ("loop_skips_the_sum", 33, "72f4", "72f7"),
        ("entry_skips_the_test", 21, "eb07", "eb00"),
        ("sum_to_difference", 23, "4d01c8", "4d29c8"),
        ("step_two", 26, "4983c101", "4983c102"),
        ("accumulator_not_cleared", 18, "4531c0", "0f1f00"),
        ("counter_not_cleared", 15, "4531c9", "0f1f00"),
        ("callee_saved_not_restored", 38, "488b5df8", "0f1f4000"),
        ("callee_saved_not_saved", 8, "48895df8", "0f1f4000"),
        ("restore_from_wrong_slot", 38, "488b5df8", "488b5df0"),
        ("wrong_bound", 30, "4939d9", "4939c1"),
    ]))

    ir = make_ir("fn @0 sum_low(t0, t0) -> t1 {\nb0(%0: t0, %1: t0):\n  br b1(%0, 0)\nb1(%2: t0, %3: t0):\n  %4 = gt t2 %2 0\n"
                 "  cbr %4 b2() b3()\nb2():\n  %5 = xor t0 %2 %1\n  %6 = add.wrap t0 %3 %5\n  %7 = sub.wrap t0 %2 1\n"
                 "  br b1(%7, %6)\nb3():\n  %8 = cast t1 %3\n  ret %8\n}", ["int s 32", "int s 64", "bool"])
    code = hx("55 4889e5 4883ec10 48895df8 4889f3 4989f9 4531c0 eb0d 4c89ce 4831de 4101f0 4183e901 4585c9 7fee "
              "4963f0 4889f0 488b5df8 c9 c3")

    def low_map(half):
        return lambda: make_map(
            "sum_low", 53, 15, [(0, 15), (1, 36), (2, 23), (3, 41)],
            [(0, 7, 15, 23), (1, 3, 15, 41), (2, f"{half}9", 23, 41), (3, f"{half}8", 23, 32), (3, f"{half}8", 36, 44),
             (5, f"{half}6", 29, 32), (6, f"{half}8", 32, 36), (8, 6, 44, 53)],
            locals_sz=16, saved=[(3, 8)], epilogue=47, extra=["edge b0 -> b1 [0xf, 0x15)"])

    out.append(("sum_low", ir, code, low_map("w"), [
        ("extension_dropped", 41, "4963f0", "4c89c6"),
        ("extension_unsigned", 41, "4963f0", "4489c6"),
        ("test_of_64_bits", 36, "4585c9", "4d85c9"),
        ("signed_to_unsigned", 39, "7fee", "77ee"),
        ("sum_to_difference", 29, "4101f0", "4129f0"),
        ("step_two", 32, "4183e901", "4183e902"),
    ]))
    out.append(("sum_low_called_whole", ir, code, low_map("x"), None))

    ir = make_ir("fn @0 mask_low(t0) -> t0 {\nb0(%0: t0):\n  %1 = and t0 %0 255\n  %2 = xor t0 %1 %0\n  ret %2\n}", ["int u 64"])
    out.append(("mask_low", ir, hx("55 4889e5 400fb6f7 4831fe 4889f0 c9 c3"), lambda: make_map(
        "mask_low", 16, 4, [(0, 4)], [(0, 7, 4, 11), (1, 6, 8, 11), (2, 6, 11, 16)], epilogue=14), [
        ("mask_sign_extended", 4, "400fb6f7", "400fbef7"),
        ("mask_of_16_bits", 4, "400fb6f7", "400fb7f7"),
    ]))

    ir = make_ir("fn @0 sum_bytes(t1, t0) -> t0 {\nb0(%0: t1, %1: t0):\n  br b1(0, 0)\nb1(%2: t0, %3: t0):\n  %4 = lt t2 %2 %1\n  cbr %4 b2() b3()\nb2():\n  %5 = cast t3 %0\n  %6 = cast t3 %2\n  %7 = add.wrap t3 %5 %6\n  %8 = cast t1 %7\n  %9 = load t4 %8\n  %10 = cast t0 %9\n  %11 = add.wrap t0 %3 %10\n  %12 = add.wrap t0 %2 1\n  br b1(%12, %11)\nb3():\n  ret %3\n}",
                 ["int u 64", "ptr const t4", "bool", "int u size", "int u 8"])
    code = hx("55 4889e5 4883ec10 48895df8 4c8965f0 4989fc 4889f3 4531c9 4531c0 eb11 4c89e6 4c89cf 0fb6043e "
              "4901c0 4983c101 4939d9 72ea 4c89c0 488b5df8 4c8b65f0 c9 c3")
    out.append(("sum_bytes", ir, code, lambda: make_map(
        "sum_bytes", 65, 22, [(0, 22), (1, 47), (2, 30), (3, 52)],
        [(0, 12, 22, 52), (1, 3, 22, 52), (2, 9, 30, 52), (3, 8, 30, 43), (3, 8, 47, 65), (5, 6, 33, 40),
         (6, 7, 36, 40), (10, 0, 40, 43), (11, 8, 43, 47)],
        locals_sz=16, saved=[(3, 8), (12, 16)], epilogue=55, extra=["edge b0 -> b1 [0x16, 0x1c)"]), [
        ("index_dropped_from_address", 36, "0fb6043e", "0fb60690"),
        ("address_scaled", 36, "0fb6043e", "0fb6047e"),
        ("load_sign_extended", 36, "0fb6043e", "0fbe043e"),
        ("sum_to_difference", 40, "4901c0", "4929c0"),
        ("loop_back_past_load", 50, "72ea", "72f4"),
        ("live_value_overwritten_in_loop", 33, "4c89cf", "4989fc"),
        ("callee_saved_r12_not_restored", 59, "4c8b65f0", "0f1f4000"),
    ]))

    out += carried_facts() + shared_places() + split_values() + split_fields() + thread_and_stack()

    head = ("55 4889e5 4881ec90000000 48899d78ffffff 4889fb 4531c9 4531c0 eb07 4d01c8 4983c101 4939d9 72f4 4c89c0 ")
    sum_ir = next(c[1] for c in out if c[0] == "sum_to_u64")

    def large_frame(size):
        return lambda: make_map(
            "sum_to", size, 21, [(0, 21), (1, 36), (2, 29), (3, 41)],
            [(0, 3, 21, 41), (1, 9, 29, 41), (2, 8, 29, 32), (2, 8, 36, size), (4, 8, 32, 36)],
            locals_sz=144, saved=[(3, 136)], epilogue=44, extra=["edge b0 -> b1 [0x15, 0x1b)"])

    out.append(("sum_to_u64_large_frame", sum_ir, hx(head + "488b9d78ffffff c9 c3"), large_frame(53), []))
    out.append(("restore_below_red_zone", sum_ir, hx(head + "c9 488b9c2470ffffff c3"), large_frame(54), None))
    out.append(("restore_from_released_frame", sum_ir,
                hx(head + "c9 4881ec98000000 488b5c2408 4881c498000000 c3"), large_frame(65), None))

    return out


def larger_frame(map_text):
    def grow(m):
        total, local, below = (int(x) for x in m.groups())
        return f"frame {total + 16} locals {local + 16} below {below}"
    out, n = re.subn(r"^frame (\d+) locals (\d+) below (\d+)$", grow, map_text, flags=re.M)
    if n != 1:
        sys.exit(f"planted: {n} frame lines in a map")
    return out


def run_checker(exe, ir_path, code, map_text, linked=False):
    with tempfile.TemporaryDirectory() as td:
        paths = {"code.bin": code, "code.map": map_text.encode(), "trap.tbl": f"handler 0x{HANDLER:x}\n".encode()}
        for name, data in paths.items():
            with open(os.path.join(td, name), "wb") as f:
                f.write(data)
        cmd = [exe, "--ir", ir_path, "--code", os.path.join(td, "code.bin"), "--base", f"0x{BASE:x}", "--fn", "0",
               "--map", os.path.join(td, "code.map"), "--trap-table", os.path.join(td, "trap.tbl")]
        if linked:
            cmd += ["--linked", f"0x{HANDLER:x}"]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        out = (r.stdout + r.stderr).strip()
        if not out.startswith({0: "ACCEPT ", 1: "REFUSE "}.get(r.returncode, "\n")):
            sys.exit(f"planted: x64leaf ended with {r.returncode} on {os.path.basename(ir_path)}\n{out[-2000:]}")
        return r.returncode, out


PREFIXES = {0x66, 0xF2, 0xF3} | set(range(0x40, 0x50))
SWAPPED = {0x01: 0x29, 0x29: 0x01, 0x03: 0x2B, 0x2B: 0x03, 0x21: 0x09, 0x09: 0x21, 0x31: 0x09, 0x39: 0x29}


def mutations(ins):
    k = 0
    while k < len(ins) - 1 and ins[k] in PREFIXES:
        k += 1
    op = ins[k]
    nops = b"\x90" * len(ins)
    if 0x70 <= op <= 0x7F:
        return [("condition_inverted", ins[:k] + bytes([op ^ 1]) + ins[k + 1:])]
    if op == 0x0F:
        second = ins[k + 1]
        if 0x40 <= second <= 0x4F or 0x80 <= second <= 0x9F:
            return [("condition_inverted", ins[:k + 1] + bytes([second ^ 1]) + ins[k + 2:])]
        return []
    out = []
    if op in SWAPPED:
        out.append(("operation_swapped", ins[:k] + bytes([SWAPPED[op]]) + ins[k + 1:]))
    if op in (0x89, 0x88) and ins[k + 1] >> 6 != 3:
        out.append(("store_dropped", nops))
    if op in (0x89, 0x8B) and ins[k + 1] >> 6 == 3:
        out.append(("move_dropped", nops))
    return out


def built(exe, directory):
    with open(os.path.join(directory, "map.txt")) as f:
        lines = f.read().splitlines()
    base = int(next(l for l in lines if l.startswith("text_vaddr ")).split()[1], 16)
    with open(os.path.join(directory, "text.bin"), "rb") as f:
        text = f.read()
    with open(os.path.join(directory, "records.tsv")) as f:
        names = [r[1] for r in (l.rstrip("\n").split("\t") for l in f) if r[4] == "accept" and r[1].startswith("main.")]
    spans = {}
    for l in lines:
        m = re.match(r"fn @\d+ (\S+) text \[0x([0-9a-f]+), 0x([0-9a-f]+)\) vaddr 0x([0-9a-f]+) size (\d+)", l)
        if m:
            spans[m.group(1)] = (int(m.group(2), 16), int(m.group(4), 16), int(m.group(5)))
    handler = None
    for l in subprocess.check_output(["objdump", "-t", os.path.join(directory, "bin")], text=True).splitlines():
        if l.endswith(" runtime.panic.trap"):
            handler = "0x" + l.split()[0]
    if handler is None:
        sys.exit("planted: the image has no runtime.panic.trap")
    total = 0
    accepted = []
    with tempfile.TemporaryDirectory() as td:
        code = os.path.join(td, "text.bin")
        for name in names:
            lo, vaddr, size = spans[name]
            listing = subprocess.check_output(
                ["objdump", "-d", "--insn-width=15", f"--start-address=0x{vaddr:x}",
                 f"--stop-address=0x{vaddr + size:x}", os.path.join(directory, "bin")], text=True)
            for m in re.finditer(r"^\s*([0-9a-f]+):\t((?:[0-9a-f]{2} )+)", listing, re.M):
                at = lo + int(m.group(1), 16) - vaddr
                ins = hx(m.group(2))
                if text[at:at + len(ins)] != ins:
                    sys.exit(f"planted: {name}: objdump and text.bin differ at 0x{m.group(1)}")
                for fault, new in mutations(ins):
                    with open(code, "wb") as f:
                        f.write(text[:at] + new + text[at + len(new):])
                    r = subprocess.run(
                        [exe, "--ir", os.path.join(directory, "opt.txt"), "--code", code, "--base", f"0x{base:x}",
                         "--map", os.path.join(directory, "map.txt"), "--linked", handler, "--fn", name],
                        capture_output=True, text=True, timeout=60)
                    total += 1
                    if r.returncode == 0:
                        accepted.append(f"{name} {fault} at 0x{m.group(1)} {ins.hex()} -> {new.hex()}")
                    elif r.returncode != 1:
                        sys.exit(f"planted: {name} {fault}: x64leaf ended with {r.returncode}\n{r.stderr[-2000:]}")
    print(f"BUILT_SUMMARY functions={len(names)} refused={total - len(accepted)} total={total}")
    for line in accepted:
        print(f"ACCEPTED_FAULT {line}")
    if accepted:
        sys.exit(1)


def main():
    if len(sys.argv) == 4 and sys.argv[2] == "--built":
        built(sys.argv[1], sys.argv[3])
        return
    if len(sys.argv) != 2:
        sys.exit("usage: planted.py X64LEAF [--built CORPUS_OUT_DIR]")
    exe = sys.argv[1]
    total = refused = vacuous = base_ok = 0
    accepted = []
    broken = []
    verdicts = []
    all_cases = cases()
    bases = sum(c[4] is not None for c in all_cases)
    with tempfile.TemporaryDirectory() as td:
        for name, ir_text, code, map_of, faults in all_cases:
            ir_path = os.path.join(td, f"{name}.ir")
            with open(ir_path, "w") as f:
                f.write(ir_text)
            if faults is None:
                total += 1
                for linked in (False, True):
                    rc, out = run_checker(exe, ir_path, code, map_of(), linked)
                    if rc != 1:
                        break
                if rc == 1:
                    refused += 1
                    vacuous += not dict(verdicts)[BASE_OF[name]]
                    print(f"PLANTED {name} REFUSED {out}")
                else:
                    accepted.append(name)
                    print(f"PLANTED {name} ACCEPTED {out}")
                continue
            rc, out = run_checker(exe, ir_path, code, map_of())
            good = rc == 0
            base_ok += good
            verdicts.append((name, good))
            print(f"BASE {name} {'OK' if good else 'NOT-ACCEPTED'} {out}")
            rc_linked, out_linked = run_checker(exe, ir_path, code, map_of(), True)
            if (rc_linked == 0) != good:
                broken.append(f"{name}: linked and unlinked verdicts differ: {out_linked}")
            if name in RELOCS:
                fault, line = RELOCS[name]
                total += 1
                rc, out = run_checker(exe, ir_path, code, map_of() + line + "\n")
                if rc == 0:
                    accepted.append(f"{name} {fault}")
                else:
                    refused += 1
                    vacuous += not good
                print(f"PLANTED {name} {fault} {'ACCEPTED' if rc == 0 else 'REFUSED'} {out}")
                rc, out = run_checker(exe, ir_path, code, map_of() + line + "\n", True)
                if (rc == 0) != good:
                    broken.append(f"{name}: a relocation of a linked image changes the verdict: {out}")
            total += 1
            rc, out = run_checker(exe, ir_path, code, larger_frame(map_of()))
            if rc == 0:
                accepted.append(f"{name} map_frame_larger")
            else:
                refused += 1
                vacuous += not good
            print(f"PLANTED {name} map_frame_larger {'ACCEPTED' if rc == 0 else 'REFUSED'} {out}")
            for fault, at, old, new in faults:
                old_b, new_b = hx(old), hx(new)
                if code[at:at + len(old_b)] != old_b or len(new_b) > len(old_b):
                    sys.exit(f"planted: {name} {fault}: bytes at {at} are {code[at:at + len(old_b)].hex()}, not {old}")
                mutant = code[:at] + new_b + code[at + len(new_b):]
                total += 1
                rc, out = run_checker(exe, ir_path, mutant, map_of())
                if rc != 0:
                    rc, linked_out = run_checker(exe, ir_path, mutant, map_of(), True)
                    out = linked_out if rc == 0 else out
                if rc == 0:
                    accepted.append(f"{name} {fault}")
                    print(f"PLANTED {name} {fault} ACCEPTED {out}")
                else:
                    refused += 1
                    vacuous += not good
                    print(f"PLANTED {name} {fault} REFUSED{'' if good else ' (base not accepted)'} {out}")
    print(f"PLANTED_SUMMARY refused={refused} total={total} with_accepted_base={refused - vacuous} "
          f"base_ok={base_ok}/{bases}")
    for line in broken:
        print(f"BROKEN_CASE {line}")
    for line in accepted:
        print(f"ACCEPTED_FAULT {line}")
    if accepted or broken or base_ok != bases:
        sys.exit(1)


if __name__ == "__main__":
    main()
