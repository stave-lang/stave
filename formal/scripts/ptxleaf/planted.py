#!/usr/bin/env python3
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DROP = ""

FAULTS = {
    "bounds_cut": [
        ("bounds_branch_dropped", "\t@%p5 bra $L__FAIL_0;\n", DROP),
        ("bounds_compare_strict", "setp.ge.u64 %p5, %rd2, %rd1;", "setp.gt.u64 %p5, %rd2, %rd1;"),
        ("bounds_compare_signed", "setp.ge.u64 %p5, %rd2, %rd1;", "setp.ge.s64 %p5, %rd2, %rd1;"),
        ("bounds_operands_swapped", "setp.ge.u64 %p5, %rd2, %rd1;", "setp.ge.u64 %p5, %rd1, %rd2;"),
        ("bounds_index_of_other_check", "setp.ge.u64 %p3, %rd6, %rd1;", "setp.ge.u64 %p3, %rd5, %rd1;"),
        ("bounds_guard_negated", "@%p5 bra $L__FAIL_0;", "@!%p5 bra $L__FAIL_0;"),
        ("bounds_wrong_stub", "@%p4 bra $L__FAIL_1;", "@%p4 bra $L__FAIL_0;"),
        ("stub_wrong_site", "mov.u32 %r3, 4;", "mov.u32 %r3, 12;"),
        ("stub_wrong_kind", "mov.u32 %r3, 1;", "mov.u32 %r3, 2;"),
        ("stub_falls_into_next", "\tmov.u32 %r3, 4;\n\tbra $L__FAIL_COMMON;\n", "\tmov.u32 %r3, 4;\n"),
        ("panic_block_wrong_stub", "$L__BB4:\n\tbra $L__FAIL_3;", "$L__BB4:\n\tbra $L__FAIL_0;"),
        ("overflow_branch_dropped", "\t@%p6 bra $L__FAIL_2;\n", DROP),
        ("overflow_other_operand", "setp.lt.u32 %p6, %r2, %r1;", "setp.lt.u32 %p6, %r1, %r2;"),
        ("store_before_check", "\tsetp.lt.u32 %p6, %r2, %r1;\n\t@%p6 bra $L__FAIL_2;\n\tst.global.u32 [%rd3], %r2;\n",
         "\tst.global.u32 [%rd3], %r2;\n\tsetp.lt.u32 %p6, %r2, %r1;\n\t@%p6 bra $L__FAIL_2;\n"),
        ("store_address", "st.global.u32 [%rd3], %r2;", "st.global.u32 [%rd3+4], %r2;"),
        ("store_width", "st.global.u32 [%rd3], %r2;", "st.global.u16 [%rd3], %r2;"),
        ("store_value", "st.global.u32 [%rd3], %r2;", "st.global.u32 [%rd3], %r1;"),
        ("store_twice", "\tst.global.u32 [%rd3], %r2;\n", "\tst.global.u32 [%rd3], %r2;\n\tst.global.u32 [%rd3+4], %r2;\n"),
        ("store_dropped", "\tst.global.u32 [%rd3], %r2;\n", DROP),
        ("load_address", "ld.global.u32 %r1, [%rd3];", "ld.global.u32 %r1, [%rd3+4];"),
        ("load_space", "ld.global.u32 %r1, [%rd3];", "ld.shared.u32 %r1, [%rd3];"),
        ("load_width", "ld.global.u32 %r1, [%rd3];", "ld.global.u16 %r1, [%rd3];"),
        ("element_scale", "mad.lo.u64 %rd3, %rd2, 4, %rd0;", "mad.lo.u64 %rd3, %rd2, 8, %rd0;"),
        ("element_base", "mad.lo.u64 %rd3, %rd2, 4, %rd0;", "mad.lo.u64 %rd3, %rd2, 4, %rd1;"),
        ("loop_step", "add.u64 %rd4, %rd2, 1;", "add.u64 %rd4, %rd2, 2;"),
        ("loop_value_not_moved", "\tmov.b64 %rd2, %rd4;\n", DROP),
        ("loop_start", "mov.b64 %rd2, 0;", "mov.b64 %rd2, 1;"),
        ("loop_targets_swapped", "\t@%p1 bra $L__BB2;\n\tbra $L__BB3;\n", "\t@%p1 bra $L__BB3;\n\tbra $L__BB2;\n"),
        ("loop_test_narrow", "setp.lt.u64 %p1, %rd2, %rd1;", "setp.le.u64 %p1, %rd2, %rd1;"),
        ("back_edge_target", "\tbra $L__BB1;\n$L__BB3:", "\tbra $L__BB2;\n$L__BB3:"),
        ("return_dropped", "$L__BB3:\n\tret;\n", "$L__BB3:\n"),
        ("parameters_swapped", "ld.param.u64 %rd0, [main$2ebounds_param_0];", "ld.param.u64 %rd0, [main$2ebounds_param_1];"),
        ("parameter_width", "ld.param.u32 %r0, [main$2ebounds_param_3];", "ld.param.u16 %r0, [main$2ebounds_param_3];"),
        ("parameter_bool_negated", "setp.ne.u16 %p0, %rs1, 0;", "setp.eq.u16 %p0, %rs1, 0;"),
        ("reset_dropped", "\t@%p8 st.shared.u32 [__stave_blk_fail], %r8;\n", DROP),
        ("reset_value", "mov.b32 %r8, 0;", "mov.b32 %r8, 1;"),
        ("prologue_sequence_test", "setp.eq.u32 %p7, %r6, %r5;", "setp.ne.u32 %p7, %r6, %r5;"),
        ("prologue_record_test", "setp.eq.u64 %p7, %rd7, 0;", "setp.ne.u64 %p7, %rd7, 0;"),
        ("key_shift", "shl.b64 %rd15, %rd14, 24;", "shl.b64 %rd15, %rd14, 16;"),
        ("key_thread_axis", "mad.lo.u32 %r20, %r19, %r15, %r20;", "mad.lo.u32 %r20, %r19, %r14, %r20;"),
        ("key_group_axis", "mov.u32 %r9, %ctaid.z;", "mov.u32 %r9, %ctaid.x;"),
        ("record_order", "setp.lt.u64 %p10, %rd17, %rd15;", "setp.gt.u64 %p10, %rd17, %rd15;"),
        ("record_offset", "st.relaxed.gpu.global.u32 [%rd7+8], %r5;", "st.relaxed.gpu.global.u32 [%rd7+12], %r5;"),
        ("record_sequence", "st.relaxed.gpu.global.u32 [%rd7+8], %r5;", "st.relaxed.gpu.global.u32 [%rd7+8], %r3;"),
        ("record_max", "atom.global.min.u64 %rd18, [%rd7], %rd15;", "atom.global.max.u64 %rd18, [%rd7], %rd15;"),
        ("record_dropped", "\tatom.global.min.u64 %rd18, [%rd7], %rd15;\n", DROP),
        ("flag_value", "mov.u32 %r21, 1;", "mov.u32 %r21, 0;"),
        ("fail_returns", "%r21;\n\texit;\n}", "%r21;\n\tret;\n}"),
        ("shared_word_undeclared", "\t.shared .align 4 .u32 __stave_blk_fail;\n", DROP),
        ("shared_word_alignment", ".shared .align 4 .u32 __stave_blk_fail;", ".shared .align 2 .u32 __stave_blk_fail;"),
        ("shared_word_width", ".shared .align 4 .u32 __stave_blk_fail;", ".shared .align 4 .u64 __stave_blk_fail;"),
        ("shared_word_of_thread", ".shared .align 4 .u32 __stave_blk_fail;", ".local .align 4 .u32 __stave_blk_fail;"),
        ("scalar_parameter_alignment", ".param .u32 main$2ebounds_param_3,", ".param .align 16 .u32 main$2ebounds_param_3,"),
        ("record_parameter_twice", ".param .u64 main$2ebounds_param_error_record,", ".param .u64 main$2ebounds_param_error_record[2],"),
        ("sequence_parameter_alignment", ".param .u64 main$2ebounds_param_launch_seq", ".param .align 16 .u64 main$2ebounds_param_launch_seq"),
    ],
    "checked_cut": [
        ("signed_add_rule", "xor.b16 %rs24, %rs22, %rs12;", "xor.b16 %rs24, %rs2, %rs12;"),
        ("signed_sub_rule", "xor.b64 %rd22, %rd7, %rd8;", "xor.b64 %rd22, %rd6, %rd8;"),
        ("high_half_sign", "mul.hi.s16 %rs26, %rs12, %rs25;", "mul.hi.u16 %rs26, %rs12, %rs25;"),
        ("high_half_other_product", "mul.hi.s16 %rs28, %rs13, %rs2;", "mul.hi.s16 %rs28, %rs12, %rs2;"),
        ("sign_fill_count", "shr.s16 %rs27, %rs13, 15;", "shr.s16 %rs27, %rs13, 14;"),
        ("shift_bound", "setp.ge.u16 %p2, %rs1, 8;", "setp.ge.u16 %p2, %rs1, 16;"),
        ("shift_kind", "$L__FAIL_1:\n\tmov.u32 %r8, 3;", "$L__FAIL_1:\n\tmov.u32 %r8, 1;"),
        ("narrow_not_extended", "\tcvt.s16.s8 %rs6, %rs6;\n", DROP),
        ("shift_right_logical", "shr.s16 %rs7, %rs6, %r10;", "shr.u16 %rs7, %rs6, %r10;"),
        ("negate_minimum", "setp.eq.s16 %p1, %rs4, -128;", "setp.eq.s16 %p1, %rs4, -127;"),
        ("narrow_limit", "setp.gt.u16 %p4, %rs9, 255;", "setp.ge.u16 %p4, %rs9, 255;"),
        ("widen_sign", "cvt.s64.s16 %rd5, %rs7;", "cvt.u64.u16 %rd5, %rs7;"),
        ("borrow_test", "setp.lt.u16 %p8, %rs3, %rs30;", "setp.le.u16 %p8, %rs3, %rs30;"),
        ("narrow_parameter_sign", "ld.param.s8 %rs0,", "ld.param.u8 %rs0,"),
    ],
    "ints_cut": [
        ("shift_mask", "and.b32 %r10, %r0, 31;", "and.b32 %r10, %r0, 63;"),
        ("select_swapped", "selp.b32 %r7, %r6, %r5, %p0;", "selp.b32 %r7, %r5, %r6, %p0;"),
        ("select_compare", "setp.lt.s32 %p0, %r0, %r5;", "setp.lt.u32 %p0, %r0, %r5;"),
        ("case_value", "setp.eq.s32 %p2, %r0, 3;", "setp.eq.s32 %p2, %r0, 4;"),
        ("case_target", "@%p2 bra $L__BB1;", "@%p2 bra $L__E0_1;"),
        ("case_dropped", "\tsetp.eq.s32 %p2, %r0, 3;\n\t@%p2 bra $L__E0_1;\n", DROP),
        ("edge_value", "mov.b32 %r8, %r0;", "mov.b32 %r8, %r7;"),
        ("constant", "sub.s32 %r2, %r1, 0x80000000;", "sub.s32 %r2, %r1, 0x7fffffff;"),
        ("narrow_wrap_dropped", "\tand.b16 %rs1, %rs1, 255;\n", DROP),
        ("cast_mask", "and.b16 %rs4, %rs4, 255;", "and.b16 %rs4, %rs4, 127;"),
    ],
    "div": [
        ("zero_test_dropped", "\t@%p0 bra $L__FAIL_0;\n", DROP),
        ("zero_test_other_value", "setp.eq.u32 %p0, %r1, 0;", "setp.eq.u32 %p0, %r0, 0;"),
        ("zero_kind", "$L__FAIL_0:\n\tmov.u32 %r6, 2;", "$L__FAIL_0:\n\tmov.u32 %r6, 1;"),
        ("division_before_test", "\tsetp.eq.u32 %p0, %r1, 0;\n\t@%p0 bra $L__FAIL_0;\n\tdiv.u32 %r2, %r0, %r1;\n",
         "\tdiv.u32 %r2, %r0, %r1;\n\tsetp.eq.u32 %p0, %r1, 0;\n\t@%p0 bra $L__FAIL_0;\n"),
        ("quotient_operands", "div.u32 %r2, %r0, %r1;", "div.u32 %r2, %r1, %r0;"),
        ("quotient_for_remainder", "rem.u32 %r3, %r2, %r7;", "div.u32 %r3, %r2, %r7;"),
        ("divisor_constant", "mov.b32 %r7, 7;", "mov.b32 %r7, 9;"),
        ("divisor_zero", "mov.b16 %rs3, 3;", "mov.b16 %rs3, 0;"),
        ("division_signed", "div.u64 %rd3, %rd2, %rd2;", "div.s64 %rd3, %rd2, %rd2;"),
    ],
    "sw": [
        ("negative_case", "setp.eq.s32 %p0, %r0, -3;", "setp.eq.s32 %p0, %r0, 3;"),
        ("cases_swapped", "setp.eq.u16 %p1, %rs0, 255;", "setp.eq.u16 %p1, %rs0, 254;"),
        ("default_target", "\t@%p0 bra $L__E0_2;\n\tbra $L__BB3;\n", "\t@%p0 bra $L__E0_2;\n\tbra $L__BB2;\n"),
    ],
    "program:main$2eget": [
        ("func_bounds_dropped", "\t@%p0 bra $L__FAIL_0;\n", DROP),
        ("func_trap_site", "mov.u32 %r3, 0;\n\tmov.u32 %r2, 0;", "mov.u32 %r3, 0;\n\tmov.u32 %r2, 1;"),
        ("func_trap_kind", "mov.u32 %r3, 1;", "mov.u32 %r3, 2;"),
        ("func_trap_value", "st.param.u32 [__trap_k], %r3;", "st.param.u32 [__trap_k], %r2;"),
        ("func_trap_order", "(__trap_k, __trap_s);", "(__trap_s, __trap_k);"),
        ("func_trap_callee", "call runtime$2epanic$2etrap,", "call main$2eput,"),
        ("func_result_value", "st.param.s32 [main$2eget_ret_0], %r1;", "st.param.s32 [main$2eget_ret_0], %r0;"),
        ("func_result_width", "st.param.s32 [main$2eget_ret_0], %r1;", "st.param.s16 [main$2eget_ret_0], %r1;"),
        ("func_result_dropped", "\tst.param.s32 [main$2eget_ret_0], %r1;\n", DROP),
        ("func_space_of_other_pointer", "isspacep.local %p1, %rd3;", "isspacep.local %p1, %rd1;"),
        ("func_address_of_other_pointer", "cvta.to.global.u64 %rd4, %rd3;", "cvta.to.global.u64 %rd4, %rd0;"),
        ("func_parameter", "ld.param.u64 %rd1, [main$2eget_param_1];", "ld.param.u64 %rd1, [main$2eget_param_2];"),
        ("func_parameter_alignment", ".param .u64 main$2eget_param_1", ".param .align 4 .u64 main$2eget_param_1"),
    ],
    "program:main$2eboom": [
        ("func_panic_returns", "\tbra $L__FAIL_0;\n\texit;\n", "\tret;\n\texit;\n"),
    ],
    "program:main$2ehalf": [
        ("func_shift_kind", "mov.u32 %r2, 1;\n\tmov.u32 %r1, 1;", "mov.u32 %r2, 3;\n\tmov.u32 %r1, 1;"),
        ("func_case_value", "setp.eq.u64 %p2, %rd4, 7;", "setp.eq.u64 %p2, %rd4, 8;"),
        ("func_edge_value", "mov.b64 %rd5, %rd3;", "mov.b64 %rd5, %rd1;"),
    ],
    "program:main$2eflags": [
        ("func_bool_stored_negated", "selp.b16 %rs5, 1, 0, %p1;", "selp.b16 %rs5, 0, 1, %p1;"),
    ],
    "program:main$2esum": [
        ("func_loop_value", "mov.b32 %r0, %r7;", "mov.b32 %r0, %r1;"),
        ("func_loop_result", "st.param.s32 [main$2esum_ret_0], %r0;", "st.param.s32 [main$2esum_ret_0], %r2;"),
    ],
    "bits:main$2erotl_u16": [
        ("rotate_direction", "shf.l.wrap.b32 %r1, %r3, %r3, %r2;", "shf.r.wrap.b32 %r1, %r3, %r3, %r2;"),
        ("rotate_amount", "shf.l.wrap.b32 %r1, %r3, %r3, %r2;", "shf.l.wrap.b32 %r1, %r3, %r3, %r0;"),
        ("rotate_double", "mul.lo.u32 %r3, %r0, 65537;", "mul.lo.u32 %r3, %r0, 65536;"),
        ("rotate_halves", "shf.l.wrap.b32 %r1, %r3, %r3, %r2;", "shf.l.wrap.b32 %r1, %r0, %r3, %r2;"),
    ],
    "bits:main$2erotlk_u8": [
        ("rotate_constant", "mov.b16 %rs2, 5;", "mov.b16 %rs2, 3;"),
        ("rotate_dirty_byte", "\tand.b32 %r0, %r0, 255;\n", DROP),
    ],
    "bits:main$2erotl_u64": [
        ("rotate_mask", "and.b32 %r0, %r0, 63;", "and.b32 %r0, %r0, 31;"),
        ("rotate_width", "mov.u32 %r1, 64;", "mov.u32 %r1, 63;"),
        ("rotate_sides_swapped", "shl.b64 %rd3, %rd0, %r0;", "shl.b64 %rd3, %rd0, %r2;"),
        ("rotate_signed_right", "shr.b64 %rd4, %rd0, %r2;", "shr.s64 %rd4, %rd0, %r2;"),
    ],
    "bits:main$2ebswap_u16": [
        ("swap_selector_16", "prmt.b32 %r1, %r0, %r0, 1;", "prmt.b32 %r1, %r0, %r0, 16;"),
    ],
    "bits:main$2ebswap_u32": [
        ("swap_selector_32", "prmt.b32 %r1, %r0, %r0, 291;", "prmt.b32 %r1, %r0, %r0, 8961;"),
    ],
    "bits:main$2ebswap_u64": [
        ("swap_words_not_crossed", "mov.b64 {%r0, %r1}, %rd0;", "mov.b64 {%r1, %r0}, %rd0;"),
        ("swap_words_joined", "mov.b64 %rd1, {%r2, %r3};", "mov.b64 %rd1, {%r3, %r2};"),
        ("swap_word_used_twice", "prmt.b32 %r3, %r0, %r0, 291;", "prmt.b32 %r3, %r1, %r1, 291;"),
    ],
    "bits:main$2epopcount_s8": [
        ("count_sign_bits", "\tand.b32 %r0, %r0, 255;\n", DROP),
        ("count_zeros", "popc.b32 %r1, %r0;", "clz.b32 %r1, %r0;"),
    ],
    "bits:main$2eclz_u16": [
        ("count_offset", "sub.u32 %r1, %r1, 16;", "sub.u32 %r1, %r1, 24;"),
        ("count_offset_dropped", "\tsub.u32 %r1, %r1, 16;\n", DROP),
    ],
    "bits:main$2ectz_u8": [
        ("count_guard_bit", "or.b32 %r0, %r0, 256;", "or.b32 %r0, %r0, 512;"),
        ("count_guard_dropped", "\tor.b32 %r0, %r0, 256;\n", DROP),
        ("count_not_reversed", "\tbrev.b32 %r0, %r0;\n", DROP),
    ],
    "bits:main$2ereverse_bits_u16": [
        ("reverse_shift", "shr.u32 %r1, %r1, 16;", "shr.u32 %r1, %r1, 15;"),
        ("reverse_shift_dropped", "\tshr.u32 %r1, %r1, 16;\n", DROP),
    ],
    "reals:main$2emove_all": [
        ("slice_length_twice", "ld.param.u64 %rd9, [main$2emove_all_param_0+8];", "ld.param.u64 %rd9, [main$2emove_all_param_0];"),
        ("slice_wrong_parameter", "ld.param.u64 %rd11, [main$2emove_all_param_1+8];", "ld.param.u64 %rd11, [main$2emove_all_param_0+8];"),
        ("slice_slot_offset", "st.local.u64 [__s1+8], %rd11;", "st.local.u64 [__s1], %rd11;"),
        ("slice_slot_dropped", "\tst.local.u64 [__s1+8], %rd11;\n", DROP),
        ("slice_length_of_other", "ld.local.u64 %rd2, [__s0+8];", "ld.local.u64 %rd2, [__s1+8];"),
        ("slice_pointer_as_length", "ld.local.u64 %rd3, [__s1+8];", "ld.local.u64 %rd3, [__s1];"),
        ("slice_checks_swapped", "setp.ge.u64 %p4, %rd4, %rd3;", "setp.ge.u64 %p4, %rd4, %rd2;"),
        ("slice_arrays_swapped", "mad.lo.u64 %rd6, %rd4, 4, %rd1;", "mad.lo.u64 %rd6, %rd4, 4, %rd0;"),
    ],
    "reals:main$2eramp": [
        ("convert_sign", "cvt.rn.f32.s16 %f0, %rs0;", "cvt.rn.f32.u16 %f0, %rs0;"),
        ("convert_other", "cvt.rn.f32.u16 %f1, %rs1;", "cvt.rn.f32.u16 %f1, %rs0;"),
    ],
    "reals:main$2eclamp": [
        ("float_compare_equal", "setp.ge.f64 %p1, %fd0, %fd2;", "setp.gt.f64 %p1, %fd0, %fd2;"),
        ("float_compare_swapped", "setp.lt.f64 %p0, %fd0, %fd1;", "setp.lt.f64 %p0, %fd1, %fd0;"),
        ("float_compare_as_bits", "setp.lt.f64 %p0, %fd0, %fd1;", "setp.lt.b64 %p0, %fd0, %fd1;"),
        ("float_sign_bit", "xor.b64 %rd0, %rd0, 0x8000000000000000;", "xor.b64 %rd0, %rd0, 0x4000000000000000;"),
        ("float_sign_dropped", "\txor.b64 %rd0, %rd0, 0x8000000000000000;\n", DROP),
    ],
    "reals:main$2ehorner": [
        ("float_quotient_swapped", "div.rn.f32 %f7, %f3, %f0;", "div.rn.f32 %f7, %f0, %f3;"),
        ("float_difference_swapped", "sub.rn.f32 %f8, %f6, %f7;", "sub.rn.f32 %f8, %f7, %f6;"),
        ("float_sum_for_difference", "sub.rn.f32 %f8, %f6, %f7;", "add.rn.f32 %f8, %f6, %f7;"),
        ("float_reordered", "add.rn.f32 %f5, %f4, %f2;", "add.rn.f32 %f5, %f1, %f2;"),
    ],
    "reals:main$2emean": [
        ("float_constant", "div.rn.f64 %fd3, %fd0, 0d4004000000000000;", "div.rn.f64 %fd3, %fd0, 0d4004000000000001;"),
        ("float_loop_start", "mov.f64 %fd0, 0d0000000000000000;", "mov.f64 %fd0, 0d8000000000000000;"),
        ("float_loop_value", "mov.f64 %fd4, %fd2;", "mov.f64 %fd4, %fd1;"),
    ],
    "reals:runtime$2estate$2egrid_thread_count": [
        ("axis_other", "mov.u32 %r1, %ntid.y;", "mov.u32 %r1, %ntid.x;"),
        ("axis_index_for_count", "mov.u32 %r3, %nctaid.x;", "mov.u32 %r3, %ctaid.x;"),
    ],
    "quot:main$2estep": [
        ("signed_zero_check_dropped", "\t@%p0 bra $L__FAIL_0;\n", DROP),
        ("signed_overflow_check_dropped", "\t@%p1 bra $L__FAIL_1;\n", DROP),
        ("signed_overflow_limit", "setp.eq.s32 %p1, %r0, 0x80000000;", "setp.eq.s32 %p1, %r0, 0x80000001;"),
        ("signed_overflow_divisor", "setp.eq.s32 %p2, %r1, -1;", "setp.eq.s32 %p2, %r1, 1;"),
        ("signed_overflow_either", "and.pred %p1, %p1, %p2;", "or.pred %p1, %p1, %p2;"),
        ("signed_checks_swapped", "@%p0 bra $L__FAIL_0;", "@%p0 bra $L__FAIL_1;"),
        ("signed_as_unsigned", "div.s32 %r2, %r0, %r1;", "div.u32 %r2, %r0, %r1;"),
        ("signed_operands", "div.s32 %r2, %r0, %r1;", "div.s32 %r2, %r1, %r0;"),
        ("signed_rem_for_div", "rem.s32 %r3, %r0, %r7;", "div.s32 %r3, %r0, %r7;"),
        ("signed_constant", "mov.b32 %r7, 7;", "mov.b32 %r7, 8;"),
    ],
    "quot:main$2ehalf": [
        ("signed_shift_for_div", "div.s64 %rd1, %rd0, %rd2;", "shr.s64 %rd1, %rd0, 1;"),
    ],
    "quot:main$2enorm": [
        ("root_operand", "sqrt.rn.f32 %f8, %f7;", "sqrt.rn.f32 %f8, %f5;"),
        ("root_dropped", "\tsqrt.rn.f32 %f8, %f7;\n\tst.param.f32 [main$2enorm_ret_0], %f8;", "\tst.param.f32 [main$2enorm_ret_0], %f7;"),
    ],
    "quot:main$2epoly": [
        ("fused_operands", "fma.rn.f64 %fd3, %fd0, %fd1, %fd2;", "fma.rn.f64 %fd3, %fd0, %fd2, %fd1;"),
        ("fused_split", "\tfma.rn.f64 %fd3, %fd0, %fd1, %fd2;\n", "\tmul.rn.f64 %fd3, %fd0, %fd1;\n\tadd.rn.f64 %fd3, %fd3, %fd2;\n"),
        ("absolute_mask", "and.b64 %rd0, %rd0, 0x7fffffffffffffff;", "and.b64 %rd0, %rd0, 0x7ffffffffffffffe;"),
    ],
    "quot:main$2egrid": [
        ("round_down_for_up", "cvt.rpi.f64.f64 %fd2, %fd0;", "cvt.rmi.f64.f64 %fd2, %fd0;"),
        ("round_zero_for_down", "cvt.rmi.f32.f32 %f1, %f0;", "cvt.rzi.f32.f32 %f1, %f0;"),
        ("round_zero_for_near", "cvt.rni.f64.f64 %fd6, %fd0;", "cvt.rzi.f64.f64 %fd6, %fd0;"),
    ],
    "program": [
        ("func_result_alignment", ".align 1 .b8 main$2eodd_ret_0[1]) main$2eodd(.param .s32 main$2eodd_param_0, .param .align 1 .b8 main$2eodd_param_1[1])\n{",
         ".align 4 .b8 main$2eodd_ret_0[1]) main$2eodd(.param .s32 main$2eodd_param_0, .param .align 1 .b8 main$2eodd_param_1[1])\n{"),
    ],
    "statics": [
        ("static_first_byte", "__stave_static_0[8] = {0, 0, 128,", "__stave_static_0[8] = {7, 0, 128,"),
        ("static_bytes_dropped", "[8] = {0, 0, 128, 0, 0, 0, 0, 0};", "[8];"),
        ("static_bytes_shifted", "[8] = {0, 0, 128, 0, 0, 0, 0, 0};", "[8] = {0, 128, 0, 0, 0, 0, 0, 0};"),
        ("static_zero_with_bytes", "__stave_static_1[4];", "__stave_static_1[4] = {1};"),
        ("static_too_small", "__stave_static_1[4];", "__stave_static_1[1];"),
        ("static_alignment", ".align 8 .b8 __stave_static_0", ".align 4 .b8 __stave_static_0"),
        ("static_no_alignment", ".align 4 .b8 __stave_static_1", ".align 0 .b8 __stave_static_1"),
        ("static_in_constants", ".global .align 4 .b8 __stave_static_1", ".const .align 4 .b8 __stave_static_1"),
        ("static_undeclared", "\t.global .align 4 .b8 __stave_static_1[4];\n", DROP),
        ("static_declared_twice", "\t.global .align 4 .b8 __stave_static_1[4];\n",
         "\t.global .align 4 .b8 __stave_static_1[4];\n\t.global .align 4 .b8 __stave_static_1[4];\n"),
    ],
    "tables": [
        ("string_byte", "{97, 100, 100}", "{97, 100, 101}"),
        ("string_cut", "__stave_str_1[5] = {109, 105, 110, 117, 115}", "__stave_str_1[4] = {109, 105, 110, 117}"),
        ("string_undeclared", "\t.const .align 1 .b8 __stave_str_0[3] = {97, 100, 100};\n", DROP),
        ("string_other", "{generic(__stave_str_0), 3,", "{generic(__stave_str_1), 3,"),
        ("string_length", "generic(__stave_str_1), 5}", "generic(__stave_str_1), 6}"),
        ("address_offset", "{generic(__stave_static_0)+16}", "{generic(__stave_static_0)+8}"),
        ("address_target", "{generic(__stave_static_0)+16}", "{generic(__stave_static_2)+16}"),
        ("address_as_number", "{generic(__stave_static_0)+16}", "{16}"),
        ("static_words_narrow", ".u64 __stave_static_1[1]", ".u32 __stave_static_1[2]"),
        ("static_short_table", "{0, 1, 255, 0, 0, 0}", "{0, 1}"),
    ],
    "statics:runtime$2ecpu$2einit": [
        ("other_static", "cvta.global.u64 %rd0, __stave_static_0;", "cvta.global.u64 %rd0, __stave_static_1;"),
        ("static_space", "cvta.global.u64 %rd0, __stave_static_0;", "cvta.local.u64 %rd0, __stave_static_0;"),
        ("static_moved", "cvta.global.u64 %rd0, __stave_static_0;", "mov.b64 %rd0, __stave_static_0;"),
        ("static_value", "mov.b64 %rd1, 8388608;", "mov.b64 %rd1, 8388609;"),
        ("static_store_dropped", "\tst.global.u64 [%rd2], %rd1;\n", DROP),
    ],
    "statics:runtime$2ealloc$2ealloc_lock": [
        ("static_returned", "cvta.global.u64 %rd0, __stave_static_1;", "cvta.global.u64 %rd0, __stave_static_0;"),
    ],
    "aggregate": [
        ("parameter_too_small", "main$2eparams_param_0[16],", "main$2eparams_param_0[8],"),
        ("parameter_too_large", "main$2eparams_param_0[16],", "main$2eparams_param_0[32],"),
        ("parameter_alignment", ".align 16 .b8 main$2eparams_param_2", ".align 8 .b8 main$2eparams_param_2"),
        ("parameter_small_aggregate", ".align 4 .b8 main$2eparams_param_1[8]", ".align 8 .b8 main$2eparams_param_1[8]"),
        ("copy_past_end", "ld.param.u64 %rd2, [main$2eparams_param_0+8];", "ld.param.u64 %rd2, [main$2eparams_param_0+16];"),
        ("copy_skipped", "\tld.param.u32 %r2, [main$2eparams_param_1+4];\n\tst.local.u32 [__s1+4], %r2;\n", DROP),
        ("copy_out_of_slot", "st.local.u64 [__s2+8], %rd4;", "st.local.u64 [__s2+16], %rd4;"),
        ("copy_over_pointer", "\tst.global.u32 [%rd0], %r0;", "\tld.param.u64 %rd0, [main$2eparams_param_2];\n\tst.global.u32 [%rd0], %r0;"),
        ("copy_unaligned", "ld.param.u64 %rd4, [main$2eparams_param_2+8];", "ld.param.u64 %rd4, [main$2eparams_param_2+4];"),
        ("slot_too_small", ".local .align 8 .b8 __s0[16];", ".local .align 8 .b8 __s0[8];"),
        ("wrong_parameter", "ld.param.u32 %r0, [main$2eparams_param_4];", "ld.param.u32 %r0, [main$2eparams_param_1];"),
    ],
    "sat:main$2eless": [
        ("clamp_dropped", "\tselp.b16 %rs2, 0, %rs2, %p0;\n", DROP),
        ("clamp_to_one", "selp.b16 %rs2, 0, %rs2, %p0;", "selp.b16 %rs2, 1, %rs2, %p0;"),
        ("clamp_arms", "selp.b16 %rs2, 0, %rs2, %p0;", "selp.b16 %rs2, %rs2, 0, %p0;"),
        ("clamp_signed", "setp.lt.u16 %p0, %rs0, %rs1;", "setp.lt.s16 %p0, %rs0, %rs1;"),
        ("clamp_order", "setp.lt.u16 %p0, %rs0, %rs1;", "setp.lt.u16 %p0, %rs1, %rs0;"),
    ],
    "sat:main$2enear": [
        ("clamp_constant", "mov.b16 %rs2, 3;", "mov.b16 %rs2, 4;"),
    ],
    "sat:main$2epart": [
        ("whole_unsigned", "cvt.rzi.s32.f32 %r0, %f0;", "cvt.rzi.u32.f32 %r0, %f0;"),
        ("whole_nearest", "cvt.rzi.s32.f32 %r0, %f0;", "cvt.rni.s32.f32 %r0, %f0;"),
    ],
    "saxpy_cut": [
        ("product_operand", "mul.lo.u32 %r3, %r0, %r1;", "mul.lo.u32 %r3, %r0, %r2;"),
        ("arrays_swapped", "st.global.u32 [%rd5], %r4;", "st.global.u32 [%rd4], %r4;"),
    ],
}



def cases():
    d = os.path.join(HERE, "cases")
    for n in sorted(f[:-3] for f in os.listdir(d) if f.endswith(".ir")):
        yield n, os.path.join(d, n + ".ir"), os.path.join(d, n + ".ptx")


def text(path):
    with open(path, encoding="utf-8", newline="") as f:
        return f.read()


def span(ptx, func):
    if not func:
        return 0, len(ptx)
    at = 0
    while True:
        at = ptx.find(f" {func}(", at)
        if at < 0:
            return 0, 0
        line = ptx.index("\n", at)
        if ptx[line - 1] != ";":
            return at, ptx.index("\n}\n", at) + 3
        at = line


def plant(name, ptx, tmp, bad):
    out = []
    for key, faults in FAULTS.items():
        case, _, func = key.partition(":")
        if case != name:
            continue
        lo, hi = span(ptx, func)
        for fault, old, new in faults:
            n = ptx.count(old, lo, hi)
            if n != 1:
                bad.append(f"{key}/{fault}: found {n} times")
                continue
            path = os.path.join(tmp, f"{name}.{fault}.ptx")
            with open(path, "w", encoding="utf-8", newline="") as f:
                f.write(ptx[:lo] + ptx[lo:hi].replace(old, new) + ptx[hi:])
            out.append((fault, path))
    return out


def ask(tool, pairs):
    r = subprocess.run([tool] + [p for pair in pairs for p in pair], capture_output=True, text=True, timeout=300)
    said = {ptx: [] for _, ptx in pairs}
    for line in r.stdout.splitlines():
        for _, ptx in pairs:
            if line.startswith("accepted ") and line.endswith(": " + ptx):
                said[ptx].append("accepted")
            elif line.startswith("refused ") and f": {ptx}: " in line:
                said[ptx].append("refused")
            elif line.startswith(f"unread {ptx}: "):
                said[ptx].append(line)
    return {k: "no answer" if not v else v[0] if len(set(v)) == 1 else
            "refused" if set(v) == {"accepted", "refused"} and v.count("refused") == 1 else " ".join(v) for k, v in said.items()}


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    edits_only = "--edits" in sys.argv
    if len(args) < (0 if edits_only else 1):
        print("usage: planted.py [--edits] PTXLEAF [case]...", file=sys.stderr)
        return 2
    only = args[1:]
    bad = []
    sound = faults = 0
    seen = set()
    for name, ir, ptx in cases():
        seen.add(name)
        if only and name not in only:
            continue
        with tempfile.TemporaryDirectory() as tmp:
            made = plant(name, text(ptx), tmp, bad)
            if edits_only:
                faults += len(made)
                continue
            said = ask(args[0], [(ir, ptx)] + [(ir, p) for _, p in made])
            if said[ptx] == "accepted":
                sound += 1
            else:
                bad.append(f"{name}: {said[ptx]}")
            for fault, p in made:
                if said[p] == "refused":
                    faults += 1
                else:
                    bad.append(f"{name}/{fault}: {said[p]}")
    bad += [f"{n}: no such case" for n in [k.partition(":")[0] for k in FAULTS] + only if n not in seen]
    for line in bad:
        print(line)
    print(f"{sound} cases accepted, {faults} faults {'planted' if edits_only else 'refused'}, {len(bad)} wrong")
    return 0 if not bad and faults and (sound or edits_only) else 1


if __name__ == "__main__":
    sys.exit(main())
