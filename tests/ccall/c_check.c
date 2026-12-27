#include "librec.h"

#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int g_fails;

#define CHECK(cond, msg) do { \
    if (!(cond)) { \
        fprintf(stderr, "FAIL line %d: %s\n", __LINE__, (msg)); \
        g_fails++; \
    } \
} while (0)

static int approx(double a, double b) {
    return fabs(a - b) < 1e-6;
}

typedef void (*any_fn)(void);

#if defined(__x86_64__)
__attribute__((naked, noinline)) static uint64_t call_dirty_raw(
    any_fn fn __attribute__((unused)),
    uint64_t arg __attribute__((unused))
) {
    __asm__ volatile(
        "mov %rdi, %rax\n\t"
        "mov %rsi, %rdi\n\t"
        "jmp *%rax\n\t"
    );
}
#elif defined(__aarch64__) && defined(__APPLE__)
extern uint64_t call_dirty_raw(any_fn fn, uint64_t arg);
__asm__(
    ".text\n\t"
    ".private_extern _call_dirty_raw\n\t"
    ".globl _call_dirty_raw\n\t"
    ".p2align 2\n"
    "_call_dirty_raw:\n\t"
    "hint 34\n\t"
    "mov x16, x0\n\t"
    "mov x0, x1\n\t"
    "br x16\n"
);
#elif defined(__aarch64__)
extern uint64_t call_dirty_raw(any_fn fn, uint64_t arg);
__asm__(
    ".text\n\t"
    ".hidden call_dirty_raw\n\t"
    ".globl call_dirty_raw\n\t"
    ".type call_dirty_raw, %function\n\t"
    ".p2align 2\n"
    "call_dirty_raw:\n\t"
    "hint 34\n\t"
    "mov x16, x0\n\t"
    "mov x0, x1\n\t"
    "br x16\n\t"
    ".size call_dirty_raw, .-call_dirty_raw\n"
);
#endif

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "exit7") == 0) {
        rec_exit(7);
    }

    fflush(stdout);
    CHECK(write(STDOUT_FILENO, "rec:main_start\n", 15) == (ssize_t)15, "write main_start");

    CHECK(rec_ctor_ran() == 1, "ctor did not run before main");

    rec_reset();
    rec_unit();

    CHECK(rec_bool(true) == false, "rec_bool true");
    CHECK(rec_bool(false) == true, "rec_bool false");
    CHECK(rec_i8(-10) == -13, "rec_i8");
    CHECK(rec_u8(200) == 207, "rec_u8");
    CHECK(rec_i16(-1000) == -1100, "rec_i16");
    CHECK(rec_u16(50000) == 50200, "rec_u16");
    CHECK(rec_i32(-500000) == -501000, "rec_i32");
    CHECK(rec_u32(4000000000u) == 4000002000u, "rec_u32");
    CHECK(rec_i64(-10000000000LL) == -10001000000LL, "rec_i64");
    CHECK(rec_u64(90000000000ULL) == 90002000000ULL, "rec_u64");
    CHECK(rec_isize(-40) == -45, "rec_isize");
    CHECK(rec_usize(40) == 49, "rec_usize");
    CHECK(fabsf(rec_f32(1.5f) - 3.5f) < 1e-5f, "rec_f32");
    CHECK(approx(rec_f64(2.5), 7.25), "rec_f64");

    CHECK(rec_i8(INT8_MIN) == 125, "rec_i8 min");
    CHECK(rec_i8(INT8_MAX) == 124, "rec_i8 max");
    CHECK(rec_u8(0) == 7, "rec_u8 min");
    CHECK(rec_u8(UINT8_MAX) == 6, "rec_u8 max");
    CHECK(rec_i16(INT16_MIN) == 32668, "rec_i16 min");
    CHECK(rec_i16(INT16_MAX) == 32667, "rec_i16 max");
    CHECK(rec_u16(0) == 200, "rec_u16 min");
    CHECK(rec_u16(UINT16_MAX) == 199, "rec_u16 max");
    CHECK(rec_i32(INT32_MIN) == 2147482648, "rec_i32 min");
    CHECK(rec_i32(INT32_MAX) == 2147482647, "rec_i32 max");
    CHECK(rec_u32(0) == 2000u, "rec_u32 min");
    CHECK(rec_u32(UINT32_MAX) == 1999u, "rec_u32 max");
    CHECK(rec_i64(INT64_MIN) == 9223372036853775808LL, "rec_i64 min");
    CHECK(rec_i64(INT64_MAX) == 9223372036853775807LL, "rec_i64 max");
    CHECK(rec_u64(0) == 2000000ULL, "rec_u64 min");
    CHECK(rec_u64(UINT64_MAX) == 1999999ULL, "rec_u64 max");

    int64_t all = rec_all_scalars(true, -2, 5, -10, 20, -30, 40, -50, 60, -7, 8, 3.0f, 4.0);
    CHECK(all == 42, "rec_all_scalars");

    uint8_t src[4] = { 1, 2, 3, 4 };
    uint64_t want_acc = (((1u * 131u + 2u) * 131u + 3u) * 131u + 4u);
    CHECK(rec_ptr_const_u8(src, 4) == want_acc, "rec_ptr_const_u8");

    uint8_t dst[4] = { 0, 0, 0, 0 };
    CHECK(rec_ptr_mut_u8(dst, 4, 10) == 4, "rec_ptr_mut_u8");
    CHECK(dst[0] == 10 && dst[1] == 11 && dst[2] == 12 && dst[3] == 13, "rec_ptr_mut_u8 data");

    CHECK(rec_ptr_roundtrip(src) == src, "rec_ptr_roundtrip");
    CHECK(rec_ptr_roundtrip(NULL) == NULL, "rec_ptr_roundtrip null");

    RecStruct s = { 0, 0, 0, 0.0, 0 };
    rec_struct_write(&s, -7, 12, -300, 1.5, 1000);
    CHECK(s.id == -7 && s.tag == 12 && s.flags == -300 && approx(s.value, 1.5) && s.count == 1000, "rec_struct_write");
    CHECK(approx(rec_struct_read(&s), 706.5), "rec_struct_read");

    CHECK(rec_ai0() == 42, "rec_ai0");
    CHECK(rec_ai1(1) == 1, "rec_ai1");
    CHECK(rec_ai2(1, 2) == 5, "rec_ai2");
    CHECK(rec_ai3(1, 2, 3) == 14, "rec_ai3");
    CHECK(rec_ai4(1, 2, 3, 4) == 30, "rec_ai4");
    CHECK(rec_ai5(1, 2, 3, 4, 5) == 55, "rec_ai5");
    CHECK(rec_ai6(1, 2, 3, 4, 5, 6) == 91, "rec_ai6");
    CHECK(rec_ai7(1, 2, 3, 4, 5, 6, 7) == 140, "rec_ai7");
    CHECK(rec_ai8(1, 2, 3, 4, 5, 6, 7, 8) == 204, "rec_ai8");
    CHECK(rec_ai9(1, 2, 3, 4, 5, 6, 7, 8, 9) == 285, "rec_ai9");
    CHECK(rec_ai10(1, 2, 3, 4, 5, 6, 7, 8, 9, 10) == 385, "rec_ai10");
    CHECK(rec_ai11(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11) == 506, "rec_ai11");
    CHECK(rec_ai12(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12) == 650, "rec_ai12");

    CHECK(approx(rec_af0(), 1.25), "rec_af0");
    CHECK(approx(rec_af1(0.5), 0.5), "rec_af1");
    CHECK(approx(rec_af2(0.5, 1.0), 2.5), "rec_af2");
    CHECK(approx(rec_af3(0.5, 1.0, 1.5), 7.0), "rec_af3");
    CHECK(approx(rec_af4(0.5, 1.0, 1.5, 2.0), 15.0), "rec_af4");
    CHECK(approx(rec_af5(0.5, 1.0, 1.5, 2.0, 2.5), 27.5), "rec_af5");
    CHECK(approx(rec_af6(0.5, 1.0, 1.5, 2.0, 2.5, 3.0), 45.5), "rec_af6");
    CHECK(approx(rec_af7(0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5), 70.0), "rec_af7");
    CHECK(approx(rec_af8(0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0), 102.0), "rec_af8");
    CHECK(approx(rec_af9(0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5), 142.5), "rec_af9");
    CHECK(approx(rec_af10(0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0), 192.5), "rec_af10");
    CHECK(approx(rec_af11(0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5), 253.0), "rec_af11");
    CHECK(approx(rec_af12(0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5, 6.0), 325.0), "rec_af12");

    CHECK(fabsf(rec_f32_12(0.25f, 0.5f, 0.75f, 1.0f, 1.25f, 1.5f, 1.75f, 2.0f, 2.25f, 2.5f, 2.75f, 3.0f) - 162.5f) < 1e-4f, "rec_f32_12");

    CHECK(approx(rec_mix(1, 0.5, 2, 1.0f, 3, 1.5, 4, 2.0, 5, 2.5, 6, 3.0, 7, 3.5, 8, 4.0, 9, 4.5), 427.5), "rec_mix");
    CHECK(rec_mix_narrow(true, -1, 1.0f, 2, 2.0, -3, 4, -5, 6, 3.0f, -7, 8, 4.0) == 51, "rec_mix_narrow");

    CHECK(rec_var_int(0) == 0, "rec_var_int 0");
    CHECK(rec_var_int(3, (int64_t)10, (int64_t)-2, (int64_t)5) == 21, "rec_var_int 3");
    CHECK(rec_var_int(8, (int64_t)1, (int64_t)2, (int64_t)3, (int64_t)4, (int64_t)5, (int64_t)6, (int64_t)7, (int64_t)8) == 204, "rec_var_int 8");

    CHECK(approx(rec_var_flt(0), 0.0), "rec_var_flt 0");
    CHECK(approx(rec_var_flt(1, 2.5), 2.5), "rec_var_flt 1");
    CHECK(approx(rec_var_flt(5, 1.0, 2.0, 3.0, 4.0, 5.0), 55.0), "rec_var_flt 5");
    CHECK(approx(rec_var_flt(10, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0), 192.5), "rec_var_flt 10");

    CHECK(approx(rec_var_mix((const uint8_t *)"mix", 3, 2, (int64_t)10, (int64_t)20, (int64_t)30, 1.5, 2.5, (const uint8_t *)"hello"), 151.5), "rec_var_mix");
    CHECK(approx(rec_var_mix(
        (const uint8_t *)"spill", 9, 10,
        (int64_t)1, (int64_t)2, (int64_t)3, (int64_t)4, (int64_t)5,
        (int64_t)6, (int64_t)7, (int64_t)8, (int64_t)9,
        0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0,
        (const uint8_t *)"ok"
    ), 479.5), "rec_var_mix spill");
    CHECK(approx(rec_var_types((const uint8_t *)"iulUzZds", (int32_t)-5, (uint32_t)10, (int64_t)-20, (uint64_t)30, (intptr_t)-4, (uintptr_t)9, 1.5, (const uint8_t *)"abcd"), 25.5), "rec_var_types");

#if defined(__x86_64__) || defined(__aarch64__)
    CHECK(call_dirty_raw((any_fn)rec_dirty_bool, 0u) == (REC_DIRTY_PATTERN & ~0xffULL), "dirty_bool false upper bits");
    CHECK(call_dirty_raw((any_fn)rec_dirty_bool, 1u) == ((REC_DIRTY_PATTERN & ~0xffULL) | 1ULL), "dirty_bool true upper bits");
    CHECK(call_dirty_raw((any_fn)rec_dirty_i8, (uint64_t)(int64_t)(int8_t)-42) == ((REC_DIRTY_PATTERN & ~0xffULL) | (uint64_t)(uint8_t)(int8_t)-42), "dirty_i8 upper bits");
    CHECK(call_dirty_raw((any_fn)rec_dirty_u8, 200u) == ((REC_DIRTY_PATTERN & ~0xffULL) | 200ULL), "dirty_u8 upper bits");
    CHECK(call_dirty_raw((any_fn)rec_dirty_i16, (uint64_t)(int64_t)(int16_t)-1234) == ((REC_DIRTY_PATTERN & ~0xffffULL) | (uint64_t)(uint16_t)(int16_t)-1234), "dirty_i16 upper bits");
    CHECK(call_dirty_raw((any_fn)rec_dirty_u16, 50000u) == ((REC_DIRTY_PATTERN & ~0xffffULL) | 50000ULL), "dirty_u16 upper bits");
    CHECK(call_dirty_raw((any_fn)rec_dirty_i32, (uint64_t)(int64_t)(int32_t)-100000) == ((REC_DIRTY_PATTERN & ~0xffffffffULL) | (uint64_t)(uint32_t)(int32_t)-100000), "dirty_i32 upper bits");
    CHECK(call_dirty_raw((any_fn)rec_dirty_u32, 0xf0000005u) == ((REC_DIRTY_PATTERN & ~0xffffffffULL) | 0xf0000005ULL), "dirty_u32 upper bits");
#endif

    CHECK(rec_dirty_bool(false) == false, "typed dirty_bool false");
    CHECK(rec_dirty_bool(true) == true, "typed dirty_bool true");
    CHECK((int64_t)rec_dirty_i8(-42) == -42, "typed dirty_i8");
    CHECK((uint64_t)rec_dirty_u8(200) == 200ULL, "typed dirty_u8");
    CHECK((int64_t)rec_dirty_i16(-1234) == -1234, "typed dirty_i16");
    CHECK((uint64_t)rec_dirty_u16(50000) == 50000ULL, "typed dirty_u16");
    CHECK((int64_t)rec_dirty_i32(-100000) == -100000, "typed dirty_i32");
    CHECK((uint64_t)rec_dirty_u32(0xf0000005u) == 0xf0000005ULL, "typed dirty_u32");

    CHECK(rec_align_bad() == 0, "stack alignment violation recorded");
#if defined(__x86_64__) || defined(__aarch64__)
    CHECK(rec_count() == 93, "unexpected call count");
#else
    CHECK(rec_count() == 85, "unexpected call count");
#endif

    rec_dump();
    fflush(stdout);
    CHECK(write(STDOUT_FILENO, "rec:main_end\n", 13) == (ssize_t)13, "write main_end");

    if (g_fails != 0) {
        fprintf(stderr, "c_check: %d failure(s)\n", g_fails);
        return 1;
    }
    return 0;
}
