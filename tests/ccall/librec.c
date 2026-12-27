#include "librec.h"

#include <errno.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

#define REC_LOG_CAP 65536u

static char g_log[REC_LOG_CAP];
static size_t g_log_len;
static uint32_t g_calls;
static uint32_t g_align_bad;
static int32_t g_ctor_ran;
static int32_t g_log_trunc;

static void write_all(int fd, const char *buf, size_t len) {
    size_t off = 0;
    while (off < len) {
        ssize_t n = write(fd, buf + off, len - off);
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            return;
        }
        if (n == 0) {
            return;
        }
        off += (size_t)n;
    }
}

__attribute__((constructor)) static void rec_ctor(void) {
    g_ctor_ran = 1;
    write_all(STDOUT_FILENO, "rec:ctor\n", 9);
}

__attribute__((destructor)) static void rec_dtor(void) {
    fflush(stdout);
    write_all(STDOUT_FILENO, "rec:dtor\n", 9);
}

#if defined(__x86_64__)
__attribute__((naked, noinline)) static int rec_sp_aligned(void) {
    __asm__ volatile(
        "mov %rsp, %rax\n\t"
        "and $15, %eax\n\t"
        "cmp $8, %eax\n\t"
        "sete %al\n\t"
        "movzbl %al, %eax\n\t"
        "ret\n\t"
    );
}
#elif defined(__aarch64__) && defined(__APPLE__)
extern int rec_sp_aligned(void);
__asm__(
    ".text\n\t"
    ".private_extern _rec_sp_aligned\n\t"
    ".globl _rec_sp_aligned\n\t"
    ".p2align 2\n"
    "_rec_sp_aligned:\n\t"
    "hint 34\n\t"
    "mov x0, sp\n\t"
    "and x0, x0, 15\n\t"
    "cmp x0, 0\n\t"
    "cset w0, eq\n\t"
    "ret\n"
);
#elif defined(__aarch64__)
extern int rec_sp_aligned(void);
__asm__(
    ".text\n\t"
    ".hidden rec_sp_aligned\n\t"
    ".globl rec_sp_aligned\n\t"
    ".type rec_sp_aligned, %function\n\t"
    ".p2align 2\n"
    "rec_sp_aligned:\n\t"
    "hint 34\n\t"
    "mov x0, sp\n\t"
    "and x0, x0, 15\n\t"
    "cmp x0, 0\n\t"
    "cset w0, eq\n\t"
    "ret\n\t"
    ".size rec_sp_aligned, .-rec_sp_aligned\n"
);
#else
__attribute__((noinline)) static int rec_sp_aligned(void) {
    uintptr_t local = 0;
    return (((uintptr_t)&local) & 15u) == 0u;
}
#endif

static void rec_log_fmt(const char *fmt, ...) __attribute__((format(printf, 1, 2)));

static void rec_log_fmt(const char *fmt, ...) {
    if (g_log_len >= REC_LOG_CAP - 1u) {
        g_log_trunc = 1;
        return;
    }
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(g_log + g_log_len, REC_LOG_CAP - g_log_len, fmt, ap);
    va_end(ap);
    if (n < 0) {
        return;
    }
    size_t un = (size_t)n;
    if (un >= REC_LOG_CAP - g_log_len) {
        g_log_len = REC_LOG_CAP - 1u;
        g_log[g_log_len] = '\0';
        g_log_trunc = 1;
        return;
    }
    g_log_len += un;
}

static void rec_note_call(void) {
    g_calls++;
    if (!rec_sp_aligned()) {
        g_align_bad++;
    }
}

void rec_reset(void) {
    g_log[0] = '\0';
    g_log_len = 0;
    g_calls = 0;
    g_align_bad = 0;
    g_log_trunc = 0;
}

uint32_t rec_count(void) {
    return g_calls;
}

uint32_t rec_align_bad(void) {
    return g_align_bad;
}

int32_t rec_ctor_ran(void) {
    return g_ctor_ran;
}

uint64_t rec_last_hash(void) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < g_log_len; i++) {
        h ^= (uint64_t)(uint8_t)g_log[i];
        h *= 1099511628211ULL;
    }
    return h;
}

void rec_dump(void) {
    fflush(stdout);
    char hdr[160];
    int hn = snprintf(
        hdr,
        sizeof(hdr),
        "rec:summary calls=%u align_bad=%u ctor=%d trunc=%d hash=0x%016" PRIx64 "\n",
        g_calls,
        g_align_bad,
        g_ctor_ran,
        g_log_trunc,
        rec_last_hash()
    );
    if (hn > 0) {
        size_t len = (size_t)hn < sizeof(hdr) ? (size_t)hn : sizeof(hdr) - 1u;
        write_all(STDOUT_FILENO, hdr, len);
    }
    write_all(STDOUT_FILENO, g_log, g_log_len);
}

void rec_unit(void) {
    rec_note_call();
    rec_log_fmt("unit\n");
}

_Noreturn void rec_exit(int32_t code) {
    _exit((int)code);
}

bool rec_bool(bool a) {
    rec_note_call();
    rec_log_fmt("bool %d\n", a ? 1 : 0);
    return !a;
}

int8_t rec_i8(int8_t a) {
    rec_note_call();
    rec_log_fmt("i8 %d\n", (int)a);
    return (int8_t)((uint8_t)a - 3u);
}

uint8_t rec_u8(uint8_t a) {
    rec_note_call();
    rec_log_fmt("u8 %u\n", (unsigned)a);
    return (uint8_t)(a + 7u);
}

int16_t rec_i16(int16_t a) {
    rec_note_call();
    rec_log_fmt("i16 %d\n", (int)a);
    return (int16_t)((uint16_t)a - 100u);
}

uint16_t rec_u16(uint16_t a) {
    rec_note_call();
    rec_log_fmt("u16 %u\n", (unsigned)a);
    return (uint16_t)(a + 200u);
}

int32_t rec_i32(int32_t a) {
    rec_note_call();
    rec_log_fmt("i32 %" PRId32 "\n", a);
    return (int32_t)((uint32_t)a - 1000u);
}

uint32_t rec_u32(uint32_t a) {
    rec_note_call();
    rec_log_fmt("u32 %" PRIu32 "\n", a);
    return a + 2000u;
}

int64_t rec_i64(int64_t a) {
    rec_note_call();
    rec_log_fmt("i64 %" PRId64 "\n", a);
    return (int64_t)((uint64_t)a - 1000000ULL);
}

uint64_t rec_u64(uint64_t a) {
    rec_note_call();
    rec_log_fmt("u64 %" PRIu64 "\n", a);
    return a + 2000000ULL;
}

intptr_t rec_isize(intptr_t a) {
    rec_note_call();
    rec_log_fmt("isize %" PRIdPTR "\n", a);
    return (intptr_t)((uintptr_t)a - 5u);
}

uintptr_t rec_usize(uintptr_t a) {
    rec_note_call();
    rec_log_fmt("usize %" PRIuPTR "\n", a);
    return a + 9u;
}

float rec_f32(float a) {
    rec_note_call();
    rec_log_fmt("f32 %.3f\n", (double)a);
    return a * 2.0f + 0.5f;
}

double rec_f64(double a) {
    rec_note_call();
    rec_log_fmt("f64 %.6f\n", a);
    return a * 3.0 - 0.25;
}

int64_t rec_all_scalars(
    bool b,
    int8_t a8,
    uint8_t u8v,
    int16_t a16,
    uint16_t u16v,
    int32_t a32,
    uint32_t u32v,
    int64_t a64,
    uint64_t u64v,
    intptr_t isz,
    uintptr_t usz,
    float f32v,
    double f64v
) {
    rec_note_call();
    rec_log_fmt(
        "all_scalars %d %d %u %d %u %" PRId32 " %" PRIu32 " %" PRId64 " %" PRIu64 " %" PRIdPTR " %" PRIuPTR " %.2f %.2f\n",
        b ? 1 : 0, (int)a8, (unsigned)u8v, (int)a16, (unsigned)u16v,
        a32, u32v, a64, u64v, isz, usz, (double)f32v, f64v
    );
    return (int64_t)(b ? 1 : 0)
        + (int64_t)a8 + (int64_t)u8v
        + (int64_t)a16 + (int64_t)u16v
        + (int64_t)a32 + (int64_t)u32v
        + a64 + (int64_t)u64v
        + (int64_t)isz + (int64_t)usz
        + (int64_t)f32v + (int64_t)f64v;
}

uint64_t rec_ptr_const_u8(const uint8_t *p, size_t n) {
    rec_note_call();
    uint64_t acc = 0;
    for (size_t i = 0; i < n; i++) {
        acc = acc * 131u + (uint64_t)p[i];
    }
    rec_log_fmt("ptr_const_u8 n=%zu acc=%" PRIu64 "\n", n, acc);
    return acc;
}

size_t rec_ptr_mut_u8(uint8_t *p, size_t n, uint8_t fill) {
    rec_note_call();
    for (size_t i = 0; i < n; i++) {
        p[i] = (uint8_t)(fill + (uint8_t)i);
    }
    rec_log_fmt("ptr_mut_u8 n=%zu fill=%u\n", n, (unsigned)fill);
    return n;
}

double rec_struct_read(const RecStruct *s) {
    rec_note_call();
    rec_log_fmt(
        "struct_read id=%" PRId32 " tag=%u flags=%d value=%.3f count=%" PRIu64 "\n",
        s->id, (unsigned)s->tag, (int)s->flags, s->value, s->count
    );
    return s->value + (double)s->id + (double)s->tag + (double)s->flags + (double)s->count;
}

void rec_struct_write(
    RecStruct *s,
    int32_t id,
    uint8_t tag,
    int16_t flags,
    double value,
    uint64_t count
) {
    rec_note_call();
    s->id = id;
    s->tag = tag;
    s->flags = flags;
    s->value = value;
    s->count = count;
    rec_log_fmt(
        "struct_write id=%" PRId32 " tag=%u flags=%d value=%.3f count=%" PRIu64 "\n",
        id, (unsigned)tag, (int)flags, value, count
    );
}

const uint8_t *rec_ptr_roundtrip(const uint8_t *p) {
    rec_note_call();
    rec_log_fmt("ptr_roundtrip nonnull=%d\n", p != NULL ? 1 : 0);
    return p;
}

static int64_t rec_sum_ints(int n, const int64_t *vals) {
    int64_t sum = 0;
    rec_log_fmt("ai%d", n);
    for (int i = 0; i < n; i++) {
        sum += (int64_t)(i + 1) * vals[i];
        rec_log_fmt(" %" PRId64, vals[i]);
    }
    rec_log_fmt("\n");
    return sum;
}

int64_t rec_ai0(void) {
    rec_note_call();
    rec_log_fmt("ai0\n");
    return 42;
}

int64_t rec_ai1(int64_t a0) {
    rec_note_call();
    int64_t v[1] = { a0 };
    return rec_sum_ints(1, v);
}

int64_t rec_ai2(int64_t a0, int64_t a1) {
    rec_note_call();
    int64_t v[2] = { a0, a1 };
    return rec_sum_ints(2, v);
}

int64_t rec_ai3(int64_t a0, int64_t a1, int64_t a2) {
    rec_note_call();
    int64_t v[3] = { a0, a1, a2 };
    return rec_sum_ints(3, v);
}

int64_t rec_ai4(int64_t a0, int64_t a1, int64_t a2, int64_t a3) {
    rec_note_call();
    int64_t v[4] = { a0, a1, a2, a3 };
    return rec_sum_ints(4, v);
}

int64_t rec_ai5(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4) {
    rec_note_call();
    int64_t v[5] = { a0, a1, a2, a3, a4 };
    return rec_sum_ints(5, v);
}

int64_t rec_ai6(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5) {
    rec_note_call();
    int64_t v[6] = { a0, a1, a2, a3, a4, a5 };
    return rec_sum_ints(6, v);
}

int64_t rec_ai7(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6) {
    rec_note_call();
    int64_t v[7] = { a0, a1, a2, a3, a4, a5, a6 };
    return rec_sum_ints(7, v);
}

int64_t rec_ai8(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7) {
    rec_note_call();
    int64_t v[8] = { a0, a1, a2, a3, a4, a5, a6, a7 };
    return rec_sum_ints(8, v);
}

int64_t rec_ai9(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7, int64_t a8) {
    rec_note_call();
    int64_t v[9] = { a0, a1, a2, a3, a4, a5, a6, a7, a8 };
    return rec_sum_ints(9, v);
}

int64_t rec_ai10(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7, int64_t a8, int64_t a9) {
    rec_note_call();
    int64_t v[10] = { a0, a1, a2, a3, a4, a5, a6, a7, a8, a9 };
    return rec_sum_ints(10, v);
}

int64_t rec_ai11(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7, int64_t a8, int64_t a9, int64_t a10) {
    rec_note_call();
    int64_t v[11] = { a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10 };
    return rec_sum_ints(11, v);
}

int64_t rec_ai12(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7, int64_t a8, int64_t a9, int64_t a10, int64_t a11) {
    rec_note_call();
    int64_t v[12] = { a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11 };
    return rec_sum_ints(12, v);
}

static double rec_sum_flts(int n, const double *vals) {
    double sum = 0.0;
    rec_log_fmt("af%d", n);
    for (int i = 0; i < n; i++) {
        sum += (double)(i + 1) * vals[i];
        rec_log_fmt(" %.2f", vals[i]);
    }
    rec_log_fmt("\n");
    return sum;
}

double rec_af0(void) {
    rec_note_call();
    rec_log_fmt("af0\n");
    return 1.25;
}

double rec_af1(double a0) {
    rec_note_call();
    double v[1] = { a0 };
    return rec_sum_flts(1, v);
}

double rec_af2(double a0, double a1) {
    rec_note_call();
    double v[2] = { a0, a1 };
    return rec_sum_flts(2, v);
}

double rec_af3(double a0, double a1, double a2) {
    rec_note_call();
    double v[3] = { a0, a1, a2 };
    return rec_sum_flts(3, v);
}

double rec_af4(double a0, double a1, double a2, double a3) {
    rec_note_call();
    double v[4] = { a0, a1, a2, a3 };
    return rec_sum_flts(4, v);
}

double rec_af5(double a0, double a1, double a2, double a3, double a4) {
    rec_note_call();
    double v[5] = { a0, a1, a2, a3, a4 };
    return rec_sum_flts(5, v);
}

double rec_af6(double a0, double a1, double a2, double a3, double a4, double a5) {
    rec_note_call();
    double v[6] = { a0, a1, a2, a3, a4, a5 };
    return rec_sum_flts(6, v);
}

double rec_af7(double a0, double a1, double a2, double a3, double a4, double a5, double a6) {
    rec_note_call();
    double v[7] = { a0, a1, a2, a3, a4, a5, a6 };
    return rec_sum_flts(7, v);
}

double rec_af8(double a0, double a1, double a2, double a3, double a4, double a5, double a6, double a7) {
    rec_note_call();
    double v[8] = { a0, a1, a2, a3, a4, a5, a6, a7 };
    return rec_sum_flts(8, v);
}

double rec_af9(double a0, double a1, double a2, double a3, double a4, double a5, double a6, double a7, double a8) {
    rec_note_call();
    double v[9] = { a0, a1, a2, a3, a4, a5, a6, a7, a8 };
    return rec_sum_flts(9, v);
}

double rec_af10(double a0, double a1, double a2, double a3, double a4, double a5, double a6, double a7, double a8, double a9) {
    rec_note_call();
    double v[10] = { a0, a1, a2, a3, a4, a5, a6, a7, a8, a9 };
    return rec_sum_flts(10, v);
}

double rec_af11(double a0, double a1, double a2, double a3, double a4, double a5, double a6, double a7, double a8, double a9, double a10) {
    rec_note_call();
    double v[11] = { a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10 };
    return rec_sum_flts(11, v);
}

double rec_af12(double a0, double a1, double a2, double a3, double a4, double a5, double a6, double a7, double a8, double a9, double a10, double a11) {
    rec_note_call();
    double v[12] = { a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11 };
    return rec_sum_flts(12, v);
}

float rec_f32_12(
    float a0, float a1, float a2, float a3, float a4, float a5,
    float a6, float a7, float a8, float a9, float a10, float a11
) {
    rec_note_call();
    float v[12] = { a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11 };
    float sum = 0.0f;
    rec_log_fmt("f32_12");
    for (int i = 0; i < 12; i++) {
        sum += (float)(i + 1) * v[i];
        rec_log_fmt(" %.2f", (double)v[i]);
    }
    rec_log_fmt("\n");
    return sum;
}

double rec_mix(
    int64_t i0, double f0, int32_t i1, float f1, int64_t i2, double f2,
    int64_t i3, double f3, int64_t i4, double f4, int64_t i5, double f5,
    int64_t i6, double f6, int64_t i7, double f7, int64_t i8, double f8
) {
    rec_note_call();
    double isum = (double)(
        i0 * 1 + (int64_t)i1 * 2 + i2 * 3 + i3 * 4 + i4 * 5
        + i5 * 6 + i6 * 7 + i7 * 8 + i8 * 9
    );
    double fsum = f0 * 1.0 + (double)f1 * 2.0 + f2 * 3.0 + f3 * 4.0 + f4 * 5.0
        + f5 * 6.0 + f6 * 7.0 + f7 * 8.0 + f8 * 9.0;
    rec_log_fmt(
        "mix %" PRId64 " %.2f %" PRId32 " %.2f %" PRId64 " %.2f %" PRId64 " %.2f %" PRId64 " %.2f %" PRId64 " %.2f %" PRId64 " %.2f %" PRId64 " %.2f %" PRId64 " %.2f\n",
        i0, f0, i1, (double)f1, i2, f2, i3, f3, i4, f4, i5, f5, i6, f6, i7, f7, i8, f8
    );
    return isum + fsum;
}

int64_t rec_mix_narrow(
    bool b, int8_t i8v, float f0, uint16_t u16v, double f1, int16_t i16v,
    uint8_t u8v, int32_t i32v, uint32_t u32v, float f2, intptr_t isz,
    uintptr_t usz, double f3
) {
    rec_note_call();
    rec_log_fmt(
        "mix_narrow %d %d %.2f %u %.2f %d %u %" PRId32 " %" PRIu32 " %.2f %" PRIdPTR " %" PRIuPTR " %.2f\n",
        b ? 1 : 0, (int)i8v, (double)f0, (unsigned)u16v, f1, (int)i16v,
        (unsigned)u8v, i32v, u32v, (double)f2, isz, usz, f3
    );
    return (int64_t)(b ? 1 : 0)
        + (int64_t)i8v * 2
        + (int64_t)u16v * 3
        + (int64_t)i16v * 4
        + (int64_t)u8v * 5
        + (int64_t)i32v * 6
        + (int64_t)u32v * 7
        + (int64_t)isz * 8
        + (int64_t)usz * 9
        + (int64_t)(f0 + f1 + f2 + f3);
}

int64_t rec_var_int(int32_t count, ...) {
    rec_note_call();
    va_list ap;
    va_start(ap, count);
    int64_t sum = 0;
    rec_log_fmt("var_int n=%" PRId32, count);
    for (int32_t i = 0; i < count; i++) {
        int64_t v = va_arg(ap, int64_t);
        sum += (int64_t)(i + 1) * v;
        rec_log_fmt(" %" PRId64, v);
    }
    va_end(ap);
    rec_log_fmt("\n");
    return sum;
}

double rec_var_flt(int32_t count, ...) {
    rec_note_call();
    va_list ap;
    va_start(ap, count);
    double sum = 0.0;
    rec_log_fmt("var_flt n=%" PRId32, count);
    for (int32_t i = 0; i < count; i++) {
        double v = va_arg(ap, double);
        sum += (double)(i + 1) * v;
        rec_log_fmt(" %.2f", v);
    }
    va_end(ap);
    rec_log_fmt("\n");
    return sum;
}

double rec_var_mix(const uint8_t *tag, int32_t ni, int32_t nf, ...) {
    rec_note_call();
    va_list ap;
    va_start(ap, nf);
    double sum = 0.0;
    rec_log_fmt("var_mix tag=%s ni=%" PRId32 " nf=%" PRId32, (const char *)tag, ni, nf);
    for (int32_t i = 0; i < ni; i++) {
        int64_t v = va_arg(ap, int64_t);
        sum += (double)((int64_t)(i + 1) * v);
        rec_log_fmt(" i%" PRId64, v);
    }
    for (int32_t i = 0; i < nf; i++) {
        double v = va_arg(ap, double);
        sum += (double)(i + 1) * v;
        rec_log_fmt(" f%.2f", v);
    }
    const uint8_t *s = va_arg(ap, const uint8_t *);
    size_t slen = s ? strlen((const char *)s) : 0u;
    sum += (double)slen;
    rec_log_fmt(" s=%s\n", s ? (const char *)s : "<null>");
    va_end(ap);
    return sum;
}

double rec_var_types(const uint8_t *spec, ...) {
    rec_note_call();
    va_list ap;
    va_start(ap, spec);
    double sum = 0.0;
    rec_log_fmt("var_types %s", (const char *)spec);
    for (const char *p = (const char *)spec; *p != '\0'; p++) {
        switch (*p) {
        case 'i': {
            int32_t v = va_arg(ap, int32_t);
            sum += (double)v;
            rec_log_fmt(" i=%" PRId32, v);
            break;
        }
        case 'u': {
            uint32_t v = va_arg(ap, uint32_t);
            sum += (double)v;
            rec_log_fmt(" u=%" PRIu32, v);
            break;
        }
        case 'l': {
            int64_t v = va_arg(ap, int64_t);
            sum += (double)v;
            rec_log_fmt(" l=%" PRId64, v);
            break;
        }
        case 'U': {
            uint64_t v = va_arg(ap, uint64_t);
            sum += (double)v;
            rec_log_fmt(" U=%" PRIu64, v);
            break;
        }
        case 'z': {
            intptr_t v = va_arg(ap, intptr_t);
            sum += (double)v;
            rec_log_fmt(" z=%" PRIdPTR, v);
            break;
        }
        case 'Z': {
            uintptr_t v = va_arg(ap, uintptr_t);
            sum += (double)v;
            rec_log_fmt(" Z=%" PRIuPTR, v);
            break;
        }
        case 'd': {
            double v = va_arg(ap, double);
            sum += v;
            rec_log_fmt(" d=%.2f", v);
            break;
        }
        case 's': {
            const uint8_t *v = va_arg(ap, const uint8_t *);
            size_t len = v ? strlen((const char *)v) : 0u;
            sum += (double)len;
            rec_log_fmt(" s=%s", v ? (const char *)v : "<null>");
            break;
        }
        default:
            break;
        }
    }
    va_end(ap);
    rec_log_fmt("\n");
    return sum;
}

__attribute__((visibility("hidden"), noinline, used))
uint64_t rec_impl_dirty_bool(bool x) {
    rec_note_call();
    rec_log_fmt("dirty_bool %d\n", x ? 1 : 0);
    return (REC_DIRTY_PATTERN & ~0xffULL) | (x ? 1ULL : 0ULL);
}

__attribute__((visibility("hidden"), noinline, used))
uint64_t rec_impl_dirty_i8(int8_t x) {
    rec_note_call();
    rec_log_fmt("dirty_i8 %d\n", (int)x);
    return (REC_DIRTY_PATTERN & ~0xffULL) | (uint64_t)(uint8_t)x;
}

__attribute__((visibility("hidden"), noinline, used))
uint64_t rec_impl_dirty_u8(uint8_t x) {
    rec_note_call();
    rec_log_fmt("dirty_u8 %u\n", (unsigned)x);
    return (REC_DIRTY_PATTERN & ~0xffULL) | (uint64_t)x;
}

__attribute__((visibility("hidden"), noinline, used))
uint64_t rec_impl_dirty_i16(int16_t x) {
    rec_note_call();
    rec_log_fmt("dirty_i16 %d\n", (int)x);
    return (REC_DIRTY_PATTERN & ~0xffffULL) | (uint64_t)(uint16_t)x;
}

__attribute__((visibility("hidden"), noinline, used))
uint64_t rec_impl_dirty_u16(uint16_t x) {
    rec_note_call();
    rec_log_fmt("dirty_u16 %u\n", (unsigned)x);
    return (REC_DIRTY_PATTERN & ~0xffffULL) | (uint64_t)x;
}

__attribute__((visibility("hidden"), noinline, used))
uint64_t rec_impl_dirty_i32(int32_t x) {
    rec_note_call();
    rec_log_fmt("dirty_i32 %" PRId32 "\n", x);
    return (REC_DIRTY_PATTERN & ~0xffffffffULL) | (uint64_t)(uint32_t)x;
}

__attribute__((visibility("hidden"), noinline, used))
uint64_t rec_impl_dirty_u32(uint32_t x) {
    rec_note_call();
    rec_log_fmt("dirty_u32 %" PRIu32 "\n", x);
    return (REC_DIRTY_PATTERN & ~0xffffffffULL) | (uint64_t)x;
}

#if defined(__x86_64__)
#define REC_DIRTY_WRAP(name, ctype, impl) \
    __attribute__((naked, noinline)) ctype name(ctype x __attribute__((unused))) { \
        __asm__ volatile( \
            "sub $8, %rsp\n\t" \
            "call " #impl "\n\t" \
            "add $8, %rsp\n\t" \
            "ret\n\t" \
        ); \
    }
#elif defined(__aarch64__) && defined(__APPLE__)
#define REC_DIRTY_WRAP(name, ctype, impl) \
    __asm__( \
        ".text\n\t" \
        ".globl _" #name "\n\t" \
        ".p2align 2\n" \
        "_" #name ":\n\t" \
        "hint 34\n\t" \
        "stp x29, x30, [sp, -16]!\n\t" \
        "bl _" #impl "\n\t" \
        "ldp x29, x30, [sp], 16\n\t" \
        "ret\n" \
    );
#elif defined(__aarch64__)
#define REC_DIRTY_WRAP(name, ctype, impl) \
    __asm__( \
        ".text\n\t" \
        ".globl " #name "\n\t" \
        ".type " #name ", %function\n\t" \
        ".p2align 2\n" \
        #name ":\n\t" \
        "hint 34\n\t" \
        "stp x29, x30, [sp, -16]!\n\t" \
        "bl " #impl "\n\t" \
        "ldp x29, x30, [sp], 16\n\t" \
        "ret\n\t" \
        ".size " #name ", .-" #name "\n" \
    );
#else
#define REC_DIRTY_WRAP(name, ctype, impl) \
    ctype name(ctype x) { return (ctype)impl(x); }
#endif

REC_DIRTY_WRAP(rec_dirty_bool, bool, rec_impl_dirty_bool)
REC_DIRTY_WRAP(rec_dirty_i8, int8_t, rec_impl_dirty_i8)
REC_DIRTY_WRAP(rec_dirty_u8, uint8_t, rec_impl_dirty_u8)
REC_DIRTY_WRAP(rec_dirty_i16, int16_t, rec_impl_dirty_i16)
REC_DIRTY_WRAP(rec_dirty_u16, uint16_t, rec_impl_dirty_u16)
REC_DIRTY_WRAP(rec_dirty_i32, int32_t, rec_impl_dirty_i32)
REC_DIRTY_WRAP(rec_dirty_u32, uint32_t, rec_impl_dirty_u32)
