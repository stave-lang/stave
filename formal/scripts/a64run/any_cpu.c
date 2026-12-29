#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

typedef struct {
    uint64_t x[31], nzcv;
    uint8_t v[32][16] __attribute__((aligned(16)));
} Regs;

extern const uint32_t any_begin[], any_size[];

__asm__(".text\n.balign 16\n.globl any_begin\n.globl any_size\nany_begin:\n"
        "stp x29, x30, [sp, #-176]!\n"
        "stp x19, x20, [sp, #16]\nstp x21, x22, [sp, #32]\nstp x23, x24, [sp, #48]\nstp x25, x26, [sp, #64]\nstp x27, x28, [sp, #80]\n"
        "stp d8, d9, [sp, #96]\nstp d10, d11, [sp, #112]\nstp d12, d13, [sp, #128]\nstp d14, d15, [sp, #144]\nstr x1, [sp, #160]\nstr x18, [sp, #168]\n"
        "add x2, x0, #256\n"
        "ldp q0, q1, [x2], #32\nldp q2, q3, [x2], #32\nldp q4, q5, [x2], #32\nldp q6, q7, [x2], #32\n"
        "ldp q8, q9, [x2], #32\nldp q10, q11, [x2], #32\nldp q12, q13, [x2], #32\nldp q14, q15, [x2], #32\n"
        "ldp q16, q17, [x2], #32\nldp q18, q19, [x2], #32\nldp q20, q21, [x2], #32\nldp q22, q23, [x2], #32\n"
        "ldp q24, q25, [x2], #32\nldp q26, q27, [x2], #32\nldp q28, q29, [x2], #32\nldp q30, q31, [x2], #32\n"
        "ldr x2, [x0, #248]\nmsr nzcv, x2\n"
        "ldp x2, x3, [x0, #16]\nldp x4, x5, [x0, #32]\nldp x6, x7, [x0, #48]\nldp x8, x9, [x0, #64]\nldp x10, x11, [x0, #80]\n"
        "ldp x12, x13, [x0, #96]\nldp x14, x15, [x0, #112]\nldp x16, x17, [x0, #128]\nldp x18, x19, [x0, #144]\nldp x20, x21, [x0, #160]\n"
        "ldp x22, x23, [x0, #176]\nldp x24, x25, [x0, #192]\nldp x26, x27, [x0, #208]\nldp x28, x29, [x0, #224]\nldr x30, [x0, #240]\n"
        "ldp x0, x1, [x0]\n"
        "any_word:\nnop\n"
        "stp x0, x1, [sp, #-16]!\nldr x0, [sp, #176]\n"
        "stp x2, x3, [x0, #16]\nstp x4, x5, [x0, #32]\nstp x6, x7, [x0, #48]\nstp x8, x9, [x0, #64]\nstp x10, x11, [x0, #80]\n"
        "stp x12, x13, [x0, #96]\nstp x14, x15, [x0, #112]\nstp x16, x17, [x0, #128]\nstp x18, x19, [x0, #144]\nstp x20, x21, [x0, #160]\n"
        "stp x22, x23, [x0, #176]\nstp x24, x25, [x0, #192]\nstp x26, x27, [x0, #208]\nstp x28, x29, [x0, #224]\nstr x30, [x0, #240]\n"
        "ldp x2, x3, [sp], #16\nstp x2, x3, [x0]\nmrs x2, nzcv\nstr x2, [x0, #248]\n"
        "add x2, x0, #256\n"
        "stp q0, q1, [x2], #32\nstp q2, q3, [x2], #32\nstp q4, q5, [x2], #32\nstp q6, q7, [x2], #32\n"
        "stp q8, q9, [x2], #32\nstp q10, q11, [x2], #32\nstp q12, q13, [x2], #32\nstp q14, q15, [x2], #32\n"
        "stp q16, q17, [x2], #32\nstp q18, q19, [x2], #32\nstp q20, q21, [x2], #32\nstp q22, q23, [x2], #32\n"
        "stp q24, q25, [x2], #32\nstp q26, q27, [x2], #32\nstp q28, q29, [x2], #32\nstp q30, q31, [x2], #32\n"
        "ldr x18, [sp, #168]\n"
        "ldp d8, d9, [sp, #96]\nldp d10, d11, [sp, #112]\nldp d12, d13, [sp, #128]\nldp d14, d15, [sp, #144]\n"
        "ldp x19, x20, [sp, #16]\nldp x21, x22, [sp, #32]\nldp x23, x24, [sp, #48]\nldp x25, x26, [sp, #64]\nldp x27, x28, [sp, #80]\n"
        "ldp x29, x30, [sp], #176\nret\nany_end:\n"
        "any_size:\n.word (any_end - any_begin) / 4\n.word (any_word - any_begin) / 4\n");

static sigjmp_buf back;

static void ill(int sig) {
    siglongjmp(back, sig);
}

static uint64_t seed = 0x9e3779b97f4a7c15ull;

static uint64_t rnd(void) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed * 0x2545f4914f6cdd1dull;
}

static uint64_t some(int kind) {
    static const uint64_t d[] = {0, 1ull << 63, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000001, 0x7ff4000000000003, 0xfffc00000000000f, 0xfff0000000000001,
        1, 0x800fffffffffffff, 0x0010000000000000, 0x7fefffffffffffff, 0x3ff0000000000000, 0xbff8000000000000, 0x3fe0000000000000, 0x3fdfffffffffffff, 0x4004000000000000,
        0xc00c000000000000, 0x36a0000000000000, 0x3690000000000000, 0x47efffffefffffff, 0x47effffff0000000, 0x3810000000000000, 0x380fffffffffffff, 0x4330000000000001, 0x432fffffffffffff};
    static const uint32_t s[] = {0, 1u << 31, 0x7f800000, 0xff800000, 0x7fc00001, 0x7fa00003, 0xffe0000f, 0xff800001, 1, 0x807fffff, 0x00800000, 0x7f7fffff, 0x3f800000, 0xbfc00000,
        0x3f000000, 0x3effffff, 0x40200000, 0xc0600000, 0x4b000001, 0x4affffff};
    uint64_t r = rnd();
    double x;
    float y[2];
    switch (kind) {
    case 0:
        return d[r % (sizeof d / sizeof *d)];
    case 1:
        return (uint64_t)s[(r >> 32) % (sizeof s / sizeof *s)] << 32 | s[r % (1u << 31) % (sizeof s / sizeof *s)];
    case 2:
        x = (double)((int64_t)r >> 44) / 16;
        memcpy(&r, &x, 8);
        return r;
    case 3:
        y[0] = (float)((int64_t)r >> 52) / 16;
        y[1] = (float)((int64_t)(r << 13) >> 54) / 8;
        memcpy(&r, y, 8);
        return r;
    case 4:
        return r & 0x0f0f0f0f0f0f0f0f;
    case 5:
        return (r & 0x0707070707070707) * 0xff;
    default:
        return r;
    }
}

static void show(const uint8_t *p) {
    uint64_t v[2];
    memcpy(v, p, 16);
    printf(" %llx %llx", (unsigned long long)v[1], (unsigned long long)v[0]);
}

int main(int argc, char **argv) {
    int values = argc > 1 && !strcmp(argv[1], "values");
    _Static_assert(__builtin_offsetof(Regs, nzcv) == 248 && __builtin_offsetof(Regs, v) == 256, "layout");
    size_t words = any_size[0], at = any_size[1];
    uint32_t *code = mmap(0, 4096, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED)
        return 1;
    memcpy(code, any_begin, words * 4);
    __builtin___clear_cache((char *)code, (char *)(code + words));
    void (*run)(const Regs *, Regs *);
    memcpy(&run, &code, sizeof run);
    struct sigaction sa = {0};
    sa.sa_handler = ill;
    sa.sa_flags = SA_NODEFER;
    sigaction(SIGILL, &sa, 0);
    sigaction(SIGSEGV, &sa, 0);
    sigaction(SIGBUS, &sa, 0);
    sigaction(SIGTRAP, &sa, 0);
    unsigned w;
    static Regs a, b;
    while (scanf("%x", &w) == 1) {
        code[at] = w;
        __builtin___clear_cache((char *)(code + at), (char *)(code + at + 1));
        for (int round = 0; values && round < 24; round++) {
            for (int i = 0; i < 32; i++) {
                int kind = round < 2 ? 9 : round < 20 ? (int)(rnd() >> 40) % 2 * 2 + round % 2 : (int)(rnd() >> 40) % 8;
                for (int k = 0; k < 2; k++) {
                    uint64_t t = some(kind);
                    memcpy(a.v[i] + 8 * k, &t, 8);
                }
            }
            for (int k = 0; (w & 0xbfe08c00) == 0x0e000000 && round % 2 && k < 16; k++)
                a.v[w >> 16 & 31][k] &= 0x7f;
            b = a;
            if (sigsetjmp(back, 1)) {
                printf("%x stop\n", w);
                break;
            }
            run(&a, &b);
            printf("%x", w);
            show(a.v[w & 31]);
            show(a.v[w >> 5 & 31]);
            show(a.v[w >> 16 & ((w & 0x9fc00400) == 0x0f400000 ? 15 : 31)]);
            show(a.v[w >> 10 & 31]);
            for (int k = 1; k < 4; k++)
                show(a.v[((w >> 5) + k) & 31]);
            show(b.v[w & 31]);
            printf("\n");
        }
        if (values)
            continue;
        uint32_t gprs = 0, high = 0, vecs = 0;
        int flags = 0, bad = 0;
        for (int round = 0; round < 6 && !bad; round++) {
            for (int i = 0; i < 31; i++)
                a.x[i] = round == 0 ? 0 : round == 1 ? ~0ull : rnd();
            a.nzcv = (rnd() & 15) << 28;
            for (int i = 0; i < 32; i++)
                for (int k = 0; k < 16; k++)
                    a.v[i][k] = round == 0 ? 0xff : (uint8_t)(rnd() >> 32);
            b = a;
            bad = sigsetjmp(back, 1);
            if (bad)
                break;
            run(&a, &b);
            for (int i = 0; i < 31; i++) {
                gprs |= (uint32_t)(a.x[i] != b.x[i]) << i;
                high |= (uint32_t)(b.x[i] >> 32 != 0) << i;
            }
            flags |= a.nzcv != b.nzcv;
            for (int i = 0; i < 32; i++)
                vecs |= (uint32_t)(memcmp(a.v[i], b.v[i], 16) != 0) << i;
        }
        printf("%x %d %x %x %x %d\n", w, bad, gprs, high, vecs, flags);
    }
    return 0;
}
