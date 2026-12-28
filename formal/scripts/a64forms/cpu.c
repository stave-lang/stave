#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

struct ctx { uint64_t x[18]; uint64_t nzcv; uint64_t v[32][2]; };

void run(struct ctx *c, void *code);

__asm__(
".text\n.balign 16\n.globl run\n.type run,%function\nrun:\n"
"stp x29, x30, [sp, #-176]!\nstp x19, x20, [sp, #16]\nstp x21, x22, [sp, #32]\nstp x23, x24, [sp, #48]\nstp x25, x26, [sp, #64]\nstp x27, x28, [sp, #80]\n"
"stp d8, d9, [sp, #96]\nstp d10, d11, [sp, #112]\nstp d12, d13, [sp, #128]\nstp d14, d15, [sp, #144]\n"
"str x0, [sp, #-16]!\nmov x19, x0\nmov x30, x1\n"
"ldr x1, [x19, #144]\nmsr nzcv, x1\nadd x2, x19, #152\n"
"ldp q0, q1, [x2], #32\nldp q2, q3, [x2], #32\nldp q4, q5, [x2], #32\nldp q6, q7, [x2], #32\n"
"ldp q8, q9, [x2], #32\nldp q10, q11, [x2], #32\nldp q12, q13, [x2], #32\nldp q14, q15, [x2], #32\n"
"ldp q16, q17, [x2], #32\nldp q18, q19, [x2], #32\nldp q20, q21, [x2], #32\nldp q22, q23, [x2], #32\n"
"ldp q24, q25, [x2], #32\nldp q26, q27, [x2], #32\nldp q28, q29, [x2], #32\nldp q30, q31, [x2], #32\n"
"ldp x0, x1, [x19]\nldp x2, x3, [x19, #16]\nldp x4, x5, [x19, #32]\nldp x6, x7, [x19, #48]\nldp x8, x9, [x19, #64]\n"
"ldp x10, x11, [x19, #80]\nldp x12, x13, [x19, #96]\nldp x14, x15, [x19, #112]\nldp x16, x17, [x19, #128]\n"
"blr x30\n"
"ldr x19, [sp], #16\n"
"stp x0, x1, [x19]\nstp x2, x3, [x19, #16]\nstp x4, x5, [x19, #32]\nstp x6, x7, [x19, #48]\nstp x8, x9, [x19, #64]\n"
"stp x10, x11, [x19, #80]\nstp x12, x13, [x19, #96]\nstp x14, x15, [x19, #112]\nstp x16, x17, [x19, #128]\n"
"mrs x1, nzcv\nstr x1, [x19, #144]\nadd x2, x19, #152\n"
"stp q0, q1, [x2], #32\nstp q2, q3, [x2], #32\nstp q4, q5, [x2], #32\nstp q6, q7, [x2], #32\n"
"stp q8, q9, [x2], #32\nstp q10, q11, [x2], #32\nstp q12, q13, [x2], #32\nstp q14, q15, [x2], #32\n"
"stp q16, q17, [x2], #32\nstp q18, q19, [x2], #32\nstp q20, q21, [x2], #32\nstp q22, q23, [x2], #32\n"
"stp q24, q25, [x2], #32\nstp q26, q27, [x2], #32\nstp q28, q29, [x2], #32\nstp q30, q31, [x2], #32\n"
"ldp x19, x20, [sp, #16]\nldp x21, x22, [sp, #32]\nldp x23, x24, [sp, #48]\nldp x25, x26, [sp, #64]\nldp x27, x28, [sp, #80]\n"
"ldp d8, d9, [sp, #96]\nldp d10, d11, [sp, #112]\nldp d12, d13, [sp, #128]\nldp d14, d15, [sp, #144]\n"
"ldp x29, x30, [sp], #176\nret\n");

static uint64_t seed;
static uint64_t rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed * 0x2545F4914F6CDD1DULL; }
static uint32_t *code;

static void exec(struct ctx *c, uint32_t w) {
    code[0] = w;
    code[1] = 0xd65f03c0;
    __builtin___clear_cache((char *)code, (char *)(code + 2));
    run(c, code);
}

static uint64_t value(void) {
    static const uint64_t edge[] = {0, 1, 0x7f, 0x80, 0xff, 0x100, 0x7fff, 0x8000, 0xffff, 0x10000, 0x7fffffff, 0x80000000, 0xffffffff,
        0x100000000, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0xffffffffffffff80, 0xffffffffffff8000, 0xffffff80, 0xffff8000};
    uint64_t r = rnd();
    return r % 3 == 0 ? edge[(r >> 8) % 21] : r % 3 == 1 ? rnd() : edge[(r >> 8) % 21] + (rnd() % 5) - 2;
}

static void fill(struct ctx *c) {
    for (int i = 0; i < 18; i++) c->x[i] = value();
    c->nzcv = (rnd() & 15) << 28;
    for (int i = 0; i < 32; i++) { c->v[i][0] = rnd(); c->v[i][1] = rnd(); }
}

static void integer(uint32_t w) {
    struct ctx a, b;
    int rd = w & 31, rn = w >> 5 & 31, rm = w >> 16 & 31;
    fill(&a);
    b = a;
    exec(&b, w);
    for (int i = 0; i < 18; i++) if (i != rd && a.x[i] != b.x[i]) { printf("BAD other register %08x\n", w); exit(1); }
    if (memcmp(a.v, b.v, sizeof a.v)) { printf("BAD vector register %08x\n", w); exit(1); }
    printf("i %08x %016lx %016lx %lx %016lx %lx\n", w, rn < 18 ? a.x[rn] : 0, rm < 18 ? a.x[rm] : 0, a.nzcv >> 28, rd < 18 ? b.x[rd] : 0, b.nzcv >> 28);
}

#define SIZE (1 << 18)
static uint8_t *mem, *old;
static uint8_t pattern(uint64_t a) { return (uint8_t)(a * 37 + (a >> 8) * 11 + 5); }

static void store(uint32_t w) {
    struct ctx a, b;
    int rt = w & 31, rn = w >> 5 & 31, rt2 = w >> 10 & 31;
    fill(&a);
    uint8_t *base = mem + SIZE / 2 + rnd() % 64;
    a.x[rn] = (uint64_t)base;
    b = a;
    exec(&b, w);
    if (memcmp(&a, &b, sizeof a)) { printf("BAD register changed %08x\n", w); exit(1); }
    long first = -1, last = -1;
    for (long i = 0; i < SIZE; i++) if (mem[i] != old[i]) { if (first < 0) first = i; last = i; }
    if (first < 0) { printf("BAD nothing written %08x\n", w); exit(1); }
    printf("s %08x %016lx %016lx%016lx %016lx%016lx %016lx ", w, (uint64_t)base, a.v[rt][1], a.v[rt][0], a.v[rt2][1], a.v[rt2][0], (uint64_t)(mem + first - 16));
    for (long i = first - 16; i <= last + 16; i++) printf("%02x", mem[i]);
    printf("\n");
    memcpy(mem + first, old + first, last - first + 1);
}

static void walk(uint32_t w, int load) {
    struct ctx a, b;
    int rt = w & 31, rn = w >> 5 & 31;
    fill(&a);
    uint8_t *base = mem + SIZE / 2 + rnd() % 64;
    a.x[rn] = (uint64_t)base;
    b = a;
    exec(&b, w);
    for (int i = 0; i < 18; i++) if (i != rn && !(load && i == rt) && a.x[i] != b.x[i]) { printf("BAD other register %08x\n", w); exit(1); }
    if (a.nzcv != b.nzcv || memcmp(a.v, b.v, sizeof a.v)) { printf("BAD flags or vector register %08x\n", w); exit(1); }
    long first = -1, last = -1;
    for (long i = 0; i < SIZE; i++) if (mem[i] != old[i]) { if (first < 0) first = i; last = i; }
    if (load ? first >= 0 : first < 0) { printf("BAD memory %08x\n", w); exit(1); }
    printf("p %08x %016lx %016lx %016lx %016lx ", w, (uint64_t)base, a.x[rt], b.x[rn], b.x[rt]);
    if (load) printf("- -");
    else {
        printf("%016lx ", (uint64_t)(mem + first - 16));
        for (long i = first - 16; i <= last + 16; i++) printf("%02x", mem[i]);
        memcpy(mem + first, old + first, last - first + 1);
    }
    printf("\n");
}

static void indexed(uint32_t w, int load, int ext) {
    struct ctx a, b;
    int rt = w & 31, rn = w >> 5 & 31, rm = w >> 16 & 31;
    fill(&a);
    a.x[rn] = (uint64_t)(mem + SIZE / 2 + rnd() % 64);
    int64_t i = (int64_t)(rnd() % 4096) - 2048;
    a.x[rm] = ext == 2 ? (rnd() << 32) | (uint32_t)(i + 2048) : ext == 6 ? (rnd() << 32) | (uint32_t)i : (uint64_t)i;
    b = a;
    exec(&b, w);
    for (int k = 0; k < 18; k++) if (!(load && k == rt) && a.x[k] != b.x[k]) { printf("BAD other register %08x\n", w); exit(1); }
    long first = -1, last = -1;
    for (long k = 0; k < SIZE; k++) if (mem[k] != old[k]) { if (first < 0) first = k; last = k; }
    if (load ? first >= 0 : first < 0) { printf("BAD memory %08x\n", w); exit(1); }
    printf("r %08x %016lx %016lx %016lx %016lx ", w, a.x[rn], a.x[rm], a.x[rt], b.x[rt]);
    if (load) printf("- -");
    else {
        printf("%016lx ", (uint64_t)(mem + first - 16));
        for (long k = first - 16; k <= last + 16; k++) printf("%02x", mem[k]);
        memcpy(mem + first, old + first, last - first + 1);
    }
    printf("\n");
}

static void fold(uint32_t w) {
    struct ctx a, b;
    int rd = w & 31, rn = w >> 5 & 31;
    fill(&a);
    if (rnd() & 1) { a.v[rn][0] = value(); a.v[rn][1] = value(); }
    b = a;
    exec(&b, w);
    for (int i = 0; i < 32; i++) if (i != rd && memcmp(a.v[i], b.v[i], 16)) { printf("BAD other vector register %08x\n", w); exit(1); }
    if (memcmp(a.x, b.x, sizeof a.x) || a.nzcv != b.nzcv) { printf("BAD register changed %08x\n", w); exit(1); }
    printf("v %08x %016lx%016lx %016lx%016lx\n", w, a.v[rn][1], a.v[rn][0], b.v[rd][1], b.v[rd][0]);
}

static void lanes(uint32_t w) {
    struct ctx a, b;
    int rd = w & 31, rn = w >> 5 & 31, rm = w >> 16 & 31;
    fill(&a);
    uint32_t *n = (uint32_t *)a.v[rn], *m = (uint32_t *)a.v[rm];
    for (int i = 0; i < 4; i++) {
        n[i] = (uint32_t)value();
        if (rm != rn) m[i] = rnd() & 1 ? n[i] : (uint32_t)value();
    }
    b = a;
    exec(&b, w);
    for (int i = 0; i < 32; i++) if (i != rd && memcmp(a.v[i], b.v[i], 16)) { printf("BAD other vector register %08x\n", w); exit(1); }
    if (memcmp(a.x, b.x, sizeof a.x) || a.nzcv != b.nzcv) { printf("BAD register changed %08x\n", w); exit(1); }
    printf("l %08x %016lx%016lx %016lx%016lx %016lx%016lx\n", w, a.v[rn][1], a.v[rn][0], a.v[rm][1], a.v[rm][0], b.v[rd][1], b.v[rd][0]);
}

static uint64_t number(void) {
    static const uint64_t edge[] = {0, 1, 0xfffffffffffff, 0x10000000000000, 0x3fefffffffffffff, 0x3ff0000000000000, 0x3ff0000000000001, 0x4330000000000000,
        0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff0000000000001, 0x7ff8000000000000, 0x7fffffffffffffff};
    uint64_t r = rnd();
    if (r % 4 == 0) return rnd();
    if (r % 4 == 1) return (uint64_t)(1023 - 8 + rnd() % 16) << 52 | rnd() % 4 << 50 | r >> 63 << 63;
    return edge[rnd() % (sizeof edge / sizeof *edge)] | r >> 63 << 63;
}

static void masks(uint32_t w) {
    struct ctx a, b;
    int rd = w & 31, rn = w >> 5 & 31, rm = w >> 16 & 31;
    fill(&a);
    a.v[rn][0] = number();
    if (rm != rn) a.v[rm][0] = rnd() % 4 ? number() : a.v[rn][0] ^ (rnd() & 1) << 63;
    b = a;
    exec(&b, w);
    for (int i = 0; i < 32; i++) if (i != rd && memcmp(a.v[i], b.v[i], 16)) { printf("BAD other vector register %08x\n", w); exit(1); }
    if (memcmp(a.x, b.x, sizeof a.x) || a.nzcv != b.nzcv) { printf("BAD register changed %08x\n", w); exit(1); }
    printf("l %08x %016lx%016lx %016lx%016lx %016lx%016lx\n", w, a.v[rn][1], a.v[rn][0], a.v[rm][1], a.v[rm][0], b.v[rd][1], b.v[rd][0]);
}

static void from_x(uint32_t w) {
    struct ctx a, b;
    int rd = w & 31, rn = w >> 5 & 31;
    fill(&a);
    b = a;
    exec(&b, w);
    for (int i = 0; i < 32; i++) if (i != rd && memcmp(a.v[i], b.v[i], 16)) { printf("BAD other vector register %08x\n", w); exit(1); }
    if (memcmp(a.x, b.x, sizeof a.x) || a.nzcv != b.nzcv) { printf("BAD register changed %08x\n", w); exit(1); }
    printf("d %08x %016lx %016lx%016lx\n", w, a.x[rn], b.v[rd][1], b.v[rd][0]);
}

static void wide(uint32_t w) {
    struct ctx a, b;
    int rd = w & 31, rn = w >> 5 & 31;
    fill(&a);
    a.x[rn] = (uint64_t)(mem + SIZE / 4 + rnd() % 64);
    b = a;
    exec(&b, w);
    for (int i = 0; i < 32; i++) if (i != rd && memcmp(a.v[i], b.v[i], 16)) { printf("BAD other vector register %08x\n", w); exit(1); }
    if (memcmp(a.x, b.x, sizeof a.x) || a.nzcv != b.nzcv || memcmp(mem, old, SIZE)) { printf("BAD register or memory changed %08x\n", w); exit(1); }
    printf("q %08x %016lx %016lx%016lx\n", w, a.x[rn], b.v[rd][1], b.v[rd][0]);
}

int main(int argc, char **argv) {
    seed = argc > 1 ? strtoull(argv[1], 0, 0) | 1 : 88172645463325252ULL;
    int each = argc > 2 ? atoi(argv[2]) : 8;
    code = mmap(0, 4096, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    mem = mmap(0, SIZE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    old = malloc(SIZE);
    for (long i = 0; i < SIZE; i++) old[i] = mem[i] = pattern((uint64_t)(mem + i));
    for (int op = 0; op < 4; op++) for (int sf = 0; sf < 2; sf++) for (int ext = 0; ext < 8; ext++) for (int sh = 0; sh < 5; sh++) for (int k = 0; k < each; k++) {
        uint32_t rd = op & 1 && rnd() % 6 == 0 ? 31 : rnd() % 18, rn = rnd() % 18, rm = rnd() % 19;
        if (rm == 18) rm = 31;
        integer((uint32_t)sf << 31 | (uint32_t)op << 29 | 0x0b200000 | rm << 16 | ext << 13 | sh << 10 | rn << 5 | rd);
    }
    for (int sf = 0; sf < 2; sf++) for (int r = 0; r < (sf ? 64 : 32); r++) for (int k = 0; k < each; k++)
        integer((sf ? 0x9340fc00u : 0x13007c00u) | r << 16 | rnd() % 18 << 5 | rnd() % 18);
    for (int k = 0; k < 20 * each; k++) integer(0xaa0003e0u | rnd() % 18 << 16 | rnd() % 18);
    static const uint32_t form[6][2] = {{0x3d800000, 12}, {0xfd000000, 12}, {0x3c800000, 9}, {0xfc000000, 9}, {0xad000000, 7}, {0x6d000000, 7}};
    for (int f = 0; f < 6; f++) for (int k = 0; k < 40 * each; k++) {
        uint32_t w = form[f][0] | rnd() % 18 << 5 | rnd() % 32;
        if (form[f][1] == 12) w |= (rnd() % 4 ? rnd() % 64 : rnd() % 4096) << 10;
        else if (form[f][1] == 9) w |= rnd() % 512 << 12;
        else w |= rnd() % 128 << 15 | rnd() % 32 << 10;
        store(w);
    }
    for (int x = 0; x < 2; x++) for (int load = 0; load < 2; load++) for (int mode = 0; mode < 4; mode++) for (int k = 0; k < 30 * each; k++) {
        uint32_t rn = rnd() % 18, rt = rnd() % 18;
        if (rn == rt) continue;
        uint32_t w = 0xb8000000u | (uint32_t)x << 30 | (uint32_t)load << 22 | rn << 5 | rt;
        if (mode == 3) w |= 1u << 24 | (rnd() % 256) << 10;
        else w |= (rnd() % 512) << 12 | (mode == 0 ? 0 : mode == 1 ? 1 : 3) << 10;
        walk(w, load);
    }
    for (int x = 0; x < 2; x++) for (int load = 0; load < 2; load++) for (int e = 0; e < 4; e++) for (int sc = 0; sc < 2; sc++) for (int k = 0; k < 10 * each; k++) {
        static const int kind[4] = {2, 3, 6, 7};
        uint32_t rn = rnd() % 18, rt = rnd() % 18, rm = rnd() % 18;
        if (rn == rt || rn == rm || rm == rt) continue;
        indexed(0xb8200800u | (uint32_t)x << 30 | (uint32_t)load << 22 | rm << 16 | (uint32_t)kind[e] << 13 | (uint32_t)sc << 12 | rn << 5 | rt, load, kind[e]);
    }
    for (int op = 0; op < 4; op++) for (int sh = 0; sh < 64; sh++) for (int k = 0; k < each; k++) {
        uint32_t rm = rnd() % 19;
        if (rm == 18) rm = 31;
        integer(0x8b000000u | (uint32_t)op << 29 | rm << 16 | sh << 10 | rnd() % 18 << 5 | (op & 1 && rnd() % 3 == 0 ? 31 : rnd() % 18));
    }
    for (int q = 0; q < 2; q++) for (int op = 0; op < 2; op++) for (int cm = 0; cm < 16; cm++) for (int imm = 0; imm < 256; imm++) {
        if (cm == 15 || (cm < 12 && cm & 1)) continue;
        uint32_t rd = rnd() % 32;
        uint32_t w = (uint32_t)q << 30 | (uint32_t)op << 29 | 0x0f000400 | (uint32_t)(imm >> 5) << 16 | (uint32_t)cm << 12 | (uint32_t)(imm & 31) << 5 | rd;
        struct ctx a, b;
        fill(&a);
        b = a;
        exec(&b, w);
        for (int i = 0; i < 32; i++) if (i != (int)rd && memcmp(a.v[i], b.v[i], 16)) { printf("BAD other vector register %08x\n", w); return 1; }
        if (memcmp(a.x, b.x, sizeof a.x) || a.nzcv != b.nzcv) { printf("BAD register changed %08x\n", w); return 1; }
        printf("m %08x %016lx%016lx\n", w, b.v[rd][1], b.v[rd][0]);
    }
    static const uint32_t folds[] = {0x6ee0f800, 0x5ef1b800, 0x6e205800};
    for (int f = 0; f < 3; f++) for (int k = 0; k < 40 * each; k++) fold(folds[f] | rnd() % 32 << 5 | rnd() % 32);
    static const uint32_t pairs[] = {0x6ea08c00, 0x6ea0a400};
    for (int f = 0; f < 2; f++) for (int k = 0; k < 100 * each; k++) lanes(pairs[f] | rnd() % 32 << 16 | rnd() % 32 << 5 | rnd() % 32);
    static const uint32_t orders[] = {0x7e60e400, 0x7ee0e400};
    for (int f = 0; f < 2; f++) for (int k = 0; k < 200 * each; k++) masks(orders[f] | rnd() % 32 << 16 | rnd() % 32 << 5 | rnd() % 32);
    for (int k = 0; k < 40 * each; k++) from_x(0x4e040c00u | rnd() % 18 << 5 | rnd() % 32);
    for (int s = 32; s < 64; s++) for (int k = 0; k < 8 * each; k++) from_x(0x1e430000u | s << 10 | rnd() % 18 << 5 | rnd() % 32);
    for (int k = 0; k < 40 * each; k++) wide(0x3dc00000u | (rnd() % 4 ? rnd() % 64 : rnd() % 4096) << 10 | rnd() % 18 << 5 | rnd() % 32);
    return 0;
}
