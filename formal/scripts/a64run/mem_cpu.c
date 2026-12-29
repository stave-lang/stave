#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

enum { AREA = 192, MIDDLE = 96, MOST = 16384, NOP = 0xd503201f };
typedef struct {
    uint32_t word[2];
    int count, status;
    uint64_t x[6];
} Op;

static Op ops[MOST];
static int many;
static uint8_t area[AREA] __attribute__((aligned(64)));
static uint64_t seed = 0x9e3779b97f4a7c15ull;

static uint64_t any(void) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}

static void put(uint32_t first, uint32_t word, int64_t off, uint64_t index, uint64_t other, int status) {
    Op *o = &ops[many++];
    o->word[0] = first ? first : word;
    o->word[1] = word;
    o->count = first ? 2 : 1;
    o->status = status;
    o->x[0] = MIDDLE - (uint64_t)off;
    o->x[1] = other;
    o->x[2] = index;
    o->x[3] = any();
    o->x[4] = any();
    o->x[5] = any();
}

static void run(const uint32_t *code, uint64_t *x, uint8_t *v) {
    register const uint32_t *at __asm__("x11") = code;
    register uint64_t *gs __asm__("x9") = x;
    register uint8_t *vs __asm__("x10") = v;
    __asm__ volatile("ldp q0, q1, [x10]\n ldp q2, q3, [x10, #32]\n ldp x0, x1, [x9]\n ldp x2, x3, [x9, #16]\n ldp x4, x5, [x9, #32]\n blr x11\n"
                     "stp x0, x1, [x9]\n stp x2, x3, [x9, #16]\n stp x4, x5, [x9, #32]\n stp q0, q1, [x10]\n stp q2, q3, [x10, #32]"
                     : : "r"(at), "r"(gs), "r"(vs) : "x0", "x1", "x2", "x3", "x4", "x5", "x30", "v0", "v1", "v2", "v3", "memory", "cc");
}

static void solo(void) {
    static const uint32_t size[] = {0, 1, 2, 3, 0}, wide[] = {0, 0, 0, 0, 1};
    static const int near[] = {0, 1, -1, 8, -16, 255, -256};
    static const uint32_t far[] = {0, 1, 7, 4095};
    for (int z = 0; z < 5; z++)
        for (uint32_t load = 0; load < 2; load++)
            for (uint32_t t = 0; t < 4; t += 3) {
                uint32_t base = 0x3c000000u | size[z] << 30 | wide[z] << 23 | load << 22 | t;
                for (int k = 0; k < 4; k++)
                    put(0, base | 1u << 24 | far[k] << 10, (int64_t)far[k] << z, any(), any(), -1);
                for (int k = 0; k < 7; k++) {
                    uint32_t imm = ((uint32_t)near[k] & 0x1ff) << 12;
                    put(0, base | imm, near[k], any(), any(), -1);
                    put(0, base | imm | 1u << 10, 0, any(), any(), -1);
                    put(0, base | imm | 3u << 10, near[k], any(), any(), -1);
                }
                for (int64_t i = -3; i < 4; i++)
                    for (uint32_t s = 0; s < 2; s++) {
                        uint64_t high = any() << 32, low = (uint32_t)i;
                        int64_t off = i * (s ? 1 << z : 1), zero = (int64_t)low * (s ? 1 << z : 1);
                        uint32_t word = base | 1u << 21 | 2u << 16 | s << 12 | 2u << 10;
                        put(0, word | 2u << 13, zero, high | low, any(), -1);
                        put(0, word | 3u << 13, off, (uint64_t)i, any(), -1);
                        put(0, word | 6u << 13, off, high | low, any(), -1);
                        put(0, word | 7u << 13, off, (uint64_t)i, any(), -1);
                    }
            }
}

static void pair(void) {
    static const int step[] = {0, 1, -1, 63, -64};
    static const uint32_t regs[][2] = {{0, 1}, {3, 2}, {2, 2}};
    for (uint32_t z = 0; z < 3; z++)
        for (uint32_t load = 0; load < 2; load++)
            for (uint32_t form = 0; form < 4; form++)
                for (int k = 0; k < 5; k++)
                    for (int r = 0; r < (load ? 2 : 3); r++)
                        put(0, 0x2c000000u | z << 30 | form << 23 | load << 22 | ((uint32_t)step[k] & 0x7f) << 15 | regs[r][1] << 10 | regs[r][0],
                            form == 1 ? 0 : (int64_t)step[k] * (4 << z), any(), any(), -1);
}

static void atoms(void) {
    static const uint32_t what[] = {0x0000, 0x1000, 0x2000, 0x3000, 0x8000};
    static const uint32_t regs[][2] = {{1, 2}, {1, 1}, {1, 31}, {31, 2}};
    for (uint32_t z = 0; z < 4; z++)
        for (int turn = 0; turn < 4; turn++) {
            uint32_t s = z << 30;
            for (int k = 0; k < 5; k++)
                for (uint32_t order = 0; order < 4; order++)
                    for (int r = 0; r < 4; r++)
                        put(0, 0x38200000u | s | order << 22 | regs[r][0] << 16 | what[k] | regs[r][1], 0, any(), any(), -1);
            for (uint32_t order = 0; order < 4; order++)
                for (int same = 0; same < 2; same++)
                    put(0, 0x08a07c00u | s | (order & 1) << 22 | (order >> 1) << 15 | 1u << 16 | 2, 0, any(), any(), -2 - same);
            put(0, 0x08dffc02u | s, 0, any(), any(), -1);
            put(0, 0x089ffc01u | s, 0, any(), any(), -1);
            put(0, 0x085ffc02u | s, 0, any(), any(), -1);
            put(0, 0x085f7c02u | s, 0, any(), any(), -1);
            for (uint32_t a = 0; a < 2; a++)
                for (uint32_t l = 0; l < 2; l++)
                    put(0x085f7c02u | s | a << 15, 0x08007c01u | s | l << 15 | 3u << 16, 0, any(), any(), 3);
        }
}

static void deals(void) {
    static const uint32_t many_[][3] = {{0, 4, 1}, {2, 4, 0}, {4, 3, 1}, {6, 3, 0}, {7, 1, 0}, {8, 2, 1}, {10, 2, 0}};
    for (uint32_t q = 0; q < 2; q++)
        for (uint32_t z = 0; z < 4; z++)
            for (uint32_t after = 0; after < 2; after++) {
                uint32_t form = q << 30 | z << 10 | (after ? 1u << 23 | 31u << 16 : 0);
                for (int k = 0; k < 7; k++)
                    for (uint32_t load = 0; load < 2; load++)
                        for (uint32_t t = 0; t + many_[k][1] <= 4; t++)
                            if (!many_[k][2] || (load && (q || z < 3)))
                                put(0, 0x0c000000u | form | load << 22 | many_[k][0] << 12 | t, 0, any(), any(), -1);
                for (uint32_t t = 0; t < 4; t += 3)
                    put(0, 0x0d40c000u | form | t, 0, any(), any(), -1);
            }
}

int main(void) {
    solo();
    deals();
    pair();
    atoms();
    size_t size = (size_t)many * 12;
    uint32_t *code = mmap(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED)
        return 1;
    for (int i = 0; i < many; i++) {
        code[3 * i] = ops[i].word[0];
        code[3 * i + 1] = ops[i].count == 2 ? ops[i].word[1] : NOP;
        code[3 * i + 2] = 0xd65f03c0u;
    }
    __builtin___clear_cache((char *)code, (char *)code + size);
    if (mprotect(code, size, PROT_READ | PROT_EXEC))
        return 1;
    for (int i = 0; i < many; i++) {
        Op *o = &ops[i];
        uint64_t before[AREA / 8], x[6], v[8], vb[8], after[AREA / 8];
        for (int k = 0; k < AREA / 8; k++)
            before[k] = any();
        for (int k = 0; k < 8; k++)
            vb[k] = any();
        if (o->status == -3) {
            uint64_t bits = 8ull << (o->word[0] >> 30);
            o->x[1] = bits == 64 ? before[MIDDLE / 8] : (o->x[1] >> bits << bits) | (before[MIDDLE / 8] & ((1ull << bits) - 1));
        }
        int tries = 0;
        do {
            memcpy(area, before, AREA);
            memcpy(v, vb, sizeof v);
            memcpy(x, o->x, sizeof x);
            x[0] += (uint64_t)(uintptr_t)area;
            run(code + 3 * i, x, (uint8_t *)v);
        } while (o->status == 3 && x[3] != 0 && ++tries < 1000);
        if (tries == 1000)
            return 1;
        x[0] -= (uint64_t)(uintptr_t)area;
        memcpy(after, area, AREA);
        printf("op %x %x %x", o->count, o->word[0], o->word[1]);
        for (int k = 0; k < 6; k++) printf(" %llx", (unsigned long long)o->x[k]);
        for (int k = 0; k < 8; k++) printf(" %llx", (unsigned long long)vb[k]);
        for (int k = 0; k < AREA / 8; k++) printf(" %llx", (unsigned long long)before[k]);
        for (int k = 0; k < 6; k++) printf(" %llx", (unsigned long long)x[k]);
        for (int k = 0; k < 8; k++) printf(" %llx", (unsigned long long)v[k]);
        for (int k = 0; k < AREA / 8; k++) printf(" %llx", (unsigned long long)after[k]);
        printf("\n");
    }
    return 0;
}
