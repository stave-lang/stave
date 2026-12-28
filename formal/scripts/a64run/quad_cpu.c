#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

typedef struct { uint64_t from, to; } Moved;
typedef Moved (*Fn)(const uint8_t *, uint8_t *);

enum { SIZE = 4096, BASE = 2048, MOST = 8192 };
static uint32_t word[MOST][2];
static int pairs;
static uint8_t from[SIZE] __attribute__((aligned(16)));
static uint8_t to[SIZE] __attribute__((aligned(16)));

static uint32_t single(int load, uint32_t t, uint32_t n, uint32_t imm) {
    return (load ? 0x3dc00000u : 0x3d800000u) | (imm & 0xfff) << 10 | n << 5 | t;
}

static uint32_t unscaled(int load, uint32_t t, uint32_t n, uint32_t imm) {
    return (load ? 0x3cc00000u : 0x3c800000u) | (imm & 0x1ff) << 12 | n << 5 | t;
}

static uint32_t both(int load, uint32_t t, uint32_t u, uint32_t n, uint32_t imm) {
    return (load ? 0xad400000u : 0xad000000u) | (imm & 0x7f) << 15 | u << 10 | n << 5 | t;
}

static uint32_t after(int load, uint32_t t, uint32_t u, uint32_t n, uint32_t imm) {
    return (load ? 0xacc00000u : 0xac800000u) | (imm & 0x7f) << 15 | u << 10 | n << 5 | t;
}

static void put(uint32_t load, uint32_t store) {
    word[pairs][0] = load;
    word[pairs++][1] = store;
}

int main(void) {
    static const uint32_t reg[][2] = {{0, 1}, {31, 30}, {16, 5}, {7, 29}};
    uint64_t seed = 0x9e3779b97f4a7c15ull;
    for (int i = 0; i < SIZE; i++) {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        from[i] = (uint8_t)(seed % 255 + 1);
    }
    for (int r = 0; r < 4; r++) {
        uint32_t t = reg[r][0], u = reg[r][1];
        for (uint32_t k = 0; k < 128; k++) {
            put(single(1, t, 0, k), single(0, t, 1, 0));
            put(single(1, t, 0, 0), single(0, t, 1, k));
            put(both(1, t, u, 0, k), both(0, t, u, 1, 0));
            put(both(1, t, u, 0, 0), both(0, t, u, 1, k));
            put(after(1, t, u, 0, k), after(0, t, u, 1, 5 * k));
        }
    }
    for (uint32_t k = 0; k < 512; k++) {
        put(unscaled(1, 31, 0, k), unscaled(0, 31, 1, 0));
        put(unscaled(1, 31, 0, 0), unscaled(0, 31, 1, k));
    }
    size_t size = (size_t)pairs * 12;
    uint32_t *code = mmap(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED)
        return 1;
    for (int i = 0; i < pairs; i++) {
        code[3 * i] = word[i][0];
        code[3 * i + 1] = word[i][1];
        code[3 * i + 2] = 0xd65f03c0u;
    }
    __builtin___clear_cache((char *)code, (char *)code + size);
    if (mprotect(code, size, PROT_READ | PROT_EXEC))
        return 1;
    printf("in");
    for (int i = 0; i < SIZE; i++)
        printf(" %x", from[i]);
    printf("\n");
    for (int i = 0; i < pairs; i++) {
        Fn f;
        uint32_t *at = code + 3 * i;
        int first = -1, count = 0;
        memcpy(&f, &at, sizeof f);
        memset(to, 0, SIZE);
        Moved moved = f(from + BASE, to + BASE);
        for (int j = 0; j < SIZE; j++)
            if (to[j]) {
                first = first < 0 ? j : first;
                count++;
            }
        printf("op %x %x %x %x %llx %llx", word[i][0], word[i][1], first, count,
               (unsigned long long)(moved.from - (uint64_t)(uintptr_t)(from + BASE)),
               (unsigned long long)(moved.to - (uint64_t)(uintptr_t)(to + BASE)));
        for (int j = first; j < first + count && j < SIZE; j++)
            printf(" %x", to[j]);
        printf("\n");
    }
    return 0;
}
