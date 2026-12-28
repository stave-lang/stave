#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

typedef uint64_t (*Fn)(uint64_t, uint64_t, uint64_t, uint64_t);

enum { ROWS = 24, MOST = 40000 };
static uint32_t word[MOST];
static int words;
static uint64_t row[ROWS][4];

static void put(uint32_t w) {
    word[words++] = w;
}

static void threads(void) {
    static const uint32_t text[] = {0xd53bd049u, 0xd51bd040u, 0xd53bd040u, 0xd51bd049u, 0xd65f03c0u};
    uint32_t *code = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED)
        return;
    memcpy(code, text, sizeof text);
    __builtin___clear_cache((char *)code, (char *)code + sizeof text);
    if (mprotect(code, 4096, PROT_READ | PROT_EXEC))
        return;
    Fn f;
    memcpy(&f, &code, sizeof f);
    for (int i = 0; i < ROWS; i++)
        printf("tls %x %llx %llx\n", text[2], (unsigned long long)row[i][0], (unsigned long long)f(row[i][0], 0, 0, 0));
}

static uint64_t next(uint64_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    return *s;
}

static void fields(uint32_t narrow, uint32_t wide, uint32_t rn) {
    for (uint32_t r = 0; r < 32; r++)
        for (uint32_t s = 0; s < 32; s++)
            put(narrow | r << 16 | s << 10 | rn << 5);
    for (uint32_t r = 0; r < 64; r++)
        for (uint32_t s = 0; s < 64; s++)
            put(wide | r << 16 | s << 10 | rn << 5);
}

static void extracts(uint32_t rn, uint32_t rm) {
    for (uint32_t k = 0; k < 32; k++)
        put(0x13800000u | rm << 16 | k << 10 | rn << 5);
    for (uint32_t k = 0; k < 64; k++)
        put(0x93c00000u | rm << 16 | k << 10 | rn << 5);
}

int main(void) {
    static const uint64_t edge[] = {0, ~0ull, 1ull << 63, ~(1ull << 63), 0x80000000ull, 0x7fffffffull, 0xffffffffull,
                                    0xffffffff80000000ull, 0x0123456789abcdefull, 0xfedcba9876543210ull, 0x5555aaaa5555aaaaull, 0x00ff00ff80ff7f80ull};
    static const uint32_t high[] = {0xaa000000u, 0xca000000u, 0x8b000000u, 0xcb000000u};
    uint64_t seed = 0x9e3779b97f4a7c15ull;
    for (int i = 0; i < ROWS; i++)
        for (int j = 0; j < 4; j++)
            row[i][j] = i < 12 ? edge[(i * (j + 1) + j) % 12] : next(&seed);
    fields(0x13000000u, 0x93400000u, 1);
    fields(0x33000000u, 0xb3400000u, 1);
    fields(0x33000000u, 0xb3400000u, 31);
    extracts(1, 2);
    extracts(1, 1);
    for (uint32_t ra = 3; ra <= 31; ra += 28) {
        put(0x9b200000u | 2 << 16 | ra << 10 | 1 << 5);
        put(0x9b208000u | 2 << 16 | ra << 10 | 1 << 5);
    }
    for (int o = 0; o < 4; o++)
        for (uint32_t k = 32; k < 64; k++)
            put(high[o] | 2 << 16 | k << 10 | 1 << 5);
    size_t size = (size_t)words * 8;
    uint32_t *code = mmap(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED)
        return 1;
    for (int i = 0; i < words; i++) {
        code[2 * i] = word[i];
        code[2 * i + 1] = 0xd65f03c0u;
    }
    __builtin___clear_cache((char *)code, (char *)code + size);
    if (mprotect(code, size, PROT_READ | PROT_EXEC))
        return 1;
    for (int i = 0; i < ROWS; i++)
        printf("in %llx %llx %llx %llx\n", (unsigned long long)row[i][0], (unsigned long long)row[i][1], (unsigned long long)row[i][2], (unsigned long long)row[i][3]);
    for (int i = 0; i < words; i++) {
        Fn f;
        uint32_t *at = code + 2 * i;
        memcpy(&f, &at, sizeof f);
        printf("op %x", word[i]);
        for (int j = 0; j < ROWS; j++)
            printf(" %llx", (unsigned long long)f(row[j][0], row[j][1], row[j][2], row[j][3]));
        printf("\n");
    }
    threads();
    return 0;
}
