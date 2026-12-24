#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "input.h"

#define REPS 32u

typedef struct {
    uint32_t t0[256];
    uint32_t t1[256];
    uint32_t t2[256];
    uint32_t t3[256];
} CrcTables;

static void init_tables(CrcTables *t) {
    for (size_t i = 0; i < 256; i++) {
        uint32_t c = (uint32_t)i;
        for (size_t k = 0; k < 8; k++) {
            if ((c & 1u) != 0) {
                c = (c >> 1) ^ 0xedb88320u;
            } else {
                c = c >> 1;
            }
        }
        t->t0[i] = c;
    }
    for (size_t i = 0; i < 256; i++) {
        uint32_t c0 = t->t0[i];
        uint32_t c1 = (c0 >> 8) ^ t->t0[c0 & 0xffu];
        uint32_t c2 = (c1 >> 8) ^ t->t0[c1 & 0xffu];
        uint32_t c3 = (c2 >> 8) ^ t->t0[c2 & 0xffu];
        t->t1[i] = c1;
        t->t2[i] = c2;
        t->t3[i] = c3;
    }
}

static uint32_t load_le32(const unsigned char *b, size_t off) {
    return (uint32_t)b[off]
        | ((uint32_t)b[off + 1] << 8)
        | ((uint32_t)b[off + 2] << 16)
        | ((uint32_t)b[off + 3] << 24);
}

static uint32_t crc32_update(uint32_t seed, const unsigned char *data, size_t len, const CrcTables *t) {
    uint32_t c = ~seed;
    size_t i = 0;
    while (i + 4 <= len) {
        uint32_t v = c ^ load_le32(data, i);
        c = t->t3[v & 0xffu]
            ^ t->t2[(v >> 8) & 0xffu]
            ^ t->t1[(v >> 16) & 0xffu]
            ^ t->t0[v >> 24];
        i += 4;
    }
    while (i < len) {
        c = (c >> 8) ^ t->t0[(c ^ (uint32_t)data[i]) & 0xffu];
        i += 1;
    }
    return ~c;
}

int main(void) {
    CrcTables tables;
    init_tables(&tables);
    uint32_t crc = 0;
    for (size_t r = 0; r < REPS; r++) {
        crc = crc32_update(crc, INPUT, INPUT_LEN, &tables);
    }
    printf("%u\n", (unsigned)crc);
    return 0;
}
