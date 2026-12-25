#include "c_rt.h"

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
            c = (c & 1u) ? ((c >> 1) ^ 0xedb88320u) : (c >> 1);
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

static uint32_t load_le32(const uint8_t *b, size_t off) {
    return (uint32_t)b[off]
        | ((uint32_t)b[off + 1] << 8)
        | ((uint32_t)b[off + 2] << 16)
        | ((uint32_t)b[off + 3] << 24);
}

CARD_HOT static uint64_t hot(const uint8_t *data, size_t len, const CrcTables *t, uint32_t reps) {
    uint32_t crc = 0;
    for (uint32_t r = 0; r < reps; r++) {
        uint32_t c = ~crc;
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
            c = (c >> 8) ^ t->t0[(c ^ data[i]) & 0xffu];
            i++;
        }
        crc = ~c;
    }
    return (uint64_t)crc;
}

int main(int argc, char **argv) {
    (void)argv;
    static CrcTables tables;
    static uint8_t data[512];
    init_tables(&tables);
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 512; i++) {
        s = card_next(s);
        data[i] = (uint8_t)(s >> 40);
    }
    uint32_t reps = (uint32_t)card_reps(argc, 24);
    write_u64(hot(data, 512, &tables, reps));
    write_char('\n');
    return 0;
}
