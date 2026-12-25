#include "c_rt.h"

static uint32_t min3(uint32_t a, uint32_t b, uint32_t c) {
    uint32_t m = a < b ? a : b;
    return m < c ? m : c;
}

CARD_HOT static uint64_t hot(const uint8_t *a, size_t na, const uint8_t *b, size_t nb, uint32_t *row, uint32_t reps) {
    uint64_t h = 0;
    for (uint32_t r = 0; r < reps; r++) {
        for (size_t j = 0; j <= nb; j++) {
            row[j] = (uint32_t)j;
        }
        for (size_t i = 0; i < na; i++) {
            uint32_t diag = row[0];
            row[0] = (uint32_t)(i + 1);
            for (size_t j = 0; j < nb; j++) {
                uint32_t up = row[j + 1];
                uint32_t cost = a[i] == b[j] ? 0u : 1u;
                row[j + 1] = min3(up + 1u, row[j] + 1u, diag + cost);
                diag = up;
            }
        }
        h = h * 31u + (uint64_t)row[nb];
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint8_t a[64];
    static uint8_t b[64];
    static uint32_t row[65];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 64; i++) {
        s = card_next(s);
        a[i] = (uint8_t)((s >> 40) & 3u);
        b[i] = (uint8_t)((s >> 20) & 3u);
    }
    uint32_t reps = (uint32_t)card_reps(argc, 2);
    write_u64(hot(a, 64, b, 64, row, reps));
    write_char('\n');
    return 0;
}
