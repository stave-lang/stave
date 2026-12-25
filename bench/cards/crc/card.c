#include "c_rt.h"

static void make_table(uint32_t t[256]) {
    for (size_t i = 0; i < 256; i++) {
        uint32_t c = (uint32_t)i;
        for (uint32_t k = 0; k < 8; k++) {
            c = (c & 1u) ? ((c >> 1) ^ 0xEDB88320u) : (c >> 1);
        }
        t[i] = c;
    }
}

CARD_HOT static uint64_t hot(const uint32_t t[256], const uint8_t *xs, size_t n, uint32_t reps) {
    uint64_t h = 0;
    for (uint32_t r = 0; r < reps; r++) {
        uint32_t c = 0xffffffffu;
        for (size_t i = 0; i < n; i++) {
            c = t[(c ^ xs[i]) & 255u] ^ (c >> 8);
        }
        h = h * 31u + (uint64_t)(~c);
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint8_t xs[512];
    static uint32_t t[256];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 512; i++) {
        s = card_next(s);
        xs[i] = (uint8_t)(s >> 40);
    }
    make_table(t);
    uint32_t reps = (uint32_t)card_reps(argc, 16);
    write_u64(hot(t, xs, 512, reps));
    write_char('\n');
    return 0;
}
