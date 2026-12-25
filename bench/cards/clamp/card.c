#include "c_rt.h"

CARD_HOT static uint64_t hot(uint8_t *out, const int32_t *xs, size_t n, uint32_t reps) {
    uint64_t h = 0;
    for (uint32_t r = 0; r < reps; r++) {
        for (size_t i = 0; i < n; i++) {
            int32_t v = (int32_t)((uint32_t)xs[i] + 128u);
            if (v < 0) {
                v = 0;
            } else if (v > 255) {
                v = 255;
            }
            out[i] = (uint8_t)v;
        }
        h = h * 31u + (uint64_t)out[(size_t)r & (n - 1u)];
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static int32_t xs[256];
    static uint8_t out[256];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 256; i++) {
        s = card_next(s);
        xs[i] = (int32_t)(((s >> 40) & 1023u) - 512u);
    }
    uint32_t reps = (uint32_t)card_reps(argc, 25);
    write_u64(hot(out, xs, 256, reps));
    write_char('\n');
    return 0;
}
