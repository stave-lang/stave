#include "c_rt.h"

CARD_HOT static uint64_t hot(uint32_t *xs, size_t n, const uint32_t lim[4], uint32_t reps) {
    uint64_t h = 0;
    for (uint32_t r = 0; r < reps; r++) {
        uint32_t k = r * 77u;
        int add = (r & 1u) == 0u;
        uint32_t c = 0;
        for (size_t i = 0; i < n; i++) {
            if (add) {
                xs[i] += k;
            } else {
                xs[i] ^= k;
            }
            if (xs[i] > lim[2]) {
                c++;
            }
        }
        h = h * 31u + (uint64_t)c;
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint32_t xs[256];
    static const uint32_t lim[4] = {1u, 2u, 3000000000u, 4u};
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 256; i++) {
        s = card_next(s);
        xs[i] = (uint32_t)(s >> 32);
    }
    uint32_t reps = (uint32_t)card_reps(argc, 25);
    write_u64(hot(xs, 256, lim, reps));
    write_char('\n');
    return 0;
}
