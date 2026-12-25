#include "c_rt.h"

static uint32_t le32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint32_t be32(const uint8_t *p) {
    return (uint32_t)p[3] | ((uint32_t)p[2] << 8) | ((uint32_t)p[1] << 16) | ((uint32_t)p[0] << 24);
}

CARD_HOT static uint64_t hot(const uint8_t *xs, size_t n, uint32_t reps) {
    uint64_t h = 0;
    for (uint32_t r = 0; r < reps; r++) {
        uint64_t s = 0;
        for (size_t i = 0; i + 8 <= n; i += 8) {
            s = (s ^ (uint64_t)le32(xs + i)) * 1099511628211ull;
            s = card_rotl64(s, 5u) + (uint64_t)be32(xs + i + 4);
        }
        h = h * 31u + s;
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint8_t xs[512];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 512; i++) {
        s = card_next(s);
        xs[i] = (uint8_t)(s >> 40);
    }
    uint32_t reps = (uint32_t)card_reps(argc, 64);
    write_u64(hot(xs, 512, reps));
    write_char('\n');
    return 0;
}
