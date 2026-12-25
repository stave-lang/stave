#include "c_rt.h"

CARD_HOT static uint64_t hot(const uint8_t *t, size_t n, uint32_t reps) {
    uint64_t h = 0;
    for (uint32_t r = 0; r < reps; r++) {
        uint64_t sum = 0;
        size_t i = 0;
        while (i < n) {
            uint64_t v = 0;
            while (i < n && t[i] >= 48 && t[i] <= 57) {
                v = v * 10u + (uint64_t)(t[i] - 48);
                i++;
            }
            sum += v;
            i++;
        }
        h = h * 31u + sum;
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint8_t t[2048];
    size_t len = 0;
    uint64_t s = 88172645463325252ull;
    for (uint32_t i = 0; i < 128; i++) {
        s = card_next(s);
        uint64_t x = (s >> 34) % 1000000u;
        uint8_t d[8];
        size_t n = 0;
        while (x > 0) {
            d[n++] = (uint8_t)(48u + (x % 10u));
            x /= 10u;
        }
        while (n > 0) {
            t[len++] = d[--n];
        }
        t[len++] = 32u;
    }
    uint32_t reps = (uint32_t)card_reps(argc, 12);
    write_u64(hot(t, len, reps));
    write_char('\n');
    return 0;
}
