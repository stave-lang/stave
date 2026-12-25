#include "c_rt.h"

static void step(const uint8_t *a, uint8_t *b, size_t w, size_t h) {
    for (size_t y = 1; y + 1 < h; y++) {
        for (size_t x = 1; x + 1 < w; x++) {
            uint8_t n = (uint8_t)(
                a[(y - 1) * w + (x - 1)]
                + a[(y - 1) * w + x]
                + a[(y - 1) * w + (x + 1)]
                + a[y * w + (x - 1)]
                + a[y * w + (x + 1)]
                + a[(y + 1) * w + (x - 1)]
                + a[(y + 1) * w + x]
                + a[(y + 1) * w + (x + 1)]
            );
            b[y * w + x] = (n == 3u || (n == 2u && a[y * w + x] == 1u)) ? 1u : 0u;
        }
    }
}

CARD_HOT static uint64_t hot(uint8_t *a, uint8_t *b, size_t w, size_t h, uint32_t reps) {
    for (uint32_t r = 0; r < reps; r++) {
        step(a, b, w, h);
        step(b, a, w, h);
    }
    uint64_t sum = 0;
    for (size_t i = 0; i < w * h; i++) {
        sum = sum * 31u + (uint64_t)a[i];
    }
    return sum;
}

int main(int argc, char **argv) {
    (void)argv;
    const size_t w = 32;
    static uint8_t a[1024];
    static uint8_t b[1024];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < w * w; i++) {
        s = card_next(s);
        a[i] = (uint8_t)((s >> 40) & 1u);
    }
    uint32_t reps = (uint32_t)card_reps(argc, 4);
    write_u64(hot(a, b, w, w, reps));
    write_char('\n');
    return 0;
}
