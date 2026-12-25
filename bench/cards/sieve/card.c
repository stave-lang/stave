#include "c_rt.h"

CARD_HOT static uint64_t hot(uint8_t *f, size_t n, uint32_t reps) {
    uint64_t total = 0;
    for (uint32_t r = 0; r < reps; r++) {
        for (size_t i = 0; i < n; i++) {
            f[i] = 0;
        }
        f[0] = 1;
        f[1] = 1;
        for (size_t i = 2; i * i < n; i++) {
            if (f[i] == 0) {
                for (size_t j = i * i; j < n; j += i) {
                    f[j] = 1;
                }
            }
        }
        uint64_t h = 14695981039346656037ull;
        uint64_t last = 2;
        for (size_t k = 3; k < n; k++) {
            if (f[k] == 0) {
                uint64_t p = (uint64_t)k;
                h = (h ^ (p - last)) * 1099511628211ull;
                last = p;
            }
        }
        total ^= h;
    }
    return total;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint8_t flags[2048];
    uint32_t reps = (uint32_t)card_reps(argc, 4);
    write_u64(hot(flags, 2048, reps));
    write_char('\n');
    return 0;
}
