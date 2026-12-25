#include "c_rt.h"

static uint8_t class_of(uint8_t b) {
    if (b == 32 || b == 10 || b == 9) return 0;
    if (b == 40 || b == 41 || b == 123 || b == 125 || b == 59 || b == 44) return 3;
    if (b == 43 || b == 45 || b == 42 || b == 47 || b == 61 || b == 60 || b == 62) return 4;
    if (b >= 48 && b <= 57) return 1;
    if ((b >= 97 && b <= 122) || (b >= 65 && b <= 90) || b == 95) return 2;
    return 5;
}

CARD_HOT static uint64_t hot(const uint8_t *src, size_t n, uint32_t counts[8], uint32_t reps) {
    uint64_t total = 0;
    for (uint32_t r = 0; r < reps; r++) {
        size_t i = 0;
        uint64_t h = 0;
        while (i < n) {
            uint8_t c = class_of(src[i]);
            size_t start = i;
            i++;
            if (c == 1 || c == 2) {
                while (i < n) {
                    uint8_t d = class_of(src[i]);
                    if (d != 1 && d != 2) {
                        break;
                    }
                    i++;
                }
            }
            counts[c]++;
            h = h * 31u + (uint64_t)(i - start);
        }
        total = total * 31u + h;
    }
    return total ^ (uint64_t)counts[2];
}

int main(int argc, char **argv) {
    (void)argv;
    static const char pat[] = "let abc_1 = foo(x, 42) + bar{y; z} * 1337 - q / 9;\n";
    size_t plen = sizeof(pat) - 1;
    static uint8_t src[512];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 512; i++) {
        s = card_next(s);
        src[i] = (uint8_t)pat[(s >> 40) % plen];
    }
    uint32_t counts[8] = {0};
    uint32_t reps = (uint32_t)card_reps(argc, 6);
    write_u64(hot(src, 512, counts, reps));
    write_char('\n');
    return 0;
}
