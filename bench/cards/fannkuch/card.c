#include "c_rt.h"

CARD_HOT static uint64_t hot(size_t n) {
    uint8_t p[16] = {0};
    uint8_t q[16] = {0};
    uint8_t c[16] = {0};
    for (size_t i = 0; i < n; i++) {
        p[i] = (uint8_t)i;
    }
    int32_t sum = 0;
    uint32_t best = 0;
    size_t r = n;
    int odd = 0;
    for (;;) {
        while (r != 1) {
            c[r - 1] = (uint8_t)r;
            r--;
        }
        for (size_t i = 0; i < n; i++) {
            q[i] = p[i];
        }
        uint32_t flips = 0;
        size_t k = q[0];
        while (k != 0) {
            size_t i = 0;
            size_t j = k;
            while (i < j) {
                uint8_t t = q[i];
                q[i] = q[j];
                q[j] = t;
                i++;
                j--;
            }
            flips++;
            k = q[0];
        }
        if (flips > best) {
            best = flips;
        }
        if (odd) {
            sum = (int32_t)((uint32_t)sum - flips);
        } else {
            sum = (int32_t)((uint32_t)sum + flips);
        }
        for (;;) {
            if (r == n) {
                return ((uint64_t)(uint32_t)sum << 32) | (uint64_t)best;
            }
            uint8_t first = p[0];
            for (size_t i = 0; i < r; i++) {
                p[i] = p[i + 1];
            }
            p[r] = first;
            c[r]--;
            if (c[r] > 0) {
                break;
            }
            r++;
        }
        odd = !odd;
    }
}

int main(int argc, char **argv) {
    (void)argv;
    size_t n = card_reps(argc, 2) > 1 ? 6 : 4;
    write_u64(hot(n));
    write_char('\n');
    return 0;
}
