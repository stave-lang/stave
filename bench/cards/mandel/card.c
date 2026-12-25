#include "c_rt.h"

CARD_HOT static uint64_t hot(uint32_t w, uint32_t h, uint32_t limit) {
    uint64_t total = 0;
    for (uint32_t y = 0; y < h; y++) {
        for (uint32_t x = 0; x < w; x++) {
            double cr = 2.0 * (double)x / (double)w - 1.5;
            double ci = 2.0 * (double)y / (double)h - 1.0;
            double zr = 0.0;
            double zi = 0.0;
            uint32_t n = 0;
            while (n < limit && zr * zr + zi * zi <= 4.0) {
                double t = zr * zr - zi * zi + cr;
                zi = 2.0 * zr * zi + ci;
                zr = t;
                n++;
            }
            total += (uint64_t)n;
        }
    }
    return total;
}

int main(int argc, char **argv) {
    (void)argv;
    uint32_t d = card_reps(argc, 2) > 1 ? 24u : 8u;
    write_u64(hot(d, d, 64u));
    write_char('\n');
    return 0;
}
