#include "c_rt.h"

#define ROWS 16u
#define ROW_BYTES 32u
#define BPP 4u

static int32_t iabs32(int32_t v) {
    return v < 0 ? -v : v;
}

static uint8_t paeth(uint8_t a, uint8_t b, uint8_t c) {
    int32_t ai = (int32_t)a;
    int32_t bi = (int32_t)b;
    int32_t ci = (int32_t)c;
    int32_t p = ai + bi - ci;
    int32_t pa = iabs32(p - ai);
    int32_t pb = iabs32(p - bi);
    int32_t pc = iabs32(p - ci);
    if (pa <= pb && pa <= pc) return a;
    if (pb <= pc) return b;
    return c;
}

CARD_HOT static uint64_t hot(const uint8_t *src, uint8_t *out, size_t olen, uint32_t reps) {
    size_t stride = ROW_BYTES + 1u;
    uint64_t h = 14695981039346656037ull;
    for (uint32_t r = 0; r < reps; r++) {
        for (size_t y = 0; y < ROWS; y++) {
            size_t srow = y * stride;
            size_t drow = y * ROW_BYTES;
            uint8_t ftype = src[srow];
            if (ftype == 0u) {
                for (size_t x = 0; x < ROW_BYTES; x++) {
                    out[drow + x] = src[srow + 1 + x];
                }
            } else if (ftype == 1u) {
                for (size_t x = 0; x < ROW_BYTES; x++) {
                    uint8_t a = x >= BPP ? out[drow + x - BPP] : 0u;
                    out[drow + x] = (uint8_t)(src[srow + 1 + x] + a);
                }
            } else if (ftype == 2u) {
                for (size_t x = 0; x < ROW_BYTES; x++) {
                    uint8_t b = y > 0 ? out[drow - ROW_BYTES + x] : 0u;
                    out[drow + x] = (uint8_t)(src[srow + 1 + x] + b);
                }
            } else if (ftype == 3u) {
                for (size_t x = 0; x < ROW_BYTES; x++) {
                    uint8_t a = x >= BPP ? out[drow + x - BPP] : 0u;
                    uint8_t b = y > 0 ? out[drow - ROW_BYTES + x] : 0u;
                    uint8_t avg = (uint8_t)(((uint32_t)a + (uint32_t)b) >> 1);
                    out[drow + x] = (uint8_t)(src[srow + 1 + x] + avg);
                }
            } else {
                for (size_t x = 0; x < ROW_BYTES; x++) {
                    uint8_t a = x >= BPP ? out[drow + x - BPP] : 0u;
                    uint8_t b = y > 0 ? out[drow - ROW_BYTES + x] : 0u;
                    uint8_t c = (y > 0 && x >= BPP) ? out[drow - ROW_BYTES + x - BPP] : 0u;
                    out[drow + x] = (uint8_t)(src[srow + 1 + x] + paeth(a, b, c));
                }
            }
        }
        for (size_t i = 0; i < olen; i++) {
            h = (h ^ (uint64_t)out[i]) * 1099511628211ull;
        }
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint8_t src[528];
    static uint8_t out[512];
    uint64_t s = 88172645463325252ull;
    size_t stride = ROW_BYTES + 1u;
    for (size_t y = 0; y < ROWS; y++) {
        src[y * stride] = (uint8_t)(y % 5u);
        for (size_t x = 0; x < ROW_BYTES; x++) {
            s = card_next(s);
            src[y * stride + 1 + x] = (uint8_t)(s >> 40);
        }
    }
    uint32_t reps = (uint32_t)card_reps(argc, 10);
    write_u64(hot(src, out, 512, reps));
    write_char('\n');
    return 0;
}
