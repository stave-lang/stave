#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "input.h"

#define ROWS 32u
#define ROW_BYTES 64u
#define BPP 4u
#define REPS 32u

static int32_t iabs(int32_t x) {
    return x < 0 ? -x : x;
}

static unsigned char paeth(unsigned char a, unsigned char b, unsigned char c) {
    int32_t ai = (int32_t)a;
    int32_t bi = (int32_t)b;
    int32_t ci = (int32_t)c;
    int32_t p = ai + bi - ci;
    int32_t pa = iabs(p - ai);
    int32_t pb = iabs(p - bi);
    int32_t pc = iabs(p - ci);
    if (pa <= pb && pa <= pc) {
        return a;
    }
    if (pb <= pc) {
        return b;
    }
    return c;
}

static int unfilter(const unsigned char *src, unsigned char *out) {
    size_t stride = ROW_BYTES + 1;
    for (size_t y = 0; y < ROWS; y++) {
        size_t srow = y * stride;
        size_t drow = y * ROW_BYTES;
        unsigned char ftype = src[srow];
        if (ftype == 0) {
            for (size_t x = 0; x < ROW_BYTES; x++) {
                out[drow + x] = src[srow + 1 + x];
            }
        } else if (ftype == 1) {
            for (size_t x = 0; x < ROW_BYTES; x++) {
                unsigned char a = x >= BPP ? out[drow + x - BPP] : 0;
                out[drow + x] = (unsigned char)(src[srow + 1 + x] + a);
            }
        } else if (ftype == 2) {
            for (size_t x = 0; x < ROW_BYTES; x++) {
                unsigned char b = y > 0 ? out[drow - ROW_BYTES + x] : 0;
                out[drow + x] = (unsigned char)(src[srow + 1 + x] + b);
            }
        } else if (ftype == 3) {
            for (size_t x = 0; x < ROW_BYTES; x++) {
                unsigned char a = x >= BPP ? out[drow + x - BPP] : 0;
                unsigned char b = y > 0 ? out[drow - ROW_BYTES + x] : 0;
                unsigned char avg = (unsigned char)(((uint32_t)a + (uint32_t)b) >> 1);
                out[drow + x] = (unsigned char)(src[srow + 1 + x] + avg);
            }
        } else if (ftype == 4) {
            for (size_t x = 0; x < ROW_BYTES; x++) {
                unsigned char a = x >= BPP ? out[drow + x - BPP] : 0;
                unsigned char b = y > 0 ? out[drow - ROW_BYTES + x] : 0;
                unsigned char c = (y > 0 && x >= BPP) ? out[drow - ROW_BYTES + x - BPP] : 0;
                out[drow + x] = (unsigned char)(src[srow + 1 + x] + paeth(a, b, c));
            }
        } else {
            return 0;
        }
    }
    return 1;
}

static uint64_t fnv1a(uint64_t h0, const unsigned char *data, size_t len) {
    uint64_t h = h0;
    for (size_t i = 0; i < len; i++) {
        h = (h ^ (uint64_t)data[i]) * UINT64_C(1099511628211);
    }
    return h;
}

int main(void) {
    unsigned char out[2048];
    uint64_t h = UINT64_C(14695981039346656037);
    for (size_t r = 0; r < REPS; r++) {
        if (!unfilter(INPUT, out)) {
            return 1;
        }
        h = fnv1a(h, out, 2048);
    }
    printf("%llu\n", (unsigned long long)h);
    return 0;
}
