#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "input.h"

#define REPS 128u

static int in_range(unsigned char x, unsigned char lo, unsigned char hi) {
    return x >= lo && x <= hi;
}

static int valid_utf8(const unsigned char *xs, size_t n) {
    size_t i = 0;
    while (i < n) {
        unsigned char b = xs[i];
        if (b < 0x80u) {
            i++;
            continue;
        }
        size_t need = in_range(b, 0xc2u, 0xdfu) ? 1u : in_range(b, 0xe0u, 0xefu) ? 2u : in_range(b, 0xf0u, 0xf4u) ? 3u : 0u;
        if (need == 0 || i + need >= n) {
            return 0;
        }
        unsigned char lo = b == 0xe0u ? 0xa0u : b == 0xf0u ? 0x90u : 0x80u;
        unsigned char hi = b == 0xedu ? 0x9fu : b == 0xf4u ? 0x8fu : 0xbfu;
        if (!in_range(xs[i + 1], lo, hi)) {
            return 0;
        }
        for (size_t k = 2; k <= need; k++) {
            if (!in_range(xs[i + k], 0x80u, 0xbfu)) {
                return 0;
            }
        }
        i += need + 1;
    }
    return 1;
}

int main(void) {
    unsigned char buf[2048];
    for (size_t i = 0; i < 2048; i++) {
        buf[i] = INPUT[i];
    }
    uint64_t h = UINT64_C(14695981039346656037);
    for (size_t r = 0; r < REPS; r++) {
        size_t at = (r * 7919u) % 2048u;
        unsigned char was = buf[at];
        if (r % 3 == 0) {
            buf[at] = 0xffu;
        }
        uint64_t v = valid_utf8(buf, 2048) ? 1u : 0u;
        h = (h ^ v) * UINT64_C(1099511628211);
        buf[at] = was;
    }
    printf("%llu\n", (unsigned long long)h);
    return 0;
}
