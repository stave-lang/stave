#include "c_rt.h"

static int valid_utf8(const uint8_t *xs, size_t n) {
    size_t i = 0;
    while (i < n) {
        uint8_t b0 = xs[i];
        if (b0 < 0x80u) {
            i += 1;
        } else if ((b0 & 0xe0u) == 0xc0u) {
            if (i + 1 >= n || b0 < 0xc2u || (xs[i + 1] & 0xc0u) != 0x80u) return 0;
            i += 2;
        } else if ((b0 & 0xf0u) == 0xe0u) {
            if (i + 2 >= n) return 0;
            uint8_t b1 = xs[i + 1], b2 = xs[i + 2];
            if ((b1 & 0xc0u) != 0x80u || (b2 & 0xc0u) != 0x80u) return 0;
            if (b0 == 0xe0u && b1 < 0xa0u) return 0;
            if (b0 == 0xedu && b1 >= 0xa0u) return 0;
            i += 3;
        } else if ((b0 & 0xf8u) == 0xf0u) {
            if (i + 3 >= n) return 0;
            uint8_t b1 = xs[i + 1], b2 = xs[i + 2], b3 = xs[i + 3];
            if ((b1 & 0xc0u) != 0x80u || (b2 & 0xc0u) != 0x80u || (b3 & 0xc0u) != 0x80u) return 0;
            if (b0 == 0xf0u && b1 < 0x90u) return 0;
            if (b0 > 0xf4u || (b0 == 0xf4u && b1 >= 0x90u)) return 0;
            i += 4;
        } else {
            return 0;
        }
    }
    return 1;
}

CARD_HOT static uint64_t hot(uint8_t *buf, size_t n, uint32_t reps) {
    uint64_t h = 14695981039346656037ull;
    for (uint32_t r = 0; r < reps; r++) {
        size_t at = ((size_t)r * 7919u) % n;
        uint8_t was = buf[at];
        if (r % 3u == 0u) {
            buf[at] = 0xffu;
        }
        uint64_t v = valid_utf8(buf, n) ? 1ull : 0ull;
        h = (h ^ v) * 1099511628211ull;
        buf[at] = was;
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint8_t buf[512];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 512; i++) {
        s = card_next(s);
        buf[i] = (uint8_t)(32u + ((s >> 40) % 94u));
    }
    uint32_t reps = (uint32_t)card_reps(argc, 40);
    write_u64(hot(buf, 512, reps));
    write_char('\n');
    return 0;
}
