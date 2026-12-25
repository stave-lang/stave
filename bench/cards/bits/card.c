#include "c_rt.h"

typedef struct {
    const uint8_t *buf;
    size_t len;
    size_t pos;
    uint64_t acc;
    uint32_t n;
} Bits;

static void refill(Bits *b) {
    while (b->n <= 56u && b->pos < b->len) {
        b->acc |= (uint64_t)b->buf[b->pos] << b->n;
        b->pos++;
        b->n += 8u;
    }
}

static uint32_t take(Bits *b, uint32_t k) {
    if (b->n < k) {
        refill(b);
    }
    uint32_t v = (uint32_t)(b->acc & ((1ull << (k & 63u)) - 1ull));
    b->acc >>= (k & 63u);
    b->n -= k;
    return v;
}

CARD_HOT static uint64_t hot(const uint8_t *xs, size_t len, uint32_t reps) {
    uint64_t h = 0;
    for (uint32_t r = 0; r < reps; r++) {
        Bits b = { xs, len, 0, 0, 0 };
        uint64_t s = 0;
        for (uint32_t i = 0; i < 512; i++) {
            uint32_t k = take(&b, 4u);
            uint32_t v = take(&b, k + 1u);
            s = (s ^ (uint64_t)v) * 1099511628211ull;
        }
        h = h * 31u + s;
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint8_t xs[2048];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 2048; i++) {
        s = card_next(s);
        xs[i] = (uint8_t)(s >> 40);
    }
    uint32_t reps = (uint32_t)card_reps(argc, 6);
    write_u64(hot(xs, 2048, reps));
    write_char('\n');
    return 0;
}
