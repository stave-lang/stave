#include "c_rt.h"

static void sift(uint32_t *xs, size_t start, size_t end) {
    size_t root = start;
    while (root * 2 + 1 < end) {
        size_t child = root * 2 + 1;
        if (child + 1 < end && xs[child] < xs[child + 1]) {
            child++;
        }
        if (xs[root] >= xs[child]) {
            return;
        }
        uint32_t t = xs[root];
        xs[root] = xs[child];
        xs[child] = t;
        root = child;
    }
}

CARD_HOT static uint64_t hot(uint32_t *a, size_t n, uint32_t *b, size_t m, uint32_t reps) {
    uint64_t h = 0;
    uint64_t s = 88172645463325252ull;
    for (uint32_t r = 0; r < reps; r++) {
        for (size_t i = 0; i < n; i++) {
            s = card_next(s);
            a[i] = (uint32_t)(s >> 32);
        }
        size_t i = n / 2;
        while (i > 0) {
            i--;
            sift(a, i, n);
        }
        size_t e = n;
        while (e > 1) {
            e--;
            uint32_t t = a[0];
            a[0] = a[e];
            a[e] = t;
            sift(a, 0, e);
        }
        for (size_t k = 0; k < m; k++) {
            s = card_next(s);
            b[k] = (uint32_t)(s >> 32);
        }
        for (size_t k = 1; k < m; k++) {
            uint32_t x = b[k];
            size_t j = k;
            while (j > 0 && b[j - 1] > x) {
                b[j] = b[j - 1];
                j--;
            }
            b[j] = x;
        }
        h = h * 31u + (uint64_t)a[77] + (uint64_t)b[31];
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint32_t xs[256];
    static uint32_t ys[64];
    uint32_t reps = (uint32_t)card_reps(argc, 2);
    write_u64(hot(xs, 256, ys, 64, reps));
    write_char('\n');
    return 0;
}
