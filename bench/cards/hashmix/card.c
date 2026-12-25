#include "c_rt.h"

#define SLOTS 512u
#define MASK 511ull

static uint64_t mix64(uint64_t x) {
    x ^= x >> 30;
    x *= 0xBF58476D1CE4E5B9ull;
    x ^= x >> 27;
    x *= 0x94D049BB133111EBull;
    x ^= x >> 31;
    return x;
}

CARD_HOT static uint64_t hot(uint64_t *t, size_t tlen, const uint64_t *keys, const uint64_t *other, size_t n, uint32_t reps) {
    uint64_t total = 0;
    for (uint32_t r = 0; r < reps; r++) {
        for (size_t i = 0; i < tlen; i++) {
            t[i] = 0;
        }
        uint64_t fresh = 0;
        for (size_t i = 0; i < n; i++) {
            uint64_t k = keys[i] | 1ull;
            uint64_t idx = mix64(k) & MASK;
            int ins = 1;
            while (t[idx] != 0) {
                if (t[idx] == k) {
                    ins = 0;
                    break;
                }
                idx = (idx + 1ull) & MASK;
            }
            if (ins) {
                t[idx] = k;
                fresh++;
            }
        }
        uint64_t hits = 0;
        for (size_t i = 0; i < n; i++) {
            uint64_t k = ((i & 1u) == 0u) ? (keys[i] | 1ull) : (other[i] | 1ull);
            uint64_t idx = mix64(k) & MASK;
            while (t[idx] != 0) {
                if (t[idx] == k) {
                    hits++;
                    break;
                }
                idx = (idx + 1ull) & MASK;
            }
        }
        total = total * 31u + (fresh ^ (hits << 16));
    }
    return total;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint64_t keys[256];
    static uint64_t other[256];
    static uint64_t table[SLOTS];
    uint64_t s1 = 88172645463325252ull;
    uint64_t s2 = 2463534242ull;
    for (size_t i = 0; i < 256; i++) {
        s1 = card_next(s1);
        keys[i] = s1;
        s2 = card_next(s2);
        other[i] = s2;
    }
    uint32_t reps = (uint32_t)card_reps(argc, 6);
    write_u64(hot(table, SLOTS, keys, other, 256, reps));
    write_char('\n');
    return 0;
}
