#include "c_rt.h"

#define H_BITS 512u
#define H_MASK 511u
#define W_SIZE 256u
#define W_MASK 255u
#define MIN_MATCH 3u
#define MAX_MATCH 64u

static size_t hash3(const uint8_t *src, size_t pos) {
    return (((size_t)src[pos] << 10) ^ ((size_t)src[pos + 1] << 5) ^ (size_t)src[pos + 2]) & H_MASK;
}

static size_t match_len(const uint8_t *src, size_t p1, size_t p2, size_t limit) {
    size_t k = 0;
    while (k < limit && src[p1 + k] == src[p2 + k]) {
        k++;
    }
    return k;
}

static uint32_t insert_pos(const uint8_t *src, size_t pos, uint32_t *head, uint32_t *prev) {
    size_t h = hash3(src, pos);
    uint32_t cand = head[h];
    prev[pos & W_MASK] = cand;
    head[h] = (uint32_t)(pos + 1u);
    return cand;
}

CARD_HOT static uint64_t hot(const uint8_t *src, size_t n, uint32_t *head, uint32_t *prev, uint32_t reps) {
    uint64_t h = 14695981039346656037ull;
    for (uint32_t r = 0; r < reps; r++) {
        uint32_t max_chain = 8u + (r & 7u);
        for (size_t i = 0; i < H_BITS; i++) head[i] = 0;
        for (size_t i = 0; i < W_SIZE; i++) prev[i] = 0;
        size_t pos = 0;
        while (pos + MIN_MATCH <= n) {
            uint32_t cand = insert_pos(src, pos, head, prev);
            size_t best_len = MIN_MATCH - 1u;
            size_t best_dist = 0;
            uint32_t rem = max_chain;
            size_t limit = (n - pos < MAX_MATCH) ? (n - pos) : MAX_MATCH;
            while (cand != 0 && rem != 0) {
                size_t cpos = (size_t)(cand - 1u);
                if (cpos >= pos || pos - cpos >= W_SIZE) {
                    break;
                }
                if (src[cpos + best_len] == src[pos + best_len] && src[cpos] == src[pos]) {
                    size_t l = match_len(src, cpos, pos, limit);
                    if (l > best_len) {
                        best_len = l;
                        best_dist = pos - cpos;
                        if (l >= limit) {
                            break;
                        }
                    }
                }
                cand = prev[cpos & W_MASK];
                rem--;
            }
            if (best_len >= MIN_MATCH) {
                h = (h ^ (uint64_t)pos) * 1099511628211ull;
                h = (h ^ ((uint64_t)best_len | ((uint64_t)best_dist << 16))) * 1099511628211ull;
                size_t end = (pos + best_len + MIN_MATCH <= n) ? (pos + best_len) : (n - MIN_MATCH + 1u);
                for (size_t k = pos + 1; k < end; k++) {
                    (void)insert_pos(src, k, head, prev);
                }
                pos += best_len;
            } else {
                h = (h ^ (uint64_t)src[pos]) * 1099511628211ull;
                pos++;
            }
        }
        while (pos < n) {
            h = (h ^ (uint64_t)src[pos]) * 1099511628211ull;
            pos++;
        }
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint8_t data[512];
    static uint32_t head[H_BITS];
    static uint32_t prev[W_SIZE];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 512; i++) {
        s = card_next(s);
        data[i] = ((i & 31u) < 20u) ? (uint8_t)(i % 13u) : (uint8_t)(s >> 40);
    }
    uint32_t reps = (uint32_t)card_reps(argc, 6);
    write_u64(hot(data, 512, head, prev, reps));
    write_char('\n');
    return 0;
}
