#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "input.h"

#define REPS 16u
#define H_BITS 4096u
#define H_MASK 4095u
#define W_SIZE 2048u
#define W_MASK 2047u
#define MIN_MATCH 3u
#define MAX_MATCH 258u

static size_t hash3(const unsigned char *src, size_t pos) {
    size_t b0 = (size_t)src[pos];
    size_t b1 = (size_t)src[pos + 1];
    size_t b2 = (size_t)src[pos + 2];
    return ((b0 << 10) ^ (b1 << 5) ^ b2) & H_MASK;
}

static size_t match_len(const unsigned char *src, size_t p1, size_t p2, size_t limit) {
    size_t k = 0;
    while (k < limit && src[p1 + k] == src[p2 + k]) {
        k++;
    }
    return k;
}

static uint32_t insert_pos(const unsigned char *src, size_t pos, uint32_t *head, uint32_t *prev) {
    size_t h = hash3(src, pos);
    uint32_t cand = head[h];
    prev[pos & W_MASK] = cand;
    head[h] = (uint32_t)(pos + 1);
    return cand;
}

static uint64_t deflate_match(const unsigned char *src, size_t n, uint32_t *head, size_t head_len, uint32_t *prev, size_t prev_len, uint32_t max_chain, uint64_t h0) {
    for (size_t i = 0; i < head_len; i++) {
        head[i] = 0;
    }
    for (size_t i = 0; i < prev_len; i++) {
        prev[i] = 0;
    }
    uint64_t h = h0;
    size_t pos = 0;
    while (pos + MIN_MATCH <= n) {
        uint32_t cand = insert_pos(src, pos, head, prev);
        size_t best_len = MIN_MATCH - 1;
        size_t best_dist = 0;
        uint32_t rem = max_chain;
        size_t limit = (n - pos < MAX_MATCH) ? (n - pos) : MAX_MATCH;
        while (cand != 0 && rem != 0) {
            size_t cpos = (size_t)(cand - 1);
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
            h = (h ^ (uint64_t)pos) * UINT64_C(1099511628211);
            h = (h ^ ((uint64_t)best_len | ((uint64_t)best_dist << 16))) * UINT64_C(1099511628211);
            size_t end = (pos + best_len + MIN_MATCH <= n) ? (pos + best_len) : (n - MIN_MATCH + 1);
            for (size_t k = pos + 1; k < end; k++) {
                (void)insert_pos(src, k, head, prev);
            }
            pos += best_len;
        } else {
            h = (h ^ (uint64_t)src[pos]) * UINT64_C(1099511628211);
            pos++;
        }
    }
    while (pos < n) {
        h = (h ^ (uint64_t)src[pos]) * UINT64_C(1099511628211);
        pos++;
    }
    return h;
}

int main(void) {
    uint32_t head[H_BITS];
    uint32_t prev[W_SIZE];
    uint64_t h = UINT64_C(14695981039346656037);
    for (size_t r = 0; r < REPS; r++) {
        uint32_t max_chain = 16u + ((uint32_t)r & 15u);
        h = deflate_match(INPUT, INPUT_LEN, head, H_BITS, prev, W_SIZE, max_chain, h);
    }
    printf("%llu\n", (unsigned long long)h);
    return 0;
}
