#include "c_rt.h"

typedef struct {
    uint64_t key;
    uint32_t next;
    uint32_t hits;
} Node;

#define NONE 0xffffffffu

CARD_HOT static uint64_t hot(uint32_t *heads, size_t hlen, Node *nodes, size_t *nlen, const uint64_t *keys, size_t klen, uint32_t reps) {
    size_t mask = hlen - 1u;
    uint64_t total = 0;
    for (uint32_t r = 0; r < reps; r++) {
        for (size_t i = 0; i < klen; i++) {
            uint64_t key = keys[i];
            size_t h = (size_t)((key * 0x9E3779B97F4A7C15ull) >> 32) & mask;
            uint32_t idx = heads[h];
            int found = 0;
            uint32_t res = 1;
            while (idx != NONE) {
                if (nodes[idx].key == key) {
                    nodes[idx].hits++;
                    res = nodes[idx].hits;
                    found = 1;
                    break;
                }
                idx = nodes[idx].next;
            }
            if (!found) {
                uint32_t at = (uint32_t)(*nlen);
                nodes[*nlen].key = key;
                nodes[*nlen].next = heads[h];
                nodes[*nlen].hits = 1u;
                (*nlen)++;
                heads[h] = at;
            }
            total = total * 31u + (uint64_t)res;
        }
    }
    return total;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint32_t heads[128];
    static Node nodes[512];
    static uint64_t keys[256];
    for (size_t i = 0; i < 128; i++) {
        heads[i] = NONE;
    }
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 256; i++) {
        s = card_next(s);
        keys[i] = (s >> 40) & 511ull;
    }
    size_t nlen = 0;
    uint32_t reps = (uint32_t)card_reps(argc, 6);
    write_u64(hot(heads, 128, nodes, &nlen, keys, 256, reps));
    write_char('\n');
    return 0;
}
