#include "c_rt.h"

#define PAGE_SIZE 256u
#define NUM_KEYS 16u

static void make_crc_table(uint32_t tbl[256]) {
    for (size_t i = 0; i < 256; i++) {
        uint32_t c = (uint32_t)i;
        for (size_t b = 0; b < 8; b++) {
            c = (c & 1u) ? (0xedb88320u ^ (c >> 1)) : (c >> 1);
        }
        tbl[i] = c;
    }
}

static uint32_t crc32_update(const uint32_t tbl[256], const uint8_t *data, size_t n) {
    uint32_t c = 0xffffffffu;
    for (size_t i = 0; i < n; i++) {
        c = tbl[(c ^ data[i]) & 0xffu] ^ (c >> 8);
    }
    return ~c;
}

static uint16_t ld16(const uint8_t *b, size_t off) {
    return (uint16_t)((uint16_t)b[off] | ((uint16_t)b[off + 1] << 8));
}

static int cmp_bytes(const uint8_t *a, size_t al, const uint8_t *b, size_t bl) {
    size_t n = al < bl ? al : bl;
    for (size_t i = 0; i < n; i++) {
        if (a[i] != b[i]) {
            return a[i] < b[i] ? -1 : 1;
        }
    }
    if (al < bl) return -1;
    if (al > bl) return 1;
    return 0;
}

static size_t leaf_find_slot(const uint8_t *page, const uint8_t *key, size_t klen, int *found) {
    size_t count = (size_t)ld16(page, 2);
    size_t lo = 0;
    size_t hi = count;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2u;
        size_t off = (size_t)ld16(page, 16 + mid * 2);
        size_t kl = (size_t)ld16(page, off);
        int c = cmp_bytes(page + off + 4, kl, key, klen);
        if (c == 0) {
            *found = 1;
            return mid;
        } else if (c < 0) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    *found = 0;
    return lo;
}

CARD_HOT static uint64_t hot(const uint8_t *page, size_t plen, const uint32_t tbl[256], uint32_t reps) {
    uint64_t h = 14695981039346656037ull;
    uint8_t q[4];
    for (uint32_t r = 0; r < reps; r++) {
        uint32_t crc = crc32_update(tbl, page, plen);
        h = (h ^ (uint64_t)crc) * 1099511628211ull;
        for (size_t k = 0; k < NUM_KEYS; k++) {
            uint32_t v = ((uint32_t)k + (r & 3u)) * 2u;
            q[0] = 107u;
            q[1] = (uint8_t)(48u + (v / 10u));
            q[2] = (uint8_t)(48u + (v % 10u));
            q[3] = 0u;
            int found = 0;
            size_t slot = leaf_find_slot(page, q, 4, &found);
            h = (h ^ ((uint64_t)slot * 2u + (uint64_t)(found ? 1u : 0u))) * 1099511628211ull;
        }
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint32_t tbl[256];
    make_crc_table(tbl);
    static uint8_t page[PAGE_SIZE];
    page[0] = 1u;
    page[2] = (uint8_t)NUM_KEYS;
    size_t pos = 64;
    for (size_t k = 0; k < NUM_KEYS; k++) {
        uint32_t v = (uint32_t)k * 2u;
        page[16 + k * 2] = (uint8_t)pos;
        page[17 + k * 2] = (uint8_t)(pos >> 8);
        page[pos] = 4u;
        page[pos + 1] = 0u;
        page[pos + 2] = 4u;
        page[pos + 3] = 0u;
        page[pos + 4] = 107u;
        page[pos + 5] = (uint8_t)(48u + (v / 10u));
        page[pos + 6] = (uint8_t)(48u + (v % 10u));
        page[pos + 7] = 0u;
        page[pos + 8] = 118u;
        page[pos + 9] = (uint8_t)(k + 1u);
        page[pos + 10] = (uint8_t)(k * 3u);
        page[pos + 11] = 90u;
        pos += 12;
    }
    uint32_t reps = (uint32_t)card_reps(argc, 8);
    write_u64(hot(page, PAGE_SIZE, tbl, reps));
    write_char('\n');
    return 0;
}
