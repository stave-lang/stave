#include "c_rt.h"

typedef struct {
    size_t pos;
    uint64_t bits;
    uint32_t nbits;
    int eof;
} BitReader;

typedef struct {
    uint16_t counts[16];
    uint16_t symbols[288];
} HuffTable;

static void fill_bits(BitReader *br, const uint8_t *src, size_t len) {
    while (br->nbits <= 56u && br->pos < len) {
        br->bits |= (uint64_t)src[br->pos] << br->nbits;
        br->pos++;
        br->nbits += 8u;
    }
}

static uint32_t read_bit(BitReader *br, const uint8_t *src, size_t len) {
    if (br->nbits == 0u) {
        fill_bits(br, src, len);
    }
    if (br->nbits == 0u) {
        br->eof = 1;
        return 0u;
    }
    uint32_t v = (uint32_t)(br->bits & 1ull);
    br->bits >>= 1;
    br->nbits--;
    return v;
}

static int build_huff(HuffTable *t, const uint8_t *lengths, size_t n) {
    for (size_t i = 0; i < 16; i++) {
        t->counts[i] = 0;
    }
    for (size_t i = 0; i < n; i++) {
        size_t l = (size_t)lengths[i];
        if (l >= 16) return 0;
        t->counts[l]++;
    }
    uint16_t offs[16];
    uint16_t sum = 0;
    for (size_t l = 1; l < 16; l++) {
        offs[l] = sum;
        sum = (uint16_t)(sum + t->counts[l]);
    }
    for (size_t sym = 0; sym < n; sym++) {
        size_t l = (size_t)lengths[sym];
        if (l != 0) {
            size_t idx = (size_t)offs[l];
            t->symbols[idx] = (uint16_t)sym;
            offs[l]++;
        }
    }
    return 1;
}

static uint32_t decode_sym(BitReader *br, const uint8_t *src, size_t len, const HuffTable *t) {
    int32_t code = 0;
    int32_t first = 0;
    size_t index = 0;
    for (size_t l = 1; l < 16; l++) {
        int32_t b = (int32_t)read_bit(br, src, len);
        if (br->eof) {
            return 0xffffu;
        }
        code |= b;
        int32_t count = (int32_t)t->counts[l];
        if (code - count < first) {
            return (uint32_t)t->symbols[index + (size_t)(code - first)];
        }
        index += (size_t)count;
        first += count;
        first <<= 1;
        code <<= 1;
    }
    return 0xffffu;
}

CARD_HOT static uint64_t hot(const uint8_t *src, size_t len, const HuffTable *t, uint32_t reps) {
    uint64_t h = 14695981039346656037ull;
    for (uint32_t r = 0; r < reps; r++) {
        BitReader br = {0, 0, 0, 0};
        uint32_t count = 0;
        while (count < 256u) {
            uint32_t sym = decode_sym(&br, src, len, t);
            if (sym == 0xffffu) {
                break;
            }
            h = (h ^ (uint64_t)sym) * 1099511628211ull;
            count++;
        }
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint8_t lengths[288];
    for (size_t i = 0; i < 144; i++) lengths[i] = 8u;
    for (size_t i = 144; i < 256; i++) lengths[i] = 9u;
    for (size_t i = 256; i < 280; i++) lengths[i] = 7u;
    for (size_t i = 280; i < 288; i++) lengths[i] = 8u;
    static HuffTable t;
    build_huff(&t, lengths, 288);
    static uint8_t src[512];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 512; i++) {
        s = card_next(s);
        src[i] = (uint8_t)(s >> 40);
    }
    uint32_t reps = (uint32_t)card_reps(argc, 6);
    write_u64(hot(src, 512, &t, reps));
    write_char('\n');
    return 0;
}
