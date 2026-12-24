#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "input.h"

#define REPS 8u

static const uint16_t LEN_BASE[29] = {
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
    35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258
};

static const unsigned char LEN_EXTRA[29] = {
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
    3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0
};

static const uint16_t DIST_BASE[30] = {
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
    257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577
};

static const unsigned char DIST_EXTRA[30] = {
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
    7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13
};

static const size_t CL_ORDER[19] = {
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15
};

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

typedef struct {
    uint32_t sym;
    int ok;
} DecResult;

static void fill_bits(BitReader *br, const unsigned char *src, size_t src_len) {
    while (br->nbits <= 56 && br->pos < src_len) {
        br->bits |= (uint64_t)src[br->pos++] << br->nbits;
        br->nbits += 8;
    }
}

static uint32_t read_bits(BitReader *br, const unsigned char *src, size_t src_len, uint32_t n) {
    if (n == 0) {
        return 0;
    }
    if (br->eof) {
        return 0;
    }
    if (br->nbits < n) {
        fill_bits(br, src, src_len);
    }
    if (br->nbits < n) {
        br->eof = 1;
        return 0;
    }
    uint64_t mask = (UINT64_C(1) << n) - 1;
    uint32_t v = (uint32_t)(br->bits & mask);
    br->bits >>= n;
    br->nbits -= n;
    return v;
}

static void align_byte(BitReader *br) {
    uint32_t drop_n = br->nbits & 7u;
    if (drop_n != 0) {
        br->bits >>= drop_n;
        br->nbits -= drop_n;
    }
}

static int build_huff(HuffTable *t, const unsigned char *lengths, size_t n) {
    for (size_t i = 0; i < 16; i++) {
        t->counts[i] = 0;
    }
    for (size_t i = 0; i < n; i++) {
        size_t l = (size_t)lengths[i];
        if (l >= 16) {
            return 0;
        }
        t->counts[l]++;
    }
    if ((size_t)t->counts[0] == n) {
        return 1;
    }
    int32_t left = 1;
    for (size_t l = 1; l < 16; l++) {
        left <<= 1;
        left -= (int32_t)t->counts[l];
        if (left < 0) {
            return 0;
        }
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
            t->symbols[offs[l]++] = (uint16_t)sym;
        }
    }
    return 1;
}

static DecResult decode_sym(BitReader *br, const unsigned char *src, size_t src_len, const HuffTable *t) {
    int32_t code = 0;
    int32_t first = 0;
    size_t index = 0;
    for (size_t l = 1; l < 16; l++) {
        int32_t bit = (int32_t)read_bits(br, src, src_len, 1);
        if (br->eof) {
            DecResult r;
            r.sym = 0;
            r.ok = 0;
            return r;
        }
        code |= bit;
        int32_t count = (int32_t)t->counts[l];
        if (code - count < first) {
            DecResult r;
            r.sym = (uint32_t)t->symbols[index + (size_t)(code - first)];
            r.ok = 1;
            return r;
        }
        index += (size_t)count;
        first = (first + count) << 1;
        code <<= 1;
    }
    DecResult r;
    r.sym = 0;
    r.ok = 0;
    return r;
}

static int inflate_codes(BitReader *br, const unsigned char *src, size_t src_len, const HuffTable *lit, const HuffTable *dist, unsigned char *out, size_t out_cap, size_t *out_pos) {
    for (;;) {
        DecResult dr = decode_sym(br, src, src_len, lit);
        if (!dr.ok) {
            return 0;
        }
        uint32_t sym = dr.sym;
        if (sym < 256) {
            if (*out_pos >= out_cap) {
                return 0;
            }
            out[(*out_pos)++] = (unsigned char)sym;
        } else if (sym == 256) {
            return 1;
        } else {
            size_t li = (size_t)(sym - 257);
            if (li >= 29) {
                return 0;
            }
            uint32_t extra = (uint32_t)LEN_EXTRA[li];
            size_t length = (size_t)LEN_BASE[li] + (size_t)read_bits(br, src, src_len, extra);
            if (br->eof) {
                return 0;
            }
            DecResult dd = decode_sym(br, src, src_len, dist);
            if (!dd.ok) {
                return 0;
            }
            size_t di = (size_t)dd.sym;
            if (di >= 30) {
                return 0;
            }
            uint32_t dextra = (uint32_t)DIST_EXTRA[di];
            size_t distance = (size_t)DIST_BASE[di] + (size_t)read_bits(br, src, src_len, dextra);
            if (br->eof) {
                return 0;
            }
            if (distance == 0 || distance > *out_pos || *out_pos + length > out_cap) {
                return 0;
            }
            for (size_t k = 0; k < length; k++) {
                out[*out_pos] = out[*out_pos - distance];
                (*out_pos)++;
            }
        }
    }
}

static size_t inflate_stream(const unsigned char *src, size_t src_len, unsigned char *out, size_t out_cap) {
    BitReader br;
    br.pos = 0;
    br.bits = 0;
    br.nbits = 0;
    br.eof = 0;
    size_t out_pos = 0;
    HuffTable lit;
    HuffTable dist;
    HuffTable cl_tab;
    for (;;) {
        uint32_t bfinal = read_bits(&br, src, src_len, 1);
        uint32_t btype = read_bits(&br, src, src_len, 2);
        if (br.eof) {
            return 0;
        }
        if (btype == 0) {
            align_byte(&br);
            size_t lo = (size_t)read_bits(&br, src, src_len, 16);
            uint32_t nlen = read_bits(&br, src, src_len, 16);
            if (br.eof) {
                return 0;
            }
            if ((uint32_t)lo != ((~nlen) & 0xffffu)) {
                return 0;
            }
            if (out_pos + lo > out_cap) {
                return 0;
            }
            for (size_t k = 0; k < lo; k++) {
                uint32_t b = read_bits(&br, src, src_len, 8);
                if (br.eof) {
                    return 0;
                }
                out[out_pos++] = (unsigned char)b;
            }
        } else if (btype == 1) {
            unsigned char l_lens[288];
            unsigned char d_lens[32];
            for (size_t i = 0; i < 144; i++) {
                l_lens[i] = 8;
            }
            for (size_t i = 144; i < 256; i++) {
                l_lens[i] = 9;
            }
            for (size_t i = 256; i < 280; i++) {
                l_lens[i] = 7;
            }
            for (size_t i = 280; i < 288; i++) {
                l_lens[i] = 8;
            }
            for (size_t i = 0; i < 32; i++) {
                d_lens[i] = 5;
            }
            if (!build_huff(&lit, l_lens, 288)) {
                return 0;
            }
            if (!build_huff(&dist, d_lens, 32)) {
                return 0;
            }
            if (!inflate_codes(&br, src, src_len, &lit, &dist, out, out_cap, &out_pos)) {
                return 0;
            }
        } else if (btype == 2) {
            size_t hlit = (size_t)read_bits(&br, src, src_len, 5) + 257;
            size_t hdist = (size_t)read_bits(&br, src, src_len, 5) + 1;
            size_t hclen = (size_t)read_bits(&br, src, src_len, 4) + 4;
            if (br.eof) {
                return 0;
            }
            if (hlit > 286 || hdist > 30) {
                return 0;
            }
            unsigned char cl_lens[19];
            for (size_t i = 0; i < 19; i++) {
                cl_lens[i] = 0;
            }
            for (size_t i = 0; i < hclen; i++) {
                uint32_t code_len = read_bits(&br, src, src_len, 3);
                if (br.eof) {
                    return 0;
                }
                cl_lens[CL_ORDER[i]] = (unsigned char)code_len;
            }
            if (!build_huff(&cl_tab, cl_lens, 19)) {
                return 0;
            }
            size_t total = hlit + hdist;
            unsigned char lens[320];
            size_t idx = 0;
            while (idx < total) {
                DecResult dr = decode_sym(&br, src, src_len, &cl_tab);
                if (!dr.ok) {
                    return 0;
                }
                uint32_t s = dr.sym;
                if (s < 16) {
                    lens[idx++] = (unsigned char)s;
                } else {
                    unsigned char val = 0;
                    size_t rep = 0;
                    if (s == 16) {
                        if (idx == 0) {
                            return 0;
                        }
                        val = lens[idx - 1];
                        rep = 3 + (size_t)read_bits(&br, src, src_len, 2);
                        if (br.eof) {
                            return 0;
                        }
                    } else if (s == 17) {
                        rep = 3 + (size_t)read_bits(&br, src, src_len, 3);
                        if (br.eof) {
                            return 0;
                        }
                    } else if (s == 18) {
                        rep = 11 + (size_t)read_bits(&br, src, src_len, 7);
                        if (br.eof) {
                            return 0;
                        }
                    } else {
                        return 0;
                    }
                    if (idx + rep > total) {
                        return 0;
                    }
                    for (size_t k = 0; k < rep; k++) {
                        lens[idx++] = val;
                    }
                }
            }
            if (!build_huff(&lit, lens, hlit)) {
                return 0;
            }
            if (!build_huff(&dist, lens + hlit, hdist)) {
                return 0;
            }
            if (!inflate_codes(&br, src, src_len, &lit, &dist, out, out_cap, &out_pos)) {
                return 0;
            }
        } else {
            return 0;
        }
        if (bfinal != 0) {
            break;
        }
    }
    return out_pos;
}

static uint64_t fnv1a(uint64_t h0, const unsigned char *data, size_t len) {
    uint64_t h = h0;
    for (size_t i = 0; i < len; i++) {
        h = (h ^ (uint64_t)data[i]) * UINT64_C(1099511628211);
    }
    return h;
}

int main(void) {
    unsigned char out[4096];
    uint64_t h = UINT64_C(14695981039346656037);
    for (size_t r = 0; r < REPS; r++) {
        size_t n = inflate_stream(INPUT, INPUT_LEN, out, 4096);
        h = (h ^ (uint64_t)n) * UINT64_C(1099511628211);
        h = fnv1a(h, out, n);
    }
    printf("%llu\n", (unsigned long long)h);
    return 0;
}
