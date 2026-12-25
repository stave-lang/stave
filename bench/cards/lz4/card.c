#include "c_rt.h"

#define HASH_BITS 1024u
#define HASH_MASK 1023u
#define MIN_MATCH 4u

typedef struct {
    uint8_t *ptr;
    size_t len;
    size_t cap;
} Buf;

static uint32_t load_u32_le(const uint8_t *b, size_t i) {
    return (uint32_t)b[i]
        | ((uint32_t)b[i + 1] << 8)
        | ((uint32_t)b[i + 2] << 16)
        | ((uint32_t)b[i + 3] << 24);
}

static size_t hash4(uint32_t v) {
    return (size_t)((v * 2654435761u) >> 22) & HASH_MASK;
}

static inline void buf_push(Buf *dst, uint8_t b) {
    if (dst->len >= dst->cap) {
        sys_exit(1);
    }
    dst->ptr[dst->len++] = b;
}

static void write_ext_len(Buf *dst, size_t extra) {
    while (extra >= 255u) {
        buf_push(dst, 255u);
        extra -= 255u;
    }
    buf_push(dst, (uint8_t)extra);
}

CARD_HOT static uint64_t hot(const uint8_t *src, size_t n, Buf *dst, uint32_t *table, uint32_t reps) {
    uint64_t h = 14695981039346656037ull;
    for (uint32_t rep = 0; rep < reps; rep++) {
        dst->len = 0;
        for (size_t i = 0; i < HASH_BITS; i++) table[i] = 0;
        size_t ip = 0;
        size_t anchor = 0;
        size_t limit = n - 12u;
        while (ip < limit) {
            uint32_t v = load_u32_le(src, ip);
            size_t slot = hash4(v);
            uint32_t ref_tag = table[slot];
            table[slot] = (uint32_t)(ip + 1u);
            int matched = 0;
            size_t ref_pos = 0;
            if (ref_tag != 0u) {
                size_t rp = (size_t)(ref_tag - 1u);
                if (ip - rp <= 65535u && load_u32_le(src, rp) == v) {
                    ref_pos = rp;
                    matched = 1;
                }
            }
            if (!matched) {
                ip++;
                continue;
            }
            size_t lit_len = ip - anchor;
            size_t mlen = MIN_MATCH;
            while (ip + mlen < n - 5u && src[ref_pos + mlen] == src[ip + mlen]) {
                mlen++;
            }
            size_t lit_tok = lit_len < 15u ? lit_len : 15u;
            size_t m_extra = mlen - MIN_MATCH;
            size_t m_tok = m_extra < 15u ? m_extra : 15u;
            buf_push(dst, (uint8_t)((lit_tok << 4) | m_tok));
            if (lit_len >= 15u) {
                write_ext_len(dst, lit_len - 15u);
            }
            for (size_t k = 0; k < lit_len; k++) {
                buf_push(dst, src[anchor + k]);
            }
            size_t off = ip - ref_pos;
            buf_push(dst, (uint8_t)off);
            buf_push(dst, (uint8_t)(off >> 8));
            if (m_extra >= 15u) {
                write_ext_len(dst, m_extra - 15u);
            }
            ip += mlen;
            anchor = ip;
        }
        size_t rem = n - anchor;
        size_t r_tok = rem < 15u ? rem : 15u;
        buf_push(dst, (uint8_t)(r_tok << 4));
        if (rem >= 15u) {
            write_ext_len(dst, rem - 15u);
        }
        for (size_t k = 0; k < rem; k++) {
            buf_push(dst, src[anchor + k]);
        }
        for (size_t i = 0; i < dst->len; i++) {
            h = (h ^ (uint64_t)dst->ptr[i]) * 1099511628211ull;
        }
    }
    return h ^ (uint64_t)dst->len;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint8_t src[512];
    static uint8_t dbuf[1024];
    static uint32_t table[HASH_BITS];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 512; i++) {
        s = card_next(s);
        size_t m = i & 63u;
        if (m < 40u) {
            src[i] = (uint8_t)(65u + (i % 12u));
        } else {
            src[i] = (uint8_t)(s >> 40);
        }
    }
    Buf dst = { dbuf, 0, 1024 };
    uint32_t reps = (uint32_t)card_reps(argc, 6);
    write_u64(hot(src, 512, &dst, table, reps));
    write_char('\n');
    return 0;
}
