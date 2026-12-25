#include "c_rt.h"

static void fdct_rows(int32_t buf[64]) {
    int32_t tmp[64];
    for (size_t r = 0; r < 8; r++) {
        size_t base = r * 8;
        int32_t s0 = (int32_t)((uint32_t)buf[base] + (uint32_t)buf[base + 7]);
        int32_t s1 = (int32_t)((uint32_t)buf[base + 1] + (uint32_t)buf[base + 6]);
        int32_t s2 = (int32_t)((uint32_t)buf[base + 2] + (uint32_t)buf[base + 5]);
        int32_t s3 = (int32_t)((uint32_t)buf[base + 3] + (uint32_t)buf[base + 4]);
        int32_t d0 = (int32_t)((uint32_t)buf[base] - (uint32_t)buf[base + 7]);
        int32_t d1 = (int32_t)((uint32_t)buf[base + 1] - (uint32_t)buf[base + 6]);
        int32_t d2 = (int32_t)((uint32_t)buf[base + 2] - (uint32_t)buf[base + 5]);
        int32_t d3 = (int32_t)((uint32_t)buf[base + 3] - (uint32_t)buf[base + 4]);
        int32_t a = (int32_t)((uint32_t)s0 + (uint32_t)s3);
        int32_t b = (int32_t)((uint32_t)s1 + (uint32_t)s2);
        tmp[base] = (int32_t)((uint32_t)(a + b) * 5793u + 8192u) >> 14;
        tmp[base + 4] = (int32_t)((uint32_t)(a - b) * 5793u + 8192u) >> 14;
        tmp[base + 2] = (int32_t)((uint32_t)s0 * 7568u + (uint32_t)s1 * 3135u - (uint32_t)s2 * 3135u - (uint32_t)s3 * 7568u + 8192u) >> 14;
        tmp[base + 6] = (int32_t)((uint32_t)s0 * 3135u - (uint32_t)s1 * 7568u + (uint32_t)s2 * 7568u - (uint32_t)s3 * 3135u + 8192u) >> 14;
        tmp[base + 1] = (int32_t)((uint32_t)d0 * 8035u + (uint32_t)d1 * 6811u + (uint32_t)d2 * 4551u + (uint32_t)d3 * 1598u + 8192u) >> 14;
        tmp[base + 3] = (int32_t)((uint32_t)d0 * 6811u - (uint32_t)d1 * 1598u - (uint32_t)d2 * 8035u - (uint32_t)d3 * 4551u + 8192u) >> 14;
        tmp[base + 5] = (int32_t)((uint32_t)d0 * 4551u - (uint32_t)d1 * 8035u + (uint32_t)d2 * 1598u + (uint32_t)d3 * 6811u + 8192u) >> 14;
        tmp[base + 7] = (int32_t)((uint32_t)d0 * 1598u - (uint32_t)d1 * 4551u + (uint32_t)d2 * 6811u - (uint32_t)d3 * 8035u + 8192u) >> 14;
    }
    for (size_t i = 0; i < 64; i++) {
        buf[i] = tmp[i];
    }
}

static void transpose(int32_t buf[64]) {
    int32_t tmp[64];
    for (size_t r = 0; r < 8; r++) {
        for (size_t c = 0; c < 8; c++) {
            tmp[c * 8 + r] = buf[r * 8 + c];
        }
    }
    for (size_t i = 0; i < 64; i++) {
        buf[i] = tmp[i];
    }
}

CARD_HOT static uint64_t hot(const uint8_t *data, uint32_t reps) {
    uint64_t h = 14695981039346656037ull;
    int32_t block[64];
    for (uint32_t r = 0; r < reps; r++) {
        int32_t bias = ((int32_t)(r & 3u)) - 1;
        for (size_t b = 0; b < 4; b++) {
            size_t off = b * 64;
            for (size_t i = 0; i < 64; i++) {
                block[i] = (int32_t)data[off + i] - 128 + bias;
            }
            fdct_rows(block);
            transpose(block);
            fdct_rows(block);
            transpose(block);
            for (size_t i = 0; i < 64; i++) {
                h = (h ^ (uint64_t)(uint32_t)block[i]) * 1099511628211ull;
            }
        }
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint8_t data[256];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 256; i++) {
        s = card_next(s);
        data[i] = (uint8_t)(s >> 40);
    }
    uint32_t reps = (uint32_t)card_reps(argc, 6);
    write_u64(hot(data, reps));
    write_char('\n');
    return 0;
}
