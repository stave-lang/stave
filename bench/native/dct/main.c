#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "input.h"

#define REPS 16u

static int32_t ashr14(int32_t x) {
    uint32_t u = (uint32_t)x;
    if (x < 0) {
        return (int32_t)(~((~u) >> 14));
    }
    return (int32_t)(u >> 14);
}

static int32_t wadd(int32_t a, int32_t b) {
    return (int32_t)((uint32_t)a + (uint32_t)b);
}

static int32_t wsub(int32_t a, int32_t b) {
    return (int32_t)((uint32_t)a - (uint32_t)b);
}

static int32_t wmul(int32_t a, int32_t b) {
    return (int32_t)((uint32_t)a * (uint32_t)b);
}

static void fdct_rows(int32_t buf[64]) {
    int32_t tmp[64];
    for (size_t r = 0; r < 8; r++) {
        size_t base = r * 8;
        int32_t s0 = wadd(buf[base], buf[base + 7]);
        int32_t s1 = wadd(buf[base + 1], buf[base + 6]);
        int32_t s2 = wadd(buf[base + 2], buf[base + 5]);
        int32_t s3 = wadd(buf[base + 3], buf[base + 4]);
        int32_t d0 = wsub(buf[base], buf[base + 7]);
        int32_t d1 = wsub(buf[base + 1], buf[base + 6]);
        int32_t d2 = wsub(buf[base + 2], buf[base + 5]);
        int32_t d3 = wsub(buf[base + 3], buf[base + 4]);
        int32_t a = wadd(s0, s3);
        int32_t b = wadd(s1, s2);
        tmp[base] = ashr14(wadd(wmul(wadd(a, b), 5793), 8192));
        tmp[base + 4] = ashr14(wadd(wmul(wsub(a, b), 5793), 8192));
        int32_t e0 = wadd(wadd(wmul(s0, 7568), wmul(s1, 3135)), wadd(wmul(s2, -3135), wmul(s3, -7568)));
        int32_t e1 = wadd(wadd(wmul(s0, 3135), wmul(s1, -7568)), wadd(wmul(s2, 7568), wmul(s3, -3135)));
        tmp[base + 2] = ashr14(wadd(e0, 8192));
        tmp[base + 6] = ashr14(wadd(e1, 8192));
        int32_t o0 = wadd(wadd(wmul(d0, 8035), wmul(d1, 6811)), wadd(wmul(d2, 4551), wmul(d3, 1600)));
        int32_t o1 = wadd(wadd(wmul(d0, 6811), wmul(d1, -1600)), wadd(wmul(d2, -8035), wmul(d3, -4551)));
        int32_t o2 = wadd(wadd(wmul(d0, 4551), wmul(d1, -8035)), wadd(wmul(d2, 1600), wmul(d3, 6811)));
        int32_t o3 = wadd(wadd(wmul(d0, 1600), wmul(d1, -4551)), wadd(wmul(d2, 6811), wmul(d3, -8035)));
        tmp[base + 1] = ashr14(wadd(o0, 8192));
        tmp[base + 3] = ashr14(wadd(o1, 8192));
        tmp[base + 5] = ashr14(wadd(o2, 8192));
        tmp[base + 7] = ashr14(wadd(o3, 8192));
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

static void idct_rows(int32_t buf[64]) {
    int32_t tmp[64];
    for (size_t r = 0; r < 8; r++) {
        size_t base = r * 8;
        int32_t y0 = buf[base];
        int32_t y1 = buf[base + 1];
        int32_t y2 = buf[base + 2];
        int32_t y3 = buf[base + 3];
        int32_t y4 = buf[base + 4];
        int32_t y5 = buf[base + 5];
        int32_t y6 = buf[base + 6];
        int32_t y7 = buf[base + 7];
        int32_t p0 = wmul(wadd(y0, y4), 5793);
        int32_t p1 = wmul(wsub(y0, y4), 5793);
        int32_t s0 = wadd(wadd(p0, wmul(y2, 7568)), wmul(y6, 3135));
        int32_t s1 = wsub(wadd(p1, wmul(y2, 3135)), wmul(y6, 7568));
        int32_t s2 = wadd(wsub(p1, wmul(y2, 3135)), wmul(y6, 7568));
        int32_t s3 = wsub(wsub(p0, wmul(y2, 7568)), wmul(y6, 3135));
        int32_t d0 = wadd(wadd(wadd(wmul(y1, 8035), wmul(y3, 6811)), wmul(y5, 4551)), wmul(y7, 1600));
        int32_t d1 = wsub(wsub(wsub(wmul(y1, 6811), wmul(y3, 1600)), wmul(y5, 8035)), wmul(y7, 4551));
        int32_t d2 = wadd(wadd(wsub(wmul(y1, 4551), wmul(y3, 8035)), wmul(y5, 1600)), wmul(y7, 6811));
        int32_t d3 = wsub(wadd(wsub(wmul(y1, 1600), wmul(y3, 4551)), wmul(y5, 6811)), wmul(y7, 8035));
        tmp[base] = ashr14(wadd(wadd(s0, d0), 8192));
        tmp[base + 7] = ashr14(wadd(wsub(s0, d0), 8192));
        tmp[base + 1] = ashr14(wadd(wadd(s1, d1), 8192));
        tmp[base + 6] = ashr14(wadd(wsub(s1, d1), 8192));
        tmp[base + 2] = ashr14(wadd(wadd(s2, d2), 8192));
        tmp[base + 5] = ashr14(wadd(wsub(s2, d2), 8192));
        tmp[base + 3] = ashr14(wadd(wadd(s3, d3), 8192));
        tmp[base + 4] = ashr14(wadd(wsub(s3, d3), 8192));
    }
    for (size_t i = 0; i < 64; i++) {
        buf[i] = tmp[i];
    }
}

int main(void) {
    uint64_t h = UINT64_C(14695981039346656037);
    int32_t block[64];
    for (size_t r = 0; r < REPS; r++) {
        int32_t bias = wsub((int32_t)((uint32_t)r & 3u), 1);
        for (size_t b = 0; b < 16; b++) {
            size_t off = b * 64;
            for (size_t i = 0; i < 64; i++) {
                block[i] = wadd(wsub((int32_t)INPUT[off + i], 128), bias);
            }
            fdct_rows(block);
            transpose(block);
            fdct_rows(block);
            transpose(block);
            for (size_t i = 0; i < 64; i++) {
                h = (h ^ (uint64_t)(uint32_t)block[i]) * UINT64_C(1099511628211);
            }
            idct_rows(block);
            transpose(block);
            idct_rows(block);
            transpose(block);
            for (size_t i = 0; i < 64; i++) {
                int32_t v = wadd(block[i], 128);
                if (v < 0) {
                    v = 0;
                }
                if (v > 255) {
                    v = 255;
                }
                h = (h ^ (uint64_t)(uint32_t)v) * UINT64_C(1099511628211);
            }
        }
    }
    printf("%llu\n", (unsigned long long)h);
    return 0;
}
