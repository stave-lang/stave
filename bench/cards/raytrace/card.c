#include "c_rt.h"

#define NS 24u

static float c_sqrtf(float x) {
#if defined(__aarch64__)
    float r;
    __asm__("fsqrt %s0, %s1" : "=w"(r) : "w"(x));
    return r;
#elif defined(__x86_64__)
    float r;
    __asm__("sqrtss %1, %0" : "=x"(r) : "x"(x));
    return r;
#else
    float g = x;
    for (int i = 0; i < 8; i++) g = 0.5f * (g + x / g);
    return g;
#endif
}

CARD_HOT static int64_t hot(const float *cx, const float *cy, const float *cz, const float *rad, uint32_t reps) {
    float sum = 0.0f;
    for (uint32_t r = 0; r < reps; r++) {
        float ox = (float)((int32_t)r - 4) * 0.25f;
        float oy = 0.5f;
        float oz = -5.0f;
        for (size_t ry = 0; ry < 4; ry++) {
            for (size_t rx = 0; rx < 4; rx++) {
                float dx = ((float)rx - 1.5f) * 0.4f;
                float dy = ((float)ry - 1.5f) * 0.3f;
                float dz = 1.0f;
                float a = dx * dx + dy * dy + dz * dz;
                float best_t = 1000.0f;
                for (size_t i = 0; i < NS; i++) {
                    float ocx = ox - cx[i];
                    float ocy = oy - cy[i];
                    float ocz = oz - cz[i];
                    float half_b = ocx * dx + ocy * dy + ocz * dz;
                    float c = ocx * ocx + ocy * ocy + ocz * ocz - rad[i] * rad[i];
                    float disc = half_b * half_b - a * c;
                    if (disc > 0.0f) {
                        float root = c_sqrtf(disc);
                        float t = (-half_b - root) / a;
                        if (t > 0.001f && t < best_t) {
                            best_t = t;
                        }
                    }
                }
                sum = sum + best_t;
            }
        }
    }
    return (int64_t)(sum * 1000.0f);
}

int main(int argc, char **argv) {
    (void)argv;
    static float cx[NS], cy[NS], cz[NS], rad[NS];
    for (size_t i = 0; i < NS; i++) {
        cx[i] = ((float)(i % 6u) - 2.5f) * 1.1f;
        cy[i] = ((float)(i / 6u) - 1.5f) * 0.9f;
        cz[i] = (float)(i % 3u) * 0.8f;
        rad[i] = 0.35f + (float)(i % 4u) * 0.1f;
    }
    uint32_t reps = (uint32_t)card_reps(argc, 6);
    write_i64(hot(cx, cy, cz, rad, reps));
    write_char('\n');
    return 0;
}
