#include "c_rt.h"

typedef struct {
    float m[16];
} M4;

static M4 mul(M4 a, M4 b) {
    M4 r;
    for (size_t i = 0; i < 4; i++) {
        for (size_t j = 0; j < 4; j++) {
            float s = 0.0f;
            for (size_t k = 0; k < 4; k++) {
                s = s + a.m[i * 4 + k] * b.m[k * 4 + j];
            }
            r.m[i * 4 + j] = s;
        }
    }
    return r;
}

CARD_HOT static int64_t hot(M4 x, M4 y, uint32_t reps) {
    for (uint32_t r = 0; r < reps; r++) {
        x = mul(x, y);
    }
    return (int64_t)(x.m[5] * 1000000.0f);
}

int main(int argc, char **argv) {
    (void)argv;
    M4 x = {{0.5f, 0.1f, 0.2f, 0.0f, 0.0f, 0.6f, 0.1f, 0.1f, 0.2f, 0.0f, 0.7f, 0.0f, 0.1f, 0.1f, 0.0f, 0.5f}};
    M4 y = {{0.4f, 0.2f, 0.1f, 0.3f, 0.3f, 0.5f, 0.1f, 0.1f, 0.2f, 0.2f, 0.4f, 0.2f, 0.1f, 0.1f, 0.4f, 0.4f}};
    uint32_t reps = card_reps(argc, 2) > 1 ? 120u : 4u;
    write_i64(hot(x, y, reps));
    write_char('\n');
    return 0;
}
