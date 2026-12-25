#include "c_rt.h"

CARD_HOT static int64_t hot(double *c, const double *a, const double *b, size_t n, uint32_t reps) {
    double h = 0.0;
    for (uint32_t r = 0; r < reps; r++) {
        for (size_t i = 0; i < n; i++) {
            for (size_t j = 0; j < n; j++) {
                double s = 0.0;
                for (size_t k = 0; k < n; k++) {
                    s = s + a[i * n + k] * b[k * n + j];
                }
                c[i * n + j] = s;
            }
        }
        h = h + c[(size_t)r & (n * n - 1u)];
    }
    return (int64_t)h;
}

int main(int argc, char **argv) {
    (void)argv;
    const size_t n = 16;
    static double a[256];
    static double b[256];
    static double c[256];
    for (size_t i = 0; i < n * n; i++) {
        a[i] = (double)((i * 7u) % 13u);
        b[i] = (double)((i * 5u) % 11u);
    }
    uint32_t reps = (uint32_t)card_reps(argc, 2);
    write_i64(hot(c, a, b, n, reps));
    write_char('\n');
    return 0;
}
