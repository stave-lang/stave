#include "c_rt.h"

#define N 24u
#define DT 0.001
#define EPS 0.01

static double unit(uint64_t s) {
    uint32_t hi = (uint32_t)(s >> 32);
    return (double)hi / 4294967296.0;
}

CARD_HOT static int64_t hot(
    double *x,
    double *y,
    double *z,
    double *vx,
    double *vy,
    double *vz,
    const double *m,
    uint32_t steps
) {
    for (uint32_t k = 0; k < steps; k++) {
        for (size_t i = 0; i < N; i++) {
            double ax = 0.0;
            double ay = 0.0;
            double az = 0.0;
            for (size_t j = 0; j < N; j++) {
                if (j != i) {
                    double dx = x[j] - x[i];
                    double dy = y[j] - y[i];
                    double dz = z[j] - z[i];
                    double r2 = dx * dx + dy * dy + dz * dz + EPS;
                    double f = m[j] / (r2 * r2);
                    ax = ax + f * dx;
                    ay = ay + f * dy;
                    az = az + f * dz;
                }
            }
            vx[i] = vx[i] + DT * ax;
            vy[i] = vy[i] + DT * ay;
            vz[i] = vz[i] + DT * az;
        }
        for (size_t i = 0; i < N; i++) {
            x[i] = x[i] + DT * vx[i];
            y[i] = y[i] + DT * vy[i];
            z[i] = z[i] + DT * vz[i];
        }
    }
    double s = 0.0;
    for (size_t i = 0; i < N; i++) {
        s = s + x[i] * 3.0 + y[i] * 5.0 + z[i] * 7.0;
    }
    return (int64_t)(s * 1000000000000.0);
}

int main(int argc, char **argv) {
    (void)argv;
    static double x[N], y[N], z[N], vx[N], vy[N], vz[N], m[N];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < N; i++) {
        s = card_next(s);
        x[i] = 2.0 * unit(s) - 1.0;
        s = card_next(s);
        y[i] = 2.0 * unit(s) - 1.0;
        s = card_next(s);
        z[i] = 2.0 * unit(s) - 1.0;
        s = card_next(s);
        vx[i] = 0.1 * (unit(s) - 0.5);
        s = card_next(s);
        vy[i] = 0.1 * (unit(s) - 0.5);
        s = card_next(s);
        vz[i] = 0.1 * (unit(s) - 0.5);
        s = card_next(s);
        m[i] = (0.5 + unit(s)) / 256.0;
    }
    uint32_t steps = (uint32_t)card_reps(argc, 6);
    write_i64(hot(x, y, z, vx, vy, vz, m, steps));
    write_char('\n');
    return 0;
}
