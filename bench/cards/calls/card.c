#include "c_rt.h"

static uint64_t fib(uint32_t n) {
    if (n < 2u) {
        return n;
    }
    return fib(n - 1u) + fib(n - 2u);
}

static uint32_t ack(uint32_t m, uint32_t n) {
    if (m == 0u) {
        return n + 1u;
    }
    if (n == 0u) {
        return ack(m - 1u, 1u);
    }
    return ack(m - 1u, ack(m, n - 1u));
}

CARD_HOT static uint64_t hot(uint32_t n) {
    uint64_t a = fib(n);
    uint64_t b = (uint64_t)ack(2u, n * 6u);
    return a * 1000003ull + b;
}

int main(int argc, char **argv) {
    (void)argv;
    uint32_t n = card_reps(argc, 2) > 1 ? 16u : 8u;
    write_u64(hot(n));
    write_char('\n');
    return 0;
}
