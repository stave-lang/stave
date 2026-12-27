#include <stdint.h>

uint32_t digit_sum(uint32_t n) {
    uint32_t s = 0;
    while (n != 0) {
        s += n % 10;
        n /= 10;
    }
    return s;
}

uint32_t collatz(uint64_t x) {
    uint32_t n = 0;
    while (x != 1) {
        x = x & 1 ? 3 * x + 1 : x >> 1;
        n++;
    }
    return n;
}

__attribute__((noinline)) uint32_t mix(uint32_t a, uint32_t b) {
    return (a ^ (b >> 7)) * 2654435761u;
}

uint64_t pair(uint32_t a, uint32_t b) {
    uint64_t high = mix(a, b);
    return high << 32 | mix(b, a);
}

uint32_t gap(int32_t a, int32_t b) {
    return a > b ? (uint32_t)a - (uint32_t)b : (uint32_t)b - (uint32_t)a;
}

uint64_t scale(uint64_t x) {
    return x * 45 / 7;
}

int32_t quot(int32_t a, int32_t b) {
    if (b == 0) return 0;
    if (b == -1) return (int32_t)(0u - (uint32_t)a);
    return a / b;
}

int32_t left(int32_t a, int32_t b) {
    if (b == 0 || b == -1) return 0;
    return a % b;
}

int64_t line(int64_t a) {
    if (a < -1000 || a > 1000) return 0;
    return a * 3 - 7;
}

uint32_t gcd(uint32_t a, uint32_t b) {
    while (b != 0) {
        uint32_t r = a % b;
        a = b;
        b = r;
    }
    return a;
}

int32_t size(int32_t a) {
    if (a == INT32_MIN) return INT32_MAX;
    return a < 0 ? -a : a;
}
