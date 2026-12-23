#include "common.h"
NI static uint64_t fib(uint32_t n) { if (n < 2) return n; return fib(n - 1) + fib(n - 2); }
NI static uint32_t ack(uint32_t m, uint32_t n) { if (m == 0) return n + 1; if (n == 0) return ack(m - 1, 1); return ack(m - 1, ack(m, n - 1)); }
int main(int c, char **v) { printf("%llu %u\n", (unsigned long long)fib(c > 1 ? 18 : 36), ack(2, c > 1 ? 40 : 2000)); return 0; }
