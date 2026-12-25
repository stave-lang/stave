#include "common.h"
#include <stdbool.h>
NI static uint32_t run(uint32_t *xs, size_t n, uint32_t k, bool add, const uint32_t *lim) { uint32_t c = 0; for (size_t i = 0; i < n; i++) { if (add) xs[i] += k; else xs[i] ^= k; if (xs[i] > lim[2]) c++; } return c; }
int main(int c, char **v) { static uint32_t xs[8192]; uint64_t s = 88172645463325252u, h = 0; for (int i = 0; i < 8192; i++) { s = next(s); xs[i] = (uint32_t)(s >> 32); } uint32_t lim[4] = { 1, 2, 3000000000u, 4 };
  for (uint32_t r = 0; r < (c > 1 ? 1u : 6000u); r++) h = h * 31 + run(xs, 8192, r * 77, (r & 1) == 0, lim);
  printf("%llu\n", (unsigned long long)h); return 0; }
