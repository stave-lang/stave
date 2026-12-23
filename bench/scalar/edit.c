#include "common.h"
static uint32_t min3(uint32_t a, uint32_t b, uint32_t c) { uint32_t m = a < b ? a : b; return m < c ? m : c; }
NI static uint32_t run(const uint8_t *a, size_t na, const uint8_t *b, size_t nb, uint32_t *row) { for (size_t j = 0; j <= nb; j++) row[j] = (uint32_t)j; for (size_t i = 0; i < na; i++) { uint32_t diag = row[0]; row[0] = (uint32_t)(i + 1); for (size_t j = 0; j < nb; j++) { uint32_t up = row[j + 1]; uint32_t cost = a[i] == b[j] ? 0 : 1; row[j + 1] = min3(up + 1, row[j] + 1, diag + cost); diag = up; } } return row[nb]; }
int main(int c, char **v) { static uint8_t a[1000], b[1000]; static uint32_t row[1001]; uint64_t s = 88172645463325252u, h = 0; for (int i = 0; i < 1000; i++) { s = next(s); a[i] = (s >> 40) & 3; b[i] = (s >> 20) & 3; }
  for (uint32_t r = 0; r < (c > 1 ? 1u : 60u); r++) h = h * 31 + run(a, 1000, b, 1000, row);
  printf("%llu\n", (unsigned long long)h); return 0; }
