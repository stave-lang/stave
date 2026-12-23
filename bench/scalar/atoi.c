#include "common.h"
NI static uint64_t run(const uint8_t *t, size_t n) { uint64_t sum = 0; size_t i = 0; while (i < n) { uint64_t v = 0; while (i < n && t[i] >= 48 && t[i] <= 57) { v = v * 10 + (uint64_t)(t[i] - 48); i++; } sum += v; i++; } return sum; }
int main(int c, char **v) { static uint8_t t[100000]; size_t n = 0; uint64_t s = 88172645463325252u, h = 0;
  for (int i = 0; i < 10000; i++) { s = next(s); uint64_t x = (s >> 34) % 1000000; uint8_t d[8]; int k = 0; while (x > 0) { d[k++] = (uint8_t)(48 + x % 10); x /= 10; } while (k > 0) t[n++] = d[--k]; t[n++] = 32; }
  for (uint32_t r = 0; r < (c > 1 ? 1u : 1500u); r++) h = h * 31 + run(t, n);
  printf("%llu\n", (unsigned long long)h); return 0; }
