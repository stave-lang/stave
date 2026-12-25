#include "common.h"
NI static uint32_t run(const uint32_t *t, const uint8_t *xs, size_t n) { uint32_t c = 0xffffffffu; for (size_t i = 0; i < n; i++) c = t[(c ^ xs[i]) & 255] ^ (c >> 8); return ~c; }
int main(int c, char **v) { static uint8_t xs[65536]; uint32_t t[256]; uint64_t s = 88172645463325252u, h = 0;
  for (int i = 0; i < 65536; i++) { s = next(s); xs[i] = (uint8_t)(s >> 40); }
  for (uint32_t i = 0; i < 256; i++) { uint32_t k = i; for (int j = 0; j < 8; j++) k = (k & 1) ? (k >> 1) ^ 0xEDB88320u : k >> 1; t[i] = k; }
  for (uint32_t r = 0; r < (c > 1 ? 1u : 1000u); r++) h = h * 31 + run(t, xs, 65536);
  printf("%llu\n", (unsigned long long)h); return 0; }
