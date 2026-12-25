#include "common.h"
static uint32_t le(const uint8_t *p) { return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24; }
static uint32_t be(const uint8_t *p) { return (uint32_t)p[3] | (uint32_t)p[2] << 8 | (uint32_t)p[1] << 16 | (uint32_t)p[0] << 24; }
NI static uint64_t run(const uint8_t *xs, size_t n) { uint64_t h = 0; for (size_t i = 0; i + 8 <= n; i += 8) { h = (h ^ le(xs + i)) * 1099511628211ull; h = (h << 5 | h >> 59) + be(xs + i + 4); } return h; }
int main(int c, char **v) {
  static uint8_t xs[65536]; uint64_t s = 88172645463325252u, h = 0;
  for (int i = 0; i < 65536; i++) { s = next(s); xs[i] = (uint8_t)(s >> 40); }
  for (uint32_t r = 0; r < (c > 1 ? 1u : 1500u); r++) h = h * 31 + run(xs, 65536);
  printf("%llu\n", (unsigned long long)h); return 0;
}
