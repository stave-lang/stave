#include "common.h"
static uint8_t class(uint8_t b) { switch (b) { case 32: case 10: case 9: return 0; case 40: case 41: case 123: case 125: case 59: case 44: return 3; case 43: case 45: case 42: case 47: case 61: case 60: case 62: return 4; }
  if (b >= 48 && b <= 57) return 1; if ((b >= 97 && b <= 122) || (b >= 65 && b <= 90) || b == 95) return 2; return 5; }
NI static uint64_t run(const uint8_t *src, size_t n, uint32_t *counts) { size_t i = 0; uint64_t h = 0;
  while (i < n) { uint8_t c = class(src[i]); size_t start = i; i++; if (c == 1 || c == 2) { while (i < n) { uint8_t d = class(src[i]); if (d != 1 && d != 2) break; i++; } } counts[c]++; h = h * 31 + (i - start); }
  return h; }
int main(int c, char **v) {
  static const char pat[] = "let abc_1 = foo(x, 42) + bar{y; z} * 1337 - q / 9;\n"; static uint8_t src[65536]; uint64_t s = 88172645463325252u, h = 0; uint32_t counts[8] = { 0 };
  for (int i = 0; i < 65536; i++) { s = next(s); src[i] = (uint8_t)pat[(s >> 40) % (sizeof pat - 1)]; }
  for (uint32_t r = 0; r < (c > 1 ? 1u : 500u); r++) h = h * 31 + run(src, 65536, counts);
  printf("%llu %u\n", (unsigned long long)h, counts[2]); return 0;
}
