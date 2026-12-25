#include "common.h"
typedef struct { const uint8_t *buf; size_t len; size_t pos; uint64_t acc; uint32_t n; } Bits;
static void refill(Bits *b) { while (b->n <= 56 && b->pos < b->len) { b->acc |= (uint64_t)b->buf[b->pos] << b->n; b->pos++; b->n += 8; } }
static uint32_t take(Bits *b, uint32_t k) { if (b->n < k) refill(b); uint32_t v = (uint32_t)(b->acc & ((1ull << (k & 63)) - 1)); b->acc >>= k & 63; b->n -= k; return v; }
NI static uint64_t run(Bits *b, uint32_t count) { uint64_t h = 0; for (uint32_t i = 0; i < count; i++) { uint32_t k = take(b, 4); uint32_t v = take(b, k + 1); h = (h ^ v) * 1099511628211ull; } return h; }
int main(int c, char **v) {
  static uint8_t xs[65536]; uint64_t s = 88172645463325252u, h = 0;
  for (int i = 0; i < 65536; i++) { s = next(s); xs[i] = (uint8_t)(s >> 40); }
  for (uint32_t r = 0; r < (c > 1 ? 1u : 1500u); r++) { Bits b = { xs, 65536, 0, 0, 0 }; h = h * 31 + run(&b, 40000); }
  printf("%llu\n", (unsigned long long)h); return 0;
}
