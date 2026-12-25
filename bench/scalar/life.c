#include "common.h"
typedef struct { uint8_t *cells; size_t len, w, h; } Grid;
static uint8_t at(const Grid *g, size_t x, size_t y) { return g->cells[y * g->w + x]; }
static void set(Grid *g, size_t x, size_t y, uint8_t v) { g->cells[y * g->w + x] = v; }
NI static void step(const Grid *a, Grid *b) { for (size_t y = 1; y < a->h - 1; y++) for (size_t x = 1; x < a->w - 1; x++) { uint8_t n = (uint8_t)(at(a, x - 1, y - 1) + at(a, x, y - 1) + at(a, x + 1, y - 1) + at(a, x - 1, y) + at(a, x + 1, y) + at(a, x - 1, y + 1) + at(a, x, y + 1) + at(a, x + 1, y + 1)); set(b, x, y, n == 3 || (n == 2 && at(a, x, y) == 1)); } }
int main(int c, char **v) { static uint8_t p[16384], q[16384]; Grid a = { p, 16384, 128, 128 }, b = { q, 16384, 128, 128 }; uint64_t s = 88172645463325252u, h = 0; for (int i = 0; i < 16384; i++) { s = next(s); p[i] = (s >> 40) & 1; }
  for (uint32_t r = 0; r < (c > 1 ? 1u : 300u); r++) { step(&a, &b); step(&b, &a); }
  for (int i = 0; i < 16384; i++) h = h * 31 + p[i]; printf("%llu\n", (unsigned long long)h); return 0; }
