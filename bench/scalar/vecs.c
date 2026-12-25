#include "common.h"
typedef struct { uint32_t *p; size_t cap, len; } V;
NI static void grow(V *v) { v->cap = v->cap ? v->cap * 2 : 16; v->p = realloc(v->p, v->cap * 4); if (!v->p) abort(); }
static void push(V *v, uint32_t x) { if (v->len == v->cap) grow(v); v->p[v->len++] = x; }
NI static uint64_t run(V *v, V *w, uint32_t n) { v->len = 0; w->len = 0; for (uint32_t i = 0; i < n; i++) { push(v, i * 2654435761u); if ((i & 3) == 3 && v->len > 0) push(w, v->p[--v->len]); }
  uint64_t h = 0; for (size_t i = 0; i < v->len; i++) h += v->p[i]; for (size_t i = 0; i < w->len; i++) h ^= w->p[i]; return h; }
int main(int c, char **a) { V v = { 0 }, w = { 0 }; uint64_t h = 0; for (uint32_t r = 0; r < (c > 1 ? 1u : 600u); r++) h = h * 31 + run(&v, &w, 60000); printf("%llu\n", (unsigned long long)h); return 0; }
