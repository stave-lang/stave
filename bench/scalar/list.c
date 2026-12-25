#include "common.h"
typedef struct { uint64_t key; uint32_t next, hits; } Node;
typedef struct { uint32_t *heads; size_t nh; Node *nodes; size_t len, cap; } Table;
#define NONE 0xffffffffu
NI static uint32_t touch(Table *t, uint64_t key) { size_t h = (size_t)((key * 0x9E3779B97F4A7C15ull) >> 32) & (t->nh - 1); uint32_t i = t->heads[h];
  while (i != NONE) { if (t->nodes[i].key == key) { t->nodes[i].hits++; return t->nodes[i].hits; } i = t->nodes[i].next; }
  uint32_t at = (uint32_t)t->len; if (t->len == t->cap) { t->cap = t->cap ? t->cap * 2 : 16; t->nodes = realloc(t->nodes, t->cap * sizeof(Node)); if (!t->nodes) abort(); }
  t->nodes[t->len++] = (Node){ key, t->heads[h], 1 }; t->heads[h] = at; return 1; }
int main(int c, char **v) { Table t = { malloc(4096), 1024, 0, 0, 0 }; for (int i = 0; i < 1024; i++) t.heads[i] = NONE; uint64_t s = 88172645463325252u, h = 0;
  for (uint32_t r = 0; r < (c > 1 ? 1u : 100u); r++) for (int i = 0; i < 20000; i++) { s = next(s); h = h * 31 + touch(&t, (s >> 40) & 4095); }
  printf("%llu\n", (unsigned long long)h); return 0; }
