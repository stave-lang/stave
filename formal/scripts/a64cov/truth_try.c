typedef unsigned char u8; typedef unsigned short u16; typedef unsigned int u32; typedef unsigned long u64; typedef int i32; typedef long i64;
void *malloc(u64); void free(void *); void *memcpy(void *, const void *, u64); void *memset(void *, int, u64); u64 strlen(const char *); int snprintf(char *, u64, const char *, ...); char *strcpy(char *, const char *);
u32 ext_get(u32); i64 ext_read(u8 *, u64); void ext_fail(void) __attribute__((noreturn)); void abort(void) __attribute__((noreturn));
struct node { u32 v; struct node *next; };
struct buf { u8 *p; u32 len; u32 cap; };
u32 tab[16];
u32 beside[4] = {1, 2, 3, 4};
static const u8 low[8] = {3, 1, 4, 1, 5, 9, 2, 6};

u32 sum_ok(const u32 *a, u32 n) {
  u32 s = 0;
  for (u32 i = 0; i < n; i++)
    s += a[i];
  return s;
}
u32 sum_outside(const u32 *a, u32 n) {
  u32 s = 0;
  for (u32 i = 0; i <= n; i++)
    s += a[i];
  return s;
}
u32 list_ok(const struct node *p) {
  u32 s = 0;
  while (p) {
    s = s * 31 + p->v;
    p = p->next;
  }
  return s;
}
u32 list_null(const struct node *p) {
  u32 s = 0;
  do {
    s = s * 31 + p->v;
    p = p->next;
  } while (p->v != 7);
  return s;
}
u32 heap_ok(u32 n) {
  n &= 31;
  u32 *a = malloc(n * 4 + 4);
  if (!a)
    return 0;
  for (u32 i = 0; i <= n; i++)
    a[i] = i * n;
  u32 r = a[n / 2];
  free(a);
  return r;
}
u32 heap_null(u32 n) {
  n &= 31;
  u32 *a = malloc(n * 4 + 4);
  for (u32 i = 0; i <= n; i++)
    a[i] = i * n;
  u32 r = a[ext_get(n) % (n + 1)];
  free(a);
  return r;
}
u32 heap_freed(u32 n) {
  u32 *a = malloc(16);
  if (!a)
    return 0;
  a[0] = n;
  a[1] = ext_get(n);
  if (n > 100)
    free(a);
  u32 r = a[ext_get(1) & 1];
  if (n <= 100)
    free(a);
  return r;
}
u32 heap_freed_twice(u32 n) {
  u32 *a = malloc(16);
  if (!a)
    return 0;
  a[0] = n;
  u32 r = ext_get(a[0]);
  if (r & 1)
    free(a);
  free(a);
  return r;
}
void free_list_ok(struct node *p) {
  while (p) {
    struct node *q = p->next;
    free(p);
    p = q;
  }
}
void free_list_freed(struct node *p) {
  while (p) {
    free(p);
    p = p->next;
  }
}
u32 div_ok(u32 a, u32 b) { return b ? a / b : 0; }
u32 div_div0(u32 a, u32 b) {
  return a / b;
}
u32 shift_ok(u32 a, u32 b) { return a << (b & 31); }
u32 shift_shift(u32 a, u32 b) {
  return a << b;
}
u32 word_ok(const u8 *s) {
  u32 n = 0;
  while (s[n])
    n++;
  return n;
}
u32 word_outside(const u8 *s) {
  u32 n = 0;
  while (s[n] != ' ')
    n++;
  return n;
}
u32 copy_ok(const char *s) {
  char b[16];
  u64 n = strlen(s);
  if (n > 15)
    n = 15;
  memcpy(b, s, n);
  b[n] = 0;
  return b[0] + b[n / 2];
}
u32 copy_contract(const char *s) {
  char b[16];
  strcpy(b, s);
  return b[0];
}
u32 buf_ok(const struct buf *b) {
  u32 s = 0;
  for (u32 i = 0; i < b->len; i++)
    s += b->p[i];
  return s;
}
u32 buf_outside(const struct buf *b) {
  u32 s = 0;
  for (u32 i = 0; i < b->cap; i++)
    s += b->p[i];
  return s;
}
u32 fresh_ok(u32 k) {
  u32 a[8];
  for (u32 i = 0; i < 8; i++)
    a[i] = ext_get(i);
  return a[k & 7];
}
u32 fresh_unwritten(u32 k) {
  u32 a[8];
  for (u32 i = 0; i < 7; i++)
    a[i] = ext_get(i);
  return a[k & 7];
}
u32 loop_ok(u32 n) {
  u32 s = 0;
  while (n) {
    s += ext_get(n);
    n >>= 1;
  }
  return s;
}
u32 loop_endless(const u8 *a, u32 n) {
  u32 i = 0, s = 0;
  while (i < n) {
    if (a[i] == 7)
      continue;
    s += a[i++];
  }
  return s;
}
u32 global_ok(u32 k) {
  for (u32 i = 0; i < 16; i++)
    tab[i] = i * k;
  return tab[k & 15] + beside[k & 3] + low[k & 7];
}
u32 global_crosses(u32 k) {
  for (u32 i = 0; i <= 16; i++)
    tab[i] = i * k;
  return tab[k & 15] + beside[k & 3];
}
u32 table_crosses(u32 k) {
  if (k > 8)
    return 0;
  return low[k];
}
u32 deep_ok(u32 n) {
  n &= 63;
  return n < 2 ? n : deep_ok(n - 1) + ext_get(n);
}
u32 deep_stack(u32 n) {
  return n == 1 ? n : deep_stack(n - 2) * 3 + ext_get(n);
}
u32 call_ok(u32 (*f)(u32), u32 n) { return f(n) + f(n + 1); }
u32 read_ok(void) {
  u8 b[32];
  i64 n = ext_read(b, 32);
  u32 s = 0;
  for (i64 i = 0; i < n; i++)
    s += b[i];
  return s;
}
u32 read_contract(u32 n) {
  u8 b[32];
  i64 k = ext_read(b, n & 63);
  return k > 0 ? b[0] : 0;
}
u32 many_ok(u32 n, ...) {
  __builtin_va_list v;
  __builtin_va_start(v, n);
  u32 s = 0;
  for (u32 i = 0; i < n; i++)
    s += __builtin_va_arg(v, u32);
  __builtin_va_end(v);
  return s;
}
u32 fail_ok(u32 n) {
  if (n > 10)
    ext_fail();
  return low[n & 7];
}
i32 text_ok(char *d, u32 n, i32 v) { return n ? snprintf(d, n, "%d:%x", v, v) : 0; }
double mean_ok(const double *a, u32 n) {
  double s = 0;
  for (u32 i = 0; i < n; i++)
    s += a[i];
  return n ? s / n : 0;
}
float grid_ok(const float *a, u32 w, u32 h) {
  float s = 0;
  for (u32 y = 0; y < h; y++)
    for (u32 x = 0; x < w; x++)
      s += a[y * (u64)w + x];
  return s;
}
float grid_outside(const float *a, u32 w, u32 h) {
  float s = 0;
  for (u32 y = 0; y < h; y++)
    for (u32 x = 0; x < w; x++)
      s += a[y * (u64)h + x];
  return s;
}
u32 *row_ok(u32 *a, u32 r) { return &a[4 * (r % 4)]; }
u32 *row_result(u32 *a, u32 r) { return &a[4 * (r % 5)]; }
u32 *found_ok(u32 *a, u32 n, u32 x) {
  for (u32 i = 0; i < n; i++)
    if (a[i] == x) return &a[i];
  return a + n;
}
u32 *found_result(u32 *a, u32 n, u32 x) {
  for (u32 i = 0; i < n; i++)
    if (a[i] == x) return &a[i];
  return a + n + 1;
}
u32 fixed_ok(u32 k) {
  u32 a[4], b[4];
  for (u32 i = 0; i < 4; i++) { a[i] = k + i; b[i] = k ^ i; }
  u32 s = a[1];
  return s + b[3];
}
u32 fixed_unsure(u32 k) {
  u32 a[4], b[4];
  for (u32 i = 0; i < 4; i++) { a[i] = k + i; b[i] = k ^ i; }
  u32 s = a[1];
  return s + b[4];
}
