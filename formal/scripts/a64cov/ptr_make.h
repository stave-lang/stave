static const u64 *pm_dict;
static u64 pm_ndict;
static u64 pm_state, pm_args[32], pm_budget;
static u64 pm_lend(u64 bytes, int heap, int arg);
static void pm_touch(u64 at, u64 bytes, int out);
static u64 pm_rnd(void) {
  pm_state ^= pm_state << 13;
  pm_state ^= pm_state >> 7;
  pm_state ^= pm_state << 17;
  return pm_state * 0x2545f4914f6cdd1dul >> 20;
}
static u64 pm_mask(u64 v, int size) { return size >= 8 ? v : v & ((1ul << 8 * size) - 1); }
static u64 pm_get(u64 at, int size) { return size == 1 ? *(u8 *)at : size == 2 ? *(u16 *)at : size == 4 ? *(u32 *)at : *(u64 *)at; }
static void pm_put(u64 at, u64 v, int size) {
  if (size == 1) *(u8 *)at = (u8)v;
  else if (size == 2) *(u16 *)at = (u16)v;
  else if (size == 4) *(u32 *)at = (u32)v;
  else *(u64 *)at = v;
}
static u64 pm_edge(int size) {
  static const u64 e[] = {0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 15, 16, 17, 31, 32, 33, 48, 57, 63, 64, 65, 100, 127, 128, 255, 256, 0x7fff, 0x8000, 0xffff, 0x10000, 0x10001, 0x7fffffff, 0x80000000, 0xffffffff, 0xfffffffe, 0xffffffff80000000ul, ~0ul, ~1ul, 0x7ffffffffffffffful, 0x8000000000000000ul, 0x100000000ul};
  return pm_mask(e[pm_rnd() % (sizeof e / 8)], size);
}
static u64 pm_word(void) { return pm_dict[pm_rnd() % pm_ndict]; }
static u64 pm_small(void) {
  u64 k = pm_rnd() % 8, w = pm_ndict ? pm_word() : 0;
  if (w && w <= 64 && pm_rnd() % 4 == 0) return w + pm_rnd() % 3 - 1;
  return k < 4 ? pm_rnd() % 10 : k < 5 ? 8 : k < 6 ? 16 : pm_rnd() % 41;
}
static u64 pm_near(u64 v) {
  u64 k = pm_rnd() % 8;
  return k < 3 && v ? pm_rnd() % v : (k < 6 ? v : 0 - v) + pm_rnd() % 3 - 1;
}
static u64 pm_scalar(int size, int kind, int sgn) {
  static const u64 d[] = {0, 0x3ff0000000000000ul, 0xbff0000000000000ul, 0x4059000000000000ul, 0x7ff8000000000000ul, 0x7ff0000000000000ul, 0x8000000000000000ul};
  static const u32 f[] = {0, 0x3f800000, 0xbf800000, 0x42c80000, 0x7fc00000, 0x7f800000, 0x80000000};
  u64 k = pm_rnd() % 10;
  if (kind == 2) return k & 1;
  if (kind == 1) return size == 4 ? f[k % 7] : d[k % 7];
  if (pm_ndict && pm_rnd() % 4 == 0) return pm_mask(pm_word() + (pm_rnd() % 2 ? pm_rnd() % 3 - 1 : 0), size);
  if (sgn && k == 7) return pm_mask(0 - pm_rnd() % 20, size);
  return pm_mask(k < 4 ? pm_rnd() % 41 : k < 7 ? pm_edge(size) : pm_rnd() ^ pm_rnd() << 32, size);
}
static u64 pm_count(int size, int sgn) {
  if (pm_ndict && pm_rnd() % 12 == 0) {
    u64 w = pm_dict[pm_rnd() % pm_ndict];
    if (w < 600 && w >> (8 * size - 1) == 0) return w + pm_rnd() % 2;
  }
  return sgn && pm_rnd() % 6 == 0 ? pm_mask(0 - pm_rnd() % 6, size) : pm_small();
}
static i64 pm_len(u64 v, int size, int sgn) {
  if (sgn && size < 8) v = (u64)((i64)(v << (64 - 8 * size)) >> (64 - 8 * size));
  return (i64)v < 0 ? 0 : (i64)v;
}
static u64 pm_any(void) { return pm_rnd() % 3 ? pm_rnd() << 40 | 0x1001 : 0; }
static int pm_deep(int depth) { return depth < 6; }
static int pm_more(void) {
  if (!pm_budget || pm_rnd() % 5 == 0) return 0;
  pm_budget--;
  return 1;
}
static int pm_holds(u64 at, u64 bytes, int heap);
static void pm_broken(int arg, int why);
static i64 pm_gap(u64 end, u64 p, int size) { return end < p || (end - p) % (u64)size ? -1 : (i64)((end - p) / (u64)size); }
static i64 pm_until(u64 p, int size) {
  for (i64 n = 0; n < 100000; n++) {
    if (!pm_holds(p, (u64)(n + 1) * (u64)size, 0)) return -1;
    if (!pm_get(p + (u64)n * (u64)size, size)) return n + 1;
  }
  return -1;
}
static i64 pm_text(u64 at) {
  i64 n = 0;
  while (((u8 *)at)[n]) n++;
  return n;
}
static void pm_fill(u64 p, i64 n, int size, int kind, int zero) {
  static const char text[] = "0123456789 +-.,:;=abcxyzABC \t(){}[]<>*_e01239 ==";
  static const char digits[] = "01234567890123456789012345678901234567890123456789.:,= -";
  u64 m = pm_rnd() % 15, last = 0, few[3] = {pm_scalar(size, 0, 0), pm_scalar(size, 0, 0), pm_scalar(size, 0, 0)};
  if (pm_ndict) for (int i = 0; i < 3; i++) few[i] = pm_word();
  for (i64 i = 0; i < n; i++) {
    u64 k = m == 7 ? pm_rnd() % 7 : m, v;
    if (kind) v = pm_scalar(size, kind, 0);
    else if (k == 0) v = pm_rnd() ^ pm_rnd() << 32;
    else if (k == 1) v = 0;
    else if (k == 2) v = ~0ul;
    else if (k == 3) v = pm_rnd() % 8;
    else if (k == 4) v = pm_rnd() % (u64)(n + 2);
    else if (k == 5 || k == 8) v = (u64)text[pm_rnd() % (sizeof text - 1)];
    else if (k == 10) v = (u64)digits[pm_rnd() % (sizeof digits - 1)];
    else if (k == 11) v = pm_rnd() % 12 ? (u64)" \t"[pm_rnd() % 2] : (u64)text[pm_rnd() % (sizeof text - 1)];
    else if ((k == 13 || k == 9) && pm_ndict) v = pm_word() + (k == 9 ? pm_rnd() % 3 - 1 : 0);
    else if (k == 14) v = few[pm_rnd() % 3];
    else if (k == 12) v = pm_scalar(size, 0, 0);
    else if (k == 6) v = last += pm_rnd() % 5;
    else v = pm_edge(size);
    if (zero) v = i == n - 1 ? 0 : pm_mask(v, size) ? v : 'a' + pm_rnd() % 20;
    pm_put(p + (u64)i * (u64)size, pm_mask(v, size), size);
  }
}
static void pm_begin(const char *name, u64 no) {
  u64 h = 1469598103934665603ul;
  for (; *name; name++) h = (h ^ (u8)*name) * 1099511628211ul;
  pm_state = (h ^ (no + 1) * 0x9e3779b97f4a7c15ul) | 1;
  for (int i = 0; i < 6; i++) pm_rnd();
  pm_budget = no % 7;
}
