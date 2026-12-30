typedef unsigned char u8; typedef unsigned int u32; typedef unsigned long u64; typedef long i64;
static u8 pool[1 << 20] __attribute__((aligned(16)));
static u64 used;
unsigned long __stack_chk_guard = 0x5a17c3e9;
void abort(void) { for (;;) __asm__("brk #1"); }
void exit(int c) { (void)c; abort(); }
void ext_fail(void) { abort(); }
void __stack_chk_fail(void) { abort(); }
void *memset(void *d, int c, u64 n) { u8 *p = d; while (n--) *p++ = (u8)c; return d; }
void *memcpy(void *d, const void *s, u64 n) { u8 *p = d; const u8 *q = s; while (n--) *p++ = *q++; return d; }
void *memmove(void *d, const void *s, u64 n) { u8 *p = d; const u8 *q = s; if (p < q) return memcpy(d, s, n); while (n--) p[n] = q[n]; return d; }
int memcmp(const void *a, const void *b, u64 n) { const u8 *p = a, *q = b; for (; n--; p++, q++) if (*p != *q) return *p - *q; return 0; }
int bcmp(const void *a, const void *b, u64 n) { return memcmp(a, b, n); }
u64 strlen(const char *s) { u64 n = 0; while (s[n]) n++; return n; }
char *strchr(const char *s, int c) { for (;; s++) { if (*s == (char)c) return (char *)s; if (!*s) return 0; } }
int strcmp(const char *a, const char *b) { while (*a && *a == *b) a++, b++; return (u8)*a - (u8)*b; }
char *strcpy(char *d, const char *s) { memcpy(d, s, strlen(s) + 1); return d; }
char *stpcpy(char *d, const char *s) { u64 n = strlen(s); memcpy(d, s, n + 1); return d + n; }
char *strncpy(char *d, const char *s, u64 n) { u64 i = 0; for (; i < n && s[i]; i++) d[i] = s[i]; for (; i < n; i++) d[i] = 0; return d; }
void *malloc(u64 n) { if (n > sizeof pool - used - 32) return 0; u64 *p = (u64 *)(pool + used); p[0] = n; used += (n + 31) & ~15ul; return p + 2; }
void *calloc(u64 a, u64 b) { if (b && a > ~0ul / b) return 0; void *p = malloc(a * b); return p ? memset(p, 0, a * b) : 0; }
void *realloc(void *o, u64 n) { void *p = malloc(n); if (p && o) { u64 k = ((u64 *)o)[-2]; memcpy(p, o, k < n ? k : n); } return p; }
void free(void *p) { if (p) *(volatile u8 *)p = 0; }
int snprintf(char *d, u64 n, const char *f, ...) { u64 k = strlen(f); if (n) { u64 m = k < n - 1 ? k : n - 1; memcpy(d, f, m); d[m] = 0; } return (int)k; }
u32 ext_get(u32 x) { return x * 2654435769u >> 3; }
void ext_put(u32 x) { __asm__ volatile("" :: "r"(x)); }
i64 ext_read(u8 *p, u64 n) { return n ? (*p = 7, 1) : -1; }
u32 ext_sum(const u8 *p, u64 n) { u32 s = 0; while (n--) s += *p++; return s; }
void ext_log(const char *f, ...) { __asm__ volatile("" :: "r"(strlen(f))); }
double floor(double x) { return __builtin_floor(x); }
double rint(double x) { return __builtin_rint(x); }
double sqrt(double x) { return __builtin_sqrt(x); }
void _start(void) { abort(); }
#define ONE(op, n, t, o, e) t __aarch64_##op##n##_##o(t v, t *p) { t old = *p; *p = e; return old; }
#define CAS(n, t, o) t __aarch64_cas##n##_##o(t x, t v, t *p) { t old = *p; if (old == x) *p = v; return old; }
#define ALL(n, t, o) ONE(ldadd, n, t, o, old + v) ONE(ldclr, n, t, o, old & ~v) ONE(ldset, n, t, o, old | v) ONE(ldeor, n, t, o, old ^ v) ONE(swp, n, t, o, v) CAS(n, t, o)
#define SIZES(o) ALL(1, u8, o) ALL(2, unsigned short, o) ALL(4, u32, o) ALL(8, u64, o)
SIZES(relax) SIZES(acq) SIZES(rel) SIZES(acq_rel)
