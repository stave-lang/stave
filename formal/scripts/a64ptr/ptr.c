typedef unsigned char u8;
typedef unsigned int u32;
typedef unsigned long u64;
typedef int i32;
typedef unsigned long size_t;

struct vec { u32 *p; u64 n; };
struct two { u64 tag; u8 *b; u32 *w; u32 n; };
struct node { struct node *next; u32 v; };
struct tree { struct tree *l, *r; u64 key; };
struct part { u32 a, b; };
struct pair { u32 k, v; };
struct outer { u64 tag; struct vec *in; };
struct opt { u32 *p; u32 n; };
struct twice { struct node *a; u32 k; struct part in; };

u32 f_sum_ok(struct vec *v, u64 n) { u32 s = 0; u32 *p = v->p; for (u64 i = 0; i < n; i++) s += p[i]; return s; }
u32 f_first_ok(struct vec *v) { return v->p[0]; }
void f_set_ok(struct vec *v, u32 x) { v->p[0] = x; v->n = 1; }
u32 f_two_ok(struct two *v) { return v->b[0] + v->w[1]; }
void f_copy_ok(struct vec *a, struct vec *b) { a->p[0] = b->p[0]; a->p[1] = b->p[1]; }
u32 f_len_ok(struct opt *v) { u32 s = 0; for (u32 i = 0; i < v->n; i++) s += v->p[i]; return s; }
u32 f_get_ok(struct opt *v, u32 i) { return i < v->n ? v->p[i] : 0; }
void f_fill_ok(struct opt *v, u32 x) { for (u32 i = 0; i < v->n; i++) v->p[i] = x; }
u32 l_sum_ok(struct node *l) { u32 s = 0; for (; l; l = l->next) s += l->v; return s; }
u32 l_len_ok(const struct node *l) { u32 n = 0; while (l) { n++; l = l->next; } return n; }
struct node *l_find_ok(struct node *l, u32 v) { while (l && l->v != v) l = l->next; return l; }
struct node *l_last_ok(struct node *l) { while (l->next) l = l->next; return l; }
void l_add_ok(struct node *l, u32 x) { for (; l; l = l->next) l->v += x; }
struct node *l_turn_ok(struct node *l) { struct node *p = 0; while (l) { struct node *n = l->next; l->next = p; p = l; l = n; } return p; }
u64 t_find_ok(struct tree *t, u64 k) { while (t) { if (t->key == k) return 1; t = k < t->key ? t->l : t->r; } return 0; }
u64 t_min_ok(struct tree *t) { while (t->l) t = t->l; return t->key; }
u32 a_sum_ok(struct pair *a, u32 n) { u32 s = 0; for (u32 i = 0; i < n; i++) s += a[i].v; return s; }
u32 a_find_ok(struct pair *a, u32 n, u32 k) { for (u32 i = 0; i < n; i++) if (a[i].k == k) return a[i].v; return 0; }
u32 p_sum_ok(u32 **a, u32 n) { u32 s = 0; for (u32 i = 0; i < n; i++) s += *a[i]; return s; }
u32 p_grid_ok(u32 **a, u32 n) { u32 s = 0; for (u32 i = 0; i < n; i++) for (u32 j = 0; j < 4; j++) s += a[i][j]; return s; }
void o_put_ok(u32 **out, u32 *p) { *out = p; }
u32 n_in_ok(struct outer *o) { return o->in->p[1]; }
u32 n_two_ok(struct twice *t) { u32 s = t->k + t->in.b; if (t->a) s += t->a->v; return s; }
u32 q_null_ok(const u32 *p, u32 n) { u32 s = 0; if (!p) return 0; for (u32 i = 0; i < n; i++) s += p[i]; return s; }
u32 s_neg_ok(const u32 *p, i32 n) { u32 s = 0; for (i32 i = 0; i < n; i++) s += p[i]; return s; }
u32 m_mul_ok(const u32 *p, u32 r, u32 c) { u32 s = 0; for (u64 i = 0; i < (u64)r * c; i++) s += p[i]; return s; }
u32 q_field_ok(struct opt *v) { return v->p ? v->p[0] : 0; }

u32 f_first_bad(struct vec *v) { return v->p[2]; }
u32 f_len_bad(struct opt *v) { u32 s = 0; for (u32 i = 0; i <= v->n; i++) s += v->p[i]; return s; }
u32 l_last_bad(struct node *l) { while (l->next) l = l->next; return l->next->v; }
u32 l_sum_bad(struct node *l) { u32 s = 0; do { s += l->v; l = l->next; } while (l); return s; }
u32 q_field_bad(struct opt *v) { return v->p[0]; }
u32 p_sum_bad(u32 **a, u32 n) { u32 s = 0; for (u32 i = 0; i <= n; i++) s += *a[i]; return s; }

void *malloc(size_t);
void free(void *);
void *memset(void *, int, size_t);
void *memcpy(void *, const void *, size_t);
_Noreturn void abort(void);

u32 *h_fill_ok(u32 n, u32 x) { u32 *p = malloc((u64)n * 4); if (!p) return 0; for (u32 i = 0; i < n; i++) p[i] = x; return p; }
u32 *h_zero_ok(u32 n) { u32 *p = malloc((u64)n * 4); if (p) memset(p, 0, (u64)n * 4); return p; }
u32 h_sum_ok(const u32 *a, u32 n) { u32 *p = malloc((u64)n * 4 + 4), s = 0; if (!p) return 0; for (u32 i = 0; i < n; i++) p[i] = a[i] * 3; for (u32 i = 0; i < n; i++) s += p[i]; free(p); return s; }
u64 *h_must_ok(u64 x) { u64 *p = malloc(16); if (!p) abort(); p[0] = x; p[1] = x; return p; }
struct node *h_push_ok(struct node *l, u32 v) { struct node *n = malloc(sizeof *n); if (!n) return l; n->next = l; n->v = v; return n; }
void h_drop_ok(struct node *l) { while (l) { struct node *n = l->next; free(l); l = n; } }
struct node *h_pop_ok(struct node *l) { if (!l) return 0; struct node *n = l->next; free(l); return n; }
u32 *h_fill_bad(u32 n, u32 x) { u32 *p = malloc((u64)n * 4); for (u32 i = 0; i < n; i++) p[i] = x; return p; }
u32 *h_over_bad(u32 n, u32 x) { u32 *p = malloc((u64)n * 4); if (!p) return 0; for (u32 i = 0; i <= n; i++) p[i] = x; return p; }
void h_drop_bad(struct node *l) { while (l) { free(l); l = l->next; } }
void h_twice_bad(u32 *p, u32 n) { free(p); if (n > 7) free(p); }
u32 h_give_ok(u32 *p, u32 n) { u32 s = 0; for (u32 i = 0; i < n; i++) s += p[i]; free(p); return s; }
u32 h_late_bad(u32 x) { u32 *p = malloc(4); if (!p) return 0; *p = x; free(p); return *p; }
