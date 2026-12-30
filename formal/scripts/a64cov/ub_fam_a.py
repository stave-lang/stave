from ub_core import fam, table


@fam('read')
def rdsum(r):
    t = r.choice(['u8', 'u16', 'u32', 'i16'])
    body = '''
u32 $n_$w(const $t *p, u32 n)
{
  u32 s = $k;
  for (u32 i = 0; $c; i++)$m
    s = s * 31 + (u32)p[i];
  return s;
}
'''
    return dict(twins=body, ok=dict(c='i < n'), bad=dict(c='i <= n'), v=dict(t=t, k=r.randrange(1, 1000)), args=[t + '*@1', 'u32'], ret='u32', tries=[{1: 0}, {1: 9}, {1: 1}], trigger='any n')


@fam('read')
def rdtab(r):
    t, k = r.choice(['u8', 'u16', 'u32']), r.randrange(9, 40)
    top = {'u8': 250, 'u16': 60000, 'u32': 1 << 30}[t]
    head = 'static const $t $n_tab[$k] = {' + ', '.join(str(r.randrange(1, top)) for _ in range(k)) + '};\n'
    body = '''
u32 $n_$w(u32 x)
{
  if (x $c $k)$m
    return 0;
  return $n_tab[x];
}
'''
    return dict(head=head, twins=body, ok=dict(c='>='), bad=dict(c='>'), v=dict(t=t, k=k), args=['u32'], ret='u32', tries=[{0: k}, {0: k - 1}], trigger='x == size of the table')


@fam('read')
def rdlocal(r):
    k = r.choice([8, 16])
    body = '''
u32 $n_$w(u32 x, u32 i)
{
  u32 a[$k];
  for (u32 j = 0; j < $k; j++)
    a[j] = x * (j + $q);
  return a[i & $c];$m
}
'''
    return dict(twins=body, ok=dict(c=k - 1), bad=dict(c=k * 32 - 1), v=dict(k=k, q=r.randrange(1, 9)), args=['u32', 'u32'], ret='u32', tries=[{1: k * 32 - 1}, {1: k * 16}], trigger='i above the array')


@fam('read')
def rdlast(r):
    t = r.choice(['u16', 'u32', 'u64'])
    body = '''
$t $n_$w(const $t *p, u32 n)
{
$c  $t a = p[n - 1];$m
  if (a == $k)
    return 1;
  return a;
}
'''
    return dict(twins=body, ok=dict(c='  if (n == 0)\n    return 0;\n'), bad=dict(c=''), v=dict(t=t, k=r.randrange(2, 99)), args=[t + '*@1', 'u32'], ret=t, tries=[{1: 0}], trigger='n == 0')


@fam('write')
def wrfill(r):
    t = r.choice(['u8', 'u16', 'u32', 'u64'])
    body = '''
void $n_$w($t *p, u32 n, $t v)
{
  for (u32 i = 0; $c; i++)$m
    p[i] = ($t)(v + i);
}
'''
    return dict(twins=body, ok=dict(c='i < n'), bad=dict(c='i <= n'), v=dict(t=t), args=[t + '*@1', 'u32', t], ret='void', tries=[{1: 0}, {1: 6}], trigger='any n')


@fam('write')
def wrlocal(r):
    k = r.choice([16, 24, 32])
    body = '''
u32 $n_$w(const u8 *p, u32 n)
{
  u8 a[$k] = {0};
  u32 s = 0;
$c  for (u32 i = 0; i < n; i++)
    a[i] = (u8)(p[i] ^ $q);$m
  for (u32 i = 0; i < $k; i++)
    s = s * 7 + a[i];
  return s;
}
'''
    return dict(twins=body, ok=dict(c='  if (n > $k)\n    n = $k;\n'), bad=dict(c=''), v=dict(k=k, q=r.randrange(1, 255)), args=['u8*@1', 'u32'], ret='u32', tries=[{1: 400}, {1: k}, {1: k + 90}], trigger='n above the array')


@fam('write')
def wrglob(r):
    k = r.randrange(5, 30)
    head = 'static u32 $n_g_ok[$k];\nstatic u32 $n_g_bad[$k];\n'
    body = '''
u32 $n_$w(u32 i, u32 v)
{
  if (i $c $k)$m
    return 1;
  $n_g_$w[i] = v;
  return $n_g_$w[(i + 1) % $k];
}
'''
    return dict(head=head, twins=body, ok=dict(c='>='), bad=dict(c='>'), v=dict(k=k), args=['u32', 'u32'], ret='u32', tries=[{0: k}, {0: k - 1}], trigger='i == size of the array')


@fam('write')
def wrheap(r):
    t = r.choice(['u16', 'u32', 'u64'])
    k = r.choice([32, 50, 64])
    body = '''
u32 $n_$w(u32 n)
{
  u32 s = 0;
  if (n == 0 || n > $k)
    return 0;
  $t *p = ($t *)malloc($c);$m
  if (!p)
    return 1;
  for (u32 i = 0; i < n; i++)
    p[i] = ($t)(i * $q);
  for (u32 i = 0; i < n; i++)
    s += (u32)p[i] ^ i;
  free(p);
  return s;
}
'''
    return dict(twins=body, ok=dict(c='n * sizeof($t)'), bad=dict(c='n'), v=dict(t=t, k=k, q=r.randrange(3, 77)), args=['u32'], ret='u32', tries=[{0: 5}, {0: k}, {0: 1}], trigger='n > 0', use=['malloc', 'free'])


@fam('null')
def nlopt(r):
    t = r.choice(['u32', 'u64', 'u16'])
    k = r.choice([2, 4])
    body = '''
$t $n_$w(const $t *p, $t d)
{
$c  $t a = p[0];$m
  $t b = p[$k];
  return ($t)(a + b + d);
}
'''
    return dict(twins=body, ok=dict(c='  if (!p)\n    return d;\n'), bad=dict(c=''), v=dict(t=t, k=k - 1), args=[t + '*#' + str(k) + '?', t], ret=t, tries=[{0: None}], trigger='p == null')


@fam('null')
def nlalloc(r):
    k = r.choice([4, 8, 16])
    body = '''
u32 $n_$w(u32 x)
{
  u32 *p = (u32 *)malloc($k * sizeof(u32));
$c  p[0] = x;$m
  p[$q] = x ^ 5;
  x = ext_sum((const u8 *)p, 4) ^ p[$q];
  free(p);
  return x;
}
'''
    return dict(twins=body, ok=dict(c='  if (!p)\n    return 1;\n'), bad=dict(c=''), v=dict(k=k, q=k - 1), args=['u32'], ret='u32', tries=[{'M': 1}], trigger='malloc gives null', use=['malloc', 'free', 'ext_sum'])


@fam('null')
def nlfind(r):
    head = '''
__attribute__((noinline)) const u32 *$n_find_ok(const u32 *p, u32 n, u32 k)
{
  for (u32 i = 0; i < n; i++)
    if (p[i] == k)
      return p + i;
  return 0;
}
'''
    body = '''
u32 $n_$w(const u32 *p, u32 n, u32 k)
{
  const u32 *q = $n_find_ok(p, n, k * $a);
$c  return *q + $b;$m
}
'''
    return dict(head=head, twins=body, ok=dict(c='  if (!q)\n    return 0;\n'), bad=dict(c=''), v=dict(a=r.choice([1, 3, 5]), b=r.randrange(1, 50)), args=['u32*@1', 'u32', 'u32'], ret='u32',
                helpers={'find_ok': (['u32*@1', 'u32', 'u32'], {'ptr': 'u32', 'in': 0, 'null': True})}, tries=[{1: 0}, {1: 4}], trigger='k is not in the array')


@fam('null')
def nllist(r):
    head = 'struct $n_s {\n  struct $n_s *next;\n  u64 v;\n};\n'
    body = '''
u64 $n_$w(const struct $n_s *p)
{
  u64 s = $k;
$c  while (p->next) {$m
    s += p->v;
    p = p->next;
  }
  return s ^ p->v;
}
'''
    return dict(head=head, twins=body, ok=dict(c='  if (!p)\n    return s;\n'), bad=dict(c=''), v=dict(k=r.randrange(1, 99)), args=[{'ptr': 'u64', 'count': 2, 'type': 'struct $n_s', 'link': [0], 'null': True}], ret='u64',
                tries=[{0: None}], trigger='empty list')


@fam('freed')
def fruse(r):
    k = r.choice([4, 8])
    ok = '''
u32 $n_ok(u32 x)
{
  u32 *p = (u32 *)malloc($k * sizeof(u32));
  if (!p)
    return 0;
  for (u32 i = 0; i < $k; i++)
    p[i] = x + i * $q;
  ext_put(p[1]);
  u32 a = p[$j];$m
  free(p);
  return a;
}
'''
    bad = '''
u32 $n_bad(u32 x)
{
  u32 *p = (u32 *)malloc($k * sizeof(u32));
  if (!p)
    return 0;
  for (u32 i = 0; i < $k; i++)
    p[i] = x + i * $q;
  ext_put(p[1]);
  free(p);
  u32 a = p[$j];$m
  return a;
}
'''
    return dict(okt=ok, badt=bad, v=dict(k=k, q=r.randrange(1, 30), j=r.randrange(2, k)), args=['u32'], ret='u32', trigger='any', use=['malloc', 'free', 'ext_put'])


@fam('freed')
def frlist(r):
    head = 'struct $n_s {\n  u64 v;\n  struct $n_s *next;\n};\n'
    ok = '''
u32 $n_ok(struct $n_s *p)
{
  u32 n = 0;
  while (p) {
    struct $n_s *q = p->next;$m
    free(p);
    p = q;
    n += $k;
  }
  return n;
}
'''
    bad = '''
u32 $n_bad(struct $n_s *p)
{
  u32 n = 0;
  while (p) {
    free(p);
    p = p->next;$m
    n += $k;
  }
  return n;
}
'''
    return dict(head=head, okt=ok, badt=bad, v=dict(k=r.randrange(1, 9)), args=[{'ptr': 'u64', 'count': 2, 'type': 'struct $n_s', 'link': [8], 'null': True, 'heap': True}], ret='u32', trigger='list with a node', use=['free'])


@fam('freed')
def frgrow(r):
    k = r.choice([2, 4])
    body = '''
u32 $n_$w(u32 x)
{
  u32 *p = (u32 *)malloc($k * sizeof(u32));
  if (!p)
    return 0;
  for (u32 i = 0; i < $k; i++)
    p[i] = x ^ i;
  u32 *q = (u32 *)realloc(p, $l * sizeof(u32));
  if (!q) {
    free(p);
    return 0;
  }
  q[$k] = $c[1];$m
  u32 a = q[$k] + q[0];
  free(q);
  return a;
}
'''
    return dict(twins=body, ok=dict(c='q'), bad=dict(c='p'), v=dict(k=k, l=k * r.choice([2, 4])), args=['u32'], ret='u32', trigger='realloc moves the block', use=['malloc', 'free', 'realloc'])


@fam('freed')
def frearly(r):
    k = r.choice([4, 6, 8])
    body = '''
u32 $n_$w(u32 x, u32 flag)
{
  u16 *p = (u16 *)malloc($k * sizeof(u16));
  if (!p)
    return 0;
  p[0] = (u16)x;
  p[1] = (u16)(x >> 16);
  x = ext_sum((const u8 *)p, 4);
  if (flag > $q) {
    free(p);
$c  }
  u32 a = p[0] + p[1];$m
  free(p);
  return a ^ x;
}
'''
    return dict(twins=body, ok=dict(c='    return 1;\n'), bad=dict(c='    ext_put(flag);\n'), v=dict(k=k, q=r.randrange(3, 100)), args=['u32', 'u32'], ret='u32', tries=[{1: 200}, {1: 0}], trigger='flag above the limit', use=['malloc', 'free', 'ext_put', 'ext_sum'])


@fam('freed_twice')
def fterr(r):
    body = '''
i32 $n_$w(u32 x)
{
  i32 e = 0;
  u32 *p = (u32 *)malloc($k);
  if (!p)
    return -1;
  p[0] = ext_get(x);
  if (p[0] > $q) {
    e = -2;
$c    goto out;$m
  }
  ext_sum((const u8 *)p, 4);
out:
  free(p);
  return e;
}
'''
    return dict(twins=body, ok=dict(c=''), bad=dict(c='    free(p);\n'), v=dict(k=r.choice([16, 24]), q=r.randrange(2, 20)), args=['u32'], ret='i32', trigger='value above the limit', use=['malloc', 'free', 'ext_sum', 'ext_get'])


@fam('freed_twice')
def ftmid(r):
    t = r.choice(['u8', 'u16', 'u32'])
    body = '''
u32 $n_$w(u32 x)
{
  $t *p = ($t *)malloc(8 * sizeof($t));
  if (!p)
    return 0;
  $t *q = p;
  u32 s = 0;
  for (u32 i = 0; i < 8; i++)
    p[i] = ($t)(x + i);
  while (q < p + $k)
    s = s * $a + *q++;
  s ^= ext_sum((const u8 *)p, 8 * sizeof($t));
  free($c);$m
  return s;
}
'''
    return dict(twins=body, ok=dict(c='p'), bad=dict(c='q'), v=dict(t=t, k=r.randrange(2, 8), a=r.choice([3, 5, 7])), args=['u32'], ret='u32', trigger='any', use=['malloc', 'free', 'ext_sum'])


@fam('freed_twice')
def ftalias(r):
    body = '''
u32 $n_$w(u32 x, u32 y)
{
  u32 *p = (u32 *)malloc(16);
  if (!p)
    return 0;
  u32 *q = p;
  p[0] = x;
  if (y > $k) {
    q = (u32 *)malloc(16);
    if (!q) {
      free(p);
      return 0;
    }
    q[0] = y;
  }
  u32 s = p[0] ^ q[0];
  free(p);
  $cfree(q);$m
  return s;
}
'''
    return dict(twins=body, ok=dict(c='if (q != p)\n    '), bad=dict(c=''), v=dict(k=r.randrange(1, 1000)), args=['u32', 'u32'], ret='u32', tries=[{1: 0}, {1: 5000}], trigger='y at most the limit', use=['malloc', 'free'])


@fam('freed_twice')
def ftstack(r):
    k = r.choice([8, 16, 32])
    body = '''
u32 $n_$w(const u8 *s, u32 n)
{
  u8 b[$k];
  u8 *p = b;
  u32 h = 0;
  if (n > $k) {
    p = (u8 *)malloc(n);
    if (!p)
      return 0;
  }
  for (u32 i = 0; i < n; i++)
    p[i] = (u8)(s[i] + $q);
  h = ext_sum(p, n);
  $cfree(p);$m
  return h;
}
'''
    return dict(twins=body, ok=dict(c='if (p != b)\n    '), bad=dict(c=''), v=dict(k=k, q=r.randrange(1, 200)), args=['u8*@1', 'u32'], ret='u32', tries=[{1: k + 3}, {1: k}, {1: 3}], trigger='short input', use=['malloc', 'free', 'ext_sum'])


@fam('unwritten')
def uwif(r):
    body = '''
u32 $n_$w(u32 x, u32 y)
{
  u32 a$c;$m
  if (x > $k)
    a = y * $q;
  ext_put(x);
  return a + 1;
}
'''
    return dict(twins=body, ok=dict(c=' = 0'), bad=dict(c=''), v=dict(k=r.randrange(1, 1000), q=r.randrange(2, 9)), args=['u32', 'u32'], ret='u32', tries=[{0: 0}, {0: 2000}], trigger='x at most the limit', use=['ext_put'])


@fam('unwritten')
def uwout(r):
    head = '''
__attribute__((noinline)) u32 $n_get_ok(const u32 *p, u32 n, u32 i, u32 *out)
{
  if (i >= n)
    return 0;
  *out = p[i] ^ $q;
  return 1;
}
'''
    body = '''
u32 $n_$w(const u32 *p, u32 n, u32 i)
{
  u32 v;
  $c$m
  return v * 3;
}
'''
    return dict(head=head, twins=body, ok=dict(c='if (!$n_get_ok(p, n, i, &v))\n    return 0;'), bad=dict(c='$n_get_ok(p, n, i, &v);'), v=dict(q=r.randrange(1, 9999)), args=['u32*@1', 'u32', 'u32'], ret='u32',
                helpers={'get_ok': (['u32*@1', 'u32', 'u32', 'u32*#1^'], 'u32')}, tries=[{1: 4, 2: 4}, {1: 4, 2: 3}], trigger='i at least n')


@fam('unwritten')
def uwswitch(r):
    a = [r.randrange(1, 5000) for _ in range(3)]
    body = '''
u32 $n_$w(u32 op, u32 x)
{
  u32 s;
  switch (op) {
  case 0:
    s = x + $a;
    break;
  case 1:
    s = x ^ $b;
    break;
  case 2:
    s = x * $d;
    break;
$c  }
  ext_put(op);
  return s;$m
}
'''
    return dict(twins=body, ok=dict(c='  default:\n    s = 0;\n    break;\n'), bad=dict(c=''), v=dict(a=a[0], b=a[1], d=a[2]), args=['u32', 'u32'], ret='u32', tries=[{0: 3}, {0: 1}, {0: 77}], trigger='op above 2', use=['ext_put'])


@fam('unwritten')
def uwbest(r):
    t = r.choice(['i32', 'u32', 'i64'])
    body = '''
$t $n_$w(const $t *p, u32 n)
{
  $t best$c;$m
  u32 seen = 0;
  for (u32 i = 0; i < n; i++) {
    if (p[i] % $k == 0 && (!seen || p[i] > best)) {
      best = p[i];
      seen = 1;
    }
  }
  return best;
}
'''
    return dict(twins=body, ok=dict(c=' = 0'), bad=dict(c=''), v=dict(t=t, k=r.choice([3, 5, 7])), args=[t + '*@1', 'u32'], ret=t, tries=[{1: 0}, {0: [1, 2], 1: 2}], trigger='no element fits')


@fam('div0')
def dvarg(r):
    t = r.choice(['u32', 'u64', 'u16'])
    body = '''
$t $n_$w($t a, $t b)
{
$c  return ($t)((a + $k) / b);$m
}
'''
    return dict(twins=body, ok=dict(c='  if (b == 0)\n    return 0;\n'), bad=dict(c=''), v=dict(t=t, k=r.randrange(1, 99)), args=[t, t], ret=t, tries=[{1: 0}], trigger='b == 0')


@fam('div0')
def dvavg(r):
    body = '''
u32 $n_$w(const u16 *p, u32 n, u32 min)
{
  u32 s = 0;
  u32 k = 0;
  for (u32 i = 0; i < n; i++) {
    if (p[i] >= min) {
      s += p[i];
      k++;
    }
  }
$c  return s / k + $q;$m
}
'''
    return dict(twins=body, ok=dict(c='  if (k == 0)\n    return 0;\n'), bad=dict(c=''), v=dict(q=r.randrange(1, 9)), args=['u16*@1', 'u32', 'u32'], ret='u32', tries=[{1: 0}, {1: 3, 2: 1 << 20}, {1: 3, 2: 0}], trigger='no element is large enough')


@fam('div0')
def dvdiff(r):
    k = r.randrange(2, 200)
    body = '''
u32 $n_$w(u32 x, u32 lo, u32 hi)
{
  if (hi $c lo)$m
    return 0;
  return (x % $k) * 100 / (hi - lo);
}
'''
    return dict(twins=body, ok=dict(c='<='), bad=dict(c='<'), v=dict(k=k), args=['u32', 'u32', 'u32'], ret='u32', tries=[{1: 5, 2: 5}, {1: 1, 2: 9}], trigger='lo == hi')


@fam('div0')
def dvhash(r):
    head = 'struct $n_s {\n  u32 size;\n  u32 used;\n};\n'
    body = '''
u32 $n_$w(const struct $n_s *t, u32 key)
{
  u32 h = key * $ku;
$c  return h % t->size;$m
}
'''
    return dict(head=head, twins=body, ok=dict(c='  if (t->size == 0)\n    return 0;\n'), bad=dict(c='  if (t->used > t->size)\n    return 0;\n'), v=dict(k=r.randrange(1 << 20, 1 << 30) | 1), args=[{'ptr': 'u32', 'count': 2, 'type': 'struct $n_s'}, 'u32'], ret='u32',
                tries=[{0: [0, 0]}, {0: [7, 2]}], trigger='empty table')


@fam('min_div')
def mddiv(r):
    t = r.choice(['i32', 'i64'])
    m = {'i32': '(-2147483647 - 1)', 'i64': '(-9223372036854775807l - 1)'}[t]
    body = '''
$t $n_$w($t a, $t b)
{
  if (b == 0)
    return 0;
$c  return a / b;$m
}
'''
    lo = -(1 << (31 if t == 'i32' else 63))
    return dict(twins=body, ok=dict(c='  if (b == -1 && a == $min)\n    return a;\n'), bad=dict(c=''), v=dict(t=t, min=m), args=[t, t], ret=t, tries=[{0: lo, 1: -1}, {0: lo, 1: 2}], trigger='smallest number by -1')


@fam('min_div')
def mdrem(r):
    k = r.randrange(1, 50)
    body = '''
i32 $n_$w(i32 a, i32 b)
{
  if (b == 0$c)$m
    return $k;
  return a % b;
}
'''
    return dict(twins=body, ok=dict(c=' || b == -1'), bad=dict(c=''), v=dict(k=k), args=['i32', 'i32'], ret='i32', tries=[{0: -1 << 31, 1: -1}, {0: 9, 1: 2}], trigger='smallest number by -1')


@fam('min_div')
def mdbuf(r):
    body = '''
void $n_$w(i32 *p, u32 n, i32 d)
{
  if (d == 0)
    return;
  for (u32 i = 0; i < n; i++) {
$c    p[i] = p[i] / d;$m
  }
}
'''
    k = r.randrange(1, 9)
    return dict(twins=body, ok=dict(c='    if (d == -1 && p[i] < -2147483647)\n      continue;\n'), bad=dict(c='    if (p[i] == $k)\n      continue;\n'), v=dict(k=k), args=['i32*@1', 'u32', 'i32'], ret='void',
                tries=[{0: [5, -1 << 31], 1: 2, 2: -1}, {0: [5, 7], 1: 2, 2: 3}], trigger='an element is the smallest number, d == -1')


@fam('min_div')
def mdscale(r):
    head = 'struct $n_s {\n  i32 mul;\n  i32 div;\n};\n'
    body = '''
i32 $n_$w(const struct $n_s *s, i32 x)
{
  i32 d = s->div;
  if (d == 0)
    d = $k;
$c  return x / d;$m
}
'''
    return dict(head=head, twins=body, ok=dict(c='  if (x < -2147483647)\n    x = -2147483647;\n'), bad=dict(c='  if (x == 0)\n    return s->mul;\n'), v=dict(k=r.randrange(1, 9)),
                args=[{'ptr': 'u32', 'count': 2, 'type': 'struct $n_s'}, 'i32'], ret='i32', tries=[{0: [1, 0xffffffff], 1: -1 << 31}, {0: [1, 2], 1: 9}], trigger='smallest number, div == -1')


@fam('shift')
def shleft(r):
    t = r.choice(['u32', 'u64'])
    w = 32 if t == 'u32' else 64
    body = '''
$t $n_$w($t x, u32 k)
{
$c  return (x ^ $q) << k;$m
}
'''
    return dict(twins=body, ok=dict(c='  if (k >= $b)\n    return 0;\n'), bad=dict(c=''), v=dict(t=t, b=w, q=r.randrange(1, 99)), args=[t, 'u32'], ret=t, tries=[{1: w}, {1: w - 1}], trigger='k at least the width')


@fam('shift')
def shrot(r):
    body = '''
u32 $n_$w(u32 x, u32 k)
{
  k %= 32;
$c  u32 hi = x << k;
  ext_put(hi);
  return x >> (32 - k);$m
}
'''
    return dict(twins=body, ok=dict(c='  if (k == 0)\n    return $q;\n'), bad=dict(c='  if (x == $q)\n    return 0;\n'), v=dict(q=r.randrange(1, 99)), args=['u32', 'u32'], ret='u32', tries=[{1: 0}, {1: 32}, {1: 5}], trigger='k a multiple of 32', use=['ext_put'])


@fam('shift')
def shbytes(r):
    n = r.choice([4, 3])
    body = '''
u32 $n_$w(const u8 *p, u32 n)
{
  u32 v = 0;
$c  for (u32 i = 0; i < n; i++)
    v |= (u32)p[i] << (i * 8);$m
  return v;
}
'''
    return dict(twins=body, ok=dict(c='  if (n > $k)\n    n = $k;\n'), bad=dict(c=''), v=dict(k=n), args=['u8*@1', 'u32'], ret='u32', tries=[{1: 5}, {1: 2}], trigger='more than 4 bytes')


@fam('shift')
def shneg(r):
    k = r.choice([8, 16, 24])
    body = '''
u32 $n_$w(u32 x, i32 k)
{
  if (k > $k$c)$m
    return x;
  return x >> ($k - k);
}
'''
    return dict(twins=body, ok=dict(c=' || k < 0'), bad=dict(c=''), v=dict(k=k), args=['u32', 'i32'], ret='u32', tries=[{1: -20}, {1: -40}, {1: 3}], trigger='negative k')


@fam('contract')
def ctcopy(r):
    k = r.choice([16, 32, 48])
    body = '''
u32 $n_$w(const u8 *p, u64 n)
{
  u8 b[$k];
$c  memcpy(b, p, n);$m
  return ext_sum(b, n);
}
'''
    return dict(twins=body, ok=dict(c='  if (n > sizeof(b))\n    n = sizeof(b);\n'), bad=dict(c=''), v=dict(k=k), args=['u8*@1', 'u64'], ret='u32', tries=[{1: 700}, {1: k}, {1: 0}], trigger='n above the array', use=['memcpy', 'ext_sum'])


@fam('contract')
def ctover(r):
    t = r.choice(['u8', 'u32', 'u64'])
    body = '''
u32 $n_$w($t *p, u32 n)
{
  if (n < 2)
    return 0;
  $c(p, p + 1, (u64)(n - 1) * sizeof($t));$m
  return n - 1;
}
'''
    return dict(twins=body, ok=dict(c='memmove'), bad=dict(c='memcpy'), v=dict(t=t), args=[t + '*@1', 'u32'], ret='u32', tries=[{1: 9}, {1: 2}, {1: 40}], trigger='n above 2', use=['memcpy', 'memmove'])


@fam('contract')
def ctneg(r):
    k = r.choice([16, 32])
    body = '''
i32 $n_$w(u8 *d, const u8 *p, i32 n)
{
  if (n > $k$c)$m
    return -1;
  memcpy(d, p, (u64)n);
  return n;
}
'''
    return dict(twins=body, ok=dict(c=' || n < 0'), bad=dict(c=''), v=dict(k=k), args=['u8*#' + str(k), 'u8*@2', 'i32'], ret='i32', tries=[{2: -1}, {2: 7}, {2: k}], trigger='negative n', use=['memcpy'])


@fam('contract')
def ctstr(r):
    k = r.choice([8, 16, 24])
    body = '''
u32 $n_$w(const char *s)
{
  char b[$k];
$c  strcpy(b, s);$m
  return ext_sum((const u8 *)b, strlen(b));
}
'''
    return dict(twins=body, ok=dict(c='  if (strlen(s) >= sizeof(b))\n    return 0;\n'), bad=dict(c=''), v=dict(k=k), args=['u8*0'], ret='u32', tries=[{0: [66] * 300 + [0]}, {0: [66] * 3 + [0]}], trigger='long text', use=['strcpy', 'strlen', 'ext_sum'])


@fam('nullfn')
def nfcall(r):
    body = '''
u32 $n_$w(u32 (*f)(u32), u32 x)
{
$c  return f(x + $k) ^ 1;$m
}
'''
    return dict(twins=body, ok=dict(c='  if (!f)\n    return x;\n'), bad=dict(c=''), v=dict(k=r.randrange(1, 50)), args=[{'fn': ['u32'], 'ret': 'u32', 'null': True}, 'u32'], ret='u32', tries=[{0: None}], trigger='f == null')


@fam('nullfn')
def nfhole(r):
    n = r.choice([4, 6])
    hole = r.randrange(0, n)
    body = '''
u32 $n_$w(u32 i, u32 x)
{
  if (i >= $k)
    return 0;
$c  return $n_tab[i](x) + 1;$m
}
'''
    return dict(head=table(r, n, hole), twins=body, ok=dict(c='  if (!$n_tab[i])\n    return 1;\n'), bad=dict(c=''), v=dict(k=n), args=['u32', 'u32'], ret='u32', helpers={f'f{i}_ok': (['u32'], 'u32') for i in range(n) if i != hole},
                tries=[{0: i} for i in range(n + 1)], trigger='the empty entry')


@fam('nullfn')
def nfindex(r):
    n = r.choice([3, 5])
    head = table(r, n, None)
    i = head.rindex('\nstatic u32 (*const')
    ent = head[head.index('{', i):head.rindex(';')]
    head = head[:i] + '\nstruct $n_s {\n  u32 (*f[$k])(u32);\n  u64 magic;\n};\n\nstatic const struct $n_s $n_tab = {' + ent + ', 0x5bd1e995};\n'
    body = '''
u32 $n_$w(u32 i, u32 x)
{
  if (i $c $k)$m
    return 0;
  return $n_tab.f[i](x) + (u32)$n_tab.magic;
}
'''
    return dict(head=head, twins=body, ok=dict(c='>='), bad=dict(c='>'), v=dict(k=n), args=['u32', 'u32'], ret='u32', helpers={f'f{i}_ok': (['u32'], 'u32') for i in range(n)}, tries=[{0: i} for i in range(n + 1)], trigger='i == size of the table')


@fam('nullfn')
def nfops(r):
    head = 'struct $n_s {\n  u32 (*get)(u32);\n  u32 (*put)(u32);\n  u32 x;\n  u32 y;\n};\n'
    f = r.choice(['get', 'put'])
    body = '''
u32 $n_$w(const struct $n_s *s)
{
  u32 a = s->x;
  if ($c)$m
    a = s->$f(a);
  return a + s->y;
}
'''
    fn = {'fn': ['u32'], 'ret': 'u32', 'null': True}
    return dict(head=head, twins=body, ok=dict(c='s->$f'), bad=dict(c='s->y'), v=dict(f=f), args=[{'ptr': 'u64', 'count': 3, 'type': 'struct $n_s', 'fields': [dict(fn, at=0), dict(fn, at=8)]}], ret='u32', tries=[{0: [0, 0, 7 << 32 | 5], 'fields': 0}, {0: [0, 0, 7 << 32 | 5], 'fields': 1}], trigger='entry not set')


@fam('end')
def enstep(r):
    k = r.choice([100, 200, 500])
    body = '''
u32 $n_$w(u32 n, u32 s)
{
  u32 a = 0;
  if (n > $k || s > $k)
    return 0;
$c  for (u32 i = 0; i < n; i += s)$m
    a ^= ext_get(i);
  return a;
}
'''
    return dict(twins=body, ok=dict(c='  if (s == 0)\n    return 1;\n'), bad=dict(c=''), v=dict(k=k), args=['u32', 'u32'], ret='u32', tries=[{0: 50, 1: 0}, {0: 50, 1: 7}], trigger='s == 0', use=['ext_get'])


@fam('end')
def endown(r):
    k = r.choice([64, 100])
    body = '''
u32 $n_$w(u32 n)
{
  u32 a = 1;
  n %= $k;
  for ($c) {$m
    ext_put(i);
    a = a * 3 + i;
  }
  return a;
}
'''
    return dict(twins=body, ok=dict(c='u32 i = n; i-- > 0;'), bad=dict(c='u32 i = n; i >= 0; i--'), v=dict(k=k), args=['u32'], ret='u32', tries=[{0: 0}, {0: 7}], trigger='always', use=['ext_put'])


@fam('end')
def enunequal(r):
    s = r.choice([2, 4])
    body = '''
void $n_$w(u32 n)
{
  n %= $k;
  for (u32 i = 0; i $c n; i += $s)$m
    ext_put(i * $q);
}
'''
    return dict(twins=body, ok=dict(c='<'), bad=dict(c='!='), v=dict(s=s, k=r.choice([99, 201]), q=r.randrange(1, 9)), args=['u32'], ret='void', tries=[{0: 5}, {0: 8}], trigger='n not a multiple of the step', use=['ext_put'])


@fam('end')
def enskip(r):
    ch = r.choice([32, 35, 44])
    body = '''
u32 $n_$w(const u8 *p, u32 n)
{
  u32 i = 0;
  u32 k = 0;
  while (i < n) {
    if (p[i] == $ch) {
      ext_put(i);
      $c$m
    }
    k++;
    i++;
  }
  return k;
}
'''
    return dict(twins=body, ok=dict(c='i++;\n      continue;'), bad=dict(c='continue;'), v=dict(ch=ch), args=['u8*@1', 'u32'], ret='u32', tries=[{0: [1, 2, ch, 4], 1: 4}, {0: [1, 2], 1: 2}], trigger='the byte is in the text', use=['ext_put'])
