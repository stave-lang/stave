from ub_core import BIG, LOW, fam


@fam('signed')
def soadd(r):
    t = r.choice(['i32', 'i64'])
    op, name = r.choice([('+', 'add'), ('-', 'sub')])
    body = '''
$t $n_$w($t a, $t b)
{
  $t s;
$c  s = a $o b;$m
  return s ^ $k;
}
'''
    return dict(twins=body, ok=dict(c='  if (__builtin_$b_overflow(a, b, &s))\n    return 0;\n'), bad=dict(c=''), v=dict(t=t, o=op, b=name, k=r.randrange(1, 99)), args=[t, t], ret=t,
                tries=[{0: BIG[t], 1: 1 if op == '+' else -1}, {0: 5, 1: 6}], trigger='largest number')


@fam('signed')
def somul(r):
    t, m = r.choice([('i32', 'i64'), ('i32', 'i64')])
    body = '''
$t $n_$w($t w, $t h)
{
$c  return w * h * $k;$m
}
'''
    return dict(twins=body, ok=dict(c='  if (w < 0 || h < 0 || w > 9000 || h > 9000)\n    return -1;\n'), bad=dict(c='  if (w < 0 || h < 0)\n    return -1;\n'), v=dict(t=t, k=r.choice([3, 4, 8])), args=[t, t], ret=t,
                tries=[{0: 70000, 1: 70000}, {0: 3, 1: 4}], trigger='large sides')


@fam('signed')
def soneg(r):
    t = r.choice(['i32', 'i64'])
    body = '''
$t $n_$w($t x, $t top)
{
$c  $t a = x < 0 ? -x : x;$m
  return a > top ? top : a;
}
'''
    return dict(twins=body, ok=dict(c='  if (x == $lo)\n    return top;\n'), bad=dict(c=''), v=dict(t=t, lo=LOW[t]), args=[t, t], ret=t, tries=[{0: -BIG[t] - 1}, {0: -5}], trigger='smallest number')


@fam('signed')
def somid(r):
    body = '''
i32 $n_$w(const i32 *p, i32 key)
{
  i32 lo = 0;
  i32 hi = $k;
  i32 a = 0;
  for (u32 i = 0; i < $k; i++)
    a ^= p[i];
  if (key < 0)
    return lo;
  hi += key;$m
  lo = key;
  i32 mid = $c;
  return mid ^ (a & 1);
}
'''
    k = r.choice([8, 16])
    return dict(twins=body.replace('  hi += key;', '  $dhi += key;'), ok=dict(c='lo + (hi - lo) / 2', d='if (key > 2147483000)\n    return hi;\n  '), bad=dict(c='(lo + hi) / 2', d=''), v=dict(k=k), args=['i32*#' + str(k), 'i32'], ret='i32',
                tries=[{1: 2000000000}, {1: (1 << 31) - 1}, {1: 5}], trigger='large key')


@fam('signed')
def soprom(r):
    body = '''
u32 $n_$w(u16 a, u16 b)
{
  u32 x = $ca * b;$m
  return x >> $k;
}
'''
    return dict(twins=body, ok=dict(c='(u32)'), bad=dict(c=''), v=dict(k=r.randrange(1, 9)), args=['u16', 'u16'], ret='u32', tries=[{0: 65535, 1: 65535}, {0: 3, 1: 4}], trigger='both large')


@fam('ptr_arith')
def paend(r):
    body = '''
u32 $n_$w(const u8 *p, const u8 *e, u64 k)
{
  if ($c)$m
    return 0;
  u32 s = 0;
  for (u64 i = 0; i < k; i++)
    s = s * $q + p[i];
  return s;
}
'''
    return dict(twins=body, ok=dict(c='k > (u64)(e - p)'), bad=dict(c='p + k > e'), v=dict(q=r.choice([3, 17, 31])), args=[{'ptr': 'u8', 'end': 1}, {'ptr': 'u8', 'end_of': 0}, 'u64'], ret='u32', tries=[{2: (1 << 64) - 8}, {2: 2}], trigger='huge k')


@fam('ptr_arith')
def panull(r):
    k = r.choice([4, 8])
    body = '''
u32 $n_$w(const u32 *p, u32 i)
{
$c  const u32 *q = p + i % $k + 1;$m
  if (!p)
    return 0;
  return q[-1];
}
'''
    return dict(twins=body, ok=dict(c='  if (!p)\n    return 0;\n'), bad=dict(c=''), v=dict(k=k), args=['u32*#' + str(k) + '?', 'u32'], ret='u32', tries=[{0: None}], trigger='p == null')


@fam('ptr_arith')
def paback(r):
    body = '''
u32 $n_$w(const u8 *p, u32 n, u64 k)
{
$c  const u8 *q = p + n - k;$m
  if (k > n || k == 0)
    return $q;
  return *q;
}
'''
    return dict(twins=body, ok=dict(c='  if (k > n)\n    return $q;\n'), bad=dict(c=''), v=dict(q=r.randrange(1, 99)), args=['u8*@1', 'u32', 'u64'], ret='u32', tries=[{2: 1 << 63}, {2: (1 << 64) - 1}, {1: 5, 2: 2}], trigger='huge k')


@fam('ptr_arith')
def paleave(r):
    k = r.choice([8, 16])
    body = '''
u32 $n_$w(const u32 *p, u32 i)
{
  const u32 *e = p + $k;
  const u32 *q = p + i % ($c);$m
  if (q >= e)
    return 0;
  return *q;
}
'''
    return dict(twins=body, ok=dict(c='$k + 1'), bad=dict(c='$k * 4'), v=dict(k=k), args=['u32*#' + str(k), 'u32'], ret='u32', tries=[{1: k * 3}, {1: 2}], trigger='index behind the end, address does not wrap')


@fam('inner')
def infield(r):
    k = r.choice([4, 8])
    head = 'struct $n_s {\n  u32 a[$k];\n  u32 b[$k];\n};\n'
    body = '''
u32 $n_$w(const struct $n_s *s, u32 i)
{
  if (i >= $c)$m
    return 0;
  return s->a[i] + $q;
}
'''
    return dict(head=head, twins=body, ok=dict(c='$k'), bad=dict(c='2 * $k'), v=dict(k=k, q=r.randrange(1, 99)), args=[{'ptr': 'u32', 'count': 2 * k, 'type': 'struct $n_s'}, 'u32'], ret='u32', tries=[{1: k}, {1: 2 * k - 1}, {1: 1}], trigger='i in the second array')


@fam('inner')
def inmatrix(r):
    a, b = r.choice([3, 4]), r.choice([4, 8])
    body = '''
u32 $n_$w(u32 (*m)[$b], u32 i, u32 j)
{
  if (i >= $d || j >= $c)$m
    return 0;
  m[i][j] += $q;
  return m[i][0];
}
'''
    return dict(twins=body, ok=dict(c='$b'), bad=dict(c='2 * $b'), v=dict(b=b, d=a - 1, q=r.randrange(1, 99)), args=['u32*#' + str(a * b), 'u32', 'u32'], ret='u32', tries=[{1: 0, 2: b}, {1: 1, 2: 1}], trigger='j behind the row')


@fam('inner')
def inrecord(r):
    k = r.choice([3, 5])
    head = 'struct $n_s {\n  u16 v[$k];\n  u16 id;\n};\n'
    body = '''
u32 $n_$w(const struct $n_s *s, u32 n, u32 i)
{
  if (n < 2)
    return 0;
  if (i $c $k)$m
    return 1;
  return s[n - 2].v[i] ^ s[n - 1].id;
}
'''
    return dict(head=head, twins=body, ok=dict(c='>='), bad=dict(c='>'), v=dict(k=k), args=[{'ptr': 'u16', 'size': {'args': [1], 'mul': k + 1, 'add': 0}, 'type': 'struct $n_s'}, 'u32', 'u32'], ret='u32', tries=[{1: 4, 2: k}, {1: 4, 2: 0}], trigger='i == size of the array')


@fam('inner')
def inback(r):
    k = r.choice([4, 6])
    head = 'struct $n_s {\n  u32 head[$k];\n  u32 body[$k];\n  u32 tail;\n};\n'
    body = '''
void $n_$w(struct $n_s *s, u32 i, u32 v)
{
  if (i < $k || i >= $e)$m
    return;
  s->body[(i32)i - $c] = v;
}
'''
    return dict(head=head, twins=body, ok=dict(c='$k', e='2 * $k'), bad=dict(c='($k + 2)', e='2 * $k'), v=dict(k=k), args=[{'ptr': 'u32', 'count': 2 * k + 1, 'type': 'struct $n_s'}, 'u32', 'u32'], ret='void', tries=[{1: k}, {1: k + 3}], trigger='smallest i')


@fam('bool')
def boload(r):
    k = r.choice([8, 16])
    body = '''
u32 $n_$w(const u8 *p, u32 i)
{
  if (i >= $k)
    return 0;
  _Bool b = $c;$m
  return b ? $q : $z;
}
'''
    return dict(twins=body, ok=dict(c='p[i] != 0'), bad=dict(c='*(const _Bool *)(p + i)'), v=dict(k=k, q=r.randrange(2, 99), z=r.randrange(100, 200)), args=['u8*#' + str(k), 'u32'], ret='u32', tries=[{0: [7] * k, 1: 3}, {0: [1] * k, 1: 3}], trigger='byte above 1')


@fam('bool')
def bofield(r):
    head = 'struct $n_s {\n  $t on;\n  u8 x;\n  u16 y;\n};\n'
    ok = head.replace('$n_s', '$n_s_ok').replace('$t', 'u8')
    bad = head.replace('$n_s', '$n_s_bad').replace('$t', '_Bool')
    body = '''
u32 $n_$w(const u8 *p)
{
  struct $n_s_$w s;
  memcpy(&s, p, sizeof(s));
  if (s.on)$m
    return s.y;
  return s.x + $q;
}
'''
    return dict(head=ok + '\n' + bad, twins=body, ok={}, bad={}, v=dict(q=r.randrange(1, 99)), args=['u8*#4'], ret='u32', tries=[{0: [9, 1, 2, 3]}, {0: [1, 1, 2, 3]}], trigger='first byte above 1', use=['memcpy'])


@fam('bool')
def bounion(r):
    body = '''
u32 $n_$w(u32 x)
{
  union {
    u32 w;
    _Bool f;
  } u;
  u.w = $c;$m
  _Bool b = u.f;
  return b + $q;
}
'''
    return dict(twins=body, ok=dict(c='x & 1'), bad=dict(c='x'), v=dict(q=r.randrange(1, 99)), args=['u32'], ret='u32', tries=[{0: 2}, {0: 255}, {0: 1}], trigger='low byte above 1')


@fam('bool', cxx=True)
def beload(r):
    head = 'enum $n_e {\n  $n_RED,\n  $n_GREEN,\n  $n_BLUE\n};\n'
    body = '''
u32 $n_$w(const enum $n_e *p, u32 i)
{
  if (i >= 8)
    return 0;
$c  enum $n_e e = p[i];$m
  return e == $n_BLUE ? $q : (u32)e * 2;
}
'''
    return dict(head=head, twins=body, ok=dict(c='  if (((const u32 *)p)[i] > 2)\n    return 9;\n'), bad=dict(c=''), v=dict(q=r.randrange(7, 99)), args=['u32*#8', 'u32'], ret='u32', tries=[{0: [77] * 8, 1: 2}, {0: [1] * 8, 1: 2}], trigger='value above the enum')


@fam('no_return', cxx=True)
def nrif(r):
    body = '''
u32 $n_$w(u32 x)
{
  ext_put(x);
  if (x > $k)
    return x - $k;
$c}$m
'''
    return dict(twins=body, ok=dict(c='  return 0;\n'), bad=dict(c=''), v=dict(k=r.randrange(1, 999)), args=['u32'], ret='u32', tries=[{0: 0}, {0: 5000}], trigger='x at most the limit', use=['ext_put'])


@fam('no_return', cxx=True)
def nrswitch(r):
    a = [r.randrange(1, 999) for _ in range(3)]
    body = '''
u32 $n_$w(u32 op, u32 x)
{
  switch (op) {
  case 0:
    return ext_get(x) + $a;
  case 1:
    return ext_get(x) ^ $b;
  case 4:
    return ext_get(x) * $d;
$c  }$m
}
'''
    return dict(twins=body, ok=dict(c='  default:\n    return 1;\n'), bad=dict(c=''), v=dict(a=a[0], b=a[1], d=a[2]), args=['u32', 'u32'], ret='u32', tries=[{0: 2}, {0: 9}, {0: 4}], trigger='op without a case', use=['ext_get'])


@fam('no_return', cxx=True)
def nrsearch(r):
    t = r.choice(['u32', 'u16', 'u8'])
    body = '''
i32 $n_$w(const $t *p, u32 n, $t k)
{
  for (u32 i = 0; i < n; i++)
    if (p[i] == k)
      return (i32)(i * $q);
$c}$m
'''
    return dict(twins=body, ok=dict(c='  return -1;\n'), bad=dict(c=''), v=dict(t=t, q=r.randrange(1, 5)), args=[t + '*@1', 'u32', t], ret='i32', tries=[{0: [1, 2, 3], 1: 3, 2: 9}, {0: [1, 2, 3], 1: 3, 2: 2}], trigger='k is not in the array')


@fam('no_return', cxx=True)
def nrsign(r):
    t = r.choice(['i32', 'i64'])
    body = '''
i32 $n_$w($t a, $t b)
{
  if (a < b)
    return -$k;
  if (a > b)
    return $k;
$c}$m
'''
    return dict(twins=body, ok=dict(c='  return 0;\n'), bad=dict(c=''), v=dict(t=t, k=r.randrange(1, 9)), args=[t, t], ret='i32', tries=[{0: 5, 1: 5}, {0: 5, 1: 6}], trigger='a == b')


@fam('vla')
def vlzero(r):
    k = r.choice([15, 31, 63])
    body = '''
u32 $n_$w(const u8 *p, u32 n)
{
  u32 m = (n & $k)$c;$m
  u8 a[m];
  u32 s = 0;
  if (m > n)
    return 1;
  for (u32 i = 0; i < m; i++)
    a[i] = p[i];
  for (u32 i = 0; i < m; i++)
    s += a[m - 1 - i] * i;
  return s;
}
'''
    return dict(twins=body, ok=dict(c=' + 1'), bad=dict(c=''), v=dict(k=k), args=['u8*@1', 'u32'], ret='u32', tries=[{1: 0}, {1: k + 1}, {1: 9}], trigger='n a multiple of the size')


@fam('vla')
def vldiff(r):
    k = r.choice([20, 40])
    body = '''
u32 $n_$w(i32 lo, i32 hi)
{
  if (lo < 0 || hi < 0 || lo > $k || hi > $k)
    return 0;
$c  i32 a[hi - lo + 1];$m
  for (i32 i = lo; i <= hi; i++)
    a[i - lo] = i * $q;
  return ext_sum((const u8 *)a, sizeof(a) < 1000 ? sizeof(a) : 0);
}
'''
    return dict(twins=body, ok=dict(c='  if (lo > hi)\n    return 0;\n'), bad=dict(c=''), v=dict(k=k, q=r.randrange(1, 9)), args=['i32', 'i32'], ret='u32', tries=[{0: 9, 1: 2}, {0: 2, 1: 9}], trigger='lo above hi', use=['ext_sum'])


@fam('vla')
def vlrows(r):
    k = r.choice([6, 8])
    body = '''
u32 $n_$w(i32 a, i32 b, u32 x)
{
  if (a > $k || b > $k || a <= 0$c)$m
    return 0;
  u16 m[a][b];
  u32 s = 0;
  for (i32 i = 0; i < a; i++)
    for (i32 j = 0; j < b; j++)
      m[i][j] = (u16)(x + i * j);
  for (i32 j = 0; j < b; j++)
    s += m[a - 1][j];
  return s;
}
'''
    return dict(twins=body, ok=dict(c=' || b <= 0'), bad=dict(c=''), v=dict(k=k), args=['i32', 'i32', 'u32'], ret='u32', tries=[{0: 3, 1: 0}, {0: 3, 1: -2}, {0: 3, 1: 4}], trigger='b at most 0')


@fam('vla')
def vlhalf(r):
    k = r.choice([30, 60])
    body = '''
u64 $n_$w(i32 n, u64 x)
{
  if (n < $c || n > $k)$m
    return x;
  u64 a[n / 2];
  for (i32 i = 0; i < n / 2; i++)
    a[i] = x ^ (u64)i;
  return ext_sum((const u8 *)a, (u64)(n / 2) * 8);
}
'''
    return dict(twins=body, ok=dict(c='2'), bad=dict(c='1'), v=dict(k=k), args=['i32', 'u64'], ret='u64', tries=[{0: 1}, {0: 9}], trigger='n == 1', use=['ext_sum'])


@fam('unreachable')
def unswitch(r):
    a = r.sample(range(1, 999), 3)
    body = '''
u32 $n_$w(u32 op)
{
  switch (op % $c) {$m
  case 0:
    return $a;
  case 1:
    return $b;
  case 2:
    return $d;
  }
  __builtin_unreachable();
}
'''
    return dict(twins=body, ok=dict(c=3), bad=dict(c=r.choice([4, 5])), v=dict(a=a[0], b=a[1], d=a[2]), args=['u32'], ret='u32', tries=[{0: 3}, {0: 2}], trigger='op % 4 == 3')


@fam('unreachable')
def unassume(r):
    k = r.choice([8, 16])
    body = '''
u32 $n_$w(u32 n, u32 x)
{
$c  if (n % $k)
    __builtin_unreachable();$m
  return x / $k * $k + n % $k;
}
'''
    return dict(twins=body, ok=dict(c='  n = n / $k * $k;\n'), bad=dict(c=''), v=dict(k=k), args=['u32', 'u32'], ret='u32', tries=[{0: 5}, {0: k}], trigger='n not a multiple')


@fam('unreachable')
def unsearch(r):
    k = r.choice([4, 6])
    body = '''
u32 $n_$w(const u32 *p, u32 x)
{
  for (u32 i = 0; i < $k; i++)
    if (p[i] >= x$c)$m
      return i;
  __builtin_unreachable();
}
'''
    return dict(twins=body, ok=dict(c=' || i == $k - 1'), bad=dict(c=''), v=dict(k=k), args=['u32*#' + str(k), 'u32'], ret='u32', tries=[{0: [1] * k, 1: 9}, {0: [9] * k, 1: 9}], trigger='all elements below x')


@fam('unreachable')
def unwidth(r):
    body = '''
u32 $n_$w(const u8 *p, u32 w)
{
$c  if (w == 1)
    return p[0];
  if (w == 2)
    return p[0] | (u32)p[1] << 8;
  if (w == 4)
    return p[0] ^ (u32)p[3] << $q;
  __builtin_unreachable();$m
}
'''
    return dict(twins=body, ok=dict(c='  if (w != 1 && w != 2)\n    w = 4;\n'), bad=dict(c='  if (w == 0)\n    w = 4;\n'), v=dict(q=r.randrange(1, 20)), args=['u8*#4', 'u32'], ret='u32', tries=[{1: 3}, {1: 4}, {1: 8}], trigger='other width')


@fam('builtin0')
def bzlog(r):
    t, f, w = r.choice([('u32', '__builtin_clz', 31), ('u64', '__builtin_clzll', 63)])
    body = '''
u32 $n_$w($t x)
{
  $t y = x >> $k;
  return $b - (u32)$f(y$c);$m
}
'''
    return dict(twins=body, ok=dict(c=' | 1'), bad=dict(c=''), v=dict(t=t, f=f, b=w, k=r.randrange(1, 9)), args=[t], ret='u32', tries=[{0: 1}, {0: 1 << 20}], trigger='small x')


@fam('builtin0')
def bzloop(r):
    k = r.choice([4, 8])
    body = '''
u32 $n_$w(const u32 *p)
{
  u32 s = 0;
  for (u32 i = 0; i < $k; i++) {
    u32 x = p[i];
$c    s += (u32)__builtin_ctz(x) << i;$m
  }
  return s;
}
'''
    return dict(twins=body, ok=dict(c='    if (!x)\n      continue;\n'), bad=dict(c=''), v=dict(k=k), args=['u32*#' + str(k)], ret='u32', tries=[{0: [1, 2] + [0] * (k - 2)}, {0: [1] * k}], trigger='an element is 0')


@fam('builtin0')
def bzround(r):
    body = '''
u32 $n_$w(u32 x)
{
  if (x > 0x40000000u$c)$m
    return $k;
  return 1u << ((32 - (u32)__builtin_clz(x - 1)) & 31);
}
'''
    return dict(twins=body, ok=dict(c=' || x < 2'), bad=dict(c=''), v=dict(k=r.randrange(1, 9)), args=['u32'], ret='u32', tries=[{0: 1}, {0: 100}], trigger='x == 1')


@fam('builtin0')
def bzbit(r):
    body = '''
u32 $n_$w(u64 m, u32 i)
{
  u64 low = m & ~(((u64)1 << (i % 64)) - 1);
  if (!$c)$m
    return 64;
  return (u32)__builtin_ctzll(low) ^ $q;
}
'''
    return dict(twins=body, ok=dict(c='low'), bad=dict(c='m'), v=dict(q=r.randrange(1, 60)), args=['u64', 'u32'], ret='u32', tries=[{0: 1, 1: 5}, {0: 0xff00, 1: 3}], trigger='no bit above i')


@fam('nonnull')
def nncall(r):
    head = '''
__attribute__((nonnull, noinline)) u32 $n_len_ok(const u32 *p, u32 i)
{
  return i < $k ? p[i] : 0;
}
'''
    body = '''
u32 $n_$w(const u32 *p, u32 i)
{
$c  return $n_len_ok(p, i) + $q;$m
}
'''
    k = r.choice([4, 8])
    return dict(head=head, twins=body, ok=dict(c='  if (!p)\n    return 0;\n'), bad=dict(c=''), v=dict(k=k, q=r.randrange(1, 99)), args=['u32*#' + str(k) + '?', 'u32'], ret='u32', helpers={'len_ok': (['u32*#' + str(k), 'u32'], 'u32')},
                tries=[{0: None, 1: 99}, {0: None, 1: 1}], trigger='p == null')


@fam('nonnull')
def nnresult(r):
    k = r.choice([5, 9])
    head = 'static const u32 $n_tab[$k] = {' + ', '.join(str(r.randrange(1, 999)) for _ in range(k)) + '};\n'
    mid = '''
__attribute__((returns_nonnull, noinline)) const u32 *$n_at_$w(u32 i)
{
  if (i >= $k)
    return $c;$m
  return $n_tab + i;
}
'''
    body = '''
u32 $n_$w(u32 i)
{
  const u32 *p = $n_at_$w(i);
  if (!p)
    return 0;
  return *p + 1;
}
'''
    return dict(head=head, mid=mid, twins=body, ok=dict(c='$n_tab'), bad=dict(c='0'), v=dict(k=k), args=['u32'], ret='u32', midfn={'at': (['u32'], {'ptr': 'u32'})}, tries=[{0: k}, {0: 1}], trigger='i outside the table')


@fam('nonnull')
def nnsecond(r):
    head = '''
__attribute__((nonnull(2), noinline)) void $n_put_ok(u32 v, u32 *out)
{
  if (v > $k)
    *out = v;
}
'''
    body = '''
u32 $n_$w(u32 x, u32 want)
{
  u32 v = $q;
  $n_put_ok(x, $c);$m
  return want ? v : 0;
}
'''
    return dict(head=head, twins=body, ok=dict(c='&v'), bad=dict(c='want ? &v : 0'), v=dict(k=r.randrange(10, 999), q=r.randrange(1, 9)), args=['u32', 'u32'], ret='u32', helpers={'put_ok': (['u32', 'u32*#1'], 'void')}, tries=[{0: 0, 1: 0}, {0: 5000, 1: 1}], trigger='want == 0')


@fam('nonnull')
def nnset(r):
    body = '''
void $n_$w(u8 *p, u64 n)
{
$c  memset(p, $q, n);$m
}
'''
    return dict(twins=body, ok=dict(c='  if (!p || !n)\n    return;\n'), bad=dict(c='  if (n && !p)\n    return;\n'), v=dict(q=r.randrange(0, 255)), args=[{'ptr': 'u8', 'len': 1, 'null': True}, 'u64'], ret='void', tries=[{0: None, 1: 0}, {1: 9}], trigger='null with n == 0', use=['memset'])


@fam('fn_type')
def tycallback(r):
    k = r.choice([4, 8])
    head = '''
__attribute__((noinline)) u32 $n_each_ok(u32 (*f)(void *, u32), void *c)
{
  u32 s = 0;
  for (u32 i = 0; i < $k; i++)
    s += f(c, i);
  return s;
}

static u32 $n_add_ok(void *c, u32 i)
{
  return *(u32 *)c * i;
}

static u32 $n_add_bad(u32 *c, u32 i)
{
  return *c * i;
}
'''
    body = '''
u32 $n_$w(u32 x)
{
  return $n_each_ok((u32 (*)(void *, u32))$n_add_$w, &x);$m
}
'''
    return dict(head=head, twins=body, ok={}, bad={}, v=dict(k=k), args=['u32'], ret='u32', helpers={'add_ok': ([{'ptr': 'u32', 'count': 1}, 'u32'], 'u32'), 'add_bad': (['u32*#1', 'u32'], 'u32')}, trigger='always')


@fam('fn_type')
def tyarity(r):
    q = r.randrange(2, 99)
    head = f'''
typedef u32 (*$n_fn)(u32, u32);

static u32 $n_one_ok(u32 a, u32 b)
{{
  return a * {q} + (b & 0);
}}

static u32 $n_one_bad(u32 a)
{{
  return a * {q};
}}

static u32 $n_two_ok(u32 a, u32 b)
{{
  return a ^ b;
}}
'''
    body = '''
u32 $n_$w(u32 x, u32 y)
{
  $n_fn f = $n_two_ok;
  if (y > $k)
    f = ($n_fn)$n_one_$w;$m
  return f(x, y);
}
'''
    return dict(head=head, twins=body, ok={}, bad={}, v=dict(k=r.randrange(1, 999)), args=['u32', 'u32'], ret='u32', helpers={'one_ok': (['u32', 'u32'], 'u32'), 'one_bad': (['u32'], 'u32'), 'two_ok': (['u32', 'u32'], 'u32')}, tries=[{1: 5000}, {1: 0}], trigger='y above the limit')


@fam('fn_type')
def tyresult(r):
    q = r.randrange(2, 99)
    head = f'''
u32 $n_last;

static void $n_act_bad(u32 a)
{{
  $n_last = a * {q};
}}

static u32 $n_act_ok(u32 a)
{{
  $n_last = a * {q};
  return a;
}}

typedef u32 (*$n_fn)(u32);

$n_fn $n_now_ok = $n_act_ok;
$n_fn $n_now_bad = ($n_fn)$n_act_bad;
'''
    body = '''
u32 $n_$w(u32 x)
{
  $n_fn f = $n_now_$w;
  if (!f)
    return 0;
  f(x);$m
  return $n_last;
}
'''
    return dict(head=head, twins=body, ok={}, bad={}, v={}, args=['u32'], ret='u32', helpers={'act_ok': (['u32'], 'u32'), 'act_bad': (['u32'], 'void')}, trigger='always')


@fam('fn_type')
def tywidth(r):
    q = r.randrange(2, 99)
    head = f'''
static u32 $n_cmp_ok(const u32 *a, const u32 *b)
{{
  return *a > *b ? {q} : 0;
}}

static u32 $n_cmp_bad(const u16 *a, const u16 *b)
{{
  return *a > *b ? {q} : 0;
}}

typedef u32 (*$n_fn)(const u32 *, const u32 *);
'''
    body = '''
u32 $n_$w(const u32 *p, u32 n)
{
  $n_fn f = ($n_fn)$n_cmp_$w;$m
  u32 s = 0;
  for (u32 i = 1; i < n; i++)
    s += f(p + i - 1, p + i);
  return s;
}
'''
    return dict(head=head, twins=body, ok={}, bad={}, v={}, args=['u32*@1', 'u32'], ret='u32', helpers={'cmp_ok': (['u32*#1', 'u32*#1'], 'u32'), 'cmp_bad': (['u16*#1', 'u16*#1'], 'u32')}, tries=[{1: 5}], trigger='n above 1')


@fam('restrict')
def rsadd(r):
    t = r.choice(['u32', 'u16'])
    head = '''
__attribute__((noinline)) void $n_add_ok($t *restrict d, const $t *restrict a, u32 n)
{
  for (u32 i = 0; i < n; i++)
    d[i] = ($t)(d[i] + a[i] * $k);
}
'''
    body = '''
void $n_$w($t *p, u32 n)
{
  if (n < 2)
    return;
  $n_add_ok(p$c, p, n / 2);$m
}
'''
    return dict(head=head, twins=body, ok=dict(c=' + n / 2'), bad=dict(c=' + 1'), v=dict(t=t, k=r.randrange(2, 9)), args=[t + '*@1', 'u32'], ret='void', helpers={'add_ok': ([t + '*@2', t + '*@2', 'u32'], 'void')}, tries=[{1: 9}, {1: 4}], trigger='n above 3', text='overlap')


@fam('restrict')
def rscopy(r):
    k = r.choice([4, 8])
    head = '''
__attribute__((noinline)) void $n_mix_ok(u32 *restrict d, const u32 *restrict a, const u32 *restrict b)
{
  for (u32 i = 0; i < $k; i++)
    d[i] = a[$k - 1 - i] ^ b[i];
}
'''
    body = '''
u32 $n_$w(u32 *p, const u32 *q)
{
  u32 t[$k];
  $n_mix_ok($c, p, q);$m
  for (u32 i = 0; i < $k; i++)
    p[i] = $c[i];
  return p[0];
}
'''
    return dict(head=head, twins=body, ok=dict(c='t'), bad=dict(c='p'), v=dict(k=k), args=['u32*#' + str(k), 'u32*#' + str(k)], ret='u32', helpers={'mix_ok': (['u32*#' + str(k) + '^', 'u32*#' + str(k), 'u32*#' + str(k)], 'void')}, trigger='always', text='overlap')


@fam('restrict')
def rslocal(r):
    k = r.choice([6, 10])
    body = '''
u32 $n_$w(u32 *p, u32 x)
{
  u32 *restrict a = p;
  u32 *restrict b = p + $c;$m
  for (u32 i = 0; i < $k; i++)
    a[i] = b[i] + x;
  return a[0];
}
'''
    return dict(twins=body, ok=dict(c='$k'), bad=dict(c='1'), v=dict(k=k), args=['u32*#' + str(2 * k), 'u32'], ret='u32', trigger='always', text='overlap')


@fam('restrict')
def rspair(r):
    head = '''
struct $n_s {
  u32 lo;
  u32 hi;
};

__attribute__((noinline)) void $n_split_ok(u32 x, u32 *restrict lo, u32 *restrict hi)
{
  *lo = x % $k;
  *hi = x / $k;
}
'''
    body = '''
u32 $n_$w(struct $n_s *s, u32 x)
{
  $n_split_ok(x, &s->lo, &s->$c);$m
  return s->lo + s->hi;
}
'''
    return dict(head=head, twins=body, ok=dict(c='hi'), bad=dict(c='lo'), v=dict(k=r.choice([10, 16, 60])), args=[{'ptr': 'u32', 'count': 2, 'type': 'struct $n_s'}, 'u32'], ret='u32', helpers={'split_ok': (['u32', 'u32*#1^', 'u32*#1^'], 'void')}, trigger='always', text='overlap')


@fam('unseq')
def usindex(r):
    body = '''
u32 $n_$w(u32 *p, u32 i)
{
  i %= 4;
  $c$m
  return i + p[$q];
}
'''
    return dict(twins=body, ok=dict(c='p[i] = i + 1;\n  i++;'), bad=dict(c='p[i] = i++ + 1;'), v=dict(q=r.randrange(0, 5)), args=['u32*#5', 'u32'], ret='u32', trigger='always', text='order')


@fam('unseq')
def usself(r):
    body = '''
u32 $n_$w(u32 x, u32 n)
{
  n %= $k;
  for (u32 i = 0; i < n; i++)
    $c$m
  return x;
}
'''
    return dict(twins=body, ok=dict(c='x = x * 3 + 1;'), bad=dict(c='x = x++ * 3;'), v=dict(k=r.randrange(5, 50)), args=['u32', 'u32'], ret='u32', trigger='n above 0', text='order')


@fam('unseq')
def ustwice(r):
    body = '''
u32 $n_$w(const u16 *p, u32 n)
{
  u32 i = 0;
  u32 s = $k;
  while (i + 1 < n && i < 64) {
    $c$m
  }
  return s;
}
'''
    return dict(twins=body, ok=dict(c='u32 a = p[i++];\n    s += a << 8;\n    s ^= p[i++];'), bad=dict(c='s += p[i++] << 8 | p[i++];'), v=dict(k=r.randrange(1, 99)), args=['u16*@1', 'u32'], ret='u32', trigger='n above 1', text='order')


@fam('unseq')
def usassign(r):
    body = '''
i64 $n_$w(i64 a, i64 b)
{
  a &= 0xffff;
  b &= 0xffff;
  $c$m
  return a * $k + r;
}
'''
    return dict(twins=body, ok=dict(c='a += b;\n  i64 r = a + a;'), bad=dict(c='i64 r = (a += b) + a;'), v=dict(k=r.randrange(2, 9)), args=['i64', 'i64'], ret='i64', trigger='always', text='order')
