from ub_core import fam, word


@fam('align')
def alcast(r):
    t, n = r.choice([('u32', 4), ('u16', 2)])
    k = r.choice([32, 64])
    ok = 'u32 v = 0;\n  for (u32 j = 0; j < $s; j++)\n    v = v << 8 | p[i + j];'
    bad = 'u32 v = *(const $t *)(p + i);'
    body = '''
u32 $n_$w(const u8 *p, u32 i)
{
  if (i > $k - $s)
    return 0;
  $c$m
  return v ^ $q;
}
'''
    return dict(twins=body, ok=dict(c=ok), bad=dict(c=bad), v=dict(t=t, s=n, k=k, q=r.randrange(1, 99)), args=['u8*#' + str(k), 'u32'], ret='u32', tries=[{1: 1}, {1: 3}, {1: 4}], trigger='odd offset')


@fam('align')
def altest(r):
    t, n = r.choice([('u32', 4), ('u64', 8)])
    body = '''
u32 $n_$w(u8 *p, u32 i, $t v)
{
  if (i > 40 - sizeof($t))
    return 0;
  if ((u64)(p + i) % $s$c)$m
    return 0;
  *($t *)(p + i) = v;
  return 1;
}
'''
    return dict(twins=body, ok=dict(c=''), bad=dict(c=' == 7'), v=dict(t=t, s=n), args=['u8*#40', 'u32', t], ret='u32', tries=[{1: 1}, {1: 2}, {1: 8}], trigger='offset not a multiple of the size')


@fam('align')
def alsum(r):
    t, n = r.choice([('u16', 2), ('u32', 4), ('u64', 8)])
    k = r.choice([4, 6, 8])
    body = '''
u64 $n_$w(const u8 *p, u32 off)
{
  u64 s = 0;
  off %= $z;
$c  const $t *q = (const $t *)(p + off);$m
  for (u32 i = 0; i < $k; i++)
    s += q[i];
  return s;
}
'''
    return dict(twins=body, ok=dict(c='  off -= off % $s;\n'), bad=dict(c='  ext_put(off);\n'), v=dict(t=t, s=n, k=k, z=n * 3), args=[{'ptr': 'u8', 'count': n * (k + 3), 'align': n}, 'u32'], ret='u64', tries=[{1: 1}, {1: n}, {1: n + 1}], trigger='offset not a multiple of the size', use=['ext_put'])


@fam('align')
def allocal(r):
    body = '''
u32 $n_$w(u32 x, u32 i)
{
  u64 room[5] = {0};
  u8 *b = (u8 *)room;
  for (u32 j = 0; j < 40; j++)
    b[j] = (u8)(x + j);
  i %= 32;
  u64 *p = (u64 *)(b + $c);$m
  ext_put((u32)*p);
  return b[i];
}
'''
    return dict(twins=body, ok=dict(c='i / 8 * 8'), bad=dict(c='i'), v={}, args=['u32', 'u32'], ret='u32', tries=[{1: 5}, {1: 8}], trigger='offset not a multiple of 8', use=['ext_put'])


@fam('float_int')
def fione(r):
    t, lo, hi = r.choice([('i32', '-2147483648.0', '2147483647.0'), ('u32', '0.0', '4294967295.0')])
    body = '''
$t $n_$w(f64 x)
{
$c  return ($t)x;$m
}
'''
    return dict(twins=body, ok=dict(c='  if (!(x >= $lo && x <= $hi))\n    return $k;\n'), bad=dict(c='  if (x == $k.5)\n    return $k;\n'), v=dict(t=t, lo=lo, hi=hi, k=r.randrange(1, 9)), args=['f64'], ret=t,
                tries=[{0: 1e300}, {0: 5.5}, {0: -3e10}], trigger='large number')


@fam('float_int')
def fisingle(r):
    t, top = r.choice([('u32', '4294967296.0f'), ('u64', '18446744073709551616.0f')])
    body = '''
$t $n_$w(f32 x)
{
  if (!(x >= 0.0f$c))$m
    return 0;
  return ($t)x;
}
'''
    return dict(twins=body, ok=dict(c=' && x < $top'), bad=dict(c=''), v=dict(t=t, top=top), args=['f32'], ret=t, tries=[{0: 1e30}, {0: 5.5}], trigger='large number')


@fam('float_int')
def fiquot(r):
    body = '''
i64 $n_$w(i32 a, i32 b)
{
$c  f64 q = (f64)a / (f64)b;
  return (i64)(q * $k);$m
}
'''
    return dict(twins=body, ok=dict(c='  if (b == 0)\n    return -1;\n'), bad=dict(c='  if (a == 0)\n    return -1;\n'), v=dict(k=r.choice(['100.0', '1000.0', '60.0'])), args=['i32', 'i32'], ret='i64', tries=[{0: 5, 1: 0}, {0: 5, 1: 3}], trigger='b == 0')


@fam('float_int')
def finegative(r):
    body = '''
u32 $n_$w(f64 x, f64 y)
{
  f64 d = $c;$m
  if (!(d < $k.0))
    return 0;
  return (u32)d;
}
'''
    return dict(twins=body, ok=dict(c='x > y ? x - y : 0.0'), bad=dict(c='x - y'), v=dict(k=r.randrange(1000, 90000)), args=['f64', 'f64'], ret='u32', tries=[{0: 1.0, 1: 5.0}, {0: 5.0, 1: 1.0}], trigger='x < y')


@fam('const_write')
def cwtable(r):
    k = r.choice([4, 8])
    head = 'static const u32 $n_tab[$k] = {' + ', '.join(str(r.randrange(1, 9999)) for _ in range(k)) + '''};

__attribute__((noinline)) u32 $n_inc_ok(u32 *p, u32 i)
{
  p[i % $k] += $q;
  return p[(i + 1) % $k];
}
'''
    ok = 'u32 t[$k];\n  for (u32 j = 0; j < $k; j++)\n    t[j] = $n_tab[j];\n  return $n_inc_ok(t, i);'
    bad = 'return $n_inc_ok((u32 *)$n_tab, i);'
    body = '''
u32 $n_$w(u32 i)
{
  $c$m
}
'''
    return dict(head=head, twins=body, ok=dict(c=ok), bad=dict(c=bad), v=dict(k=k, q=r.randrange(1, 99)), args=['u32'], ret='u32', helpers={'inc_ok': (['u32*#' + str(k), 'u32'], 'u32')}, trigger='any')


@fam('const_write')
def cwliteral(r):
    n = r.choice([5, 7, 11])
    head = 'static const char *const $n_names[3] = {' + ', '.join(f'"{word(r, n)}"' for _ in range(3)) + '};\n'
    ok = 'char s[$k + 1];\n  for (u32 j = 0; j <= $k; j++)\n    s[j] = $n_names[i % 3][j];'
    bad = 'char *s = (char *)$n_names[i % 3];'
    body = '''
u32 $n_$w(u32 i, u8 c)
{
  $c
  s[i % $k] = (char)c;$m
  return ext_sum((const u8 *)s, $k);
}
'''
    return dict(head=head, twins=body, ok=dict(c=ok), bad=dict(c=bad), v=dict(k=n), args=['u32', 'u8'], ret='u32', trigger='any', use=['ext_sum'])


@fam('const_write')
def cwchoice(r):
    body = '''
u32 $n_$w(u8 *b, u32 n, u8 c)
{
  u8 *p = n > $k ? b : (u8 *)"$z";
  if ($c)$m
    p[0] = c;
  return p[0] + p[1];
}
'''
    k = r.randrange(2, 6)
    return dict(twins=body, ok=dict(c='p == b'), bad=dict(c='c'), v=dict(k=k, z=word(r, 4)), args=['u8*@1', 'u32', 'u8'], ret='u32', tries=[{1: 0, 2: 9}, {1: 30, 2: 9}], trigger='short buffer')


@fam('const_write')
def cwupper(r):
    n = r.choice([6, 9])
    z = word(r, n)
    head = '''
__attribute__((noinline)) void $n_up_ok(char *s)
{
  while (*s) {
    if (*s >= 'a' && *s <= 'z')
      *s = (char)(*s - 32);
    s++;
  }
}
'''
    body = '''
u32 $n_$w(void)
{
  char $c = "$z";$m
  $n_up_ok(s);
  return ext_sum((const u8 *)s, $k);
}
'''
    return dict(head=head, twins=body, ok=dict(c='s[]'), bad=dict(c='*s'), v=dict(z=z, k=n), args=[], ret='u32', helpers={'up_ok': (['u8*0'], 'void')}, trigger='always', use=['ext_sum'])


@fam('dangling')
def dgreturn(r):
    k = r.choice([4, 8])
    mid = '''
__attribute__((noinline)) const u32 *$n_mk_$w(u32 x)
{
  $cu32 a[$k];$m
  for (u32 i = 0; i < $k; i++)
    a[i] = x + i;
  const u32 *p = &a[x % $k];
  return p;
}
'''
    body = '''
u32 $n_$w(u32 x)
{
  const u32 *p = $n_mk_$w(x);
  ext_put(x);
  return *p;
}
'''
    return dict(mid=mid, twins=body, ok=dict(c='static '), bad=dict(c=''), v=dict(k=k), args=['u32'], ret='u32', midfn={'mk': (['u32'], {'ptr': 'u32'})}, trigger='any', use=['ext_put'])


@fam('dangling')
def dgview(r):
    head = 'struct $n_s {\n  const u16 *p;\n  u32 n;\n};\n'
    mid = '''
__attribute__((noinline)) void $n_mk_$w(struct $n_s *s, u16 *room, u32 x)
{
  u16 a[8];
  for (u32 i = 0; i < 8; i++) {
    a[i] = (u16)(x * i);
    room[i] = a[i];
  }
  ext_sum((const u8 *)a, sizeof(a));
  s->p = $c;$m
  s->n = 8;
}
'''
    body = '''
u32 $n_$w(u32 x)
{
  struct $n_s s;
  u16 room[8];
  u32 h = 0;
  $n_mk_$w(&s, room, x);
  ext_put(s.n);
  for (u32 i = 0; i < s.n; i++)
    h = h * $k + s.p[i];
  return h;
}
'''
    return dict(head=head, mid=mid, twins=body, ok=dict(c='room'), bad=dict(c='a'), v=dict(k=r.choice([3, 5, 31])), args=['u32'], ret='u32', midfn={'mk': ([{'ptr': 'u64', 'count': 2, 'type': 'struct $n_s'}, 'u16*#8^', 'u32'], 'void')}, trigger='any', use=['ext_put', 'ext_sum'])


@fam('dangling')
def dgtext(r):
    mid = '''
__attribute__((noinline)) const u8 *$n_dec_$w(u8 *room, u32 x)
{
  u8 a[12];
  u8 *p = $c + 11;$m
  *p = 0;
  do {
    *--p = (u8)(48 + x % $k);
    x /= $k;
  } while (x);
  a[0] = 0;
  ext_log((const char *)a);
  return p;
}
'''
    body = '''
u32 $n_$w(u32 x)
{
  u8 room[12];
  u32 h = 0;
  const u8 *p = $n_dec_$w(room, x);
  while (*p)
    h = h * 33 + *p++;
  return h;
}
'''
    return dict(mid=mid, twins=body, ok=dict(c='room'), bad=dict(c='a'), v=dict(k=r.choice([8, 10])), args=['u32'], ret='u32', midfn={'dec': (['u8*#12^', 'u32'], {'ptr': 'u8', 'zero': True})}, trigger='any', use=['ext_log'])


@fam('dangling')
def dgnode(r):
    head = 'struct $n_s {\n  struct $n_s *next;\n  u64 v;\n};\n'
    mid = '''
__attribute__((noinline)) struct $n_s *$n_push_$w(struct $n_s *top, struct $n_s *spare, u64 v)
{
  struct $n_s a;
  struct $n_s *p = $c;$m
  a.next = top;
  a.v = v;
  *spare = a;
  p->next = top;
  p->v = v;
  ext_sum((const u8 *)&a, sizeof(a));
  return p;
}
'''
    body = '''
u64 $n_$w(u64 x)
{
  struct $n_s one = {0, $k};
  struct $n_s two;
  struct $n_s *p = $n_push_$w(&one, &two, x);
  ext_put($k);
  return p->v + p->next->v;
}
'''
    s = {'ptr': 'u64', 'count': 2, 'type': 'struct $n_s'}
    return dict(head=head, mid=mid, twins=body, ok=dict(c='spare'), bad=dict(c='&a'), v=dict(k=r.randrange(1, 99)), args=['u64'], ret='u64', midfn={'push': ([dict(s, link=[0]), dict(s, out=True), 'u64'], {'ptr': 'u64'})}, trigger='any', use=['ext_put', 'ext_sum'])


@fam('heap_unwritten')
def hupart(r):
    k = r.choice([4, 6, 8])
    body = '''
u32 $n_$w(u32 x)
{
  u32 *p = (u32 *)malloc($k * sizeof(u32));
  if (!p)
    return 0;
  for (u32 i = $c; i < $k; i++)$m
    p[i] = x * i;
  ext_sum((const u8 *)(p + 2), 8);
  u32 a = p[0] ^ p[1];
  free(p);
  return a;
}
'''
    return dict(twins=body, ok=dict(c='0'), bad=dict(c='1'), v=dict(k=k), args=['u32'], ret='u32', trigger='any', use=['malloc', 'free', 'ext_sum'])


@fam('heap_unwritten')
def hufield(r):
    head = 'struct $n_s {\n  u32 len;\n  u32 cap;\n  u64 sum;\n};\n'
    f = r.choice(['len', 'cap'])
    body = '''
u64 $n_$w(u32 x)
{
  struct $n_s *s = (struct $n_s *)malloc(sizeof(struct $n_s));
  if (!s)
    return 0;
  s->sum = x;
  s->$f = $k;
$c  ext_sum((const u8 *)&s->sum, 8);
  u64 a = s->sum + s->len + s->cap;$m
  free(s);
  return a;
}
'''
    return dict(head=head, twins=body, ok=dict(c='  s->$g = 0;\n'), bad=dict(c=''), v=dict(f=f, g='cap' if f == 'len' else 'len', k=r.randrange(1, 99)), args=['u32'], ret='u64', trigger='any', use=['malloc', 'free', 'ext_sum'])


@fam('heap_unwritten')
def hugrow(r):
    k = r.choice([2, 4])
    body = '''
u32 $n_$w(u32 x)
{
  u32 s = 0;
  u32 *p = (u32 *)malloc($k * sizeof(u32));
  if (!p)
    return 0;
  for (u32 i = 0; i < $k; i++)
    p[i] = x + i;
  u32 *q = (u32 *)realloc(p, 2 * $k * sizeof(u32));
  if (!q) {
    free(p);
    return 0;
  }
$c  for (u32 i = 0; i < 2 * $k; i++)$m
    s = s * $q + q[i];
  free(q);
  return s;
}
'''
    return dict(twins=body, ok=dict(c='  for (u32 i = $k; i < 2 * $k; i++)\n    q[i] = 0;\n'), bad=dict(c=''), v=dict(k=k, q=r.choice([3, 5])), args=['u32'], ret='u32', trigger='any', use=['malloc', 'realloc', 'free'])


@fam('heap_unwritten')
def hutext(r):
    body = '''
u64 $n_$w(const u8 *p, u32 n)
{
  if (n > $k)
    return 0;
  char *s = (char *)malloc((u64)n + 1);
  if (!s)
    return 0;
  for (u32 i = 0; i < n; i++)
    s[i] = (char)p[i];
$c  u64 a = strlen(s);$m
  free(s);
  return a;
}
'''
    return dict(twins=body, ok=dict(c='  s[n] = 0;\n'), bad=dict(c='  ext_put(n);\n'), v=dict(k=r.choice([40, 100])), args=['u8*@1', 'u32'], ret='u64', tries=[{0: [65, 66, 67], 1: 3}], trigger='text without a zero byte', use=['malloc', 'free', 'strlen', 'ext_put'])


@fam('falls')
def fadie(r):
    mid = '''
__attribute__((noreturn, noinline)) void $n_die_$w(u32 x)
{
  ext_put(x + $k);
$c}$m
'''
    body = '''
u32 $n_$w(u32 x)
{
  if (x > $q)
    $n_die_$w(x);
  return x + 1;
}
'''
    return dict(mid=mid, twins=body, ok=dict(c='  ext_fail();\n'), bad=dict(c=''), v=dict(k=r.randrange(1, 9), q=r.randrange(10, 1000)), args=['u32'], ret='u32', midfn={'die': (['u32'], 'void')}, tries=[{0: 5000}, {0: 3}], trigger='x above the limit', use=['ext_put', 'ext_fail'])


@fam('falls')
def faswitch(r):
    a = [r.randrange(1, 999) for _ in range(4)]
    body = '''
u32 $n_$w(u32 op, u32 x)
{
  ext_put(op);
  switch (op & 3) {
  case 0:
    return ext_get(x + $a);
  case 1:
    return ext_get(x * 3) ^ $b;
  case 2:
    return ext_get(x) + $d;
  default:
    ext_put(x >> 1);
    $c$m
  }
}
'''
    return dict(twins=body, ok=dict(c='return $e;'), bad=dict(c='__builtin_unreachable();'), v=dict(a=a[0], b=a[1], d=a[2], e=a[3]), args=['u32', 'u32'], ret='u32', tries=[{0: 3}, {0: 7}, {0: 2}], trigger='op % 4 == 3', use=['ext_put', 'ext_get'])


@fam('falls')
def fatail(r):
    body = '''
void $n_$w(u32 x)
{
  ext_put(x);
  if (x == $k) {
    ext_put(x ^ 1);
    $c$m
  }
  ext_put(x + 2);
}
'''
    return dict(twins=body, ok=dict(c='return;'), bad=dict(c='__builtin_unreachable();'), v=dict(k=r.randrange(5, 5000)), args=['u32'], ret='void', trigger='x == the constant', use=['ext_put'], tries=[{0: '$k'}])


@fam('falls')
def fatable(r):
    ops = r.sample(range(3, 4000), 10)
    cases = ''.join(f'  case {i}:\n    ext_put({o});\n    return ext_get(x + {o % 91});\n' for i, o in enumerate(ops))
    body = '''
u32 $n_$w(u32 op, u32 x)
{
  switch (op$c) {$m
''' + cases + '''  default:
    __builtin_unreachable();
  }
}
'''
    return dict(twins=body, ok=dict(c=' % 10'), bad=dict(c=' & 15'), v={}, args=['u32', 'u32'], ret='u32', tries=[{0: 10}, {0: 15}, {0: 3}], trigger='op & 15 from 10 on', use=['ext_put', 'ext_get'])


@fam('stack')
def strec(r):
    body = '''
u32 $n_$w(u32 n)
{
  if (n == 0$c)$m
    return $q;
  return ext_get($n_$w(n - 1)) + n;
}
'''
    return dict(twins=body, ok=dict(c=' || n > $k'), bad=dict(c=''), v=dict(k=r.choice([64, 100, 200]), q=r.randrange(1, 9)), args=['u32'], ret='u32', tries=[{0: 0xffffffff}, {0: 60}], trigger='large n', use=['ext_get'], limit=900000)


@fam('stack')
def stvla(r):
    k = r.choice([32, 64])
    body = '''
u32 $n_$w(const u8 *p, u32 n)
{
  if (n == 0$c)$m
    return 0;
  u8 a[n];
  for (u32 i = 0; i < n; i++)
    a[i] = p[n - 1 - i];
  return ext_sum(a, n);
}
'''
    return dict(twins=body, ok=dict(c=' || n > $k'), bad=dict(c=''), v=dict(k=k), args=['u8*@1', 'u32'], ret='u32', tries=[{1: 0xffffff00}, {1: 20}], trigger='large n', use=['ext_sum'])


@fam('stack')
def stpair(r):
    head = 'u32 $n_odd_$w(u32 n);\n'
    mid = '''
u32 $n_odd_$w(u32 n);

__attribute__((noinline)) u32 $n_even_$w(u32 n)
{
  if (n == 0$c)$m
    return 1;
  return ext_get($n_odd_$w(n - 1)) ^ n;
}

__attribute__((noinline)) u32 $n_odd_$w(u32 n)
{
  if (n == 0$c)
    return 0;
  return ext_get($n_even_$w(n - 1)) + 1;
}
'''
    body = '''
u32 $n_$w(u32 n)
{
  return $n_even_$w(n) + $n_odd_$w(n / $q);
}
'''
    return dict(mid=mid, twins=body, ok=dict(c=' || n > $k'), bad=dict(c=''), v=dict(k=r.choice([50, 100]), q=r.randrange(2, 5)), args=['u32'], ret='u32', midfn={'even': (['u32'], 'u32'), 'odd': (['u32'], 'u32')}, tries=[{0: 0xfffffff0}, {0: 30}], trigger='large n', use=['ext_get'], limit=900000)


@fam('stack')
def stmiss(r):
    s = r.choice([2, 3])
    body = '''
u64 $n_$w(u32 n, u64 x)
{
  if (n > $k)
    return 0;
  if (n $c)$m
    return x;
  u64 a = $n_$w(n - $s, x * $q);
  ext_put((u32)a);
  return a + n;
}
'''
    return dict(twins=body, ok=dict(c='< $s', k=200), bad=dict(c='== 0', k='4294967295u'), v=dict(s=s, q=r.choice([3, 5])), args=['u32', 'u64'], ret='u64', tries=[{0: 1}, {0: 7}, {0: 6}], trigger='n not a multiple of the step', use=['ext_put'], limit=900000)


@fam('format')
def fmtext(r):
    body = '''
i32 $n_$w(u32 x)
{
  char b[48];
  i32 n = snprintf(b, sizeof(b), "$z=%$c;", x);$m
  ext_log(b);
  return n;
}
'''
    return dict(twins=body, ok=dict(c='u'), bad=dict(c='s'), v=dict(z=word(r, 4)), args=['u32'], ret='i32', trigger='any', use=['snprintf', 'ext_log'])


@fam('format')
def fmdouble(r):
    body = '''
i32 $n_$w(u32 x)
{
  char b[400];
  i32 n = snprintf(b, sizeof(b), "%.$kf $z", $c);$m
  ext_log(b);
  return n;
}
'''
    return dict(twins=body, ok=dict(c='(f64)x / 8.0'), bad=dict(c='x / 8'), v=dict(z=word(r, 2), k=r.randrange(1, 4)), args=['u32'], ret='i32', trigger='any', use=['snprintf', 'ext_log'])


@fam('format')
def fmwidth(r):
    body = '''
i32 $n_$w(u32 x, u32 w)
{
  char b[80];
  i32 n = snprintf(b, sizeof(b), "[%*u] $z", $cx);$m
  ext_log(b);
  return n + (i32)w % 3;
}
'''
    return dict(twins=body, ok=dict(c='(i32)(w % 40), '), bad=dict(c=''), v=dict(z=word(r, 3)), args=['u32', 'u32'], ret='i32', trigger='any', use=['snprintf', 'ext_log'])


@fam('format')
def fmshift(r):
    body = '''
void $n_$w(u32 x, const char *s)
{
  printf("$z %u: %s\\n", $c);$m
}
'''
    return dict(twins=body, ok=dict(c='x, s'), bad=dict(c='x'), v=dict(z=word(r, 5)), args=['u32', 'u8*0'], ret='void', trigger='any', use=['printf'])
