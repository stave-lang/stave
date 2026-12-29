import json, sys

ARMS = ['r = b + {k};', 'r = b * {o};', 'r = b ^ {x};', 'r = b >> {s};', 'r = b - {x};', 'r = (b & {x}) + {k};', 'r = b * b + {k};', 'r = ~b + {k};',
        'r = b << {s};', 'r = (b >> {s}) ^ (b << {s});']


def arm(k):
    return ARMS[k % len(ARMS)].format(k=k + 1, o=2 * k + 3, x=0x51 + 7 * k, s=k % 13 + 1)


def switch(n, first=0, skip=(), swap={}, end='return 0;', on='a'):
    out = [f'    switch ({on}) {{']
    for k in range(n):
        if k not in skip:
            out.append(f'    case {first + k}: {swap.get(k, arm(k))} break;')
    if end:
        out.append(f'    default: {end}')
    return '\n'.join(out + ['    }'])


def typed(*rows):
    return [{'name': n, 'args': a, 'ret': 'u32'} for names, a in rows for n in names.split()]


P8, PN, BN = {'ptr': 'u32', 'count': 8}, {'ptr': 'u32', 'len': 1}, {'ptr': 'u8', 'len': 1}
TYPES = typed(('plain holes div_ok div_bad nodefault far machine calls local_ok two', ['u32', 'u32']), ('wide', ['u64', 'u32']),
              ('mem_ok mem_bad', [P8, 'u32', 'u32']), ('walk_ok walk_bad', [PN, 'u32', 'u32']), ('bytes_ok bytes_bad', [BN, 'u32']))


def main():
    out = ['typedef unsigned int u32;', 'typedef unsigned long u64;', 'typedef unsigned char u8;', 'typedef unsigned short u16;', 'typedef int i32;', 'u32 ext_get(u32);', '']

    def fn(head, *body):
        out.append(head + ' {\n' + '\n'.join(body) + '\n}\n')
    fn('u32 plain(u32 a, u32 b)', '    u32 r = 0;', switch(20), '    return r;')
    fn('u32 holes(u32 a, u32 b)', '    u32 r = 0;', switch(40, 5, {1, 2, 7, 8, 9, 20, 21, 30}), '    return r + a;')
    fn('u32 div_ok(u32 a, u32 b)', '    u32 r = 0;', switch(20, swap={7: 'r = b / (a - 6);'}), '    return r;')
    fn('u32 div_bad(u32 a, u32 b)', '    u32 r = 0;', switch(20, swap={7: 'r = b / (a - 7);'}), '    return r;')
    fn('u32 nodefault(u32 a, u32 b)', '    u32 r = 0;', switch(20, end='', on='a & 15'), '    return r;')
    fn('u32 wide(u64 a, u32 b)', '    u32 r = 0;', switch(24, 3), '    return r;')
    fn('u32 far(u32 a, u32 b)', '    u32 r = 0;', switch(70), '    return r;')
    fn('u32 machine(u32 n, u32 s)', '    u32 r = 0, b = n, a = s;', '    for (u32 i = 0; i < n; i++) {', switch(20, swap={3: 'a = i & 31;', 9: 'a = 4;'}, end='a = 3;'), '    b = r + i;', '    }', '    return r;')
    loads = {k: f'r = p[{k % 8}] + {k * 3};' for k in range(0, 20, 2)} | {k: f'p[{k % 8}] = b + {k * 5};' for k in range(1, 20, 2)}
    fn('u32 mem_ok(u32 p[8], u32 a, u32 b)', '    u32 r = 0;', switch(20, swap=loads), '    return r;')
    fn('u32 mem_bad(u32 p[8], u32 a, u32 b)', '    u32 r = 0;', switch(20, swap=loads | {6: 'r = p[8] + 1;'}), '    return r;')
    each = {0: 'r += p[i];', 1: 'p[i] = r;', 2: 'r ^= p[i] * 5;', 3: 'p[i] += 1;', 4: 'p[i] = b;', 5: 'r = p[i] >> 3;'}
    fn('u32 walk_ok(u32 *p, u32 n, u32 a)', '    u32 r = 0, b = 7;', '    for (u32 i = 0; i < n; i++) {', switch(20, swap=each, end='b++;'), '    }', '    return r;')
    fn('u32 walk_bad(u32 *p, u32 n, u32 a)', '    u32 r = 0, b = 7;', '    for (u32 i = 0; i <= n; i++) {', switch(20, swap=each, end='b++;'), '    }', '    return r;')
    code = {k: f'b = r + {k}; r = p[i] + {k};' for k in range(0, 20, 3)}
    fn('u32 bytes_ok(const u8 *p, u32 n)', '    u32 r = 0, b = 1;', '    for (u32 i = 0; i < n; i++) {', switch(20, 97, swap=code, end='r++;', on='p[i]'), '    }', '    return r;')
    fn('u32 bytes_bad(const u8 *p, u32 n)', '    u32 r = 0, b = 1;', '    for (u32 i = 0; i < n; i++) {', switch(20, 97, swap=code | {3: 'r = p[i + 1];'}, end='r++;', on='p[i]'), '    }', '    return r;')
    fn('u32 calls(u32 a, u32 b)', '    u32 r = 0;', switch(20, swap={k: f'r = ext_get(b + {k});' for k in range(0, 20, 4)}), '    return r;')
    fn('u32 local_ok(u32 a, u32 b)', '    u32 t[6] = {1, 2, 3, 4, 5, 6};', '    u32 r = 0;', switch(20, swap={k: f't[{k % 6}] = b + {k};' for k in range(20)}), '    return r + t[b % 6];')
    fn('u32 two(u32 a, u32 b)', '    u32 r = 0;', switch(20), '    b = r;', switch(20, 3, on='b', swap={k: f'r = a * {k + 9};' for k in range(0, 20, 2)}, end='r = a;'), '    return r;')
    open(sys.argv[1], 'w').write('\n'.join(out))
    json.dump({'functions': TYPES}, open(sys.argv[1][:-2] + '.json', 'w'), indent=1)


main()
