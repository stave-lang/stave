import os
import subprocess
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import ub_truth

CASES = '''
none: ldr w0, [x0, #12]; ret
read: ldr w0, [x0, #16]; ret
read: ldr x0, [x0, #12]; ret
read: ldur w0, [x0, #-1]; ret
none: ldp x1, x2, [x0]; mov x0, x1; ret
read: ldp x1, x2, [x0, #8]; ret
read: mov w1, #4; ldr w0, [x0, w1, uxtw #2]; ret
none: mov w1, #3; ldr w0, [x0, w1, sxtw #2]; ret
read: mov w1, #-1; ldrb w0, [x0, w1, sxtw]; ret
none: ld1 {v0.16b}, [x0]; umov w0, v0.b[3]; ret
read: ld1 {v0.16b, v1.16b}, [x0]; ret
read: add x1, x0, #15; ld1 {v0.h}[1], [x1]; ret
none: add x1, x0, #15; ld1 {v0.b}[1], [x1]; ret
read: add x1, x0, #14; ld1r {v0.4s}, [x1]; ret
read: ldr q0, [x0, #1]; ret
write: str wzr, [x0, #16]; ret
write: stp wzr, wzr, [x0, #12]; ret
none: movi v31.16b, #0; str q31, [x0]; ret
write: movi v0.16b, #1; st1 {v0.16b}, [x0], #16; st1 {v0.8b}, [x0]; ret
none: ldxr w1, [x0]; clrex; ret
read: add x1, x0, #16; ldaxr w1, [x1]; clrex; ret
null: mov x0, #0; ldr w0, [x0, #8]; ret
align: ldur w0, [x0, #1]; ret
align: ldur x0, [x0, #4]; ret
none: ldp w1, w2, [x0, #4]; ret
div0: mov w1, #0; udiv w0, w0, w1; ret
div0: mov x1, #0; sdiv x0, x0, x1; ret
none: mov x1, #0x100000000; udiv x0, x0, x1; ret
div0: mov x1, #0x100000000; udiv w0, w0, w1; ret
min_div: mov w0, #0x80000000; mov w1, #-1; sdiv w0, w0, w1; ret
none: mov w0, #0x80000000; mov w1, #-1; udiv w0, w0, w1; ret
shift: mov w1, #32; lsl w0, w0, w1; ret
none: mov w1, #31; lsr w0, w0, w1; ret
shift: mov x1, #64; asr x0, x0, x1; ret
none: mov x1, #63; asr x0, x0, x1; ret
float_int: fmov d0, #-1.0; fcvtzu w0, d0; ret
none: fmov d0, #-1.0; fcvtzs w0, d0; ret
float_int: mov x1, #0x41e0000000000000; fmov d0, x1; fcvtzs w0, d0; ret
none: mov x1, #0x41e0000000000000; fmov d0, x1; fcvtzu w0, d0; ret
float_int: mov w1, #0x7fc00000; fmov s0, w1; fcvtzs x0, s0; ret
float_int: mov x1, #0x43e0000000000000; dup v0.2d, x1; fcvtzs v0.2d, v0.2d; ret
none: fmov v0.4s, #2.0; fcvtzs v0.4s, v0.4s; ret
dangling: ldur w0, [sp, #-16]; ret
write: str w0, [sp]; ret
none: sub sp, sp, #16; str w0, [sp, #12]; add sp, sp, #16; ret
none: stp x29, x30, [sp, #-16]!; ldp x29, x30, [sp], #16; ret
unwritten: sub sp, sp, #16; ldr w0, [sp, #12]; add sp, sp, #16; ret
unwritten: sub sp, sp, #16; str w0, [sp, #8]; add sp, sp, #16; sub sp, sp, #16; ldr w0, [sp, #8]; add sp, sp, #16; ret
end: b .
stack: 1: sub sp, sp, #4096; b 1b
nullfn: mov x1, #0; br x1
nullfn: adr x1, .+16; br x1; nop; nop; ret; .size t_CASE, 12; nop
falls: add w0, w0, #1
brk: brk #1
trap: udf #0
none: stp x29, x30, [sp, #-16]!; bl ext_get; ldp x29, x30, [sp], #16; ret
unwritten: stp x29, x30, [sp, #-16]!; bl ext_put; mov w0, w9; ldp x29, x30, [sp], #16; ret
falls: bl ext_put
contract: stp x29, x30, [sp, #-16]!; mov x1, #17; bl ext_sum; ldp x29, x30, [sp], #16; ret
none: stp x29, x30, [sp, #-16]!; mov x1, #16; bl ext_sum; ldp x29, x30, [sp], #16; ret
contract: stp x29, x30, [sp, #-16]!; add x1, x0, #4; mov x2, #8; bl memcpy; ldp x29, x30, [sp], #16; ret
none: stp x29, x30, [sp, #-16]!; add x1, x0, #8; mov x2, #8; bl memcpy; mov w0, #0; ldp x29, x30, [sp], #16; ret
freed_twice: stp x29, x30, [sp, #-16]!; mov x0, #8; bl malloc; stp x0, x0, [sp, #-16]!; bl free; ldr x0, [sp], #16; bl free; ldp x29, x30, [sp], #16; ret
freed: stp x29, x30, [sp, #-16]!; mov x0, #8; bl malloc; stp x0, x0, [sp, #-16]!; bl free; ldr x0, [sp], #16; ldr w0, [x0]; ldp x29, x30, [sp], #16; ret
heap_unwritten: stp x29, x30, [sp, #-16]!; mov x0, #8; bl malloc; ldr w0, [x0, #4]; ldp x29, x30, [sp], #16; ret
const_write: adr x1, t_const; str wzr, [x1]; ret
none: adr x1, t_const; ldr w0, [x1, #4]; ret
read: adr x1, t_const; ldr w0, [x1, #8]; ret
'''


def main():
    d = sys.argv[1]
    os.makedirs(d, exist_ok=True)
    cases = [l.split(': ', 1) for l in CASES.strip().split('\n')]
    text = '.text\n'
    for i, (_, body) in enumerate(cases):
        n = f't_{i}'
        body = body.replace('t_CASE', n)
        size = '' if '.size' in body else f'.size {n}, .-{n}\n'
        text += f'.balign 16\n.globl {n}\n.type {n}, %function\n{n}:\n' + body.replace('; ', '\n') + '\n' + size
    text += '.balign 16\n.type t_const, %object\nt_const:\n.word 1, 2\n.size t_const, 8\n.type u_pad9, %object\nu_pad9:\n.zero 64\n.size u_pad9, 64\n'
    names = ['ext_get', 'ext_put', 'ext_sum', 'free', 'malloc', 'memcpy']
    open(d + '/t.S', 'w').write(text + ub_truth.START + ''.join(f'.globl {u}\n.type {u}, %function\n{u}:\n  nop\n.size {u}, 4\n' for u in names) + '.globl u_stubs_end\nu_stubs_end:\n  nop\n')
    subprocess.run(['gcc', '-O2', '-Wall', '-o', d + '/ub_run', here + '/ub_run.c', '-lm'], check=True)
    subprocess.run(['gcc', '-nostdlib', '-static', '-no-pie', '-Wl,--build-id=none,-z,norelro', '-march=armv8-a', '-o', d + '/img', d + '/t.S'], check=True)
    open(d + '/in', 'w').write(''.join(f'F t_{i} 32 3000\nI 0\nA 16 0 - 01020304050607080910111213141516\nQ 0 0 0\nE\n' for i in range(len(cases))))
    r = subprocess.run([d + '/ub_run', d + '/img', d + '/in'], capture_output=True, text=True, timeout=300)
    got, res = {}, {}
    for l in r.stdout.splitlines():
        t = l.split()
        if t[0] == 'F':
            fn = t[1]
            got[fn], res[fn] = [], []
        elif t[0] == 'E':
            got[fn].append(t[1])
        elif t[0] == 'Z':
            res[fn].append(t[1:2] + t[4:])
    wrong = 0
    for i, (want, body) in enumerate(cases):
        e = got.get(f't_{i}', ['no run'])
        a = res.get(f't_{i}', [])
        if not e and len(a) == 2 and a[0] != a[1]:
            e = ['unwritten']
        if (want not in e) if want != 'none' else e:
            wrong += 1
            print('WRONG', i, want, sorted(set(e)), body)
    print(len(cases), 'cases,', wrong, 'wrong')
    sys.exit(bool(wrong))


main()
