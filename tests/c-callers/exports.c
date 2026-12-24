typedef unsigned long long U;
typedef long long I;
typedef signed char i8;
typedef unsigned char u8;
typedef short i16;
typedef unsigned short u16;
typedef unsigned int u32;

U ca_regs(i8, u8, i16, u16, int, u32, _Bool, I);
U ca_regs_kept(i8, u8, i16, u16, int, u32, _Bool, I);
U ca_stack(I, I, I, I, I, I, I, I, i8, u8, i16, u16, int, u32, _Bool, I);
U ca_stack_kept(I, I, I, I, I, I, I, I, i8, u8, i16, u16, int, u32, _Bool, I);
double ca_floats(float, double, float, double, float, double, float, double, float, double, float);
float ca_single(float, int);
double ca_mixed(int, float, u8, double, i16, float, _Bool, double, u16, float, i8, double, u32, float, I, double, int, float, u8, double);
u32 ca_load(const u32 *, u32, u8);
_Bool ca_less(int, i16, u32, u16);
i8 ca_ret_i8(I);
u8 ca_ret_u8(I);
i16 ca_ret_i16(I);
u16 ca_ret_u16(I);
int ca_ret_i32(I);
u32 ca_ret_u32(I);
_Bool ca_ret_bool(I);

typedef U (*regs_wide)(U, U, U, U, U, U, U, U);
typedef U (*stack_wide)(I, I, I, I, I, I, I, I, U, U, U, U, U, U, U, U);
typedef double (*mixed_wide)(U, float, U, double, U, float, U, double, U, float, U, double, U, float, U, double, U, float, U, double);
typedef u32 (*load_wide)(const u32 *, U, U);
typedef u8 (*less_wide)(U, U, U, U);
typedef float (*single_wide)(float, U);

U ca_saved(regs_wide, U, U, U, U, U, U, U);

__asm__(
    ".text\n"
    ".globl ca_start\n"
    "ca_start:\n"
    "    mov x29, xzr\n"
    "    mov x30, xzr\n"
    "    bl ca_main\n"
    "    cbnz w0, 1f\n"
    "    b _start\n"
    "1:  mov x8, #94\n"
    "    svc #0\n"
    ".globl ca_saved\n"
    "ca_saved:\n"
    "    stp x29, x30, [sp, #-176]!\n"
    "    stp x19, x20, [sp, #16]\n"
    "    stp x21, x22, [sp, #32]\n"
    "    stp x23, x24, [sp, #48]\n"
    "    stp x25, x26, [sp, #64]\n"
    "    stp x27, x28, [sp, #80]\n"
    "    stp d8, d9, [sp, #96]\n"
    "    stp d10, d11, [sp, #112]\n"
    "    stp d12, d13, [sp, #128]\n"
    "    stp d14, d15, [sp, #144]\n"
    "    mov x9, sp\n"
    "    str x9, [sp, #160]\n"
    "    mov x16, x0\n"
    "    mov x0, x1\n"
    "    mov x1, x2\n"
    "    mov x2, x3\n"
    "    mov x3, x4\n"
    "    mov x4, x5\n"
    "    mov x5, x6\n"
    "    mov x6, x7\n"
    "    mov x7, #-1\n"
    "    mov x19, #119\n"
    "    mov x20, #120\n"
    "    mov x21, #121\n"
    "    mov x22, #122\n"
    "    mov x23, #123\n"
    "    mov x24, #124\n"
    "    mov x25, #125\n"
    "    mov x26, #126\n"
    "    mov x27, #127\n"
    "    mov x28, #128\n"
    "    mov x29, #129\n"
    "    scvtf d8, x19\n"
    "    scvtf d9, x20\n"
    "    scvtf d10, x21\n"
    "    scvtf d11, x22\n"
    "    scvtf d12, x23\n"
    "    scvtf d13, x24\n"
    "    scvtf d14, x25\n"
    "    scvtf d15, x26\n"
    "    blr x16\n"
    "    mov x9, sp\n"
    "    ldr x10, [sp, #160]\n"
    "    eor x11, x9, x10\n"
    "    sub x9, x19, #119\n"
    "    orr x11, x11, x9\n"
    "    sub x9, x20, #120\n"
    "    orr x11, x11, x9\n"
    "    sub x9, x21, #121\n"
    "    orr x11, x11, x9\n"
    "    sub x9, x22, #122\n"
    "    orr x11, x11, x9\n"
    "    sub x9, x23, #123\n"
    "    orr x11, x11, x9\n"
    "    sub x9, x24, #124\n"
    "    orr x11, x11, x9\n"
    "    sub x9, x25, #125\n"
    "    orr x11, x11, x9\n"
    "    sub x9, x26, #126\n"
    "    orr x11, x11, x9\n"
    "    sub x9, x27, #127\n"
    "    orr x11, x11, x9\n"
    "    sub x9, x28, #128\n"
    "    orr x11, x11, x9\n"
    "    sub x9, x29, #129\n"
    "    orr x11, x11, x9\n"
    "    fcvtzs x9, d8\n"
    "    eor x9, x9, x19\n"
    "    orr x11, x11, x9\n"
    "    fcvtzs x9, d9\n"
    "    eor x9, x9, x20\n"
    "    orr x11, x11, x9\n"
    "    fcvtzs x9, d10\n"
    "    eor x9, x9, x21\n"
    "    orr x11, x11, x9\n"
    "    fcvtzs x9, d11\n"
    "    eor x9, x9, x22\n"
    "    orr x11, x11, x9\n"
    "    fcvtzs x9, d12\n"
    "    eor x9, x9, x23\n"
    "    orr x11, x11, x9\n"
    "    fcvtzs x9, d13\n"
    "    eor x9, x9, x24\n"
    "    orr x11, x11, x9\n"
    "    fcvtzs x9, d14\n"
    "    eor x9, x9, x25\n"
    "    orr x11, x11, x9\n"
    "    fcvtzs x9, d15\n"
    "    eor x9, x9, x26\n"
    "    orr x11, x11, x9\n"
    "    mov x0, x11\n"
    "    ldp x19, x20, [sp, #16]\n"
    "    ldp x21, x22, [sp, #32]\n"
    "    ldp x23, x24, [sp, #48]\n"
    "    ldp x25, x26, [sp, #64]\n"
    "    ldp x27, x28, [sp, #80]\n"
    "    ldp d8, d9, [sp, #96]\n"
    "    ldp d10, d11, [sp, #112]\n"
    "    ldp d12, d13, [sp, #128]\n"
    "    ldp d14, d15, [sp, #144]\n"
    "    ldp x29, x30, [sp], #176\n"
    "    ret\n");

static U mix(U h, I v) { return (h ^ (U)v) * 1099511628211ull; }

static U tail(U s, i8 a, u8 b, i16 c, u16 d, int e, u32 f, _Bool g, I h) {
    return mix(mix(mix(mix(mix(mix(mix(mix(s, a), b), c), d), e), f), g), h);
}

static U dirt(U v, int bits, U seed) {
    U keep = (1ull << bits) - 1;
    return (v & keep) | (seed & ~keep);
}

static int same(double a, double b) { return a == b; }

int ca_main(void) {
    static const I vals[] = {0, 1, -1, 127, -128, 128, 255, -256, 32767, -32768, 65535, 2147483647, -2147483648ll, 4294967295ll, 0x123456789abcdefll};
    static const U seeds[] = {0, ~0ull, 0xa5a5a5a5a5a5a5a5ull, 0x5a5a5a5a5a5a5a5aull};
    static const u32 words[] = {11, 22, 33, 44, 55, 66};
    enum { NV = sizeof vals / sizeof vals[0] };
    regs_wide regs[2] = {(regs_wide)ca_regs, (regs_wide)ca_regs_kept};
    stack_wide stacks[2] = {(stack_wide)ca_stack, (stack_wide)ca_stack_kept};
    for (int i = 0; i < NV; i++) {
        i8 a = (i8)vals[i];
        u8 b = (u8)vals[(i + 1) % NV];
        i16 c = (i16)vals[(i + 2) % NV];
        u16 d = (u16)vals[(i + 3) % NV];
        int e = (int)vals[(i + 4) % NV];
        u32 f = (u32)vals[(i + 5) % NV];
        _Bool g = i & 1;
        I h = vals[(i + 6) % NV];
        U want = tail(7, a, b, c, d, e, f, g, h);
        U deep = tail(mix(7, 1 ^ 2 ^ 3 ^ 4 ^ 5 ^ 6 ^ 7 ^ (I)i), a, b, c, d, e, f, g, h);
        if (ca_regs(a, b, c, d, e, f, g, h) != want) return 1;
        if (ca_regs_kept(a, b, c, d, e, f, g, h) != want) return 2;
        if (ca_stack(1, 2, 3, 4, 5, 6, 7, i, a, b, c, d, e, f, g, h) != deep) return 3;
        if (ca_stack_kept(1, 2, 3, 4, 5, 6, 7, i, a, b, c, d, e, f, g, h) != deep) return 4;
        if (ca_single(1.5f, e) != 1.5f * (float)e) return 5;
        for (int s = 0; s < 4; s++) {
            U z = seeds[s];
            for (int k = 0; k < 2; k++) {
                U got = regs[k](dirt(a, 8, z), dirt(b, 8, z), dirt(c, 16, z), dirt(d, 16, z), dirt(e, 32, z), dirt(f, 32, z), dirt(g, 8, z), h);
                if (got != want) return 10 + k;
                got = stacks[k](1, 2, 3, 4, 5, 6, 7, i, dirt(a, 8, z), dirt(b, 8, z), dirt(c, 16, z), dirt(d, 16, z), dirt(e, 32, z), dirt(f, 32, z), dirt(g, 8, z), h);
                if (got != deep) return 12 + k;
                if (ca_saved(regs[k], dirt(a, 8, z), dirt(b, 8, z), dirt(c, 16, z), dirt(d, 16, z), dirt(e, 32, z), dirt(f, 32, z), dirt(g, 8, z)) != 0) return 14 + k;
            }
            double fl = 1.5 + 2.0 * 2.5 + 3.0 * 3.5 + 4.0 * 4.5 + 5.0 * 5.5 + 6.0 * 6.5 + 7.0 * 7.5 + 8.0 * 8.5 + 9.0 * 9.5 + 10.0 * 10.5;
            U m = 7;
            m = mix(mix(mix(mix(mix(m, e), b), c), g), d);
            m = mix(mix(mix(mix(mix(m, a), f), h), e), b);
            double mw = fl * 1024.0 + (double)(u32)(m >> 32);
            if (!same(ca_mixed(e, 1.5f, b, 2.5, c, 3.5f, g, 4.5, d, 5.5f, a, 6.5, f, 7.5f, h, 8.5, e, 9.5f, b, 10.5), mw)) return 20;
            if (!same(((mixed_wide)ca_mixed)(dirt(e, 32, z), 1.5f, dirt(b, 8, z), 2.5, dirt(c, 16, z), 3.5f, dirt(g, 8, z), 4.5, dirt(d, 16, z), 5.5f, dirt(a, 8, z), 6.5, dirt(f, 32, z), 7.5f, h, 8.5, dirt(e, 32, z), 9.5f, dirt(b, 8, z), 10.5), mw)) return 21;
            for (int j = 0; j < 3; j++) {
                if (((load_wide)ca_load)(words, dirt(j, 32, z), dirt(j + 1, 8, z)) != words[2 * j + 1]) return 22;
            }
            if (((less_wide)ca_less)(dirt(e, 32, z), dirt(c, 16, z), dirt(f, 32, z), dirt(d, 16, z)) != (e < c && f < d)) return 23;
            if (((single_wide)ca_single)(1.5f, dirt(e, 32, z)) != 1.5f * (float)e) return 24;
        }
        if (ca_ret_i8(h) != (i8)h) return 30;
        if (ca_ret_u8(h) != (u8)h) return 31;
        if (ca_ret_i16(h) != (i16)h) return 32;
        if (ca_ret_u16(h) != (u16)h) return 33;
        if (ca_ret_i32(h) != (int)h) return 34;
        if (ca_ret_u32(h) != (u32)h) return 35;
        if (ca_ret_bool(h) != (h < 0)) return 36;
    }
    if (!same(ca_floats(1.5f, 2.5, 3.5f, 4.5, 5.5f, 6.5, 7.5f, 8.5, 9.5f, 10.5, 11.5f),
              1.5 + 5.0 + 10.5 + 18.0 + 27.5 + 39.0 + 52.5 + 68.0 + 85.5 + 105.0 + 126.5)) return 40;
    return 0;
}
