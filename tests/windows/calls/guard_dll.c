typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long long u64;

typedef struct {
    u32 code;
    u32 flags;
    void *next;
    void *at;
    u32 count;
    u64 words[15];
} Record;

typedef struct {
    Record *record;
    u64 *context;
} Pointers;

typedef long(__stdcall *Handler)(Pointers *);

#define IN __declspec(dllimport)
#define OUT __declspec(dllexport)

IN void *AddVectoredExceptionHandler(u32 first, Handler handler);
IN u8 *GetModuleHandleW(const void *name);
IN u32 RemoveVectoredExceptionHandler(void *handle);
IN void *VirtualAlloc(void *at, u64 len, u32 kind, u32 prot);

#define ACCESS 0xC0000005u
#define COMMIT 0x1000
#define RESERVE 0x2000
#define READ_WRITE 4

int step(const int *p);

#if defined(__x86_64__)
#define RESULT 15
#define COUNTER 31
#define STEP 2
#define KEPT 28
__asm__(".text\n"
        ".globl step\nstep:\n mov (%rcx), %eax\n ret\n"
        ".globl kept_call\nkept_call:\n"
        " push %rbp\n push %rbx\n push %rdi\n push %rsi\n push %r12\n push %r13\n push %r14\n push %r15\n sub $232, %rsp\n"
        " movups %xmm6, 64(%rsp)\n movups %xmm7, 80(%rsp)\n movups %xmm8, 96(%rsp)\n movups %xmm9, 112(%rsp)\n movups %xmm10, 128(%rsp)\n"
        " movups %xmm11, 144(%rsp)\n movups %xmm12, 160(%rsp)\n movups %xmm13, 176(%rsp)\n movups %xmm14, 192(%rsp)\n movups %xmm15, 208(%rsp)\n"
        " mov %r9, 56(%rsp)\n mov %rcx, %rax\n mov %rdx, %rcx\n"
        " mov 0(%r8), %rbx\n mov 8(%r8), %rbp\n mov 16(%r8), %rdi\n mov 24(%r8), %rsi\n mov 32(%r8), %r12\n mov 40(%r8), %r13\n mov 48(%r8), %r14\n mov 56(%r8), %r15\n"
        " movups 64(%r8), %xmm6\n movups 80(%r8), %xmm7\n movups 96(%r8), %xmm8\n movups 112(%r8), %xmm9\n movups 128(%r8), %xmm10\n"
        " movups 144(%r8), %xmm11\n movups 160(%r8), %xmm12\n movups 176(%r8), %xmm13\n movups 192(%r8), %xmm14\n movups 208(%r8), %xmm15\n"
        " call *%rax\n mov 56(%rsp), %r8\n"
        " mov %rbx, 0(%r8)\n mov %rbp, 8(%r8)\n mov %rdi, 16(%r8)\n mov %rsi, 24(%r8)\n mov %r12, 32(%r8)\n mov %r13, 40(%r8)\n mov %r14, 48(%r8)\n mov %r15, 56(%r8)\n"
        " movups %xmm6, 64(%r8)\n movups %xmm7, 80(%r8)\n movups %xmm8, 96(%r8)\n movups %xmm9, 112(%r8)\n movups %xmm10, 128(%r8)\n"
        " movups %xmm11, 144(%r8)\n movups %xmm12, 160(%r8)\n movups %xmm13, 176(%r8)\n movups %xmm14, 192(%r8)\n movups %xmm15, 208(%r8)\n"
        " movups 64(%rsp), %xmm6\n movups 80(%rsp), %xmm7\n movups 96(%rsp), %xmm8\n movups 112(%rsp), %xmm9\n movups 128(%rsp), %xmm10\n"
        " movups 144(%rsp), %xmm11\n movups 160(%rsp), %xmm12\n movups 176(%rsp), %xmm13\n movups 192(%rsp), %xmm14\n movups 208(%rsp), %xmm15\n"
        " add $232, %rsp\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rsi\n pop %rdi\n pop %rbx\n pop %rbp\n ret\n");
static const u8 STUB[] = {0x31, 0xd2, 0xeb, 0x03, 0x4c, 0x89, 0xc2, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec};
#define SECOND 4
#else
#define RESULT 1
#define COUNTER 33
#define STEP 4
#define KEPT 19
__asm__(".text\n.p2align 2\n"
        ".globl step\nstep:\n ldr w0, [x0]\n ret\n"
        ".globl kept_call\nkept_call:\n"
        " stp x29, x30, [sp, #-176]!\n mov x29, sp\n str x3, [sp, #160]\n"
        " stp x19, x20, [sp, #16]\n stp x21, x22, [sp, #32]\n stp x23, x24, [sp, #48]\n stp x25, x26, [sp, #64]\n stp x27, x28, [sp, #80]\n"
        " stp d8, d9, [sp, #96]\n stp d10, d11, [sp, #112]\n stp d12, d13, [sp, #128]\n stp d14, d15, [sp, #144]\n"
        " mov x8, x0\n mov x0, x1\n"
        " ldp x19, x20, [x2]\n ldp x21, x22, [x2, #16]\n ldp x23, x24, [x2, #32]\n ldp x25, x26, [x2, #48]\n ldp x27, x28, [x2, #64]\n"
        " ldp d8, d9, [x2, #80]\n ldp d10, d11, [x2, #96]\n ldp d12, d13, [x2, #112]\n ldp d14, d15, [x2, #128]\n ldr x29, [x2, #144]\n"
        " blr x8\n ldr x3, [sp, #160]\n"
        " stp x19, x20, [x3]\n stp x21, x22, [x3, #16]\n stp x23, x24, [x3, #32]\n stp x25, x26, [x3, #48]\n stp x27, x28, [x3, #64]\n"
        " stp d8, d9, [x3, #80]\n stp d10, d11, [x3, #96]\n stp d12, d13, [x3, #112]\n stp d14, d15, [x3, #128]\n str x29, [x3, #144]\n"
        " ldp x19, x20, [sp, #16]\n ldp x21, x22, [sp, #32]\n ldp x23, x24, [sp, #48]\n ldp x25, x26, [sp, #64]\n ldp x27, x28, [sp, #80]\n"
        " ldp d8, d9, [sp, #96]\n ldp d10, d11, [sp, #112]\n ldp d12, d13, [sp, #128]\n ldp d14, d15, [sp, #144]\n"
        " ldp x29, x30, [sp], #176\n ret\n");
static const u8 STUB[] = {0x01, 0x00, 0x80, 0x52, 0x02, 0x00, 0x00, 0x14, 0xe1, 0x03, 0x02, 0xaa, 0xfd, 0x7b, 0xbe, 0xa9};
#define SECOND 8
#endif

u64 kept_call(u8 *f, void *arg, const u64 *in, u64 *out);

static __declspec(noinline) int load(const volatile int *p) { return *p; }

static __declspec(noinline) void store(volatile int *p, int x) { *p = x; }

static int commit(Pointers *p) {
    return p->record->code == ACCESS && VirtualAlloc((void *)p->record->words[1], 4, COMMIT, READ_WRITE) != 0;
}

static int pass_by(Pointers *p) {
    if (p->record->code != ACCESS) return 0;
    p->context[COUNTER] += STEP;
    p->context[RESULT] = 77;
    return -1;
}

OUT int guard_take(const int *p) {
    __try {
        return load(p);
    } __except (1) {
        return -1;
    }
}

OUT int guard_decline(const int *p) {
    __try {
        return load(p);
    } __except (0) {
        return -1;
    }
}

OUT int guard_commit(void) {
    int *p = VirtualAlloc(0, 65536, RESERVE, READ_WRITE);
    __try {
        store(p, 55);
    } __except (commit(_exception_info()) ? -1 : 0) {
        return -1;
    }
    return load(p);
}

OUT int guard_step(const int *p) {
    __try {
        return step(p);
    } __except (pass_by(_exception_info())) {
        return -1;
    }
}

static long __stdcall first(Pointers *p) { return commit(p) ? -1 : 0; }

OUT int guard_first(void) {
    int *p = VirtualAlloc(0, 65536, RESERVE, READ_WRITE);
    void *h = AddVectoredExceptionHandler(1, first);
    store(p, 66);
    RemoveVectoredExceptionHandler(h);
    return load(p);
}

OUT int guard_kept(void) {
    u8 *base = GetModuleHandleW(0);
    u32 head = *(u32 *)(base + 60);
    u8 *section = base + head + 24 + *(u16 *)(base + head + 20);
    u8 *stub = 0;
    int sections = *(u16 *)(base + head + 6);
    for (int s = 0; s < sections; s++, section += 40) {
        if (!(*(u32 *)(section + 36) & 0x20000000)) continue;
        u8 *code = base + *(u32 *)(section + 12);
        u32 len = *(u32 *)(section + 8);
        for (u32 i = 0; i + sizeof STUB <= len; i++) {
            u32 k = 0;
            while (k < sizeof STUB && code[i + k] == STUB[k]) k++;
            if (k < sizeof STUB) continue;
            if (stub) return 1;
            stub = code + i;
        }
    }
    if (!stub) return 2;
    for (int entry = 0; entry < 2; entry++) {
        u64 in[KEPT], out[KEPT];
        for (int i = 0; i < KEPT; i++) {
            in[i] = 0x1111111111111111ull * (u64)(i % 15 + 1) + (u64)i;
            out[i] = 0;
        }
        Record record = {0x406D1388, 0, 0, 0, 0, {0}};
        Pointers info = {&record, 0};
        void *arg = entry == 0 ? (void *)&info : (void *)&record;
        if ((int)kept_call(stub + entry * SECOND, arg, in, out) != entry) return 3 + entry;
        for (int i = 0; i < KEPT; i++) {
            if (in[i] != out[i]) return 100 * (entry + 1) + i;
        }
    }
    return 0;
}

int __stdcall DllMain(void *module, u32 reason, void *reserved) {
    (void)module;
    (void)reason;
    (void)reserved;
    return 1;
}
