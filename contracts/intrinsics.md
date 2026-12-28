# Contract: compiler intrinsics (v0.5)

Stave has no inline assembly. The few machine operations a libc-free runtime needs are **compiler
intrinsics**, declared with the existing `extern` syntax and a reserved ABI string. The grammar does not change:

```
extern "stave-intrinsic" {
    fn syscall3(nr: usize, a1: usize, a2: usize, a3: usize) -> isize;
    fn cpuid(leaf: u32, subleaf: u32) -> (u32, u32, u32, u32);
}
```

Rules:
- `extern "stave-intrinsic"` is allowed only in the `std`, `runtime`, and `runtime-gpu` packages
  shipped with the compiler. Anywhere else, or with a name or signature that is not in the
  table, it is **E0805**.
- Calls are `unsafe` (as for every `extern` import whose `without` does not list `unsafe`),
  except of an intrinsic without a precondition: a row with `safe = true` in
  contracts/tables/intrinsics.toml, whose `why` says why no argument, no machine state, and no
  moment of the call can break anything. A row without it is unsafe. `thread_block`, `cpu_init`,
  and `dl_error` have none: each needs a state the program must have set up. Of the wasm
  intrinsics, which have no row, `wasm_memory_size` (reads the size), `wasm_heap_base` (a
  link-time constant), and `wasm_unreachable` (traps) are safe, `wasm_memory_grow` is not. A
  safe intrinsic is still no fn value (E0807).
- Each intrinsic lowers to the listed instruction sequence inline. No call, no symbol, no
  relocation, except where a row names a call (`ccallN`, `call_on_stack`, `cpu_init`,
  `copy_bytes`, `fill_bytes`).
- An intrinsic whose arch column does not match the target is not compiled, like any function
  needing another arch's features. Calling it on the wrong arch is E0704.
- The checked IR prints an intrinsic call as `intrinsic.<name>` (checked-ir.md).

| Intrinsic | Arch | Lowering |
|---|---|---|
| `syscall0(nr) … syscall6(nr, a1..a6)`, all `usize`, `-> isize` | x86-64 | `rax=nr, rdi rsi rdx r10 r8 r9 = a1..a6; syscall`; clobbers `rcx r11`; result `rax` |
| same | AArch64 | `x8=nr, x0..x5 = a1..a6; svc #0`; result `x0` |
| `cpuid(leaf: u32, subleaf: u32) -> (u32, u32, u32, u32)` | x86-64 | `eax=leaf, ecx=subleaf; cpuid` → `(eax, ebx, ecx, edx)` |
| `xgetbv(xcr: u32) -> u64` | x86-64 | `ecx=xcr; xgetbv` → `edx:eax`. Callers check `cpuid` OSXSAVE first |
| `ccall0(f) … ccall12(f, a1..a12)`, all `usize`, `-> usize` | x86-64 | System V indirect call of the C function at address `f`: `a1..a6` in `rdi rsi rdx rcx r8 r9`, `a7..a12` on the stack (right to left, 8 bytes each, `rsp` 16-byte aligned at the `call`, padding added for an odd count), `eax=0` (no vector args, so variadic callees work), `call` through a scratch register; clobbers every caller-saved register (`rax rcx rdx rsi rdi r8–r11`, all vector registers, flags). Result is `rax` (x86-64) / `x0` (AArch64); for a C function returning `int` (e.g. `CUresult`) only the low 32 bits are defined |
| same | AArch64 | AAPCS64 indirect call: `a1..a8` in `x0..x7`, `a9..a12` on the stack (8 bytes each, `sp` 16-byte aligned), `blr` through `x16`; clobbers `x0–x18 x30`, `v0–v7 v16–v31` and the upper halves of `v8–v15` (all SVE `z`/`p` state), flags; result `x0` (low 32 bits only for an `int` result, as on x86-64) |

AArch64 feature detection needs no intrinsic: the runtime reads `AT_HWCAP`/`AT_HWCAP2` from the
auxiliary vector on the initial stack.

**CPU feature detection**: `runtime.cpu.detect() -> u64` returns the **feature word**: bit i is
feature i of the compiler's closed feature list (`crates/stave-target/src/features.rs`, the order of LANG.md §4 Features:
`sse42` = bit 0 … `sve2` = bit 22, `cuda` = bit 23 and the wasm32 `simd128` = bit 24 (these two
never set by the CPU probe), `pclmul` = bit 25, `pmull` = bit 26). The constants
`runtime.cpu.SSE42 …` and the `std.cpu` names are these masks; a test checks them against the
compiler. The probe (`arch.cpu.probe`, per arch) sets a feature when its row below holds; then
**closure**: a feature stays set only if every feature it implies (transitively, per
features.rs) is set too, so testing one mask is sound. `runtime.cpu.init()` stores the word once
in the `static mut` `runtime.cpu.WORD` (before main, before other threads); a dispatch body
loads it directly (one load, no call), `runtime.cpu.features()` returns it.
`runtime.start.entry` calls `init` through `cpu_init()` (below) right after it stores the auxv
values, and the program has `init` exactly when it reads the word (a `dispatch fn` body that tests
an arm, `std.cpu.features`) or its target baseline is above its arch's lowest (`x86_64-linux-v3`,
`-v4`, `aarch64-linux+sve`, `+sve2`; checked-ir.md "Instance root set").

`init`, in order:
1. **Baseline**: B = `cpu_baseline()`, the `--target` baseline as a closed feature word (a
   constant: lowering replaces the call by it; it never reaches the IR). If the detected word
   lacks a feature of B, the program stops before main: `panic: UnsupportedCpu at
   <unknown>:0:0 in <unknown> (thread 0)`, then one line `the CPU lacks features of the build
   target: <names>`, exit 101 (runtime.panic `trap_msg`, kind 7, `SITE_NONE`).
2. **Mask**: `STAVE_CPU` in the environment, read once: empty or unset changes nothing;
   otherwise comma-separated items `-<name>`, no spaces. An item naming a feature of B does
   nothing (the program's code assumes it); any other removes feature `<name>` and every feature
   implying it (CLOSURE rows containing it). The removed set R is closed upward and disjoint
   from B, so `detected & ~R` stays closed downward. A name of another arch's feature is
   accepted and changes nothing. An unknown name prints the one line `stave: STAVE_CPU: unknown feature
   '<name>'` (name cut at 64 bytes), any other malformed value `stave: STAVE_CPU: bad syntax`,
   to the diagnostic channel; exit 101 before main. Features can only be removed.
3. **Trace bit**: bit 63, never a feature, is set when `STAVE_DISPATCH_TRACE` is set to a value
   other than empty or `0`. Each block of a dispatch body (checked-ir.md "Instance root set")
   that calls an arm target first tests it on the word already loaded (one branch, no extra
   load) and, when set, calls `runtime.cpu.trace(line: &str)` with the literal
   `dispatch: <dispatch fn path> -> <arm target path>\n`, written with one `write` (lines of
   threads do not interleave). A call resolved at compile time (pruned to one arm, or the
   call-site redirect) runs no dispatch body and prints nothing. `runtime.cpu.features()`
   returns the word with the bit; `std.cpu.features()` clears it.

x86-64 (Intel SDM Vol. 2A, CPUID: Table 3-10 for leaf 01H ECX, Table 3-8 for leaf 07H; the same
positions as Linux `arch/x86/include/asm/cpufeatures.h` words 4, 9, 12, 16, 18). Leaf 07H is
read only if leaf 0 EAX ≥ 7; sub-leaf 1 only if leaf 07H.0 EAX ≥ 1.

| Feature | CPUID bit | | Feature | CPUID bit |
|---|---|---|---|---|
| `sse42` | 01H ECX[20] | | `avx512dq` | 07H.0 EBX[17] |
| `avx` | 01H ECX[28] | | `avx512cd` | 07H.0 EBX[28] |
| `fma` | 01H ECX[12] | | `avx512bw` | 07H.0 EBX[30] |
| `f16c` | 01H ECX[29] | | `avx512vl` | 07H.0 EBX[31] |
| `avx2` | 07H.0 EBX[5] | | `avx512vbmi` | 07H.0 ECX[1] |
| `bmi2` | 07H.0 EBX[8] | | `avx512vbmi2` | 07H.0 ECX[6] |
| `avx512f` | 07H.0 EBX[16] | | `avx512bitalg` | 07H.0 ECX[12] |
| `avx512fp16` | 07H.0 EDX[23] | | `avx512vpopcntdq` | 07H.0 ECX[14] |
| `avx512bf16` | 07H.1 EAX[5] | | `pclmul` | 01H ECX[1] |

OS state: `xgetbv(0)` (XCR0) is read only if 01H ECX[26] (XSAVE) and ECX[27] (OSXSAVE) are set,
else XCR0 counts as 0. AVX-class features (`avx avx2 fma f16c` and every `avx512*`) need
`XCR0 & 0x6 == 0x6` (SSE, YMM state); AVX-512-class features (`avx512*`) also need
`XCR0 & 0xe6 == 0xe6` (opmask, ZMM_Hi256, Hi16_ZMM). `sse42`, `bmi2` and `pclmul` need no OS
state.
`bmi2` also needs BMI1 (07H.0 EBX[3]) and LZCNT (80000001H ECX[5], read only if leaf 80000000H
EAX ≥ 80000001H): code compiled with `bmi2` uses `tzcnt` and `lzcnt`.

AArch64 (Linux `arch/arm64/include/uapi/asm/hwcap.h`):

| Feature | Condition |
|---|---|
| `neon` | `AT_HWCAP` bit 1 (`HWCAP_ASIMD`) |
| `fp16` | `AT_HWCAP` bits 9 and 10 (`HWCAP_FPHP`, `HWCAP_ASIMDHP`) |
| `dotprod` | `AT_HWCAP` bit 20 (`HWCAP_ASIMDDP`) |
| `bf16` | `AT_HWCAP2` bit 14 (`HWCAP2_BF16`) |
| `sve` | `AT_HWCAP` bit 22 (`HWCAP_SVE`) |
| `sve2` | `AT_HWCAP2` bit 1 (`HWCAP2_SVE2`) |
| `pmull` | `AT_HWCAP` bit 4 (`HWCAP_PMULL`) |

`aarch64-macos` has no auxiliary vector: its probe is the constant `neon fp16 dotprod pmull`, which every
arm64 Mac has.
`x86_64-windows` reads `cpuid` as Linux programs do. `aarch64-windows` has no auxiliary vector either: `neon` is always there, and
`IsProcessorFeaturePresent` tells the rest.

**`ccallN`** calls C functions whose address comes from `dl_sym` (below; e.g. the
CUDA driver table of `std.gpu`). Only integer-class arguments and results: pointers and integers,
passed as `usize`. No floats, vectors, or structs by value; a C function that needs them cannot be
called this way. The callee defines only the low bits of a narrower C result (`int`, `bool`):
truncate with `as%`. Callers pass sign- or zero-extended values for narrower C parameters (`x as%
usize`). Calls are allowed only from threads that glibc knows (the main thread, or threads created
with `pthread_create`), since the callee may use glibc TLS. Typed `extern "C" fn`
pointer types are a later addition.

**Program entry**: the compiler emits `_start`, which passes the initial stack pointer (pointing at
`argc`) to the runtime function `runtime.start.entry(sp: *const usize)`. That function reads argv,
envp, and auxv, runs `main`, and ends with the `exit_group` system call. If it ever returns,
`_start` executes `ud2` (x86-64) or `brk #0` (AArch64). The function name is fixed by this
contract. It is not an attribute. The same plain `_start` (no `__libc_start_main`) is used by
static and `dl_open`-only dynamic binaries alike: in a `dl_open`-only dynamic binary (GPU use)
`ld.so` has already run libc's initializers and set up TLS before it jumps to `_start`, `rdx`
(`rtld_fini`) is ignored, and the program still ends with `exit_group`. An x86-64 binary that
reaches `extern "C"` imports uses a second `_start` stub that calls
`__libc_start_main(__stave_c_main, argc, argv, 0, 0, rdx, sp)`; `__stave_c_main` calls
`runtime.start.c_entry(argv - 8, &__stave_c_table) -> i32`, which resolves imports via `dlsym`,
protects the slot pages read-only, runs `main`, and returns its exit status so libc flushes stdio
and runs destructors.
On `aarch64-macos` there is no `_start`: dyld calls `_main(argc, argv, envp)`, which keeps the caller's `x28` and calls
`runtime.start.macos_entry(argc: i32, argv: usize, envp: usize) -> i32`. That maps main's stack over a guard, as
on Linux, runs `main` on it, and returns the exit status to dyld, so that libSystem runs destructors.
There `__stave_signal` cannot trust the interrupted `x28`, since libSystem uses it too, and calls
`runtime.start.macos_signal(sig: usize, info: usize, uctx: usize)`. That asks `sigaltstack` for the signal stack of the
thread; the page below it, at a multiple of 128 KiB, starts with the address of the thread's block (`runtime.proc.set_stack`
writes it), which goes into `x28`. It gives `runtime.panic.on_signal` the three words of Linux's `siginfo_t`, and returns
only when a sent signal interrupts a report. On a thread that has no such stack (C code started it) the default action ends
the process. `__stave_thread_start(arg)` keeps the caller's `x28`, loads it from the first word of the
record at `arg`, which is the address of the thread's block, and calls `runtime.thread.entry(arg)`.
On `x86_64-windows` and `aarch64-windows` the entry point is `stave_start`, which calls `runtime.start.windows_entry() -> never`:
that takes a TLS slot of the system for the block, widens the guard of the stack, installs `__stave_signal` as a vectored
exception handler, runs `main` on the stack of the first thread, and ends the process with its status.
`__stave_signal(info)` keeps the registers that the system expects back and returns the result of
`runtime.start.windows_fault(info: usize, context: usize) -> i32`, called with `context` = 0: 0 lets the system look for another
handler, -1 goes on with the program. A second entry of the stub, 4 bytes (x86-64) or 8 bytes (AArch64) behind the first, is the
language handler of one function table entry that covers the image (`RtlAddFunctionTable`): the system calls it with a record, a
frame, and a CONTEXT when it has walked from a fault in foreign code to a frame of the program and no handler on the way took the
fault. It calls the same fn with the record and the CONTEXT, and 1 as the result lets the system walk on.
`__stave_thread_start(arg)` is the start function for `CreateThread`; it does what it does on macOS. No system call
instruction is in the image.
Validated: ld.so has initialised `libc.so.6` and FS before it jumps to `_start`; a loader call needs
the 16-byte call-site alignment of `ccallN` (a misaligned `dlopen` faults inside ld.so).

**Thread start** (dynamic binaries, where threads come from `pthread_create`): the compiler emits a C-ABI stub `__stave_thread_start(arg: void*) ->
void*` that calls `runtime.thread.entry(arg: usize) -> usize` and returns its result.

| Intrinsic | Arch | Lowering |
|---|---|---|
| `thread_start_addr() -> usize` | x86-64 | `lea rax, [rip + __stave_thread_start]` (AArch64: `adrp`/`add`): the stub's address, passed to `pthread_create` through `ccall4` |

**C library loader** (dynamic binaries). The runtime reaches C libraries (the CUDA driver,
`pthread_create`) only through these three intrinsics and `ccallN` on the addresses `dl_sym`
returns. Each calls its libc function through a GOT slot that `ld.so` fills from `libc.so.6`.
A binary that lowers `dl_open` is a dynamic ELF with exactly these three GOT slots (gpu-lang.md
"Build output and loading"); in any other binary `dl_sym` and `dl_error` lower to `xor eax, eax`
(0, failure), and `link_dynamic()` is 0 there, so the runtime never calls them. `extern "C"` imports
are not linked by this (E1304 is unchanged). Names and messages are NUL-terminated byte strings
passed by address; the calling-thread rule of `ccallN` applies.

They need glibc 2.34 or later, where `dlopen`, `dlsym`, `dlerror`, and `pthread_create` are in `libc.so.6`.
They have no effects of their own, as `ccallN`: the C code they run is accounted to the runtime fn that calls
them, a boundary fn whose effect row states it. stage0 never lowers them (its images are static, obj-input.md):
a stage0 build that would is refused as an unsupported intrinsic, as a PTX row on a CPU target.

| Intrinsic | Arch | Lowering |
|---|---|---|
| `dl_open(path: usize, flags: usize) -> usize` | x86-64 | `dlopen(path, flags)`: `call [rip + GOT(dlopen)]` with the argument, clobber, `eax=0`, and stack-alignment rules of `ccall2`; result the handle, 0 on failure |
| `dl_sym(handle: usize, name: usize) -> usize` | x86-64 | `dlsym(handle, name)` likewise; result the address, 0 if not found |
| `dl_error() -> usize` | x86-64 | `dlerror()` likewise; result the address of the message of the last failure, 0 if none |
| `link_dynamic() -> usize` | x86-64 / AArch64 | the constant 1 in a dynamic binary, 0 in a static one (`mov eax, 1` / `xor eax, eax`; AArch64 `mov x0, #0`) |

On `aarch64-macos` the code generator refuses `dl_open`, `dl_sym`, `dl_error`, `syscallN`, `svc_imm`, and
`thread_clone` (exit 2), and `link_dynamic()` is 0: a C import there is a direct `bl` to the imported symbol.
The Windows targets refuse the same intrinsics, and `link_dynamic()` is 0: a C import is a call through the import table of the image.

**CPU threads and atomics**. Static binaries create threads with raw `clone3`/`clone`, whose child
resumes after the system call on a new stack, so the child path is part of the intrinsic. The
atomics are sequentially consistent; `p` is the address (naturally aligned) as `usize`.

| Intrinsic | Arch | Lowering |
|---|---|---|
| `thread_clone(nr, a1, a2, a3, a4, a5, arg)`, all `usize`, `-> isize` | x86-64 | `rax=nr, rdi rsi rdx r10 r8 = a1..a5, r9 = arg; syscall; test rax, rax; jnz 1f`; child: `mov rdi, r9; xor ebp, ebp; and rsp, -16; call __stave_thread_start; mov edi, eax; mov eax, 60 (exit); syscall; ud2`; `1:` result `rax` |
| same | AArch64 | `x8=nr, x0..x4 = a1..a5, x5 = arg; svc #0; cbnz x0, 1f`; child: `mov x16, sp; and x16, x16, #-16; mov sp, x16; mov x0, x5; mov x29, xzr; mov x30, xzr; bl __stave_thread_start; mov x8, #93 (exit); svc #0; brk #0`; `1:` result `x0` |
| `atomic_load_u32/u64(p) -> u32/u64` | x86-64 / AArch64 | `mov` / `ldar` |
| `atomic_xchg_u32/u64(p, v) -> old` | x86-64 / AArch64 | `xchg` / `ldaxr`+`stlxr` loop |
| `atomic_add_u32/u64(p, v) -> old` (wrapping) | x86-64 / AArch64 | `lock xadd` / `ldaxr`+`add`+`stlxr` loop |
| `atomic_cas_u32/u64(p, expected, new) -> old` | x86-64 / AArch64 | `lock cmpxchg` / `ldaxr`+`cmp`+`b.ne`+`stlxr` loop (`clrex` on failure) |
| `thread_block() -> usize` | x86-64 | `mov rax, fs:[0]` (`64 48 8B 04 25 00 00 00 00`) in a static binary, `mov rax, fs:[-8]` (`64 48 8B 04 25 F8 FF FF FF`) in a dynamic one: the address of the calling thread's block |
| same | AArch64 | `mrs x0, tpidr_el0` (`D53BD040`) in a static binary, followed by `ldr x0, [x0, #16]` (`F9400800`) in a dynamic one |
| `set_thread_block(p: usize)` | AArch64 | `msr tpidr_el0, x0` (`D51BD040`) in a static binary, `mrs x16, tpidr_el0; str x0, [x16, #16]` in a dynamic one, x0 = p |
| `thread_block`, `set_thread_block` | `aarch64-macos` | `mov x0, x28` (`AA1C03E0`); `mov x28, x0` (`AA0003FC`). No other code of the image uses `x28`, and none uses `x18` |
| `thread_block`, `set_thread_block` | `aarch64-windows` | as `aarch64-macos`; the block is also in the TLS slot, where the exception handler finds it |
| `thread_block` | `x86_64-windows` | `mov rax, [rip + runtime.tls.AT]; mov rax, gs:[rax]`: AT is the offset of the slot in the thread's block of the system, `0x1480 + 8 * slot`. The runtime stores the block with `TlsSetValue` |

**Thread pointer.** Each CPU thread's thread pointer holds the address of its block
(`runtime.state.Block`, 400 bytes, first word = its own address, so static x86-64 reads it as `fs:[0]`).
`runtime.start.entry` sets main's first, before any other code: x86-64 with the `arch_prctl`
system call (`ARCH_SET_FS`), AArch64 with `set_thread_block`. A thread gets its own through
`CLONE_SETTLS` (`clone_args.tls`, or the `tls` argument of `clone`), so its creation needs no other
call.

In a dynamic Linux binary (x86-64 or AArch64) glibc owns the thread pointer and the runtime never
overwrites it: the ELF image carries an 8-byte zero-initialized `PT_TLS` segment (`p_filesz = 0`,
`p_memsz = 8`, `p_align = 8`, `PF_R`), placed at `fs:[-8]` on x86-64 and `[tpidr_el0 + #16]` on
AArch64. `runtime.start.entry`/`c_entry` and `runtime.thread.entry` store the thread's block there
(`arch_prctl(ARCH_GET_FS)` plus a store to `fs_base - 8` on x86-64, `set_thread_block` on AArch64),
so a thread created directly by C starts with the word set to `0`. Every Stave thread in a dynamic
binary comes from `pthread_create` on the runtime's own mapping (`pthread_attr_setstack`), its
address from `dl_sym(0, "pthread_create")`; `thread_clone` is never lowered in a dynamic binary.

`nr` is the arch's `clone3` (`a1` = `struct clone_args`, `a2` = its size) or `clone` number
(runtime `sys.stv` passes the arch's argument order); the `exit` system call of the child path is
in runtime/syscalls.list. `__stave_thread_start` (above) is emitted for static binaries too.
No IR calls `runtime.thread.entry`, so a lowered `thread_clone` or `thread_start_addr` requests
it, in debug and release alike (checked-ir.md "Instance root set"); a program that lowers neither
has no `runtime.thread.entry` and no `__stave_thread_start`.

**Untyped copy.** The one byte copy of the language: std copies the values of a Copy type as
bytes only through it (`[T].copy_from`, `Vec.extend_from_slice`), whatever padding or unused
enum payload `T` has.

| Intrinsic | Arch | Lowering |
|---|---|---|
| `copy_bytes(dst: *mut u8, src: *const u8, n: usize)` | x86-64 / AArch64 | `call` / `bl std.slice.copy_raw` (Stave convention, the three operands as its arguments) |
| same | PTX | inline: one `isspacep.global` test per pointer that may be in several state spaces, before the loop; both in one space each, `n >= 32` picks the widest unit, 16, 8 or 4 bytes, whose alignment `dst` and `src` share (`dst ^ src`), copies bytes up to a `dst` boundary of it, then units (`.v2.u64`, `.u64`, `.u32`; four per iteration while they fit), then bytes; else (no shared 4-byte alignment, a constant `n < 32`, or a local, shared or const buffer behind a generic pointer) a byte loop. Nothing for a constant `n = 0` |

- **Contract.** The `n` bytes at `src` move to `dst`; the two ranges share no byte (the
  caller's obligation). It is not a read or write of any typed value: a byte no store
  initialized (padding, a payload of another variant) moves as it is, which is no read of an
  uninitialized byte, and afterwards each byte of `dst..dst+n` is initialized exactly when its
  source byte was. `n = 0` touches nothing (either pointer may dangle). No effect (LANG.md §2
  deny clauses).
- **Borrow model** (borrow-model.md M20): a read of `src..src+n` through the tag `src` carries,
  then a write of `dst..dst+n` through the tag `dst` carries. Memory keeps a tag per stored
  64-bit word, at the word's address (a typed `store` of a reference or raw pointer puts it
  there, a typed `load` of the same word returns it); the copy moves each such word that lies
  wholly inside the source range, with its tag, to the same offset from `dst`, and a tagged
  word that the destination range covers or cuts into loses its tag. No word is retagged: a
  reference in the copy gets a new tag only when a later load through a raw pointer reads it
  (M20), as for any stored word.
- **Native code.** `std.slice.copy_raw(dst, src, n)`: 128-bit `u8` vector loads and stores below
  1 KiB, the `std.slice.copy_lanes_cpu` dispatch (a 256-bit loop under `needs(avx2)`, else the
  128-bit one) from 1 KiB on. A tail is one more full-width move ending at `n` (it overlaps bytes
  already written with the same values), and `n < 16` is two overlapping 8-, 4- or 2-byte moves
  (one byte for `n = 1`): no masked access. No IR calls it: a lowered `intrinsic.copy_bytes` requests it
  (checked-ir.md "Instance root set"), and the backends call it in place of the intrinsic.

**Byte fill.** memset: what `Vec.zeroed` (and `filled` / `resize` of a 1-byte T) needs.

| Intrinsic | Arch | Lowering |
|---|---|---|
| `fill_bytes(dst: *mut u8, val: u8, n: usize)` | x86-64 / AArch64 | `call` / `bl std.slice.fill_raw` (Stave convention, the three operands as its arguments) |
| same | wasm32 | `memory.fill` (bulk memory is in every wasm32 target: `copy_bytes` is `memory.copy`) |
| same | PTX | inline: when `dst` may be in several state spaces, one `isspacep.global` test before the loop; in one space, `n >= 32` stores bytes up to a 16-byte boundary, then `val` splat into `st.v4.u32` (four per iteration while they fit), then bytes; else (a local or shared buffer behind a generic pointer, or a constant `n < 32`) a `st.u8` loop. Nothing for a constant `n = 0` |

- **Contract.** Each of the `n` bytes at `dst` becomes `val`: `n` stores of a `u8`, so the range
  may be uninitialized before and is initialized after; `n = 0` touches nothing (`dst` may
  dangle). No effect.
- **Borrow model**: a write of `dst..dst+n` through the tag `dst` carries (M2); a tagged word the
  range covers or cuts into loses its tag.
- **Native code.** `std.slice.fill_raw(dst, val, n)` (`pub unsafe`): the loops `[u8].fill` runs
  too (a 128-bit loop, the `needs(avx2)` dispatch from 1 KiB on), not `[u8].fill` itself, and
  nothing it reaches uses `fill_bytes` (a call of the intrinsic there would call `fill_raw`
  again). A lowered `intrinsic.fill_bytes` requests it. std's `Vec` calls it directly: the pinned
  seed compiler also builds std, and a seed whose table lacks `fill_bytes` refuses the import
  (E0805).

**Runtime start and traps** (CPU). The compiler emits two
C-ABI stubs and three read-only tables per binary, and these intrinsics give their addresses or
switch stacks. Each lowers inline (no call except the ones of `call_on_stack` and `cpu_init`).

| Intrinsic | Arch | Lowering |
|---|---|---|
| `main_addr() -> usize` | x86-64 | `lea rax, [rip + __stave_main]`: address of the stub `__stave_main(arg: usize) -> usize` (C ABI; `arg` ignored), which calls the program's `main` and returns its exit status: `main`'s `i32` sign-extended to 64 bits, 0 for a unit `main` |
| same | AArch64 | `adrp x0, __stave_main; add x0, x0, :lo12:__stave_main` |
| `cpu_init()` | x86-64 / AArch64 | `call` / `bl runtime.cpu.init` (Stave convention, no arguments) if the program has that fn, else no code |
| `cpu_baseline() -> u64` | x86-64 / AArch64 | none: lowering replaces the call by the constant `--target` baseline feature word ("CPU feature detection") |
| `call_on_stack(f: usize, arg: usize, top: usize) -> usize` | x86-64 | `push rbx; mov rbx, rsp; mov rsp, top` (`top` 16-byte aligned, the caller's obligation); `mov rdi, arg; call f` (System V); `mov rsp, rbx; pop rbx`; result `rax`. Clobbers the caller-saved registers, like `ccall1` |
| same | AArch64 | `stp x19, x30, [sp, #-16]!; mov x19, sp; mov sp, top; mov x0, arg; blr f` (AAPCS64, `f` in a scratch register, `x16`); `mov sp, x19; ldp x19, x30, [sp], #16`; result `x0` |
| `signal_handler_addr() -> usize` | x86-64 / AArch64 | address (`lea` / `adrp`+`add`) of the stub `__stave_signal(sig: int, info: *siginfo_t, uctx: *ucontext_t)` (C ABI, SA_SIGINFO handler), which zero-extends `sig` and calls `runtime.panic.on_signal(sig: usize, info: usize, uctx: usize) -> never` |
| `site_table() -> usize` | x86-64 / AArch64 | address of `__stave_site_table` (`.rodata`, 8-byte aligned), layout below |
| `pc_table() -> usize` | x86-64 / AArch64 | address of `__stave_pc_table` (`.rodata`, 8-byte aligned), layout below |
| `stack_table() -> usize` | x86-64 / AArch64 | address of `__stave_stack_table` (`.rodata`, 8-byte aligned), layout below |

Table layouts (little-endian; runtime/README.md restates them, this contract is the source of
truth):

- **site table** `__stave_site_table`: `u64 count`, then `count` rows of 32 bytes, one per trap
  site (`runtime.panic.trap(kind, site)`'s `site` is a row index; `0xFFFF_FFFF` = unknown):
  `+0 file: u64` address of the UTF-8 file path (the path diagnostics use; for `std`, `runtime`, and the
  packages they depend on `<package>/<path in the package>`, e.g. `std/vec.stv`), `+8 file_len: u32`,
  `+12 line: u32` (1-based), `+16 fn: u64` address of the UTF-8 checked-IR path of the enclosing
  fn, `+24 fn_len: u32`, `+28 col: u32` (1-based, in bytes). Rows are in canonical order (by fn
  instance id, then source offset), so the table is identical in stage0 and stage1.
- **PC table** `__stave_pc_table`: `u64 count`, then `count` rows of 16 bytes sorted by `pc_lo`
  ascending, one per emitted fn: `+0 pc_lo: u64` (address of the fn's first instruction),
  `+8 site: u32` (site-table row of the fn's name token), `+12 pad: u32 = 0`. A PC belongs to the
  last row with `pc_lo <= pc`. A PC inside inlined code belongs to the fn whose code holds it.
- **stack table** `__stave_stack_table`: `+0 default: u64` (`[run] stack` in bytes; 0: not set,
  the runtime's 8 MiB default), `+8 main: u64` (bytes of main's stack; 0: no bound), `+16 count:
  u64`, then `count` rows of 16 bytes: `+0 code: u64` (the code address a fn value holds, as
  `fn.make` and fn items store it: the jump-table stub where the image has one), `+8 bytes: u64`
  (bytes of the stack of a thread started with a fn value of that code address; 0: not computed).
  A stack with bytes gets them (rounded up to the page size), whatever `[run] stack` says; a
  stack without (no row, or 0) gets `default`. The compiler computes the bound per root from
  the frame sizes of the generated code over the call graph: main's stack holds `__stave_main`
  and what `main` can call; a thread's holds `__stave_thread_start`, `runtime.thread.entry`, and
  what its fn value can call; a stack whose calls can reach a call cycle (recursion, or a drop
  cycle of a recursive type) has no bound, and its bytes are `[run] stack` (its default) plus the
  bound with each cycle taken as one frame of its largest member that calls what all of them
  call; a `rec fn` on no cycle is bounded like any fn. A stack that reaches a call of C code or of
  a fn value with unknown targets has 0. The bytes include a margin of 4 KiB. Signal handlers
  and the panic report run on the alternate signal stack ("Alternate stack" below), so no bound
  counts them: a call of a report entry counts its return address (16 bytes), a trap stub the
  same.
- **reserve table** `__stave_reserve_table` (`.rodata`, 8-byte aligned): one `u64` per *probing*
  function, in function order: one with a node on a cycle of the stack bound's graph that makes
  a call other than a direct call of a fn with code on its own cycle or of a report entry (a call
  off its cycle, through a fn value or a fn-type table, or of C code). Its *reserve* is the most stack that what it calls off its cycle can use below its frame (a fn on
  another cycle counted as 16 bytes, since it faults in its own entry; a report entry or a trap
  stub as 16, its return address). A fn on a cycle that does not probe needs nothing below its
  frame but the return addresses its own calls write, so the guard catches it in its own code.
  The entry of a probing function, after allocating its frame, reads one word at most every 60 KiB
  (`PROBE_STRIDE`, the 64 KiB guard less one page) from its stack pointer down to the reserve
  below its frame's lowest byte, and that byte (x86-64: the reserve into `r11`, then `cmp qword
  [r10], 0` reads; AArch64: `adrp`/`ldr` into `x16`, then `ldr xzr, [x17]` reads), so a stack too
  short for what runs below a recursion faults in its guard there, in the recursing fn. A read
  is at most 64 KiB below a byte the frame wrote (its frame pointer, or the last 4 KiB step of
  the frame's own probe), so it is in the stack or in the guard, never past it.

**Alternate stack.** The panic report entries (`runtime.panic.trap`, `trap_msg`, `trap_err`,
`trap_err_msg`, `abort`, `requires_failed`, `ensures_failed`; `stave_ir::known::reports_on_alt_stack`) run on
the calling thread's report stack, one of its two alternate stacks (`runtime.panic.alt_len`:
`[guard page][report: REPORT_STACK][guard page][signal: ALTSTACK]`, the signal one given to
`sigaltstack`): their entry, before anything else, reads the thread's block (`alt_top` at +160,
`alt_size` at +168, `runtime.state.Block`: the report stack) and, unless the stack pointer is
already in `(alt_top - alt_size, alt_top]` or `alt_size` is 0, moves it to `alt_top` (x86-64:
`fs:[0]`, `fs:[-8]` in a dynamic binary, `r10`, `r11`; the return address is copied, so the frame looks called from there;
AArch64: `tpidr_el0`, `[tpidr_el0 + #16]` in a dynamic binary, `x28` on `aarch64-macos` and `aarch64-windows`, `x15`-`x17`). A report entry takes no stack arguments (the back ends
reject one). On the Windows targets `alt_size` is always 0, and a report runs on the thread's own stack:
`SetThreadStackGuarantee` keeps room for it behind the guard. A trap while one is reported is already there and stays; the SIGSEGV handler
`on_signal` runs on the signal stack and moves there when it reports. A fault while the thread
reports (its report past the report stack's guard, or any other) runs `on_signal` on the signal
stack, which ends the process at once with exit 101 and no second report. The handler runs with
SIGSEGV and SIGBUS blocked (its `sa_mask`; only its final re-raise unblocks one): a sent one
stays pending, and a fault in the handler or in the StackOverflow report it starts takes the
default action, which the kernel forces. A second entry of `on_signal` on one thread
(`Block.in_signal`, set first thing) would restart at the signal stack's top and fault again: it
ends the process with exit 101. The runtime writes the
two words before the thread's first user code: main's in `runtime.panic.install`, a thread's in
`runtime.thread.start` before the clone; a thread whose `sigaltstack` fails panics before its
body runs. The report's depth (twice the deepest report entry, for a trap during the report) is
`stave_driver::stack::Report::alt`, `on_signal`'s `Report::signal`; the run suite keeps them
within `runtime.config.REPORT_STACK` and half of `runtime.config.ALTSTACK` (the other half for
the kernel's signal frame).

**Paths fixed by the compiler** (no attributes or lang items exist; these names are the whole
list):
- entry points: `runtime.start.entry`, `runtime.start.c_entry`, `runtime.gpu.start.entry`, `runtime.thread.entry`,
  `runtime.thread.scope_spawn(list: &mut usize, f: fn())` and `runtime.thread.scope_join(list:
  &mut usize)` (the `scope { spawn { } }` lowering, checked-ir.md "Closures"),
  `runtime.thread.start(f: fn()) -> usize` (every fn value it can be given gets a stack-table
  row; it calls `f` itself where no thread can be created),
  `runtime.panic.trap`, `runtime.panic.trap_msg`, `runtime.panic.trap_err`, `runtime.panic.trap_err_msg`, `runtime.panic.on_signal`,
  `runtime.panic.set_user_site`, the error-trace hooks `runtime.errtrace.push(site: u32)` (the
  error path of `?` on a `Result`, before its scope drops and `ensures` checks; site: the `?`
  token) and `runtime.errtrace.restart(site: u32)` (each evaluated `Result.Err(..)` constructor;
  site: the `Err` token), both called only in fns of user packages, `runtime.errtrace.save() ->
  Trace` and `restore(t: &Trace)` (around the contract checks whose clauses may run code; a
  `Trace` holds the user site too),
  `runtime.panic.requires_failed(clause: &str)` and
  `runtime.panic.ensures_failed(site: u32, clause: &str)` (a false contract clause),
  `runtime.panic.test_input()` and `runtime.panic.test_skip()` (the stdout markers of a `test fn`
  with parameters, cli.md "Test fn inputs"), `runtime.cpu.WORD` (a `u64` static; dispatch bodies load it),
  `runtime.cpu.features` (a request of it requests `init`), `runtime.cpu.init` (`cpu_init`),
  `runtime.cpu.trace` (dispatch bodies, trace bit), and the allocator
  `runtime.alloc.{try_alloc, try_realloc, free}` (`try_alloc(size, alignment) -> *mut u8`,
  `unsafe try_realloc(p, old_size, alignment, new_size) -> *mut u8`, both null on failure
  and for an `alignment` that is no power of two, a failed `try_realloc` leaving `p` unchanged;
  `unsafe free(p, size, alignment)`); the trapping `runtime.alloc.alloc` is derived from `try_alloc`
  (on null: `Assert` for such an `alignment`, else `OutOfMemory`). When an
  `allocator` declaration is present, the compiler redirects `runtime.alloc.{try_alloc, try_realloc, free}`
  calls to that module's `try_alloc`, `try_realloc`, and `free` (keeping legacy `alloc`/`realloc`/`free`
  rooted for compatibility); `runtime.alloc.alloc` remains derived and is never replaced;
  `std.slice.copy_raw(dst: *mut u8, src: *const u8, n: usize)`, the native code of
  `copy_bytes`; `std.slice.fill_raw(dst: *mut u8, val: u8, n: usize)`, that of `fill_bytes`;
- the slice parts of `std.mem`, whose calls lowering emits as the IR ops their bodies stand
  for (no call, no slot, no site): `slice`, `slice_mut`, `str_from` (`owner, p, len`) as
  `slice.make p len`; `slice_ptr`, `slice_ptr_mut`, `str_ptr` as `slice.ptr`, an exact `cast` to
  `usize` and one to the raw pointer type (the int cast is the element pointer's use the bounds
  audit accepts, checked-ir.md "Audit"); `str_bytes` of a string constant as `slice.make` of that
  pointer and the constant length (of any other `&str` it stays a call). A program whose std lacks
  one calls the fn;
- compiler-emitted symbols: `_start`, `__stave_main`, `__stave_signal`, `__stave_thread_start`,
  `__stave_site_table`, `__stave_pc_table`, `__stave_stack_table` (and `__stave_rt` on PTX);
- `std.cell.UnsafeCell`, the only interior-mutability type: `&T` is readonly for the optimizer
  unless T contains it;
- constructors a const-expr may call: `new` of `std.cell.UnsafeCell`, `std.atomic.U32`, `U64`,
  `Usize`, `Bool`, `std.sync.Mutex`, and `std.sync.Once`. The call is evaluated as the struct
  literal the constructor returns, with its parameters bound to the (const) arguments, so each
  body is exactly `return <struct literal>;` over const-exprs and the parameters (`Mutex<T, R>`
  and `Once<T, R>` take their rank `R` from the expected type, as any type argument);
- the ranked locks of `std.sync`: `Mutex<T, R>`, `Once<T, R>`, and `MutexGuard<T, R>` (a held lock
  of rank `R`, the ADT's second argument), and the acquisitions of rank `R`, each fn's one const
  generic param: `Mutex.lock`, `Once.get_or_init` (which also runs its `f` holding `R`), and
  `lock_pair`. The rank check (E1405, E1406) knows only these; `try_lock` acquires nothing;
- `std.thread.join`, `std.thread.par_for`, `std.thread.par_for_mut`, whose fn-value arguments get
  the thread capture checks (E0802, E0806);
- the pending-operation and linear types, which are must-consume (LANG.md §3: consumed only by a
  `self` method or moved out, no implicit drop on any path): `std.gpu.Launch` and any ADT
  implementing the prelude marker trait `std.core.MustConsume` (E1104; conflicting `impl Copy` or
  `impl Drop` is E0416);
- `std.soa.Soa<T>` with fields `ptr: *mut u8`, `len: usize`, `cap: usize`: outside `std.soa`
  its fields are the columns, one per field of the struct T (E0910 for another T): column k
  is the `[F]` place of `len` values of field k's type F at byte `cap * (sizes of fields 0..k)`
  of `ptr`. In `std.soa` only, the built-ins `soa_row_size::<T>() -> usize` (that sum over all
  fields), unsafe `soa_read::<T>(base: *const u8, cap: usize, i: usize) -> T` and
  `soa_write::<T>(base: *mut u8, cap: usize, i: usize, x: T)` move row `i` between a T and
  columns of that layout (one load or store per field; a non-struct T is one column);
- `std.vec.Vec<T>` with fields `ptr: *mut T`, `len: usize`: `v[i]` and `v[a..b]` are places in
  the `[T]` of the first `len` slots of `ptr`, read by the compiler where the index step is
  evaluated (in `std.vec` too);
- language items of std: the prelude module `std.core` and its
  traits `Copy`, `Send`, `Sync`, `Drop`, `Display`, `Write`, and the operator traits (`Add` …
  `Not`); `std.string.String` (f-string values, the `String` → `str` deref through
  `String.as_str`, f-string building through `String.new` and `String.push_str`).

**Library builds.** A `kind = "lib"` package built for x86-64 Linux links the same `runtime` and `std`
sources as an executable. What differs is decided in one place, `files.Target.link` (bits `LINK_LIB`,
`LINK_HOSTED`, `LINK_ABORT`, `LINK_STDERR`; `LINK_EXE` = 0 in every other build), and has two readers:

- **Switches.** `runtime.link` has one fn per bit: `is_lib()`, `is_hosted()`, `panic_aborts()`,
  `writes_stderr()`, all `-> bool`. A call of one, alone or behind `!`, as the whole condition of an `if`
  is a constant of the build. The front end drops the other arm (no call-graph edge, effect, rank, or
  local of it stays), and lowering writes the taken arm in place, without a branch, block, or slot: the
  code of an executable is what it is without the `if`, in debug builds too. A call of a switch lowered
  anywhere else is an internal error, so no code reads the bodies, which `return false;`. A compiler
  that does not know the switches compiles those bodies, and gets the executable arms.
- **Overlay.** `runtime/lib/` (every library build) and then `runtime/hosted/` (`LINK_HOSTED`) lie over
  `runtime/`: a file there is the module of that path in package `runtime` (`runtime/lib/lib.stv` is
  `runtime.lib`; `runtime/lib/panic.stv` would replace `runtime.panic`), and the dependencies of its
  `stave.toml` replace those of the same name, their paths relative to it. The `stave.toml` makes each
  a nested package, which no other build reads, so its files alone may declare the intrinsics below.

| intrinsic (library builds only) | arch | lowering |
|---|---|---|
| `lib_abort()` | x86-64 | `ud2`: ends the process by SIGILL where no system call may be made |
| `lib_region() -> usize` | x86-64 | the constant R, the size and alignment of a context |
| `lib_relocated() -> usize` | x86-64 | 1 if the loader applied the library's relocations: `__stave_reloc_word` (a pointer to itself in relocated `.rodata`) compared with its own address |
| `lib_resume(base: usize)` | x86-64 | abandons the call that runs in context `base`: jumps to the context's `resume_pc` on its `host_sp`. Never returns |
| `call_on_host(f: usize, a1, …, a5: usize) -> usize` | x86-64 | calls the C fn `f` (integer args, System V) on the host's stack, 16-byte aligned, and comes back to this one |

The x86-64 code generator (`x64.module.emit_lib` with `x64.cg.Lib`, then `lib_stack` and `finish`) differs
from an executable's in:

- **Context.** Stave code of a library runs on a stack inside a *context*, R bytes at a multiple of R =
  2^`Lib.r_log2` (`obj.stub.CTX_*`, `region_*`), so `thread_block` and the entry of a report fn compute
  the block as `rsp & -R`: no `fs`, `gs`, or TLS. Neither may run on the host's stack.
- **Exports.** The body of an `extern "C"` fn goes by its path; Stave calls it there (a fn value of it is
  E0807). Its C name is a thunk (`x64.libstubs`): save the callee-saved
  registers, MXCSR and the x87 control word (set to their defaults when they differ, and put back on every
  way out), clear the upper halves when `runtime.cpu.WORD` has the AVX bit, call `runtime.lib.acquire()`
  (0: `runtime.lib.refused()`, return zero), write `host_sp` and `resume_pc`, move to the context's stack,
  call `runtime.lib.enter(base)` and the body, move back, and call `runtime.lib.release(base)`.
  `lib_resume` enters it behind the body: release, then zero of every return type. `stave_set_hooks`,
  `stave_panic_count`, `stave_last_panic_copy`, `_ptr`, and `_len` are jumps to the fns of `runtime.lib`.
- **The host's stack.** `acquire`, `release`, `refused`, and those five fns run there. `lib_stack` refuses
  the library when one can reach a trap, a stack check, a fn value call, or the context. They call C code
  with `ccallN`; code on a context uses `call_on_host`, since `ccallN` there leaves its stack no bound.
- **Stack checks.** Instead of the reserve probe, every member of a call cycle and every fn made a fn value
  compares `rsp & (R - 1)` with its word of `__stave_reserve_table` behind its first `push`, and traps
  `StackOverflow` when it is below: the stack it can use down to the next check (`be.libstack`), plus the
  block page and the guard, plus 32 KiB for a signal frame of the host.
- **Not emitted:** `_start`, `__stave_main`, `__stave_signal`, `__stave_thread_start`, the panic fallback,
  imports. **Refused:** `call_on_stack`, `thread_clone`, `thread_start_addr`, `signal_handler_addr`,
  `main_addr`, `gpu_table`, `dl_*`, and with host hooks `syscallN`; the five intrinsics above everywhere
  else.

**WebAssembly** (arch `wasm`; `runtime-wasm/` only). Their names and signatures are in
`compiler/ir/src/intrinsics.stv`, not in `contracts/tables/intrinsics.toml`.

| Intrinsic | Arch | Lowering |
|---|---|---|
| `wasm_heap_base() -> usize` | wasm32 | the first page behind the shadow stack and the static data |
| `wasm_memory_grow(pages: u32) -> u32` | wasm32 | `memory.grow`: the page count before, or 2^32 - 1 if the memory did not grow |
| `wasm_memory_size() -> u32` | wasm32 | `memory.size`: the page count |
| `wasm_unreachable() -> never` | wasm32 | `unreachable`: ends the instance with a trap. It has no result, and lowering puts nothing behind it in its block |

**PTX** (arch `ptx`): `std.gpu` (the device operations of kernels, gpu-ops.md "Device operations
in checked IR"), the GPU program runtime (package `runtime-gpu/`, bound as `runtime` for
`gpu-sm86` through `[target.gpu-sm86.dependencies]`), and `std` backends for `gpu-sm86` use the
intrinsics below. User code reaches the hardware only through the safe `std.gpu` API (thread
witnesses, collectives, atomics). Every row has a checked signature, verified like the CPU rows;
a row for another `std.gpu` device operation is added with its signature and lowering. `p: usize`
is a naturally aligned global-memory address (as for the CPU atomics); `w` is `u32` or `u64`, the
width in the name; scopes and orders are spelled in the name.

A PTX row is identified by its table row (kind `Ptx(n)`), not by its spelling. On a CPU target the
verifiers and back ends of both compilers refuse every row of arch `ptx`, and the inliner's `gpu`
callee test (opt-passes.md) rejects a callee that calls one.

| Intrinsic | Lowering |
|---|---|
| `ld_acquire_sys_w(p: usize) -> w`, `ld_acquire_gpu_w(p: usize) -> w` | `ld.acquire.sys/.gpu.global.b32/.b64` |
| `st_release_sys_w(p: usize, v: w)`, `st_release_gpu_w(p: usize, v: w)` | `st.release.sys/.gpu.global` |
| `ld_relaxed_gpu_w(p: usize) -> w`, `st_relaxed_gpu_w(p: usize, v: w)` | `ld/st.relaxed.gpu.global` |
| `atom_<op>_gpu_w(p: usize, v: w) -> w` (old value), `<op>` ∈ `add or and min max exch`; `atom_cas_gpu_w(p: usize, cmp: w, v: w) -> w` | `atom.relaxed.gpu.global.<op>.<t>` (`<t>` = `.u32/.u64` for `add min max`, `.b32/.b64` for `or and exch`); `atom_cas`: `atom.relaxed.gpu.global.cas.b32/.b64`; the same names with the suffix `_acqrel`: `atom.acq_rel.gpu.global.<op>.<t>` / `.cas.b32/.b64` |
| `fence_sc_gpu()`, `fence_sc_sys()`, `fence_acqrel_gpu()` | `fence.sc.gpu`, `fence.sc.sys`, `fence.acq_rel.gpu` |
| `nanosleep(ns: u32)` | `nanosleep.u32` |
| `globaltimer() -> u64`, `clock64() -> u64` | `mov.u64 %globaltimer`, `mov.u64 %clock64` |
| `tid_x/y/z()`, `ntid_x/y/z()`, `ctaid_x/y/z()`, `nctaid_x/y/z()`, `laneid()`, `smid()`, all `-> u32` | `mov.u32` from the special register |
| `activemask() -> u32` | `activemask.b32` |
| `match_any_u32(mask: u32, v: u32) -> u32` | `match.any.sync.b32` |
| `shfl_idx_u32(mask: u32, v: u32, lane: u32) -> u32` | `shfl.sync.idx.b32` |
| `vote_ballot(mask: u32, pred: u32) -> u32` | `setp.ne.u32` (pred ≠ 0), `vote.sync.ballot.b32` |
| `bar_sync(id: u32, n: u32)` | `bar.sync id, n` (id 1–15 in the program profile; 0–15 in a kernel module) |
| `bar_warp_sync(mask: u32)` | `bar.warp.sync` |
| `ld_shared_u32(off: u32) -> u32`, `st_shared_u32(off: u32, v: u32)` | `ld/st.shared.u32 [__stave_rt_smem + off]`: the runtime's static 256 B `.shared` area; `off` < 256, a multiple of 4 |
| `atom_add_shared_u32(off: u32, v: u32) -> u32`, `atom_exch_shared_u32(off: u32, v: u32) -> u32`, `atom_cas_shared_u32(off: u32, cmp: u32, v: u32) -> u32` | `atom.shared.add.u32`, `atom.shared.exch.b32`, `atom.shared.cas.b32` on the same area (old value) |
| `stacksave() -> usize` | `stacksave.u64` (debug-build stack checks, program profile) |
| `thread_exit()` | `exit` (only at runtime start-up for lanes 1–31 of `main`'s warp; never in virtual grids) |

PTX `trap` has no intrinsic: it poisons the CUDA context. The PTX entry `__stave_rt` is
emitted by the compiler, takes one parameter `.param .u64 ctl` (the control block,
contracts/host-channel.md) and calls `runtime.gpu.start.entry(ctl: *mut u8)` on every thread, the
GPU counterpart of `runtime.start.entry`.

**Bare-metal AArch64 HAL intrinsics** (arch `a64`, permitted in `std`, `runtime`, `runtime-gpu`, or the single package named by `--hal-package <name>` / `[target.aarch64-none] hal = "<name>"`). Every operation keeps its own distinct `intrinsic.<name>` line in checked and optimized IR text (`stave.ir 4`) through to the AArch64 backend, and the optimizer treats all of them as opaque side-effecting scheduling barriers (never eliminated, CSE'd, reused, folded, hoisted, or reordered). In the HAL package (and freestanding kernel code), device registers and memory shared with interrupts or other cores must be accessed through `mmio_read_*` / `mmio_write_*`, `read_once_*` / `write_once_*`, or atomic intrinsics (`ldar_*`, `stlr_*`, `atomic_*`, `lse_*`), never through plain pointer loads or stores (which the release memory phase may reuse, hoist out of polling loops, or eliminate). Sysreg encodings are specified in `contracts/bare-metal.md`.

| Intrinsic | Arch | Effects | Lowering |
|---|---|---|---|
| `mmio_read_u8(addr: usize) -> u8` | AArch64 | reads | `ldrb wt, [xn]` |
| `mmio_read_u16(addr: usize) -> u16` | AArch64 | reads | `ldrh wt, [xn]` |
| `mmio_read_u32(addr: usize) -> u32` | AArch64 | reads | `ldr wt, [xn]` |
| `mmio_read_u64(addr: usize) -> u64` | AArch64 | reads | `ldr xt, [xn]` |
| `mmio_write_u8(addr: usize, val: u8)` | AArch64 | writes | `strb wt, [xn]` |
| `mmio_write_u16(addr: usize, val: u16)` | AArch64 | writes | `strh wt, [xn]` |
| `mmio_write_u32(addr: usize, val: u32)` | AArch64 | writes | `str wt, [xn]` |
| `mmio_write_u64(addr: usize, val: u64)` | AArch64 | writes | `str xt, [xn]` |
| `read_once_u8(p: *const u8) -> u8` | AArch64 | reads | `ldrb wt, [xn]` |
| `read_once_u16(p: *const u16) -> u16` | AArch64 | reads | `ldrh wt, [xn]` |
| `read_once_u32(p: *const u32) -> u32` | AArch64 | reads | `ldr wt, [xn]` |
| `read_once_u64(p: *const u64) -> u64` | AArch64 | reads | `ldr xt, [xn]` |
| `write_once_u8(p: *mut u8, val: u8)` | AArch64 | writes | `strb wt, [xn]` |
| `write_once_u16(p: *mut u16, val: u16)` | AArch64 | writes | `strh wt, [xn]` |
| `write_once_u32(p: *mut u32, val: u32)` | AArch64 | writes | `str wt, [xn]` |
| `write_once_u64(p: *mut u64, val: u64)` | AArch64 | writes | `str xt, [xn]` |
| `ldar_u8(p: usize) -> u8` | AArch64 | reads, orders | `ldarb wt, [xn]` |
| `ldar_u16(p: usize) -> u16` | AArch64 | reads, orders | `ldarh wt, [xn]` |
| `ldar_u32(p: usize) -> u32` | AArch64 | reads, orders | `ldar wt, [xn]` |
| `ldar_u64(p: usize) -> u64` | AArch64 | reads, orders | `ldar xt, [xn]` |
| `stlr_u8(p: usize, v: u8)` | AArch64 | writes, orders | `stlrb wt, [xn]` |
| `stlr_u16(p: usize, v: u16)` | AArch64 | writes, orders | `stlrh wt, [xn]` |
| `stlr_u32(p: usize, v: u32)` | AArch64 | writes, orders | `stlr wt, [xn]` |
| `stlr_u64(p: usize, v: u64)` | AArch64 | writes, orders | `stlr xt, [xn]` |
| `atomic_load_relaxed_u32(p: usize) -> u32` | AArch64 | reads | `ldr wt, [xn]` |
| `atomic_load_relaxed_u64(p: usize) -> u64` | AArch64 | reads | `ldr xt, [xn]` |
| `atomic_store_relaxed_u32(p: usize, v: u32)` | AArch64 | writes | `str wt, [xn]` |
| `atomic_store_relaxed_u64(p: usize, v: u64)` | AArch64 | writes | `str xt, [xn]` |
| `lse_add_relaxed_u32(p: usize, v: u32) -> u32` | AArch64 | reads, writes | `ldadd ws, wt, [xn]` |
| `lse_add_relaxed_u64(p: usize, v: u64) -> u64` | AArch64 | reads, writes | `ldadd xs, xt, [xn]` |
| `lse_add_acq_u64(p: usize, v: u64) -> u64` | AArch64 | reads, writes, orders | `ldadda xs, xt, [xn]` |
| `lse_add_rel_u64(p: usize, v: u64) -> u64` | AArch64 | reads, writes, orders | `ldaddl xs, xt, [xn]` |
| `lse_add_acqrel_u64(p: usize, v: u64) -> u64` | AArch64 | reads, writes, orders | `ldaddal xs, xt, [xn]` |
| `lse_clr_acqrel_u64(p: usize, v: u64) -> u64` | AArch64 | reads, writes, orders | `ldclral xs, xt, [xn]` |
| `lse_set_acqrel_u64(p: usize, v: u64) -> u64` | AArch64 | reads, writes, orders | `ldsetal xs, xt, [xn]` |
| `lse_eor_acqrel_u64(p: usize, v: u64) -> u64` | AArch64 | reads, writes, orders | `ldeoral xs, xt, [xn]` |
| `lse_swp_acqrel_u32(p: usize, v: u32) -> u32` | AArch64 | reads, writes, orders | `swpal ws, wt, [xn]` |
| `lse_swp_acqrel_u64(p: usize, v: u64) -> u64` | AArch64 | reads, writes, orders | `swpal xs, xt, [xn]` |
| `lse_cas_relaxed_u64(p: usize, expected: u64, desired: u64) -> u64` | AArch64 | reads, writes | `cas xs, xt, [xn]` |
| `lse_cas_acq_u64(p: usize, expected: u64, desired: u64) -> u64` | AArch64 | reads, writes, orders | `casa xs, xt, [xn]` |
| `lse_cas_rel_u64(p: usize, expected: u64, desired: u64) -> u64` | AArch64 | reads, writes, orders | `casl xs, xt, [xn]` |
| `lse_cas_acqrel_u32(p: usize, expected: u32, desired: u32) -> u32` | AArch64 | reads, writes, orders | `casal ws, wt, [xn]` |
| `lse_cas_acqrel_u64(p: usize, expected: u64, desired: u64) -> u64` | AArch64 | reads, writes, orders | `casal xs, xt, [xn]` |
| `compiler_fence()` | AArch64 | orders | no instruction. The optimizer counts it, and a call by name of a fn that runs it, as a read of every local of the body that has a slot (its address was taken, or a part of it was assigned): stores to such a local, a wipe before the return for one, stay. A local that is never borrowed and only assigned as a whole is a value without a slot, so `key = [0; N]` alone wipes nothing; assign its elements or go through `&mut`. Copies in registers, in spill slots, and in the temporary an array literal is built in are not wiped: fill a secret buffer in place |
| `dmb_ish()` | AArch64 | orders | `dmb ish` |
| `dmb_ishld()` | AArch64 | orders | `dmb ishld` |
| `dmb_ishst()` | AArch64 | orders | `dmb ishst` |
| `dmb_osh()` | AArch64 | orders | `dmb osh` |
| `dmb_oshld()` | AArch64 | orders | `dmb oshld` |
| `dmb_oshst()` | AArch64 | orders | `dmb oshst` |
| `dmb_sy()` | AArch64 | orders | `dmb sy` |
| `dsb_ish()` | AArch64 | orders | `dsb ish` |
| `dsb_ishld()` | AArch64 | orders | `dsb ishld` |
| `dsb_ishst()` | AArch64 | orders | `dsb ishst` |
| `dsb_osh()` | AArch64 | orders | `dsb osh` |
| `dsb_oshld()` | AArch64 | orders | `dsb oshld` |
| `dsb_oshst()` | AArch64 | orders | `dsb oshst` |
| `dsb_sy()` | AArch64 | orders | `dsb sy` |
| `isb()` | AArch64 | orders | `isb` |
| `csdb()` | AArch64 | orders | `csdb` |
| `sb()` | AArch64 | orders | `sb` |
| `ssbb()` | AArch64 | orders | `ssbb` |
| `pssbb()` | AArch64 | orders | `pssbb` |
| `clrbhb()` | AArch64 | orders | `clrbhb` |
| `spec_index_mask_u32(idx: u32, cap_pow2_mask: u32) -> u32` | AArch64 | orders | `cmp; csel ls; csdb` |
| `spec_index_mask_u64(idx: u64, cap_pow2_mask: u64) -> u64` | AArch64 | orders | `cmp; csel ls; csdb` |
| `mrs_sys_reg(reg: u32) -> u64` | AArch64 | reads, orders | `mrs xt, <reg>` (constant `reg` in closed table) |
| `msr_sys_reg(reg: u32, val: u64)` | AArch64 | writes, orders | `msr <reg>, xt` (constant `reg` in closed table) |
| `daif_get() -> u64` | AArch64 | reads | `mrs xt, daif` |
| `daif_set_mask(mask: u32)` | AArch64 | writes, orders | `msr daifset, #imm4` (constant `0..16`) |
| `daif_clr_mask(mask: u32)` | AArch64 | writes, orders | `msr daifclr, #imm4` (constant `0..16`) |
| `set_pan_val(b: u32)` | AArch64 | writes, orders | `msr pan, #b` (constant `0..2`) |
| `set_spsel_val(b: u32)` | AArch64 | writes, orders | `msr spsel, #b` (constant `0..2`) |
| `tlbi_vmalle1()` | AArch64 | writes, orders | `tlbi vmalle1` |
| `tlbi_vmalle1is()` | AArch64 | writes, orders | `tlbi vmalle1is` |
| `tlbi_vae1(arg: u64)` | AArch64 | writes, orders | `tlbi vae1, xt` |
| `tlbi_vae1is(arg: u64)` | AArch64 | writes, orders | `tlbi vae1is, xt` |
| `tlbi_vale1(arg: u64)` | AArch64 | writes, orders | `tlbi vale1, xt` |
| `tlbi_vale1is(arg: u64)` | AArch64 | writes, orders | `tlbi vale1is, xt` |
| `tlbi_vaae1is(arg: u64)` | AArch64 | writes, orders | `tlbi vaae1is, xt` |
| `tlbi_aside1(arg: u64)` | AArch64 | writes, orders | `tlbi aside1, xt` |
| `tlbi_aside1is(arg: u64)` | AArch64 | writes, orders | `tlbi aside1is, xt` |
| `dc_cvac(va: usize)` | AArch64 | writes, orders | `dc cvac, xt` |
| `dc_cvau(va: usize)` | AArch64 | writes, orders | `dc cvau, xt` |
| `dc_civac(va: usize)` | AArch64 | writes, orders | `dc civac, xt` |
| `dc_ivac(va: usize)` | AArch64 | writes, orders | `dc ivac, xt` |
| `dc_zva(va: usize)` | AArch64 | writes, orders | `dc zva, xt` |
| `ic_ivau(va: usize)` | AArch64 | writes, orders | `ic ivau, xt` |
| `ic_iallu()` | AArch64 | writes, orders | `ic iallu` |
| `ic_ialluis()` | AArch64 | writes, orders | `ic ialluis` |
| `eret_trap()` | AArch64 | orders, does not return | `eret` |
| `svc_imm(imm: u16)` | AArch64 | reads, writes, orders | `svc #imm16` (constant `0..65536`) |
| `hvc_imm(imm: u16)` | AArch64 | reads, writes, orders | `hvc #imm16` (constant `0..65536`) |
| `smc_imm(imm: u16)` | AArch64 | reads, writes, orders | `smc #imm16` (constant `0..65536`) |
| `brk_imm(imm: u16)` | AArch64 | orders, does not return | `brk #imm16` (constant `0..65536`) |
| `wfi()` | AArch64 | orders | `wfi` |
| `wfe()` | AArch64 | orders | `wfe` |
| `sev()` | AArch64 | orders | `sev` |
| `sevl()` | AArch64 | orders | `sevl` |
| `yield_hint()` | AArch64 | orders | `yield` |
| `xpaci(ptr: usize) -> usize` | AArch64 | orders | `xpaci rd` |
