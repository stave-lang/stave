# Stave

A systems language with C/Rust-like syntax, SIMD in the type system, and memory safety without
lifetimes. Compiles to static ELF for x86-64 and AArch64 Linux, to macOS on ARM, to Windows, to
WebAssembly, and to NVIDIA GPUs.
Goal: whole programs, and the compiler itself, run on the GPU.

**Status: pre-alpha, an experiment.** Not for production use; the language still changes. The first
builds are on the [releases page](https://github.com/stave-lang/stave/releases) ([Install](#install)).
The compiler is written in Stave and builds itself.

| target | what you get | vectors |
|---|---|---|
| `x86_64-linux`, `-v2`, `-v3`, `-v4` | static executables; C libraries (`kind = "lib"`) | 128 bits, 256 (`-v3`, AVX2), 512 (`-v4`, AVX-512) |
| `aarch64-linux` | static executables | 128 bits, NEON |
| `aarch64-macos` | executables for macOS 14.4 or later, linked by `ld64.lld` | 128 bits, NEON |
| `x86_64-windows` | executables for Windows 10 1809 or later, linked by `lld-link` | 128 bits |
| `aarch64-windows` | executables for Windows 11 on ARM, linked by `lld-link` | 128 bits, NEON |
| `wasm32`, `wasm32+simd128` | WebAssembly modules | 128 bits with `simd128` |
| x86-64 with `kernel fn` | an executable whose kernels run on an NVIDIA GPU through `std.gpu` | |
| `gpu-sm86` | an executable that runs the whole program on an NVIDIA GPU | |

The GPU targets need an NVIDIA driver to run and nothing from CUDA to build. They are tested by hand
on one card, an RTX A6000; CI has no GPU.

## Goals

- **Fast compilation.** Compile time is a feature of the language, not only of the compiler. The
  grammar is LL(1) and every item parses on its own, so the front end, the checkers, the optimizer
  and code generation run in parallel. There is no libc and no external linker: the compiler writes
  the executable itself.
- **SIMD first.** Vector types, chunk loops with a mandatory tail, and CPU dispatch are language
  constructs checked by the type system, not intrinsics and not a hope that a loop auto-vectorizes.
- **The GPU as a runtime target.** Whole programs run on the GPU, not only kernels: heap, recursion,
  function values, threads, and I/O through a thin host shim. *Status: works; speed is the open work.*
- **The GPU as a compilation backend.** The compiler, a data-parallel program, is to run on the GPU
  itself. This already constrains the language: syntax and data model must be parallel-parseable.
  *Status: some stages exist as kernels; the compiler runs on the CPU.*
- **Safe and small.** Memory safety without lifetime annotations, and a reference short enough for a
  coding agent to load whole (`LANG.md`). A core of the language is modeled in Lean 4 with a proof of
  type safety ([formal/README.md](formal/README.md)); the compiler itself is not proved.

## Known limits

- Memory safety is the aim, not yet a guarantee: the borrow checker is young, and soundness bugs
  are expected. A safe program that corrupts memory is a compiler bug; please report it.
- The checker is stricter than the rules need: some valid programs are rejected.
- `--release` inlines small functions and moves arithmetic on unchanged values out of loops, but does
  not vectorize scalar loops: plain scalar code is slower than `gcc -O2` ([Benchmark](#benchmark)).
- C can call Stave (libraries for x86-64 Linux); Stave can call C shared libraries on x86-64 and
  AArch64 Linux.
- "Safe code cannot deadlock" covers ranked locks and thread joins only.
- The compiler runs on Linux only.

The full list, with examples and rewrites, is in
[contracts/known-limits.md](contracts/known-limits.md).

## Roadmap

In order: checker soundness (adversarial testing, proofs) and a safe `std` with as little `unsafe` as
possible → faster release code and faster GPU code → C libraries for more targets → the compiler on
the GPU.

## A taste

Blocks are statements, enum variants are always qualified, arithmetic traps on overflow, and
every lossy conversion is spelled out:

```stave
import std.io;

enum Shape { Circle(f64), Rect { w: f64, h: f64 } }

fn area(s: Shape) -> f64 {
    return match s {
        Shape.Circle(r) => 3.14159 * r * r,
        Shape.Rect.{ w, h } => w * h,
    };
}

fn main() -> i32 {
    let a = area(Shape.Rect.{ w: 2.0, h: 3.0 });
    io.print(f"area = {a}\n");                      // area = 6.0
    let big: i64 = 300;
    let b: u8 = big as| u8;                         // saturating cast: 255
    return 0;
}
```

SIMD: vector types, chunk loops with a mandatory tail, and runtime CPU
dispatch:

```stave
fn sum_base(xs: &[f32]) -> f32 {
    let mut acc = f32x4.splat(0.0);
    for v: f32x4 in xs { acc = acc + v; } tail masked (v, m) { acc = acc + m.select(v, f32x4.splat(0.0)); }
    return acc.reduce_add();
}

fn sum_v3(xs: &[f32]) -> f32 needs(avx2) {
    let mut acc = f32x8.splat(0.0);
    for v: f32x8 in xs { acc = acc + v; } tail masked (v, m) { acc = acc + m.select(v, f32x8.splat(0.0)); }
    return acc.reduce_add();
}

dispatch fn sum(xs: &[f32]) -> f32 { avx2 => sum_v3, _ => sum_base, }
```

GPU: a kernel takes typed device memory, a launch borrows its buffers until `wait`, and `dispatch`
falls back to the CPU when there is no device:

```stave
import std.gpu;

kernel fn saxpy(t: gpu.Thread1, a: f32, x: gpu.In<f32>, y: gpu.Out<f32>) {
    let i = t.global();
    match y.at(t) {
        Option.Some(yi) => { *yi = a * x[i] + *yi; }
        Option.None => {}
    }
}

fn run_gpu(hx: &[f32], hy: &mut [f32]) -> Result<(), gpu.Error> needs(cuda) {
    let dev = gpu.Device.open(0)?;
    let s = dev.stream()?;
    let dx = dev.alloc_copy(hx)?;
    let mut dy = dev.alloc_copy(hy)?;
    saxpy.launch(&s, gpu.Grid1.cover(hx.len(), 256), 2.0, &dx, &mut dy)?.wait()?;
    return dy.to_host(hy);
}

fn run_cpu(hx: &[f32], hy: &mut [f32]) -> Result<(), gpu.Error> {
    for i in 0..hx.len() { hy[i] = 2.0 * hx[i] + hy[i]; }
    return Result.Ok(());
}

dispatch fn run(hx: &[f32], hy: &mut [f32]) -> Result<(), gpu.Error> { cuda => run_gpu, _ => run_cpu, }
```

An ordinary program also runs on the GPU as a whole, unchanged: `stave run --target gpu-sm86 app.stv`.

`LANG.md` is the full language reference, written for people and coding agents.

## Install

Pre-alpha builds for x86-64 and AArch64 Linux are on the
[releases page](https://github.com/stave-lang/stave/releases): the compiler with `std/` and the
runtimes, nothing else needed.

```sh
tag=v0.1.0-alpha.7
name=stave-${tag#v}-$(uname -m)-linux
gh release download $tag --repo stave-lang/stave
sha256sum -c SHA256SUMS
gh attestation verify $name.tar.xz --repo stave-lang/stave \
  --signer-workflow stave-lang/stave/.github/workflows/release.yml \
  --source-ref refs/tags/$tag --deny-self-hosted-runners
tar xf $name.tar.xz
$name/bin/stave --version
```

`gh attestation verify` fails unless this repository's release workflow built the file from that tag.
In CI, keep the archive's SHA-256 in your own repository as well.

## Build

Linux only (x86-64 and AArch64; plus `wasm32` WebAssembly output); `stave run` executes the built ELF
natively. The CI and default workflow bootstraps `stave` from `tools/seed/SEED`, an x86-64 binary, via
`tools/ci-step/run.sh`; the Rust toolchain in `rust-toolchain.toml` is needed only for the
standalone `tools/{ll1gen,diaggen,gen-tables}` generators.

```sh
tools/ci-step/run.sh seed fetch                           # pinned stave seed binary
tools/ci-step/run.sh check                                # compiler build, tests, fmt, and golden gates
```

## Benchmark

Measured with the v0.1.0-alpha.7 compiler, which is written in Stave and built by itself. One
generated 101,042-line program, written identically in Stave and C99 (same checksum in every
build), and three small scalar kernels. Milliseconds, wall clock; C at 16 threads = 81 files built
with `xargs -P 16`, then linked. Details, flags, and caveats: [bench/README.md](bench/README.md).

| compiler | compile, 1 thread | compile, 16 threads | binary, MB | corpus run | nbody | hashmix | sieve |
|---|---:|---:|---:|---:|---:|---:|---:|
| stave | 1418 | 444 | 6.2 | 167 | 243 | 264 | 1113 |
| stave --release | 2788 | 646 | 4.0 | 81 | 92 | 143 | 308 |
| tcc | 84 | 34 | 3.1 | 175 | 332 | 319 | 905 |
| gcc -O0 | 6427 | 814 | 2.8 | 153 | 304 | 309 | 1077 |
| gcc -O2 | 35676 | 3781 | 1.4 | 40 | 89 | 119 | 217 |
| clang -O0 | 3307 | 589 | 2.9 | 158 | 330 | 294 | 854 |
| clang -O2 | 21365 | 2362 | 2.0 | 31 | 88 | 122 | 258 |

i7-10700F (8 cores / 16 threads), Debian 13, gcc 14.2.0, clang 19.1.7, tcc 0.9.27; corpus seed 1;
median of 5. C binaries exclude libc (dynamically linked).

- **Compile time.** On one thread Stave compiles 4.5x faster than `gcc -O0`, 2.3x faster than
  `clang -O0`, and 17x slower than tcc. On 16 threads the lead over parallel C builds shrinks to
  1.8x and 1.3x. A `--release` build takes twice as long as a debug build on one thread, and is 13x
  faster than `gcc -O2`.
- **Run time.** A debug build runs at about `-O0` speed. A `--release` build is level with
  `gcc -O2` on nbody, 1.2x slower on hashmix and 1.4x on sieve, and 2.1x slower on the call-heavy
  corpus.
- **The compiler itself**, about 360,000 lines, builds in 2.0 s (debug) or 3.0 s (`--release`) on 16
  threads, and in 6.5 s or 12.2 s on one.
- **Hello world** builds in 36 ms, nearly all of it spent on `std` and the runtime, which every build
  compiles from source. The executable is 144 KB, or 59 KB with `--release`.

### SIMD kernels

Nine kernels written with explicit vector ops in Stave, each against a plain C99 twin of the same
algorithm built with `-march=x86-64-v3 -ffp-contract=off`, the instruction set of
`x86_64-linux-v3`. Every build prints the same output. Milliseconds, whole process, median of 7.
Details: [bench/simd/README.md](bench/simd/README.md).

| build | sum | dot | minmax | filter | bytesearch | prefix | histogram | matmul4 | utf8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| stave x86_64-linux-v3 --release | 140 | 146 | 292 | 259 | 49 | 113 | 153 | 48 | 33 |
| stave x86_64-linux --release | 141 | 159 | 583 | 710 | 100 | 139 | 225 | 88 | 63 |
| gcc -O2 | 139 | 142 | 1119 | 324 | 464 | 187 | 50 | 74 | 491 |
| gcc -O3 | 140 | 143 | 1119 | 321 | 455 | 188 | 51 | 45 | 483 |
| clang -O2 | 140 | 142 | 1119 | 298 | 287 | 173 | 50 | 96 | 508 |

What the table compares: vector code written by hand in Stave with what a C compiler makes of a
scalar loop. C with hand-written intrinsics is not measured.

- gcc vectorizes the twins of sum, dot and matmul4 by itself (and one of the two bytesearch
  loops). There Stave is level with `gcc -O2` on sum and dot. On matmul4 it is 1.5x faster than
  `gcc -O2` and 6% behind `gcc -O3`.
- gcc leaves minmax, filter, prefix, utf8 and the bytesearch search loop scalar. There the
  explicit vector code is 1.2x to 15x faster than `gcc -O2`. The utf8 twin is a scalar decoder, a
  different algorithm from the table-driven vector one.
- histogram is 3x slower. AVX2 has no scatter, so the vector form runs lane by lane inside
  `emulate { }`; on this target a scalar loop is the right code.
- The `x86_64-linux` row uses 128-bit SSE4.2 vectors, a smaller instruction set than the C rows.

## Layout

- `LANG.md`: language reference. `contracts/`: grammar, diagnostic registry, tables, file formats.
- `compiler/`: the compiler, written in Stave: front end and command line in `src/`, IR in `ir/`,
  optimizer in `opt/`, back ends in `x64/`, `a64/`, `wasm/`, `ptx/`.
- `std/`: standard library. `runtime/`, `runtime-wasm/`, `runtime-gpu/`: what a program starts on.
- `tests/conformance/`: language conformance suite. `formal/`: the Lean model and its proofs.
- `bench/`: benchmarks. `tools/`: generators and CI steps.

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.
