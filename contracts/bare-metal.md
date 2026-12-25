# Bare-Metal Targets

This contract describes freestanding bare-metal compilation for `aarch64-none`.

## Target `aarch64-none`

- Row `9` in `ir.bytes.TARGETS` (`N_TARGETS = 10`).
- Baseline CPU feature set is `0` (no NEON, FP16, SVE, or SVE2 assumed).
- Selects the `runtime/none/` overlay during package discovery (`runtime/none/stave.toml` binds `arch` and `oscall` to `runtime/none/aarch64`, with zero Linux `svc #0` instructions).
- Hosted targets and `runtime/stave.toml` are unchanged.

## Entry Point and ELF Layout

- On `aarch64-none`, a binary package may define either `fn main` or an exported `extern "C" fn _start(...)`.
- When `_start` is exported and `main` is absent, `e_entry` points directly to `_start`, hosted Linux `_start`, `__stave_main`, `__stave_signal`, `__stave_thread_start`, and `PT_INTERP` are omitted, and `PT_GNU_STACK` is disabled (`gnu_stack = false`).
- Panic metadata tables (`__stave_site_table`, `__stave_pc_table`, `__stave_stack_table`, `__stave_reserve_table`) are emitted so freestanding panic handlers can inspect sites and PCs.

## Thread Pointer (`TPIDR_EL1`)

- On `aarch64-none`, `thread_block` emits `mrs x0, tpidr_el1` (`0xd538_d080`), `set_thread_block` emits `msr tpidr_el1, x0` (`0xd518_d080`), and alternate-stack entry reads `tpidr_el1`.
- On `aarch64-linux*`, `tpidr_el0` is unchanged.

## General-Registers-Only Mode (`--no-fp` / `fp = false`)

- Rejects `f32`, `f64`, and SIMD vector types/values during AArch64 analysis.
- Omits `__stave_fmod`.
- Uses `FPOOL = 0` and zero FP callee-saved registers in register allocation.
- Uses GPR-only loops for memory copies and zero-fills so no FP, NEON, or SVE instructions are emitted.

## Manifest and CLI Options

Under `[target.aarch64-none]` in `stave.toml`:

- `base_addr`: page-aligned virtual load base (decimal/hex integer or quoted `u64` string for higher-half addresses).
- `phys_addr`: page-aligned physical load base (`p_paddr` offset from `base_addr`).
- `objects`: array of relocatable ELF64 object paths merged via `elfin.merge_elf_rel`.
- `fp`: boolean (`false` enables general-registers-only codegen).
- `hal`: HAL package name string.

Equivalent CLI flags on `stave build` / `stave check`:

- `--no-fp`
- `--hal-package <name>`
- `--base-addr <addr>`
- `--phys-addr <addr>`
- `--object <path.o>` (repeatable)
