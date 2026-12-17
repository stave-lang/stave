# Stave

C/Rust-like, SIMD-first systems language. Compiles to static ELF for x86-64 and AArch64 Linux;
PTX for NVIDIA GPUs is designed. Goal: whole programs and the compiler itself run on the GPU.

- Stave is new: read `LANG.md` before writing Stave code. Don't guess syntax from Rust.
- `compiler/`: self-hosted compiler in Stave, bootstrapped from `tools/seed/SEED`. `std/`, `runtime/`,
  `runtime-wasm/`: Stave sources linked into every program.
- `contracts/`: the one copy of machine-read contracts (grammar, diagnostic registry, formats,
  `contracts/tables/`). `compiler/*/generated/` comes from them via the standalone Rust generators
  `tools/ll1gen`, `tools/diaggen`, and `tools/gen-tables` (outside `check`): run the `gen` step,
  never edit generated files by hand.
- A language change updates `LANG.md`, the grammar, the diagnostic registry, and
  `tests/conformance/` together.
- Build/test through `tools/ci-step/run.sh <step>` (`check`, `test`, `gen`, ...), Linux only.
- `std/`, `runtime/`, `runtime-wasm/`, and `compiler/` stay `stave fmt`-clean: `check` runs
  `stave fmt --check` on them.
- Goldens: `STAVE_GOLDEN=write` rewrites the text goldens in `tests/golden/`; `STAVE_BLESS=1` the
  known lists and baselines. Review the diff. Hash manifests are not in git: gates write them to
  `target/golden-manifest/` and CI reports how they differ from main's without failing; their key
  sets (`tests/golden/**/*.keys`) are text goldens.

## Comments

- Comment only what the code can't say: invariants, reasons, non-obvious constraints.
- Never reference tasks, issues, specs, requirement ids, milestones, decisions, dates, or who
  decided. State the rule itself.
- No commented-out code, no change history.
