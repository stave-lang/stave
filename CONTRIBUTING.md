# Contributing

## Environment

Build and test on Linux (x86-64 or AArch64): the tests run the ELF binaries the compiler
produces, and `tools/ci-step/run.sh` refuses to run elsewhere. The Rust toolchain is pinned in
`rust-toolchain.toml`; rustup installs it automatically.

## Before a pull request

```sh
tools/ci-step/run.sh check
```

`check` runs, in order:

- `fmt`: `cargo fmt --all --check`
- `stave-fmt`: `stave fmt --check std runtime` (`stave fmt std runtime` rewrites them)
- `clippy`: `cargo clippy --workspace --all-targets -- -D warnings`
- `test`: `cargo test --workspace`
- `gen-check`: the generated tables are up to date
- `gen-stale`: line 2 of every generated file lists the SHA-256 of each input; an edited input
  without `gen` fails by `sha256sum`, without a build
- `lang-budget`: `LANG.md` is at most 18000 tokens, counted as `ceil(bytes / 4)` of the UTF-8 file
  (`tools/ci-step/lang-budget.sh`)

Each step can be run alone (`run.sh stage1-test`; extra arguments go to the test runner).

## Rules

- Language changes update `LANG.md`, the grammar (`contracts/grammar.ebnf`), the diagnostic
  registry (`contracts/diagnostics.toml` and `contracts/diagnostic-codes.md`), and
  `tests/conformance/` together.
- Files under `*/generated/` are never edited by hand. Change the source in `contracts/` and run
  `tools/ci-step/run.sh gen`.
- Golden files: `STAVE_GOLDEN=write` rewrites the text goldens in `tests/golden/` (diagnostics,
  exit codes, program output, encoder reports); `STAVE_BLESS=1` rewrites the known lists and
  baselines. Review the diff before committing it. Hashes of dumps and binaries are not
  committed: in golden mode the gates write them to `target/golden-manifest/`
  (`STAVE_MANIFEST_DIR`), and CI posts how they differ from main's in the job summary without
  failing (`tools/ci-step/golden-report.sh --manifests BASE_DIR HEAD_DIR` does the same locally).
  The keys of each manifest, without hashes, are a text golden (`tests/golden/GATE/*.keys`): an
  entry that appears, vanishes, or turns into a refusal (`.err`) fails `check`.
  `STAVE_MANIFEST_ITEMS=1`, as CI sets it, also writes the per-item hashes the report uses to
  name the fns and files that changed.
- Sources below `compiler/` have no parameter `from` clause, no `Vec` of references, and no new
  `rec fn` (`tools/ci-step/run.sh stage1-rules`).
- Comments say only what the code cannot: invariants, reasons, non-obvious constraints. They do
  not refer to tasks, issues, milestones, or history, and there is no commented-out code.

## Licence

Contributions are licensed under the same terms as the project: [MIT](LICENSE-MIT) or
[Apache-2.0](LICENSE-APACHE), at your option, with no additional terms.
