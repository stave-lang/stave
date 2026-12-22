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
- A new golden holds only what its test decides, once:
  - no positions in std or runtime files and no program-wide totals: pass the text through
    `golden_norm` (`tools/ci-step/golden-lib.sh`);
  - no golden of a verdict on inputs that are themselves compiler output (a mutant of a dump):
    check that it does not crash, and pin verdicts on fixed inputs only;
  - one golden per fact: a diagnostic's text is in `tests/golden/gate/diags/` (human form;
    `diags-json.txt` keeps one case per JSON shape), other goldens at most its code and position;
  - the full output only where the output is the point of the test, `//~` checks otherwise;
  - a new suite gets a file per test, not one more corpus-wide file.
- Sources below `compiler/` have no parameter `from` clause, no `Vec` of references, and no new
  `rec fn` (`tools/ci-step/run.sh stage1-rules`).
- Comments say only what the code cannot: invariants, reasons, non-obvious constraints. They do
  not refer to tasks, issues, milestones, or history, and there is no commented-out code.

## Golden bless patch from CI

When a golden check fails on a pull request, the run makes a patch of the PR head that writes what
the gates produced: text goldens, key sets, known lists and dup baselines. Its job summary
(`golden-manifest`) lists the files with their line counts and the gate legs that did not pass.

```sh
tools/ci-step/golden-pull.sh [RUN|PR]   # no argument: this branch's PR; needs gh
git diff --cached                        # review: the patch holds the output, right or wrong
git commit
```

- The patch is partial when a leg stopped before reaching a check (a crash, a time limit, an
  earlier step of the same leg failing): push it and pull again.
- A patch labelled stale: the branch does not contain the main commit CI merged it with. Rebase,
  push, pull the new patch. On a golden conflict in a rebase, take either side, push, pull.
- A golden that no gate writes any more is not deleted by the patch: `git rm` it.

## Golden churn budget

The `golden-churn` check counts the lines a pull request adds under `tests/golden/` and in
`tools/ci-step/*baseline*.txt`, from its merge base with main, and fails above 1000. Deleted lines
do not count. Run it locally with `tools/ci-step/golden-churn.sh [BASE]` (`GOLDEN_ADD_BUDGET`
changes the limit).

Over budget, first make the goldens smaller: a golden over output that moves with unrelated changes
(std positions, program-wide totals, verdicts on compiler output) has no signal. The `golden-bulk`
label is for a change whose point rewrites many goldens at once, or that adds a large new suite:
a new golden format, a printer or diagnostic wording change, a new target. Review such a diff by
sample and say in the pull request why it is that large.

## Licence

Contributions are licensed under the same terms as the project: [MIT](LICENSE-MIT) or
[Apache-2.0](LICENSE-APACHE), at your option, with no additional terms.
