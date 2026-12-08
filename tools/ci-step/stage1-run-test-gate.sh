#!/bin/sh
# stage1's `run` and `test` against stage0's (contracts/cli-stage1.md):
#
# 1. Build `stage1` with stage0 (`timeout 1800`).
# 2. `stage1 test` and `stave test` on library packages of stage1 and on small packages written
#    here (passing, failing, trapping, timed-out, and parameterized `test fn`s, a dependency's
#    `test fn`, `--filter`, `--input`, `--release`): stdout byte-equal (the conformance line, every
#    result line in order, the `test fns:` summary) and the same exit status.
# 3. `stage1 run` and `stave run` on conformance run programs (also `--release` and with ARGS):
#    stdout byte-equal and the same exit status.
# 4. `stage1 test` and `stave test` on directories of conformance tests: a corpus written here
#    that uses every annotation, `expected.*` file, malformed form, and failing outcome, run whole,
#    with `--filter`, `--exact`, `--target`, `--timeout`, and `--input`; and conformance
#    directories stage1 compiles as stage0 does. Stdout byte-equal and the same exit status.
# Every compiler and program run is under `timeout`.
#
#   tools/ci-step/run.sh stage1-run-test-gate
#   tools/ci-step/run.sh stage1-corpus-diff    (mode `corpus`: step 1, then `stage1 test` against
#                                              `stave test` on every directory of
#                                              tests/conformance, one line each; fails if any
#                                              differs)
set -eu
MODE="${1:-gate}"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/stage1-run-test-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
export STAVE_STD_DIR="$ROOT"

if [ "$PROFILE" = release ]; then
  cargo build -q --locked --release -p stave-cli
else
  cargo build -q --locked -p stave-cli
fi

rm -rf "$OUT"
mkdir -p "$OUT/pkg" "$OUT/cmp"
S1="$OUT/stage1"
timeout 1800 "$S0" build "$ROOT/stage1" -o "$S1" >"$OUT/build.log" 2>&1 || {
  cat "$OUT/build.log" >&2
  exit 1
}

# Packages with every kind of `test fn` result.
pkg() {
  mkdir -p "$OUT/pkg/$1/src"
  printf 'name = "%s"\nkind = "%s"\nversion = "0.1.0"\n%s' "$1" "$2" "$3" >"$OUT/pkg/$1/stave.toml"
}
pkg outcomes bin ""
cat >"$OUT/pkg/outcomes/src/main.stv" <<'EOF'
import std.debug;
import std.io;
import std.vec;

fn main() -> i32 {
    return 0;
}

fn at(v: &vec.Vec<u32>, i: usize) -> u32 { return v.as_slice()[i]; }

fn grow(a: u8, b: u8) -> u8 { return a + b; }

test fn passes() {
    debug.assert(io.kind("stave.toml").is_ok(), "runs in the package directory");
}

test fn asserts() {
    io.print("line one\n");
    io.eprint("to stderr\n");
    let one: u32 = 1;
    debug.assert(one + 1 == 3, "arithmetic");
}

test fn traps_bounds() {
    let mut v = vec.Vec::<u32>.new();
    v.push(1);
    let x = at(&v, 5);
    io.print(f"never {x}\n");
}

test fn traps_overflow() {
    let x = grow(200, 100);
    io.print(f"never {x}\n");
}

test fn many_lines() {
    for i in 0u32..30 { io.print(f"out {i}\n"); }
    debug.assert(false, "after thirty lines");
}

test fn spins() {
    io.print("before the loop\n");
    let mut n: u64 = 0;
    loop { n = n +% 1; }
}

test fn inputs_pass(a: u8, b: u8) requires(a < 100 && b < 100) {
    debug.assert((a as u32) + (b as u32) < 200, "sum");
}

test fn inputs_fail(x: u32) requires(x < 1000) {
    debug.assert(x < 500, "x below 500");
}

test fn inputs_skipped(x: u32) requires(x % 1000 == 7) {
    debug.assert(x % 1000 == 7, "filtered");
}

test fn bad_utf8_stdout() {
    let b: [u8; 4] = [104, 105, 255, 10];
    let _ = io.write_all(1, &b);
    debug.assert(false, "not UTF-8");
}
EOF
pkg withdep bin '
[dependencies]
dep = { path = "dep" }
'
mkdir -p "$OUT/pkg/withdep/dep/src"
printf 'name = "dep"\nkind = "lib"\nversion = "0.1.0"\n' >"$OUT/pkg/withdep/dep/stave.toml"
cat >"$OUT/pkg/withdep/dep/src/lib.stv" <<'EOF'
import std.debug;

pub fn twice(x: u32) -> u32 { return x * 2; }

test fn not_run_by_the_root() {
    debug.assert(false, "a dependency's test fn belongs to its own package");
}
EOF
cat >"$OUT/pkg/withdep/src/main.stv" <<'EOF'
import std.debug;
import dep;

fn main() -> i32 {
    return dep.twice(0) as% i32;
}

test fn uses_dep() {
    debug.assert(dep.twice(4) == 8, "twice");
}
EOF

fail=0
n=0
LIMIT=600
# same LABEL DIR ARGS...: stage0 and stage1 give the same stdout and exit status for `ARGS`, run
# in DIR.
same() {
  label="$1"
  dir="$2"
  shift 2
  d="$OUT/cmp/$label"
  mkdir -p "$d"
  r0=0
  r1=0
  # CLOSED_STDIN: fd 0 is closed. CLOSED_OUT: a redirection closing fd 1 and / or 2, placed last
  # so the file redirections do not undo it.
  in="</dev/null"
  [ -z "${CLOSED_STDIN:-}" ] || in="0<&-"
  (cd "$dir" && eval "timeout $LIMIT \"\$S0\" \"\$@\" $in >\"\$d/out0\" 2>\"\$d/err0raw\" ${CLOSED_OUT:-}") || r0=$?
  (cd "$dir" && eval "PATH=/bin:/usr/bin timeout $LIMIT \"\$S1\" \"\$@\" $in >\"\$d/out1\" 2>\"\$d/err1\" ${CLOSED_OUT:-}") || r1=$?
  # stage0 alone prints the compiler selection, stack, and emulation lines; its prefix is `stave:`
  grep -v -E "^(compiled on |stack: |emulated: )" "$d/err0raw" | sed "s/^stave: /stage1: /" >"$d/err0" || true
  n=$((n + 1))
  if [ "$r0" != "$r1" ] || ! cmp -s "$d/out0" "$d/out1" || ! cmp -s "$d/err0" "$d/err1"; then
    echo "stage1-run-test-gate: DIFF $label: $* (exit stage0=$r0 stage1=$r1)"
    diff "$d/out0" "$d/out1" | head -n 20 || true
    diff "$d/err0" "$d/err1" | head -n 10 || true
    fail=1
  fi
}

if [ "$MODE" = corpus ]; then
  # every directory of the conformance corpus (`_selftest` too, as a suite root of its own)
  LIMIT=1800
  for t in "$ROOT"/tests/conformance/*/; do
    b="$(basename "$t")"
    start=$(date +%s)
    same "corpus-$b" "$ROOT" test "tests/conformance/$b"
    echo "stage1-corpus-diff: $b ($(($(date +%s) - start)) s): $(tail -n 1 "$OUT/cmp/corpus-$b/out1")"
  done
  if [ "$fail" != 0 ]; then
    echo "stage1-corpus-diff: FAILED" >&2
    exit 1
  fi
  echo "stage1-corpus-diff: ok ($n directories)"
  exit 0
fi

for t in prims/seq obj x64; do
  same "test-$(echo "$t" | tr / _)" "$ROOT" test "stage1/$t"
done
P="$OUT/pkg"
same test-outcomes "$P" test outcomes --timeout 2
same test-outcomes-release "$P" test outcomes --timeout 2 --release
same test-filter "$P" test outcomes --filter inputs
same test-filter-none "$P" test outcomes --filter nothing_matches
same test-exact "$P" test outcomes --filter main.passes --exact
same test-input "$P" test outcomes --filter main.inputs_fail --exact --input 24
same test-input-past "$P" test outcomes --filter main.inputs_fail --exact --input 99999
same test-input-several "$P" test outcomes --input 0
same test-dep "$P" test withdep
if ! grep -q '^ok        test main.uses_dep$' "$OUT/cmp/test-dep/out1"; then
  echo "stage1-run-test-gate: test-dep ran no test fn of the root"
  fail=1
fi
# fd 0 closed in the parent: the memory file and pipes must not take the child's standard fds
CLOSED_STDIN=1 same test-closed-stdin "$P" test outcomes --filter main.passes --exact
# a test child's stdin is a read-only /dev/null: reading ends at once, writing fails
pkg stdinfd bin ""
cat >"$OUT/pkg/stdinfd/src/main.stv" <<'EOF'
import std.debug;
import std.io;

fn main() -> i32 {
    return 0;
}

test fn stdin_reads_eof() {
    debug.assert(io.read_all(0).unwrap().len() == 0, "stdin is empty");
}

test fn stdin_write_fails() {
    let x: [u8; 2] = [120, 10];
    debug.assert(io.write_all(0, &x).is_err(), "fd 0 is not writable");
}
EOF
same test-stdin-fd "$P" test stdinfd
if ! grep -q '^ok        test main.stdin_write_fails$' "$OUT/cmp/test-stdin-fd/out0"; then
  echo "stage1-run-test-gate: test-stdin-fd: stage0 did not pass stdin_write_fails"
  fail=1
fi
# a name longer than the kernel's memfd label limit
long="$(printf 'a%.0s' $(seq 250))"
printf 'import std.io;\n\nfn main() -> i32 {\n    io.print("long\\n");\n    return 0;\n}\n' >"$P/$long.stv"
same run-long-name "$P" run "$long.stv"
CLOSED_STDIN=1 same run-closed-stdin "$P" run "$long.stv"
# fd 1 and / or 2 closed in the parent: a child that shares stdio gets a writable /dev/null for
# each (exit 10, plus 1 / 2 when a write to fd 1 / 2 fails)
cat >"$P/wcheck.stv" <<'EOF'
import std.io;

fn main() -> i32 {
    let mut code: i32 = 10;
    let x: [u8; 2] = [120, 10];
    if io.write_all(1, &x).is_err() { code = code + 1; }
    if io.write_all(2, &x).is_err() { code = code + 2; }
    return code;
}
EOF
CLOSED_OUT="1>&-" same run-closed-stdout "$P" run wcheck.stv
CLOSED_OUT="2>&-" same run-closed-stderr "$P" run wcheck.stv
CLOSED_OUT="1>&- 2>&-" same run-closed-both "$P" run wcheck.stv

R="$ROOT/tests/conformance/run"
for name in bounds_ok arena atomic_ops assign_target_roots bounds_empty arena_full; do
  same "run-$name" "$R" run "$name.stv"
  same "run-$name-release" "$R" run "$name.stv" --release
done
same run-args "$R" run bounds_ok.stv one "two words" -- --three

# A directory of conformance tests: the runner's own fixtures (without their AArch64 targets,
# for which stage1 builds no code: its `needs codegen` verdict where stage0 has E1001) and tests
# of every malformed form, failing outcome, and the time limit.
C="$OUT/corpus"
cp -R "$ROOT/tests/conformance/_selftest" "$C"
sed -i '/TARGET aarch64/d' "$C/run_directives.stv" "$C/run_target.stv"
cat >"$C/malformed_forms.stv" <<'EOF'
//~ CHECK-ONLY
//~ CHECK-ONLY
//~ TARGET x86_64-linux
//~ TARGET x86_64-linux-v2
//~ EXIT 256
//~ STDERR-CONTAINS "bad \q"
//~ STDOUT /abs/path
//~ NOLOC E0201
//~^ PARSE-ONLY
//~ INTERP-REPORT Bad
//~ ARGS
//~ error E0201
//~ERROR E0201
fn main() -> i32 {
    return 0; //~ ERROR E9999
}
EOF
cat >"$C/malformed_mix.stv" <<'EOF'
//~ PARSE-ONLY
//~ CHECK-ONLY
//~ STDOUT out.txt
//~ INTERP-REPORT use-after-free
fn main() -> i32 {
    return 0; //~ ERROR E0201
}
EOF
mkdir -p "$C/malformed_pkg/src"
printf 'name = "malformed_pkg"\nkind = "bin"\nversion = "0.1.0"\n' >"$C/malformed_pkg/stave.toml"
printf '//~ STDOUT out.txt\nfn main() -> i32 {\n    return 0;\n}\n' >"$C/malformed_pkg/src/main.stv"
printf 'x\n' >"$C/malformed_pkg/expected.stdout"
printf ' two \n' >"$C/malformed_pkg/expected.exit"
cat >"$C/run_fail.stv" <<'EOF'
//~ STDOUT run_fail.stdout
//~ STDERR-CONTAINS "never \"said\"\t"
//~ STDERR-CONTAINS "said"
//~ EXIT 0
import std.io;

fn main() -> i32 {
    io.print("help\n");
    io.eprint("said\n");
    return 2;
}
EOF
printf 'hello\n' >"$C/run_fail.stdout"
cat >"$C/run_all.stv" <<'EOF'
//~ STDOUT run_all.stdout
//~ STDERR-CONTAINS "to \"stderr\"\t"
//~ STDERR-CONTAINS "stderr"
//~ EXIT 3
//~ TARGET x86_64-linux
//~ TARGET x86_64-linux-v3
//~ ARGS --release --compiler auto
//~ RESOURCE-LIMIT
//~ INTERP-REPORT use-after-free
import std.io;

fn main() -> i32 {
    io.print("hello\n");
    io.eprint("to \"stderr\"\t\n");
    return 3;
}
EOF
printf 'hello\n' >"$C/run_all.stdout"
cat >"$C/run_spin.stv" <<'EOF'
//~ EXIT 0
fn main() -> i32 {
    let mut n: u64 = 0;
    loop { n = n +% 1; }
}
EOF
cat >"$C/check_a64.stv" <<'EOF'
//~ CHECK-ONLY
//~ TARGET aarch64-linux
fn main() -> i32 {
    let a: i32 = 1;
    let b: i64 = 2;
    let c = a + b; //~ ERROR E0201
    return 0;
}
EOF
cat >"$C/build_fail.stv" <<'EOF'
fn main() -> i32 {
    let a: i32 = 1;
    let b: i64 = 2;
    let c = a + b;
    return 0;
}
EOF
mkdir -p "$C/.hidden" "$C/_skipped"
printf 'fn main() -> i32 {\n    return x;\n}\n' >"$C/.hidden/bad.stv"
cp "$C/.hidden/bad.stv" "$C/_skipped/bad.stv"
cp "$C/.hidden/bad.stv" "$C/.bad.stv"
cp "$C/.hidden/bad.stv" "$C/_bad.stv"
same conf-corpus "$C" test . --timeout 2
same conf-corpus-filter "$C" test . --timeout 2 --filter pkg_
same conf-corpus-exact "$C" test . --filter run_golden.stv --exact
same conf-corpus-target "$C" test . --timeout 2 --target x86_64-linux-v3
same conf-corpus-input "$C" test . --filter neg_ --input 0
# `./`: stage0 runs a bare file name's binary in an empty working directory, which fails
same conf-corpus-file "$C" test ./run_fail.stv
same conf-corpus-pkg "$C" test pkg_run
for t in driver langmd std syntax; do
  same "conf-$t" "$ROOT" test "tests/conformance/$t"
done

if [ "$fail" != 0 ]; then
  echo "stage1-run-test-gate: FAILED" >&2
  exit 1
fi
echo "stage1-run-test-gate: ok ($n comparisons)"
