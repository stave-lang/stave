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
#                                              tests/conformance, held to the known differences
#                                              of tools/ci-step/stage1-corpus-known.txt)
#   sh tools/ci-step/stage1-run-test-gate.sh known-of DIR OUT0 EXIT0 OUT1 EXIT1
#                                             (the known-difference lines of one directory's two
#                                             reports, as mode `corpus` makes them)
# Env (mode `gate` only; `known-of` and `corpus` ignore these):
#   STAVE_GOLDEN=off|write|check|measure  check (default) compares against tests/golden/run-test/;
#     off compares against stage0.
#   STAVE_STAGE1_BIN=PATH                 pre-built stage1 binary (skips stage0/stage1 build
#     when STAVE_GOLDEN is non-off).
set -eu
MODE="${1:-gate}"
CALLER="$PWD"

# known_of DIR OUT0 EXIT0 OUT1 EXIT1: the known-difference lines of directory DIR, whose reports
# by stage0 and stage1 are OUT0 and OUT1 with exit statuses EXIT0 and EXIT1: `DIR: <result>` for
# each test whose whole result (its first line and every detail line, joined by ` | `) differs,
# and `DIR: summary: <stage1's conformance line> (exit EXIT1)` when the summary line or the exit
# status differs. Both report tests in name order, so the i-th results are the same test's.
# Status 1: the two reports list a different number of tests.
known_of() {
  # one line per result: its first line, then each detail line without its indent
  blocks='/^conformance( gpu)?: / { next } /^    / { b = b " | " substr($0, 5); next } { if (b != "") print b; b = $0 } END { if (b != "") print b }'
  awk "$blocks" "$2" >"$2.blocks"
  awk "$blocks" "$4" >"$4.blocks"
  awk -v dir="$1" 'NR == FNR { h[FNR] = $0; next } h[FNR] != $0 { print dir ": " $0 }' "$2.blocks" "$4.blocks"
  s0=$(grep '^conformance: ' "$2" || true)
  s1=$(grep '^conformance: ' "$4" || true)
  if [ "$s0" != "$s1" ] || [ "$3" != "$5" ]; then echo "$1: summary: $s1 (exit $5)"; fi
  [ "$(wc -l <"$2.blocks")" = "$(wc -l <"$4.blocks")" ]
}

if [ "$MODE" = known-of ]; then
  shift
  known_of "$@"
  exit
fi

cd "$(dirname "$0")/../.."
ROOT="$PWD"
STAVE_GOLDEN="${STAVE_GOLDEN:-check}"
. "$ROOT/tools/ci-step/golden-lib.sh"
OUT="$ROOT/target/stage1-run-test-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
export STAVE_STD_DIR="$ROOT"

if [ "$MODE" = gate ] && [ "$STAVE_GOLDEN" != off ] && [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  case "$STAVE_STAGE1_BIN" in /*) S1="$STAVE_STAGE1_BIN" ;; *) S1="$CALLER/$STAVE_STAGE1_BIN" ;; esac
  if [ ! -x "$S1" ]; then
    echo "stage1-run-test-gate: STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN" >&2
    exit 2
  fi
  rm -rf "$OUT"
  mkdir -p "$OUT/pkg" "$OUT/cmp"
elif [ "$MODE" = gate ] && [ "$STAVE_GOLDEN" != off ] && [ ! -d "$ROOT/crates/stave-cli" ]; then
  rm -rf "$OUT"
  mkdir -p "$OUT/pkg" "$OUT/cmp"
  S1="$OUT/stage1"
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || {
    cat "$OUT/build.log" >&2
    exit 1
  }
else
  if [ "$PROFILE" = release ]; then
    cargo build -q --locked --release -p stave-cli
  else
    cargo build -q --locked -p stave-cli
  fi

  rm -rf "$OUT"
  mkdir -p "$OUT/pkg" "$OUT/cmp"
  S1="$OUT/stage1"
  timeout 1800 "$S0" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || {
    cat "$OUT/build.log" >&2
    exit 1
  }
fi
if [ "$MODE" = gate ]; then
  golden_measure_setup "$OUT/golden-measure.log"
fi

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
pkg shards bin ""
cat >"$OUT/pkg/shards/src/main.stv" <<'EOF'
import std.debug;

fn main() -> i32 {
    return 0;
}

test fn t0() { debug.assert(true, "t0"); }
test fn t1() { debug.assert(true, "t1"); }
test fn t2() { debug.assert(true, "t2"); }
test fn t3() { debug.assert(true, "t3"); }
test fn t4() { debug.assert(true, "t4"); }
test fn t5() { debug.assert(true, "t5"); }
test fn t6() { debug.assert(true, "t6"); }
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
if [ "$MODE" = gate ] && [ "$STAVE_GOLDEN" != off ]; then
  : >"$OUT/cases.txt"
fi
# pair LABEL DIR ARGS...: stage0 and stage1 run `ARGS` in DIR; d: their outputs, r0 r1: their exit
# statuses. In gate golden modes, only stage1 runs.
pair() {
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
  if [ "$MODE" = gate ] && [ "$STAVE_GOLDEN" != off ]; then
    (cd "$dir" && eval "PATH=/bin:/usr/bin timeout $LIMIT \"\$S1\" \"\$@\" $in >\"\$d/out1\" 2>\"\$d/err1\" ${CLOSED_OUT:-}") || r1=$?
    printf '%s\n' "$r1" >"$d/rc1"
  else
    (cd "$dir" && eval "timeout $LIMIT \"\$S0\" \"\$@\" $in >\"\$d/out0\" 2>\"\$d/err0raw\" ${CLOSED_OUT:-}") || r0=$?
    (cd "$dir" && eval "PATH=/bin:/usr/bin timeout $LIMIT \"\$S1\" \"\$@\" $in >\"\$d/out1\" 2>\"\$d/err1\" ${CLOSED_OUT:-}") || r1=$?
    # stage0 alone prints the compiler selection, stack, and emulation lines; its prefix is `stave:`
    grep -v -E "^(compiled on |stack: |emulated: )" "$d/err0raw" | sed "s/^stave: /stage1: /" >"$d/err0" || true
  fi
  n=$((n + 1))
}

# same LABEL DIR ARGS...: stage0 and stage1 give the same stdout and exit status for `ARGS`, run
# in DIR (or records/checks/measures stage1 against run-test goldens in non-off gate modes).
same() {
  pair "$@"
  shift 2
  if [ "$MODE" = gate ] && [ "$STAVE_GOLDEN" != off ]; then
    printf '%s %s\n' "$label" "$r1" >>"$OUT/cases.txt"
    golden_text run-test "cases/$label.rc" "$d/rc1" || fail=1
    golden_norm <"$d/out1" >"$d/out1.norm"
    golden_norm <"$d/err1" >"$d/err1.norm"
    golden_text run-test "cases/$label.out" "$d/out1.norm" || fail=1
    golden_text run-test "cases/$label.err" "$d/err1.norm" || fail=1
  elif [ "$r0" != "$r1" ] || ! cmp -s "$d/out0" "$d/out1" || ! cmp -s "$d/err0" "$d/err1"; then
    echo "stage1-run-test-gate: DIFF $label: $* (exit stage0=$r0 stage1=$r1)"
    diff "$d/out0" "$d/out1" | head -n 20 || true
    diff "$d/err0" "$d/err1" | head -n 10 || true
    fail=1
  fi
}

if [ "$MODE" = corpus ]; then
  # Every directory of the conformance corpus (`_selftest` too, as a suite root of its own), by
  # test: each line `known_of` gives must be in KNOWN, and every line of KNOWN must still be given.
  # KNOWN only shrinks: STAVE_BLESS=1 rewrites it, never past its `cap`, which it must have.
  KNOWN="$ROOT/tools/ci-step/stage1-corpus-known.txt"
  cap=$(sed -n 's/^cap //p' "$KNOWN")
  case "$cap" in
    '' | *[!0-9]*)
      echo "stage1-corpus-diff: $KNOWN has no \`cap N\` line" >&2
      exit 1
      ;;
  esac
  LIMIT=1800
  : >"$OUT/known.now"
  for t in "$ROOT"/tests/conformance/*/; do
    b="$(basename "$t")"
    start=$(date +%s)
    pair "corpus-$b" "$ROOT" test "tests/conformance/$b"
    if ! known_of "$b" "$d/out0" "$r0" "$d/out1" "$r1" >>"$OUT/known.now"; then
      echo "stage1-corpus-diff: $b: stage0 and stage1 report different tests (exit $r0, $r1)"
      fail=1
    fi
    echo "stage1-corpus-diff: $b ($(($(date +%s) - start)) s): $(tail -n 1 "$d/out1")"
  done
  grep -v -e '^#' -e '^cap ' "$KNOWN" >"$OUT/known.old" || true
  now=$(wc -l <"$OUT/known.now")
  if [ -n "${STAVE_BLESS:-}" ]; then
    if [ "$fail" != 0 ] || [ "$now" -gt "$cap" ]; then
      echo "stage1-corpus-diff: not blessed: $now known lines, cap $cap, or the reports list different tests" >&2
      exit 1
    fi
    { sed -n '/^#/p' "$KNOWN"; echo "cap $now"; cat "$OUT/known.now"; } >"$OUT/known.blessed"
    mv "$OUT/known.blessed" "$KNOWN"
    echo "stage1-corpus-diff: blessed ($now known lines)"
    exit 0
  fi
  sort "$OUT/known.now" >"$OUT/known.now.s"
  sort "$OUT/known.old" >"$OUT/known.old.s"
  if [ "$(wc -l <"$OUT/known.old")" -gt "$cap" ]; then
    echo "stage1-corpus-diff: $KNOWN lists more than its cap ($cap)"
    fail=1
  fi
  comm -23 "$OUT/known.now.s" "$OUT/known.old.s" >"$OUT/known.new"
  comm -13 "$OUT/known.now.s" "$OUT/known.old.s" >"$OUT/known.gone"
  sed 's/^/stage1-corpus-diff: new difference: /' "$OUT/known.new"
  sed 's/^/stage1-corpus-diff: no longer differs (STAVE_BLESS=1 drops it): /' "$OUT/known.gone"
  if [ -s "$OUT/known.new" ] || [ -s "$OUT/known.gone" ]; then
    if [ "$fail" = 0 ] && [ "$now" -le "$cap" ]; then
      { sed -n '/^#/p' "$KNOWN"; echo "cap $now"; cat "$OUT/known.now"; } >"$OUT/known.blessed"
      golden_bless "${KNOWN#"$ROOT"/}" "$OUT/known.blessed"
    fi
    fail=1
  fi
  if [ "$fail" != 0 ]; then
    echo "stage1-corpus-diff: FAILED" >&2
    exit 1
  fi
  echo "stage1-corpus-diff: ok ($n directories, $now known lines)"
  exit 0
fi

for t in prims/seq obj x64; do
  same "test-$(echo "$t" | tr / _)" "$ROOT" test "compiler/$t"
done
P="$OUT/pkg"
# One test process: with more, a test that times out beside another runs again alone and prints
# its two times on stderr, which depends on the CPU count.
same test-outcomes "$P" test outcomes --timeout 2 -j 1
same test-outcomes-release "$P" test outcomes --timeout 2 --release -j 1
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
# `--shard K/N` runs the selected test fns at selection indexes i with i mod N = K - 1 and counts
# those; the package's conformance case runs in every shard; the shards together run every test
# fn once. Shards of a corpus directory are a usage error.
same test-shard-1-of-3 "$P" test shards --shard 1/3 -j 1
same test-shard-2-of-3 "$P" test shards --shard 2/3 -j 1
same test-shard-3-of-3 "$P" test shards --shard 3/3 -j 1
same test-shard-1-of-1 "$P" test shards --shard 1/1 -j 1
same test-shard-corpus "$ROOT" test tests/conformance/driver --shard 1/2
same test-shard-zero "$P" test shards --shard 0/3
same test-shard-past "$P" test shards --shard 4/3
same test-shard-input "$P" test shards --shard 1/2 --input 0
for k in 1 2 3; do
  for f in "$OUT/cmp/test-shard-$k-of-3/out1" "$OUT/cmp/test-shard-1-of-1/out1"; do
    if [ "$(grep -c '^ok        shards$' "$f")" != 1 ] || [ "$(grep -c '^conformance: ' "$f")" != 1 ]; then
      echo "stage1-run-test-gate: test-shard-$k-of-3: the conformance case did not run once in $f"
      fail=1
    fi
  done
done
cat "$OUT"/cmp/test-shard-[123]-of-3/out1 | grep '^ok        test main\.' | sort >"$OUT/shards.union"
grep '^ok        test main\.' "$OUT/cmp/test-shard-1-of-1/out1" | sort >"$OUT/shards.all"
if [ "$(wc -l <"$OUT/shards.all")" != 7 ] || ! cmp -s "$OUT/shards.union" "$OUT/shards.all"; then
  echo "stage1-run-test-gate: the three shards do not run the seven test fns once each"
  fail=1
fi
# shard k holds the lines of the unsharded run at positions i with i mod 3 = k - 1 (counted from 0)
for k in 1 2 3; do
  grep '^ok        test main\.' "$OUT/cmp/test-shard-1-of-1/out1" | awk -v k="$k" 'NR % 3 == k % 3' >"$OUT/shard.want"
  grep '^ok        test main\.' "$OUT/cmp/test-shard-$k-of-3/out1" >"$OUT/shard.have"
  if ! cmp -s "$OUT/shard.want" "$OUT/shard.have"; then
    echo "stage1-run-test-gate: test-shard-$k-of-3: not the selection indexes i with i mod 3 = $((k - 1))"
    fail=1
  fi
done
for want in "1 3" "2 2" "3 2"; do
  k="${want% *}"
  cnt="${want#* }"
  if ! grep -q "^test fns: $cnt passed, 0 failed, 0 not run\$" "$OUT/cmp/test-shard-$k-of-3/out1"; then
    echo "stage1-run-test-gate: test-shard-$k-of-3: its summary does not count $cnt test fns"
    fail=1
  fi
done
# STAVE_TEST_TIMES=1 adds one stderr line per selected test fn, in selection order, and nothing
# else changes; without it there is none
export STAVE_TEST_TIMES=1
pair test-times "$P" test shards -j 1
unset STAVE_TEST_TIMES
pair test-no-times "$P" test shards -j 1
if [ "$(grep -c '^stave: test fns: main\.t[0-6]: [0-9][0-9]* ms$' "$OUT/cmp/test-times/err1")" != 7 ] || [ "$(wc -l <"$OUT/cmp/test-times/err1")" != 7 ]; then
  echo "stage1-run-test-gate: test-times: stderr is not one time line per test fn"
  fail=1
fi
sed -n 's/^stave: test fns: \(main\.t[0-6]\): .*/\1/p' "$OUT/cmp/test-times/err1" >"$OUT/times.order"
grep '^ok        test main\.' "$OUT/cmp/test-no-times/out1" | sed 's/^ok        test //' >"$OUT/times.report"
if ! cmp -s "$OUT/times.order" "$OUT/times.report" || ! cmp -s "$OUT/cmp/test-times/out1" "$OUT/cmp/test-no-times/out1"; then
  echo "stage1-run-test-gate: test-times: the lines are not in the report's order, or stdout changed"
  fail=1
fi
if [ -s "$OUT/cmp/test-no-times/err1" ]; then
  echo "stage1-run-test-gate: test-no-times: stderr is not empty"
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
if [ "$STAVE_GOLDEN" = off ]; then
  if ! grep -q '^ok        test main.stdin_write_fails$' "$OUT/cmp/test-stdin-fd/out0"; then
    echo "stage1-run-test-gate: test-stdin-fd: stage0 did not pass stdin_write_fails"
    fail=1
  fi
elif ! grep -q '^ok        test main.stdin_write_fails$' "$OUT/cmp/test-stdin-fd/out1"; then
  echo "stage1-run-test-gate: test-stdin-fd: stage1 did not pass stdin_write_fails"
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
same run-target-a64 "$R" run bounds_ok.stv --target aarch64-linux
same run-target-a64-json "$R" run bounds_ok.stv --target aarch64-linux --diagnostics json
same run-target-sve "$R" run bounds_ok.stv --target aarch64-linux+sve
same run-target-sve-json "$R" run bounds_ok.stv --target aarch64-linux+sve --diagnostics json
# A target this CPU cannot run is E1001 (exit 1) before anything is built, on stderr in both
# forms. `x86_64-linux-v4` needs AVX-512; STAVE_CPU takes it from the CPU's features, so the
# target is unrunnable on every host.
export STAVE_CPU=-avx512f
pair run-target-v4 "$R" run bounds_ok.stv --target x86_64-linux-v4
rc_human="$r1"
pair run-target-v4-json "$R" run bounds_ok.stv --target x86_64-linux-v4 --diagnostics json
unset STAVE_CPU
if [ "$r1" != 1 ] || [ -s "$OUT/cmp/run-target-v4-json/out1" ] || ! grep -q '^{"kind":"diagnostic","code":"E1001","severity":"error","message":"target `x86_64-linux-v4` cannot run on this host' "$OUT/cmp/run-target-v4-json/err1"; then
  echo "stage1-run-test-gate: run-target-v4-json: not E1001 on stderr with exit 1"
  fail=1
fi
if [ "$rc_human" != 1 ] || [ -s "$OUT/cmp/run-target-v4/out1" ] || ! grep -q '^error\[E1001\]: target `x86_64-linux-v4` cannot run on this host; nothing was built$' "$OUT/cmp/run-target-v4/err1"; then
  echo "stage1-run-test-gate: run-target-v4: not E1001 on stderr with exit 1"
  fail=1
fi
# `build -o OUT` writes mode 0755 whatever the umask (replacing an existing file, too), and
# leaves no temporary file beside it
mkdir -p "$OUT/umask"
for m in 077 0; do
  rm -f "$OUT/umask/out"
  (umask "$m"; cd "$OUT/umask" && PATH=/bin:/usr/bin timeout "$LIMIT" "$S1" build "$R/bounds_ok.stv" -o out >/dev/null 2>&1) || {
    echo "stage1-run-test-gate: build under umask $m failed"
    fail=1
  }
  if [ "$(stat -c %a "$OUT/umask/out")" != 755 ] || [ "$(ls "$OUT/umask")" != out ]; then
    echo "stage1-run-test-gate: build -o under umask $m: mode $(stat -c %a "$OUT/umask/out"), files: $(ls "$OUT/umask" | tr '\n' ' ')"
    fail=1
  fi
done
if [ -f "$OUT/umask/out" ]; then
  chmod 600 "$OUT/umask/out"
  (umask 077; cd "$OUT/umask" && PATH=/bin:/usr/bin timeout "$LIMIT" "$S1" build "$R/bounds_ok.stv" -o out >/dev/null 2>&1) || fail=1
  if [ "$(stat -c %a "$OUT/umask/out")" != 755 ] || [ "$(ls "$OUT/umask")" != out ]; then
    echo "stage1-run-test-gate: build -o over a file of mode 600 left mode $(stat -c %a "$OUT/umask/out"), files: $(ls "$OUT/umask" | tr '\n' ' ')"
    fail=1
  fi
else
  echo "stage1-run-test-gate: build -o under umask 0 wrote no file"
  fail=1
fi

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
# a library root defaults to `check` when it has no run expectations (and passes)
mkdir -p "$C/lib_root/src"
printf 'name = "lib_root"\nkind = "lib"\nversion = "0.1.0"\n' >"$C/lib_root/stave.toml"
printf 'pub fn f() -> i32 {\n    return 1;\n}\n' >"$C/lib_root/src/lib.stv"
# symbolic links below the root are no tests
mkdir -p "$C/links"
cp "$C/pos_plain.stv" "$C/links/real.stv"
ln -s real.stv "$C/links/link.stv"
ln -s links "$C/links_dir"
ln -s missing.stv "$C/links/dangling.stv"
same conf-corpus "$C" test . --timeout 2
same conf-corpus-filter "$C" test . --timeout 2 --filter pkg_
same conf-corpus-exact "$C" test . --filter run_golden.stv --exact
same conf-corpus-target "$C" test . --timeout 2 --target x86_64-linux-v3
same conf-corpus-input "$C" test . --filter neg_ --input 0
# `./`: stage0 runs a bare file name's binary in an empty working directory, which fails
same conf-corpus-file "$C" test ./run_fail.stv
same conf-corpus-pkg "$C" test pkg_run
# Only directories stage1 runs exactly as stage0 does, every test included: a directory with a
# declared gap (`not run ...: needs <stage>`) is held by the known list of mode `corpus` instead.
for t in driver dumps langmd std; do
  same "conf-$t" "$ROOT" test "tests/conformance/$t"
done
if [ "$STAVE_GOLDEN" != off ]; then
  golden_text run-test cases.txt "$OUT/cases.txt" || fail=1
fi
golden_measure_summary "${GOLDEN_MEASURE_LOG:-}" run-test || fail=1

if [ "$fail" != 0 ]; then
  echo "stage1-run-test-gate: FAILED" >&2
  exit 1
fi
echo "stage1-run-test-gate: ok ($n comparisons)"
