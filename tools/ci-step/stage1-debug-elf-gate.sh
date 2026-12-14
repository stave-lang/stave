#!/bin/sh
# Debug ELF equality, stage1 against stage0. The rule: for every program of tests/conformance with
# run expectations, `stage1 build` writes the same bytes as `stave build` (the debug build, on each
# `x86_64-linux*` target the program names), except the programs of tools/ci-step/stage1-debug-elf-known.txt.
# Until stage0's outputs are frozen as goldens this is the only check that stage1's code generation
# is stage0's; `--release` ELFs are not compared (stage1 optimizes more than stage0 does).
#
# Builds stage0 (the debug build `test` leaves, or STAVE_GATE_PROFILE=release) and stage1 with it
# (STAVE_STAGE1_BIN=PATH or STAGE1=PATH: that stage1 binary instead). The programs are those of the optimizer gate: a
# single-file program outside every package with a `//~ STDOUT`, `EXIT`, or `STDERR-CONTAINS`
# line, a package with `expected.stdout`, `expected.exit`, or such a line in its root module;
# not the runner's `_selftest` fixtures, programs with `CHECK-ONLY`, `PARSE-ONLY`,
# `RESOURCE-LIMIT`, or `ARGS` lines, nor a `TARGET` other than `x86_64-linux`, `-v2`, `-v3`,
# `-v4` (stage1 builds x86-64 only). Both compilers build each program under STAVE_ELF_GATE_LIMIT
# seconds (default 300), STAVE_ELF_GATE_JOBS programs at a time (default 6); nothing is run.
#
# One verdict per program: `equal`, `differs` (both build, the bytes differ), `stage1 refuses`
# (exit 2 and a line starting `stage1:`), `stage1 exit N`, `stage0 exit N` (stage0 itself does not
# build it). Every verdict but `equal` must be listed in the known file as `NAME: VERDICT` (NAME:
# the path below tests/conformance, `@TARGET` added when the program names one); the gate fails
# on one not listed, on a listed one that is gone or has another verdict, on a list longer than
# its `cap N` line, and on fewer than PROGRAMS_MIN programs. The list only shrinks: STAVE_BLESS=1
# rewrites it (never past its cap). Prints the verdict counts, the skips by reason, and a line
# `stage1-debug-elf-gate: ok (...)`.
#   tools/ci-step/run.sh stage1-debug-elf-gate
# Internal: stage1-debug-elf-gate.sh --one N SRC TARGET builds one program (run in parallel by xargs).
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
SELF="$ROOT/tools/ci-step/stage1-debug-elf-gate.sh"
OUT="$ROOT/target/stage1-debug-elf-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
S1_BIN="${STAVE_STAGE1_BIN:-${STAGE1:-}}"
if [ -n "$S1_BIN" ]; then
  case "$S1_BIN" in /*) S1="$S1_BIN" ;; *) S1="$CALLER/$S1_BIN" ;; esac
  if [ ! -x "$S1" ]; then
    echo "stage1-debug-elf-gate: STAVE_STAGE1_BIN is not executable: $S1" >&2
    exit 2
  fi
  export STAVE_STAGE1_BIN="$S1"
else
  S1="$OUT/stage1"
fi
LIMIT="${STAVE_ELF_GATE_LIMIT:-300}"
JOBS="${STAVE_ELF_GATE_JOBS:-6}"
KNOWN="$ROOT/tools/ci-step/stage1-debug-elf-known.txt"
CONF="$ROOT/tests/conformance"
PROGRAMS_MIN=300
export STAVE_STD_DIR="$ROOT"

if [ "${1:-}" = "--one" ]; then
  n="$2"
  src="$3"
  target="$4"
  d="$OUT/w/$n"
  mkdir -p "$d"
  rm -f "$d"/*
  name="${src#"$CONF"/}"
  tflag=""
  if [ "$target" != "-" ]; then
    name="$name@$target"
    tflag="--target $target"
  fi
  r0=0
  r1=0
  # shellcheck disable=SC2086
  timeout "$LIMIT" "$S0" build $tflag "$src" -o "$d/exe0" >"$d/s0.out" 2>"$d/s0.err" </dev/null || r0=$?
  # shellcheck disable=SC2086
  timeout "$LIMIT" "$S1" build $tflag "$src" -o "$d/exe1" >"$d/s1.out" 2>"$d/s1.err" </dev/null || r1=$?
  if [ "$r0" != 0 ]; then
    verdict="stage0 exit $r0"
  elif [ "$r1" = 0 ]; then
    if cmp -s "$d/exe0" "$d/exe1"; then verdict=equal; else verdict=differs; fi
  elif [ "$r1" = 2 ] && grep -q '^stave: ' "$d/s1.err"; then
    verdict="stage1 refuses"
  else
    verdict="stage1 exit $r1"
  fi
  if [ "$verdict" = equal ]; then rm -f "$d"/*; fi
  printf '%s\t%s\n' "$name" "$verdict"
  exit 0
fi

cap=$(sed -n 's/^cap //p' "$KNOWN")
case "$cap" in
  '' | *[!0-9]*)
    echo "stage1-debug-elf-gate: $KNOWN has no \`cap N\` line" >&2
    exit 1
    ;;
esac

if [ "$PROFILE" = release ]; then cargo build -q --locked --release -p stave-cli; else cargo build -q --locked -p stave-cli; fi
rm -rf "$OUT/w"
mkdir -p "$OUT/w"
if [ -z "$S1_BIN" ]; then
  timeout 1800 "$S0" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || {
    cat "$OUT/build.log" >&2
    exit 1
  }
fi

find "$CONF" -name stave.toml | sed 's|/stave.toml$||' | LC_ALL=C sort >"$OUT/pkgs.txt"
: >"$OUT/skips.txt"
: >"$OUT/list.txt"
# todo SRC ANNOTATED_FILE: one program per target it names, or a skip with its reason.
todo() {
  case "$1" in "$CONF"/_selftest/*) echo "runner self-test" >>"$OUT/skips.txt"; return 0 ;; esac
  case "$1" in "$CONF"/gpu/run/*|"$CONF"/gpu/run-nodev/*) echo "GPU host run test" >>"$OUT/skips.txt"; return 0 ;; esac
  if grep -q '^//~ \(CHECK-ONLY\|PARSE-ONLY\|RESOURCE-LIMIT\)' "$2"; then
    echo "check-only, parse-only, or resource-limit" >>"$OUT/skips.txt"
    return 0
  fi
  if grep -q '^//~ ARGS' "$2"; then
    echo "build flags" >>"$OUT/skips.txt"
    return 0
  fi
  tgs=$(sed -n 's|^//~ TARGET ||p' "$2")
  [ -n "$tgs" ] || tgs="-"
  for tg in $tgs; do
    case "$tg" in
      - | x86_64-linux | x86_64-linux-v2 | x86_64-linux-v3 | x86_64-linux-v4) echo "$1 $tg" >>"$OUT/list.txt" ;;
      aarch64-linux*) echo "target $tg (stage1 builds x86-64 only)" >>"$OUT/skips.txt" ;;
      *) echo "target $tg" >>"$OUT/skips.txt" ;;
    esac
  done
  return 0
}
find "$CONF" -name '*.stv' | LC_ALL=C sort | while read -r f; do
  # a file of a package is that package's, not a program of its own
  if awk -v f="$f" 'index(f, $0 "/") == 1 { found = 1 } END { exit !found }' "$OUT/pkgs.txt"; then continue; fi
  if grep -q '^//~ \(STDOUT\|EXIT\|STDERR-CONTAINS\) ' "$f"; then todo "$f" "$f"; fi
done
while read -r p; do
  m="$p/src/main.stv"
  [ -f "$m" ] || m="$p/main.stv"
  [ -f "$m" ] || m="$p/src/lib.stv"
  if [ -f "$p/expected.stdout" ] || [ -f "$p/expected.exit" ] || { [ -f "$m" ] && grep -q '^//~ \(STDOUT\|EXIT\|STDERR-CONTAINS\) ' "$m"; }; then
    if [ -f "$m" ]; then todo "$p" "$m"; else echo "no root module" >>"$OUT/skips.txt"; fi
  fi
done <"$OUT/pkgs.txt"
listed=$(wc -l <"$OUT/list.txt" | tr -d ' ')
awk '{ print NR, $0 }' "$OUT/list.txt" >"$OUT/list.n"
xargs -r -P "$JOBS" -L 1 sh "$SELF" --one <"$OUT/list.n" | LC_ALL=C sort >"$OUT/results.tsv"

fail=0
total=$(wc -l <"$OUT/results.tsv" | tr -d ' ')
if [ "$total" != "$listed" ]; then
  echo "stage1-debug-elf-gate: $listed programs listed, $total verdicts: a build worker died"
  fail=1
fi
if [ "$total" -lt "$PROGRAMS_MIN" ]; then
  echo "stage1-debug-elf-gate: $total programs, at least $PROGRAMS_MIN expected: discovery is broken"
  fail=1
fi
equal=$(awk -F'\t' '$2 == "equal"' "$OUT/results.tsv" | wc -l | tr -d ' ')
echo "stage1-debug-elf-gate: $total programs, $equal equal"
awk -F'\t' '$2 != "equal" { v = $2; sub(/ exit [0-9]+$/, " exit", v); n[v]++ } END { for (v in n) printf "  %d %s\n", n[v], v }' "$OUT/results.tsv" | LC_ALL=C sort
LC_ALL=C sort "$OUT/skips.txt" | uniq -c | sed 's/^ *\([0-9]*\) /  skipped \1: /'

awk -F'\t' '$2 != "equal" { print $1 ": " $2 }' "$OUT/results.tsv" | LC_ALL=C sort >"$OUT/known.now"
now=$(wc -l <"$OUT/known.now" | tr -d ' ')
if [ -n "${STAVE_BLESS:-}" ]; then
  if [ "$fail" != 0 ]; then
    echo "stage1-debug-elf-gate: not blessed: discovery or build workers failed" >&2
    exit 1
  fi
  if [ "$now" -gt "$cap" ]; then
    echo "stage1-debug-elf-gate: not blessed: $now programs differ, cap $cap" >&2
    exit 1
  fi
  { sed -n '/^#/p' "$KNOWN"; echo "cap $now"; cat "$OUT/known.now"; } >"$OUT/known.blessed"
  mv "$OUT/known.blessed" "$KNOWN"
  echo "stage1-debug-elf-gate: blessed ($now known)"
  exit 0
fi
grep -v -e '^#' -e '^cap ' -e '^[[:space:]]*$' "$KNOWN" | LC_ALL=C sort >"$OUT/known.old" || true
if [ "$(wc -l <"$OUT/known.old" | tr -d ' ')" -gt "$cap" ]; then
  echo "stage1-debug-elf-gate: $KNOWN lists more than its cap ($cap)"
  fail=1
fi
LC_ALL=C comm -23 "$OUT/known.now" "$OUT/known.old" >"$OUT/known.new"
LC_ALL=C comm -13 "$OUT/known.now" "$OUT/known.old" >"$OUT/known.gone"
sed 's/^/stage1-debug-elf-gate: not listed: /' "$OUT/known.new"
sed 's/^/stage1-debug-elf-gate: listed, but equal or another verdict now (STAVE_BLESS=1 drops it): /' "$OUT/known.gone"
if [ -s "$OUT/known.new" ] || [ -s "$OUT/known.gone" ]; then fail=1; fi
if [ "$fail" != 0 ]; then
  echo "stage1-debug-elf-gate: FAILED" >&2
  exit 1
fi
echo "stage1-debug-elf-gate: ok ($total programs, $now known, cap $cap)"
