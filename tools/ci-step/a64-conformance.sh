#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/a64-conformance"
KNOWN="$ROOT/tools/ci-step/a64-conformance-known.txt"
floor=1600
S1="${STAVE_STAGE1_BIN:?a64-conformance: STAVE_STAGE1_BIN is not set}"

runner=""
where=native
if [ "$(uname -m)" != aarch64 ]; then
  where=qemu
  if command -v qemu-aarch64 >/dev/null 2>&1; then
    runner=qemu-aarch64
    export QEMU_RESERVED_VA=0x4000000000
    ulimit -c 0
    echo 0 >/proc/self/coredump_filter
  else
    case ",${STAVE_REQUIRE_LEGS:-}," in
      *,a64,*)
        echo "a64-conformance: the a64 leg is required (STAVE_REQUIRE_LEGS) and there is no qemu-aarch64" >&2
        exit 1
        ;;
    esac
    echo "a64-conformance: SKIP (no qemu-aarch64 and not an AArch64 host)"
    exit 0
  fi
fi

run_tests() {
  _rt_log=$1
  shift
  rc=0
  env STAVE_STD_DIR="$ROOT" XDG_CACHE_HOME="$ROOT/target/stave-cache" timeout 1800 "$S1" test "$@" >"$_rt_log" 2>&1 </dev/null || rc=$?
  counts=$(grep '^conformance: ' "$_rt_log" | tail -n 1 || true)
}

failures() {
  awk '/^[^ ]/ && $1 !~ /^(ok|conformance:?)$/ && !($1 == "not" && $2 == "run") { print $2 }' "$1" | LC_ALL=C sort
}

seen_all() {
  _sa_n=$(grep -c . "$1" || :)
  _sa_want=$(printf '%s\n' "$counts" | sed -n -E 's/.* passed, ([0-9]+) failed, ([0-9]+) malformed,.*/\1 + \2/p')
  [ -n "$_sa_want" ] && [ "$_sa_n" = "$(($_sa_want))" ] && { [ "$rc" = 0 ] || [ "$_sa_n" != 0 ]; }
}

mkdir -p "$OUT/forms"
printf 'fn main() {}\n' >"$OUT/forms/passes.stv"
printf 'fn main() {\n    let a: i32 = 1u8;\n}\n' >"$OUT/forms/fails.stv"
printf '//~ TARGET nosuch\nfn main() {}\n' >"$OUT/forms/target.stv"
printf '//~ EXITT 0\nfn main() {}\n' >"$OUT/forms/word.stv"
run_tests "$OUT/forms.log" "$OUT/forms" --target aarch64-linux
failures "$OUT/forms.log" >"$OUT/forms.failed"
if [ "$rc" != 1 ] || ! seen_all "$OUT/forms.failed" || [ "$(tr '\n' ' ' <"$OUT/forms.failed")" != "fails.stv target.stv word.stv " ]; then
  cat "$OUT/forms.log"
  echo "a64-conformance: a failed or malformed case of a report is not seen (exit $rc)" >&2
  exit 1
fi

starts=$where
if [ "$where" = qemu ]; then
  env STAVE_STD_DIR="$ROOT" XDG_CACHE_HOME="$ROOT/target/stave-cache" "$S1" build --target aarch64-linux "$OUT/forms/passes.stv" -o "$OUT/forms/passes" >"$OUT/forms/build.log" 2>&1 || {
    cat "$OUT/forms/build.log"
    exit 1
  }
  "$OUT/forms/passes" >/dev/null 2>&1 || starts=qemu-only
fi

fail=0
for mode in debug release; do
  flag=""
  [ "$mode" != release ] || flag=--release
  log="$OUT/$mode.log"
  run_tests "$log" tests/conformance --target aarch64-linux --timeout 300 ${runner:+--runner "$runner"} $flag
  if [ "$rc" -gt 1 ] || [ -z "$counts" ]; then
    tail -n 30 "$log"
    echo "a64-conformance: $mode: stave test exit $rc without a complete report"
    exit 1
  fi
  failures "$log" >"$OUT/$mode.failed"
  if ! seen_all "$OUT/$mode.failed"; then
    echo "a64-conformance: $mode: exit $rc and $(grep -c . "$OUT/$mode.failed" || :) failures listed do not fit: $counts"
    fail=1
  fi
  awk -v m="$mode" -v w="$where" -v s="$starts" '!/^#/ && NF >= 3 && ($1 == "any" || $1 == m) && ($2 == "any" || $2 == w || $2 == s) { print $3 }' "$KNOWN" |
    LC_ALL=C sort >"$OUT/$mode.known"
  new=$(LC_ALL=C comm -23 "$OUT/$mode.failed" "$OUT/$mode.known")
  gone=$(LC_ALL=C comm -13 "$OUT/$mode.failed" "$OUT/$mode.known")
  for n in $new; do
    awk -v n="$n" '/^[^ ]/ { p = $1 != "ok" && $1 != "not" && $2 == n } p' "$log" | head -n 12
    echo "a64-conformance: $mode: $n fails"
    fail=1
  done
  for n in $gone; do
    echo "a64-conformance: $mode: $n does not fail: remove it from tools/ci-step/a64-conformance-known.txt"
    fail=1
  done
  passed=$(printf '%s\n' "$counts" | sed -n 's/.*; \([0-9][0-9]*\) passed,.*/\1/p')
  refused=$(grep -c '^not run .*: needs codegen' "$log" || :)
  if [ "$refused" != 0 ]; then
    grep -A 2 '^not run .*: needs codegen' "$log" | head -n 30
    echo "a64-conformance: $mode: codegen refuses $refused cases"
    fail=1
  fi
  if [ "${passed:-0}" -lt "$floor" ]; then
    echo "a64-conformance: $mode: ${passed:-0} passed, the floor is $floor"
    fail=1
  fi
  echo "a64-conformance: $mode ($starts): $counts"
done
if [ "$fail" != 0 ]; then
  echo "a64-conformance: FAILED" >&2
  exit 1
fi
echo "a64-conformance: ok"
