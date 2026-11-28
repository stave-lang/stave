#!/bin/sh
# cargo's runner for `run.sh test-shard K`: called as `test-shard.sh BINARY [ARGS]` for every test
# binary, it starts the binary only in its shards (STAVE_TEST_SHARD, 1 to 4), so each test runs in
# exactly one shard, and a new test or a new or renamed test binary runs without an edit here:
#   1  the binaries named below, half of the run time outside interp_vs_native
#   2  every other binary
#   3  the tests of interp_vs_native named in `split`, its longest ones
#   4  every other test of interp_vs_native
set -eu
shard="${STAVE_TEST_SHARD:?}"
case "$shard" in
  1|2|3|4) ;;
  *) echo "test-shard: bad shard $shard" >&2; exit 2 ;;
esac
name="${1##*/}"
# cargo names a test binary NAME-HASH
name="${name%-*}"
case "$name" in
  interp_vs_native) own=3+4 ;;
  borrow_suite|bounds_proofs|ir_roundtrip|stack_bound|stage0_suite) own=1 ;;
  *) own=2 ;;
esac
case "$own" in
  *"$shard"*) ;;
  *) echo "test-shard $shard: $name is shard $own's"; exit 0 ;;
esac
if [ "$own" != 3+4 ]; then
  exec "$@"
fi
# Shard 3 runs the tests in `split`, shard 4 skips the same exact names. A name the binary no
# longer has fails both shards: shard 3 would otherwise run less than its part, or nothing.
# `--exact` holds for every filter of the binary's command line: a name filter in ARGS matches only
# the test of exactly that name (in shard 3 in addition to `split`), and `--exact` in ARGS is an
# error (libtest takes the flag once).
split="native_equals_interpreter_on_x86_64 native_equals_interpreter_on_aarch64"
tests=$("$1" --list --format terse)
set -- "$@" --exact
for t in $split; do
  if ! printf '%s\n' "$tests" | grep -qxF "$t: test"; then
    echo "test-shard $shard: $name has no test $t" >&2
    exit 1
  fi
  if [ "$shard" = 3 ]; then
    set -- "$@" "$t"
  else
    set -- "$@" --skip "$t"
  fi
done
exec "$@"
