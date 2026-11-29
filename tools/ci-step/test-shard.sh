#!/bin/sh
# cargo's runner for `run.sh test-shard K`: called as `test-shard.sh BINARY [ARGS]` for every test
# binary, it starts the binary only in the shard that owns it (STAVE_TEST_SHARD, 1 to 4). The owner
# is a function of the binary's name alone, defined for every name, so each test runs in exactly
# one shard, and a new or renamed test binary runs without an edit here:
#   listed in test-weights.txt   heaviest first, each to the least loaded shard (lowest number on
#                                a tie)
#   any other name               cksum of the name, modulo 4
# interp_vs_native is two units, `interp_vs_native#long` (the tests in `split`, its longest ones)
# and `interp_vs_native#rest` (every other test of it); each has its own owner.
#   test-shard.sh --plan NAME...   prints `UNIT SHARD` for each name, nothing is run
set -eu
SHARDS=4
weights="$(dirname "$0")/test-weights.txt"

# A bad line fails every shard: a half-read file would give shards different plans.
awk '/^#/ || NF == 0 { next }
  NF != 2 || $2 !~ /^[0-9]+$/ || $2 == 0 || seen[$1]++ { print "test-shard: bad line in test-weights.txt: " $0 > "/dev/stderr"; exit 2 }' \
  "$weights" || exit 2

plan() {
  awk '/^#/ || NF == 0 { next } { print $1, $2 }' "$weights" | LC_ALL=C sort -k2,2nr -k1,1 |
    awk -v n="$SHARDS" 'BEGIN { for (i = 1; i <= n; i++) load[i] = 0 }
      { b = 1; for (i = 2; i <= n; i++) if (load[i] < load[b]) b = i; load[b] += $2; print $1, b }'
}

owner() {
  s=$(plan | awk -v u="$1" '$1 == u { print $2 }')
  if [ -z "$s" ]; then
    s=$(( $(printf '%s' "$1" | cksum | cut -d ' ' -f 1) % SHARDS + 1 ))
  fi
  echo "$s"
}

if [ "${1:-}" = --plan ]; then
  shift
  for u in "$@"; do
    if [ "$u" = interp_vs_native ]; then
      echo "$u#long $(owner "$u#long")"
      echo "$u#rest $(owner "$u#rest")"
    else
      echo "$u $(owner "$u")"
    fi
  done
  exit 0
fi

shard="${STAVE_TEST_SHARD:?}"
case "$shard" in
  1|2|3|4) ;;
  *) echo "test-shard: bad shard $shard" >&2; exit 2 ;;
esac
name="${1##*/}"
# cargo names a test binary NAME-HASH
name="${name%-*}"
if [ "$name" != interp_vs_native ]; then
  own=$(owner "$name")
  if [ "$own" != "$shard" ]; then
    echo "test-shard $shard: $name is shard $own's"
    exit 0
  fi
  exec "$@"
fi
long=$(owner "$name#long")
rest=$(owner "$name#rest")
if [ "$long" != "$shard" ] && [ "$rest" != "$shard" ]; then
  echo "test-shard $shard: $name is shard $long's and $rest's"
  exit 0
fi
if [ "$long" = "$shard" ] && [ "$rest" = "$shard" ]; then
  exec "$@"
fi
# The shard of `long` runs the tests in `split`, the shard of `rest` skips the same exact names. A
# name the binary no longer has fails both shards: the first would otherwise run less than its
# part, or nothing. `--exact` holds for every filter of the binary's command line: a name filter in
# ARGS matches only the test of exactly that name (in the first shard in addition to `split`), and
# `--exact` in ARGS is an error (libtest takes the flag once).
split="native_equals_interpreter_on_x86_64 native_equals_interpreter_on_aarch64"
tests=$("$1" --list --format terse)
set -- "$@" --exact
for t in $split; do
  if ! printf '%s\n' "$tests" | grep -qxF "$t: test"; then
    echo "test-shard $shard: $name has no test $t" >&2
    exit 1
  fi
  if [ "$long" = "$shard" ]; then
    set -- "$@" "$t"
  else
    set -- "$@" --skip "$t"
  fi
done
exec "$@"
