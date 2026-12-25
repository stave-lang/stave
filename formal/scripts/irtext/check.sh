#!/bin/sh
set -u
if [ $# -lt 4 ]; then
  echo "usage: check.sh IRTEXT BETOOL CONTRACTS_DIR DIR.." >&2
  exit 2
fi
IRTEXT=$1
BETOOL=$2
CONTRACTS=$3
shift 3
WORK=$(mktemp -d) || exit 2
trap 'rm -r "$WORK"' EXIT
bad=0
count=0
absent=0
fail() {
  echo "$1"
  bad=$((bad + 1))
}
"$IRTEXT" names "$CONTRACTS/ir-text.ebnf" "$CONTRACTS/tables/intrinsics.toml" "$CONTRACTS/../compiler/ir/src/intrinsics.stv" || fail "names differ"
for dir in "$@"; do
  set --
  for phase in lir ir inline clean opt; do
    [ -s "$dir/$phase.txt" ] && set -- "$@" "$dir/$phase.txt"
  done
  [ $# -gt 0 ] || { echo "$dir: no text"; absent=$((absent + 1)); continue; }
  count=$((count + 1))
  "$IRTEXT" check "$@" > "$WORK/out" || fail "$(cat "$WORK/out")"
  "$IRTEXT" places "$@" > "$WORK/out" || fail "$(grep -v ' 0 differ' "$WORK/out")"
  "$IRTEXT" again "$@" > "$WORK/out" || fail "$(cat "$WORK/out")"
  for text in "$@"; do
    "$BETOOL" layout "$text" 2> "$WORK/err" | sed 's/ ; masks.*//; s/ err .*/ err/' > "$WORK/want"
    [ -s "$WORK/want" ] || fail "$text: no layouts from betool: $(head -n 1 "$WORK/err")"
    "$IRTEXT" layouts "$text" > "$WORK/have"
    cmp -s "$WORK/want" "$WORK/have" || fail "$text: layouts differ: $(diff "$WORK/want" "$WORK/have" | sed -n 2,3p)"
  done
done
[ "$count" -gt 0 ] || fail "no program has a text"
echo "$count programs, $absent folders without text, $bad faults"
[ "$bad" -eq 0 ]
