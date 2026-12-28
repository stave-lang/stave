#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
P=PtxThreads/probes
BIN="$PWD/.lake/build/bin/ptxthreads"
[ -x "$BIN" ] || { echo "ptxthreads: build it first: lake build ptxthreads" >&2; exit 2; }
MODE="${1:-model}"
bad=0
n=0
model() { timeout 120 "$BIN" "$P/$1.ptx" "$2" "$3" "$4" "$5" || true; }
want() {
  text="$1"; shift
  got="$(model "$@")"
  n=$((n + 1))
  case "$got" in
    *"$text"*) echo "ok   $1 $2 $3 $4: $text" ;;
    *) echo "BAD  $1 $2 $3 $4: want '$text', got '$got'"; bad=1 ;;
  esac
}
card() {
  got="$(model "$1" "$2" "$3" free "$4" | sed -n 's/.*words //p')"
  hw="$(timeout 20 python3 "$P/card.py" "$P/$1.ptx" "$2" "$3" | sed -n 's/.*words //p')"
  n=$((n + 1))
  if [ -n "$hw" ] && [ "$got" = "$hw" ]; then echo "ok   $1 $2 $3: $hw"
  else echo "BAD  $1 $2 $3: model '$got', card '$hw'"; bad=1; fi
}
case "$MODE" in
  model)
    want "same, 1280 steps, words 0 3 6 9 12 15 378 381" at 2 64 free 400
    want "same, 601 steps, words 0 1 2 3 4 5 98 99" byid 1 100 free 400
    want "words 572662306 572662306" ballot 1 32 free 400
    want "words 2080 2080" reduce 1 64 free 600
    want "words 4656 4656 4656 4656 4656 4656 13872 13872" reduce 2 96 free 600
    want "words 0 5 10 15 20 25 310 315" calls 1 64 free 600
    want "words 0 1 2 3 4 0 30 31" leaves 1 32 free 400
    want "stuck: waits" leaves 1 32 hold 400
    want "stuck: waits" apart 1 32 free 400
    want "stuck: out of steps" endless 1 4 free 200
    want "race of threads 0 and 1 at global" race 1 2 free 400
    want "race of threads 0 and 1 at global" atom 1 2 free 400
    want "race of threads 31 and 0 at shared 0" nobar 1 64 free 600
    want "race of threads 0 and 1 at shared 0" lanes 1 64 free 600
    least=14 ;;
  card)
    card at 2 64 400
    card byid 1 100 400
    card ballot 1 32 400
    card reduce 1 64 600
    card reduce 2 96 600
    card calls 1 64 600
    card leaves 1 32 400
    least=7 ;;
  *) echo "usage: run.sh [model|card]" >&2; exit 2 ;;
esac
[ "$n" -ge "$least" ] || { echo "run.sh: only $n probes" >&2; exit 1; }
exit "$bad"
