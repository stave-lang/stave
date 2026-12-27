#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
formal=$(cd "$here/../.." && pwd)
work=${A64FP_WORK:-$formal/.lake/a64fp}
n=${1:-20000}
seed=${2:-1}
parts=${3:-"add sub mul div nmul unary cmp madd fromint toint move words"}
jobs=${A64FP_JOBS:-4}
mkdir -p "$work"
cc -O2 -Wall -o "$work/cpu" "$here/cpu.c"
echo "$parts" | tr ' ' '\n' | xargs -P "$jobs" -I{} sh -c \
  '"$1/cpu" "$2" "$3" "$4" | "$5" 3 > "$1/$2.out" || true' sh "$work" {} "$n" "$seed" "$formal/.lake/build/bin/a64fp"
bad=0
for p in $parts; do
  sed "s/^/$p: /" "$work/$p.out"
  grep -q '^total [1-9][0-9]* different 0$' "$work/$p.out" || bad=1
done
exit $bad
