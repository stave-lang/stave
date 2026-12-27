#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
formal=$(cd "$here/../.." && pwd)
work=${A64FP_WORK:-$formal/.lake/a64fp}
bin=$formal/.lake/build/bin/a64fp
mkdir -p "$work"
cc -O2 -Wall -o "$work/cpu" "$here/cpu.c"
bad=0
one() {
  "$work/cpu" "$2" 2000 7 | "$bin" 0 "$1" > "$work/plant.out" || true
  line=$(tail -1 "$work/plant.out")
  case "$line" in
  "total "*" different 0") echo "missed $1 in $2: $line"; bad=1 ;;
  "total "*) echo "found $1 in $2: $line" ;;
  *) echo "no answer for $1 in $2"; bad=1 ;;
  esac
}
one mode add
one mode div
one mode fromint
one fz mul
one fz cmp
one fz16 add
one dn add
one swap add
one swap madd
one after mul
one after madd
one idc toint
exit $bad
