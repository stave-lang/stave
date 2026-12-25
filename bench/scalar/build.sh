#!/bin/sh
set -u
here=$(cd "$(dirname "$0")" && pwd)
stave=${STAVE:-stave}
cc=${CC:-gcc}
out=${OUT:-$here/../../target/scalar}
mkdir -p "$out"
status=0
$cc -O2 -o "$out/alternate" "$here/alternate.c" && $cc -O2 -o "$out/steps" "$here/steps.c" || exit 1
for f in ${KERNELS:-"$here"/*.stv}; do
  k=$(basename "$f" .stv)
  if ! "$stave" build "$here/$k.stv" --release --names -o "$out/$k" 2>"$out/$k.err"; then
    echo "$k: build failed"
    head -n 8 "$out/$k.err"
    status=1
    continue
  fi
  $cc -O2 -static -o "$out/$k.c2" "$here/$k.c" && $cc -O2 -fno-tree-vectorize -static -o "$out/$k.nv" "$here/$k.c" || exit 1
  a=$("$out/$k" x)
  b=$("$out/$k.c2" x)
  if [ "$a" = "$b" ]; then
    echo "$k ok"
  else
    echo "$k differs: stave [$a] c [$b]"
    status=1
  fi
done
exit $status
