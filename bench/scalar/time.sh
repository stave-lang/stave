#!/bin/sh
here=$(cd "$(dirname "$0")" && pwd)
out=${OUT:-$here/../../target/scalar}
for f in ${KERNELS:-"$here"/*.stv}; do
  k=$(basename "$f" .stv)
  printf '%s ' "$k"
  "$out/alternate" "${ROUNDS:-7}" "$out/$k" "$out/$k.c2" "$out/$k.nv" ${OTHER:+"$OTHER/$k"}
done
