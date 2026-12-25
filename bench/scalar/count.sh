#!/bin/sh
here=$(cd "$(dirname "$0")" && pwd)
out=${OUT:-$here/../../target/scalar}
for f in ${KERNELS:-"$here"/*.stv}; do
  k=$(basename "$f" .stv)
  python3 "$here/count.py" "$out/steps" "$out/$k" x
  python3 "$here/count.py" "$out/steps" "$out/$k.nv" x | head -n 3
done
