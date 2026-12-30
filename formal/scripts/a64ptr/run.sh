#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
formal=$(cd "$here/../.." && pwd)
out=${1:?folder}

mkdir -p "$out"
cd "$formal"
for o in ${LEVELS:-1 2}; do
  clang-19 --target=aarch64-linux-gnu -O"$o" -g -fno-vectorize -fno-slp-vectorize -c "$here/ptr.c" -o "$out/ptr$o.o"
  LEAN_PATH="$formal/.lake/build/lib/lean" timeout "${LIMIT:-600}" python3 -B A64Stave/chain.py "$out/ptr$o.o" ${NAMES:---all} --sigs "$here/ptr.json" --only-safety --out "$out/o$o" --threads "${THREADS:-4}" --lean-limit "${LEAN:-120}" > "$out/o$o.tsv" 2> "$out/o$o.err" || echo "O$o stopped with $?"
  python3 -B "$here/look.py" "$out/o$o" "$o"
done
