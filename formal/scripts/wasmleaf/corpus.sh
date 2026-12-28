#!/bin/sh
set -u
stave="${STAVE:?set STAVE to the compiler}"
out="${1:?usage: STAVE=<compiler> corpus.sh <folder> [jobs]}"
jobs="${2:-4}"
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../../.." && pwd)"
mkdir -p "$out/log"
list="$out/list"
{
  for d in "$root"/bench/cards/*/; do n=$(basename "$d"); echo "card-$n $d/card.stv"; done
  for p in "$here"/probes/*.stv; do echo "probe-$(basename "$p" .stv) $p"; done
  [ -n "${NO_COMPILER:-}" ] || echo "compiler $root/compiler"
} > "$list"
export stave out
xargs -P "$jobs" -L 1 sh -c '
  n=$1; p=$2
  if [ -s "$out/$n.wasm" ] && [ -s "$out/$n.opt.txt" ]; then exit 0; fi
  d="$out/dump-$n"; mkdir -p "$d"
  if timeout "${LIMIT:-600}" "$stave" build "$p" --release --target wasm32 --names --dump=opt --dump-dir "$d" -o "$out/$n.wasm.part" > "$out/log/$n.log" 2>&1
  then mv "$d/opt.txt" "$out/$n.opt.txt" && mv "$out/$n.wasm.part" "$out/$n.wasm"; rmdir "$d"
  else echo "corpus.sh: $n does not build"; tail -4 "$out/log/$n.log"; fi
' _ < "$list"
want=$(grep -c . "$list")
have=$(ls "$out" | grep -c '\.wasm$')
echo "corpus.sh: $have of $want programs in $out"
[ "$have" -eq "$want" ]
