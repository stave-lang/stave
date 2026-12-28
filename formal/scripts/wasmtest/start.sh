#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
steps="${1:?usage: start.sh STEPS FILE...}"
shift
bin=.lake/build/bin/wasmtest
[ -x "$bin" ] || { echo "start.sh: build wasmtest first" >&2; exit 2; }
dir=$(mktemp -d)
trap 'rm -r "$dir"' EXIT
one='f=$3; n=$(basename "$f" .wasm)
timeout 300 "$0" start "$1" "$f" > "$2/$n.model" 2>&1 || echo "$f failed" > "$2/$n.model"
timeout 60 node scripts/wasmtest/start.mjs "$f" > "$2/$n.node" 2>&1 || echo "$f failed" > "$2/$n.node"
a=$(head -1 "$2/$n.model" | cut -d" " -f2-4)
b=$(head -1 "$2/$n.node" | cut -d" " -f2-4)
case "$a" in more*) r=long ;; "$b") r=same ;; *) r=different ;; esac
echo "$r $n: model $a, node $b"'
printf '%s\n' "$@" | xargs -P 4 -I{} sh -c "$one" "$bin" "$steps" "$dir" {} | tee "$dir/all"
echo "$(grep -c '^same' "$dir/all" || true) the same, $(grep -c '^different' "$dir/all" || true) different, $(grep -c '^long' "$dir/all" || true) with more than $steps steps"
grep -q '^same' "$dir/all" && ! grep -q '^different' "$dir/all"
