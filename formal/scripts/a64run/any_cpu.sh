#!/bin/sh
set -eu
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
DIR=$ROOT/scripts/a64run
LEAN=${LEAN:-lean}
[ "$(uname -m)" = aarch64 ] || { echo "any_cpu: needs an ARM64 machine" >&2; exit 2; }
tmp=$(mktemp -d)
trap 'rm -f "$tmp/cpu" "$tmp/words" "$tmp/out" "$tmp/bad"; rmdir "$tmp"' EXIT
export LEAN_PATH="$ROOT/.lake/build/lib/lean"
cc -O1 -Wall -Werror -o "$tmp/cpu" "$DIR/any_cpu.c"
"$LEAN" --run "$DIR/AnyCpu.lean" words "${1:-60000}" > "$tmp/words"
"$tmp/cpu" < "$tmp/words" > "$tmp/out"
"$LEAN" --run "$DIR/AnyCpu.lean" check "$tmp/out"
"$LEAN" --run "$DIR/AnyCpu.lean" plant "$tmp/out" > "$tmp/bad"
planted=$(diff "$tmp/out" "$tmp/bad" | grep -c '^>' || true)
found=$("$LEAN" --run "$DIR/AnyCpu.lean" check "$tmp/bad" | sed -n 's/^words .* bad //p' || true)
[ "$planted" -gt 0 ] && [ "$found" = "$planted" ] || { echo "any_cpu: $planted wrong results planted, $found found" >&2; exit 1; }
echo "any_cpu: ok, $planted planted wrong results found"
"$LEAN" --run "$DIR/AnyCpu.lean" exact "${2:-20000}" > "$tmp/words"
"$tmp/cpu" values < "$tmp/words" > "$tmp/out"
"$LEAN" --run "$DIR/AnyCpu.lean" compare "$tmp/out"
"$LEAN" --run "$DIR/AnyCpu.lean" bend "$tmp/out" > "$tmp/bad"
planted=$(diff "$tmp/out" "$tmp/bad" | grep -c '^>' || true)
found=$("$LEAN" --run "$DIR/AnyCpu.lean" compare "$tmp/bad" | sed -n 's/^results .* bad //p' || true)
[ "$planted" -gt 0 ] && [ "$found" = "$planted" ] || { echo "any_cpu: $planted wrong lanes planted, $found found" >&2; exit 1; }
echo "any_cpu: ok, $planted planted wrong lanes found"
