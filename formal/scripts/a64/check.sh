#!/bin/sh
set -eu
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
DIR=$(cd "$(dirname "$0")" && pwd)
BIN=${1:-$ROOT/.lake/build/bin/a64test}
tmp=$(mktemp -d)
trap 'rm -f "$tmp/rt.out" "$tmp/step.out"; rmdir "$tmp"' EXIT
"$BIN" roundtrip-batch < "$DIR/roundtrip.in" > "$tmp/rt.out"
diff -u "$DIR/roundtrip.out" "$tmp/rt.out"
"$BIN" step-batch < "$DIR/step.in" > "$tmp/step.out"
diff -u "$DIR/step.out" "$tmp/step.out"
echo "a64-selftest: ok ($(wc -l < "$DIR/roundtrip.in" | tr -d ' ') roundtrip, $(wc -l < "$DIR/step.in" | tr -d ' ') step)"
