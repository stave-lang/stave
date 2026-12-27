#!/bin/sh
set -eu
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
DIR=$(cd "$(dirname "$0")" && pwd)
BIN=${1:-$ROOT/.lake/build/bin/x64test}
tmp=$(mktemp -d)
trap 'rm -f "$tmp/model" "$tmp/report" "$tmp/unmodeled"; rmdir "$tmp"' EXIT
"$BIN" step-full < "$DIR/step.in" > "$tmp/model"
python3 "$DIR/compare.py" -u "$tmp/unmodeled" "$DIR/step.in" "$DIR/step.out" "$tmp/model" > "$tmp/report" || {
  cat "$tmp/report"
  exit 1
}
diff -u "$DIR/step.unmodeled" "$tmp/unmodeled"
"$BIN" flags < "$DIR/step.in"
tail -n 1 "$tmp/report"
echo "x64-selftest: ok"
