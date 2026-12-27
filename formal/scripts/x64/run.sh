#!/bin/sh
set -eu
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
DIR=$(cd "$(dirname "$0")" && pwd)
SEED=${1:-1}
SCALE=${2:-100}
ONLY=${3:-all}
BIN=${X64TEST:-$ROOT/.lake/build/bin/x64test}
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/cpu" "$tmp/step.in" "$tmp/step.out" "$tmp/step.unmodeled" "$tmp/model"; rmdir "$tmp"' EXIT
cc -O2 -Wall -Wextra -o "$tmp/cpu" "$DIR/cpu.c"
if [ -n "${X64_ELF:-}" ]; then
  timeout 300 python3 "$DIR/elf.py" "$X64_ELF" "$SEED" "${X64_ELF_CASES:-100000}" > "$tmp/step.in"
else
  python3 "$DIR/gen.py" "$SEED" "$SCALE" "$ONLY" > "$tmp/step.in"
fi
timeout 60 "$tmp/cpu" < "$tmp/step.in" > "$tmp/step.out"
timeout 300 "$BIN" step < "$tmp/step.in" > "$tmp/model"
python3 "$DIR/compare.py" -u "$tmp/step.unmodeled" "$tmp/step.in" "$tmp/step.out" "$tmp/model"
if [ -n "${X64_RECORD:-}" ]; then
  cp "$tmp/step.in" "$tmp/step.out" "$tmp/step.unmodeled" "$X64_RECORD/"
fi
