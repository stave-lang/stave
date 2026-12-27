#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/trap-gate"
S1="${STAVE_STAGE1_BIN:?trap-gate: STAVE_STAGE1_BIN is not set}"
command -v python3 >/dev/null 2>&1 || { echo "trap-gate: python3 is required" >&2; exit 1; }
case "$(uname -m)" in aarch64) other=qemu-x86_64 ;; *) other=qemu-aarch64 ;; esac
runner=$(command -v "$other" || :)
jobs="${STAVE_JOBS:-$(nproc)}"
[ "$jobs" -le 6 ] || jobs=6
ulimit -c 0
rm -rf "$OUT"
mkdir -p "$OUT"
exec python3 -I "$ROOT/tools/ci-step/trap-gate.py" --root "$ROOT" --stave "$S1" --out "$OUT" \
  --known "$ROOT/tools/ci-step/trap-gate-known.txt" --jobs "$jobs" --runner "$runner" --floor 220 "$@"
