#!/bin/sh
# PTX validation gate: checks PTX goldens under tests/ptx/ with `ptxas -O0 -arch=sm_86`, and
# when `betool ptx` is present compares (or with STAVE_BLESS=1 updates) `.ir` -> `.ptx` goldens.
# Exits 0 cleanly when tests/ptx/ has no PTX or IR inputs yet.
#   tools/ci-step/run.sh ptx-gate
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/ptx-gate"
PTX_DIR="$ROOT/tests/ptx"
PTX_TIMEOUT="${STAVE_PTX_TIMEOUT:-60}"
PATH="$PATH:/usr/local/cuda/bin"
export PATH

if [ ! -d "$PTX_DIR" ]; then
  echo "ptx-gate: ok (0 files; tests/ptx absent)"
  exit 0
fi

mkdir -p "$OUT"
find "$PTX_DIR" -type f -name '*.ir' | LC_ALL=C sort > "$OUT/ir.txt"
find "$PTX_DIR" -type f -name '*.ptx' | LC_ALL=C sort > "$OUT/ptx.txt"

has_ir=0
if [ -s "$OUT/ir.txt" ] && [ -f "$ROOT/compiler/betool/src/cmd_ptx.stv" ]; then
  has_ir=1
fi

if [ "$has_ir" = 0 ] && [ ! -s "$OUT/ptx.txt" ]; then
  echo "ptx-gate: ok (0 files)"
  exit 0
fi

if ! command -v ptxas >/dev/null 2>&1; then
  echo "ptx-gate: ptxas not found in PATH or /usr/local/cuda/bin" >&2
  exit 1
fi

fail=0
checked=0

if [ "$has_ir" = 1 ]; then
  BETOOL_BIN="${BETOOL:-$OUT/betool}"
  export STAVE_STD_DIR="$ROOT"
  if [ -z "${BETOOL:-}" ]; then
    if [ -n "${STAVE_STAGE1_BIN:-}" ]; then
      case "$STAVE_STAGE1_BIN" in /*) S1="$STAVE_STAGE1_BIN" ;; *) S1="$CALLER/$STAVE_STAGE1_BIN" ;; esac
      if [ ! -x "$S1" ]; then
        echo "ptx-gate: STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN" >&2
        exit 2
      fi
    elif [ ! -d "$ROOT/crates/stave-cli" ]; then
      S1="$OUT/stave"
      seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
      PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$S1" > "$OUT/stave.log" 2>&1 || {
        cat "$OUT/stave.log" >&2
        exit 1
      }
    else
      PROFILE="${STAVE_GATE_PROFILE:-debug}"
      S1="$ROOT/target/$PROFILE/stave"
      if [ "$PROFILE" = release ]; then
        cargo build -q --locked --release -p stave-cli
      else
        cargo build -q --locked -p stave-cli
      fi
    fi
    timeout 1800 "$S1" build "$ROOT/compiler/betool" -o "$BETOOL_BIN" > "$OUT/betool.log" 2>&1 || {
      cat "$OUT/betool.log" >&2
      exit 1
    }
  fi
  BETOOL="$BETOOL_BIN"
  while IFS= read -r ir; do
    [ -n "$ir" ] || continue
    rel="${ir#"$PTX_DIR"/}"
    dir="$(dirname "$ir")"
    if [ "$(basename "$ir")" = "input.ir" ] && [ -f "$dir/output.ptx" ]; then
      golden="$dir/output.ptx"
    elif [ "$(basename "$ir")" = "input.ir" ] && [ ! -f "${ir%.ir}.ptx" ] && [ -n "${STAVE_BLESS:-}" ]; then
      golden="$dir/output.ptx"
    else
      golden="${ir%.ir}.ptx"
    fi
    gen="$OUT/gen/$rel.ptx"
    mkdir -p "$(dirname "$gen")"
    if ! timeout "$PTX_TIMEOUT" "$BETOOL" ptx "$ir" > "$gen" 2> "$gen.log"; then
      echo "ptx-gate: betool ptx failed on $rel:" >&2
      cat "$gen.log" >&2
      fail=1
      continue
    fi
    if [ -n "${STAVE_BLESS:-}" ]; then
      cp "$gen" "$golden"
    elif [ ! -f "$golden" ]; then
      echo "ptx-gate: missing golden $golden (run with STAVE_BLESS=1 to create)" >&2
      fail=1
    elif ! cmp -s "$golden" "$gen"; then
      echo "ptx-gate: DIFF $rel:" >&2
      diff -u "$golden" "$gen" | head -n 40 >&2 || true
      fail=1
    fi
  done < "$OUT/ir.txt"
  find "$PTX_DIR" -type f -name '*.ptx' | LC_ALL=C sort > "$OUT/ptx.txt"
fi

while IFS= read -r ptx; do
  [ -n "$ptx" ] || continue
  rel="${ptx#"$PTX_DIR"/}"
  log="$OUT/ptxas/$rel.log"
  mkdir -p "$(dirname "$log")"
  if ! timeout "$PTX_TIMEOUT" ptxas -O0 -arch=sm_86 "$ptx" -o /dev/null > "$log" 2>&1; then
    echo "ptx-gate: ptxas failed on $rel:" >&2
    cat "$log" >&2
    fail=1
  fi
  checked=$((checked + 1))
done < "$OUT/ptx.txt"

if [ "$fail" != 0 ]; then
  echo "ptx-gate: FAILED ($checked files checked)" >&2
  exit 1
fi
echo "ptx-gate: ok ($checked files)"
