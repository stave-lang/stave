#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
ROOT="$PWD"

STAVE_BIN="${STAVE_STAGE1_BIN:-}"
if [ -n "$STAVE_BIN" ]; then
  if [ ! -x "$STAVE_BIN" ]; then
    echo "randprog: STAVE_STAGE1_BIN is not executable: $STAVE_BIN" >&2
    exit 2
  fi
else
  if [ -x "$ROOT/target/seed/verify/release/B" ]; then
    STAVE_BIN="$ROOT/target/seed/verify/release/B"
  elif command -v stave >/dev/null 2>&1; then
    STAVE_BIN="$(command -v stave)"
  else
    echo "randprog: no stave binary found (set STAVE_STAGE1_BIN)" >&2
    exit 2
  fi
fi

BETOOL_BIN="${STAVE_BETOOL_BIN:-}"
if [ -z "$BETOOL_BIN" ]; then
  if [ -x "$ROOT/target/seed/verify/release/betool" ]; then
    BETOOL_BIN="$ROOT/target/seed/verify/release/betool"
  elif [ -x "$ROOT/target/stage1-tools/betool" ]; then
    BETOOL_BIN="$ROOT/target/stage1-tools/betool"
  elif command -v betool >/dev/null 2>&1; then
    BETOOL_BIN="$(command -v betool)"
  fi
fi

NODE_BIN="${STAVE_NODE:-}"
if [ -z "$NODE_BIN" ]; then
  if command -v node >/dev/null 2>&1; then
    NODE_BIN="$(command -v node)"
  elif [ -x /usr/bin/node ]; then
    NODE_BIN=/usr/bin/node
  fi
fi

SDE_BIN="${STAVE_SDE:-}"
if [ -z "$SDE_BIN" ]; then
  if [ -n "${HOME:-}" ] && [ -x "$HOME/sde/sde64" ]; then
    SDE_BIN="$HOME/sde/sde64"
  elif command -v sde64 >/dev/null 2>&1; then
    SDE_BIN="$(command -v sde64)"
  fi
fi

QEMU_BIN="${STAVE_QEMU_A64:-}"
if [ -z "$QEMU_BIN" ]; then
  if command -v qemu-aarch64 >/dev/null 2>&1; then
    QEMU_BIN="$(command -v qemu-aarch64)"
  fi
fi

LEGS="${STAVE_RANDPROG_LEGS:-}"
if [ -z "$LEGS" ]; then
  LEGS="x64-release,x64-v3"
  if [ -n "$SDE_BIN" ] && [ -x "$SDE_BIN" ]; then
    LEGS="$LEGS,x64-v4"
  else
    echo "randprog: skipping x64-v4 (sde64 not found)" >&2
  fi
  if [ -n "$NODE_BIN" ] && [ -x "$NODE_BIN" ]; then
    LEGS="$LEGS,wasm32-debug,wasm32-release,wasm32+simd128-debug,wasm32+simd128-release"
  else
    echo "randprog: skipping wasm32 legs (node not found)" >&2
  fi
  if [ -n "$QEMU_BIN" ] && [ -x "$QEMU_BIN" ]; then
    LEGS="$LEGS,a64-debug,a64-release"
  else
    case ",${STAVE_REQUIRE_LEGS:-}," in
      *,a64,*)
        echo "randprog: the a64 leg is required (STAVE_REQUIRE_LEGS) and there is no qemu-aarch64" >&2
        exit 1
        ;;
    esac
    echo "randprog: skipping a64 legs (qemu-aarch64 not found)" >&2
  fi
fi

SEED="${STAVE_RANDPROG_SEED:-100001}"
COUNT="${STAVE_RANDPROG_COUNT:-200}"
BATCH="${STAVE_RANDPROG_BATCH:-50}"
TRAP_COUNT="${STAVE_RANDPROG_TRAP_COUNT:-20}"
JOBS="${STAVE_RANDPROG_JOBS:-4}"

export STAVE_STD_DIR="${STAVE_STD_DIR:-$ROOT}"

set -- python3 "$ROOT/tests/random/randprog.py" \
  --stave "$STAVE_BIN" \
  --seed "$SEED" \
  --count "$COUNT" \
  --batch "$BATCH" \
  --kind all \
  --legs "$LEGS" \
  --jobs "$JOBS" \
  --shrink
if [ -n "$BETOOL_BIN" ]; then
  set -- "$@" --betool "$BETOOL_BIN"
fi
if [ -n "$NODE_BIN" ]; then
  set -- "$@" --node "$NODE_BIN"
fi
if [ -n "$SDE_BIN" ]; then
  set -- "$@" --sde "$SDE_BIN"
fi
if [ -n "$QEMU_BIN" ]; then
  set -- "$@" --qemu "$QEMU_BIN"
fi

rc=0
echo "randprog: legs=$LEGS seed=$SEED count=$COUNT batch=$BATCH jobs=$JOBS"
r=0
"$@" || r=$?
if [ "$r" != 0 ]; then
  rc="$r"
fi

if [ "$TRAP_COUNT" -gt 0 ]; then
  trap_seed=$((SEED + 50000))
  set -- python3 "$ROOT/tests/random/randprog.py" \
    --stave "$STAVE_BIN" \
    --seed "$trap_seed" \
    --count "$TRAP_COUNT" \
    --batch 1 \
    --kind traps \
    --legs "$LEGS" \
    --jobs "$JOBS" \
    --shrink
  if [ -n "$BETOOL_BIN" ]; then
    set -- "$@" --betool "$BETOOL_BIN"
  fi
  if [ -n "$NODE_BIN" ]; then
    set -- "$@" --node "$NODE_BIN"
  fi
  if [ -n "$SDE_BIN" ]; then
    set -- "$@" --sde "$SDE_BIN"
  fi
  if [ -n "$QEMU_BIN" ]; then
    set -- "$@" --qemu "$QEMU_BIN"
  fi
  echo "randprog: traps legs=$LEGS seed=$trap_seed count=$TRAP_COUNT jobs=$JOBS"
  r=0
  "$@" || r=$?
  if [ "$r" != 0 ] && [ "$rc" = 0 ]; then
    rc="$r"
  fi
fi

exit "$rc"
