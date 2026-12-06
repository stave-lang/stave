#!/bin/sh
# Self-host bootstrap and parity gate for stage1 (contracts/cli-stage1.md):
#
# For both `debug` and `--release`:
# 1. Build `stage1_0` with stage0 (`$S0 build [$flag] stage1 -o stage1_0`, `timeout 1800`).
# 2. Build `stage1_1` with `stage1_0` (`PATH="/bin:/usr/bin" timeout 1800`).
# 3. Build `stage1_2` with `stage1_1` (`PATH="/bin:/usr/bin" timeout 1800`).
# 4. Require `cmp -s stage1_1 stage1_2` byte identity.
#
# Then spot-check `stage1_1` (under `PATH="/bin:/usr/bin" timeout 300`):
# - `fmt --check` and `check` on `stage1/prims/seq` (plus `build` lib refusal exit 2, and `test`
#   if implemented);
# - `build` on `neg_e0108_no_main.stv` -> exit 1 (`E0108`) vs `check` -> exit 0;
# - end-to-end debug and `--release` builds, execution (`stdout` + exit code), and dump parity
#   (`mir,flow,borrow,lir,ir,diags` byte-equal to stage0, and `--release` `1/opt.txt` byte-equal
#   to `stage1 ir opt 0/ir.txt`) across representative conformance runs.
#
#   tools/ci-step/run.sh stage1-selfhost-gate
set -eu
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/stage1-selfhost-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
export STAVE_STD_DIR="$ROOT"

if [ "$PROFILE" = release ]; then
  cargo build -q --locked --release -p stave-cli
else
  cargo build -q --locked -p stave-cli
fi

rm -rf "$OUT"
mkdir -p "$OUT/debug" "$OUT/release" "$OUT/spot"

run_s1_t() {
  secs="$1"
  bin="$2"
  shift 2
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout "$secs" "$bin" "$@"
}

run_s1() {
  run_s1_t 300 "$@"
}

for mode in debug release; do
  flag=""
  if [ "$mode" = release ]; then
    flag="--release"
  fi
  d="$OUT/$mode"
  echo "stage1-selfhost-gate: [$mode] stage0 -> stage1_0"
  timeout 1800 "$S0" build $flag "$ROOT/stage1" -o "$d/stage1_0" >"$d/b0.log" 2>&1 || {
    cat "$d/b0.log" >&2
    exit 1
  }
  echo "stage1-selfhost-gate: [$mode] stage1_0 -> stage1_1"
  run_s1_t 1800 "$d/stage1_0" build $flag "$ROOT/stage1" -o "$d/stage1_1" >"$d/b1.log" 2>&1 || {
    cat "$d/b1.log" >&2
    exit 1
  }
  echo "stage1-selfhost-gate: [$mode] stage1_1 -> stage1_2"
  run_s1_t 1800 "$d/stage1_1" build $flag "$ROOT/stage1" -o "$d/stage1_2" >"$d/b2.log" 2>&1 || {
    cat "$d/b2.log" >&2
    exit 1
  }
  if ! cmp -s "$d/stage1_1" "$d/stage1_2"; then
    echo "FAIL [$mode]: stage1_1 != stage1_2" >&2
    cmp -l "$d/stage1_1" "$d/stage1_2" | head -n 5 >&2 || true
    exit 1
  fi
  if cmp -s "$d/stage1_0" "$d/stage1_1"; then
    echo "stage1-selfhost-gate: [$mode] fixed point ok (and stage1_0 == stage1_1)"
  else
    echo "stage1-selfhost-gate: [$mode] fixed point ok (stage1_1 == stage1_2)"
  fi
done

S1_DBG="$OUT/debug/stage1_1"
S1_REL="$OUT/release/stage1_1"

# Spot-check fmt, check, and lib refusal on `stage1/prims/seq`.
run_s1 "$S1_DBG" fmt --check "$ROOT/stage1/prims/seq"
run_s1 "$S1_DBG" check "$ROOT/stage1/prims/seq"
lib_rc=0
run_s1 "$S1_DBG" build "$ROOT/stage1/prims/seq" -o "$OUT/spot/seq_lib" >"$OUT/spot/seq_lib.err" 2>&1 || lib_rc=$?
if [ "$lib_rc" != 2 ]; then
  echo "FAIL: stage1_1 build lib exited $lib_rc, expected 2" >&2
  cat "$OUT/spot/seq_lib.err" >&2
  exit 1
fi
if run_s1 "$S1_DBG" test --help >/dev/null 2>&1; then
  run_s1 "$S1_DBG" test "$ROOT/stage1/prims/seq"
fi

# Spot-check E0108 precedence vs check.
e0108_src="$ROOT/tests/conformance/driver/neg_e0108_no_main.stv"
nm_b=0
run_s1 "$S1_DBG" build "$e0108_src" -o "$OUT/spot/nm_exe" >"$OUT/spot/nm.err" 2>&1 || nm_b=$?
if [ "$nm_b" != 1 ] || ! grep -q 'E0108' "$OUT/spot/nm.err"; then
  echo "FAIL: neg_e0108_no_main build exited $nm_b (expected 1 with E0108)" >&2
  cat "$OUT/spot/nm.err" >&2
  exit 1
fi
run_s1 "$S1_DBG" check "$e0108_src"

# Compare compiled executable output and `--dump=mir,flow,borrow,lir,ir,opt,diags` against stage0.
for name in bounds_ok arena atomic_ops assign_target_roots bounds_empty; do
  src="$ROOT/tests/conformance/run/$name.stv"
  for mode in debug release; do
    flag=""
    dumps="mir,flow,borrow,lir,ir,diags"
    s1="$S1_DBG"
    if [ "$mode" = release ]; then
      flag="--release"
      dumps="mir,flow,borrow,lir,ir,opt,diags"
      s1="$S1_REL"
    fi
    sd="$OUT/spot/$name-$mode"
    mkdir -p "$sd/0" "$sd/1"
    s0_rc=0
    s1_rc=0
    timeout 300 "$S0" build $flag "$src" -o "$sd/exe0" --dump="$dumps" --dump-dir "$sd/0" >"$sd/s0.err" 2>&1 || s0_rc=$?
    run_s1 "$s1" build $flag "$src" -o "$sd/exe1" --dump="$dumps" --dump-dir "$sd/1" >"$sd/s1.err" 2>&1 || s1_rc=$?
    if [ "$s0_rc" != "$s1_rc" ]; then
      echo "FAIL [$mode] $name build exit stage0=$s0_rc stage1=$s1_rc" >&2
      cat "$sd/s0.err" "$sd/s1.err" >&2
      exit 1
    fi
    for f in mir flow borrow lir ir diags; do
      if [ -f "$sd/0/$f.txt" ] && ! cmp -s "$sd/0/$f.txt" "$sd/1/$f.txt"; then
        echo "DIFF [$mode] $name $f.txt" >&2
        exit 1
      fi
    done
    if [ "$mode" = release ] && [ -f "$sd/0/opt.txt" ]; then
      if [ ! -f "$sd/0/ir.txt" ] || [ ! -f "$sd/1/opt.txt" ]; then
        echo "FAIL [release] $name missing ir/opt dump" >&2
        exit 1
      fi
      run_s1 "$S1_REL" ir opt "$sd/0/ir.txt" >"$sd/s1.opt.txt" 2>"$sd/s1.opt.err" || {
        cat "$sd/s1.opt.err" >&2
        exit 1
      }
      if ! cmp -s "$sd/s1.opt.txt" "$sd/1/opt.txt"; then
        echo "DIFF [release] $name opt.txt" >&2
        exit 1
      fi
    fi
    if [ "$s0_rc" = 0 ]; then
      r0=0
      r1=0
      (cd "$ROOT/tests/conformance/run" && timeout 300 "$sd/exe0" </dev/null >"$sd/run0.out" 2>"$sd/run0.err") || r0=$?
      (cd "$ROOT/tests/conformance/run" && timeout 300 "$sd/exe1" </dev/null >"$sd/run1.out" 2>"$sd/run1.err") || r1=$?
      if [ "$r0" != "$r1" ]; then
        echo "DIFF [$mode] $name run exit stage0=$r0 stage1=$r1" >&2
        exit 1
      fi
      if ! cmp -s "$sd/run0.out" "$sd/run1.out"; then
        echo "DIFF [$mode] $name run stdout" >&2
        exit 1
      fi
    fi
  done
done

echo "stage1-selfhost-gate: ok"
