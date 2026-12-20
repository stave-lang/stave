#!/bin/sh
# Self-host bootstrap and parity gate for stage1 (contracts/cli-stage1.md):
#
# For both `debug` and `--release`:
# 1. Build `stage1_0` with stage0 (`$S0 build [$flag] stage1 -o stage1_0`, `timeout 1800`).
# 2. Build `stage1_1` with `stage1_0` (`PATH="/bin:/usr/bin" timeout 1800`).
# 3. Build `stage1_2` with `stage1_1` (`PATH="/bin:/usr/bin" timeout 1800`).
# 4. Require `cmp -s stage1_1 stage1_2` byte identity.
# Steps 2-4 of `--release` are skipped when STAVE_STAGE1_BIN is the B that `seed verify release`
# proved a fixed point of this tree (`B.verified` beside it): stage1_1 is then a copy of it.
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
# Env:
#   STAVE_GOLDEN=off|write|check|measure  check (default) checks stage1 outputs against
#     tests/golden/selfhost/ without running stage0; off compares against stage0; write|measure
#     record/measure stage1's outputs under tests/golden/selfhost/ without running stage0. The
#     spot dump hashes (dumps.sha) go to the manifest dir (golden-lib.sh) in every non-off mode.
#   STAVE_STAGE1_BIN=PATH                 pre-built stage1 binary used as stage1_0 (skips stage0
#     build when STAVE_GOLDEN is non-off).
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
STAVE_GOLDEN="${STAVE_GOLDEN:-check}"
. "$ROOT/tools/ci-step/golden-lib.sh"
OUT="$ROOT/target/stage1-selfhost-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
export STAVE_STD_DIR="$ROOT"

mkdir -p "$ROOT/target"
PREBUILT=""
if [ "$STAVE_GOLDEN" != off ] && [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  case "$STAVE_STAGE1_BIN" in
    /*) _s1_bin="$STAVE_STAGE1_BIN" ;;
    *) _s1_bin="$CALLER/$STAVE_STAGE1_BIN" ;;
  esac
  if [ ! -x "$_s1_bin" ]; then
    echo "stage1-selfhost-gate: STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN" >&2
    exit 2
  fi
  PREBUILT="$ROOT/target/.stage1-selfhost-prebuilt.$$"
  cp "$_s1_bin" "$PREBUILT"
  chmod 0755 "$PREBUILT"
elif [ "$STAVE_GOLDEN" != off ] && [ ! -d "$ROOT/crates/stave-cli" ]; then
  _s1_bin=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PREBUILT="$ROOT/target/.stage1-selfhost-prebuilt.$$"
  cp "$_s1_bin" "$PREBUILT"
  chmod 0755 "$PREBUILT"
else
  if [ "$PROFILE" = release ]; then
    cargo build -q --locked --release -p stave-cli
  else
    cargo build -q --locked -p stave-cli
  fi
fi

# `seed verify release` leaves `B.verified` (key and sha256 of B) beside B: B of this tree's key
# was built from itself to the same bytes, so the release self-build below would only repeat it.
VERIFIED_B=0
if [ -n "${_s1_bin:-}" ] && [ -f "$_s1_bin.verified" ]; then
  read -r _vkey _vsha <"$_s1_bin.verified" || true
  if [ "${_vkey:-}" = "$(sh "$ROOT/tools/ci-step/stage1-key.sh")" ] && [ "${_vsha:-}" = "$(sha256sum "$_s1_bin" | cut -d' ' -f1)" ]; then
    VERIFIED_B=1
  fi
fi

rm -rf "$OUT"
mkdir -p "$OUT/debug" "$OUT/release" "$OUT/spot"
if [ -n "$PREBUILT" ]; then
  mv "$PREBUILT" "$OUT/stage1_0"
  PREBUILT="$OUT/stage1_0"
fi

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
  if [ -n "$PREBUILT" ]; then
    s1_0="$PREBUILT"
    echo "stage1-selfhost-gate: [$mode] stage1_0 = ${STAVE_STAGE1_BIN:+STAVE_STAGE1_BIN}${STAVE_STAGE1_BIN:-seed}"
  else
    s1_0="$d/stage1_0"
    echo "stage1-selfhost-gate: [$mode] stage0 -> stage1_0"
    timeout 1800 "$S0" build $flag "$ROOT/compiler" -o "$s1_0" >"$d/b0.log" 2>&1 || {
      cat "$d/b0.log" >&2
      exit 1
    }
  fi
  if [ "$mode" = release ] && [ "$VERIFIED_B" = 1 ]; then
    cp "$s1_0" "$d/stage1_1"
    echo "stage1-selfhost-gate: [release] fixed point ok (stage1_0 is the verified B, B == C)"
    continue
  fi
  echo "stage1-selfhost-gate: [$mode] stage1_0 -> stage1_1"
  run_s1_t 1800 "$s1_0" build $flag "$ROOT/compiler" -o "$d/stage1_1" >"$d/b1.log" 2>&1 || {
    cat "$d/b1.log" >&2
    exit 1
  }
  echo "stage1-selfhost-gate: [$mode] stage1_1 -> stage1_2"
  run_s1_t 1800 "$d/stage1_1" build $flag "$ROOT/compiler" -o "$d/stage1_2" >"$d/b2.log" 2>&1 || {
    cat "$d/b2.log" >&2
    exit 1
  }
  if ! cmp -s "$d/stage1_1" "$d/stage1_2"; then
    echo "FAIL [$mode]: stage1_1 != stage1_2" >&2
    cmp -l "$d/stage1_1" "$d/stage1_2" | head -n 5 >&2 || true
    exit 1
  fi
  if cmp -s "$s1_0" "$d/stage1_1"; then
    echo "stage1-selfhost-gate: [$mode] fixed point ok (and stage1_0 == stage1_1)"
  else
    echo "stage1-selfhost-gate: [$mode] fixed point ok (stage1_1 == stage1_2)"
  fi
done

S1_DBG="$OUT/debug/stage1_1"
S1_REL="$OUT/release/stage1_1"

# Spot-check fmt, check, and lib refusal on `stage1/prims/seq`.
run_s1 "$S1_DBG" fmt --check "$ROOT/compiler/prims/seq"
run_s1 "$S1_DBG" check "$ROOT/compiler/prims/seq"
lib_rc=0
run_s1 "$S1_DBG" build "$ROOT/compiler/prims/seq" -o "$OUT/spot/seq_lib" >"$OUT/spot/seq_lib.err" 2>&1 || lib_rc=$?
if [ "$lib_rc" != 2 ]; then
  echo "FAIL: stage1_1 build lib exited $lib_rc, expected 2" >&2
  cat "$OUT/spot/seq_lib.err" >&2
  exit 1
fi
if run_s1 "$S1_DBG" test --help >/dev/null 2>&1; then
  run_s1 "$S1_DBG" test "$ROOT/compiler/prims/seq"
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

# Compare compiled executable output and `--dump=mir,flow,borrow,lir,ir,opt,diags` against stage0
# (or against human expectations + tests/golden/selfhost/ when STAVE_GOLDEN != off, the dumps
# hashed into the manifest dir).
fail=0
if [ "$STAVE_GOLDEN" != off ]; then
  golden_manifest_init "$OUT/spot/dumps.tmp"
fi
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
    s1_rc=0
    run_s1 "$s1" build $flag "$src" -o "$sd/exe1" --dump="$dumps" --dump-dir "$sd/1" >"$sd/s1.err" 2>&1 || s1_rc=$?
    if [ "$STAVE_GOLDEN" = off ]; then
      s0_rc=0
      timeout 300 "$S0" build $flag "$src" -o "$sd/exe0" --dump="$dumps" --dump-dir "$sd/0" >"$sd/s0.err" 2>&1 || s0_rc=$?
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
    else
      if [ "$s1_rc" != 0 ]; then
        echo "FAIL [$mode] $name build exited $s1_rc" >&2
        cat "$sd/s1.err" >&2
        exit 1
      fi
      for f in mir flow borrow lir ir diags; do
        if [ ! -f "$sd/1/$f.txt" ]; then
          echo "FAIL [$mode] $name missing $f.txt dump" >&2
          fail=1
        else
          golden_manifest_add "$OUT/spot/dumps.tmp" "$name/$mode/$f.txt" "$sd/1/$f.txt" || fail=1
        fi
      done
      if [ "$mode" = release ]; then
        if [ ! -f "$sd/1/ir.txt" ] || [ ! -f "$sd/1/opt.txt" ]; then
          echo "FAIL [release] $name missing ir/opt dump" >&2
          exit 1
        fi
        run_s1 "$S1_REL" ir opt "$sd/1/ir.txt" >"$sd/s1.opt.txt" 2>"$sd/s1.opt.err" || {
          cat "$sd/s1.opt.err" >&2
          exit 1
        }
        if ! cmp -s "$sd/s1.opt.txt" "$sd/1/opt.txt"; then
          echo "DIFF [release] $name opt.txt" >&2
          exit 1
        fi
        golden_manifest_add "$OUT/spot/dumps.tmp" "$name/$mode/opt.txt" "$sd/1/opt.txt" || fail=1
      fi
      r1=0
      (cd "$ROOT/tests/conformance/run" && timeout 300 "$sd/exe1" </dev/null >"$sd/run1.out" 2>"$sd/run1.err") || r1=$?
      printf '%s\n' "$r1" >"$sd/run1.rc"
      exp_rc=$(sed -n 's|^//~ EXIT \([0-9][0-9]*\).*|\1|p' "$src" | head -n 1)
      [ -n "$exp_rc" ] || exp_rc=0
      if [ "$r1" != "$exp_rc" ]; then
        echo "FAIL [$mode] $name run exit $r1, expected $exp_rc" >&2
        cat "$sd/run1.err" >&2
        exit 1
      fi
      exp_out=$(sed -n 's|^//~ STDOUT \([^[:space:]]*\).*|\1|p' "$src" | head -n 1)
      if [ -n "$exp_out" ] && ! cmp -s "$sd/run1.out" "$ROOT/tests/conformance/run/$exp_out"; then
        echo "FAIL [$mode] $name run stdout != $exp_out" >&2
        diff -u "$ROOT/tests/conformance/run/$exp_out" "$sd/run1.out" | head -n 20 >&2 || true
        exit 1
      fi
      if [ "$name" = bounds_empty ]; then
        if ! grep -qF 'panic: Bounds at bounds_empty.stv:5:14 in main.first (thread 0)' "$sd/run1.err"; then
          echo "FAIL [$mode] $name run stderr missing expected panic" >&2
          cat "$sd/run1.err" >&2
          exit 1
        fi
      fi
      golden_text selfhost "spot/$name-$mode.rc" "$sd/run1.rc" || fail=1
      golden_text selfhost "spot/$name-$mode.out" "$sd/run1.out" || fail=1
    fi
  done
done

if [ "$STAVE_GOLDEN" != off ]; then
  golden_manifest_finish selfhost dumps.sha "$OUT/spot/dumps.tmp" || fail=1
fi
if [ "$fail" != 0 ]; then
  echo "stage1-selfhost-gate: FAILED" >&2
  exit 1
fi

echo "stage1-selfhost-gate: ok"
