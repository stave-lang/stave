# Gate of the AArch64 NEON / Advanced SIMD encoders (stage1/a64 enc.stv), sourced by
# stage1-be-gate.sh. Replays the frozen stage0 golden corpus (or generates it from stage0's
# ignored enc_gold_simd test when present) with stage1's `test fn golden` in
# stage1/a64/src/test_enc_simd.stv and verifies the unit and write-nothing checks.
D="$OUT/a64simd"
mkdir -p "$D"
rm -f "$D/gold.txt" "$D/report.txt" "$D/test.log" "$D/unit.log" "$D/gen.log"

if [ "$STAVE_GOLDEN" = off ]; then
GOLD="${STAVE_A64SIMD_GOLD:-$ROOT/tests/golden/a64/enc_simd.txt}"
if [ ! -s "$GOLD" ] && [ -f "$ROOT/crates/stave-codegen-a64/tests/enc_gold_simd.rs" ]; then
  GOLD="$D/gold.txt"
  if ! STAVE_A64SIMD_GOLD="$GOLD" cargo test -q --locked -p stave-codegen-a64 --test enc_gold_simd -- \
    --ignored >"$D/gen.log" 2>&1 || [ ! -s "$GOLD" ]; then
    cat "$D/gen.log"
    GOLD=""
  fi
fi

if [ -z "$GOLD" ] || [ ! -s "$GOLD" ]; then
  echo "stage1-be-gate: a64simd: stage0 golden corpus not found ($ROOT/tests/golden/a64/enc_simd.txt)"
  fail=1
elif ! { STAVE_A64SIMD_GOLD="$GOLD" STAVE_A64SIMD_OUT="$D/report.txt" \
  "$S0" test "$ROOT/compiler/a64" --filter test_enc_simd.golden --exact >"$D/test.log" 2>&1 || true
  [ -s "$D/report.txt" ]; }; then
  cat "$D/test.log"
  echo "stage1-be-gate: a64simd: the stage1 comparison did not run"
  fail=1
else
  read -r _ n _ m < "$D/report.txt"
  echo "stage1-be-gate: a64simd: $n compared, $m equal"
  case "$n" in '' | *[!0-9]*) n=0 ;; esac
  # The case list only grows: a count below the floor is a cut list, not a passing gate.
  if [ "$n" -lt 25000 ]; then
    echo "stage1-be-gate: a64simd: $n cases, the floor is 25000"
    fail=1
  fi
  if [ "$n" = 0 ] || [ "$n" != "$m" ]; then
    # each difference is two lines: `diff CASE => WANT`, `got RESULT`
    grep -E '^(diff|got) ' "$D/report.txt" | head -200
    k=$(grep -c '^diff ' "$D/report.txt" || true)
    [ "$k" -le 100 ] || echo "stage1-be-gate: a64simd: $k differences, all in $D/report.txt"
    fail=1
  fi
fi

# A case ends at its first error, so the golden text cannot show what a rejected step wrote: run
# the unit suite (including `rejected_forms_write_nothing` and the embedded sample replay).
if ! (unset STAVE_A64SIMD_GOLD STAVE_A64SIMD_OUT; exec "$S0" test "$ROOT/compiler/a64" --filter test_enc_simd >"$D/unit.log" 2>&1); then
  cat "$D/unit.log"
  echo "stage1-be-gate: a64simd: unit tests failed"
  fail=1
elif ! grep -q '^ok *test test_enc_simd\.rejected_forms_write_nothing$' "$D/unit.log"; then
  cat "$D/unit.log"
  echo "stage1-be-gate: a64simd: a rejected encoding wrote bytes or relocations"
  fail=1
fi
else
  be_stage1
  if ! { env -u STAVE_A64SIMD_GOLD STAVE_A64SIMD_OUT="$D/report.txt" \
    "$STAGE1" test "$ROOT/compiler/a64" --filter test_enc_simd.golden --exact >"$D/test.log" 2>&1 || true
    [ -s "$D/report.txt" ]; }; then
    cat "$D/test.log"
    echo "stage1-be-gate: a64simd: the stage1 comparison did not run"
    fail=1
  else
    read -r _ n _ m < "$D/report.txt"
    echo "stage1-be-gate: a64simd: $n compared, $m equal"
    case "$n" in '' | *[!0-9]*) n=0 ;; esac
    if [ "$n" = 0 ] || [ "$n" != "$m" ]; then
      grep -E '^(diff|got) ' "$D/report.txt" | head -200
      k=$(grep -c '^diff ' "$D/report.txt" || true)
      [ "$k" -le 100 ] || echo "stage1-be-gate: a64simd: $k differences, all in $D/report.txt"
      fail=1
    fi
    golden_text be a64simd.txt "$D/report.txt" || fail=1
  fi
  if ! (unset STAVE_A64SIMD_GOLD STAVE_A64SIMD_OUT; exec "$STAGE1" test "$ROOT/compiler/a64" --filter test_enc_simd >"$D/unit.log" 2>&1); then
    cat "$D/unit.log"
    echo "stage1-be-gate: a64simd: unit tests failed"
    fail=1
  elif ! grep -q '^ok *test test_enc_simd\.rejected_forms_write_nothing$' "$D/unit.log"; then
    cat "$D/unit.log"
    echo "stage1-be-gate: a64simd: a rejected encoding wrote bytes or relocations"
    fail=1
  fi
fi
