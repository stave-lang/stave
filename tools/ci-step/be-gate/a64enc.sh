# Gate of the scalar A64 encoders (stage1/a64 asm.stv, inst.stv), sourced by stage1-be-gate.sh.
# Needs no corpus text: reads the frozen golden file `tests/golden/a64/enc_scalar.txt` when present,
# else runs stage0's ignored test `write_scalar_goldens`
# (crates/stave-codegen-a64/tests/enc_gold.rs). Each line is `STEPS => RESULT`; the `test fn
# golden` of stage1/a64/src/test_enc_scalar.stv replays every case with the stage1 encoders and
# compares. A case is equal when the whole result text is.
D="$OUT/a64enc"
mkdir -p "$D"
rm -f "$D/gold.txt" "$D/report.txt"
if [ "$STAVE_GOLDEN" = off ]; then
GOLD="$ROOT/tests/golden/a64/enc_scalar.txt"
if [ ! -s "$GOLD" ]; then
  GOLD="$D/gold.txt"
  if ! STAVE_A64ENC_GOLD="$GOLD" cargo test -q --locked -p stave-codegen-a64 --test enc_gold -- \
    --ignored --exact write_scalar_goldens >"$D/gen.log" 2>&1 || [ ! -s "$GOLD" ]; then
    cat "$D/gen.log"
    echo "stage1-be-gate: a64enc: stage0 wrote no golden cases"
    fail=1
    GOLD=""
  fi
fi
if [ -n "$GOLD" ]; then
  if ! { STAVE_A64ENC_GOLD="$GOLD" STAVE_A64ENC_OUT="$D/report.txt" \
    "$S0" test "$ROOT/compiler/a64" --filter test_enc_scalar.golden --exact >"$D/test.log" 2>&1 || true
    [ -s "$D/report.txt" ]; }; then
    cat "$D/test.log"
    echo "stage1-be-gate: a64enc: the stage1 comparison did not run"
    fail=1
  else
    read -r _ n _ m < "$D/report.txt"
    echo "stage1-be-gate: a64enc: $n compared, $m equal"
    case "$n" in '' | *[!0-9]*) n=0 ;; esac
    # The case list only grows: a count below the floor is a cut list, not a passing gate.
    floor="${STAVE_A64ENC_FLOOR:-20000}"
    if [ "$n" -lt "$floor" ]; then
      echo "stage1-be-gate: a64enc: $n cases, the floor is $floor"
      fail=1
    fi
    if [ "$n" = 0 ] || [ "$n" != "$m" ]; then
      # each difference is two lines: `diff CASE => WANT`, `got RESULT`
      grep -E '^(diff|got) ' "$D/report.txt" | head -200
      k=$(grep -c '^diff ' "$D/report.txt" || true)
      [ "$k" -le 100 ] || echo "stage1-be-gate: a64enc: $k differences, all in $D/report.txt"
      fail=1
    fi
  fi
fi
# A case ends at its first error, so the golden text cannot show what a rejected step wrote: the
# test fn below runs every encoder on operands it rejects and checks that nothing was written.
"$S0" test "$ROOT/compiler/a64" --filter test_enc_scalar.rejected_forms_write_nothing --exact >"$D/unit.log" 2>&1 || true
if ! grep -q '^ok *test test_enc_scalar.rejected_forms_write_nothing$' "$D/unit.log"; then
  cat "$D/unit.log"
  echo "stage1-be-gate: a64enc: a rejected encoding wrote bytes or relocations"
  fail=1
fi
else
  be_stage1
  if ! { env -u STAVE_A64ENC_GOLD STAVE_A64ENC_OUT="$D/report.txt" \
    "$STAGE1" test "$ROOT/compiler/a64" --filter test_enc_scalar.golden --exact >"$D/test.log" 2>&1 || true
    [ -s "$D/report.txt" ]; }; then
    cat "$D/test.log"
    echo "stage1-be-gate: a64enc: the stage1 comparison did not run"
    fail=1
  else
    read -r _ n _ m < "$D/report.txt"
    echo "stage1-be-gate: a64enc: $n compared, $m equal"
    case "$n" in '' | *[!0-9]*) n=0 ;; esac
    if [ "$n" = 0 ] || [ "$n" != "$m" ]; then
      grep -E '^(diff|got) ' "$D/report.txt" | head -200
      k=$(grep -c '^diff ' "$D/report.txt" || true)
      [ "$k" -le 100 ] || echo "stage1-be-gate: a64enc: $k differences, all in $D/report.txt"
      fail=1
    fi
    golden_text be a64enc.txt "$D/report.txt" || fail=1
  fi
  "$STAGE1" test "$ROOT/compiler/a64" --filter test_enc_scalar.rejected_forms_write_nothing --exact >"$D/unit.log" 2>&1 || true
  if ! grep -q '^ok *test test_enc_scalar.rejected_forms_write_nothing$' "$D/unit.log"; then
    cat "$D/unit.log"
    echo "stage1-be-gate: a64enc: a rejected encoding wrote bytes or relocations"
    fail=1
  fi
fi
