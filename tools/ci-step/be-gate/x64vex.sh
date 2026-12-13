# Gate of the SSE / VEX x86-64 encoders (stage1/x64 vex.stv, vex_ops.stv), sourced by
# stage1-be-gate.sh. Needs no corpus text: stage0's ignored test `write_vex_goldens`
# (crates/stave-codegen-x64/tests/enc_gold_vex.rs) writes one case per line (steps, then stage0's
# bytes, relocations, line rows, features, or error), and the `test fn golden` of
# stage1/x64/src/test_enc_vex.stv replays every case with the stage1 encoders and compares.
# A case is equal when the whole result text is.
D="$OUT/x64vex"
mkdir -p "$D"
rm -f "$D/gold.txt" "$D/report.txt"
if [ "$STAVE_GOLDEN" = off ]; then
  if ! STAVE_X64VEX_GOLD="$D/gold.txt" cargo test -q --locked -p stave-codegen-x64 --test enc_gold_vex -- \
    --ignored --exact write_vex_goldens >"$D/gen.log" 2>&1 || [ ! -s "$D/gold.txt" ]; then
    cat "$D/gen.log"
    echo "stage1-be-gate: x64vex: stage0 wrote no golden cases"
    fail=1
  elif ! { STAVE_X64VEX_GOLD="$D/gold.txt" STAVE_X64VEX_OUT="$D/report.txt" \
    "$S0" test "$ROOT/compiler/x64" --filter test_enc_vex.golden --exact >"$D/test.log" 2>&1 || true
    [ -s "$D/report.txt" ]; }; then
    cat "$D/test.log"
    echo "stage1-be-gate: x64vex: the stage1 comparison did not run"
    fail=1
  else
    read -r _ n _ m < "$D/report.txt"
    echo "stage1-be-gate: x64vex: $n compared, $m equal"
    case "$n" in '' | *[!0-9]*) n=0 ;; esac
    # The case list only grows: a count below the floor is a cut list, not a passing gate.
    if [ "$n" -lt 34514 ]; then
      echo "stage1-be-gate: x64vex: $n cases, the floor is 34514"
      fail=1
    fi
    if [ "$n" = 0 ] || [ "$n" != "$m" ]; then
      # each difference is two lines: `diff CASE => WANT`, `got RESULT`
      grep -E '^(diff|got) ' "$D/report.txt" | head -200
      k=$(grep -c '^diff ' "$D/report.txt" || true)
      [ "$k" -le 100 ] || echo "stage1-be-gate: x64vex: $k differences, all in $D/report.txt"
      fail=1
    fi
  fi
  # A case ends at its first error, so the golden text cannot show what a rejected step wrote: the
  # test fn below runs every encoder on operands it rejects and checks that nothing was written.
  "$S0" test "$ROOT/compiler/x64" --filter test_enc_vex.rejected_forms_write_nothing --exact >"$D/unit.log" 2>&1 || true
  if ! grep -q '^ok *test test_enc_vex.rejected_forms_write_nothing$' "$D/unit.log"; then
    cat "$D/unit.log"
    echo "stage1-be-gate: x64vex: a rejected encoding wrote bytes or relocations"
    fail=1
  fi
else
  be_stage1
  if ! { env -u STAVE_X64VEX_GOLD STAVE_X64VEX_OUT="$D/report.txt" \
    "$STAGE1" test "$ROOT/compiler/x64" --filter test_enc_vex.golden --exact >"$D/test.log" 2>&1 || true
    [ -s "$D/report.txt" ]; }; then
    cat "$D/test.log"
    echo "stage1-be-gate: x64vex: the stage1 comparison did not run"
    fail=1
  else
    read -r _ n _ m < "$D/report.txt"
    echo "stage1-be-gate: x64vex: $n compared, $m equal"
    case "$n" in '' | *[!0-9]*) n=0 ;; esac
    if [ "$n" = 0 ] || [ "$n" != "$m" ]; then
      grep -E '^(diff|got) ' "$D/report.txt" | head -200
      k=$(grep -c '^diff ' "$D/report.txt" || true)
      [ "$k" -le 100 ] || echo "stage1-be-gate: x64vex: $k differences, all in $D/report.txt"
      fail=1
    fi
    golden_text be x64vex.txt "$D/report.txt" || fail=1
  fi
  "$STAGE1" test "$ROOT/compiler/x64" --filter test_enc_vex.rejected_forms_write_nothing --exact >"$D/unit.log" 2>&1 || true
  if ! grep -q '^ok *test test_enc_vex.rejected_forms_write_nothing$' "$D/unit.log"; then
    cat "$D/unit.log"
    echo "stage1-be-gate: x64vex: a rejected encoding wrote bytes or relocations"
    fail=1
  fi
fi
