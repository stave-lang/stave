# Gate of the EVEX and mask-register x86-64 encoders (stage1/x64 evex.stv), sourced by
# stage1-be-gate.sh. Needs no corpus text: stage0's ignored test `write_evex_goldens`
# (crates/stave-codegen-x64/tests/enc_gold_evex.rs; `--exact`: the scalar generator it includes is
# in the same binary) writes one case per line (steps, then stage0's bytes, relocations, line rows,
# features, or error), and the `test fn golden` of
# stage1/x64/src/test_enc_evex.stv replays every case with the stage1 encoders and compares.
# A case is equal when the whole result text is.
D="$OUT/x64evex"
mkdir -p "$D"
rm -f "$D/gold.txt" "$D/report.txt"
if [ "$STAVE_GOLDEN" = off ]; then
  if ! STAVE_X64EVEX_GOLD="$D/gold.txt" cargo test -q --locked -p stave-codegen-x64 --test enc_gold_evex -- \
    --ignored --exact write_evex_goldens >"$D/gen.log" 2>&1; then
    cat "$D/gen.log"
    echo "stage1-be-gate: x64evex: stage0 wrote no golden cases"
    fail=1
  elif ! { STAVE_X64EVEX_GOLD="$D/gold.txt" STAVE_X64EVEX_OUT="$D/report.txt" \
    "$S0" test "$ROOT/compiler/x64" --filter test_enc_evex.golden --exact >"$D/test.log" 2>&1 || true
    [ -s "$D/report.txt" ]; }; then
    cat "$D/test.log"
    echo "stage1-be-gate: x64evex: the stage1 comparison did not run"
    fail=1
  else
    read -r _ n _ m < "$D/report.txt"
    echo "stage1-be-gate: x64evex: $n compared, $m equal"
    case "$n" in '' | *[!0-9]*) n=0 ;; esac
    # The case list only grows: a count below the floor is a cut list, not a passing gate.
    if [ "$n" -lt 128469 ]; then
      echo "stage1-be-gate: x64evex: $n cases, the floor is 128469"
      fail=1
    fi
    if [ "$n" = 0 ] || [ "$n" != "$m" ]; then
      # each difference is two lines: `diff CASE => WANT`, `got RESULT`
      grep -E '^(diff|got) ' "$D/report.txt" | head -200
      k=$(grep -c '^diff ' "$D/report.txt" || true)
      [ "$k" -le 100 ] || echo "stage1-be-gate: x64evex: $k differences, all in $D/report.txt"
      fail=1
    fi
  fi
else
  be_stage1
  if ! { env -u STAVE_X64EVEX_GOLD STAVE_X64EVEX_OUT="$D/report.txt" \
    "$STAGE1" test "$ROOT/compiler/x64" --filter test_enc_evex.golden --exact >"$D/test.log" 2>&1 || true
    [ -s "$D/report.txt" ]; }; then
    cat "$D/test.log"
    echo "stage1-be-gate: x64evex: the stage1 comparison did not run"
    fail=1
  else
    read -r _ n _ m < "$D/report.txt"
    echo "stage1-be-gate: x64evex: $n compared, $m equal"
    case "$n" in '' | *[!0-9]*) n=0 ;; esac
    if [ "$n" = 0 ] || [ "$n" != "$m" ]; then
      grep -E '^(diff|got) ' "$D/report.txt" | head -200
      k=$(grep -c '^diff ' "$D/report.txt" || true)
      [ "$k" -le 100 ] || echo "stage1-be-gate: x64evex: $k differences, all in $D/report.txt"
      fail=1
    fi
    golden_text be x64evex.txt "$D/report.txt" || fail=1
  fi
fi
