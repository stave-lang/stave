# Gate of the AArch64 fn code: the fn core and op lowerings of stage1/a64, sourced by
# stage1-be-gate.sh. Compares every corpus text T.txt of aarch64-linux in debug (`ir`) and
# release (`opt`) mode (and any tracked texts under tools/ci-step/be-gate/a64fn-texts/*.ir), fn
# by fn, against stage0's per-fn output (`fns_dump` vs `betool fns`).
#
# Uses AArch64-specific `ops-a64-*.txt` token lists so unported scalar/SIMD/intrinsic tokens
# landed on x86-64 do not trigger premature comparison of AArch64 functions that still wait on
# those lowerings.
. "$ROOT/tools/ci-step/be-gate/lib.sh"
a64fn_floor_corpus=1
a64fn_floor_set=0
a64fn_dir="$OUT/a64fn"
rm -rf "$a64fn_dir"
mkdir -p "$a64fn_dir/set"

a64fn_landed() {
  cat "$ROOT"/tools/ci-step/be-gate/ops-a64-*.txt 2>/dev/null | grep -v -e '^#' -e '^$' -e '^floor ' | sort -u
}
a64fn_floor_fn() {
  cat "$ROOT"/tools/ci-step/be-gate/ops-a64-*.txt 2>/dev/null | awk '$1 == "floor" && $2 + 0 > m { m = $2 + 0 } END { print m + 0 }'
}

{ echo '#'; a64fn_landed; } > "$a64fn_dir/landed.txt"
{
  corpus_texts aarch64-linux debug ir
  corpus_texts aarch64-linux release opt
} | sed 's/\(.*\)\.txt$/\1.txt \1.fns \1.s1.fns/' > "$a64fn_dir/texts.txt"
a64fn_ncorpus=$(wc -l < "$a64fn_dir/texts.txt")
for a64fn_f in "$ROOT"/tools/ci-step/be-gate/a64fn-texts/*.ir; do
  [ -f "$a64fn_f" ] || continue
  a64fn_b="$a64fn_dir/set/$(basename "$a64fn_f" .ir)"
  echo "$a64fn_f $a64fn_b.fns $a64fn_b.s1.fns" >> "$a64fn_dir/texts.txt"
done
cut -d' ' -f1,2 "$a64fn_dir/texts.txt" > "$a64fn_dir/dump.txt"
cut -d' ' -f2,3 "$a64fn_dir/texts.txt" | xargs rm -f
if ! STAVE_FNS_LIST="$a64fn_dir/dump.txt" cargo test -q --locked -p stave-driver --lib fns_dump -- --ignored \
  > "$a64fn_dir/dump.log" 2>&1; then
  tail -n 20 "$a64fn_dir/dump.log"
  echo "stage1-be-gate: a64fn: stage0's dump did not run"
  fail=1
fi
xargs -P "$(nproc)" -L 1 sh -c '
  [ -f "$4" ] || exit 0
  timeout 300 "$0" fns "$3" > "$5" 2> "$5.err" || true
  awk -f "$1" "$2" "$4" "$5" > "$5.cmp" 2>&1 || echo "diff $4: the comparison failed" >> "$5.cmp"' \
  "$BETOOL" "$ROOT/tools/ci-step/be-gate/x64fn.awk" "$a64fn_dir/landed.txt" < "$a64fn_dir/texts.txt" || true
a64fn_have=0
a64fn_have_set=0
: > "$a64fn_dir/all.cmp"
a64fn_k=0
while read -r a64fn_in a64fn_s0 a64fn_s1; do
  a64fn_k=$((a64fn_k + 1))
  [ -f "$a64fn_s0" ] || continue
  if [ "$a64fn_k" -le "$a64fn_ncorpus" ]; then a64fn_have=$((a64fn_have + 1)); else a64fn_have_set=$((a64fn_have_set + 1)); fi
  if [ -f "$a64fn_s1.cmp" ]; then
    cat "$a64fn_s1.cmp" >> "$a64fn_dir/all.cmp"
  else
    echo "diff $a64fn_s0: not compared" >> "$a64fn_dir/all.cmp"
  fi
done < "$a64fn_dir/texts.txt"
a64fn_sum=$(awk '$1 == "sum" { c += $2; e += $3; w += $4 } END { print c + 0, e + 0, w + 0 }' "$a64fn_dir/all.cmp")
a64fn_n=${a64fn_sum%% *}
a64fn_rest=${a64fn_sum#* }
a64fn_eq=${a64fn_rest%% *}
a64fn_wait=${a64fn_rest#* }
a64fn_diffs=$(grep -c '^diff ' "$a64fn_dir/all.cmp" || true)
grep '^diff ' "$a64fn_dir/all.cmp" | head -n 40 || true
echo "stage1-be-gate: a64fn: $a64fn_n compared, $a64fn_eq equal, $a64fn_wait not yet supported ($a64fn_have corpus texts, $a64fn_have_set of the set; $(($(wc -l < "$a64fn_dir/landed.txt") - 1)) tokens landed)"
echo "stage1-be-gate: a64fn: fns waiting, by token: $(awk '$1 == "miss" { m[$2] += $3 } END { for (t in m) print m[t], t }' "$a64fn_dir/all.cmp" | sort -k1,1nr -k2 | head -n 12 | awk '{ printf "%s %s; ", $2, $1 }')"
if [ "$a64fn_diffs" != 0 ] || [ "$a64fn_n" != "$a64fn_eq" ]; then
  echo "stage1-be-gate: a64fn: $a64fn_diffs differences"
  fail=1
fi
a64fn_floor=$(a64fn_floor_fn)
if [ "$a64fn_n" = 0 ] || [ "$a64fn_n" -lt "$a64fn_floor" ]; then
  echo "stage1-be-gate: a64fn: $a64fn_n compared, the floor is $a64fn_floor (and nothing compared is no pass)"
  fail=1
fi
if [ "$a64fn_have" -lt "$a64fn_floor_corpus" ] || [ "$a64fn_have_set" -lt "$a64fn_floor_set" ]; then
  echo "stage1-be-gate: a64fn: stage0 built $a64fn_have corpus texts and $a64fn_have_set of the set, the floors are $a64fn_floor_corpus and $a64fn_floor_set"
  fail=1
fi
