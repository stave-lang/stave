# Gate of the AArch64 fn code: the fn core and op lowerings of stage1/a64, sourced by
# stage1-be-gate.sh. Compares every corpus text T.txt of aarch64-linux in debug (`ir`) and
# release (`opt`) mode (and any tracked texts under tools/ci-step/be-gate/a64fn-texts/*.ir), fn
# by fn, against stage0's per-fn output (`fns_dump` vs `betool fns`).
#
# Uses AArch64-specific `a64-ops-*.txt` token lists so unported scalar/SIMD/intrinsic tokens
# landed on x86-64 do not trigger premature comparison of AArch64 functions that still wait on
# those lowerings.
if [ -z "${STAVE_GOLDEN:-}" ] || ! command -v golden_manifest_init >/dev/null 2>&1; then . "$ROOT/tools/ci-step/golden-lib.sh"; fi
. "$ROOT/tools/ci-step/be-gate/lib.sh"
a64fn_floor_corpus=1
a64fn_floor_set=0
a64fn_max_ext_fault=0
a64fn_dir="$OUT/a64fn"
rm -rf "$a64fn_dir"
mkdir -p "$a64fn_dir/set"

a64fn_landed() {
  cat "$ROOT"/tools/ci-step/be-gate/a64-ops-*.txt 2>/dev/null | grep -v -e '^#' -e '^$' -e '^floor ' | sort -u
}
a64fn_floor_fn() {
  cat "$ROOT"/tools/ci-step/be-gate/a64-ops-*.txt 2>/dev/null | awk '$1 == "floor" && $2 + 0 > m { m = $2 + 0 } END { print m + 0 }'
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
if [ "$STAVE_GOLDEN" = off ]; then
if ! STAVE_FNS_LIST="$a64fn_dir/dump.txt" cargo test -q --locked -p stave-driver --lib fns_dump -- --ignored \
  > "$a64fn_dir/dump.log" 2>&1; then
  tail -n 20 "$a64fn_dir/dump.log"
  echo "stage1-be-gate: a64fn: stage0's dump did not run"
  fail=1
fi
xargs -P "${STAVE_JOBS:-$(nproc)}" -L 1 sh -c '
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
else
xargs -P "${STAVE_JOBS:-$(nproc)}" -L 1 sh -c '
  s=0
  timeout 300 "$0" fns "$1" > "$3" 2> "$3.err" || s=$?
  echo "$s" > "$3.exit"' "$BETOOL" < "$a64fn_dir/texts.txt"
if [ -f "$OUT/roots.txt" ]; then
  awk -v root="$ROOT/" -v w="$OUT/w/" -v ncorp="$a64fn_ncorpus" '
    FILENAME == ARGV[1] { r = $2; if (index(r, root) == 1) r = substr(r, length(root) + 1); roots[$1] = r; next }
    {
      inp = $1; s1 = $3
      if (FNR <= ncorp) {
        rel = inp; if (index(rel, w) == 1) rel = substr(rel, length(w) + 1)
        split(rel, a, "/"); id = a[1]; tm = a[2]; lvl = a[3]; sub(/\.txt$/, "", lvl)
        n = split(tm, b, "-"); mode = b[n]; tgt = substr(tm, 1, length(tm) - length(mode) - 1)
        rpath = (id in roots) ? roots[id] : id
        key = tgt "/" mode "/" rpath "/" lvl ".s1.fns"
      } else {
        m = split(inp, p, "/"); fname = p[m]; sub(/\.ir$/, "", fname)
        key = "set/" fname ".s1.fns"
      }
      print inp, s1, key
    }' "$OUT/roots.txt" "$a64fn_dir/texts.txt" > "$a64fn_dir/keys.txt"
else
  awk -v w="$OUT/w/" -v ncorp="$a64fn_ncorpus" '
    {
      inp = $1; s1 = $3
      if (FNR <= ncorp) {
        rel = inp; if (index(rel, w) == 1) rel = substr(rel, length(w) + 1)
        split(rel, a, "/"); id = a[1]; tm = a[2]; lvl = a[3]; sub(/\.txt$/, "", lvl)
        n = split(tm, b, "-"); mode = b[n]; tgt = substr(tm, 1, length(tm) - length(mode) - 1)
        key = tgt "/" mode "/" id "/" lvl ".s1.fns"
      } else {
        m = split(inp, p, "/"); fname = p[m]; sub(/\.ir$/, "", fname)
        key = "set/" fname ".s1.fns"
      }
      print inp, s1, key
    }' "$a64fn_dir/texts.txt" > "$a64fn_dir/keys.txt"
fi
a64fn_manifest="$a64fn_dir/manifest.tmp"
golden_manifest_init "$a64fn_manifest"
: > "$a64fn_dir/add.list"
a64fn_have=0
a64fn_have_set=0
a64fn_n=0
a64fn_unsup=0
a64fn_bad=0
a64fn_ext_fault=0
a64fn_ref=0
a64fn_k=0
while read -r a64fn_in a64fn_s1 a64fn_key; do
  a64fn_k=$((a64fn_k + 1))
  a64fn_x=$(cat "$a64fn_s1.exit" 2>/dev/null || echo none)
  if [ "$a64fn_x" = 0 ] && [ -s "$a64fn_s1" ]; then
    a64fn_f_unsup=$(grep -c -E '^fn [0-9]+ unsupported ' "$a64fn_s1" || true)
    a64fn_f_ext=$(grep -c -E '^fn [0-9]+ fault .*: (reference to a fn without a body|fn #[0-9]+ has no symbol)"$' "$a64fn_s1" || true)
    a64fn_f_oth=$(grep -E '^fn [0-9]+ fault ' "$a64fn_s1" | grep -cv -E ': (reference to a fn without a body|fn #[0-9]+ has no symbol)"$' || true)
    if [ "$a64fn_k" -gt "$a64fn_ncorpus" ] && [ "$a64fn_f_ext" != 0 ]; then
      a64fn_f_oth=$((a64fn_f_oth + a64fn_f_ext))
      a64fn_f_ext=0
    fi
    a64fn_unsup=$((a64fn_unsup + a64fn_f_unsup))
    a64fn_ext_fault=$((a64fn_ext_fault + a64fn_f_ext))
    if [ "$a64fn_f_oth" != 0 ]; then
      if [ "$a64fn_bad" -lt 40 ]; then
        echo "stage1-be-gate: a64fn: $a64fn_key has $a64fn_f_oth unexpected fault fn(s):"
        grep -E '^fn [0-9]+ fault ' "$a64fn_s1" | grep -v -E ': (reference to a fn without a body|fn #[0-9]+ has no symbol)"$' | head -n 5
      fi
      a64fn_bad=$((a64fn_bad + a64fn_f_oth))
      fail=1
    fi
    a64fn_cnt=$(grep -c -E '^fn [0-9]+ [0-9]+$' "$a64fn_s1" || true)
    a64fn_n=$((a64fn_n + a64fn_cnt))
    if [ "$a64fn_k" -le "$a64fn_ncorpus" ]; then a64fn_have=$((a64fn_have + 1)); else a64fn_have_set=$((a64fn_have_set + 1)); fi
    printf '%s\t%s\n' "$a64fn_key" "$a64fn_s1" >> "$a64fn_dir/add.list"
  elif [ "$a64fn_k" -le "$a64fn_ncorpus" ] && [ "$a64fn_x" = 1 ]; then
    a64fn_ref=$((a64fn_ref + 1))
    awk -v old="$a64fn_in" -v rep="$a64fn_key" '
      { while ((idx = index($0, old)) > 0) $0 = substr($0, 1, idx - 1) rep substr($0, idx + length(old)); print }' "$a64fn_s1.err" > "$a64fn_s1.err.norm"
    printf '%s\t%s\n' "$a64fn_key.err" "$a64fn_s1.err.norm" >> "$a64fn_dir/add.list"
  else
    echo "stage1-be-gate: a64fn: $a64fn_in ($a64fn_key) exited $a64fn_x: $(head -n 1 "$a64fn_s1.err" 2>/dev/null)"
    fail=1
  fi
done < "$a64fn_dir/keys.txt"
golden_manifest_add_list "$a64fn_manifest" "$a64fn_dir/add.list" || fail=1
golden_manifest_finish be a64fn.sha "$a64fn_manifest" || fail=1
echo "stage1-be-gate: a64fn: $a64fn_n fns built ($a64fn_have corpus texts, $a64fn_have_set of the set, $a64fn_ref refused, $a64fn_unsup unsupported, $a64fn_ext_fault extern-body faults, $a64fn_bad unexpected)"
if [ "$a64fn_ext_fault" -gt "$a64fn_max_ext_fault" ]; then
  echo "stage1-be-gate: a64fn: $a64fn_ext_fault extern-body faults, ceiling is $a64fn_max_ext_fault"
  fail=1
fi
a64fn_floor=$(a64fn_floor_fn)
if [ "$a64fn_n" = 0 ] || [ "$a64fn_n" -lt "$a64fn_floor" ]; then
  echo "stage1-be-gate: a64fn: $a64fn_n fns built, the floor is $a64fn_floor"
  fail=1
fi
if [ "$a64fn_have" -lt "$a64fn_floor_corpus" ] || [ "$a64fn_have_set" -lt "$a64fn_floor_set" ]; then
  echo "stage1-be-gate: a64fn: built $a64fn_have corpus texts and $a64fn_have_set of the set, the floors are $a64fn_floor_corpus and $a64fn_floor_set"
  fail=1
fi
fi
