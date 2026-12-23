# Gate of the release plan (stage1/be: inplace, blocks, regalloc), sourced by stage1-be-gate.sh.
# For every release `opt` text T.txt of x86_64-linux in the corpus:
#   - stage0's plan T.plan, written by the ignored stave-codegen-x64 test `plan_dump`;
#   - its input part T.plan.in (the lines without `out `), and `betool plan T.txt T.plan.in`
#     > T.s1.plan; that must be T.plan without its `in ` lines, byte for byte.
# The plan text: one line per fact, fields split by one space, numbers in decimal; per fn with a
# body, in FuncId order (values, instructions, and blocks are the body's own numbers; instruction
# k is the k-th of the body in block order):
#   plan 1
#   fn F PATH                  F the FuncId, PATH the fn's path
#   in size V I B              the body's values, instructions, blocks
#   in reg BITS                per value 1 when the back end can hold it in a register for its
#                              whole life (rotated_order's `in_register`); `-` for no values
#   in clobber BITS            per instruction 1 when it clobbers the scratch registers; `-` for none
#   in reads BITS              per instruction 1 when it clobbers only after it has read its
#                              operands (a release call); pass 0 takes it; `-` for none
#   in assign IS IX FS FX VS CLASSES
#                              one line per allocation pass (number K from 0): the pools (int saved,
#                              int scratch, float saved, float scratch, vec saved) and a class digit
#                              per value (0 none, 1 int, 2 float, 3 vec); `-` for no values
#   out inplace [V:S]...       the values a load of slot S makes, read in place, ascending V
#   out order B...             `order`: the emission order
#   out rotated B...           `rotated_order` with `in reg`
#   out assign K order|rotated IU FU [V:R:FIRST:LAST]...
#                              pass K over that order: the used-register masks of the int and the
#                              float pool, then per value with a register (ascending V) its
#                              register and its run (indices into the order)
#   out saves K order|rotated [I:V]...
#                              after its `out assign` line when pass K saves any value: value V
#                              is stored before instruction I and loaded after it (ascending I,
#                              then V)
#   end
# The `in` lines are the columns stage0's x86-64 mapping computes (`reg_classes`, the ownership
# pools: pass 0 the general and vector registers, pass 1 the mask registers when the fn has
# masks); two more passes on pass 0's classes take other pools (the AArch64 shape, and a tight one
# with saved vector registers), so that branches x86-64 never takes are compared. betool refuses a
# dump with an `out` line, and gets none: every `out` fact is computed.
# stage0 refuses no corpus text: a text its dump cannot read fails the dump test. Failures: the
# dump test, a missing T.plan, a betool exit other than 0, each difference (with the first fn that
# differs), fewer than 560 texts or 79000 fns compared.
if [ -z "${STAVE_GOLDEN:-}" ] || ! command -v golden_manifest_init >/dev/null 2>&1; then . "$ROOT/tools/ci-step/golden-lib.sh"; fi
plan_dir="$OUT/plan"
plan_t=x86_64-linux
mkdir -p "$plan_dir"
corpus_texts "$plan_t" release opt > "$plan_dir/texts.txt"
if [ "$STAVE_GOLDEN" = off ]; then
plan_t0=$(date +%s)
while read -r plan_f; do
  rm -f "${plan_f%.txt}.plan" "${plan_f%.txt}.plan.in" "${plan_f%.txt}.plan.out" "${plan_f%.txt}.s1.plan" "${plan_f%.txt}.plan.err" "${plan_f%.txt}.plan.exit"
  echo "$plan_f ${plan_f%.txt}.plan"
done < "$plan_dir/texts.txt" > "$plan_dir/dump.txt"
if ! STAVE_PLAN_LIST="$plan_dir/dump.txt" timeout 900 cargo test -q --locked -p stave-codegen-x64 --lib plan_dump -- --ignored \
  > "$plan_dir/dump.log" 2>&1; then
  echo "stage1-be-gate: plan: the stage0 dump failed:"
  tail -n 20 "$plan_dir/dump.log"
  fail=1
fi
plan_t1=$(date +%s)
cut -d' ' -f2 "$plan_dir/dump.txt" | xargs -P "${STAVE_JOBS:-$(nproc)}" -n 1 sh -c '
  b="${1%.plan}"
  [ -s "$1" ] || exit 0
  grep -v "^out " "$1" > "$1.in"
  s=0
  timeout 300 "$0" plan "$b.txt" "$1.in" > "$b.s1.plan" 2> "$b.plan.err" || s=$?
  echo "$s" > "$b.plan.exit"' "$BETOOL"
plan_t2=$(date +%s)
plan_n=0
plan_eq=0
plan_fns=0
plan_fns_eq=0
while read -r plan_f; do
  plan_b="${plan_f%.txt}"
  if [ ! -s "$plan_b.plan" ]; then
    echo "stage1-be-gate: plan: stage0 wrote no plan for $plan_f"
    fail=1
    continue
  fi
  plan_n=$((plan_n + 1))
  grep -v '^in ' "$plan_b.plan" > "$plan_b.plan.out"
  plan_k=$(grep -c '^fn ' "$plan_b.plan.out" || true)
  plan_fns=$((plan_fns + plan_k))
  plan_s=$(cat "$plan_b.plan.exit" 2>/dev/null || echo none)
  if [ "$plan_s" != 0 ]; then
    echo "stage1-be-gate: plan: betool exit $plan_s on $plan_f: $(head -c 300 "$plan_b.plan.err" 2>/dev/null | tr '\n' ' ')"
    fail=1
    continue
  fi
  if cmp -s "$plan_b.plan.out" "$plan_b.s1.plan"; then
    plan_eq=$((plan_eq + 1))
    plan_fns_eq=$((plan_fns_eq + plan_k))
    continue
  fi
  fail=1
  # per fn: equal ones counted, the first three that differ named
  plan_r=$(awk '
    FNR == 1 { file++ }
    /^fn / { key = $2; name[key] = $0 }
    { rec[file, key] = rec[file, key] $0 "\n" }
    END {
      for (k in name) if (rec[1, k] == rec[2, k]) eq++; else { if (shown < 3) print "differs: " name[k]; shown++ }
      print "equal " eq + 0
    }' "$plan_b.plan.out" "$plan_b.s1.plan")
  echo "$plan_r" | grep '^differs' | sed "s|^|stage1-be-gate: plan: $plan_f: |"
  plan_fns_eq=$((plan_fns_eq + $(echo "$plan_r" | sed -n 's/^equal //p')))
done < "$plan_dir/texts.txt"
plan_t3=$(date +%s)
echo "stage1-be-gate: plan: $plan_t: $plan_n texts compared, $plan_eq equal; $plan_fns fns compared, $plan_fns_eq equal"
echo "stage1-be-gate: plan: stage0 dump $((plan_t1 - plan_t0)) s, stage1 $((plan_t2 - plan_t1)) s, compare $((plan_t3 - plan_t2)) s"
# The corpus only grows: fewer texts or fns compared is a lost corpus or a stage0 regression.
if [ "$plan_n" -lt 560 ] || [ "$plan_fns" -lt 79000 ]; then
  echo "stage1-be-gate: plan: $plan_n texts and $plan_fns fns compared, the floor is 560 texts and 79000 fns"
  fail=1
fi
echo "stage1-be-gate: plan: $plan_n compared, $plan_eq equal"
else
plan_t1=$(date +%s)
xargs -P "${STAVE_JOBS:-$(nproc)}" -n 1 sh -c '
  b="${1%.txt}"
  rm -f "$b.s1.plan" "$b.plan.err" "$b.plan.exit"
  s=0
  timeout 300 "$0" plan --self "$1" > "$b.s1.plan" 2> "$b.plan.err" || s=$?
  echo "$s" > "$b.plan.exit"' "$BETOOL" < "$plan_dir/texts.txt"
plan_t2=$(date +%s)
if [ -f "$OUT/roots.txt" ]; then
  awk -v root="$ROOT/" -v w="$OUT/w/" '
    FILENAME == ARGV[1] { r = $2; if (index(r, root) == 1) r = substr(r, length(root) + 1); roots[$1] = r; next }
    {
      p = $0; rel = p; if (index(rel, w) == 1) rel = substr(rel, length(w) + 1)
      split(rel, a, "/"); id = a[1]; tm = a[2]; lvl = a[3]; sub(/\.txt$/, "", lvl)
      n = split(tm, b, "-"); mode = b[n]; tgt = substr(tm, 1, length(tm) - length(mode) - 1)
      rpath = (id in roots) ? roots[id] : id
      printf "%s %s/%s/%s/%s\n", p, tgt, mode, rpath, lvl
    }' "$OUT/roots.txt" "$plan_dir/texts.txt" > "$plan_dir/keys.txt"
else
  awk -v w="$OUT/w/" '
    {
      p = $0; rel = p; if (index(rel, w) == 1) rel = substr(rel, length(w) + 1)
      split(rel, a, "/"); id = a[1]; tm = a[2]; lvl = a[3]; sub(/\.txt$/, "", lvl)
      n = split(tm, b, "-"); mode = b[n]; tgt = substr(tm, 1, length(tm) - length(mode) - 1)
      printf "%s %s/%s/%s/%s\n", p, tgt, mode, id, lvl
    }' "$plan_dir/texts.txt" > "$plan_dir/keys.txt"
fi
plan_manifest="$plan_dir/manifest.tmp"
golden_manifest_init "$plan_manifest"
: > "$plan_dir/add.list"
plan_n=0
plan_fns=0
while read -r plan_f plan_key; do
  [ -n "$plan_f" ] || continue
  plan_b="${plan_f%.txt}"
  plan_s=$(cat "$plan_b.plan.exit" 2>/dev/null || echo none)
  if [ "$plan_s" != 0 ] || [ ! -s "$plan_b.s1.plan" ]; then
    echo "stage1-be-gate: plan: betool exit $plan_s on $plan_f: $(head -c 300 "$plan_b.plan.err" 2>/dev/null | tr '\n' ' ')"
    fail=1
    continue
  fi
  plan_n=$((plan_n + 1))
  plan_k=$(grep -c '^fn ' "$plan_b.s1.plan" || true)
  plan_fns=$((plan_fns + plan_k))
  printf '%s\t%s\n' "$plan_key.plan" "$plan_b.s1.plan" >> "$plan_dir/add.list"
done < "$plan_dir/keys.txt"
if [ "$plan_n" = 0 ]; then
  echo "stage1-be-gate: plan: 0 texts compared"
  fail=1
elif [ "${BE_N:-1}" -eq 1 ] && { [ "$plan_n" -lt 560 ] || [ "$plan_fns" -lt 79000 ]; }; then
  echo "stage1-be-gate: plan: $plan_n texts and $plan_fns fns compared, the floor is 560 texts and 79000 fns"
  fail=1
fi
golden_manifest_add_list "$plan_manifest" "$plan_dir/add.list" || fail=1
if command -v be_manifest_finish >/dev/null 2>&1; then
  be_manifest_finish plan "$plan_manifest" "$OUT/roots-all.txt" "$OUT/roots.txt" "$plan_t" "release" "" "" || fail=1
else
  golden_manifest_finish be plan.sha "$plan_manifest" || fail=1
fi
plan_t3=$(date +%s)
echo "stage1-be-gate: plan: $plan_t: $plan_n texts, $plan_fns fns ($((plan_t2 - plan_t1)) s run, $((plan_t3 - plan_t2)) s manifest)"
fi
