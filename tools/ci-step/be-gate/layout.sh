# Gate of the type layouts (stage1/be/src/layout.stv), sourced by stage1-be-gate.sh. Inputs: every
# corpus text T.txt of each target in TARGETS, debug (`ir`) and release (`opt`), and the fixed
# texts of tools/ci-step/be-gate/layout-texts (hand-written tables of what the corpus lacks: enum
# variants carrying masks, the mask-step limit, raw pointers to slices, types without a shape,
# sizes at the top of u64, reader edges), `accept/*.ir` read by both readers and `refuse/*.ir`
# refused by both. For each input T:
#   - T.layout0: stage0's dump, written by the ignored stave-ir test `write_layout_dumps`
#     (crates/stave-ir/tests/layout_dump.rs; one process for the whole list, the texts split over
#     the host's threads);
#   - T.layout1: `betool layout T`, its exit status in T.layout1.exit, its stderr in T.layout1.err;
#   - equal when the two files are byte for byte. A text stage0's reader refuses has the dump
#     `refused <step> <line>: <msg>` of its first error (`step`: `error` for the line and
#     structure steps, `verify`); it is refused by both when betool exits 1 and the first line of
#     its stderr, `T:<line>:<col>: error: <msg>` or `T:<line>: verify: <msg>`, says the same.
#     Refused corpus texts are counted apart; a fixed text that is not refused or accepted as its
#     directory says is a difference.
# Dump of a module of N types: the line `types N`, then one line per type, in id order:
#   t<i> err <msg>                       no layout (stave-ir `LayoutError` text), or
#   t<i> <shape> <size> <align> ...      with per shape:
#     scalar | fat | bytes               nothing more
#     fields  <off>:t<T> ...             per field, in field order
#     array   t<elem> <stride> <len>
#     enum    | <off>:t<T> ... | ...     `|` per variant in tag order, then its fields
#   then ` ; masks none` (`mask_steps` with `MASK_STEPS_MAX` gives no answer) or ` ; masks <n>`
#   and the steps, ` L<off>:t<T>` (a mask's lanes) or ` ?<off>=<tag>/<skip>` (if the tag is),
#   then ` ; may 0|1` (`may_hold_mask`), then ` ; size_of <n>|none` (`size_of`).
# Floors (fail below): corpus texts compared, type lines compared in them, fixed texts accepted
# and equal, fixed texts refused by both. The gate also fails when stage0's dump did not run or
# wrote nothing for a text, and on each difference.
if [ -z "${STAVE_GOLDEN:-}" ] || ! command -v golden_manifest_init >/dev/null 2>&1; then . "$ROOT/tools/ci-step/golden-lib.sh"; fi
lay_min_compared=2262
lay_min_types=242107
lay_min_fixed_accept=40
lay_min_fixed_refuse=37
lay_dir="$OUT/layout"
lay_fixed="$lay_dir/fixed"
mkdir -p "$lay_dir"
rm -rf "$lay_fixed"
mkdir -p "$lay_fixed/accept" "$lay_fixed/refuse"
if [ "${BE_K:-1}" -eq 1 ]; then
  cp "$ROOT"/tools/ci-step/be-gate/layout-texts/accept/*.ir "$lay_fixed/accept/"
  cp "$ROOT"/tools/ci-step/be-gate/layout-texts/refuse/*.ir "$lay_fixed/refuse/"
fi
: > "$lay_dir/texts.txt"
for lay_t in $TARGETS; do
  corpus_texts "$lay_t" debug ir >> "$lay_dir/texts.txt"
  corpus_texts "$lay_t" release opt >> "$lay_dir/texts.txt"
done
find "$lay_fixed" -name '*.ir' | LC_ALL=C sort > "$lay_dir/fixed.txt"
cat "$lay_dir/texts.txt" "$lay_dir/fixed.txt" > "$lay_dir/inputs.txt"
while read -r lay_f; do
  lay_b="${lay_f%.*}"
  rm -f "$lay_b.layout0" "$lay_b.layout1" "$lay_b.layout1.exit" "$lay_b.layout1.err"
  echo "$lay_f $lay_b.layout0"
done < "$lay_dir/inputs.txt" > "$lay_dir/list.txt"

lay_s0=$(date +%s)
if [ "$STAVE_GOLDEN" = off ]; then
  if ! timeout 300 cargo test -q --locked -p stave-ir --test layout_dump --no-run > "$lay_dir/dump.log" 2>&1; then
    tail -n 20 "$lay_dir/dump.log"
    echo "stage1-be-gate: layout: the stage0 dump did not build"
    fail=1
  fi
  lay_s1=$(date +%s)
  if ! STAVE_LAYOUT_LIST="$lay_dir/list.txt" timeout 300 cargo test -q --locked -p stave-ir --test layout_dump -- \
    --ignored --exact write_layout_dumps >> "$lay_dir/dump.log" 2>&1; then
    tail -n 20 "$lay_dir/dump.log"
    echo "stage1-be-gate: layout: the stage0 dump did not run"
    fail=1
  fi
else
  lay_s1=$lay_s0
fi
lay_s2=$(date +%s)
xargs -P "${STAVE_JOBS:-$(nproc)}" -n 1 sh -c '
  b="${1%.*}"
  s=0
  timeout 300 "$0" layout "$1" > "$b.layout1" 2> "$b.layout1.err" || s=$?
  echo "$s" > "$b.layout1.exit"' "$BETOOL" < "$lay_dir/inputs.txt"
lay_s3=$(date +%s)

lay_diffs=0
lay_all=0
lay_all_eq=0
lay_all_ref=0
lay_fa=0
lay_fa_eq=0
lay_fr=0
lay_fr_eq=0
: > "$lay_dir/compared.txt"

if [ "$STAVE_GOLDEN" = off ]; then
# lay_one TEXT WANT: compares the two dumps of TEXT; WANT is `any`, `accept`, or `refuse`. Sets
# lay_r to `equal`, `refused`, `missing` (no stage0 dump), or `differs`, and prints each difference.
lay_one() {
  lay_b="${1%.*}"
  lay_x=$(cat "$lay_b.layout1.exit" 2>/dev/null || echo none)
  if [ ! -s "$lay_b.layout0" ]; then
    echo "stage1-be-gate: layout: stage0 wrote no dump for $1"
    fail=1
    lay_r=missing
    return 0
  fi
  lay_h=$(head -n 1 "$lay_b.layout0")
  case "$lay_h" in
    refused*)
      lay_why=$(head -n 1 "$lay_b.layout1.err" 2>/dev/null | sed "s|^$1:\([0-9]*\):[0-9]*: error: |refused error \1: |; s|^$1:\([0-9]*\): verify: |refused verify \1: |")
      if [ "$2" != accept ] && [ "$lay_x" = 1 ] && [ "$lay_h" = "$lay_why" ]; then
        lay_r=refused
        return 0
      fi
      echo "stage1-be-gate: layout: differs: $1: stage0 \`$lay_h\`, betool exit $lay_x \`$lay_why\` (expected: $2)"
      ;;
    *)
      if [ "$2" != refuse ] && [ "$lay_x" = 0 ] && cmp -s "$lay_b.layout0" "$lay_b.layout1"; then
        lay_r=equal
        return 0
      fi
      if [ "$lay_diffs" -lt 50 ]; then
        echo "stage1-be-gate: layout: differs: $1 (betool exit $lay_x, expected: $2; < stage0, > stage1)"
        diff "$lay_b.layout0" "$lay_b.layout1" | grep '^[<>]' | head -n 6 | cut -c1-300
        if [ -s "$lay_b.layout1.err" ]; then echo "  stderr: $(head -c 300 "$lay_b.layout1.err" | tr '\n' ' ')"; fi
      fi
      ;;
  esac
  lay_diffs=$((lay_diffs + 1))
  fail=1
  lay_r=differs
}

for lay_t in $TARGETS; do
  for lay_m in debug:ir release:opt; do
    lay_n=0
    lay_eq=0
    lay_ref=0
    for lay_f in $(corpus_texts "$lay_t" "${lay_m%%:*}" "${lay_m#*:}"); do
      lay_one "$lay_f" any
      case "$lay_r" in
        refused) lay_ref=$((lay_ref + 1)) ;;
        equal | differs)
          lay_n=$((lay_n + 1))
          echo "${lay_f%.*}.layout0" >> "$lay_dir/compared.txt"
          if [ "$lay_r" = equal ]; then lay_eq=$((lay_eq + 1)); fi
          ;;
      esac
    done
    echo "stage1-be-gate: layout: $lay_t ${lay_m%%:*}: $lay_n compared, $lay_eq equal, $lay_ref refused by both"
    lay_all=$((lay_all + lay_n))
    lay_all_eq=$((lay_all_eq + lay_eq))
    lay_all_ref=$((lay_all_ref + lay_ref))
  done
done
if [ -s "$lay_dir/compared.txt" ]; then
  lay_types=$(xargs cat < "$lay_dir/compared.txt" | grep -c '^t[0-9]' || true)
else
  lay_types=0
fi
for lay_w in accept refuse; do
  for lay_f in "$lay_fixed/$lay_w"/*.ir; do
    lay_one "$lay_f" "$lay_w"
    if [ "$lay_w" = accept ]; then
      lay_fa=$((lay_fa + 1))
      if [ "$lay_r" = equal ]; then lay_fa_eq=$((lay_fa_eq + 1)); fi
    else
      lay_fr=$((lay_fr + 1))
      if [ "$lay_r" = refused ]; then lay_fr_eq=$((lay_fr_eq + 1)); fi
    fi
  done
done
lay_s4=$(date +%s)
echo "stage1-be-gate: layout: fixed texts: $lay_fa accepted texts compared, $lay_fa_eq equal; $lay_fr refused texts, $lay_fr_eq refused by both for the same reason"
echo "stage1-be-gate: layout: $((lay_all + lay_fa)) compared, $((lay_all_eq + lay_fa_eq)) equal"
echo "stage1-be-gate: layout: corpus: $lay_all compared, $lay_all_eq equal, $lay_all_ref refused by both, $lay_types type lines compared; $lay_diffs differences in all"
echo "stage1-be-gate: layout: time: stage0 dump build $((lay_s1 - lay_s0)) s, stage0 dump $((lay_s2 - lay_s1)) s, stage1 dump $((lay_s3 - lay_s2)) s, compare $((lay_s4 - lay_s3)) s"
else
if [ -f "$OUT/roots.txt" ]; then
  awk -v root="$ROOT/" -v w="$OUT/w/" '
    FILENAME == ARGV[1] { r = $2; if (index(r, root) == 1) r = substr(r, length(root) + 1); roots[$1] = r; next }
    {
      p = $0; rel = p; if (index(rel, w) == 1) rel = substr(rel, length(w) + 1)
      split(rel, a, "/"); id = a[1]; tm = a[2]; lvl = a[3]; sub(/\.txt$/, "", lvl)
      n = split(tm, b, "-"); mode = b[n]; tgt = substr(tm, 1, length(tm) - length(mode) - 1)
      rpath = (id in roots) ? roots[id] : id
      printf "%s %s %s %s/%s/%s/%s\n", tgt, mode, p, tgt, mode, rpath, lvl
    }' "$OUT/roots.txt" "$lay_dir/texts.txt" > "$lay_dir/keys.txt"
else
  awk -v w="$OUT/w/" '
    {
      p = $0; rel = p; if (index(rel, w) == 1) rel = substr(rel, length(w) + 1)
      split(rel, a, "/"); id = a[1]; tm = a[2]; lvl = a[3]; sub(/\.txt$/, "", lvl)
      n = split(tm, b, "-"); mode = b[n]; tgt = substr(tm, 1, length(tm) - length(mode) - 1)
      printf "%s %s %s %s/%s/%s/%s\n", tgt, mode, p, tgt, mode, id, lvl
    }' "$lay_dir/texts.txt" > "$lay_dir/keys.txt"
fi
lay_norm_err() {
  awk -v old="$1" -v rep="$2" '
    { while ((idx = index($0, old)) > 0) $0 = substr($0, 1, idx - 1) rep substr($0, idx + length(old)); print }' "$3" > "$4"
}
lay_manifest="$lay_dir/manifest.tmp"
golden_manifest_init "$lay_manifest"
: > "$lay_dir/add.list"
lay_transcript="$lay_dir/transcript.txt"
: > "$lay_transcript"
for lay_t in $TARGETS; do
  for lay_m in debug release; do
    lay_n=0
    lay_eq=0
    lay_ref=0
    awk -v t="$lay_t" -v m="$lay_m" '$1 == t && $2 == m { print $3, $4 }' "$lay_dir/keys.txt" > "$lay_dir/cur.txt"
    while read -r lay_f lay_key; do
      [ -n "$lay_f" ] || continue
      lay_b="${lay_f%.*}"
      lay_x=$(cat "$lay_b.layout1.exit" 2>/dev/null || echo none)
      if [ "$lay_x" = 0 ] && [ -s "$lay_b.layout1" ]; then
        lay_n=$((lay_n + 1))
        lay_eq=$((lay_eq + 1))
        echo "$lay_b.layout1" >> "$lay_dir/compared.txt"
        printf '%s\t%s\n' "$lay_key.layout1" "$lay_b.layout1" >> "$lay_dir/add.list"
        printf 'accept %s exit=0\n' "$lay_key" >> "$lay_transcript"
      elif [ "$lay_x" = 1 ]; then
        lay_ref=$((lay_ref + 1))
        lay_norm_err "$lay_f" "$lay_key" "$lay_b.layout1.err" "$lay_b.layout1.err.norm"
        printf '%s\t%s\n' "$lay_key.err" "$lay_b.layout1.err.norm" >> "$lay_dir/add.list"
        printf 'refuse %s exit=1 %s\n' "$lay_key" "$(head -n 1 "$lay_b.layout1.err.norm")" >> "$lay_transcript"
      else
        if [ "$lay_diffs" -lt 50 ]; then
          echo "stage1-be-gate: layout: unexpected exit $lay_x or empty output for $lay_f ($lay_key)"
        fi
        lay_diffs=$((lay_diffs + 1))
        fail=1
      fi
    done < "$lay_dir/cur.txt"
    echo "stage1-be-gate: layout: $lay_t $lay_m: $lay_n accepted, $lay_ref refused"
    lay_all=$((lay_all + lay_n))
    lay_all_eq=$((lay_all_eq + lay_eq))
    lay_all_ref=$((lay_all_ref + lay_ref))
  done
done
if [ -s "$lay_dir/compared.txt" ]; then
  lay_types=$(xargs cat < "$lay_dir/compared.txt" | grep -c '^t[0-9]' || true)
else
  lay_types=0
fi
for lay_w in accept refuse; do
  for lay_f in "$lay_fixed/$lay_w"/*.ir; do
    [ -f "$lay_f" ] || continue
    lay_b="${lay_f%.*}"
    lay_base=$(basename "$lay_f" .ir)
    lay_key="fixed/$lay_w/$lay_base"
    lay_x=$(cat "$lay_b.layout1.exit" 2>/dev/null || echo none)
    if [ "$lay_w" = accept ]; then
      lay_fa=$((lay_fa + 1))
      if [ "$lay_x" = 0 ] && [ -s "$lay_b.layout1" ]; then
        lay_fa_eq=$((lay_fa_eq + 1))
        printf '%s\t%s\n' "$lay_key.layout1" "$lay_b.layout1" >> "$lay_dir/add.list"
        printf 'accept %s exit=0\n' "$lay_key" >> "$lay_transcript"
      else
        echo "stage1-be-gate: layout: fixed accept $lay_base exited $lay_x (expected 0 with non-empty output)"
        lay_diffs=$((lay_diffs + 1))
        fail=1
      fi
    else
      lay_fr=$((lay_fr + 1))
      if [ "$lay_x" = 1 ]; then
        lay_fr_eq=$((lay_fr_eq + 1))
        lay_norm_err "$lay_f" "$lay_key.ir" "$lay_b.layout1.err" "$lay_b.layout1.err.norm"
        printf '%s\t%s\n' "$lay_key.err" "$lay_b.layout1.err.norm" >> "$lay_dir/add.list"
        printf 'refuse %s exit=1 %s\n' "$lay_key" "$(head -n 1 "$lay_b.layout1.err.norm")" >> "$lay_transcript"
      else
        echo "stage1-be-gate: layout: fixed refuse $lay_base exited $lay_x (expected 1)"
        lay_diffs=$((lay_diffs + 1))
        fail=1
      fi
    fi
  done
done
printf '%s\t%s\n' "transcript.txt" "$lay_transcript" >> "$lay_dir/add.list"
golden_manifest_add_list "$lay_manifest" "$lay_dir/add.list" || fail=1
if command -v be_manifest_finish >/dev/null 2>&1; then
  be_manifest_finish layout "$lay_manifest" "$OUT/roots-all.txt" "$OUT/roots.txt" "$TARGETS" "debug release" "fixed/accept/ fixed/refuse/" "transcript.txt" || fail=1
else
  golden_manifest_finish be layout.sha "$lay_manifest" || fail=1
fi
lay_s4=$(date +%s)
echo "stage1-be-gate: layout: fixed texts: $lay_fa accepted ($lay_fa_eq valid); $lay_fr refused ($lay_fr_eq exit 1)"
echo "stage1-be-gate: layout: $((lay_all + lay_fa)) checked, $((lay_all_eq + lay_fa_eq)) accepted"
echo "stage1-be-gate: layout: corpus: $lay_all accepted, $lay_all_ref refused, $lay_types type lines; $lay_diffs failures"
echo "stage1-be-gate: layout: time: stage1 dump $((lay_s3 - lay_s2)) s, golden $((lay_s4 - lay_s3)) s"
fi
if [ "$lay_all" = 0 ]; then
  echo "stage1-be-gate: layout: 0 corpus texts compared"
  fail=1
elif [ "${BE_N:-1}" -eq 1 ]; then
  if [ "$lay_all" -lt "$lay_min_compared" ]; then
    echo "stage1-be-gate: layout: $lay_all corpus texts compared, fewer than the floor $lay_min_compared"
    fail=1
  fi
  if [ "$lay_types" -lt "$lay_min_types" ]; then
    echo "stage1-be-gate: layout: $lay_types type lines compared, fewer than the floor $lay_min_types"
    fail=1
  fi
fi
if [ "${BE_K:-1}" -eq 1 ]; then
  if [ "$lay_fa_eq" -lt "$lay_min_fixed_accept" ]; then
    echo "stage1-be-gate: layout: $lay_fa_eq fixed texts equal, fewer than the floor $lay_min_fixed_accept"
    fail=1
  fi
  if [ "$lay_fr_eq" -lt "$lay_min_fixed_refuse" ]; then
    echo "stage1-be-gate: layout: $lay_fr_eq fixed texts refused by both, fewer than the floor $lay_min_fixed_refuse"
    fail=1
  fi
fi
