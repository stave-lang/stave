# Gate of the type layouts (stage1/be/src/layout.stv), sourced by stage1-be-gate.sh. For every
# corpus text T.txt of each target in TARGETS, debug (`ir`) and release (`opt`):
#   - T.layout0: stage0's dump, written by the ignored stave-ir test `write_layout_dumps`
#     (crates/stave-ir/tests/layout_dump.rs; one process for the whole list, the texts split over
#     the host's threads);
#   - T.layout1: `betool layout T.txt`, and its exit status in T.layout1.exit;
#   - equal when the two files are byte for byte. A text stage0's reader refuses has the dump
#     `refused`; it is equal when betool refuses it too (exit 1) and counted apart.
# Dump of a module of N types: the line `types N`, then one line per type, in id order:
#   t<i> err <msg>                       no layout (stave-ir `LayoutError` text), or
#   t<i> <shape> <size> <align> ...      with per shape:
#     scalar | fat | bytes               nothing more
#     fields  <off>:t<T> ...             per field, in field order
#     array   t<elem> <stride> <len>
#     enum    | <off>:t<T> ... | ...     `|` per variant in tag order, then its fields
#   then ` ; masks none` (`mask_steps` with `MASK_STEPS_MAX` gives no answer) or ` ; masks <n>`
#   and the steps, ` L<off>:t<T>` (a mask's lanes) or ` ?<off>=<tag>/<skip>` (if the tag is),
#   then ` ; may 0|1` (`may_hold_mask`).
# Fails below the floors (the counts of the corpus when the gate was written: texts compared,
# texts refused by both, type lines compared), when stage0's dump did not run or wrote nothing
# for a text, and on each difference.
lay_min_compared=2262
lay_min_refused=0
lay_min_types=242107
lay_dir="$OUT/layout"
mkdir -p "$lay_dir"
: > "$lay_dir/texts.txt"
for lay_t in $TARGETS; do
  corpus_texts "$lay_t" debug ir >> "$lay_dir/texts.txt"
  corpus_texts "$lay_t" release opt >> "$lay_dir/texts.txt"
done
sed 's/\.txt$//' "$lay_dir/texts.txt" | while read -r lay_b; do
  rm -f "$lay_b.layout0" "$lay_b.layout1" "$lay_b.layout1.exit" "$lay_b.layout1.err"
  echo "$lay_b.txt $lay_b.layout0"
done > "$lay_dir/list.txt"

lay_s0=$(date +%s)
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
lay_s2=$(date +%s)
xargs -P "$(nproc)" -n 1 sh -c '
  b="${1%.txt}"
  s=0
  timeout 300 "$0" layout "$1" > "$b.layout1" 2> "$b.layout1.err" || s=$?
  echo "$s" > "$b.layout1.exit"' "$BETOOL" < "$lay_dir/texts.txt"
lay_s3=$(date +%s)

lay_all=0
lay_all_eq=0
lay_all_ref=0
lay_diffs=0
: > "$lay_dir/compared.txt"
for lay_t in $TARGETS; do
  for lay_m in debug:ir release:opt; do
    lay_n=0
    lay_eq=0
    lay_ref=0
    for lay_f in $(corpus_texts "$lay_t" "${lay_m%%:*}" "${lay_m#*:}"); do
      lay_b="${lay_f%.txt}"
      lay_x=$(cat "$lay_b.layout1.exit" 2>/dev/null || echo none)
      if [ ! -s "$lay_b.layout0" ]; then
        echo "stage1-be-gate: layout: stage0 wrote no dump for $lay_f"
        fail=1
        continue
      fi
      if [ "$(head -n 1 "$lay_b.layout0")" = refused ]; then
        if [ "$lay_x" = 1 ]; then
          lay_ref=$((lay_ref + 1))
        else
          echo "stage1-be-gate: layout: stage0 refuses $lay_f, betool exit $lay_x"
          lay_diffs=$((lay_diffs + 1))
          fail=1
        fi
        continue
      fi
      lay_n=$((lay_n + 1))
      echo "$lay_b.layout0" >> "$lay_dir/compared.txt"
      if [ "$lay_x" != 0 ]; then
        echo "stage1-be-gate: layout: betool exit $lay_x on $lay_f: $(head -c 300 "$lay_b.layout1.err" 2>/dev/null | tr '\n' ' ')"
        lay_diffs=$((lay_diffs + 1))
        fail=1
      elif cmp -s "$lay_b.layout0" "$lay_b.layout1"; then
        lay_eq=$((lay_eq + 1))
      else
        lay_diffs=$((lay_diffs + 1))
        fail=1
        if [ "$lay_diffs" -le 50 ]; then
          echo "stage1-be-gate: layout: differs: $lay_f (< stage0, > stage1)"
          diff "$lay_b.layout0" "$lay_b.layout1" | grep '^[<>]' | head -n 6 | cut -c1-300
        fi
      fi
    done
    echo "stage1-be-gate: layout: $lay_t ${lay_m%%:*}: $lay_n compared, $lay_eq equal, $lay_ref refused by both"
    lay_all=$((lay_all + lay_n))
    lay_all_eq=$((lay_all_eq + lay_eq))
    lay_all_ref=$((lay_all_ref + lay_ref))
  done
done
lay_types=$(xargs cat < "$lay_dir/compared.txt" | grep -c '^t[0-9]' || true)
lay_s4=$(date +%s)
echo "stage1-be-gate: layout: $lay_all compared, $lay_all_eq equal"
echo "stage1-be-gate: layout: $lay_all_ref refused by both, $lay_diffs differences, $lay_types type lines compared"
echo "stage1-be-gate: layout: time: stage0 dump build $((lay_s1 - lay_s0)) s, stage0 dump $((lay_s2 - lay_s1)) s, stage1 dump $((lay_s3 - lay_s2)) s, compare $((lay_s4 - lay_s3)) s"
if [ "$lay_all" -lt "$lay_min_compared" ]; then
  echo "stage1-be-gate: layout: $lay_all texts compared, fewer than the floor $lay_min_compared"
  fail=1
fi
if [ "$lay_types" -lt "$lay_min_types" ]; then
  echo "stage1-be-gate: layout: $lay_types type lines compared, fewer than the floor $lay_min_types"
  fail=1
fi
if [ "$lay_all_ref" -lt "$lay_min_refused" ]; then
  echo "stage1-be-gate: layout: $lay_all_ref texts refused by both, fewer than the floor $lay_min_refused"
  fail=1
fi
