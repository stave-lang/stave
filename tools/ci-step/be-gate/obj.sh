# Gate of the object writer (contracts/obj-input.md), sourced by stage1-be-gate.sh. For every corpus
# text T.txt of each target in TARGETS, debug (`ir`) and release (`opt`):
#   - stage0's `stave ir build T.txt -o T.elf`, and the link input of that build, T.objin (the
#     image just before its link, written by the ignored stave-driver test `objin_dump`);
#   - `betool link T.objin -o T.s1.elf`: equal to T.elf (`cmp`);
#   - `betool objin T.objin` (the text read and printed back): equal to T.objin.
# A text `ir build` refuses (exit 1: no `main`; 2: not implemented) is counted apart by its exit
# code, and betool does not run on it. Any other exit of `ir build`, an exit 1 for another reason,
# fewer than 507 texts compared for a target and mode, and every difference fail the gate.
obj_dir="$OUT/obj"
mkdir -p "$obj_dir"
: > "$obj_dir/texts.txt"
for obj_t in $TARGETS; do
  corpus_texts "$obj_t" debug ir >> "$obj_dir/texts.txt"
  corpus_texts "$obj_t" release opt >> "$obj_dir/texts.txt"
done
# stage0's ELF and the exit of `ir build`, per text
xargs -P "$(nproc)" -n 1 sh -c '
  b="${1%.txt}"
  rm -f "$b.elf" "$b.objin" "$b.s1.elf" "$b.rt.objin" "$b.link.err"
  s=0
  timeout 300 "$0" ir build "$1" -o "$b.elf" >/dev/null 2>"$b.build.err" || s=$?
  echo "$s" > "$b.build.exit"' "$S0" < "$obj_dir/texts.txt"
while read -r obj_f; do
  if [ "$(cat "${obj_f%.txt}.build.exit" 2>/dev/null)" = 0 ]; then echo "$obj_f ${obj_f%.txt}.objin"; fi
done < "$obj_dir/texts.txt" > "$obj_dir/dump.txt"
if ! STAVE_OBJIN_LIST="$obj_dir/dump.txt" cargo test -q --locked -p stave-driver --lib objin_dump -- --ignored \
  > "$obj_dir/dump.log" 2>&1; then
  tail -n 20 "$obj_dir/dump.log"
  fail=1
fi
cut -d' ' -f2 "$obj_dir/dump.txt" | xargs -P "$(nproc)" -n 1 sh -c '
  b="${1%.objin}"
  [ -f "$1" ] || exit 0
  timeout 300 "$0" link "$1" -o "$b.s1.elf" 2>"$b.link.err" || true
  timeout 300 "$0" objin "$1" > "$b.rt.objin" 2>>"$b.link.err" || true' "$BETOOL"

obj_all=0
obj_all_eq=0
for obj_t in $TARGETS; do
  for obj_m in debug:ir release:opt; do
    obj_n=0
    obj_eq=0
    obj_rt=0
    obj_r1=0
    obj_r2=0
    for obj_f in $(corpus_texts "$obj_t" "${obj_m%%:*}" "${obj_m#*:}"); do
      obj_b="${obj_f%.txt}"
      obj_s=$(cat "$obj_b.build.exit" 2>/dev/null || echo none)
      case "$obj_s" in
        0)
          obj_n=$((obj_n + 1))
          if [ ! -f "$obj_b.objin" ]; then
            echo "stage1-be-gate: obj: no link input for $obj_f (the dump test refused what \`ir build\` built)"
            fail=1
            continue
          fi
          if cmp -s "$obj_b.elf" "$obj_b.s1.elf"; then
            obj_eq=$((obj_eq + 1))
          else
            echo "stage1-be-gate: obj: ELF differs: $obj_b.objin $(head -c 300 "$obj_b.link.err" 2>/dev/null | tr '\n' ' ')"
            fail=1
          fi
          if cmp -s "$obj_b.objin" "$obj_b.rt.objin"; then
            obj_rt=$((obj_rt + 1))
          else
            echo "stage1-be-gate: obj: text read back differs: $obj_b.objin"
            fail=1
          fi
          ;;
        1)
          obj_r1=$((obj_r1 + 1))
          # the only input refusal a corpus text may meet: a link refusal here would hide a text
          if ! grep -q 'has no `main` line' "$obj_b.build.err" 2>/dev/null; then
            echo "stage1-be-gate: obj: stage0 \`ir build\` refused $obj_f: $(head -c 300 "$obj_b.build.err" 2>/dev/null | tr '\n' ' ')"
            fail=1
          fi
          ;;
        2) obj_r2=$((obj_r2 + 1)) ;;
        *)
          echo "stage1-be-gate: obj: stage0 \`ir build\` exit $obj_s on $obj_f: $(head -c 300 "$obj_b.build.err" 2>/dev/null | tr '\n' ' ')"
          fail=1
          ;;
      esac
    done
    echo "stage1-be-gate: obj: $obj_t ${obj_m%%:*}: $obj_n compared, $obj_eq equal, $obj_rt texts read back equal; \`ir build\` refused $obj_r1 (exit 1), $obj_r2 (exit 2)"
    # The corpus only grows: fewer texts compared is a lost corpus or a stage0 regression, not a pass.
    if [ "$obj_n" -lt 507 ]; then
      echo "stage1-be-gate: obj: $obj_t ${obj_m%%:*}: $obj_n compared, the floor is 507"
      fail=1
    fi
    obj_all=$((obj_all + obj_n))
    obj_all_eq=$((obj_all_eq + obj_eq))
  done
done
echo "stage1-be-gate: obj: $obj_all compared, $obj_all_eq equal"
