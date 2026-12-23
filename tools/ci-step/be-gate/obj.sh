# Gate of the object writer (contracts/obj-input.md), sourced by stage1-be-gate.sh. For every corpus
# text T.txt of each target in TARGETS, debug (`ir`) and release (`opt`):
#   - stage0's `stave ir build T.txt -o T.elf`, and the link input of that build, T.objin (the
#     image just before its link, written by the ignored stave-driver test `objin_dump`);
#   - `betool link T.objin -o T.s1.elf`: equal to T.elf (`cmp`);
#   - `betool objin T.objin` (the text read and printed back): equal to T.objin.
# A text `ir build` refuses (exit 1: no `main`; 2: not implemented) is counted apart by its exit
# code, and betool does not run on it. Any other exit of `ir build`, an exit 1 for another reason,
# fewer than 507 texts compared for a target and mode, and every difference fail the gate.
if [ -z "${STAVE_GOLDEN:-}" ] || ! command -v golden_manifest_init >/dev/null 2>&1; then . "$ROOT/tools/ci-step/golden-lib.sh"; fi
obj_dir="$OUT/obj"
mkdir -p "$obj_dir"
: > "$obj_dir/texts.txt"
for obj_t in $TARGETS; do
  corpus_texts "$obj_t" debug ir >> "$obj_dir/texts.txt"
  corpus_texts "$obj_t" release opt >> "$obj_dir/texts.txt"
done
if [ "$STAVE_GOLDEN" = off ]; then
# stage0's ELF and the exit of `ir build`, per text
xargs -P "${STAVE_JOBS:-$(nproc)}" -n 1 sh -c '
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
cut -d' ' -f2 "$obj_dir/dump.txt" | xargs -P "${STAVE_JOBS:-$(nproc)}" -n 1 sh -c '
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
else
xargs -P "${STAVE_JOBS:-$(nproc)}" -n 1 sh -c '
  b="${1%.txt}"
  rm -f "$b.elf" "$b.objin" "$b.s1.elf" "$b.rt.objin" "$b.link.err" "$b.build.err" "$b.build.exit" "$b.link.exit" "$b.objin.exit"
  s=0
  timeout 300 "$0" emit "$1" > "$b.objin" 2> "$b.build.err" || s=$?
  echo "$s" > "$b.build.exit"
  if [ "$s" = 0 ] && [ -s "$b.objin" ]; then
    ls=0; timeout 300 "$0" link "$b.objin" -o "$b.s1.elf" 2>"$b.link.err" || ls=$?
    echo "$ls" > "$b.link.exit"
    os=0; timeout 300 "$0" objin "$b.objin" > "$b.rt.objin" 2>>"$b.link.err" || os=$?
    echo "$os" > "$b.objin.exit"
  else
    rm -f "$b.objin"
  fi' "$BETOOL" < "$obj_dir/texts.txt"

if [ -f "$OUT/roots.txt" ]; then
  awk -v root="$ROOT/" -v w="$OUT/w/" '
    FILENAME == ARGV[1] { r = $2; if (index(r, root) == 1) r = substr(r, length(root) + 1); roots[$1] = r; next }
    {
      p = $0; rel = p; if (index(rel, w) == 1) rel = substr(rel, length(w) + 1)
      split(rel, a, "/"); id = a[1]; tm = a[2]; lvl = a[3]; sub(/\.txt$/, "", lvl)
      n = split(tm, b, "-"); mode = b[n]; tgt = substr(tm, 1, length(tm) - length(mode) - 1)
      rpath = (id in roots) ? roots[id] : id
      printf "%s %s %s %s/%s/%s/%s\n", tgt, mode, p, tgt, mode, rpath, lvl
    }' "$OUT/roots.txt" "$obj_dir/texts.txt" > "$obj_dir/keys.txt"
else
  awk -v w="$OUT/w/" '
    {
      p = $0; rel = p; if (index(rel, w) == 1) rel = substr(rel, length(w) + 1)
      split(rel, a, "/"); id = a[1]; tm = a[2]; lvl = a[3]; sub(/\.txt$/, "", lvl)
      n = split(tm, b, "-"); mode = b[n]; tgt = substr(tm, 1, length(tm) - length(mode) - 1)
      printf "%s %s %s %s/%s/%s/%s\n", tgt, mode, p, tgt, mode, id, lvl
    }' "$obj_dir/texts.txt" > "$obj_dir/keys.txt"
fi

obj_manifest="$obj_dir/manifest.tmp"
golden_manifest_init "$obj_manifest"
: > "$obj_dir/add.list"
obj_all=0
obj_all_eq=0
for obj_t in $TARGETS; do
  for obj_m in debug release; do
    obj_n=0
    obj_eq=0
    obj_rt=0
    obj_r1=0
    obj_r2=0
    awk -v t="$obj_t" -v m="$obj_m" '$1 == t && $2 == m { print $3, $4 }' "$obj_dir/keys.txt" > "$obj_dir/cur.txt"
    while read -r obj_f obj_key; do
      [ -n "$obj_f" ] || continue
      obj_b="${obj_f%.txt}"
      obj_s=$(cat "$obj_b.build.exit" 2>/dev/null || echo none)
      case "$obj_s" in
        0)
          obj_n=$((obj_n + 1))
          obj_ls=$(cat "$obj_b.link.exit" 2>/dev/null || echo none)
          obj_os=$(cat "$obj_b.objin.exit" 2>/dev/null || echo none)
          if [ "$obj_ls" = 0 ] && [ -f "$obj_b.s1.elf" ]; then
            obj_eq=$((obj_eq + 1))
            printf '%s\t%s\n' "$obj_key.s1.elf" "$obj_b.s1.elf" >> "$obj_dir/add.list"
          else
            echo "stage1-be-gate: obj: \`betool link\` exit $obj_ls on $obj_b.objin $(head -c 300 "$obj_b.link.err" 2>/dev/null | tr '\n' ' ')"
            fail=1
          fi
          if [ "$obj_os" = 0 ] && cmp -s "$obj_b.objin" "$obj_b.rt.objin"; then
            obj_rt=$((obj_rt + 1))
            printf '%s\t%s\n' "$obj_key.rt.objin" "$obj_b.rt.objin" >> "$obj_dir/add.list"
          else
            echo "stage1-be-gate: obj: text read back differs (exit $obj_os): $obj_b.objin"
            fail=1
          fi
          ;;
        1)
          obj_r1=$((obj_r1 + 1))
          ;;
        2)
          obj_r2=$((obj_r2 + 1))
          case "$obj_t" in
            x86_64*)
              echo "stage1-be-gate: obj: \`betool emit\` exit 2 on $obj_f: $(head -c 300 "$obj_b.build.err" 2>/dev/null | tr '\n' ' ')"
              fail=1
              ;;
          esac
          ;;
        *)
          echo "stage1-be-gate: obj: \`betool emit\` exit $obj_s on $obj_f: $(head -c 300 "$obj_b.build.err" 2>/dev/null | tr '\n' ' ')"
          fail=1
          ;;
      esac
    done < "$obj_dir/cur.txt"
    echo "stage1-be-gate: obj: $obj_t $obj_m: $obj_n linked, $obj_eq ELF ok, $obj_rt texts read back equal; \`betool emit\` refused $obj_r1 (exit 1), $obj_r2 (exit 2)"
    if [ "${BE_N:-1}" -eq 1 ]; then
      case "$obj_t" in
        x86_64*)
          if [ "$obj_n" -lt 507 ]; then
            echo "stage1-be-gate: obj: $obj_t $obj_m: $obj_n linked, the floor is 507"
            fail=1
          fi
          ;;
      esac
    fi
    obj_all=$((obj_all + obj_n))
    obj_all_eq=$((obj_all_eq + obj_eq))
  done
done
if [ "$obj_all" = 0 ]; then
  echo "stage1-be-gate: obj: 0 texts linked"
  fail=1
fi
golden_manifest_add_list "$obj_manifest" "$obj_dir/add.list" || fail=1
if command -v be_manifest_finish >/dev/null 2>&1; then
  be_manifest_finish obj "$obj_manifest" "$OUT/roots-all.txt" "$OUT/roots.txt" "$TARGETS" "debug release" "" "" || fail=1
else
  golden_manifest_finish be obj.sha "$obj_manifest" || fail=1
fi
be_obj_ran=1
echo "stage1-be-gate: obj: $obj_all linked, $obj_all_eq ELF ok"
fi
