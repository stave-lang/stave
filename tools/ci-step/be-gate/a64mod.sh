# Gate of the AArch64 module level (stage1/a64/src/{module,stubs}.stv, stage1/be/src/link.stv),
# sourced by stage1-be-gate.sh. Inputs: every corpus text T.txt of aarch64-linux, debug (`ir`)
# and release (`opt`), and any fixed texts under tools/ci-step/be-gate/a64mod-texts.
#
# Masking rule: where T.s1.objin has `unsupported NAME ENTRY` (a fn whose body is not built yet),
# stage0's fn NAME record (`func NAME LEN`, `hex`, `reloc`, `row`) and that line both become
# `masked NAME`. Every other record is compared line for line: options, `file`, `undef`, `rodata`,
# `data`, `bss`, `__stave_strings`, `__stave_site_strings`, `__stave_site_table`,
# `__stave_pc_table`, `__stave_stack_table`, `__stave_reserve_table`, stubs (`__stave_main`,
# `__stave_signal`, `__stave_thread_start`, `__stave_fmod`, `_start`), built fns, and entry.
if [ -z "${STAVE_GOLDEN:-}" ] || ! command -v golden_manifest_init >/dev/null 2>&1; then . "$ROOT/tools/ci-step/golden-lib.sh"; fi
. "$ROOT/tools/ci-step/be-gate/lib.sh"
am_min_debug=1
am_min_release=1
am_min_fixed_accept=0
am_min_fixed_refuse=0
am_min_both=0
am_max_notbuilt=0
am_min_kinds="option:1 file:1 fn+fn-masked:1 strings:1 site-strings:1 site-table:1 pc-table:1
  stack-table:1 reserve-table:1 stub.fmod:1 end:1"
am_dir="$OUT/a64mod"
am_fixed="$am_dir/fixed"
mkdir -p "$am_dir"
rm -rf "$am_fixed"
mkdir -p "$am_fixed/accept" "$am_fixed/refuse"
if [ -d "$ROOT/tools/ci-step/be-gate/a64mod-texts/accept" ]; then
  for am_p in "$ROOT"/tools/ci-step/be-gate/a64mod-texts/accept/*.ir; do
    [ -f "$am_p" ] || continue
    cp "$am_p" "$am_fixed/accept/"
  done
fi
if [ -d "$ROOT/tools/ci-step/be-gate/a64mod-texts/refuse" ]; then
  for am_p in "$ROOT"/tools/ci-step/be-gate/a64mod-texts/refuse/*.ir; do
    [ -f "$am_p" ] || continue
    cp "$am_p" "$am_fixed/refuse/"
  done
fi

am_s0=$(date +%s)
if [ "$STAVE_GOLDEN" = off ]; then
be_objin aarch64-linux debug ir
be_objin aarch64-linux release opt
{
  corpus_texts aarch64-linux debug ir | sed 's/^/debug /'
  corpus_texts aarch64-linux release opt | sed 's/^/release /'
  find "$am_fixed/accept" -name '*.ir' | LC_ALL=C sort | sed 's/^/accept /'
  find "$am_fixed/refuse" -name '*.ir' | LC_ALL=C sort | sed 's/^/refuse /'
} > "$am_dir/inputs.txt"
grep -e '^accept ' -e '^refuse ' "$am_dir/inputs.txt" | cut -d' ' -f2 | sed 's/\(.*\)\.ir$/\1.ir \1.objin/' > "$am_dir/fixed-list.txt" || true
if [ -s "$am_dir/fixed-list.txt" ]; then
  if ! STAVE_OBJIN_LIST="$am_dir/fixed-list.txt" cargo test -q --locked -p stave-driver --lib objin_dump -- --ignored \
    > "$am_dir/dump.log" 2>&1; then
    tail -n 20 "$am_dir/dump.log"
    echo "stage1-be-gate: a64mod: the stage0 dump of the fixed texts did not run"
    fail=1
  fi
fi

cat > "$am_dir/cmp.awk" <<'EOF'
function qname(s,   i, c, out) {
  i = index(s, "\"")
  if (i == 0) return ""
  out = "\""
  for (i = i + 1; i <= length(s); i++) {
    c = substr(s, i, 1)
    out = out c
    if (c == "\\") { i++; out = out substr(s, i, 1); continue }
    if (c == "\"") break
  }
  return out
}
function kind(h,   w, n) {
  split(h, w, " ")
  if (w[1] == "masked") return "fn-masked"
  if (w[1] == "file" || w[1] == "entry" || w[1] == "end" || w[1] == "undef" || w[1] == "data" || w[1] == "bss") return w[1]
  n = qname(h)
  if (w[1] == "func") return (n in STUB) ? "stub." STUB[n] : "fn"
  if (w[1] == "rodata") {
    if (n == "\"__stave_strings\"") return "strings"
    if (n == "\"__stave_site_strings\"") return "site-strings"
    if (n == "\"__stave_site_table\"") return "site-table"
    if (n == "\"__stave_pc_table\"") return "pc-table"
    if (n == "\"__stave_stack_table\"") return "stack-table"
    if (n == "\"__stave_reserve_table\"") return "reserve-table"
    return "rodata"
  }
  return "option"
}
function cont(l) { return l != EOFM && l ~ /^(hex|reloc|row) / }
function rd_a(   l) {
  if ((getline l < S1) <= 0) return EOFM
  if (l ~ /^unsupported /) return "masked " qname(l)
  return l
}
function rd_b(   l) {
  while ((getline l < S0) > 0) {
    if (skipb && cont(l)) continue
    skipb = 0
    if (l ~ /^func / && (qname(l) in PEND)) { skipb = 1; return "masked " qname(l) }
    return l
  }
  return EOFM
}
function differ(x, y) {
  if (eq) { eq = 0; dj = j; da = x; db = y }
}
BEGIN {
  EOFM = "\001"
  split("__stave_main __stave_signal __stave_thread_start __stave_fmod _start", s, " ")
  split("main signal thread fmod start", t, " ")
  for (i in s) STUB["\"" s[i] "\""] = t[i]
  while ((getline l < S1) > 0) if (l ~ /^unsupported /) PEND[qname(l)] = 1
  close(S1)
  a = rd_a(); b = rd_b(); i = 0; shown = 0
  while (a != EOFM || b != EOFM) {
    i++
    k = kind(b != EOFM ? b : a)
    eq = 1; j = 1
    if (a != b) differ(a, b)
    a = (a == EOFM) ? EOFM : rd_a()
    b = (b == EOFM) ? EOFM : rd_b()
    while (cont(a) || cont(b)) {
      j++
      if (cont(a) && cont(b)) { if (a != b) differ(a, b); a = rd_a(); b = rd_b() }
      else if (cont(a)) { differ(a, "(no line)"); a = rd_a() }
      else { differ("(no line)", b); b = rd_b() }
    }
    print "R " k " " eq
    if (!eq && !shown) {
      shown = 1
      print "D record " i " (" k "), line " dj " of it: stage0 `" substr(db, 1, 160) "` betool `" substr(da, 1, 160) "`"
    }
  }
}
EOF

am_s1=$(date +%s)
cut -d' ' -f2 "$am_dir/inputs.txt" | AM_S0="$S0" AM_CMP="$am_dir/cmp.awk" xargs -P "${STAVE_JOBS:-$(nproc)}" -n 1 sh -c '
  b="${1%.*}"
  rm -f "$b.s1.objin" "$b.s1.err" "$b.s1.exit" "$b.am0.exit" "$b.am0.err" "$b.am.cmp"
  s=0
  timeout 300 "$0" emit "$1" > "$b.s1.objin" 2> "$b.s1.err" || s=$?
  echo "$s" > "$b.s1.exit"
  if [ ! -f "$b.objin" ]; then
    s=0
    timeout 300 "$AM_S0" ir build "$1" -o "$b.am0.elf" > /dev/null 2> "$b.am0.err" || s=$?
    echo "$s" > "$b.am0.exit"
    rm -f "$b.am0.elf"
  elif [ "$s" = 0 ]; then
    timeout 300 awk -v S1="$b.s1.objin" -v S0="$b.objin" -f "$AM_CMP" > "$b.am.cmp" || echo "D the comparison did not finish" >> "$b.am.cmp"
  fi' "$BETOOL"
am_s2=$(date +%s)

: > "$am_dir/records.txt"
: > "$am_dir/notbuilt.txt"
am_n_debug=0
am_n_release=0
am_eq=0
am_both=0
am_body=0
am_nb=0
am_fa=0
am_fr=0
am_msg() {
  head -n 1 "$1" 2>/dev/null | sed -e 's/^stave: //' -e 's/^betool: //'
}
while read -r am_set am_f; do
  am_b="${am_f%.*}"
  am_x=$(cat "$am_b.s1.exit" 2>/dev/null || echo none)
  am_r=differs
  am_why=""
  if [ -f "$am_b.objin" ]; then
    case "$am_x" in
      0)
        grep '^R ' "$am_b.am.cmp" >> "$am_dir/records.txt" 2>/dev/null || true
        if [ ! -f "$am_b.am.cmp" ]; then
          am_why="no comparison"
        elif grep -q -e '^D ' -e '^R [^ ]* 0$' "$am_b.am.cmp"; then
          am_why=$(grep '^D ' "$am_b.am.cmp" | head -n 1 | cut -c3-)
        elif grep -q '^R ' "$am_b.am.cmp"; then
          am_r=equal
        else
          am_why="no record compared"
        fi
        ;;
      2) am_r=notbuilt ;;
      *) am_why="stage0 built it, betool exit $am_x: $(am_msg "$am_b.s1.err")" ;;
    esac
  else
    am_x0=$(cat "$am_b.am0.exit" 2>/dev/null || echo none)
    am_m0=$(am_msg "$am_b.am0.err")
    case "$am_x0:$am_x" in
      [123]:1)
        if [ "$am_m0" = "$(am_msg "$am_b.s1.err")" ]; then
          am_r=both
        else
          am_why="refused for another reason: stage0 \`$am_m0\` betool \`$(am_msg "$am_b.s1.err")\`"
        fi
        ;;
      [23]:0)
        if printf '%s\n' "$am_m0" | grep -q ' in fn #' && ! printf '%s\n' "$am_m0" | grep -q 'reference to fn' &&
          grep -q '^unsupported ' "$am_b.s1.objin"; then
          am_r=body
        else
          am_why="stage0 exit $am_x0 \`$am_m0\`, betool built it"
        fi
        ;;
      [123]:2) am_r=notbuilt ;;
      0:*) am_why="stage0 \`ir build\` built it but the dump wrote nothing" ;;
      *) am_why="stage0 exit $am_x0 \`$am_m0\`, betool exit $am_x \`$(am_msg "$am_b.s1.err")\`" ;;
    esac
  fi
  case "$am_set:$am_r" in
    debug:equal) am_n_debug=$((am_n_debug + 1)) ;;
    release:equal) am_n_release=$((am_n_release + 1)) ;;
    accept:equal) am_fa=$((am_fa + 1)) ;;
    refuse:both) am_fr=$((am_fr + 1)) ;;
    debug:* | release:* | *:differs) ;;
    *)
      am_why="a fixed \`$am_set\` text is \`$am_r\`"
      am_r=differs
      ;;
  esac
  case "$am_r" in
    equal) am_eq=$((am_eq + 1)) ;;
    both) am_both=$((am_both + 1)) ;;
    body) am_body=$((am_body + 1)) ;;
    notbuilt)
      am_nb=$((am_nb + 1))
      am_msg "$am_b.s1.err" >> "$am_dir/notbuilt.txt"
      ;;
    differs)
      echo "stage1-be-gate: a64mod: $am_f: $am_why"
      fail=1
      ;;
  esac
done < "$am_dir/inputs.txt"
am_s3=$(date +%s)
am_n=$(grep -c . "$am_dir/inputs.txt" || true)
echo "stage1-be-gate: a64mod: $am_n compared, $am_eq equal (debug $am_n_debug, release $am_n_release, fixed $am_fa); refused by both $am_both (fixed $am_fr); refused by stage0 in a fn body betool marks $am_body; not built $am_nb; $((am_s1 - am_s0)) s stage0 dump, $((am_s2 - am_s1)) s betool, $((am_s3 - am_s2)) s summary"
else
{
  corpus_texts aarch64-linux debug ir | sed 's/^/debug /'
  corpus_texts aarch64-linux release opt | sed 's/^/release /'
  find "$am_fixed/accept" -name '*.ir' | LC_ALL=C sort | sed 's/^/accept /'
  find "$am_fixed/refuse" -name '*.ir' | LC_ALL=C sort | sed 's/^/refuse /'
} > "$am_dir/inputs.txt"
cat > "$am_dir/count.awk" <<'EOF'
function qname(s,   i, c, out) {
  i = index(s, "\"")
  if (i == 0) return ""
  out = "\""
  for (i = i + 1; i <= length(s); i++) {
    c = substr(s, i, 1)
    out = out c
    if (c == "\\") { i++; out = out substr(s, i, 1); continue }
    if (c == "\"") break
  }
  return out
}
function kind(h,   w, n) {
  split(h, w, " ")
  if (w[1] == "unsupported") return "fn-masked"
  if (w[1] == "file" || w[1] == "entry" || w[1] == "end" || w[1] == "undef" || w[1] == "data" || w[1] == "bss") return w[1]
  n = qname(h)
  if (w[1] == "func") return (n in STUB) ? "stub." STUB[n] : "fn"
  if (w[1] == "rodata") {
    if (n == "\"__stave_strings\"") return "strings"
    if (n == "\"__stave_site_strings\"") return "site-strings"
    if (n == "\"__stave_site_table\"") return "site-table"
    if (n == "\"__stave_pc_table\"") return "pc-table"
    if (n == "\"__stave_stack_table\"") return "stack-table"
    if (n == "\"__stave_reserve_table\"") return "reserve-table"
    return "rodata"
  }
  return "option"
}
BEGIN {
  split("__stave_main __stave_signal __stave_thread_start __stave_fmod _start", s, " ")
  split("main signal thread fmod start", t, " ")
  for (i in s) STUB["\"" s[i] "\""] = t[i]
}
/^(hex|reloc|row) / { next }
{ print "R " kind($0) " 1" }
EOF
am_s1=$(date +%s)
cut -d' ' -f2 "$am_dir/inputs.txt" | AM_CNT="$am_dir/count.awk" xargs -P "${STAVE_JOBS:-$(nproc)}" -n 1 sh -c '
  b="${1%.*}"
  rm -f "$b.s1.objin" "$b.s1.err" "$b.s1.exit" "$b.am.cmp"
  s=0
  timeout 300 "$0" emit "$1" > "$b.s1.objin" 2> "$b.s1.err" || s=$?
  echo "$s" > "$b.s1.exit"
  if [ "$s" = 0 ]; then
    awk -f "$AM_CNT" "$b.s1.objin" > "$b.am.cmp"
  fi' "$BETOOL"
am_s2=$(date +%s)
if [ -f "$OUT/roots.txt" ]; then
  awk -v root="$ROOT/" -v w="$OUT/w/" '
    FILENAME == ARGV[1] { r = $2; if (index(r, root) == 1) r = substr(r, length(root) + 1); roots[$1] = r; next }
    {
      set = $1; p = $2
      if (set == "debug" || set == "release") {
        rel = p; if (index(rel, w) == 1) rel = substr(rel, length(w) + 1)
        split(rel, a, "/"); id = a[1]; tm = a[2]; lvl = a[3]; sub(/\.txt$/, "", lvl)
        n = split(tm, b, "-"); mode = b[n]; tgt = substr(tm, 1, length(tm) - length(mode) - 1)
        rpath = (id in roots) ? roots[id] : id
        key = tgt "/" mode "/" rpath "/" lvl
      } else {
        m = split(p, c, "/"); fname = c[m]; sub(/\.ir$/, "", fname)
        key = "fixed/" set "/" fname
      }
      print set, p, key
    }' "$OUT/roots.txt" "$am_dir/inputs.txt" > "$am_dir/keys.txt"
else
  awk -v w="$OUT/w/" '
    {
      set = $1; p = $2
      if (set == "debug" || set == "release") {
        rel = p; if (index(rel, w) == 1) rel = substr(rel, length(w) + 1)
        split(rel, a, "/"); id = a[1]; tm = a[2]; lvl = a[3]; sub(/\.txt$/, "", lvl)
        n = split(tm, b, "-"); mode = b[n]; tgt = substr(tm, 1, length(tm) - length(mode) - 1)
        key = tgt "/" mode "/" id "/" lvl
      } else {
        m = split(p, c, "/"); fname = c[m]; sub(/\.ir$/, "", fname)
        key = "fixed/" set "/" fname
      }
      print set, p, key
    }' "$am_dir/inputs.txt" > "$am_dir/keys.txt"
fi
am_manifest="$am_dir/manifest.tmp"
golden_manifest_init "$am_manifest"
: > "$am_dir/add.list"
: > "$am_dir/records.txt"
: > "$am_dir/notbuilt.txt"
am_n_debug=0
am_n_release=0
am_eq=0
am_both=0
am_nb=0
am_fa=0
am_fr=0
am_msg() {
  head -n 1 "$1" 2>/dev/null | sed -e 's/^stave: //' -e 's/^betool: //'
}
while read -r am_set am_f am_key; do
  [ -n "$am_f" ] || continue
  am_b="${am_f%.*}"
  am_x=$(cat "$am_b.s1.exit" 2>/dev/null || echo none)
  case "$am_set:$am_x" in
    accept:0)
      if [ ! -s "$am_b.s1.objin" ] || grep -q '^unsupported ' "$am_b.s1.objin"; then
        echo "stage1-be-gate: a64mod: $am_f: fixed accept empty or unsupported"
        fail=1
      else
        grep '^R ' "$am_b.am.cmp" >> "$am_dir/records.txt" 2>/dev/null || true
        am_fa=$((am_fa + 1))
        am_eq=$((am_eq + 1))
        printf '%s\t%s\n' "$am_key.s1.objin" "$am_b.s1.objin" >> "$am_dir/add.list"
      fi
      ;;
    refuse:1)
      am_fr=$((am_fr + 1))
      am_both=$((am_both + 1))
      awk -v old="$am_f" -v rep="$am_key.ir" '
        { while ((idx = index($0, old)) > 0) $0 = substr($0, 1, idx - 1) rep substr($0, idx + length(old)); print }' "$am_b.s1.err" > "$am_b.s1.err.norm"
      printf '%s\t%s\n' "$am_key.err" "$am_b.s1.err.norm" >> "$am_dir/add.list"
      ;;
    debug:0 | release:0)
      if [ ! -s "$am_b.s1.objin" ]; then
        echo "stage1-be-gate: a64mod: $am_f: empty objin on exit 0"
        fail=1
      else
        grep '^R ' "$am_b.am.cmp" >> "$am_dir/records.txt" 2>/dev/null || true
        if [ "$am_set" = debug ]; then am_n_debug=$((am_n_debug + 1)); else am_n_release=$((am_n_release + 1)); fi
        am_eq=$((am_eq + 1))
        printf '%s\t%s\n' "$am_key.s1.objin" "$am_b.s1.objin" >> "$am_dir/add.list"
      fi
      ;;
    debug:1 | release:1)
      am_both=$((am_both + 1))
      awk -v old="$am_f" -v rep="$am_key" '
        { while ((idx = index($0, old)) > 0) $0 = substr($0, 1, idx - 1) rep substr($0, idx + length(old)); print }' "$am_b.s1.err" > "$am_b.s1.err.norm"
      printf '%s\t%s\n' "$am_key.err" "$am_b.s1.err.norm" >> "$am_dir/add.list"
      ;;
    debug:2 | release:2)
      am_nb=$((am_nb + 1))
      am_msg "$am_b.s1.err" >> "$am_dir/notbuilt.txt"
      ;;
    *)
      echo "stage1-be-gate: a64mod: $am_f ($am_set): betool exit $am_x: $(am_msg "$am_b.s1.err")"
      fail=1
      ;;
  esac
done < "$am_dir/keys.txt"
golden_manifest_add_list "$am_manifest" "$am_dir/add.list" || fail=1
golden_manifest_finish be a64mod.sha "$am_manifest" || fail=1
am_s3=$(date +%s)
am_n=$(grep -c . "$am_dir/inputs.txt" || true)
echo "stage1-be-gate: a64mod: $am_n checked, $am_eq built (debug $am_n_debug, release $am_n_release, fixed $am_fa); refused $am_both (fixed $am_fr); not built $am_nb; $((am_s2 - am_s1)) s betool, $((am_s3 - am_s2)) s golden"
fi
awk '{ n[$2]++; e[$2] += $3 } END { for (k in n) print k, n[k], e[k] }' "$am_dir/records.txt" | sort > "$am_dir/kinds.txt"
echo "stage1-be-gate: a64mod: records (kind compared equal): $(tr '\n' ';' < "$am_dir/kinds.txt" | sed 's/;$//; s/;/; /g')"
if [ -s "$am_dir/notbuilt.txt" ]; then
  echo "stage1-be-gate: a64mod: not built: $(sort "$am_dir/notbuilt.txt" | uniq -c | sed 's/^ *//' | tr '\n' ';' | sed 's/;$//; s/;/; /g')"
fi
if [ "$am_nb" -gt "$am_max_notbuilt" ]; then
  echo "stage1-be-gate: a64mod: not built: $am_nb texts, the ceiling is $am_max_notbuilt"
  fail=1
fi
for am_p in "debug:$am_n_debug:$am_min_debug" "release:$am_n_release:$am_min_release" "fixed accept:$am_fa:$am_min_fixed_accept" "fixed refuse:$am_fr:$am_min_fixed_refuse" "refused by both:$am_both:$am_min_both"; do
  am_w="${am_p%%:*}"
  am_v="${am_p#*:}"
  if [ "${am_v%%:*}" -lt "${am_v#*:}" ]; then
    echo "stage1-be-gate: a64mod: $am_w: ${am_v%%:*} texts, the floor is ${am_v#*:}"
    fail=1
  fi
done
for am_k in $am_min_kinds; do
  am_c=$(awk -v k="${am_k%%:*}" 'BEGIN { n = split(k, ks, "+"); for (i = 1; i <= n; i++) w[ks[i]] = 1 } $1 in w { s += $2 } END { print s + 0 }' "$am_dir/kinds.txt")
  if [ "${am_c:-0}" -lt "${am_k#*:}" ]; then
    echo "stage1-be-gate: a64mod: ${am_c:-0} \`${am_k%%:*}\` records compared, the floor is ${am_k#*:}"
    fail=1
  fi
done
if [ "$am_eq" = 0 ]; then
  echo "stage1-be-gate: a64mod: 0 compared equal"
  fail=1
fi
