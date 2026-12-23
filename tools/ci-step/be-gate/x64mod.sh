# Gate of the x86-64 module level (stage1/x64/src/module.stv, stubs.stv, softfma.stv,
# stage1/be/src/link.stv), sourced by stage1-be-gate.sh. Inputs: every corpus text T.txt of
# x86_64-linux, debug (`ir`) and release (`opt`), and the fixed texts of
# tools/ci-step/be-gate/x64mod-texts (what the corpus lacks: the trap fallback, a unit-tuple and
# refused `main`s, soft FMA and its absence, static, string, and site-file shapes, two spellings
# of one site file, instance-qualified symbols, the first of two known fns, symbol collisions,
# references to fns without a body), `accept/*.ir` built by both and `refuse/*.ir` refused by
# both. For each
# input T:
#   T.objin       stage0's link input text (be-gate/lib.sh `be_objin`; the fixed texts through
#                 the same ignored test `objin_dump`);
#   T.s1.objin    `betool emit T`, its exit status in T.s1.exit, its stderr in T.s1.err;
#   T.xm0.exit    for a T stage0 wrote no link input for: the exit of `stave ir build T`, its
#                 stderr in T.xm0.err.
#
# Masking rule (the one difference allowed between the two texts): where T.s1.objin has the line
# `unsupported NAME ENTRY` (a fn whose body the function core does not build yet), the record of
# stage0's fn NAME (its `func NAME LEN` line and the `hex`, `reloc`, and `row` lines under it) and
# that line both become `masked NAME`. So the fn's name and its place among the symbols are
# compared, its length and code are not. Every other record is compared whole, line for line, at
# the same position: the options, the `file` lines, every `undef`, `rodata`, `data`, and `bss`
# record with its bytes and relocations, the `func` records of the compiler's stubs
# (`__stave_main`, `__stave_signal`, `__stave_thread_start`, `__stave_panic_fallback`,
# `__stave_fma32`, `__stave_fma64`, `_start`), a module fn's `func` record once its body is built,
# and the entry.
#
# Outcomes of a text: `equal` (stage0 built it, every record equal); `refused by both` (stage0's
# `ir build` exit 1, 2, or 3 and betool's exit 1, with the same message after `stave: ` /
# `betool: `); `fn body` (stage0 refused it for a fault in fn #N's body, and betool marks bodies
# `unsupported`; counted apart); `not built` (betool exit 2: a module-level entry not built yet,
# counted apart with its reason). Anything else is a difference: a record that differs, a refusal
# on one side only or for another reason, a crash. A fixed `accept` text must be equal, a fixed
# `refuse` text refused by both.
#
# Prints `x64mod: N compared, M equal`, the records compared and equal by kind, each difference.
# Fails on a difference, when stage0's dump did not run, below the floors (texts equal per mode,
# fixed texts, texts refused by both, and records compared per kind), and above the ceiling of
# texts not built: a refusal that turned into `not built` lowers the first, a text that newly
# answers `not built` raises the second.
if [ -z "${STAVE_GOLDEN:-}" ] || ! command -v golden_manifest_init >/dev/null 2>&1; then . "$ROOT/tools/ci-step/golden-lib.sh"; fi
. "$ROOT/tools/ci-step/be-gate/lib.sh"
xm_min_debug=507
xm_min_release=508
xm_min_fixed_accept=14
xm_min_fixed_refuse=20
xm_min_both=133
xm_max_notbuilt=0
# KIND:FLOOR, the records compared of each kind over all inputs; KIND+KIND: the sum (a module fn
# is `fn-masked` while its body is pending and `fn` once built, so their sum is the fn count;
# `fn` alone, the bodies built, only grows as lowerings land)
xm_min_kinds="option:12348 file:16380 fn+fn-masked:155273 fn:155273 str:32980 stub.main:1029 stub.signal:1017
  stub.thread:72 stub.fallback:13 stub.fma32:5 stub.fma64:5 stub.start:1029 panic-names:13 site-file:16382
  fnpath:147070 site-table:1029 pc-table:1029 stack-table:1027 reserve-table:1027 rodata:14 bss:2106 data:1280 entry:1029
  end:1029"
xm_dir="$OUT/x64mod"
xm_fixed="$xm_dir/fixed"
mkdir -p "$xm_dir"
rm -rf "$xm_fixed"
mkdir -p "$xm_fixed/accept" "$xm_fixed/refuse"
if [ "${BE_K:-1}" -eq 1 ]; then
  cp "$ROOT"/tools/ci-step/be-gate/x64mod-texts/accept/*.ir "$xm_fixed/accept/"
  cp "$ROOT"/tools/ci-step/be-gate/x64mod-texts/refuse/*.ir "$xm_fixed/refuse/"
fi

xm_s0=$(date +%s)
if [ "$STAVE_GOLDEN" = off ]; then
be_objin x86_64-linux debug ir
be_objin x86_64-linux release opt
{
  corpus_texts x86_64-linux debug ir | sed 's/^/debug /'
  corpus_texts x86_64-linux release opt | sed 's/^/release /'
  find "$xm_fixed/accept" -name '*.ir' | LC_ALL=C sort | sed 's/^/accept /'
  find "$xm_fixed/refuse" -name '*.ir' | LC_ALL=C sort | sed 's/^/refuse /'
} > "$xm_dir/inputs.txt"
grep -e '^accept ' -e '^refuse ' "$xm_dir/inputs.txt" | cut -d' ' -f2 | sed 's/\(.*\)\.ir$/\1.ir \1.objin/' > "$xm_dir/fixed-list.txt"
if ! STAVE_OBJIN_LIST="$xm_dir/fixed-list.txt" cargo test -q --locked -p stave-driver --lib objin_dump -- --ignored \
  > "$xm_dir/dump.log" 2>&1; then
  tail -n 20 "$xm_dir/dump.log"
  echo "stage1-be-gate: x64mod: the stage0 dump of the fixed texts did not run"
  fail=1
fi

# cmp.awk, with S1 and S0 set: the records of both texts, masked, read in lockstep and compared
# by position, a line at a time. Prints `R KIND EQ` per record (KIND of stage0's record, EQ 1 or
# 0) and one `D` line for the first difference.
cat > "$xm_dir/cmp.awk" <<'EOF'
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
    if (n ~ /^"__stave_str\./) return "str"
    if (n ~ /^"__stave_file\./) return "site-file"
    if (n ~ /^"__stave_fnpath\./) return "fnpath"
    if (n == "\"__stave_site_table\"") return "site-table"
    if (n == "\"__stave_pc_table\"") return "pc-table"
    if (n == "\"__stave_stack_table\"") return "stack-table"
    if (n == "\"__stave_reserve_table\"") return "reserve-table"
    if (n == "\"__stave_panic_names\"") return "panic-names"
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
  split("__stave_main __stave_signal __stave_thread_start __stave_panic_fallback __stave_fma32 __stave_fma64 _start", s, " ")
  split("main signal thread fallback fma32 fma64 start", t, " ")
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

xm_s1=$(date +%s)
# per input: betool's text; stage0's refusal where it wrote no link input; else the comparison
cut -d' ' -f2 "$xm_dir/inputs.txt" | XM_S0="$S0" XM_CMP="$xm_dir/cmp.awk" xargs -P "${STAVE_JOBS:-$(nproc)}" -n 1 sh -c '
  b="${1%.*}"
  rm -f "$b.s1.objin" "$b.s1.err" "$b.s1.exit" "$b.xm0.exit" "$b.xm0.err" "$b.xm.cmp"
  s=0
  timeout 300 "$0" emit "$1" > "$b.s1.objin" 2> "$b.s1.err" || s=$?
  echo "$s" > "$b.s1.exit"
  if [ ! -f "$b.objin" ]; then
    s=0
    timeout 300 "$XM_S0" ir build "$1" -o "$b.xm0.elf" > /dev/null 2> "$b.xm0.err" || s=$?
    echo "$s" > "$b.xm0.exit"
    rm -f "$b.xm0.elf"
  elif [ "$s" = 0 ]; then
    timeout 300 awk -v S1="$b.s1.objin" -v S0="$b.objin" -f "$XM_CMP" > "$b.xm.cmp" || echo "D the comparison did not finish" >> "$b.xm.cmp"
  fi' "$BETOOL"
xm_s2=$(date +%s)

: > "$xm_dir/records.txt"
: > "$xm_dir/notbuilt.txt"
xm_n_debug=0
xm_n_release=0
xm_eq=0
xm_both=0
xm_body=0
xm_nb=0
xm_fa=0
xm_fr=0
xm_msg() {
  head -n 1 "$1" 2>/dev/null | sed -e 's/^stave: //' -e 's/^betool: //'
}
while read -r xm_set xm_f; do
  xm_b="${xm_f%.*}"
  xm_x=$(cat "$xm_b.s1.exit" 2>/dev/null || echo none)
  xm_r=differs
  xm_why=""
  if [ -f "$xm_b.objin" ]; then
    case "$xm_x" in
      0)
        grep '^R ' "$xm_b.xm.cmp" >> "$xm_dir/records.txt" 2>/dev/null || true
        if [ ! -f "$xm_b.xm.cmp" ]; then
          xm_why="no comparison"
        elif grep -q -e '^D ' -e '^R [^ ]* 0$' "$xm_b.xm.cmp"; then
          xm_why=$(grep '^D ' "$xm_b.xm.cmp" | head -n 1 | cut -c3-)
        elif grep -q '^R ' "$xm_b.xm.cmp"; then
          xm_r=equal
        else
          xm_why="no record compared"
        fi
        ;;
      2) xm_r=notbuilt ;;
      *) xm_why="stage0 built it, betool exit $xm_x: $(xm_msg "$xm_b.s1.err")" ;;
    esac
  else
    xm_x0=$(cat "$xm_b.xm0.exit" 2>/dev/null || echo none)
    xm_m0=$(xm_msg "$xm_b.xm0.err")
    case "$xm_x0:$xm_x" in
      [123]:1)
        if [ "$xm_m0" = "$(xm_msg "$xm_b.s1.err")" ]; then
          xm_r=both
        else
          xm_why="refused for another reason: stage0 \`$xm_m0\` betool \`$(xm_msg "$xm_b.s1.err")\`"
        fi
        ;;
      [23]:0)
        if printf '%s\n' "$xm_m0" | grep -q ' in fn #' && ! printf '%s\n' "$xm_m0" | grep -q 'reference to fn' &&
          grep -q '^unsupported ' "$xm_b.s1.objin"; then
          xm_r=body
        else
          xm_why="stage0 exit $xm_x0 \`$xm_m0\`, betool built it"
        fi
        ;;
      [123]:2) xm_r=notbuilt ;;
      0:*) xm_why="stage0 \`ir build\` built it but the dump wrote nothing" ;;
      *) xm_why="stage0 exit $xm_x0 \`$xm_m0\`, betool exit $xm_x \`$(xm_msg "$xm_b.s1.err")\`" ;;
    esac
  fi
  case "$xm_set:$xm_r" in
    debug:equal) xm_n_debug=$((xm_n_debug + 1)) ;;
    release:equal) xm_n_release=$((xm_n_release + 1)) ;;
    accept:equal) xm_fa=$((xm_fa + 1)) ;;
    refuse:both) xm_fr=$((xm_fr + 1)) ;;
    debug:* | release:* | *:differs) ;;
    *)
      xm_why="a fixed \`$xm_set\` text is \`$xm_r\`"
      xm_r=differs
      ;;
  esac
  case "$xm_r" in
    equal) xm_eq=$((xm_eq + 1)) ;;
    both) xm_both=$((xm_both + 1)) ;;
    body) xm_body=$((xm_body + 1)) ;;
    notbuilt)
      xm_nb=$((xm_nb + 1))
      xm_msg "$xm_b.s1.err" >> "$xm_dir/notbuilt.txt"
      ;;
    differs)
      echo "stage1-be-gate: x64mod: $xm_f: $xm_why"
      fail=1
      ;;
  esac
done < "$xm_dir/inputs.txt"
xm_s3=$(date +%s)
xm_n=$(grep -c . "$xm_dir/inputs.txt")
echo "stage1-be-gate: x64mod: $xm_n compared, $xm_eq equal (debug $xm_n_debug, release $xm_n_release, fixed $xm_fa); refused by both $xm_both (fixed $xm_fr); refused by stage0 in a fn body betool marks $xm_body; not built $xm_nb; $((xm_s1 - xm_s0)) s stage0 dump, $((xm_s2 - xm_s1)) s betool, $((xm_s3 - xm_s2)) s summary"
else
{
  corpus_texts x86_64-linux debug ir | sed 's/^/debug /'
  corpus_texts x86_64-linux release opt | sed 's/^/release /'
  find "$xm_fixed/accept" -name '*.ir' | LC_ALL=C sort | sed 's/^/accept /'
  find "$xm_fixed/refuse" -name '*.ir' | LC_ALL=C sort | sed 's/^/refuse /'
} > "$xm_dir/inputs.txt"
cat > "$xm_dir/count.awk" <<'EOF'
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
    if (n ~ /^"__stave_str\./) return "str"
    if (n ~ /^"__stave_file\./) return "site-file"
    if (n ~ /^"__stave_fnpath\./) return "fnpath"
    if (n == "\"__stave_site_table\"") return "site-table"
    if (n == "\"__stave_pc_table\"") return "pc-table"
    if (n == "\"__stave_stack_table\"") return "stack-table"
    if (n == "\"__stave_reserve_table\"") return "reserve-table"
    if (n == "\"__stave_panic_names\"") return "panic-names"
    return "rodata"
  }
  return "option"
}
BEGIN {
  split("__stave_main __stave_signal __stave_thread_start __stave_panic_fallback __stave_fma32 __stave_fma64 _start", s, " ")
  split("main signal thread fallback fma32 fma64 start", t, " ")
  for (i in s) STUB["\"" s[i] "\""] = t[i]
}
/^(hex|reloc|row) / { next }
{ print "R " kind($0) " 1" }
EOF
xm_s1=$(date +%s)
cut -d' ' -f2 "$xm_dir/inputs.txt" | XM_CNT="$xm_dir/count.awk" XM_REUSE="${be_obj_ran:-0}" xargs -P "${STAVE_JOBS:-$(nproc)}" -n 1 sh -c '
  b="${1%.*}"
  rm -f "$b.s1.objin" "$b.s1.err" "$b.s1.exit" "$b.xm.cmp"
  if [ "$XM_REUSE" = 1 ] && [ -f "$b.build.exit" ]; then
    s=$(cat "$b.build.exit")
    printf "%s\n" "$s" > "$b.s1.exit"
    [ -f "$b.build.err" ] && cp "$b.build.err" "$b.s1.err" || : > "$b.s1.err"
    if [ "$s" = 0 ] && [ -s "$b.objin" ]; then
      ln -f "$b.objin" "$b.s1.objin" 2>/dev/null || cp "$b.objin" "$b.s1.objin"
      awk -f "$XM_CNT" "$b.s1.objin" > "$b.xm.cmp"
    fi
    exit 0
  fi
  s=0
  timeout 300 "$0" emit "$1" > "$b.s1.objin" 2> "$b.s1.err" || s=$?
  echo "$s" > "$b.s1.exit"
  if [ "$s" = 0 ]; then
    awk -f "$XM_CNT" "$b.s1.objin" > "$b.xm.cmp"
  fi' "$BETOOL"
xm_s2=$(date +%s)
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
    }' "$OUT/roots.txt" "$xm_dir/inputs.txt" > "$xm_dir/keys.txt"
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
    }' "$xm_dir/inputs.txt" > "$xm_dir/keys.txt"
fi
xm_manifest="$xm_dir/manifest.tmp"
golden_manifest_init "$xm_manifest"
: > "$xm_dir/add.list"
: > "$xm_dir/records.txt"
: > "$xm_dir/notbuilt.txt"
xm_n_debug=0
xm_n_release=0
xm_eq=0
xm_both=0
xm_nb=0
xm_fa=0
xm_fr=0
xm_msg() {
  head -n 1 "$1" 2>/dev/null | sed -e 's/^stave: //' -e 's/^betool: //'
}
while read -r xm_set xm_f xm_key; do
  [ -n "$xm_f" ] || continue
  xm_b="${xm_f%.*}"
  xm_x=$(cat "$xm_b.s1.exit" 2>/dev/null || echo none)
  case "$xm_set:$xm_x" in
    accept:0)
      if [ ! -s "$xm_b.s1.objin" ] || grep -q '^unsupported ' "$xm_b.s1.objin"; then
        echo "stage1-be-gate: x64mod: $xm_f: fixed accept empty or unsupported"
        fail=1
      else
        grep '^R ' "$xm_b.xm.cmp" >> "$xm_dir/records.txt" 2>/dev/null || true
        xm_fa=$((xm_fa + 1))
        xm_eq=$((xm_eq + 1))
        printf '%s\t%s\n' "$xm_key.s1.objin" "$xm_b.s1.objin" >> "$xm_dir/add.list"
      fi
      ;;
    refuse:1)
      xm_fr=$((xm_fr + 1))
      xm_both=$((xm_both + 1))
      awk -v old="$xm_f" -v rep="$xm_key.ir" '
        { while ((idx = index($0, old)) > 0) $0 = substr($0, 1, idx - 1) rep substr($0, idx + length(old)); print }' "$xm_b.s1.err" > "$xm_b.s1.err.norm"
      printf '%s\t%s\n' "$xm_key.err" "$xm_b.s1.err.norm" >> "$xm_dir/add.list"
      ;;
    debug:0 | release:0)
      if [ ! -s "$xm_b.s1.objin" ]; then
        echo "stage1-be-gate: x64mod: $xm_f: empty objin on exit 0"
        fail=1
      else
        grep '^R ' "$xm_b.xm.cmp" >> "$xm_dir/records.txt" 2>/dev/null || true
        if [ "$xm_set" = debug ]; then xm_n_debug=$((xm_n_debug + 1)); else xm_n_release=$((xm_n_release + 1)); fi
        xm_eq=$((xm_eq + 1))
        printf '%s\t%s\n' "$xm_key.s1.objin" "$xm_b.s1.objin" >> "$xm_dir/add.list"
      fi
      ;;
    debug:1 | release:1)
      xm_both=$((xm_both + 1))
      awk -v old="$xm_f" -v rep="$xm_key" '
        { while ((idx = index($0, old)) > 0) $0 = substr($0, 1, idx - 1) rep substr($0, idx + length(old)); print }' "$xm_b.s1.err" > "$xm_b.s1.err.norm"
      printf '%s\t%s\n' "$xm_key.err" "$xm_b.s1.err.norm" >> "$xm_dir/add.list"
      ;;
    debug:2 | release:2)
      xm_nb=$((xm_nb + 1))
      xm_msg "$xm_b.s1.err" >> "$xm_dir/notbuilt.txt"
      ;;
    *)
      echo "stage1-be-gate: x64mod: $xm_f ($xm_set): betool exit $xm_x: $(xm_msg "$xm_b.s1.err")"
      fail=1
      ;;
  esac
done < "$xm_dir/keys.txt"
golden_manifest_add_list "$xm_manifest" "$xm_dir/add.list" || fail=1
if command -v be_manifest_finish >/dev/null 2>&1; then
  be_manifest_finish x64mod "$xm_manifest" "$OUT/roots-all.txt" "$OUT/roots.txt" "x86_64-linux" "debug release" "fixed/accept/ fixed/refuse/" "" || fail=1
else
  golden_manifest_finish be x64mod.sha "$xm_manifest" || fail=1
fi
xm_s3=$(date +%s)
xm_n=$(grep -c . "$xm_dir/inputs.txt")
echo "stage1-be-gate: x64mod: $xm_n checked, $xm_eq built (debug $xm_n_debug, release $xm_n_release, fixed $xm_fa); refused $xm_both (fixed $xm_fr); not built $xm_nb; $((xm_s2 - xm_s1)) s betool, $((xm_s3 - xm_s2)) s golden"
fi
awk '{ n[$2]++; e[$2] += $3 } END { for (k in n) print k, n[k], e[k] }' "$xm_dir/records.txt" | sort > "$xm_dir/kinds.txt"
echo "stage1-be-gate: x64mod: records (kind compared equal): $(tr '\n' ';' < "$xm_dir/kinds.txt" | sed 's/;$//; s/;/; /g')"
if [ -s "$xm_dir/notbuilt.txt" ]; then
  echo "stage1-be-gate: x64mod: not built: $(sort "$xm_dir/notbuilt.txt" | uniq -c | sed 's/^ *//' | tr '\n' ';' | sed 's/;$//; s/;/; /g')"
fi
if [ "$xm_nb" -gt "$xm_max_notbuilt" ]; then
  echo "stage1-be-gate: x64mod: not built: $xm_nb texts, the ceiling is $xm_max_notbuilt"
  fail=1
fi
if [ "${BE_N:-1}" -eq 1 ]; then
  for xm_p in "debug:$xm_n_debug:$xm_min_debug" "release:$xm_n_release:$xm_min_release" "refused by both:$xm_both:$xm_min_both"; do
    xm_w="${xm_p%%:*}"
    xm_v="${xm_p#*:}"
    if [ "${xm_v%%:*}" -lt "${xm_v#*:}" ]; then
      echo "stage1-be-gate: x64mod: $xm_w: ${xm_v%%:*} texts, the floor is ${xm_v#*:}"
      fail=1
    fi
  done
  for xm_k in $xm_min_kinds; do
    xm_c=$(awk -v k="${xm_k%%:*}" 'BEGIN { n = split(k, ks, "+"); for (i = 1; i <= n; i++) w[ks[i]] = 1 } $1 in w { s += $2 } END { print s + 0 }' "$xm_dir/kinds.txt")
    if [ "${xm_c:-0}" -lt "${xm_k#*:}" ]; then
      echo "stage1-be-gate: x64mod: ${xm_c:-0} \`${xm_k%%:*}\` records compared, the floor is ${xm_k#*:}"
      fail=1
    fi
  done
fi
if [ "${BE_K:-1}" -eq 1 ]; then
  for xm_p in "fixed accept:$xm_fa:$xm_min_fixed_accept" "fixed refuse:$xm_fr:$xm_min_fixed_refuse"; do
    xm_w="${xm_p%%:*}"
    xm_v="${xm_p#*:}"
    if [ "${xm_v%%:*}" -lt "${xm_v#*:}" ]; then
      echo "stage1-be-gate: x64mod: $xm_w: ${xm_v%%:*} texts, the floor is ${xm_v#*:}"
      fail=1
    fi
  done
fi
if [ "$xm_eq" = 0 ]; then
  echo "stage1-be-gate: x64mod: 0 compared equal"
  fail=1
fi
