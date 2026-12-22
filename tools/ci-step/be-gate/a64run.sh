# Gate of AArch64 programs at run time, sourced by stage1-be-gate.sh. Every single-file run test
# under tests/conformance (`STDOUT`, `STDERR-CONTAINS` or `EXIT`; no `CHECK-ONLY`, `PARSE-ONLY` or
# `RESOURCE-LIMIT`, whose limits are the target's; no `TARGET`, or one of them `aarch64-linux`;
# `ARGS` none or `--release`; not the runner's `_selftest` fixtures) with a corpus text of
# aarch64-linux in its mode (`ir` debug, `opt` release) is emitted and linked by `betool` and run
# (on AArch64 Linux itself, else under qemu-aarch64) in its directory with stdin /dev/null, as
# `stave test` runs it; it must meet every expectation of its annotations
# (contracts/conformance-annotations.md). A text the back end does not build yet (`betool emit`
# exit 2, or an `unsupported` fn) or refuses (exit 1, as unit a64mod records) is counted and not
# run; any other emit or link failure fails.
# A case listed in be-gate/a64run-known.txt (`PATH REASON`, PATH from the repository root) is
# expected to fail; one that passes fails the gate until its line goes.
. "$ROOT/tools/ci-step/be-gate/a64_lib.sh"
ar_floor=460
ar_dir="$OUT/a64run"
rm -rf "$ar_dir"
mkdir -p "$ar_dir/c"
if a64_probe_runner; then
  # a64mod, run earlier in this invocation, left each text's link input beside it
  ar_reuse=0
  for ar_u in ${run_units:-}; do
    if [ "$ar_u" = "${u:-}" ]; then break; fi
    if [ "$ar_u" = a64mod ]; then ar_reuse=1; fi
  done
  # cases.txt: KEY TEXT SRC STDOUT EXIT (STDOUT `-` when not annotated); skipped.txt: REASON SRC
  awk -v conf="$ROOT/tests/conformance/" -v w="$OUT/w" -v cases="$ar_dir/cases.txt" -v skipped="$ar_dir/skipped.txt" '
    function skip(why) { print why, rel > skipped }
    index($2, conf) == 1 && $2 ~ /\.stv$/ && $2 !~ /\/(gpu|_selftest)\// {
      src = $2; rel = substr(src, length(conf) - length("tests/conformance/") + 1)
      dir = src; sub(/\/[^\/]*$/, "", dir)
      out = "-"; rc = 0; run = 0; only = 0; lim = 0; neg = 0; nt = 0; a64 = 0; args = ""
      while ((getline l < src) > 0) {
        if (l ~ /\/\/~ (NOLOC )?ERROR /) neg = 1
        if (l !~ /^[ \t]*\/\/~ /) continue
        sub(/^[ \t]*\/\/~ /, "", l); sub(/[ \t\r]+$/, "", l)
        d = l; sub(/ .*/, "", d); v = l; if (!sub(/^[^ ]+ /, "", v)) v = ""
        if (d == "STDOUT") { out = dir "/" v; run = 1 }
        else if (d == "EXIT") { rc = v + 0; run = 1 }
        else if (d == "STDERR-CONTAINS") run = 1
        else if (d == "TARGET") { nt++; if (v == "aarch64-linux") a64 = 1 }
        else if (d == "ARGS") args = v
        else if (d == "CHECK-ONLY" || d == "PARSE-ONLY") only = 1
        else if (d == "RESOURCE-LIMIT") lim = 1
      }
      close(src)
      if (neg || only || !run) next
      if (lim) { skip("resource-limit"); next }
      if (nt > 0 && !a64) { skip("target"); next }
      if (args == "") { mode = "debug"; lvl = "ir" }
      else if (args == "--release") { mode = "release"; lvl = "opt" }
      else { skip("args"); next }
      txt = w "/" $1 "/aarch64-linux-" mode "/" lvl ".txt"
      if ((getline l < txt) <= 0) { skip("no-text"); next }
      close(txt)
      print $1 "-" mode, txt, src, out, rc > cases
    }' "$OUT/roots.txt"
  touch "$ar_dir/cases.txt" "$ar_dir/skipped.txt"
  cat > "$ar_dir/contains.awk" <<'EOF'
BEGIN { while ((getline l < errf) > 0) e = e l "\n"; close(errf) }
/^[ \t]*\/\/~ STDERR-CONTAINS "/ {
  s = $0; sub(/^[ \t]*\/\/~ STDERR-CONTAINS "/, "", s); sub(/"[ \t\r]*$/, "", s)
  t = ""
  for (i = 1; i <= length(s); i++) {
    c = substr(s, i, 1)
    if (c == "\\" && i < length(s)) {
      i++; c = substr(s, i, 1)
      if (c == "n") c = "\n"; else if (c == "t") c = "\t"
    }
    t = t c
  }
  if (index(e, t) == 0) { print "stderr lacks \"" s "\""; bad = 1; exit }
}
END { exit bad }
EOF
  cat > "$ar_dir/job.sh" <<'EOF'
# job.sh KEY TEXT SRC STDOUT EXIT: writes c/KEY.res, `pass`, `notbuilt WHY`, `refused WHY`, or `fail WHY`.
b="$AR_DIR/c/$1"
res() { echo "$*" > "$b.res"; exit 0; }
obj="${2%.*}.s1.objin"
err="${2%.*}.s1.err"
s=$(cat "${2%.*}.s1.exit" 2>/dev/null || echo none)
if [ "$AR_REUSE" != 1 ] || [ "$s" = none ]; then
  obj="$b.objin"
  err="$b.emit.err"
  s=0
  timeout 300 "$AR_BETOOL" emit "$2" > "$obj" 2> "$err" || s=$?
fi
case "$s" in
  0) ;;
  1) res "refused $(head -n 1 "$err" | sed 's/^betool: //' | cut -c1-160)" ;;
  2) res "notbuilt $(head -n 1 "$err" | sed 's/^betool: //' | cut -c1-160)" ;;
  *) res "fail emit exit $s: $(head -n 1 "$err" | cut -c1-160)" ;;
esac
grep -q '^unsupported ' "$obj" && res "notbuilt unsupported $(grep -m 1 '^unsupported ' "$obj" | cut -d' ' -f3-)"
timeout 300 "$AR_BETOOL" link "$obj" -o "$b.elf" > "$b.link.err" 2>&1 || res "fail link: $(head -n 1 "$b.link.err" | cut -c1-160)"
s=0
cd "$(dirname "$3")" && timeout 300 $AR_EXEC "$b.elf" < /dev/null > "$b.out" 2> "$b.err" || s=$?
[ "$s" = "$5" ] || res "fail exit $s, want $5: $(head -n 1 "$b.err" | cut -c1-160)"
if [ "$4" != - ] && ! cmp -s "$4" "$b.out"; then res "fail stdout differs from $(basename "$4")"; fi
why=$(awk -v errf="$b.err" -f "$AR_DIR/contains.awk" "$3") || res "fail $why"
# a failing case keeps its ELF and link input for a rerun by hand
rm -f "$b.elf" "$b.objin"
res pass
EOF
  ar_s0=$(date +%s)
  AR_DIR="$ar_dir" AR_BETOOL="$BETOOL" AR_EXEC="$a64_exec" AR_REUSE="$ar_reuse" \
    xargs -P "${STAVE_JOBS:-$(nproc)}" -L 1 sh "$ar_dir/job.sh" < "$ar_dir/cases.txt" || true
  ar_s1=$(date +%s)
  ar_known="$ROOT/tools/ci-step/be-gate/a64run-known.txt"
  ar_rlen=$((${#ROOT} + 2))
  ar_pass=0
  ar_fail=0
  ar_kn=0
  ar_nb=0
  : > "$ar_dir/notbuilt.txt"
  while read -r ar_key ar_txt ar_src ar_out ar_rc; do
    ar_rel=$(printf '%s\n' "$ar_src" | cut -c"$ar_rlen"-)
    ar_res=$(cat "$ar_dir/c/$ar_key.res" 2>/dev/null || echo "fail no result")
    ar_isk=0
    if [ -f "$ar_known" ] && grep -q "^$ar_rel " "$ar_known"; then ar_isk=1; fi
    case "$ar_res" in
      pass)
        ar_pass=$((ar_pass + 1))
        if [ "$ar_isk" = 1 ]; then
          echo "stage1-be-gate: a64run: $ar_rel ($ar_key) passes: remove its line from be-gate/a64run-known.txt"
          fail=1
        fi
        ;;
      notbuilt* | refused*)
        ar_nb=$((ar_nb + 1))
        echo "$ar_res" | cut -c1-100 >> "$ar_dir/notbuilt.txt"
        ;;
      *)
        if [ "$ar_isk" = 1 ]; then
          ar_kn=$((ar_kn + 1))
        else
          ar_fail=$((ar_fail + 1))
          echo "stage1-be-gate: a64run: $ar_rel ($ar_key): ${ar_res#fail }"
          fail=1
        fi
        ;;
    esac
  done < "$ar_dir/cases.txt"
  ar_skip=$(cut -d' ' -f1 "$ar_dir/skipped.txt" | LC_ALL=C sort | uniq -c | awk '{ printf "%s%s %d", (NR > 1 ? "; " : ""), $2, $1 }')
  echo "stage1-be-gate: a64run: $(wc -l < "$ar_dir/cases.txt") run tests, $ar_pass passed, $ar_fail failed, $ar_kn known failures, $ar_nb not built or refused by betool; not run: ${ar_skip:-none} (${a64_exec:-native}, $((ar_s1 - ar_s0)) s)"
  if [ -s "$ar_dir/notbuilt.txt" ]; then
    echo "stage1-be-gate: a64run: not built or refused: $(sort "$ar_dir/notbuilt.txt" | uniq -c | sort -rn | head -n 8 | sed 's/^ *//' | tr '\n' ';' | sed 's/;$//; s/;/; /g')"
  fi
  if [ "$ar_pass" -lt "$ar_floor" ]; then
    echo "stage1-be-gate: a64run: $ar_pass passed, the floor is $ar_floor"
    fail=1
  fi
fi
