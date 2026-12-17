# Gate of the stack bound (stage1/be/src/stack.stv) and, on the same texts, of `stage1 ir emit`
# (part `emit`, at the end), sourced by stage1-be-gate.sh.
#
# Inputs: the bound reads the stack section, which only emit-form texts hold (the corpus texts of
# stage1-be-gate.sh are gate form, contracts/checked-ir.md). So this gate makes its own corpus
# from the same roots (corpus_roots), per target in TARGETS, one job per (root, target, mode), in
# parallel:
#   $OUT/stack/w/N/TARGET-debug/ir.txt      `ir emit ROOT --target TARGET` (level checked)
#   $OUT/stack/w/N/TARGET-release/opt.txt   `ir emit ROOT --release --target TARGET` (kept as
#                                           emit.txt), then `ir opt` (level opt: the module code
#                                           generation compiles, as `ir build` of that text does)
# with the exit status of `ir emit` in emit.exit next to them.
# A root `ir emit` refuses (exit 1 or 2) has no text; any other status of either command fails the
# gate. STAVE_STACK_CORPUS=keep reuses the texts an earlier run left (they are stage0's: valid
# until stage0, std, or a root changes).
#
# For every text T.txt:
#   - T.uses and T.stack0: stage0's dump (crates/stave-driver/tests/stack_dump.rs, the ignored
#     test `write_stack_dumps`; one process for the whole list), which compiles T as `ir build`
#     does and checks that the driver's own build gives the same report;
#   - T.stack1: `betool stack T.txt T.uses` (exit status in T.stack1.exit);
#   - equal when T.stack0 and T.stack1 are byte for byte.
# INPUT part (T.uses), what code generation reports: `uses <F>`, then per fn in id order
# `<frame> <traps 0|1> <symbol 0|1>` (stage0 `StackUse`, and whether the image has a symbol
# for the fn).
# OUTPUT part (T.stack0, T.stack1):
#   fns <F> nodes <N>
#   members <k> g<x>..                      call-graph nodes on a cycle of the bound's graph
#   slots <k>, then per reserve-table slot: slot <s> f<fn> <reserve>
#   main <depth> <acyclic>
#   threads <k>, then per thread start fn:  thread f<fn> <depth> <acyclic> starts g<x>..
#   alt <depth>                             the panic report's stack
#   signal <depth>                          the signal handler's stack
#   table <default> <main> <rows>, then per stack-table row: row f<fn> <bytes>
#   rtable <word>..                         the reserve table
# A depth is its bytes or `!rec:<at>`, `!cycle:<at>`, `!fnvalue:<at>`, `!foreign:<at>`,
# `!incomplete` (`<at>`: `g<node>` or `f<fn>`, a fn with no call-graph node); an acyclic bound
# its bytes or `-`. A text stage0 does not build has the dump `refused <reason>` and an empty
# T.uses: `nomain` and `nostack` are equal when betool refuses too (exit 1, counted apart);
# `codegen unsupported: ..` of a fn without a body (an extern import: stage0 links no C) is
# counted apart, at most stk_max_unbuilt texts (stage1 has no code generation to give the INPUT
# part); any other reason fails the gate.
# Fails below the floors (the counts of the corpus when the gate was written: texts compared, fns
# in them, texts refused by both, and the shapes the compared dumps hold), above the ceiling of
# texts not built, when stage0's dump did not build, run, or write a file for a text, and on each
# difference.
if [ -z "${STAVE_GOLDEN:-}" ] || ! command -v golden_manifest_init >/dev/null 2>&1; then . "$ROOT/tools/ci-step/golden-lib.sh"; fi
stk_min_compared=2112
stk_min_fns=323070
stk_min_refused=4
stk_max_unbuilt=30
# texts with members, slots, threads, table rows, unbounded mains, mains with an acyclic bound
stk_min_shapes="84 162 230 230 82 80"
stk_dir="$OUT/stack"
stk_w="$stk_dir/w"
mkdir -p "$stk_dir"
if [ "$STAVE_GOLDEN" = off ]; then
stk_c0=$(date +%s)
if [ "${STAVE_STACK_CORPUS:-}" = keep ] && [ -d "$stk_w" ] && [ -f "$stk_dir/result.txt" ]; then
  echo "stage1-be-gate: stack: corpus of an earlier run kept"
else
  rm -rf "$stk_w"
  mkdir -p "$stk_w"
  corpus_roots "$stk_dir" | grep -v -E '/tests/conformance/gpu(/|$)' | awk -v ts="$TARGETS" '{ n = split(ts, t, " "); for (i = 1; i <= n; i++) {
    print NR, t[i], "debug", $0; print NR, t[i], "release", $0 } }' > "$stk_dir/jobs.txt"
  xargs -P "$(nproc)" -L 1 sh -c '
    s0="$0"; d="$1/$2/$3-$4"; root="$5"
    mkdir -p "$d"
    s=0
    if [ "$4" = debug ]; then
      timeout 300 "$s0" ir emit "$root" --target "$3" -o "$d/ir.txt" > /dev/null 2> "$d/emit.err" || s=$?
      echo "$s" > "$d/emit.exit"
      [ "$s" = 0 ] || rm -f "$d/ir.txt"
    else
      timeout 300 "$s0" ir emit "$root" --release --target "$3" -o "$d/emit.txt" > /dev/null 2> "$d/emit.err" || s=$?
      echo "$s" > "$d/emit.exit"
      if [ "$s" = 0 ]; then
        timeout 300 "$s0" ir opt "$d/emit.txt" > "$d/opt.txt" 2> "$d/opt.err" || s=$?
        [ "$s" = 0 ] || { rm -f "$d/opt.txt"; echo "OPT $3 $4 $root: ir opt exit $s ($(head -c 300 "$d/opt.err" | tr "\n" " "))"; }
      else
        rm -f "$d/emit.txt"
      fi
    fi
    case "$s" in
      0 | 1 | 2) ;;
      *) echo "ICE $3 $4 $root: stage0 exit $s ($(tail -n 3 "$d/emit.err" | tr "\n" " " | head -c 300))" ;;
    esac' "$S0" "$stk_w" < "$stk_dir/jobs.txt" > "$stk_dir/result.txt"
fi
stk_c1=$(date +%s)
stk_bad=$(grep -c '^ICE\|^OPT' "$stk_dir/result.txt" || true)
echo "stage1-be-gate: stack: corpus from $(wc -l < "$stk_dir/jobs.txt" 2>/dev/null || echo '?') jobs, $((stk_c1 - stk_c0)) s; $stk_bad stage0 runs failed"
if [ "$stk_bad" != 0 ]; then
  grep '^ICE\|^OPT' "$stk_dir/result.txt" | head -n 20
  fail=1
fi
mkdir -p "$stk_w/fixed-nomain/x86_64-linux-debug" "$stk_w/fixed-nomain/x86_64-linux-release" \
  "$stk_w/fixed-nostack/x86_64-linux-debug" "$stk_w/fixed-nostack/x86_64-linux-release"
printf '%s\n' 'stave.ir 4 "x86_64-linux-v2" debug checked' 'node 0' 'nodes @0 0' 'fn @0 app.f() {' 'b0():' '  ret' '}' \
  > "$stk_w/fixed-nomain/x86_64-linux-debug/ir.txt"
printf '%s\n' 'stave.ir 4 "x86_64-linux-v2" release opt' 'node 0' 'nodes @0 0' 'fn @0 app.f() {' 'b0():' '  ret' '}' \
  > "$stk_w/fixed-nomain/x86_64-linux-release/opt.txt"
printf '%s\n' 'stave.ir 4 "x86_64-linux-v2" debug checked' 'main @0' 'fn @0 main.main() {' 'b0():' '  ret' '}' \
  > "$stk_w/fixed-nostack/x86_64-linux-debug/ir.txt"
printf '%s\n' 'stave.ir 4 "x86_64-linux-v2" release opt' 'main @0' 'fn @0 main.main() {' 'b0():' '  ret' '}' \
  > "$stk_w/fixed-nostack/x86_64-linux-release/opt.txt"
# stk_texts TARGET MODE: the texts of one target and mode, sorted
stk_texts() {
  if [ "$2" = debug ]; then stk_f=ir.txt; else stk_f=opt.txt; fi
  find "$stk_w" -path "*/$1-$2/$stk_f" -size +0 | LC_ALL=C sort
}
: > "$stk_dir/texts.txt"
for stk_t in $TARGETS; do
  stk_texts "$stk_t" debug >> "$stk_dir/texts.txt"
  stk_texts "$stk_t" release >> "$stk_dir/texts.txt"
done
sed 's/\.txt$//' "$stk_dir/texts.txt" | while read -r stk_b; do
  rm -f "$stk_b.uses" "$stk_b.stack0" "$stk_b.stack1" "$stk_b.stack1.exit" "$stk_b.stack1.err"
  echo "$stk_b.txt $stk_b.uses $stk_b.stack0"
done > "$stk_dir/list.txt"

stk_s0=$(date +%s)
if ! timeout 300 cargo test -q --locked -p stave-driver --test stack_dump --no-run > "$stk_dir/dump.log" 2>&1; then
  tail -n 20 "$stk_dir/dump.log"
  echo "stage1-be-gate: stack: the stage0 dump did not build"
  fail=1
fi
stk_s1=$(date +%s)
if ! STAVE_STACK_LIST="$stk_dir/list.txt" timeout 300 cargo test -q --locked -p stave-driver --test stack_dump -- \
  --ignored --exact write_stack_dumps >> "$stk_dir/dump.log" 2>&1; then
  tail -n 20 "$stk_dir/dump.log"
  echo "stage1-be-gate: stack: the stage0 dump did not run"
  fail=1
fi
stk_s2=$(date +%s)
xargs -P "$(nproc)" -n 1 sh -c '
  b="${1%.txt}"
  s=0
  timeout 300 "$0" stack "$1" "$b.uses" > "$b.stack1" 2> "$b.stack1.err" || s=$?
  echo "$s" > "$b.stack1.exit"' "$BETOOL" < "$stk_dir/texts.txt"
stk_s3=$(date +%s)

stk_all=0
stk_all_eq=0
stk_all_ref=0
stk_all_cg=0
stk_diffs=0
: > "$stk_dir/compared.txt"
for stk_t in $TARGETS; do
  for stk_m in debug release; do
    stk_n=0
    stk_eq=0
    stk_ref=0
    stk_cg=0
    for stk_f in $(stk_texts "$stk_t" "$stk_m"); do
      stk_b="${stk_f%.txt}"
      stk_x=$(cat "$stk_b.stack1.exit" 2>/dev/null || echo none)
      if [ ! -s "$stk_b.stack0" ]; then
        echo "stage1-be-gate: stack: stage0 wrote no dump for $stk_f"
        fail=1
        continue
      fi
      stk_h=$(head -n 1 "$stk_b.stack0")
      case "$stk_h" in
        "refused nomain" | "refused nostack")
          if [ "$stk_h" = "refused nomain" ]; then stk_why='no `main` line'; else stk_why='no stack section'; fi
          if [ "$stk_x" = 1 ] && grep -qF "$stk_why" "$stk_b.stack1.err"; then
            stk_ref=$((stk_ref + 1))
          else
            echo "stage1-be-gate: stack: stage0 $stk_h on $stk_f, betool exit $stk_x: $(head -c 200 "$stk_b.stack1.err" | tr '\n' ' ')"
            stk_diffs=$((stk_diffs + 1))
            fail=1
          fi
          continue
          ;;
        "refused codegen unsupported: "*" without a body (extern imports need a C linker)")
          stk_cg=$((stk_cg + 1))
          continue
          ;;
        refused*)
          echo "stage1-be-gate: stack: stage0 $(echo "$stk_h" | cut -c1-300) on $stk_f"
          stk_diffs=$((stk_diffs + 1))
          fail=1
          continue
          ;;
      esac
      stk_n=$((stk_n + 1))
      echo "$stk_b.stack0" >> "$stk_dir/compared.txt"
      if [ "$stk_x" != 0 ]; then
        echo "stage1-be-gate: stack: betool exit $stk_x on $stk_f: $(head -c 300 "$stk_b.stack1.err" 2>/dev/null | tr '\n' ' ')"
        stk_diffs=$((stk_diffs + 1))
        fail=1
      elif cmp -s "$stk_b.stack0" "$stk_b.stack1"; then
        stk_eq=$((stk_eq + 1))
      else
        stk_diffs=$((stk_diffs + 1))
        fail=1
        if [ "$stk_diffs" -le 50 ]; then
          echo "stage1-be-gate: stack: differs: $stk_f (< stage0, > stage1)"
          diff "$stk_b.stack0" "$stk_b.stack1" | grep '^[<>]' | head -n 6 | cut -c1-300
        fi
      fi
    done
    echo "stage1-be-gate: stack: $stk_t $stk_m: $stk_n compared, $stk_eq equal, $stk_ref refused by both, $stk_cg not built by stage0 (codegen unsupported)"
    stk_all=$((stk_all + stk_n))
    stk_all_eq=$((stk_all_eq + stk_eq))
    stk_all_ref=$((stk_all_ref + stk_ref))
    stk_all_cg=$((stk_all_cg + stk_cg))
  done
done
# what the compared dumps cover
xargs cat < "$stk_dir/compared.txt" > "$stk_dir/all.txt" 2>/dev/null || true
stk_fns=$(awk '$1 == "fns" { s += $2 } END { print s + 0 }' "$stk_dir/all.txt")
stk_shapes=$(awk '$1 == "members" && $2 > 0 { mem++ } $1 == "slot" { slot++ } $1 == "thread" { th++ }
  $1 == "main" && $2 ~ /^!/ { unb++ } $1 == "main" && $3 != "-" { acy++ } $1 == "row" { row++ }
  END { print mem + 0, slot + 0, th + 0, row + 0, unb + 0, acy + 0 }' "$stk_dir/all.txt")
stk_cov=$(echo "$stk_shapes" | awk '{ printf "%d with members, %d slots, %d threads, %d table rows, %d mains unbounded (%d with an acyclic bound)",
  $1, $2, $3, $4, $5, $6 }')
stk_short=$(echo "$stk_shapes $stk_min_shapes" | awk '{ for (i = 1; i <= 6; i++) if ($i < $(i + 6)) printf " %s %d < %d", i, $i, $(i + 6) }')
stk_s4=$(date +%s)
echo "stage1-be-gate: stack: $stk_all compared, $stk_all_eq equal"
echo "stage1-be-gate: stack: $stk_fns fns; $stk_cov"
echo "stage1-be-gate: stack: $stk_all_ref refused by both, $stk_all_cg not built by stage0, $stk_diffs differences"
echo "stage1-be-gate: stack: time: corpus $((stk_c1 - stk_c0)) s, stage0 dump build $((stk_s1 - stk_s0)) s, stage0 dump $((stk_s2 - stk_s1)) s, stage1 dump $((stk_s3 - stk_s2)) s, compare $((stk_s4 - stk_s3)) s"
if [ "$stk_all" -lt "$stk_min_compared" ]; then
  echo "stage1-be-gate: stack: $stk_all texts compared, fewer than the floor $stk_min_compared"
  fail=1
fi
if [ "$stk_fns" -lt "$stk_min_fns" ]; then
  echo "stage1-be-gate: stack: $stk_fns fns compared, fewer than the floor $stk_min_fns"
  fail=1
fi
if [ "$stk_all_ref" -lt "$stk_min_refused" ]; then
  echo "stage1-be-gate: stack: $stk_all_ref texts refused by both, fewer than the floor $stk_min_refused"
  fail=1
fi
if [ "$stk_all_cg" -gt "$stk_max_unbuilt" ]; then
  echo "stage1-be-gate: stack: $stk_all_cg texts not built by stage0, more than the ceiling $stk_max_unbuilt"
  fail=1
fi
if [ -n "$stk_short" ]; then
  echo "stage1-be-gate: stack: shapes below their floors (field: count < floor):$stk_short"
  fail=1
fi

# Part `emit`: `stage1 ir emit` (stage1/src/ir_emit.stv; the stack section from lw_stack) against
# stage0's `ir emit` texts of the corpus above. Jobs (root, target, mode) stage0 compiles (emit.exit
# 0): every debug job, and the release job of every root whose index (jobs.txt, first field; the
# order of corpus_roots, byte order whatever the locale) is a multiple of emt_release_every.
# Stage1 writes TARGET-MODE/s1.txt next to stage0's text (debug ir.txt, release emit.txt).
# Stage1 exit 0: the texts are compared byte for byte, and apart
#   - the gate form (every line but the stack section's): a difference fails;
#   - the stack section (`runstack`, `truncated`, `node`, `edge`, `nodes` lines):
#     - its meaning: stage0's `ir build` of stage1's text must succeed and give the bytes stage0's
#       `ir build` gives for stage0's text (where stage0's own text does not build, stage1's must
#       fail alike: same status and message); a difference fails;
#     - without a node mapping: `node` lines numbered 0, 1, .. and every `edge` end and `nodes`
#       row entry below the node count (else "malformed", which fails); the `runstack` /
#       `truncated` lines and the sequence of `nodes` row keys (the fns that have a row, in fn
#       order) equal to stage0's, else the gate fails;
#     texts whose node count equals stage0's may not drop below emt_min_same_nodes, texts equal as
#     a whole below emt_min_equal.
# Stage1 exit 2 (a program stage1 does not lower yet) is listed with its reason, and the roots it
# happens on are counted, exactly emt_unlowered of them (roots, not jobs: which roots get their
# release jobs depends on the corpus order, so a job count moves when a root is added); a refusal
# because the IR verifier rejects the lowered module fails (stage0 compiled the program, so nothing
# a front end checks is missing). Any other status fails.
# Jobs stage0 refuses (emit.exit 1 or 2) run only for the roots of be-gate/emit-rejects.txt (exactly
# emt_max_rejects): the programs stage0 rejects that stage1 accepts (exit 0: a check stage1's front
# end lacks) or does not lower (exit 2), each with the set of statuses other than 1 stage1 gives over
# the root's refused jobs. That set must equal the listed one (an empty set means the root is fixed
# or missing: remove it); exit 3 or a status outside 0..3 fails.
emt_min_compared=1336
emt_min_gate_equal=1336
emt_min_equal=0
emt_min_same_nodes=0
emt_unlowered=0
emt_release_every=4
emt_max_rejects=0
be_stage1
emt_t0=$(date +%s)
# CPU seconds of the children this shell has waited for (`times` runs in this shell, not a subshell)
emt_cpu() { awk 'END { s = 0; for (i = 1; i <= 2; i++) { split($i, a, "m"); s += a[1] * 60 + a[2] } printf "%d", s }' "$1"; }
times > "$stk_dir/emit-times0.txt"
# per job: STATUS TARGET MODE X0 X1 ROOT SEC SAME_NODES ELF | first stderr line
xargs -P "$(nproc)" -L 1 sh -c '
  s1="$0"; root_dir="$1"; w="$2"; every="$3"; s0="$4"; n="$5"; t="$6"; m="$7"; root="$8"
  d="$w/$n/$t-$m"
  rel="${root#"$root_dir"/}"
  x0=$(cat "$d/emit.exit" 2>/dev/null || echo none)
  case "$x0" in
    0) ;;
    1 | 2) echo "SKIP $t $m $x0 - $rel - - - |"; exit 0 ;;
    *) echo "OTHER $t $m $x0 - $rel - - - | no stage0 status"; exit 0 ;;
  esac
  if [ "$m" = release ] && [ $((n % every)) != 0 ]; then echo "SAMPLE $t $m $x0 - $rel - - - |"; exit 0; fi
  if [ "$m" = debug ]; then t0="$d/ir.txt"; r=""; else t0="$d/emit.txt"; r="--release"; fi
  rm -f "$d/s1.txt"
  x1=0
  timeout 300 "$s1" ir emit "$root" $r --target "$t" -o "$d/s1.txt" > /dev/null 2> "$d/s1.err" || x1=$?
  why=$(head -n 1 "$d/s1.err" | cut -c1-160)
  sec=-; same=-; elf=-
  c=OTHER
  case "$x1" in
    0)
      if cmp -s "$t0" "$d/s1.txt"; then c=EQ; same=1; else
        p="^(runstack |truncated$|node |edge |nodes )"
        g=0; grep -Ev "$p" "$t0" > "$d/g0"; grep -Ev "$p" "$d/s1.txt" > "$d/g1"; cmp -s "$d/g0" "$d/g1" || g=1
        k=0; grep -E "$p" "$t0" > "$d/k0"; grep -E "$p" "$d/s1.txt" > "$d/k1"; cmp -s "$d/k0" "$d/k1" || k=1
        if [ "$g$k" = 01 ]; then c=STACK; elif [ "$g$k" = 10 ]; then c=GATE; else c=BOTH; fi
        if [ "$k" = 1 ]; then
          sum() { awk "
            /^runstack / || /^truncated\$/ { rt = rt \$0 \";\"; next }
            /^node / { if (\$2 + 0 != n) bad = bad \"node \" \$2 \" at \" n \";\"; n++; next }
            /^edge / { ne++; ea[ne] = \$2; eb[ne] = \$3; next }
            /^nodes @/ { k = k \$2 \";\"; for (i = 3; i <= NF; i++) r[++nr] = \$i; next }
            END {
              for (i = 1; i <= ne; i++) if (ea[i] + 0 >= n || eb[i] + 0 >= n) { bad = bad \"edge \" ea[i] \" \" eb[i] \";\"; break }
              for (i = 1; i <= nr; i++) if (r[i] + 0 >= n) { bad = bad \"row entry \" r[i] \";\"; break }
              print \"rt \" rt; print \"keys \" k; print \"n \" n + 0; print \"bad \" bad
            }" "$1"; }
          sum "$d/k0" > "$d/q0"; sum "$d/k1" > "$d/q1"
          f=""
          [ "$(sed -n 1p "$d/q0")" = "$(sed -n 1p "$d/q1")" ] || f="${f}rt,"
          [ "$(sed -n 2p "$d/q0")" = "$(sed -n 2p "$d/q1")" ] || f="${f}keys,"
          [ "$(sed -n 4p "$d/q1")" = "bad " ] || f="${f}malformed,"
          sec=${f%,}; [ -n "$sec" ] || sec=-
          same=0; [ "$(sed -n 3p "$d/q0")" = "$(sed -n 3p "$d/q1")" ] && same=1
          rm -f "$d/q0" "$d/q1"
          # the meaning of the section: what stage0 builds from each text
          a=0; timeout 300 "$s0" ir build "$t0" -o "$d/e0.elf" > /dev/null 2> "$d/e0.err" || a=$?
          b=0; timeout 300 "$s0" ir build "$d/s1.txt" -o "$d/e1.elf" > /dev/null 2> "$d/e1.err" || b=$?
          if [ "$a$b" = 00 ]; then
            if cmp -s "$d/e0.elf" "$d/e1.elf"; then elf=eq; else elf=diff; fi
          elif [ "$a" = 0 ]; then elf=s1fail
          elif [ "$b" = 0 ]; then elf=s1only
          else
            grep -v "^compiled " "$d/e0.err" | sed "s|$t0|TEXT|g" > "$d/e0.n"
            grep -v "^compiled " "$d/e1.err" | sed "s|$d/s1.txt|TEXT|g" > "$d/e1.n"
            if [ "$a" = "$b" ] && cmp -s "$d/e0.n" "$d/e1.n"; then elf=unbuilt; else elf=unbuiltdiff; fi
            rm -f "$d/e0.n" "$d/e1.n"
          fi
          rm -f "$d/e0.elf" "$d/e1.elf"
        else
          same=1
        fi
        rm -f "$d/g0" "$d/g1" "$d/k0" "$d/k1"
      fi ;;
    2) c=UNLOWERED ;;
  esac
  echo "$c $t $m $x0 $x1 $rel $sec $same $elf | $why"' "$STAGE1" "$ROOT" "$stk_w" "$emt_release_every" "$S0" < "$stk_dir/jobs.txt" > "$stk_dir/emit.txt"
# the listed roots' jobs stage0 refuses
emt_rej_list="$ROOT/tools/ci-step/be-gate/emit-rejects.txt"
grep -v '^#' "$emt_rej_list" | awk 'NF { print $1 }' > "$stk_dir/emit-rej-roots.txt"
awk -v rd="$ROOT/" 'FILENAME == ARGV[1] { want[$1] = 1; next } { r = $4; if (index(r, rd) == 1) r = substr(r, length(rd) + 1); if (r in want) print }' \
  "$stk_dir/emit-rej-roots.txt" "$stk_dir/jobs.txt" > "$stk_dir/emit-rej-jobs.txt"
xargs -r -P "$(nproc)" -L 1 sh -c '
  s1="$0"; root_dir="$1"; w="$2"; n="$3"; t="$4"; m="$5"; root="$6"
  d="$w/$n/$t-$m"
  rel="${root#"$root_dir"/}"
  x0=$(cat "$d/emit.exit" 2>/dev/null || echo none)
  [ "$x0" = 0 ] && exit 0
  r=""; [ "$m" = release ] && r=--release
  x1=0
  timeout 300 "$s1" ir emit "$root" $r --target "$t" -o /dev/null > /dev/null 2> "$d/s1r.err" || x1=$?
  echo "REJ $t $m $x0 $x1 $rel | $(head -n 1 "$d/s1r.err" | cut -c1-160)"' "$STAGE1" "$ROOT" "$stk_w" < "$stk_dir/emit-rej-jobs.txt" > "$stk_dir/emit-rej.txt"
emt_t1=$(date +%s)
times > "$stk_dir/emit-times1.txt"
emt_cpu_s=$(($(emt_cpu "$stk_dir/emit-times1.txt") - $(emt_cpu "$stk_dir/emit-times0.txt")))
emt_n() { grep -c "^$1 " "$stk_dir/emit.txt" || true; }
emt_eq=$(emt_n EQ)
emt_stack=$(emt_n STACK)
emt_gate=$(emt_n GATE)
emt_both=$(emt_n BOTH)
emt_cmp=$((emt_eq + emt_stack + emt_gate + emt_both))
emt_unl=$(emt_n UNLOWERED)
emt_unl_roots=$(awk '$1 == "UNLOWERED" && !($6 in r) { r[$6] = 1; n++ } END { print n + 0 }' "$stk_dir/emit.txt")
emt_skip=$(emt_n SKIP)
emt_samp=$(emt_n SAMPLE)
emt_oth=$(emt_n OTHER)
emt_same=$(awk '($1 == "EQ" || $1 == "STACK" || $1 == "BOTH") && $8 == 1' "$stk_dir/emit.txt" | wc -l)
for emt_t in $TARGETS; do
  for emt_m in debug release; do
    emt_l=$(awk -v t="$emt_t" -v m="$emt_m" '$2 == t && $3 == m { n[$1]++ } END {
      printf "%d compared, %d equal, %d differ in the stack section only, %d outside it only, %d in both", n["EQ"] + n["STACK"] + n["GATE"] + n["BOTH"], n["EQ"], n["STACK"], n["GATE"], n["BOTH"] }' "$stk_dir/emit.txt")
    echo "stage1-be-gate: stack: emit: $emt_t $emt_m: $emt_l"
  done
done
echo "stage1-be-gate: stack: emit: $emt_eq / $emt_cmp equal; $((emt_eq + emt_stack)) / $emt_cmp equal outside the stack section; $emt_stack differ in the stack section only, $emt_gate outside it only, $emt_both in both; $emt_same with stage0's node count"
echo "stage1-be-gate: stack: emit: $emt_unl jobs of $emt_unl_roots programs not lowered by stage1 (exit 2), $emt_skip refused by stage0, $emt_samp release jobs not sampled; $((emt_t1 - emt_t0)) s, $emt_cpu_s CPU-s"
if [ "$emt_unl" != 0 ]; then
  echo "stage1-be-gate: stack: emit: not lowered by stage1, by reason:"
  grep '^UNLOWERED ' "$stk_dir/emit.txt" | sed 's/^[^|]*| //' | sort | uniq -c | sort -rn | head -n 10
fi
if [ "$((emt_gate + emt_both + emt_oth))" != 0 ]; then
  echo "stage1-be-gate: stack: emit: texts that differ outside the stack section, or statuses no rule admits:"
  grep '^GATE \|^BOTH \|^OTHER ' "$stk_dir/emit.txt" | head -n 30
  fail=1
fi
# the stack section: lines without a node mapping, and the bytes stage0 builds from it
awk '$1 == "EQ" || $1 == "STACK" || $1 == "BOTH" {
    if ($7 ~ /malformed/) print "MALFORMED " $0
    else if ($7 != "-") print "KEYS " $0
    if ($9 == "diff" || $9 == "s1fail" || $9 == "s1only" || $9 == "unbuiltdiff") print "ELF " $0
  }' "$stk_dir/emit.txt" > "$stk_dir/emit-sec.txt"
emt_sn() { grep -c "^$1 " "$stk_dir/emit-sec.txt" || true; }
emt_elfn() { awk -v e="$1" '$9 == e' "$stk_dir/emit.txt" | wc -l; }
echo "stage1-be-gate: stack: emit: stack sections: $(emt_sn MALFORMED) malformed, $(emt_sn KEYS) differ in runstack / truncated / nodes keys"
echo "stage1-be-gate: stack: emit: stage0's ir build of each text: $(emt_elfn eq) same bytes, $(emt_elfn unbuilt) not built alike, $(emt_sn ELF) differ"
if [ -s "$stk_dir/emit-sec.txt" ]; then
  echo "stage1-be-gate: stack: emit: stack sections malformed or different in runstack / truncated / nodes keys, or building to other bytes:"
  head -n 30 "$stk_dir/emit-sec.txt"
  fail=1
fi
if [ "$(wc -l < "$stk_dir/emit-rej-roots.txt")" -ne "$emt_max_rejects" ]; then
  echo "stage1-be-gate: stack: emit: be-gate/emit-rejects.txt has $(wc -l < "$stk_dir/emit-rej-roots.txt") roots, not emt_max_rejects $emt_max_rejects (a line goes with the cap, none is added)"
  fail=1
fi
# the listed rejected roots
awk 'FILENAME == ARGV[1] { if ($0 !~ /^#/ && NF) { r = $1; $1 = ""; sub(/^ /, ""); want[r] = $0 } next }
  { if ($5 != 1) { k = $6 SUBSEP $5; if (!(k in s)) { s[k] = 1; got[$6] = got[$6] " " $5 } }
    if ($5 !~ /^[0-3]$/ || $5 == 3) bad[$6] = bad[$6] " " $2 "-" $3 ":" $5 }
  END {
    for (r in want) {
      n = split(got[r], g, " "); for (i = 1; i <= n; i++) for (j = i + 1; j <= n; j++) if (g[j] < g[i]) { x = g[i]; g[i] = g[j]; g[j] = x }
      o = ""; for (i = 1; i <= n; i++) o = o (i > 1 ? " " : "") g[i]
      if (o != want[r]) print "REJDIFF " r ": listed \"" want[r] "\", got \"" o "\""
      if (r in bad) print "REJBAD " r ":" bad[r]
    }
  }' "$emt_rej_list" "$stk_dir/emit-rej.txt" > "$stk_dir/emit-rej-check.txt"
echo "stage1-be-gate: stack: emit: $(wc -l < "$stk_dir/emit-rej-roots.txt") listed roots stage0 rejects (cap $emt_max_rejects): $(wc -l < "$stk_dir/emit-rej.txt") jobs, $(awk '$5 == 0' "$stk_dir/emit-rej.txt" | wc -l) stage1 exit 0, $(awk '$5 == 2' "$stk_dir/emit-rej.txt" | wc -l) exit 2, $(awk '$5 == 3' "$stk_dir/emit-rej.txt" | wc -l) exit 3; $(wc -l < "$stk_dir/emit-rej-check.txt") roots off their listed statuses"
if [ -s "$stk_dir/emit-rej-check.txt" ]; then
  head -n 30 "$stk_dir/emit-rej-check.txt"
  fail=1
fi
if [ "$emt_cmp" -lt "$emt_min_compared" ] || [ "$((emt_eq + emt_stack))" -lt "$emt_min_gate_equal" ] || [ "$emt_eq" -lt "$emt_min_equal" ] || [ "$emt_same" -lt "$emt_min_same_nodes" ]; then
  echo "stage1-be-gate: stack: emit: below a floor: $emt_cmp compared (floor $emt_min_compared), $((emt_eq + emt_stack)) equal outside the stack section (floor $emt_min_gate_equal), $emt_eq equal (floor $emt_min_equal), $emt_same with stage0's node count (floor $emt_min_same_nodes)"
  fail=1
fi
emt_vrf=$(grep '^UNLOWERED ' "$stk_dir/emit.txt" | grep -c '| stave: `lower` is not implemented yet for this program: IR verifier: ' || true)
if [ "$emt_vrf" != 0 ]; then
  echo "stage1-be-gate: stack: emit: $emt_vrf jobs stage0 compiles that stage1 refuses because the IR verifier rejects the lowered module:"
  grep '^UNLOWERED ' "$stk_dir/emit.txt" | grep '| stave: `lower` is not implemented yet for this program: IR verifier: ' | head -n 30
  fail=1
fi
if [ "$emt_unl_roots" != "$emt_unlowered" ]; then
  echo "stage1-be-gate: stack: emit: $emt_unl_roots programs stage1 does not lower, not the $emt_unlowered expected (emt_unlowered)"
  grep '^UNLOWERED ' "$stk_dir/emit.txt" | head -n 30
  fail=1
fi
else
# Golden mode: stage1 generates the emit/opt stack corpus, `betool stack --self` computes the
# bound from x86-64 codegen without stage0, and both stack dumps and sampled `ir emit` texts
# are hashed into the manifest dir as be/stack.sha.
be_stage1
stk_c0=$(date +%s)
if [ "${STAVE_STACK_CORPUS:-}" = keep ] && [ -d "$stk_w" ] && [ -f "$stk_dir/result.txt" ] && [ -f "$stk_dir/jobs.txt" ]; then
  echo "stage1-be-gate: stack: corpus of an earlier run kept"
else
  rm -rf "$stk_w"
  mkdir -p "$stk_w"
  corpus_roots "$stk_dir" | awk -v ts="$TARGETS" '{ n = split(ts, t, " "); for (i = 1; i <= n; i++) {
    print NR, t[i], "debug", $0; print NR, t[i], "release", $0 } }' > "$stk_dir/jobs.txt"
  ROOT="$ROOT" STAVE_GOLDEN="$STAVE_GOLDEN" xargs -P "$(nproc)" -L 1 sh -c '
    . "$ROOT/tools/ci-step/corpus-lib.sh"
    s1="$0"; d="$1/$2/$3-$4"; root="$5"
    mkdir -p "$d"
    s=0
    if [ "$4" = debug ]; then
      timeout 300 "$s1" ir emit "$root" --target "$3" -o "$d/ir.txt" > /dev/null 2> "$d/emit.err" || s=$?
      echo "$s" > "$d/emit.exit"
      if [ "$s" = 0 ]; then corpus_norm_root "$d/ir.txt"; else rm -f "$d/ir.txt"; fi
    else
      timeout 300 "$s1" ir emit "$root" --release --target "$3" -o "$d/emit.txt" > /dev/null 2> "$d/emit.err" || s=$?
      echo "$s" > "$d/emit.exit"
      if [ "$s" = 0 ]; then
        corpus_norm_root "$d/emit.txt"
        timeout 300 "$s1" ir opt "$d/emit.txt" > "$d/opt.txt" 2> "$d/opt.err" || s=$?
        [ "$s" = 0 ] || { rm -f "$d/opt.txt"; echo "OPT $3 $4 $root: ir opt exit $s ($(head -c 300 "$d/opt.err" | tr "\n" " "))"; }
      else
        rm -f "$d/emit.txt"
      fi
    fi
    case "$s" in
      0 | 1 | 2) ;;
      *) echo "ICE $3 $4 $root: stage1 exit $s ($(tail -n 3 "$d/emit.err" | tr "\n" " " | head -c 300))" ;;
    esac' "$STAGE1" "$stk_w" < "$stk_dir/jobs.txt" > "$stk_dir/result.txt"
fi
stk_c1=$(date +%s)
stk_bad=$(grep -c '^ICE\|^OPT' "$stk_dir/result.txt" || true)
echo "stage1-be-gate: stack: corpus from $(wc -l < "$stk_dir/jobs.txt" 2>/dev/null || echo '?') jobs, $((stk_c1 - stk_c0)) s; $stk_bad stage1 runs failed"
if [ "$stk_bad" != 0 ]; then
  grep '^ICE\|^OPT' "$stk_dir/result.txt" | head -n 20
  fail=1
fi
mkdir -p "$stk_w/fixed-nomain/x86_64-linux-debug" "$stk_w/fixed-nomain/x86_64-linux-release" \
  "$stk_w/fixed-nostack/x86_64-linux-debug" "$stk_w/fixed-nostack/x86_64-linux-release"
printf '%s\n' 'stave.ir 4 "x86_64-linux-v2" debug checked' 'node 0' 'nodes @0 0' 'fn @0 app.f() {' 'b0():' '  ret' '}' \
  > "$stk_w/fixed-nomain/x86_64-linux-debug/ir.txt"
printf '%s\n' 'stave.ir 4 "x86_64-linux-v2" release opt' 'node 0' 'nodes @0 0' 'fn @0 app.f() {' 'b0():' '  ret' '}' \
  > "$stk_w/fixed-nomain/x86_64-linux-release/opt.txt"
printf '%s\n' 'stave.ir 4 "x86_64-linux-v2" debug checked' 'main @0' 'fn @0 main.main() {' 'b0():' '  ret' '}' \
  > "$stk_w/fixed-nostack/x86_64-linux-debug/ir.txt"
printf '%s\n' 'stave.ir 4 "x86_64-linux-v2" release opt' 'main @0' 'fn @0 main.main() {' 'b0():' '  ret' '}' \
  > "$stk_w/fixed-nostack/x86_64-linux-release/opt.txt"

stk_keys="$stk_dir/keys.txt"
# Build key table: FILE TARGET MODE STACK_KEY EMIT_KEY JOB_NO
awk -v root="$ROOT/" -v w="$stk_w" '
  {
    n = $1; t = $2; m = $3;
    r = $4; if (index(r, root) == 1) r = substr(r, length(root) + 1);
    lvl = (m == "debug") ? "ir" : "opt";
    printf "%s/%s/%s-%s/%s.txt %s %s %s/%s/%s/%s %s/%s/%s/emit %s\n", w, n, t, m, lvl, t, m, t, m, r, lvl, t, m, r, n
  }' "$stk_dir/jobs.txt" > "$stk_dir/all_keys.txt"
for stk_syn in fixed-nomain fixed-nostack; do
  printf '%s/x86_64-linux-debug/ir.txt x86_64-linux debug x86_64-linux/debug/%s/ir - 0\n' "$stk_w/$stk_syn" "$stk_syn"
  printf '%s/x86_64-linux-release/opt.txt x86_64-linux release x86_64-linux/release/%s/opt - 0\n' "$stk_w/$stk_syn" "$stk_syn"
done >> "$stk_dir/all_keys.txt"
: > "$stk_keys"
: > "$stk_dir/texts.txt"
while read -r stk_f stk_t stk_m stk_key stk_ekey stk_nr; do
  [ -s "$stk_f" ] || continue
  rm -f "${stk_f%.txt}.stack1" "${stk_f%.txt}.stack1.exit" "${stk_f%.txt}.stack1.err"
  printf '%s\n' "$stk_f" >> "$stk_dir/texts.txt"
  printf '%s %s %s %s %s %s\n' "$stk_f" "$stk_t" "$stk_m" "$stk_key" "$stk_ekey" "$stk_nr" >> "$stk_keys"
done < "$stk_dir/all_keys.txt"

stk_s2=$(date +%s)
xargs -P "$(nproc)" -n 1 sh -c '
  b="${1%.txt}"
  s=0
  timeout 300 "$0" stack --self "$1" > "$b.stack1" 2> "$b.stack1.err" || s=$?
  echo "$s" > "$b.stack1.exit"' "$BETOOL" < "$stk_dir/texts.txt"
stk_s3=$(date +%s)

stk_manifest="$stk_dir/manifest.tmp"
golden_manifest_init "$stk_manifest"
stk_all=0
stk_ref=0
stk_cg=0
stk_arch=0
emt_release_every=4
emt_n=0
: > "$stk_dir/compared.txt"
while read -r stk_f stk_t stk_m stk_key stk_ekey stk_nr; do
  stk_d=$(dirname "$stk_f")
  stk_b="${stk_f%.txt}"
  stk_x=$(cat "$stk_b.stack1.exit" 2>/dev/null || echo none)
  if [ "$stk_nr" != 0 ] && [ "$stk_ekey" != "-" ]; then
    if [ "$stk_m" = debug ]; then
      emt_n=$((emt_n + 1))
      golden_manifest_add "$stk_manifest" "$stk_ekey" "$stk_d/ir.txt" || fail=1
    elif [ $((stk_nr % emt_release_every)) = 0 ] && [ -s "$stk_d/emit.txt" ]; then
      emt_n=$((emt_n + 1))
      golden_manifest_add "$stk_manifest" "$stk_ekey" "$stk_d/emit.txt" || fail=1
    fi
  fi
  case "$stk_key" in
    */fixed-nomain/* | */fixed-nostack/*)
      case "$stk_key" in
        */fixed-nomain/*) stk_why='no `main` line' ;;
        *) stk_why='no stack section' ;;
      esac
      if [ "$stk_x" = 1 ] && grep -qF "$stk_why" "$stk_b.stack1.err"; then
        stk_ref=$((stk_ref + 1))
      else
        echo "stage1-be-gate: stack: $stk_key exit $stk_x: $(head -c 200 "$stk_b.stack1.err" | tr '\n' ' ')"
        fail=1
      fi
      continue
      ;;
  esac
  case "$stk_x" in
    0)
      stk_all=$((stk_all + 1))
      printf '%s\n' "$stk_b.stack1" >> "$stk_dir/compared.txt"
      golden_manifest_add "$stk_manifest" "$stk_key.stack" "$stk_b.stack1" || fail=1
      ;;
    1)
      if grep -qE 'no `main` line|no stack section' "$stk_b.stack1.err"; then
        stk_ref=$((stk_ref + 1))
      else
        echo "stage1-be-gate: stack: betool refused $stk_f: $(head -c 200 "$stk_b.stack1.err" | tr '\n' ' ')"
        fail=1
      fi
      ;;
    2)
      case "$stk_t" in
        x86_64*)
          echo "stage1-be-gate: stack: betool exit 2 on $stk_f: $(head -c 300 "$stk_b.stack1.err" | tr '\n' ' ')"
          fail=1
          ;;
        *)
          stk_arch=$((stk_arch + 1))
          ;;
      esac
      ;;
    3)
      # a fn without a body (an extern import), or f16 / bf16 lanes: native code generation has
      # neither, so a CHECK-ONLY root that uses them builds only for wasm32
      if grep -qE 'without a body|f16 / bf16 lanes' "$stk_b.stack1.err"; then
        stk_cg=$((stk_cg + 1))
      else
        echo "stage1-be-gate: stack: betool exit 3 on $stk_f: $(head -c 300 "$stk_b.stack1.err" | tr '\n' ' ')"
        fail=1
      fi
      ;;
    *)
      echo "stage1-be-gate: stack: betool exit $stk_x on $stk_f: $(head -c 300 "$stk_b.stack1.err" | tr '\n' ' ')"
      fail=1
      ;;
  esac
done < "$stk_keys"
xargs cat < "$stk_dir/compared.txt" > "$stk_dir/all.txt" 2>/dev/null || true
stk_fns=$(awk '$1 == "fns" { s += $2 } END { print s + 0 }' "$stk_dir/all.txt")
stk_shapes=$(awk '$1 == "members" && $2 > 0 { mem++ } $1 == "slot" { slot++ } $1 == "thread" { th++ }
  $1 == "main" && $2 ~ /^!/ { unb++ } $1 == "main" && $3 != "-" { acy++ } $1 == "row" { row++ }
  END { print mem + 0, slot + 0, th + 0, row + 0, unb + 0, acy + 0 }' "$stk_dir/all.txt")
stk_cov=$(echo "$stk_shapes" | awk '{ printf "%d with members, %d slots, %d threads, %d table rows, %d mains unbounded (%d with an acyclic bound)",
  $1, $2, $3, $4, $5, $6 }')
stk_g_floors="42 74 115 115 40 40"
stk_short=$(echo "$stk_shapes $stk_g_floors" | awk '{ for (i = 1; i <= 6; i++) if ($i < $(i + 6)) printf " %s %d < %d", i, $i, $(i + 6) }')
golden_manifest_finish be stack.sha "$stk_manifest" || fail=1
stk_s4=$(date +%s)
echo "stage1-be-gate: stack: $stk_all bound, $stk_ref refused, $stk_cg unbuilt, $stk_arch other-arch, $emt_n emit texts"
echo "stage1-be-gate: stack: $stk_fns fns; $stk_cov"
echo "stage1-be-gate: stack: time: corpus $((stk_c1 - stk_c0)) s, betool $((stk_s3 - stk_s2)) s, manifest $((stk_s4 - stk_s3)) s"
if [ "$stk_all" -lt 1050 ]; then
  echo "stage1-be-gate: stack: $stk_all texts, fewer than the floor 1050"
  fail=1
fi
if [ "$stk_fns" -lt 160000 ]; then
  echo "stage1-be-gate: stack: $stk_fns fns, fewer than the floor 160000"
  fail=1
fi
if [ "$stk_ref" -lt 4 ]; then
  echo "stage1-be-gate: stack: $stk_ref refused texts, fewer than the floor 4"
  fail=1
fi
if [ "$stk_cg" -gt 30 ]; then
  echo "stage1-be-gate: stack: $stk_cg unbuilt texts, more than the ceiling 30"
  fail=1
fi
if [ -n "$stk_short" ]; then
  echo "stage1-be-gate: stack: shapes below their floors (field: count < floor):$stk_short"
  fail=1
fi
fi
