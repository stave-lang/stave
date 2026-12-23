# Gate of the stack bound (stage1/be/src/stack.stv) and of `stage1 ir emit`, sourced by
# stage1-be-gate.sh.
#
# Inputs: the bound reads the stack section, which only emit-form texts hold (the corpus texts of
# stage1-be-gate.sh are gate form, contracts/checked-ir.md). So this gate makes its own corpus
# with stage1 from the same roots (corpus_roots, the gpu roots included), per target in TARGETS,
# one job per (root, target, mode), in parallel:
#   $OUT/stack/w/N/TARGET-debug/ir.txt      `ir emit ROOT --target TARGET` (level checked)
#   $OUT/stack/w/N/TARGET-release/emit.txt  `ir emit ROOT --release --target TARGET`
#   $OUT/stack/w/N/TARGET-release/opt.txt   `ir opt` of emit.txt (level opt: the module code
#                                           generation compiles, as `ir build` of that text does)
# with the exit status of `ir emit` in emit.exit next to them. The bound is x86-64 only, so a
# release job of another target, whose only output is its emit text, runs for the sampled roots
# alone and without `ir opt`. A root `ir emit` refuses (exit 1 or 2) has no text; any other status
# of either command fails the gate. STAVE_STACK_CORPUS=keep reuses the texts an earlier run left
# (valid until stage1, std, or a root changes).
#
# For every text T.txt (ir.txt, opt.txt), and the fixed texts without a `main` line or a stack
# section: `betool stack --self T.txt` (stdout T.stack1, exit status in T.stack1.exit) runs x86-64
# code generation for the INPUT part and prints the bound, `be.stack.dump`. Exit 1 must name a
# missing `main` line or stack section, exit 2 (another arch) is counted for non-x86 texts only,
# exit 3 only for a fn without a body or f16 / bf16 lanes; anything else fails the gate.
# Hashed into be/stack.sha (golden-lib.sh): each bound (key TARGET/MODE/ROOT/LEVEL.stack), each
# debug ir.txt, and the release emit.txt of a sample of the roots (key TARGET/MODE/ROOT/emit).
# Fails below the floors of bounds, fns, refused texts, and dump shapes, and above the ceiling of
# texts not built.
if [ -z "${STAVE_GOLDEN:-}" ] || ! command -v golden_manifest_init >/dev/null 2>&1; then . "$ROOT/tools/ci-step/golden-lib.sh"; fi
stk_dir="$OUT/stack"
stk_w="$stk_dir/w"
mkdir -p "$stk_dir"
# stk_sample: an awk function (run under LC_ALL=C), sampled(REL) is 1 for about a quarter of the
# roots, REL a root's path below ROOT: the roots whose release emit text is hashed. It hashes the
# name, so adding or removing a root leaves every other root in or out of the sample.
stk_sample='function sampled(s,  i, h) { h = 0; for (i = 1; i <= length(s); i++) h = (h * 31 + ord[substr(s, i, 1)]) % 1000003; return h % 4 == 0 }
  BEGIN { for (i = 1; i < 256; i++) ord[sprintf("%c", i)] = i }'
be_stage1
stk_c0=$(date +%s)
corpus_roots "$stk_dir" | awk '{ print NR, $0 }' > "$stk_dir/roots-all.txt"
awk -v k="${BE_K:-1}" -v n="${BE_N:-1}" -v heavy="$ROOT/compiler" -v hw=250 '
  { id[NR] = $1; root[NR] = $2; if ($2 == heavy) h = NR }
  END {
    for (i = 1; i <= n; i++) load[i] = 0
    if (h == "") h = 0
    for (j = 0; j <= NR; j++) {
      r = j
      if (j == 0) r = h
      if (r == 0 || (j > 0 && r == h)) continue
      b = 1
      for (i = 2; i <= n; i++) if (load[i] < load[b]) b = i
      load[b] += (r == h) ? hw : 1
      if (b == k) print id[r], root[r]
    }
  }' "$stk_dir/roots-all.txt" > "$stk_dir/roots.txt"
if [ "${STAVE_STACK_CORPUS:-}" = keep ] && [ -d "$stk_w" ] && [ -f "$stk_dir/result.txt" ] && [ -f "$stk_dir/jobs.txt" ]; then
  if [ "$(cat "$stk_dir/corpus.shard" 2>/dev/null || echo missing)" != "${BE_SHARD:-1/1}" ]; then
    echo "stage1-be-gate: stack: kept corpus is from another shard, cannot reuse for ${BE_SHARD:-1/1}" >&2
    exit 2
  fi
  echo "stage1-be-gate: stack: corpus of an earlier run kept"
else
  rm -rf "$stk_w" "$stk_dir/corpus.shard"
  mkdir -p "$stk_w"
  LC_ALL=C awk -v ts="$TARGETS" -v root="$ROOT/" "$stk_sample"'{
    id = $1; r = $2; if (index(r, root) == 1) r = substr(r, length(root) + 1)
    n = split(ts, t, " "); for (i = 1; i <= n; i++) {
      print id, t[i], "debug", $2; if (t[i] ~ /^x86_64/ || sampled(r)) print id, t[i], "release", $2 } }' "$stk_dir/roots.txt" > "$stk_dir/jobs.txt"
  LC_ALL=C awk -v ts="$TARGETS" -v root="$ROOT/" -v heavy="$ROOT/compiler" -v bench="$ROOT/bench/" -v out="$stk_dir" "$stk_sample"'{
    id = $1; full = $2; r = full; if (index(r, root) == 1) r = substr(r, length(root) + 1)
    n = split(ts, t, " ")
    if (full == heavy) {
      for (i = 1; i <= n; i++) {
        print id, t[i], "debug", full > (out "/sched.0")
        if (t[i] ~ /^x86_64/ || sampled(r)) print id, t[i], "release", full > (out "/sched.0")
      }
    } else if (index(full, bench) == 1) {
      for (i = 1; i <= n; i++) {
        print id, t[i], "debug", full > (out "/sched.1")
        if (t[i] ~ /^x86_64/ || sampled(r)) print id, t[i], "release", full > (out "/sched.1")
      }
    } else {
      for (i = 1; i <= n; i++) {
        m = (t[i] ~ /^x86_64/ || sampled(r)) ? "both" : "debug"
        print id, t[i], m, full > (out "/sched.2")
      }
    }
  }' "$stk_dir/roots.txt"
  : > "$stk_dir/sched.txt"
  for _jf in "$stk_dir/sched.0" "$stk_dir/sched.1" "$stk_dir/sched.2"; do
    if [ -f "$_jf" ]; then
      cat "$_jf" >> "$stk_dir/sched.txt"
      rm -f "$_jf"
    fi
  done
  ROOT="$ROOT" STAVE_GOLDEN="$STAVE_GOLDEN" xargs -P "${STAVE_JOBS:-$(nproc)}" -L 1 sh -c '
    . "$ROOT/tools/ci-step/corpus-lib.sh"
    s1="$0"; w="$1"; id="$2"; tgt="$3"; mode="$4"; root="$5"
    run_debug() {
      d="$w/$id/$tgt-debug"
      mkdir -p "$d"
      s=0
      timeout 300 "$s1" ir emit "$root" --target "$tgt" -o "$d/ir.txt" > /dev/null 2> "$d/emit.err" || s=$?
      echo "$s" > "$d/emit.exit"
      if [ "$s" = 0 ]; then corpus_norm_root "$d/ir.txt"; else rm -f "$d/ir.txt"; fi
      case "$s" in
        0 | 1 | 2) ;;
        *) echo "ICE $tgt debug $root: stage1 exit $s ($(tail -n 3 "$d/emit.err" | tr "\n" " " | head -c 300))" ;;
      esac
      return "$s"
    }
    run_release() {
      d="$w/$id/$tgt-release"
      mkdir -p "$d"
      s=0
      timeout 300 "$s1" ir emit "$root" --release --target "$tgt" -o "$d/emit.txt" > /dev/null 2> "$d/emit.err" || s=$?
      echo "$s" > "$d/emit.exit"
      if [ "$s" = 0 ]; then
        corpus_norm_root "$d/emit.txt"
        case "$tgt" in
          x86_64*)
            timeout 300 "$s1" ir opt "$d/emit.txt" > "$d/opt.txt" 2> "$d/opt.err" || s=$?
            [ "$s" = 0 ] || { rm -f "$d/opt.txt"; echo "OPT $tgt release $root: ir opt exit $s ($(head -c 300 "$d/opt.err" | tr "\n" " "))"; }
            ;;
        esac
      else
        rm -f "$d/emit.txt"
      fi
      case "$s" in
        0 | 1 | 2) ;;
        *) echo "ICE $tgt release $root: stage1 exit $s ($(tail -n 3 "$d/emit.err" | tr "\n" " " | head -c 300))" ;;
      esac
    }
    if [ "$mode" = debug ]; then
      run_debug || true
    elif [ "$mode" = release ]; then
      run_release
    else
      if run_debug; then
        run_release
      fi
    fi' "$STAGE1" "$stk_w" < "$stk_dir/sched.txt" > "$stk_dir/result.txt"
  printf '%s\n' "${BE_SHARD:-1/1}" > "$stk_dir/corpus.shard"
fi
stk_c1=$(date +%s)
stk_bad=$(grep -c '^ICE\|^OPT' "$stk_dir/result.txt" || true)
echo "stage1-be-gate: stack: corpus from $(wc -l < "$stk_dir/jobs.txt" 2>/dev/null || echo '?') jobs (shard ${BE_SHARD:-1/1}), $((stk_c1 - stk_c0)) s; $stk_bad stage1 runs failed"
if [ "$stk_bad" != 0 ]; then
  grep '^ICE\|^OPT' "$stk_dir/result.txt" | head -n 20
  fail=1
fi
if [ "${BE_K:-1}" -eq 1 ]; then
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
fi

stk_keys="$stk_dir/keys.txt"
# Key table: FILE TARGET MODE STACK_KEY EMIT_KEY, STACK_KEY `-` for a release emit text betool
# does not read, EMIT_KEY `-` for a text whose emit form is not hashed (a fixed text, a release
# text outside the sample)
LC_ALL=C awk -v root="$ROOT/" -v w="$stk_w" "$stk_sample"'
  {
    n = $1; t = $2; m = $3;
    r = $4; if (index(r, root) == 1) r = substr(r, length(root) + 1);
    if (m == "debug") lvl = "ir"; else if (t ~ /^x86_64/) lvl = "opt"; else lvl = "emit";
    k = (lvl == "emit") ? "-" : t "/" m "/" r "/" lvl;
    e = (m == "debug" || sampled(r)) ? t "/" m "/" r "/emit" : "-";
    printf "%s/%s/%s-%s/%s.txt %s %s %s %s\n", w, n, t, m, lvl, t, m, k, e
  }' "$stk_dir/jobs.txt" > "$stk_dir/all_keys.txt"
if [ "${BE_K:-1}" -eq 1 ]; then
  for stk_syn in fixed-nomain fixed-nostack; do
    printf '%s/x86_64-linux-debug/ir.txt x86_64-linux debug x86_64-linux/debug/%s/ir -\n' "$stk_w/$stk_syn" "$stk_syn"
    printf '%s/x86_64-linux-release/opt.txt x86_64-linux release x86_64-linux/release/%s/opt -\n' "$stk_w/$stk_syn" "$stk_syn"
  done >> "$stk_dir/all_keys.txt"
fi
: > "$stk_keys"
: > "$stk_dir/texts.txt"
while read -r stk_f stk_t stk_m stk_key stk_ekey; do
  [ -s "$stk_f" ] || continue
  rm -f "${stk_f%.txt}.stack1" "${stk_f%.txt}.stack1.exit" "${stk_f%.txt}.stack1.err"
  [ "$stk_key" = - ] || printf '%s\n' "$stk_f" >> "$stk_dir/texts.txt"
  printf '%s %s %s %s %s\n' "$stk_f" "$stk_t" "$stk_m" "$stk_key" "$stk_ekey" >> "$stk_keys"
done < "$stk_dir/all_keys.txt"

stk_s2=$(date +%s)
xargs -P "${STAVE_JOBS:-$(nproc)}" -n 1 sh -c '
  b="${1%.txt}"
  s=0
  timeout 300 "$0" stack --self "$1" > "$b.stack1" 2> "$b.stack1.err" || s=$?
  echo "$s" > "$b.stack1.exit"' "$BETOOL" < "$stk_dir/texts.txt"
stk_s3=$(date +%s)

stk_manifest="$stk_dir/manifest.tmp"
golden_manifest_init "$stk_manifest"
: > "$stk_dir/add.list"
stk_all=0
stk_ref=0
stk_cg=0
stk_arch=0
emt_n=0
: > "$stk_dir/compared.txt"
while read -r stk_f stk_t stk_m stk_key stk_ekey; do
  stk_d=$(dirname "$stk_f")
  stk_b="${stk_f%.txt}"
  stk_x=$(cat "$stk_b.stack1.exit" 2>/dev/null || echo none)
  if [ "$stk_ekey" != "-" ]; then
    if [ "$stk_m" = debug ]; then
      emt_n=$((emt_n + 1))
      printf '%s\t%s\n' "$stk_ekey" "$stk_d/ir.txt" >> "$stk_dir/add.list"
    elif [ -s "$stk_d/emit.txt" ]; then
      emt_n=$((emt_n + 1))
      printf '%s\t%s\n' "$stk_ekey" "$stk_d/emit.txt" >> "$stk_dir/add.list"
    fi
  fi
  [ "$stk_key" != - ] || continue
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
      printf '%s\t%s\n' "$stk_key.stack" "$stk_b.stack1" >> "$stk_dir/add.list"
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
golden_manifest_add_list "$stk_manifest" "$stk_dir/add.list" || fail=1
if command -v be_manifest_finish >/dev/null 2>&1; then
  be_manifest_finish stack "$stk_manifest" "$stk_dir/roots-all.txt" "$stk_dir/roots.txt" "$TARGETS" "debug release" "" "" || fail=1
else
  golden_manifest_finish be stack.sha "$stk_manifest" || fail=1
fi
stk_s4=$(date +%s)
echo "stage1-be-gate: stack: $stk_all bound, $stk_ref refused, $stk_cg unbuilt, $stk_arch other-arch, $emt_n emit texts"
echo "stage1-be-gate: stack: $stk_fns fns; $stk_cov"
echo "stage1-be-gate: stack: time: corpus $((stk_c1 - stk_c0)) s, betool $((stk_s3 - stk_s2)) s, manifest $((stk_s4 - stk_s3)) s"
if [ "$stk_all" = 0 ]; then
  echo "stage1-be-gate: stack: 0 texts bound"
  fail=1
elif [ "${BE_N:-1}" -eq 1 ]; then
  if [ "$stk_all" -lt 1050 ]; then
    echo "stage1-be-gate: stack: $stk_all texts, fewer than the floor 1050"
    fail=1
  fi
  if [ "$stk_fns" -lt 160000 ]; then
    echo "stage1-be-gate: stack: $stk_fns fns, fewer than the floor 160000"
    fail=1
  fi
  if [ -n "$stk_short" ]; then
    echo "stage1-be-gate: stack: shapes below their floors (field: count < floor):$stk_short"
    fail=1
  fi
fi
if [ "${BE_K:-1}" -eq 1 ] && [ "$stk_ref" -lt 4 ]; then
  echo "stage1-be-gate: stack: $stk_ref refused texts, fewer than the floor 4"
  fail=1
fi
if [ "$stk_cg" -gt 30 ]; then
  echo "stage1-be-gate: stack: $stk_cg unbuilt texts, more than the ceiling 30"
  fail=1
fi
