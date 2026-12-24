#!/bin/sh
set -eu
CALLER="$PWD"
SELF="$(cd "$(dirname "$0")" && pwd)/$(basename "$0")"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/stage1-differential"
DIFF="$ROOT/tests/differential"
CONF="$ROOT/tests/conformance"
CHECK="$ROOT/tools/ci-step/guards/differential-check.pl"
ALL="kernels dispatch cpu simd"

SEED="${STAVE_DIFF_SEED:-24301}"
FULL="${STAVE_DIFF_FULL:-0}"
RANDOM_CASES="${STAVE_DIFF_RANDOM:-24}"
MODES="${STAVE_DIFF_MODES:-debug release}"
NO_AVX512="-avx512f,-avx512bw,-avx512vl,-avx512dq,-avx512cd"

CPUFLAGS=" $(grep -m1 '^flags' /proc/cpuinfo 2>/dev/null | cut -d: -f2) "
has_cpu() { case "$CPUFLAGS" in *" $1 "*) return 0 ;; esac; return 1; }
HOST_AVX2=0
has_cpu avx2 && HOST_AVX2=1
HOST_V3=0
if has_cpu avx2 && has_cpu fma && has_cpu bmi2 && has_cpu f16c; then HOST_V3=1; fi
HOST_V4=0
if [ "$HOST_V3" = 1 ] && has_cpu avx512f && has_cpu avx512bw && has_cpu avx512vl && has_cpu avx512dq && has_cpu avx512cd; then HOST_V4=1; fi
HOST_FMA=0
has_cpu fma && HOST_FMA=1
QEMU_X64=$(command -v qemu-x86_64 || true)
QEMU_A64=$(command -v qemu-aarch64 || true)
# The v4 leg: AVX-512 code runs natively on a CPU with the v4 set, else under Intel SDE
# (STAVE_SDE names its sde64), else it does not run.
V4_LEG=none
V4_RUN=""
if [ "$HOST_V4" = 1 ]; then
  V4_LEG=native
elif [ -n "${STAVE_SDE:-}" ] && [ -x "$STAVE_SDE" ]; then
  V4_LEG=sde
  V4_RUN="$STAVE_SDE -icx --"
fi
LEGS="v3=$([ "$HOST_V3" = 1 ] && echo yes || echo no) v4=$V4_LEG nehalem=$([ -n "$QEMU_X64" ] && echo yes || echo no) a64=$([ -n "$QEMU_A64" ] && echo yes || echo no)"

# res NAME TEXT...: a line of the result log of worker NAME.
res() {
  res_n="$1"
  shift
  printf '%s\n' "$*" >>"$OUT/res/$res_n.log"
}
# fail NAME TEXT...
fail() {
  res_n="$1"
  shift
  res "$res_n" "FAIL $*"
}
need_leg() {
  case ",${STAVE_REQUIRE_LEGS:-}," in *,"$1",*) return 0 ;; esac
  return 1
}
# missing NAME LEG WHAT: a leg that cannot run here.
missing() {
  if need_leg "$2"; then fail "$1" "$3: the $2 leg is required (STAVE_REQUIRE_LEGS) and cannot run here"; else res "$1" "NOTE $3: no $2 leg here"; fi
}

# s1 ARGS...: stage1 with the std of this tree.
s1() {
  env -u STAVE_THREADS -u STAVE_SEMA_SHUFFLE STAVE_STD_DIR="$ROOT" XDG_CACHE_HOME="$ROOT/target/stave-cache" \
    timeout 300 "$S1" "$@" </dev/null
}
# build NAME SRC TARGET MODE BIN: BIN from SRC (a package directory or a file) for TARGET; fails the
# worker's log with the compiler's first lines.
build() {
  b_flag=""
  [ "$4" != release ] || b_flag="--release"
  b_log="$OUT/res/$1.build"
  # shellcheck disable=SC2086
  if ! s1 build "$2" ${3:+--target $3} $b_flag -o "$5" >"$b_log" 2>&1; then
    fail "$1" "$2 ($3 $4): build failed: $(head -c 400 "$b_log" | tr '\n' ' ')"
    return 1
  fi
  return 0
}
# run_bin CWD OUT ERR RUNNER CPU TRACE BIN [ARG]: the status in $run_rc. RUNNER, CPU and TRACE may
# be empty; exactly the given STAVE_CPU (`@empty`: set, empty) and STAVE_DISPATCH_TRACE are in the
# environment.
run_bin() {
  run_rc=0
  rb_cpu="${5:+STAVE_CPU=$5}"
  [ "$5" != @empty ] || rb_cpu="STAVE_CPU="
  # shellcheck disable=SC2086
  (cd "$1" && env -u STAVE_CPU -u STAVE_DISPATCH_TRACE $rb_cpu ${6:+STAVE_DISPATCH_TRACE=$6} \
    timeout 120 $4 "$7" ${8:+"$8"} >"$2" 2>"$3" </dev/null) || run_rc=$?
}

# --- section kernels ---------------------------------------------------------------------------

# kernel_leg NAME DIR LABEL BIN RUNNER CPU WANT NCASES: one run of a kernel binary and its checks;
# WANT is the arm a traced run must pick (empty: an untraced run). The first run's stdout is the
# reference of the others.
kernel_leg() {
  kl_o="$2/out.$(printf '%s' "$3" | tr -c 'A-Za-z0-9_\n' '_')"
  run_bin "$2" "$kl_o" "$kl_o.err" "$5" "$6" "${7:+1}" "$4"
  if [ "$run_rc" != 0 ]; then
    fail "$1" "$3: exit $run_rc ($(head -c 300 "$kl_o.err" | tr '\n' ' '))"
    return 0
  fi
  if [ -n "$7" ]; then
    # shellcheck disable=SC2086
    if ! perl "$CHECK" trace "$kl_o.err" "$7" $KFNS >"$kl_o.chk" 2>&1; then
      fail "$1" "$3: $(head -n 3 "$kl_o.chk" | tr '\n' ' ')"
      return 0
    fi
  elif [ -s "$kl_o.err" ]; then
    fail "$1" "$3: stderr: $(head -c 300 "$kl_o.err" | tr '\n' ' ')"
    return 0
  fi
  if [ ! -f "$2/ref.out" ]; then
    cp "$kl_o" "$2/ref.out"
    kl_ref=""
  else
    kl_ref="$2/ref.out"
  fi
  if ! perl "$CHECK" lines "$kl_o" "$8" $kl_ref >"$kl_o.chk" 2>&1; then
    fail "$1" "$3: $(head -n 4 "$kl_o.chk" | tr '\n' ' ')"
    return 0
  fi
  KLEGS=$((KLEGS + 1))
}

# kernel_runs NAME DIR TARGET MODE BIN NCASES: the runs of a built kernel binary.
kernel_runs() {
  kr_l="$3 $4"
  case "$1" in
    *_disp)
      case "$3" in
        x86_64-linux | x86_64-linux-v3)
          host=base
          [ "$HOST_AVX2" != 1 ] || host=v3
          [ "$HOST_V4" != 1 ] || host=v4
          if [ "$3" = x86_64-linux-v3 ]; then
            [ "$HOST_V3" = 1 ] || { missing "$1" v3 "$kr_l"; return 0; }
          fi
          kernel_leg "$1" "$2" "$kr_l native" "$5" "" "" "$host" "$6"
          [ "$3" = x86_64-linux-v3 ] || kernel_leg "$1" "$2" "$kr_l native -avx2" "$5" "" "-avx2" base "$6"
          if [ "$HOST_V4" = 1 ]; then
            kernel_leg "$1" "$2" "$kr_l native -avx512" "$5" "" "$NO_AVX512" v3 "$6"
            [ "$3" = x86_64-linux-v3 ] || kernel_leg "$1" "$2" "$kr_l native -avx512cd" "$5" "" "-avx512cd" v3 "$6"
          elif [ "$V4_LEG" = sde ]; then
            kernel_leg "$1" "$2" "$kr_l sde" "$5" "$V4_RUN" "" v4 "$6"
            kernel_leg "$1" "$2" "$kr_l sde -avx512" "$5" "$V4_RUN" "$NO_AVX512" v3 "$6"
            [ "$3" = x86_64-linux-v3 ] || kernel_leg "$1" "$2" "$kr_l sde -avx512cd" "$5" "$V4_RUN" "-avx512cd" v3 "$6"
          fi
          if [ "$3" = x86_64-linux ]; then
            if [ -n "$QEMU_X64" ]; then
              kernel_leg "$1" "$2" "$kr_l Nehalem" "$5" "$QEMU_X64 -cpu Nehalem" "" base "$6"
            else
              missing "$1" nehalem "$kr_l"
            fi
          fi
          ;;
        aarch64-linux)
          if [ -z "$QEMU_A64" ]; then
            missing "$1" a64 "$kr_l"
            return 0
          fi
          kr_fns="$KFNS"
          KFNS=$(printf '%s\n' $KFNS | grep '^main:')
          kernel_leg "$1" "$2" "$kr_l cortex-a72" "$5" "$QEMU_A64 -cpu cortex-a72" "" base "$6"
          kernel_leg "$1" "$2" "$kr_l max" "$5" "$QEMU_A64 -cpu max" "" sve "$6"
          kernel_leg "$1" "$2" "$kr_l max -sve" "$5" "$QEMU_A64 -cpu max" "-sve,-sve2" base "$6"
          KFNS="$kr_fns"
          ;;
      esac
      ;;
    *)
      case "$3" in
        x86_64-linux) kernel_leg "$1" "$2" "$kr_l" "$5" "" "" "" "$6" ;;
        aarch64-linux)
          if [ -n "$QEMU_A64" ]; then kernel_leg "$1" "$2" "$kr_l" "$5" "$QEMU_A64" "" "" "$6"; else missing "$1" a64 "$kr_l"; fi
          ;;
        x86_64-linux-v3)
          if [ "$HOST_V3" = 1 ]; then kernel_leg "$1" "$2" "$kr_l" "$5" "" "" "" "$6"; else missing "$1" v3 "$kr_l"; fi
          ;;
      esac
      ;;
  esac
}

worker_kernel() {
  k="$1"
  d="$OUT/k/$k"
  mkdir -p "$d/src"
  printf 'name = "kernel"\nkind = "bin"\n' >"$d/stave.toml"
  cp "$DIFF/kernels/$k.stv" "$d/src/main.stv"
  cp "$DIFF/diff.stv" "$d/src/diff.stv"
  base=""
  case "$k" in *_v3) base="${k%_v3}" ;; *_disp) base="${k%_disp}" ;; esac
  [ -z "$base" ] || cp "$DIFF/kernels/$base.stv" "$d/src/base.stv"
  rm -f "$d/ref.out"
  if ! timeout 120 "$OUT/gen" "$k" "$SEED" "$FULL" "$RANDOM_CASES" "$d/cases.bin" >"$OUT/res/$k.gen" 2>&1; then
    fail "$k" "gen: $(head -c 300 "$OUT/res/$k.gen" | tr '\n' ' ')"
    return 0
  fi
  ncases=$(od -An -tu4 -N4 "$d/cases.bin" | tr -d ' ')
  KFNS=""
  case "$k" in
    bytesearch_disp) KFNS="main:find_first main:find_last main:count" ;;
    sum_disp) KFNS="main:sum_i32 main:sum_u8" ;;
    reduce_disp)
      KFNS="main:sum_f32 main:dot_f32 main:sum_f64 main:dot_f64"
      for g in sum_f32 dot_f32 sum_f64 dot_f64 sum2_f32 dot2_f32 sum2_f64 dot2_f64; do KFNS="$KFNS std:${g}_cpu"; done
      ;;
  esac
  KLEGS=0
  case "$k" in *_v3) targets="x86_64-linux-v3" ;; *) targets="x86_64-linux x86_64-linux-v3 aarch64-linux" ;; esac
  for t in $targets; do
    for m in $MODES; do
      if build "$k" "$d" "$t" "$m" "$d/bin-$t-$m"; then
        kernel_runs "$k" "$d" "$t" "$m" "$d/bin-$t-$m" "$ncases"
      fi
    done
  done
  # the reference tokens, computed outside Stave from the raw cases; the cases of the default seed
  # must also tell std's float rule from its variants
  if [ -f "$d/ref.out" ]; then
    orc=""
    [ "$SEED" != 24301 ] || orc=rules
    # shellcheck disable=SC2086
    if ! perl "$CHECK" oracle "$k" "$d/cases.bin" "$d/ref.out" $orc >"$d/oracle.out" 2>&1; then
      fail "$k" "oracle: $(head -n 4 "$d/oracle.out" | tr '\n' ' ')"
    fi
  fi
  case "$k" in *_disp) [ "$V4_LEG" != none ] || missing "$k" v4 "the 512-bit arms" ;; esac
  res "$k" "OK $KLEGS runs, $ncases cases"
}

# --- section dispatch --------------------------------------------------------------------------

# dispatch_run NAME LABEL BIN RUNNER WANTFILE ARM [DOTARM]: no argument: stdout is WANTFILE; with
# an argument (ARM is `no`: skipped) every line ends in `ARM ok` with exactly that arm (`dot` has
# DOTARM, default ARM) and the line count is WANTFILE's.
dispatch_run() {
  dr_o="$OUT/d/$1.$(printf '%s' "$2" | tr -c 'A-Za-z0-9_\n' '_')"
  run_bin "$CONF/dispatch" "$dr_o" "$dr_o.err" "$4" "" "" "$3"
  if [ "$run_rc" != 0 ] || [ -s "$dr_o.err" ]; then
    fail "$1" "$2: exit $run_rc ($(head -c 300 "$dr_o.err" | tr '\n' ' '))"
    return 0
  fi
  if ! cmp -s "$5" "$dr_o"; then
    fail "$1" "$2: stdout is not $(basename "$5") ($(diff "$5" "$dr_o" | head -n 4 | tr '\n' '|'))"
    return 0
  fi
  [ "$6" != no ] || return 0
  run_bin "$CONF/dispatch" "$dr_o.arms" "$dr_o.arms.err" "$4" "" "" "$3" arms
  if [ "$run_rc" != 0 ] || [ -s "$dr_o.arms.err" ]; then
    fail "$1" "$2 with an argument: exit $run_rc ($(head -c 300 "$dr_o.arms.err" | tr '\n' ' '))"
    return 0
  fi
  if grep -q 'MISMATCH' "$dr_o.arms" || [ "$(wc -l <"$dr_o.arms")" != "$(wc -l <"$5")" ]; then
    fail "$1" "$2 with an argument: a line is not ok ($(head -c 300 "$dr_o.arms" | tr '\n' '|'))"
    return 0
  fi
  if ! awk -v arm="$6" -v dot="${7:-$6}" '{ w = ($1 == "dot") ? dot : arm; if (NF < 3 || $(NF - 1) != w || $NF != "ok") bad = 1 } END { exit bad }' "$dr_o.arms"; then
    fail "$1" "$2: an arm is not $6${7:+ ($7 for dot)} ($(head -c 300 "$dr_o.arms" | tr '\n' '|'))"
    return 0
  fi
  DLEGS=$((DLEGS + 1))
}

# dispatch_pruned NAME LABEL BIN: in a build whose target has the features of every arm, no
# dispatch of the program is left to decide at run time.
dispatch_pruned() {
  run_bin "$CONF/dispatch" "$OUT/d/$1.pruned.out" "$OUT/d/$1.pruned.err" "" "" 1 "$3" arms
  if [ "$run_rc" != 0 ]; then
    fail "$1" "$2 traced: exit $run_rc ($(head -c 300 "$OUT/d/$1.pruned.err" | tr '\n' ' '))"
  elif grep -q '^dispatch: main\.' "$OUT/d/$1.pruned.err"; then
    fail "$1" "$2: a dispatch of the program is decided at run time ($(grep '^dispatch: main\.' "$OUT/d/$1.pruned.err" | head -n 2 | tr '\n' '|'))"
  fi
}

worker_dispatch() {
  n="$1"
  src="$CONF/dispatch/$n.stv"
  want="$CONF/dispatch/$n.stdout"
  mkdir -p "$OUT/d"
  tg=$(sed -n 's|^//~ TARGET ||p' "$src" | head -n 1)
  DLEGS=0
  # the arm the `_` arms of a Nehalem run name
  low=base
  case "$n" in
    run_default_arm_baseline) low=sse42 ;;
    run_foreign_fn_value) low=no ;;
  esac
  # the arms a native run of the default target picks on this host
  host=base
  hdot=base
  if [ "$HOST_AVX2" = 1 ]; then
    host=avx2
    hdot=avx2
    [ "$HOST_FMA" != 1 ] || hdot=avx2+fma
  fi
  for m in $MODES; do
    if [ -z "$QEMU_X64" ]; then
      missing "$n" nehalem "Nehalem $m"
    elif build "$n" "$src" "$tg" "$m" "$OUT/d/$n.x64.$m"; then
      dispatch_run "$n" "Nehalem $m" "$OUT/d/$n.x64.$m" "$QEMU_X64 -cpu Nehalem" "$want" "$low"
    fi
    case "$n" in run_vector_arms | run_generic_needs)
      if build "$n" "$src" x86_64-linux "$m" "$OUT/d/$n.native.$m"; then
        dispatch_run "$n" "x86_64-linux $m" "$OUT/d/$n.native.$m" "" "$want" "$host" "$hdot"
      fi
      if [ "$HOST_V3" != 1 ]; then
        missing "$n" v3 "x86_64-linux-v3 $m"
      elif build "$n" "$src" x86_64-linux-v3 "$m" "$OUT/d/$n.v3.$m"; then
        dispatch_run "$n" "x86_64-linux-v3 $m" "$OUT/d/$n.v3.$m" "" "$want" avx2 avx2+fma
        dispatch_pruned "$n" "x86_64-linux-v3 $m" "$OUT/d/$n.v3.$m"
      fi
      ;;
    esac
    case "$n" in run_vector_arms | run_generic_needs)
      if [ -z "$QEMU_A64" ]; then
        missing "$n" a64 "aarch64-linux $m"
      elif build "$n" "$src" aarch64-linux "$m" "$OUT/d/$n.a64.$m"; then
        dispatch_run "$n" "aarch64-linux $m" "$OUT/d/$n.a64.$m" "$QEMU_A64" "$want" base
      fi
      ;;
    esac
  done
  res "$n" "OK $DLEGS runs"
}

neon_leg() {
  nl_o="$OUT/d/$1.$(printf '%s' "$2" | tr -c 'A-Za-z0-9_\n' '_')"
  run_bin "$CONF/run" "$nl_o" "$nl_o.err" "$4" "$5" 1 "$3"
  if [ "$run_rc" != 0 ] || ! cmp -s "$CONF/run/dispatch_nested.stdout" "$nl_o"; then
    fail "$1" "$2: exit $run_rc, stdout \`$(head -c 200 "$nl_o" | tr '\n' '|')\`"
  elif grep -q '^dispatch: main\.base_pick ' "$nl_o.err"; then
    fail "$1" "$2: the baseline neon arm is decided at run time"
  elif ! grep -q "^dispatch: main\\.pick -> main\\.$6\$" "$nl_o.err"; then
    fail "$1" "$2: pick is not $6 ($(grep '^dispatch: main\.pick ' "$nl_o.err" | head -n 1))"
  else
    DLEGS=$((DLEGS + 1))
  fi
}

worker_neon() {
  n="$1"
  src="$CONF/run/dispatch_nested.stv"
  mkdir -p "$OUT/d"
  DLEGS=0
  for m in $MODES; do
    if [ -z "$QEMU_A64" ]; then
      missing "$n" a64 "aarch64-linux $m"
      continue
    fi
    build "$n" "$src" aarch64-linux "$m" "$OUT/d/$n.$m" || continue
    neon_leg "$n" "aarch64-linux $m cortex-a72" "$OUT/d/$n.$m" "$QEMU_A64 -cpu cortex-a72" "" on_base
    neon_leg "$n" "aarch64-linux $m max" "$OUT/d/$n.$m" "$QEMU_A64 -cpu max" "" on_sve
    neon_leg "$n" "aarch64-linux $m max -sve" "$OUT/d/$n.$m" "$QEMU_A64 -cpu max" "-sve,-sve2" on_dotprod
  done
  res "$n" "OK $DLEGS runs"
}

# --- section cpu -------------------------------------------------------------------------------

# cpu_case LABEL CPU TRACE ARG: runs the cpu program; the result in $cp_o (stdout), $cp_e (stderr).
cpu_case() {
  cp_o="$OUT/c/out.$(printf '%s' "$1" | tr -c 'A-Za-z0-9_\n' '_')"
  cp_e="$cp_o.err"
  run_bin "$CONF/dispatch" "$cp_o" "$cp_e" "" "$2" "$3" "$CPU_BIN" "$4"
  CPU_CHECKS=$((CPU_CHECKS + 1))
}
# cpu_ok LABEL CPU TRACE ARG WANT: the run exits 0 and prints WANT.
cpu_ok() {
  cpu_case "$1" "$2" "$3" "$4"
  if [ "$run_rc" != 0 ]; then
    fail cpu "$1: exit $run_rc ($(head -c 200 "$cp_e" | tr '\n' ' '))"
  elif [ "$(cat "$cp_o")" != "$5" ]; then
    fail cpu "$1: stdout is \`$(head -c 200 "$cp_o" | tr '\n' '|')\`, want \`$5\`"
  fi
}
# cpu_refused LABEL CPU WANT: the run exits 101 with WANT as the whole of stderr and no stdout.
cpu_refused() {
  cpu_case "$1" "$2" "" ""
  if [ "$run_rc" != 101 ]; then
    fail cpu "$1: exit $run_rc, want 101"
  elif [ "$(cat "$cp_e")" != "$3" ] || [ -s "$cp_o" ]; then
    fail cpu "$1: stderr is \`$(head -c 200 "$cp_e" | tr '\n' '|')\`, want \`$3\`"
  fi
}
# cpu_trace LABEL CPU TRACE WANT: stderr is exactly the trace lines WANT (empty: nothing).
cpu_trace() {
  cpu_case "$1" "$2" "$3" ""
  if [ "$run_rc" != 0 ]; then
    fail cpu "$1: exit $run_rc"
  else
    cp_t=$(grep -c '^dispatch: ' "$cp_e" || true)
    cp_u=$(grep -c "^$4\$" "$cp_e" || true)
    if [ -z "$4" ]; then
      [ ! -s "$cp_e" ] || fail cpu "$1: stderr is \`$(head -c 200 "$cp_e" | tr '\n' '|')\`, want none"
    elif [ "$cp_t" = 0 ] || [ "$cp_t" != "$cp_u" ] || [ "$(grep -vc '^dispatch: ' "$cp_e" || true)" != 0 ]; then
      fail cpu "$1: stderr is \`$(head -c 200 "$cp_e" | tr '\n' '|')\`, want only \`$4\`"
    fi
  fi
}

worker_cpu() {
  mkdir -p "$OUT/c"
  CPU_CHECKS=0
  # run_default_arm_baseline: `avx2 => count_v3, _ => count_v2`, one call (its last), the arm named
  # with an argument.
  src="$CONF/dispatch/run_default_arm_baseline.stv"
  CPU_BIN="$OUT/c/baseline"
  if [ "$HOST_AVX2" != 1 ]; then
    missing cpu v3 "STAVE_CPU on an AVX2 CPU"
  elif build cpu "$src" "" debug "$CPU_BIN"; then
    wide="count 8 avx2 ok"
    narrow="count 8 sse42 ok"
    cpu_ok "plain" "" "" arg "$wide"
    cpu_ok "empty STAVE_CPU" @empty "" arg "$wide"
    cpu_ok "-avx2" "-avx2" "" arg "$narrow"
    cpu_ok "-avx2,-fma" "-avx2,-fma" "" arg "$narrow"
    cpu_ok "-sse42 (the baseline)" "-sse42" "" arg "$wide"
    cpu_ok "-neon (another arch)" "-neon" "" arg "$wide"
    cpu_ok "-fma" "-fma" "" arg "$wide"
    cpu_refused "-bogus" "-bogus" "stave: STAVE_CPU: unknown feature 'bogus'"
    cpu_refused "avx2 (no minus)" "avx2" "stave: STAVE_CPU: bad syntax"
    cpu_trace "trace" "" 1 "dispatch: main.count -> main.count_v3"
    cpu_trace "trace -avx2" "-avx2" 1 "dispatch: main.count -> main.count_v2"
    cpu_trace "trace 0" "" 0 ""
    cpu_trace "trace unset" "" "" ""
    # the trace does not change the results
    cpu_case "trace output" "" 1 arg
    [ "$(cat "$cp_o")" = "$wide" ] || fail cpu "trace output: stdout is \`$(head -c 200 "$cp_o" | tr '\n' '|')\`"
  fi
  # run_vector_arms: avx2 + fma, avx2, and `_` arms.
  src="$CONF/dispatch/run_vector_arms.stv"
  CPU_BIN="$OUT/c/arms"
  if [ "$HOST_V3" != 1 ]; then
    missing cpu v3 "STAVE_CPU on a v3 CPU"
  elif build cpu "$src" "" debug "$CPU_BIN"; then
    cpu_case "arms plain" "" "" arg
    grep -q '^dot avx2+fma ok$' "$cp_o" && grep -q '^fsum avx2 ok$' "$cp_o" || fail cpu "arms plain: $(tr '\n' '|' <"$cp_o" | head -c 200)"
    cpu_case "arms -fma" "-fma" "" arg
    grep -q '^dot avx2 ok$' "$cp_o" && grep -q '^fsum avx2 ok$' "$cp_o" || fail cpu "arms -fma: $(tr '\n' '|' <"$cp_o" | head -c 200)"
    cpu_case "arms -avx2" "-avx2" "" arg
    [ "$(grep -c ' base ok$' "$cp_o")" = 6 ] || fail cpu "arms -avx2: $(tr '\n' '|' <"$cp_o" | head -c 200)"
  fi
  # A CPU without a feature of the build target stops before main.
  if [ -z "$QEMU_X64" ]; then
    missing cpu nehalem "UnsupportedCpu"
  elif build cpu "$src" x86_64-linux-v3 debug "$OUT/c/v3"; then
    run_bin "$CONF/dispatch" "$OUT/c/unsup.out" "$OUT/c/unsup.err" "$QEMU_X64 -cpu Nehalem" "" "" "$OUT/c/v3"
    if [ "$run_rc" != 101 ] || [ -s "$OUT/c/unsup.out" ] || ! grep -q '^panic: UnsupportedCpu at ' "$OUT/c/unsup.err" || ! grep -q '^the CPU lacks features of the build target: .*avx2' "$OUT/c/unsup.err"; then
      fail cpu "-v3 under Nehalem: exit $run_rc, stderr \`$(head -c 300 "$OUT/c/unsup.err" | tr '\n' '|')\`"
    fi
    CPU_CHECKS=$((CPU_CHECKS + 1))
  fi
  # A CPU model without AVX-512 whatever the host is: qemu's Nehalem, else the host itself if it has none.
  if [ -n "$QEMU_X64" ]; then
    v4_run="$QEMU_X64 -cpu Nehalem"
  elif [ "$HOST_V4" != 1 ]; then
    v4_run=""
  else
    v4_run="@none"
  fi
  if [ "$v4_run" = "@none" ]; then
    missing cpu nehalem "UnsupportedCpu of a -v4 build"
  elif build cpu "$src" x86_64-linux-v4 debug "$OUT/c/v4"; then
    run_bin "$CONF/dispatch" "$OUT/c/unsup4.out" "$OUT/c/unsup4.err" "$v4_run" "" "" "$OUT/c/v4"
    if [ "$run_rc" != 101 ] || [ -s "$OUT/c/unsup4.out" ] || ! grep -q '^panic: UnsupportedCpu at ' "$OUT/c/unsup4.err" || ! grep -q '^the CPU lacks features of the build target: .*avx512f' "$OUT/c/unsup4.err"; then
      fail cpu "-v4 on a CPU without AVX-512: exit $run_rc, stderr \`$(head -c 300 "$OUT/c/unsup4.err" | tr '\n' '|')\`"
    fi
    CPU_CHECKS=$((CPU_CHECKS + 1))
  fi
  res cpu "OK $CPU_CHECKS checks"
}

# --- section simd ------------------------------------------------------------------------------

worker_simd() {
  n="$1"
  # from the program's directory, so a panic site names the file as the sidecar does
  cd "$CONF/simd"
  mkdir -p "$OUT/s"
  SLEGS=0
  want_exit=0
  if [ -f "$n.exit" ]; then
    want_exit=$(tr -d ' \t\r\n' <"$n.exit")
  else
    want_exit=$(sed -n 's|^//~ EXIT ||p' "$n.stv" | head -n 1 | tr -d ' \t\r')
    want_exit="${want_exit:-0}"
  fi
  for m in $MODES; do
    if build "$n" "$n.stv" "" "$m" "$OUT/s/$n.$m.bin"; then
      simd_leg "$n" "$m" "$OUT/s/$n.$m.bin" ""
      if [ -n "$QEMU_X64" ]; then
        simd_leg "$n" "Nehalem $m" "$OUT/s/$n.$m.bin" "$QEMU_X64 -cpu Nehalem"
      else
        missing "$n" nehalem "Nehalem $m"
      fi
    fi
    if [ "$HOST_V3" != 1 ]; then
      missing "$n" v3 "x86_64-linux-v3 $m"
    elif build "$n" "$n.stv" x86_64-linux-v3 "$m" "$OUT/s/$n.$m.v3.bin"; then
      simd_leg "$n" "x86_64-linux-v3 $m" "$OUT/s/$n.$m.v3.bin" ""
    fi
    if [ -z "$QEMU_A64" ]; then
      missing "$n" a64 "aarch64-linux $m"
    elif build "$n" "$n.stv" aarch64-linux "$m" "$OUT/s/$n.$m.a64.bin"; then
      simd_leg "$n" "aarch64-linux $m" "$OUT/s/$n.$m.a64.bin" "$QEMU_A64"
    fi
  done
  res "$n" "OK $SLEGS runs"
}

# simd_leg NAME LABEL BIN RUNNER
simd_leg() {
  sl_o="$OUT/s/$1.$(printf '%s' "$2" | tr -c 'A-Za-z0-9_\n' '_')"
  run_bin "$CONF/simd" "$sl_o" "$sl_o.err" "$4" "" "" "$3"
  if [ "$run_rc" != "$want_exit" ]; then
    fail "$1" "$2: exit $run_rc, want $want_exit ($(head -c 200 "$sl_o.err" | tr '\n' ' '))"
    return 0
  fi
  if ! cmp -s "$CONF/simd/$1.stdout" "$sl_o"; then
    fail "$1" "$2: stdout is not $1.stdout ($(diff "$CONF/simd/$1.stdout" "$sl_o" | head -n 4 | tr '\n' '|'))"
    return 0
  fi
  if [ -f "$CONF/simd/$1.stderr" ]; then
    sl_w=$(cat "$CONF/simd/$1.stderr")
    case "$(cat "$sl_o.err")" in
      "$sl_w"*) ;;
      *)
        fail "$1" "$2: stderr is \`$(head -c 200 "$sl_o.err" | tr '\n' '|')\`, want it to start with \`$sl_w\`"
        return 0
        ;;
    esac
  elif grep -q '^//~ STDERR-CONTAINS ' "$CONF/simd/$1.stv"; then
    if ! perl "$CHECK" contains "$CONF/simd/$1.stv" "$sl_o.err" >"$sl_o.chk" 2>&1; then
      fail "$1" "$2: $(head -n 2 "$sl_o.chk" | tr '\n' ' ')"
      return 0
    fi
  elif [ -s "$sl_o.err" ]; then
    fail "$1" "$2: stderr: $(head -c 200 "$sl_o.err" | tr '\n' '|')"
    return 0
  fi
  SLEGS=$((SLEGS + 1))
}

# --- driver ------------------------------------------------------------------------------------

if [ "${1:-}" = --worker ]; then
  S1="$STAVE_DIFF_S1"
  kind="$2"
  arg="${3:-cpu}"
  : >"$OUT/res/$arg.log"
  case "$kind" in
    kernel) worker_kernel "$arg" ;;
    dispatch) worker_dispatch "$arg" ;;
    neon) worker_neon "$arg" ;;
    simd) worker_simd "$arg" ;;
    cpu) worker_cpu ;;
  esac
  exit 0
fi

usage() {
  echo "usage: stage1-differential.sh [kernels|dispatch|cpu|simd]..." >&2
  exit 2
}
sections="${*:-$ALL}"
for s in $sections; do
  case " $ALL " in *" $s "*) ;; *) usage ;; esac
done
if [ "$(uname -m)" != x86_64 ]; then
  echo "stage1-differential: SKIP: the legs run on an x86-64 host"
  exit 0
fi
command -v perl >/dev/null 2>&1 || {
  echo "stage1-differential: perl not found" >&2
  exit 2
}

S1="${STAVE_STAGE1_BIN:-${STAGE1:-}}"
mkdir -p "$OUT/res"
if [ -n "$S1" ]; then
  case "$S1" in /*) ;; *) S1="$CALLER/$S1" ;; esac
  if [ ! -x "$S1" ]; then
    echo "stage1-differential: STAVE_STAGE1_BIN is not executable: $S1" >&2
    exit 2
  fi
else
  S1="$OUT/stage1"
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || {
    cat "$OUT/build.log" >&2
    exit 1
  }
fi
JOBS=$(nproc 2>/dev/null || echo 4)
export STAVE_DIFF_S1="$S1"

# run_workers KIND NAME...: the workers of one section, in parallel; their logs are printed.
fails=0
run_workers() {
  rw_kind="$1"
  shift
  for rw_n in "$@"; do rm -f "$OUT/res/$rw_n.log"; done
  printf '%s\n' "$@" | xargs -P "$JOBS" -I '{}' sh "$SELF" --worker "$rw_kind" '{}'
  for rw_n in "$@"; do
    if [ ! -f "$OUT/res/$rw_n.log" ]; then
      echo "stage1-differential: FAIL [$rw_kind] $rw_n: the worker left no log"
      fails=$((fails + 1))
      continue
    fi
    grep -v '^OK ' "$OUT/res/$rw_n.log" | sed "s|^|stage1-differential: [$rw_kind] $rw_n: |" || true
    fails=$((fails + $(grep -c '^FAIL ' "$OUT/res/$rw_n.log" || true)))
  done
  rw_done=0
  for rw_n in "$@"; do
    if grep -q '^OK ' "$OUT/res/$rw_n.log"; then rw_done=$((rw_done + 1)); fi
  done
  echo "stage1-differential: $rw_kind: $rw_done of $# programs finished"
}

for sec in $sections; do
  case "$sec" in
    kernels)
      if ! s1 build "$DIFF/gen.stv" -o "$OUT/gen" >"$OUT/gen.log" 2>&1; then
        cat "$OUT/gen.log"
        echo "stage1-differential: FAIL [kernels] the case generator does not build"
        exit 1
      fi
      names=""
      for f in "$DIFF"/kernels/*.stv; do
        k="${f##*/}"
        k="${k%.stv}"
        if [ -n "${STAVE_DIFF_KERNELS:-}" ]; then
          case ",$STAVE_DIFF_KERNELS," in *,"$k",*) ;; *) continue ;; esac
        fi
        names="$names $k"
      done
      # shellcheck disable=SC2086
      run_workers kernel $names
      ;;
    dispatch)
      run_workers dispatch run_vector_arms run_generic_needs run_default_arm_baseline run_foreign_fn_value
      run_workers neon dispatch_nested
      ;;
    cpu) run_workers cpu cpu ;;
    simd)
      names=""
      for f in "$CONF"/simd/*.stv; do
        k="${f##*/}"
        k="${k%.stv}"
        [ -f "$CONF/simd/$k.stdout" ] || continue
        # programs of a fixed target run in the conformance runner
        ! grep -q '^//~ TARGET ' "$f" || continue
        head -n 1 "$f" | grep -q '^//~ \(CHECK-ONLY\|STDOUT \)' || continue
        names="$names $k"
      done
      nsimd=$(printf '%s\n' $names | grep -c . || true)
      case " $names " in *" combinators_wide "*) ;; *) nsimd=0 ;; esac
      if [ "$nsimd" -lt 31 ]; then
        echo "stage1-differential: FAIL [simd] $nsimd programs found (combinators_wide among them), want at least 31"
        fails=$((fails + 1))
        continue
      fi
      # shellcheck disable=SC2086
      run_workers simd $names
      ;;
  esac
done
if [ "$fails" != 0 ]; then
  echo "stage1-differential: FAIL ($fails)"
  exit 1
fi
echo "stage1-differential: ok ($sections; legs: $LEGS)"
