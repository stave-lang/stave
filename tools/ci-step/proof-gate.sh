#!/bin/sh
set -u
CALLER=$PWD
cd "$(dirname "$0")/../.." || exit 2
ROOT=$PWD
ME=$ROOT/tools/ci-step/proof-gate.sh
. "$ROOT/tools/ci-step/corpus-lib.sh"
OUT=${PROOF_OUT:-$ROOT/target/proof-gate}
GATE=$ROOT/formal/gate
BIN=$ROOT/formal/.lake/build/bin
IRPROOF=${PROOF_IRPROOF:-$BIN/irproof}
REPORT=${PROOF_REPORT:-$ROOT/target/proof-report}
LEAST=${PROOF_LEAST:-$GATE/least.txt}
JOBS=${STAVE_JOBS:-$(nproc)}
TAB=$(printf '\t')
export STAVE_STD_DIR="$ROOT"
export LC_ALL=C

usage() {
  echo "usage: proof-gate.sh [--all] [K/N] | --texts DIR [K/N] | --faults" >&2
  exit 2
}

OWN_LIMITS=${PROOF_OWN_LIMITS-mem=0,scalar=0}

judge_texts() {
  _name=$1
  _steps=$2
  _out=$3
  shift 3
  for _f in "$@"; do
    if [ ! -s "$_f" ]; then
      printf 'MISSING\t%s\t%s\n' "$_name" "${_f##*/}" >> "$_out"
      return
    fi
  done
  _got=0
  timeout "${PROOF_LIMIT:-1800}" "$IRPROOF" "$_steps" --name "$_name" "$@" > "$_out.part" 2>&1 || _got=$?
  cat "$_out.part" >> "$_out"
  case $_got in
    0) grep -q "^program$TAB.*${TAB}whole$TAB" "$_out.part" || printf 'BROKEN\t%s\tirproof exits 0 without a whole program\n' "$_name" >> "$_out" ;;
    4) grep -q "^program$TAB.*${TAB}whole under [A-Z]" "$_out.part" || printf 'BROKEN\t%s\tirproof exits 4 and names no assumption\n' "$_name" >> "$_out" ;;
    1 | 3) grep -q "^refused$TAB" "$_out.part" || printf 'BROKEN\t%s\tirproof exits %s without a refusal\n' "$_name" "$_got" >> "$_out" ;;
    *) printf 'BROKEN\t%s\tirproof exits %s: %s\n' "$_name" "$_got" "$(tail -1 "$_out.part" | tr '\t' ' ')" >> "$_out" ;;
  esac
}

print_phase() {
  _chain=$1
  _phase=$2
  _to=$3
  _err=$4
  _out=$5
  shift 5
  if ! "$STAVE_STAGE1_BIN" ir opt "--dump-phase=$_phase" "$@" > "$_to" 2>> "$_err"; then
    printf 'BROKEN\t%s\tir opt --dump-phase=%s fails\n' "$_chain" "$_phase" >> "$_out"
  elif [ ! -s "$_to" ]; then
    printf 'BROKEN\t%s\tir opt --dump-phase=%s prints an empty text\n' "$_chain" "$_phase" >> "$_out"
  fi
}

text_at() {
  case $3 in
    ir | opt | late) echo "$1/$3.txt" ;;
    *) echo "$2/$3.txt" ;;
  esac
}

names_of() {
  _names=
  for _pair in "$@"; do _names=$_names,${_pair%%:*}; done
  echo "${_names#,}"
}

count_dump() {
  case $1 in
    tests/conformance/dumps/* | formal/gate/near/*) "$BIN/irproof" counts --only main. --name "$1 $5 $2" "$3" >> "$4" 2>&1 || printf 'BROKEN\t%s\tcannot be counted\n' "$1" >> "$4" ;;
  esac
}

one_of_ten() { [ $(($(printf '%s' "$1" | cksum | cut -d ' ' -f 1) % 10)) -eq 0 ]; }

wanted() {
  case $2 in
    "") true ;;
    all) [ -n "${PROOF_ALL:-}" ] ;;
    tenth) [ -n "${PROOF_ALL:-}" ] || one_of_ten "$1" ;;
    *) false ;;
  esac
}

own_targets() {
  _own=$(awk -F '\t' -v r="${1#"$ROOT"/}" '$1 == r' "$GATE/targets.txt")
  if [ -n "$_own" ]; then
    printf '%s\n' "$_own" | while IFS="$TAB" read -r _root _target _when; do
      if [ "$_target" != none ] && wanted "$_target $_root" "$_when"; then echo "$_target"; fi
    done
  elif grep -rq '^//~ TARGET ' "$1"; then
    grep -rh '^//~ TARGET ' "$1" | cut -d ' ' -f 3 | grep '^x86_64\|^aarch64\|^wasm32\|^gpu-sm86' | sort -u
  else
    echo x86_64-linux
  fi
}

more_targets() {
  awk -F '\t' -v r="${1#"$ROOT"/}" '$1 == r { listed = 1 } $1 == "*" { l[++n] = r FS $2 FS $3 }
    END { if (!listed) for (i = 1; i <= n; i++) print l[i] }' "$GATE/targets.txt" | while IFS="$TAB" read -r _root _target _when; do
    if wanted "$_target $_root" "$_when"; then echo "$_target"; fi
  done
}

may_have_no_text() { grep -rqE '~[v^]* *(ERROR|PARSE-ONLY)' "$1"; }

if [ "${1:-}" = "--one" ]; then
  n=$2
  root=$3
  d=$OUT/w/$n
  name=${root#"$ROOT"/}
  mkdir -p "$d"
  : > "$d/out"
  own=$(own_targets "$root")
  targets=${PROOF_TARGETS:-}
  [ -n "$targets" ] || targets=$(printf '%s\n%s\n' "$own" "$(more_targets "$root")" | awk 'NF && !seen[$0]++')
  [ -n "$targets" ] || printf 'other\t%s\n' "$name" >> "$d/out"
  for t in $targets; do
    for m in release debug; do
      chain="$name $t $m"
      p=$d/$t-$m
      mkdir -p "$p"
      status=0
      limits=
      if [ -n "${PROOF_TEXTS:-}" ] && [ -d "$PROOF_TEXTS/w/$n/$t-$m" ]; then
        from=$PROOF_TEXTS/w/$n/$t-$m
        [ -s "$from/ir.txt" ] || status=1
      else
        from=$p
        if [ $m = release ]; then set -- --release --dump=lir,ir,opt,off,late; else set -- --dump=lir,ir; fi
        if [ "$name $m" = "compiler release" ]; then
          limits=$OWN_LIMITS
          [ -z "$limits" ] || chain="$chain with $limits"
        fi
        env ${limits:+"STAVE_OPT_LIMITS=$limits"} "$STAVE_STAGE1_BIN" check "$root" --target "$t" "$@" --dump-dir "$p" > /dev/null 2> "$p/err" || status=$?
        if [ "$status$m" = 0release ] && [ ! -e "$p/off.txt" ]; then printf 'MISSING\t%s\toff.txt\n' "$chain" >> "$d/out"; fi
      fi
      case $status in
        0) ;;
        1 | 2)
          if [ -n "${PROOF_TARGETS:-}" ] || may_have_no_text "$root"; then printf 'notext\t%s\n' "$chain" >> "$d/out"
          elif ! echo "$own" | grep -qxF "$t"; then printf 'mute\t%s\t%s\n' "$chain" "$t" >> "$d/out"
          else printf 'BROKEN\t%s\tno text\n' "$chain" >> "$d/out"; fi
          continue
          ;;
        *)
          printf 'BROKEN\t%s\tthe compiler exits %s\n' "$chain" "$status" >> "$d/out"
          continue
          ;;
      esac
      if [ $m = release ]; then
        set --
        for limit in $(echo "$limits" | tr ',' ' '); do set -- "$@" --limit "$limit"; done
        [ ! -s "$from/off.txt" ] || set -- "$@" --off "$from/off.txt"
        for pair in $PROOF_STEPS; do
          text=$(text_at "$from" "$p" "${pair#*:}")
          case ${pair#*:} in
            ir | opt) ;;
            late) [ "$from" = "$p" ] || [ -e "$text" ] || print_phase "$chain" late "$text" "$p/err" "$d/out" "$@" "$from/ir.txt" ;;
            *) print_phase "$chain" "${pair#*:}" "$text" "$p/err" "$d/out" "$@" "$from/ir.txt" ;;
          esac
        done
        set -- "$from/lir.txt"
        for pair in $PROOF_STEPS; do set -- "$@" "$(text_at "$from" "$p" "${pair#*:}")"; done
        # shellcheck disable=SC2086
        judge_texts "$chain" "$(names_of $PROOF_STEPS)" "$d/out" "$@"
        count_dump "$name" release "$from/ir.txt" "$d/out" "$t"
        count_dump "$name" release "$from/opt.txt" "$d/out" "$t"
      else
        judge_texts "$chain" elide "$d/out" "$from/lir.txt" "$from/ir.txt"
        count_dump "$name" debug "$from/ir.txt" "$d/out" "$t"
      fi
      rm -f "${p:?}"/*.txt
    done
  done
  fixed=no
  if [ "$name" = compiler ] || grep -qxF "$name" "$GATE/runs.txt"; then fixed=yes; fi
  case $PROOF_ELF-$fixed in
    all-* | fixed-yes)
      for t in $targets; do
        for m in release debug; do
          sh "$GATE/text-is-program.sh" "$STAVE_STAGE1_BIN" "$root" "$d/elf" "$t" "$m" > "$d/elf.out"
          cat "$d/elf.out" >> "$d/out"
          if [ $fixed = yes ] && echo "$own" | grep -qxF "$t" && ! grep -q "^same$TAB\|^found$TAB" "$d/elf.out"; then printf 'BROKEN\t%s\tis not built\n' "$name $t $m" >> "$d/out"; fi
        done
      done
      ;;
  esac
  exit 0
fi

mode=full
if [ "${1:-}" = "--all" ]; then
  export PROOF_ALL=1
  shift
fi
if [ "${1:-}" = "--texts" ]; then
  mode=texts
  [ $# -ge 2 ] || usage
  case $2 in /*) PROOF_TEXTS=$2 ;; *) PROOF_TEXTS=$CALLER/$2 ;; esac
  shift 2
elif [ "${1:-}" = "--faults" ]; then
  mode=faults
  shift
fi
[ $# -le 1 ] || usage
SHARD=${1:-1/1}
K=${SHARD%/*}
N=${SHARD#*/}
if [ "$SHARD" != "$K/$N" ] || ! [ "$K" -ge 1 ] 2>/dev/null || ! [ "$K" -le "$N" ] 2>/dev/null; then usage; fi
whole=no
if [ "$mode" = full ] && [ -z "${PROOF_ROOTS:-}${PROOF_TEXTS:-}" ]; then whole=yes; fi
[ -z "${PROOF_LEAST:-}" ] || whole=yes
mkdir -p "$OUT"

if [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  case $STAVE_STAGE1_BIN in /*) ;; *) STAVE_STAGE1_BIN=$CALLER/$STAVE_STAGE1_BIN ;; esac
else
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  STAVE_STAGE1_BIN=$OUT/B
  timeout 1800 "$seed" build "$ROOT/compiler" -o "$STAVE_STAGE1_BIN" > "$OUT/build.log" 2>&1 || {
    tail -20 "$OUT/build.log"
    exit 1
  }
fi
[ -x "$STAVE_STAGE1_BIN" ] || {
  echo "proof-gate: no compiler at $STAVE_STAGE1_BIN" >&2
  exit 2
}
if [ "$mode" != texts ] && command -v lake > /dev/null 2>&1; then
  (cd "$ROOT/formal" && lake build irproof irrun ircode oracle) > "$OUT/lake.log" 2>&1 || {
    tail -30 "$OUT/lake.log"
    exit 1
  }
fi
for b in irproof irrun ircode oracle; do
  [ -x "$BIN/$b" ] || {
    echo "proof-gate: no $BIN/$b, build formal/ first" >&2
    exit 2
  }
done
PROOF_ELF=${PROOF_ELF:-fixed}
PROOF_STEPS=$("$BIN/irproof" steps | tr '\n' ' ')
case $PROOF_STEPS in "elide:ir calls1:inline1 clean1:clean1 calls:inline "*) ;; *)
  echo "proof-gate: $BIN/irproof names no steps" >&2
  exit 2
  ;;
esac
export STAVE_STAGE1_BIN PROOF_ELF PROOF_STEPS
if [ -n "${PROOF_TEXTS:-}" ]; then
  export PROOF_TEXTS
  if [ ! -s "$PROOF_TEXTS/roots.txt" ]; then echo "proof-gate: FAILED: $PROOF_TEXTS has no texts"; exit 1; fi
fi

fail=0
say() { echo "proof-gate: $*"; }
wrong() {
  say "FAILED: $*"
  [ -z "${GITHUB_STEP_SUMMARY:-}" ] || echo "- the proof gate is broken: $*" >> "$GITHUB_STEP_SUMMARY"
  fail=1
}
lines_of() { awk 'END { print NR }' "$1"; }

found() { printf 'found\t%s\t%s\t%s\n' "$1" "$2" "$3" >> "$OUT/found.txt"; }

least() {
  awk -v what="$1" -v all="${PROOF_ALL:-}" -v part="$2" -v whole="$3" '$1 == what { print int((all == "" && $3 != "" ? $3 : $2) * part / whole) }' "$LEAST"
}

enough() {
  want=$(least "$1" "${3:-1}" "${4:-1}")
  if [ $# -eq 4 ] && [ "${want:-0}" -lt 20 ]; then return; fi
  [ "$2" -ge "${want:-1}" ] || wrong "$2 $1 where at least ${want:-1} are expected: most of the corpus is missing"
}

broken() {
  if grep "^MISSING$TAB\|^BROKEN$TAB\|^stopped$TAB" "$1"; then wrong "a text is missing or can not be read, or a checker did not end"; fi
}

run_roots() {
  rm -rf "${OUT:?}/w"
  if [ -n "${PROOF_TEXTS:-}" ]; then
    cp "$PROOF_TEXTS/roots.txt" "$OUT/roots.txt"
    cp "$OUT/roots.txt" "$OUT/roots-all.txt"
  else
    if [ -n "${PROOF_ROOTS:-}" ]; then
      sed "/^\//!s|^|$ROOT/|" "$PROOF_ROOTS" > "$OUT/roots-all.txt"
    else
      corpus_roots "$OUT" > "$OUT/roots-all.txt"
      mkdir -p "$OUT/oracle"
      "$BIN/oracle" gen --seed 1 --n "${PROOF_RANDOM:-60}" --out "$OUT/oracle" > /dev/null || wrong "no random programs"
      printf '%s\n' "$OUT"/oracle/*.stv >> "$OUT/roots-all.txt"
    fi
    printf '%s\n' "$GATE"/near/*.stv >> "$OUT/roots-all.txt"
    if [ "$whole" = yes ]; then enough programs "$(lines_of "$OUT/roots-all.txt")"; fi
    awk -v k="$K" -v n="$N" -v heavy="$ROOT/compiler" -v hw="${PROOF_WEIGHT:-900}" '
      { root[NR] = $0; if ($0 == heavy) h = NR }
      END {
        for (i = 1; i <= n; i++) load[i] = 0
        for (j = 0; j <= NR; j++) {
          r = j == 0 ? h + 0 : j
          if (r == 0 || (j > 0 && r == h)) continue
          b = 1
          for (i = 2; i <= n; i++) if (load[i] < load[b]) b = i
          load[b] += r == h ? hw : 1
          if (b == k) print r, root[r]
        }
      }' "$OUT/roots-all.txt" > "$OUT/roots.txt"
  fi
  xargs -P "$JOBS" -L 1 sh "$ME" --one < "$OUT/roots.txt" || wrong "the run of a root broke off"
  if [ "$whole" != yes ]; then what=some; elif [ -n "${PROOF_ALL:-}" ]; then what=all; else what=tenth; fi
  printf 'shard\t%s\t%s\t%s\n' "$K" "$N" "$what" > "$OUT/result.txt"
  while read -r n root; do
    if [ -s "$OUT/w/$n/out" ]; then cat "$OUT/w/$n/out" >> "$OUT/result.txt"
    else printf 'BROKEN\t%s\tno result\n' "$root" >> "$OUT/result.txt"; fi
  done < "$OUT/roots.txt"
  if [ "$whole" = yes ]; then
    small=$(grep -cvx "[0-9]* $ROOT/compiler" "$OUT/roots.txt" || true)
    for t in x86_64-linux aarch64-linux wasm32+simd128 gpu-sm86; do
      enough "$t" "$(awk -F '\t' -v t="$t" '$1 == "program" { split($2, q, " "); if (q[2] == t) n++ } END { print n + 0 }' "$OUT/result.txt")" "$small" "$(lines_of "$OUT/roots-all.txt")"
    done
  fi
}

totals() {
  awk -F '\t' '
    $1 == "program" {
      p++
      state = $3 == "whole" || $3 == "in parts" ? $3 : "under"
      all[state]++
      if (split($2, q, " ") == 3) { if (!(q[2] in at)) name[++k] = q[2]; at[q[2]]++; is[q[2], state]++ }
      if (state == "under") why[$3]++
    }
    $1 == "under" { rest[$5]++ }
    $1 == "rooms" { room[$3]++; left[$3] += $4 }
    $1 == "rests" { split($6, b, " "); if (b[1]) { entry += b[1]; most += b[3] } }
    $1 == "stage" {
      split($4, a, " "); split($5, b, " "); split($6, c, " ")
      if (!($3 in e)) order[++n] = $3
      e[$3] += a[1]; f[$3] += b[1]; r[$3] += c[1]
    }
    $1 == "time" { split($4, a, " "); ms[$3] += a[1]; if ($3 != "reader" && $3 != "well-formed") { split($6, a, " "); if (a[1] > top) { top = a[1]; at_top = $3 " of " $2 } } }
    $1 == "notext" || $1 == "mute" { t++ }
    $1 == "same" { s++; split($2, q, " "); same[q[3]]++ }
    END {
      for (i = 1; i <= n; i++) print order[i] ": " e[order[i]] " functions equal, " f[order[i]] " accepted, " r[order[i]] " refused"
      for (i = 1; i <= n; i++) l = l ", " order[i] " " int(ms[order[i]] / 1000 + 0.5) " s"
      print "time in the checkers: reader " int(ms["reader"] / 1000 + 0.5) " s, well-formed " int(ms["well-formed"] / 1000 + 0.5) " s" l ", later steps of refused functions " int(ms["after a refusal"] / 1000 + 0.5) " s, again with a spare region " int(ms["with a spare region"] / 1000 + 0.5) " s; " (top ? "the slowest function took " int(top / 1000) " s (" at_top ")" : "no function took a second")
      l = ""
      print p + 0 " chains of texts: " all["whole"] + 0 " whole, " all["under"] + 0 " whole under an assumption, " all["in parts"] + 0 " in parts; " t + 0 " runs of the compiler gave no text"
      for (i = 1; i <= k; i++) print name[i] ": " at[name[i]] " chains, " is[name[i], "whole"] + 0 " whole, " is[name[i], "under"] + 0 " whole under an assumption, " is[name[i], "in parts"] + 0 " in parts"
      for (u in why) print why[u] " chains are " u
      for (u in rest) print rest[u] " functions rest on " u
      for (u in room) print "judged again with a spare region: " room[u] " chains are " u ", " left[u] + 0 " functions refused"
      if (entry) print entry " of the " most " functions in the programs under an assumption about shared fields have no promise about their own entry, only as called from the start of the program"
      if (s) { l = s " files built from their text are the ones the compiler builds:"; for (u in same) l = l " " u " " same[u]; print l }
    }' "$1" > "$OUT/totals.txt"
  while IFS= read -r line; do say "$line"; done < "$OUT/totals.txt"
  awk -F '\t' '$1 == "stage" { split($4, a, " "); split($5, b, " "); split($6, c, " "); n += a[1] + b[1] + c[1] }
    $1 == "program" { p++ } END { exit !(n > 0 && p > 0) }' "$1" || wrong "no function was checked"
}

faults() {
  "$BIN/irproof" planted "$GATE/planted" > "$OUT/planted.txt" 2>&1 || {
    grep '^FAULT' "$OUT/planted.txt"
    wrong "planted faults"
  }
  say "$(tail -1 "$OUT/planted.txt")"
  sh "$ROOT/formal/scripts/irhal/check.sh" "$BIN/irproof" > "$OUT/irhal.txt" 2>&1 || {
    cat "$OUT/irhal.txt"
    wrong "hal parity"
  }
  sh "$ROOT/formal/scripts/irproof/gpu.sh" names || wrong "device operations"
  "$BIN/irrun" --held "$GATE/planted-runs/held.ir" > "$OUT/held.txt" 2>&1
  if [ "$(grep -c '^irrun: changed behind a shared reference: changed\.' "$OUT/held.txt")" -ne 3 ] || ! grep -q '^irrun: held: .* 3 changed$' "$OUT/held.txt"; then
    cat "$OUT/held.txt"
    wrong "the watch does not find the three planted writes behind a shared reference, or finds another one"
  fi
  "$BIN/irrun" --aimed "$GATE/planted-runs/aimed.ir" > "$OUT/aimed.txt" 2>&1
  if ! grep -q '^irrun: entered by an indirect call: closed\.forged$' "$OUT/aimed.txt" || ! grep -q '^irrun: aimed: 3 indirect calls, 1 closed ' "$OUT/aimed.txt"; then
    cat "$OUT/aimed.txt"
    wrong "the watch does not find the planted indirect call of a closed function, or finds another one"
  fi
  "$BIN/irrun" --housed "$GATE/planted-runs/housed.ir" > "$OUT/housed.txt" 2>&1
  for said in 'a reference without its place: gone\.after_return parameter 0' 'a private slot is touched by another name: slot 1 of gone\.touched' \
    'the outside gets a place in a private slot: slot 1 of gone\.written' 'the outside changed a private slot: slot 1 of gone\.written' \
    'the outside goes past the regions it may know: writes 4 bytes, .* gone\.written$' 'the outside goes past the regions it may know: writes 16 bytes, .* gone\.past_memory$' \
    'the outside goes past the regions it may know: takes away 8192 bytes, .* gone\.never_mapped$' 'housed: .* 7 found$'; do
    grep -q "^irrun: $said" "$OUT/housed.txt" || {
      cat "$OUT/housed.txt"
      wrong "the watch of the places behind references and of private slots does not say: $said"
    }
  done
  "$BIN/irrun" --worded "$GATE/planted-runs/worded.ir" > "$OUT/worded.txt" 2>&1
  for said in 'the word of the call-site store is written under another name: in b0\.3 of gone\.written' 'the word of the call-site store is read under another name: in b0\.3 of gone\.read' \
    'the word of the call-site store is written under another name: in b0\.3 of gone\.covered' 'the word of the call-site store is read under another name: in b0\.3 of gone\.beside' \
    'the word of the call-site store is read under another name: in b0\.5 of gone\.copied' 'the outside gets the place of the word of the call-site store: in b0\.2 of gone\.given' \
    'the outside may use the word of the call-site store: 4 bytes, in b0\.2 of gone\.given' 'the outside may use the word of the call-site store: 32 bytes, in b0\.1 of gone\.offered' \
    'the outside may use the word of the call-site store: a text that goes on to it, in b0\.4 of gone\.run_on' \
    'an indirect call enters a function whose address the text never takes: closed\.forged, in b0\.8 of gone\.aimed' \
    'the word of the call-site store is not where the store puts it: in b0\.0 of gone\.lost' 'the word of the call-site store is not where the store puts it: in b0\.1 of gone\.lost' \
    'worded: .* 12 found$'; do
    grep -q "^irrun: $said" "$OUT/worded.txt" || {
      cat "$OUT/worded.txt"
      wrong "the watch of the word of the call-site store does not say: $said"
    }
  done
  for case in whole parts; do
    got=0
    "$BIN/irproof" apart --name "$case" "$GATE/planted-runs/apart/in.ir" "$GATE/planted-runs/apart/$case.ir" > "$OUT/apart.$case.txt" 2>&1 || got=$?
    case $case in whole) want=4 said="whole under Apart" ;; *) want=1 said="in parts" ;; esac
    if [ $got -ne $want ] || ! grep -q "^program$TAB$case$TAB$said$TAB" "$OUT/apart.$case.txt" || ! grep -q "^under$TAB$case${TAB}app\.tested$TAB" "$OUT/apart.$case.txt"; then
      cat "$OUT/apart.$case.txt"
      wrong "a result that rests on an assumption is not printed as one"
    fi
  done
  w=$OUT/ill
  mkdir -p "$w"
  awk -v d="$w" '/^== / { if (f) close(f); f = d "/" ++n "." $2 ".ir"; printf "" > f; next } { print > f }' "$GATE/planted/wf.txt"
  other=0
  for f in "$w"/*.ir; do
    got=wrong
    ! "$STAVE_STAGE1_BIN" ir check "$f" > /dev/null 2>&1 || got=right
    case $f in *."$got".ir) ;; *.strict.ir) [ $got = right ] || other=$((other + 1)) ;; *) other=$((other + 1)) ; echo "OTHER $f: the compiler's loader finds it $got" ;; esac
  done
  [ "$other" -eq 0 ] || wrong "the compiler's loader and the test of well-formedness differ on $other texts"
  s=$OUT/self
  rm -rf "${s:?}"
  for case in right wrong empty twice; do
    p=$s/$case/w/1/x86_64-linux-release
    mkdir -p "$p"
    echo "1 $case" > "$s/$case/roots.txt"
    sed '1s/ checked$/ lowered/' "$GATE/planted/calls/in.ir" > "$p/lir.txt"
    cp "$GATE/planted/calls/in.ir" "$p/ir.txt"
    "$STAVE_STAGE1_BIN" ir opt "$p/ir.txt" > "$p/opt.txt" || wrong "the compiler cannot optimize the planted text"
  done
  cp "$GATE/planted/calls/out.ir" "$s/wrong/w/1/x86_64-linux-release/opt.txt"
  : > "$s/empty/w/1/x86_64-linux-release/opt.txt"
  cp "$GATE/planted/calls/in.ir" "$s/twice/w/1/x86_64-linux-release/lir.txt"
  p=$s/later/w/1/x86_64-linux-release
  mkdir -p "$p"
  echo "1 later" > "$s/later/roots.txt"
  "$STAVE_STAGE1_BIN" check "$ROOT/tests/conformance/run/bounds_proofs.stv" --target x86_64-linux --release --dump=lir,ir,opt,off --dump-dir "$p" \
    > /dev/null 2>&1 || wrong "no text for the case \`later\`"
  awk '/^fn /{ in_ = / main\.field_twice\(/ } in_ && /^  ret %/ { $0 = "  ret 77"; n++ } { print } END { exit n != 1 }' "$p/opt.txt" > "$s/later.opt" ||
    wrong "the case \`later\` has no result to change"
  mv "$s/later.opt" "$p/opt.txt"
  mkdir -p "$s/nothing" "$s/targets" "$s/mute" "$s/lost"
  : > "$s/nothing/roots.txt"
  echo "1 $ROOT/tests/conformance/run/bounds_proofs.stv" | tee "$s/targets/roots.txt" "$s/lost/roots.txt" > "$s/mute/roots.txt"
  for case in silent killed few; do
    mkdir -p "$s/$case"
    cp -R "$s/right/." "$s/$case/"
  done
  # shellcheck disable=SC2016
  printf '#!/bin/sh\ncase " $* " in *" --target wasm32"*) exit 1 ;; esac\nexec "%s" "$@"\n' "$STAVE_STAGE1_BIN" > "$s/refuse"
  # shellcheck disable=SC2016
  printf '#!/bin/sh\ncase " $* " in *" --dump-phase="*) exit 0 ;; esac\nexec "%s" "$@"\n' "$STAVE_STAGE1_BIN" > "$s/quiet"
  # shellcheck disable=SC2016
  printf '#!/bin/sh\nkill -9 $$\n' > "$s/die"
  # shellcheck disable=SC2016
  printf '#!/bin/sh\n"%s" "$@"\ngot=$?\nfor d in "$@"; do [ ! -d "$d" ] || rm -f "$d/late.txt" "$d/off.txt"; done\nexit $got\n' "$STAVE_STAGE1_BIN" > "$s/lose"
  # shellcheck disable=SC2016
  printf '#!/bin/sh\n"%s" "$@"\ngot=$?\nfor d in "$@"; do [ ! -s "$d/late.txt" ] || cp "$d/opt.txt" "$d/late.txt"; done\nexit $got\n' "$STAVE_STAGE1_BIN" > "$s/stale"
  printf 'x86_64-linux 99\n' > "$s/least"
  chmod +x "$s/refuse" "$s/quiet" "$s/die" "$s/lose" "$s/stale"
  again() {
    case $1 in targets | mute) every=--all these='' ;; *) every='' these=x86_64-linux ;; esac
    # shellcheck disable=SC2086
    GITHUB_STEP_SUMMARY='' PROOF_ALL='' PROOF_TARGETS=$these PROOF_ELF=none PROOF_OUT="$s/out" PROOF_REPORT="$s/report/$1" \
      STAVE_STAGE1_BIN="${2:-$STAVE_STAGE1_BIN}" PROOF_IRPROOF="${3:-$IRPROOF}" PROOF_LEAST="${4:-}" sh "$ME" $every --texts "$s/$1" > "$s/$1.log" 2>&1
  }
  told() {
    python3 "$ROOT/formal/scripts/irproof/report.py" "$@" > "$s/told.md" 2>&1
  }
  for case in right targets wrong later mute; do
    if [ $case = mute ]; then by=$s/refuse; else by=; fi
    again $case "$by" || {
      tail -5 "$s/$case.log"
      wrong "the script fails with the case \`$case\`, where it only has something to report"
    }
  done
  caught=0
  stops() {
    if again "$1" "${3:-}" "${4:-}" "${5:-}"; then wrong "the script passes with the case \`$1\`"; else caught=$((caught + 1)); fi
    grep -q "$2" "$s/$1.log" || wrong "the script does not say what is wrong with the case \`$1\`"
  }
  stops empty "^MISSING$TAB"
  stops twice "text of another level"
  stops nothing "has no texts"
  stops silent "prints an empty text" "$s/quiet"
  stops killed "irproof exits 137" "" "$s/die"
  stops few "most of the corpus is missing" "" "" "$s/least"
  stops lost "^MISSING$TAB.*${TAB}late\.txt$" "$s/lose"
  grep -q "^MISSING$TAB.*${TAB}off\.txt$" "$s/lost.log" || wrong "the script does not say that the list of functions switched off is missing"
  for by in "$STAVE_STAGE1_BIN" "$s/stale"; do sh "$GATE/text-is-program.sh" "$by" "$ROOT/tests/conformance/run/bounds_proofs.stv" "$s/elf"; done > "$s/elf.out"
  if [ "$(sed -n '1s/^same.*/same/p; 2s/^found.*behind the last phase is another one$/found/p' "$s/elf.out" | tr '\n' ' ')" = "same found " ]; then caught=$((caught + 1))
  else
    cat "$s/elf.out"
    wrong "the text behind the last phase is not compared with the program"
  fi
  names() {
    base=$1
    head=$2
    want=$3
    shift 3
    if ! told "$s/report/$base" "$s/report/$head"; then wrong "the report fails with a difference that it only has to name: $head"; fi
    grep -q "$want" "$s/told.md" || wrong "the report does not name what is new in the case \`$head\`"
    caught=$((caught + 1))
  }
  told --strict "$s/report/right" "$s/report/right" || wrong "the strict report fails where nothing is new"
  grep -q '^No new refusal' "$s/told.md" || wrong "the report does not say that nothing is new"
  names right wrong "^| .*bad\."
  names right later "^| .*main\.field_twice.* | base |"
  names targets mute "bounds_proofs\.stv.*wasm32"
  mkdir -p "$s/report/before" "$s/report/half"
  grep -v "^under$TAB" "$s/report/targets/1-of-1.txt" > "$s/report/before/1-of-1.txt"
  names before targets "main\.field_twice.* | elide | Held | 8 | .*bounds_proofs\.stv"
  for case in wrong later; do
    if told --strict "$s/report/right" "$s/report/$case"; then wrong "the strict report passes with the new refusal of the case \`$case\`"; else caught=$((caught + 1)); fi
  done
  told --strict "$s/report/wrong" "$s/report/wrong" || wrong "the strict report fails for a refusal that was there before"
  if told --strict "$s/report/none" "$s/report/right"; then wrong "the strict report passes with nothing to compare with"; fi
  cp "$s/report/right/1-of-1.txt" "$s/report/half/1-of-2.txt"
  sed -i '1s/.*/shard\t1\t2\tsome/' "$s/report/half/1-of-2.txt"
  if told --strict "$s/report/half" "$s/report/half"; then wrong "the strict report passes with one shard of two"; else caught=$((caught + 1)); fi
  if told --whole "$s/report/half"; then wrong "the report takes one shard of two for a whole run"; else caught=$((caught + 1)); fi
  told --whole "$s/report/right" || wrong "the report does not take a whole run for one"
  say "$caught of 16 spoiled inputs are refused by this script or named by its report"
}

cases() {
  mkdir -p "$OUT/c"
  : > "$OUT/cases.txt"
  for c in "$ROOT"/tests/opt/*/; do
    c=${c%/}
    name=${c#"$ROOT"/}
    o=$OUT/c/$(basename "$c")
    lims=$([ ! -f "$c/limits" ] || sed 's/^/--limit /' "$c/limits" | tr '\n' ' ')
    "$STAVE_STAGE1_BIN" ir fmt "$c/input.ir" > "$o.input" 2> "$o.err" || cp "$c/input.ir" "$o.input"
    if [ -f "$c/passes" ]; then
      steps=base
      # shellcheck disable=SC2086
      "$STAVE_STAGE1_BIN" ir opt --passes="$(cat "$c/passes")" $lims "$o.input" > "$o.opt" 2> "$o.err"
      set -- "$o.input" "$o.opt"
    else
      set --
      steps=
      for pair in $PROOF_STEPS; do
        phase=${pair#*:}
        case "$phase $lims" in "ir "* | "inline1 "*"--limit rounds=1 "* | "clean1 "*"--limit rounds=1 "*) continue ;; esac
        steps=$steps,${pair%%:*}
        set -- "$@" "$o.$phase"
        [ "$phase" != opt ] || continue
        # shellcheck disable=SC2086
        print_phase "$name" "$phase" "$o.$phase" "$o.err" "$OUT/cases.txt" $lims "$o.input"
      done
      steps=${steps#,}
      # shellcheck disable=SC2086
      "$STAVE_STAGE1_BIN" ir opt $lims "$o.input" > "$o.opt" 2> "$o.err"
      set -- "$o.input" "$@"
    fi
    judge_texts "$name" "$steps" "$OUT/cases.txt" "$@"
    "$BIN/irproof" counts --name "$name" "$o.input" "$o.opt" | sed "s/$(basename "$o.opt")/output.ir/; s/$(basename "$o.input")/input.ir/" >> "$OUT/cases.txt"
  done
  [ -s "$OUT/cases.txt" ] || wrong "no optimizer case was checked"
  cat "$OUT/cases.txt" >> "$OUT/result.txt"
}

spoils() {
  root=$ROOT/$(sed -n 1p "$GATE/runs.txt")
  p=$OUT/spoil
  mkdir -p "$p"
  "$STAVE_STAGE1_BIN" check "$root" --release --dump=lir,ir,opt,off,late --dump-dir "$p" > "$p/log" 2>&1 || wrong "no text to spoil"
  : > "$p/broken"
  set --
  [ ! -s "$p/off.txt" ] || set -- --off "$p/off.txt"
  for pair in $PROOF_STEPS; do
    case ${pair#*:} in ir | opt | late) ;; *) print_phase spoil "${pair#*:}" "$p/${pair#*:}.txt" "$p/log" "$p/broken" "$@" "$p/ir.txt" ;; esac
  done
  if [ -s "$p/broken" ]; then wrong "$(cut -f 3 "$p/broken")"; fi
  from=lir
  for pair in $PROOF_STEPS; do
    s=${pair%:*}
    to=${pair#*:}
    if timeout 300 "$BIN/irproof" spoil --quiet "${PROOF_SPOIL:-200}" "$s" "$p/$from.txt" "$p/$to.txt" > "$p/$s.out" 2>&1; then
      say "$s: $(tail -1 "$p/$s.out" | sed 's/ \[[^]]*\]//g')"
    else
      grep '^ACCEPTED' "$p/$s.out" | head -5
      wrong "$s accepts a changed text that runs in another way, or nothing was changed: $(tail -1 "$p/$s.out")"
    fi
    from=$to
  done
}

compared() {
  _what=$1
  _runs=$2
  shift 2
  _got=0
  python3 "$ROOT/formal/scripts/irrun/compare.py" --compiler "$STAVE_STAGE1_BIN" --irrun "$BIN/irrun" --option=--held --option=--aimed --option=--housed --at=scalar2=--worded \
    --least $((_runs * 9 / 10)) --jobs "$JOBS" "$@" > "$OUT/irrun.txt" 2>&1 || _got=$?
  case $_got in
    0 | 1)
      say "irrun: $(tail -1 "$OUT/irrun.txt") of $_runs runs of $_what and of the built program"
      grep '^held: \|^aimed: \|^housed: \|^worded: ' "$OUT/irrun.txt" > "$OUT/irrun.watched" || true
      while IFS= read -r line; do say "$line"; done < "$OUT/irrun.watched"
      awk -F '\t' -v root="$ROOT/" '$1 == "idle" { sub(root, "", $3); print "worded: not watched: " $3 " " $2 ": " $4 }' "$OUT/irrun.txt" > "$OUT/irrun.idle"
      while IFS= read -r line; do say "$line"; done < "$OUT/irrun.idle"
      ! grep -q '^worded: .*[^0-9]0*[1-9][0-9]* of them for want of a plan$' "$OUT/irrun.watched" || wrong "a run of $_what has a call-site store and no plan to watch its word"
      awk -F '\t' -v OFS='\t' -v root="$ROOT/" -v what="$_what" '$1 == "bad" { sub(root, "", $4); print "found", "run", $4 " " $3 ", " what, $2 ": " $5 }' "$OUT/irrun.txt" |
        tee -a "$OUT/found.txt"
      ;;
    *)
      tail -20 "$OUT/irrun.txt"
      wrong "fewer than nine of ten runs of $_what gave a result on both sides"
      ;;
  esac
}

ASSUMED=ir,tidy,load,loops,load2,scalar2,opt

may_run() {
  if command -v "$1" > /dev/null 2>&1; then return 0; fi
  if [ -n "${CI:-}" ]; then wrong "$1 is not here, so no program for $2 is run"
  else say "$1 is not here: no program for $2 is run"; fi
  return 1
}

behind() {
  set -- "$1" "$GATE"/behind/*.stv
  _t=$1
  shift
  compared "a $_t text of the programs that test a back end" $#  --target "$_t" --levels opt --release "$@"
  compared "a $_t text of a debug build of the programs that test a back end" $# --target "$_t" --levels ir "$@"
}

runs() {
  awk -v k="$K" -v n="$N" 'NR % n == k % n' "$GATE/runs.txt" > "$OUT/runs.txt"
  if [ ! -s "$OUT/runs.txt" ]; then
    wrong "no program to run"
    return
  fi
  rm -rf "${OUT:?}/shared"
  random=$ROOT/formal/scripts/irrun
  python3 "$random/shared.py" --seed "$K" --n "${PROOF_SHARED:-20}" --out "$OUT/shared" || wrong "no random programs with shared references"
  python3 "$random/shared.py" --seed "$K" --n 4 --wasm --out "$OUT/shared/wasm" || wrong "no random programs for wasm32"
  printf '%s\n' "$OUT"/shared/*.stv >> "$OUT/runs.txt"
  [ "$K" -ne 1 ] || python3 "$random/floats.py" --n 300 --out "$OUT/shared/floats.stv" || wrong "no program of float operations"
  # shellcheck disable=SC2046
  compared "a lowered or optimized text" $(($(lines_of "$OUT/runs.txt") * 7)) --levels "$ASSUMED" --release $(cat "$OUT/runs.txt")
  grep -q '^worded: [1-9]' "$OUT/irrun.watched" || wrong "the word of the call-site store was watched in no run"
  if [ "$K" -eq 1 ]; then
    compared "the text of all float operations" 2 --levels ir,opt --release --limit 300 "$OUT/shared/floats.stv"
    behind x86_64-linux
  fi
  if may_run qemu-aarch64 aarch64-linux; then
    set -- "$OUT"/shared/s*0000[0-3].stv
    [ "$K" -ne 1 ] || set -- "$@" "$OUT/shared/floats.stv"
    compared "an aarch64-linux text" $(($# * 7)) --target aarch64-linux --levels "$ASSUMED" --release --limit 300 "$@"
    [ "$K" -ne 1 ] || behind aarch64-linux
  fi
  if may_run node wasm32; then
    for t in wasm32 wasm32+simd128; do
      compared "a $t text" 28 --target "$t" --levels "$ASSUMED" --release "$OUT"/shared/wasm/*.stv
      compared "a $t text of a debug build" 8 --target "$t" --levels lir,ir "$OUT"/shared/wasm/*.stv
      [ "$K" -ne 1 ] || behind "$t"
    done
  fi
}

findings() {
  _what=$1
  _file=$2
  _all=$(lines_of "$_file")
  head -20 "$_file" | while IFS= read -r line; do found "$_what" "$(printf '%s' "$line" | cut -f 1)" "$(printf '%s' "$line" | cut -f 2-)"; done
  [ "$_all" -le 20 ] || found "$_what" "more" "$((_all - 20)) lines are left out"
}

printed() {
  same=0
  for f in "$ROOT"/tests/ir/print_golden/*.ir "$GATE"/printed/*.ir; do
    "$STAVE_STAGE1_BIN" ir check "$f" > /dev/null 2>&1 || continue
    if "$STAVE_STAGE1_BIN" ir fmt "$f" 2> /dev/null | cmp -s - "$f"; then same=$((same + 1))
    else found printer "${f#"$ROOT"/}" "the compiler prints this text in another way"; fi
  done
  say "$same texts come back from the compiler's printer as they are"
}

removable() {
  python3 "$ROOT/formal/scripts/irproof/copies.py" --compiler "$STAVE_STAGE1_BIN" --tree "$ROOT" --list "$GATE/removable.txt" > "$OUT/copies.txt" 2>&1 || true
  say "golden texts that are copies: $(tail -1 "$OUT/copies.txt")"
  sed -n "s/^WRONG$TAB//p" "$OUT/copies.txt" > "$OUT/copies.wrong"
  findings golden "$OUT/copies.wrong"
  [ -n "${PROOF_ALL:-}" ] || return 0
  python3 "$ROOT/formal/scripts/irproof/candidates.py" --compiler "$STAVE_STAGE1_BIN" --irproof "$BIN/irproof" --tree "$ROOT" --list "$GATE/removable.txt" \
    --jobs "$JOBS" > "$OUT/candidates.txt" 2>&1 || true
  say "golden texts that a checker could replace: $(tail -1 "$OUT/candidates.txt")"
  sed -n "s/^WRONG$TAB//p" "$OUT/candidates.txt" > "$OUT/candidates.wrong"
  findings golden "$OUT/candidates.wrong"
}

own_code() {
  tracked=$ROOT/formal/IrCode/Wcheck.lean
  mkdir -p "$OUT/own"
  "$STAVE_STAGE1_BIN" check "$ROOT/compiler" --release --dump=ir --dump-dir "$OUT/own" > "$OUT/own/log" 2>&1
  [ -s "$OUT/own/ir.txt" ] || {
    wrong "the compiler gives no text of itself"
    return
  }
  if "$BIN/ircode" --compare "$OUT/own/ir.txt" "$tracked" > "$OUT/own/compare.txt" 2>&1 && grep -q '^equal' "$OUT/own/compare.txt"; then
    say "the functions of the compiler that have a theorem are the ones in its text"
  else
    head -10 "$OUT/own/compare.txt"
    found own "the functions of the compiler that have a theorem" "they are not the ones in its text any more: the theorems are about older code"
  fi
  if "$BIN/ircode" --module one "$OUT/own/ir.txt" ir.wcheck.w_lt > "$OUT/own/one.txt" 2>&1 &&
    "$BIN/ircode" --module two "$OUT/own/ir.txt" ir.wcheck.w_lt ir.wcheck.w_fits > "$OUT/own/two.txt" 2>&1 &&
    { echo "import IrCode.Text"; grep -hv '^import ' "$OUT/own/one.txt" "$OUT/own/two.txt"; } > "$OUT/own/Both.lean" &&
    (cd "$ROOT/formal" && lake env lean "$OUT/own/Both.lean") > "$OUT/own/both.txt" 2>&1; then
    say "two extracts under two names stand in one Lean file"
  else
    tail -5 "$OUT/own/both.txt"
    found own "two extracts of the compiler's text" "Lean does not take them together under two names"
  fi
  if python3 "$ROOT/formal/scripts/ircode/same.py" "$OUT/own/ir.txt" "$tracked" > "$OUT/own/same.txt" 2>&1; then
    say "a second reader of both texts agrees: $(tail -1 "$OUT/own/same.txt")"
  else
    tail -5 "$OUT/own/same.txt"
    found own "the second reader of the compiler's text" "it finds other functions than the ones that have a theorem"
  fi
  if python3 "$ROOT/formal/scripts/ircode/verdicts.py" --compiler "$STAVE_STAGE1_BIN" --tree "$ROOT" --ircode "$BIN/ircode" --out "$OUT/own/verdicts" \
    --jobs "$JOBS" > "$OUT/own/verdicts.txt" 2>&1; then
    say "check_func and its model answer alike: $(tail -1 "$OUT/own/verdicts.txt" | grep -o '[0-9]* equal')"
  else
    tail -10 "$OUT/own/verdicts.txt"
    found own "check_func and its model" "they answer differently, or a reason of check_func never occurs, or the program around it does not build"
  fi
}

if [ "$mode" != texts ] && [ "$K" -eq 1 ]; then faults; fi
if [ "$mode" != faults ]; then
  start=$(date +%s)
  : > "$OUT/found.txt"
  run_roots
  if [ "$mode" = full ] && [ "$K" -eq 1 ]; then cases; fi
  totals "$OUT/result.txt"
  awk -F '\t' '$1 == "slow" { print "proof-gate: slow: " $3 " in the step " $4 " of " $2 ", " $5 }' "$OUT/result.txt"
  broken "$OUT/result.txt"
  if [ "$mode" = full ]; then
    runs
    if [ "$K" -eq 1 ]; then
      spoils
      own_code
      printed
      removable
    fi
  fi
  took=$(($(date +%s) - start))
  mkdir -p "$REPORT"
  for f in "$REPORT"/*-of-*.txt; do
    case $f in *-of-"$N".txt) ;; *) rm -f "$f" ;; esac
  done
  {
    cat "$OUT/result.txt" "$OUT/found.txt"
    printf 'end\t%s\t%s s\n' "$([ $fail -eq 0 ] && echo passed || echo failed)" "$took"
  } > "$REPORT/$K-of-$N.txt"
  say "$(lines_of "$OUT/roots.txt") roots of shard $SHARD in $took s"
fi
[ $fail -ne 0 ] || say "passed"
exit $fail
