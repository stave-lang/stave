#!/bin/sh
# File-based guards of the compiler: the rules below hold for its output against files in the
# repository. Sections (default: all; `stage1-guards.sh SECTION...` runs the named ones):
#   borrowcheck  tests/borrowcheck/*.stv and std/*.stv are accepted by `check` (exit 0); every
#                tests/borrowcheck/holes/*.stv is rejected (exit 1, an error code on stderr); every
#                file's first line is a `// model:` header: the outcome contracts/borrow-model.md
#                gives for running the program (`ok`, `<class> <line> <col>` of its first
#                violation, `exit <n>`, `gap`). No tool runs the model: the header is a record.
#   langmd       The ```stave blocks of LANG.md are, in order, the bodies of
#                tests/conformance/langmd/block_N.stv under the header tests/conformance/langmd/
#                manifest.toml implies, with no file for a missing block and no placeholder
#                (`..` ending a line, `{ .. }`); `stage1 test tests/conformance/langmd` exits 0.
#   effects      `effects tests/conformance/effects/report --json` is that directory's
#                expected.json, byte for byte (against the pinned library tests/conformance/dumps/
#                _lib); the human form lists the three reference fns; a violated deny clause
#                prints the report and E1401 (exit 1); an unknown effect is E1404 (exit 1, empty
#                stdout); a bad flag exits 2.
#   loops        `loops --json` of tests/conformance/driver/loops_forms.stv and loops_verdicts.stv
#                are their `.expected.json` files; the human form of loops_forms lists ten rows
#                and a `loops:` summary whose counts sum to the rows; errors and usage as for
#                `effects`.
#   dup          `dup` on the planted package tests/dup/report prints expected.txt for 1, 7, and
#                the default thread count; `--write-baseline` writes baseline.txt; the baseline
#                passes its own tree; a planted duplicate fails (exit 1) naming the fn to call; a
#                class that goes away passes with a note; a 40-deep fn type DAG over `u8`
#                (tests/conformance/run/doubling_fn_type.stv) exits 0 with no class; bad baselines
#                and flags exit 2.
#   schema       Every `check --diagnostics json` line of every tests/conformance/*/neg_*.stv
#                validates against contracts/diagnostics.schema.json and the rules beyond it
#                (tools/ci-step/guards/diag-schema.pl: needs perl with JSON::PP).
#   limits       A source file over 4 GiB is one E0002; bracket depth 10,000 is accepted and
#                10,001 is E0006 then E0005 only; an unbalanced and too deep file is E0016 only;
#                a 100,000-long unary chain and else-if chain format (`fmt`, twice: equal).
#   faults       Runtime fault handling against another process (x86-64 with python3; skipped
#                elsewhere): tests/runtime-faults/*.stv built, then run by
#                tools/ci-step/guards/faults.py. A SIGBUS sent to a spawned thread ends the
#                process by SIGBUS after its `signal:` line; a sent SIGSEGV whose word lies in
#                main's guard is no StackOverflow; a panic on a full non-blocking stderr pipe is
#                written once the pipe drains, and exits 101 in time when it never does; a
#                refused arch_prctl or sigaltstack (seccomp) prints the start-up lines naming
#                it; a refused 128-byte sched_getaffinity buffer leaves the worker count
#                unchanged; threads failing at once end with one whole line or report; a file
#                time after 2554 (tmpfs) is the largest u64; SIGSEGV and SIGBUS sent while a
#                fault's line waits on a full stderr (to the waiting thread or to the others)
#                leave the line whole and the exit by SIGSEGV; dispatch trace lines on a stderr
#                that never drains wait once in all; a non-canonical load prints `address
#                unknown`. A check the host cannot set up prints a `skip` line.
# stage1 is STAVE_STAGE1_BIN=PATH (or STAGE1=PATH), else built from this tree by the pinned seed
# (tools/ci-step/seed.sh fetch). Every compiler run is under `timeout 300`.
# Prints one line per section and `stage1-guards: ok (...)`; any failure prints a `FAIL` line.
#   tools/ci-step/run.sh stage1-guards [SECTION...]
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/stage1-guards"
CONF="$ROOT/tests/conformance"
PINNED="$CONF/dumps/_lib"
DUP="$ROOT/tests/dup"
ALL="borrowcheck langmd effects loops dup bounds traps schema fix limits faults order unsafe-core"
sections="${*:-$ALL}"

usage() {
  echo "usage: stage1-guards.sh [borrowcheck|langmd|effects|loops|dup|bounds|traps|schema|fix|limits|faults|order|unsafe-core]..." >&2
  exit 2
}
for s in $sections; do
  case " $ALL " in *" $s "*) ;; *) usage ;; esac
done

S1_BIN="${STAVE_STAGE1_BIN:-${STAGE1:-}}"
if [ -n "$S1_BIN" ]; then
  case "$S1_BIN" in /*) S1="$S1_BIN" ;; *) S1="$CALLER/$S1_BIN" ;; esac
  if [ ! -x "$S1" ]; then
    echo "stage1-guards: STAVE_STAGE1_BIN is not executable: $S1" >&2
    exit 2
  fi
fi

rm -rf "$OUT"
mkdir -p "$OUT"
if [ -z "$S1_BIN" ]; then
  S1="$OUT/stage1"
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || {
    cat "$OUT/build.log" >&2
    exit 1
  }
fi

fail=0
checks=0
sec=""
rc=0
S1_THREADS=""
S1_CPUS=""
# bad TEXT...: a failed check.
bad() {
  echo "stage1-guards: FAIL [$sec] $*"
  fail=1
}
# s1 LIB ARGS...: stage1 with STAVE_STD_DIR=LIB (and STAVE_THREADS=$S1_THREADS when set): stdout in
# $OUT/o, stderr in $OUT/e, the exit status in rc.
s1() {
  s1_lib="$1"
  shift
  rc=0
  # shellcheck disable=SC2086
  env -u STAVE_THREADS -u STAVE_SEMA_SHUFFLE ${S1_THREADS:+STAVE_THREADS=$S1_THREADS} STAVE_STD_DIR="$s1_lib" \
    ${S1_CPUS:+taskset -c "$S1_CPUS"} timeout 300 "$S1" "$@" >"$OUT/o" 2>"$OUT/e" </dev/null || rc=$?
}
# s1_par LIB LIST ARGS...: `s1 LIB check FILE ARGS...` for every FILE of LIST (one path per line,
# no blanks in a path or an arg), in parallel: line N's stdout, stderr, and exit status in
# $OUT/par/N.o, N.e, N.rc. s1_at N then holds run N as s1 holds its own.
s1_par() {
  sp_lib="$1"
  sp_list="$2"
  shift 2
  rm -rf "$OUT/par"
  mkdir -p "$OUT/par"
  awk '{ print NR, $0 }' "$sp_list" | SP_LIB="$sp_lib" SP_DIR="$OUT/par" SP_S1="$S1" SP_ARGS="$*" \
    xargs -P "$(nproc)" -L 1 sh -c '
      rc=0
      # shellcheck disable=SC2086
      env -u STAVE_THREADS -u STAVE_SEMA_SHUFFLE STAVE_STD_DIR="$SP_LIB" \
        timeout 300 "$SP_S1" check "$2" $SP_ARGS >"$SP_DIR/$1.o" 2>"$SP_DIR/$1.e" </dev/null || rc=$?
      echo "$rc" >"$SP_DIR/$1.rc"' sh
}
s1_at() {
  cp "$OUT/par/$1.o" "$OUT/o"
  cp "$OUT/par/$1.e" "$OUT/e"
  rc=$(cat "$OUT/par/$1.rc")
}
# expect_rc NAME WANT: the last s1 run exited WANT; status 1 if not.
expect_rc() {
  checks=$((checks + 1))
  if [ "$rc" != "$2" ]; then
    bad "$1: exit $rc, want $2 ($(head -c 300 "$OUT/e" | tr '\n' ' '))"
    return 1
  fi
}
# The four checks below report through `bad` and always return 0 (a failed check never stops the run).
# same_out NAME FILE: the last stdout is FILE.
same_out() {
  checks=$((checks + 1))
  if ! cmp -s "$2" "$OUT/o"; then
    bad "$1: stdout is not $2 ($(diff "$2" "$OUT/o" | head -n 6 | tr '\n' '|'))"
  fi
}
# no_out NAME: the last stdout is empty.
no_out() {
  checks=$((checks + 1))
  if [ -s "$OUT/o" ]; then
    bad "$1: stdout is not empty ($(head -c 200 "$OUT/o" | tr '\n' ' '))"
  fi
}
# err_has NAME TEXT: the last stderr contains TEXT.
err_has() {
  checks=$((checks + 1))
  if ! grep -qF -e "$2" "$OUT/e"; then
    bad "$1: stderr lacks \`$2\` ($(head -c 200 "$OUT/e" | tr '\n' ' '))"
  fi
}
# row_ends NAME TEXT: some line of the last stdout ends with TEXT.
row_ends() {
  checks=$((checks + 1))
  if ! awk -v w="$2" '{ n = length($0) - length(w); if (n >= 0 && substr($0, n + 1) == w) f = 1 } END { exit !f }' "$OUT/o"; then
    bad "$1: no output line ends with \`$2\`"
  fi
}
# rep CHAR N: CHAR N times.
rep() { head -c "$2" /dev/zero | tr '\0' "$1"; }
# codes: the error codes of the last stderr, one per line, in order.
codes() { grep -o '"code":"E[0-9]*"' "$OUT/e" | cut -d'"' -f4 || true; }

sec_borrowcheck() {
  for f in "$ROOT"/tests/borrowcheck/*.stv "$ROOT"/tests/borrowcheck/std/*.stv "$ROOT"/tests/borrowcheck/holes/*.stv; do
    [ -f "$f" ] || continue
    printf '%s\n' "$f"
  done >"$OUT/borrowcheck.list"
  s1_par "$ROOT" "$OUT/borrowcheck.list"
  acc=0
  rej=0
  n=0
  while IFS= read -r f; do
    n=$((n + 1))
    name="${f#"$ROOT"/}"
    head -n 1 "$f" | grep -Eq '^// model: (ok|gap|exit [0-9]+|[a-z0-9_-]+ [0-9]+ [0-9]+)$' || bad "$name: no \`// model:\` header on line 1"
    s1_at "$n"
    case "$f" in
      "$ROOT"/tests/borrowcheck/holes/*)
        rej=$((rej + 1))
        if expect_rc "$name rejected" 1; then
          checks=$((checks + 1))
          grep -Eq 'E[0-9]{4}' "$OUT/e" || bad "$name rejected: no error code on stderr"
        fi
        ;;
      *)
        acc=$((acc + 1))
        if expect_rc "$name accepted" 0; then no_out "$name accepted"; fi
        ;;
    esac
  done <"$OUT/borrowcheck.list"
  [ "$acc" -ge 50 ] || bad "only $acc accepted programs: discovery is broken"
  [ "$rej" -ge 100 ] || bad "only $rej holes: discovery is broken"
  echo "stage1-guards: borrowcheck: $acc accepted, $rej rejected"
}

sec_langmd() {
  d="$CONF/langmd"
  w="$OUT/langmd"
  mkdir -p "$w"
  # the blocks, b_N: each line, then a final newline
  if ! awk -v dir="$w" '
    { t = $0; gsub(/^[ \t]+|[ \t]+$/, "", t) }
    !inb && t == "```stave" { inb = 1; f = dir "/b_" (n + 0); printf "" > f; lines = 0; next }
    inb && t == "```" { if (lines == 0) print "" >> f; close(f); inb = 0; n++; next }
    inb { print $0 >> f; lines++ }
    END { if (inb) { print "unterminated block" > "/dev/stderr"; exit 1 } print n + 0 > (dir "/count") }
  ' "$ROOT/LANG.md"; then
    bad "LANG.md has an unterminated \`\`\`stave block"
    return 0
  fi
  nblocks=$(cat "$w/count")
  [ "$nblocks" -ge 5 ] || bad "LANG.md has only $nblocks Stave blocks"
  # the manifest, one row per entry: n mode target needs stdout (`-` for a missing key)
  awk '
    function emit() { if (have) printf "%s\t%s\t%s\t%s\t%s\n", n, mode, target, needs, stdout }
    /^\[\[block\]\]/ { emit(); have = 1; n = "-"; mode = "-"; target = "-"; needs = "-"; stdout = "-"; next }
    /^[ \t]*(#|$)/ { next }
    {
      eq = index($0, " = ")
      if (eq == 0) { print "BAD\t" $0; next }
      k = substr($0, 1, eq - 1); v = substr($0, eq + 3)
      if (k == "n") { n = v; next }
      if (v !~ /^".*"$/) { print "BAD\t" $0; next }
      v = substr(v, 2, length(v) - 2)
      if (k == "mode") mode = v
      else if (k == "target") target = v
      else if (k == "needs") needs = v
      else if (k == "stdout") stdout = v
      else print "BAD\t" $0
    }
    END { emit() }
  ' "$d/manifest.toml" >"$w/manifest.tsv"
  tab=$(printf '\t')
  i=0
  while IFS="$tab" read -r en mode target needs stdout; do
    if [ "$en" = BAD ]; then
      bad "manifest.toml: cannot read \`$mode\`"
      continue
    fi
    checks=$((checks + 1))
    [ "$en" = "$i" ] || bad "manifest.toml: entry $i has n = $en"
    case "$mode" in check | build | run) ;; *) bad "manifest.toml: block $i: mode \`$mode\`" ;; esac
    if [ "$stdout" != "-" ] && [ "$mode" != run ]; then bad "manifest.toml: block $i: \`stdout\` only for run"; fi
    if [ "$stdout" = "-" ] && [ "$mode" = run ]; then bad "manifest.toml: block $i: run needs \`stdout\`"; fi
    if [ "$stdout" != "-" ] && [ ! -f "$d/$stdout" ]; then bad "manifest.toml: block $i: no file $stdout"; fi
    {
      if [ "$needs" != "-" ]; then
        echo '//~ PARSE-ONLY'
      else
        [ "$mode" != check ] || echo '//~ CHECK-ONLY'
        [ "$stdout" = "-" ] || echo "//~ STDOUT $stdout"
        [ "$target" = "-" ] || echo "//~ TARGET $target"
      fi
      [ -f "$w/b_$i" ] && cat "$w/b_$i"
    } >"$w/want_$i" || true
    if [ ! -f "$d/block_$i.stv" ]; then
      bad "block_$i.stv is missing"
    else
      case "$(head -n 1 "$d/block_$i.stv")" in "// LANG.md block $i: "*) ;; *) bad "block_$i.stv: line 1 is not \`// LANG.md block $i: ...\`" ;; esac
      tail -n +2 "$d/block_$i.stv" >"$w/have_$i"
      cmp -s "$w/have_$i" "$w/want_$i" || bad "block_$i.stv is not LANG.md block $i under the header of its manifest entry ($(diff "$w/want_$i" "$w/have_$i" | head -n 4 | tr '\n' '|'))"
    fi
    if [ -f "$w/b_$i" ] && { grep -q '\.\.$' "$w/b_$i" || grep -qF '{ .. }' "$w/b_$i"; }; then bad "LANG.md block $i has a placeholder"; fi
    i=$((i + 1))
  done <"$w/manifest.tsv"
  [ "$i" = "$nblocks" ] || bad "manifest.toml has $i entries, LANG.md has $nblocks blocks"
  for f in "$d"/block_*.stv; do
    [ -f "$f" ] || continue
    k="${f##*/block_}"
    k="${k%.stv}"
    case "$k" in '' | *[!0-9]*) bad "$f: not block_N.stv"; continue ;; esac
    [ "$k" -lt "$nblocks" ] || bad "$f: LANG.md has no block $k"
  done
  s1 "$ROOT" test "$d"
  if expect_rc "stage1 test tests/conformance/langmd" 0; then
    checks=$((checks + 1))
    grep -qE "^conformance: .* ${nblocks} passed, 0 failed, 0 malformed, 0 not run, 0 not run \(stage not implemented\)$" "$OUT/o" ||
      bad "stage1 test tests/conformance/langmd: not all $nblocks blocks passed ($(tail -n 1 "$OUT/o"))"
  fi
  echo "stage1-guards: langmd: $nblocks blocks"
}

sec_effects() {
  e="$CONF/effects"
  s1 "$PINNED" effects "$e/report" --json
  if expect_rc "effects report --json" 0; then same_out "effects report --json" "$e/report/expected.json"; fi
  s1 "$PINNED" effects "$e/report"
  if expect_rc "effects report" 0; then
    row_ends "effects report" ": main.add_wrap: none" || true
    row_ends "effects report" ": main.depth: trap rec" || true
    row_ends "effects report" ": main.main: trap rec unsafe" || true
  fi
  s1 "$ROOT" effects "$e/trap_neg.stv"
  if expect_rc "effects trap_neg" 1; then
    row_ends "effects trap_neg" ": main.h: trap" || true
    err_has "effects trap_neg" "E1401" || true
    err_has "effects trap_neg" '`main.g` denies `trap`, but it reaches `main.h`, which may trap' || true
  fi
  s1 "$ROOT" effects "$e/unknown_effect.stv" --json
  if expect_rc "effects unknown_effect" 1; then
    no_out "effects unknown_effect" || true
    err_has "effects unknown_effect" '"code":"E1404"' || true
  fi
  s1 "$ROOT" effects --release
  expect_rc "effects --release" 2 || true
  echo "stage1-guards: effects: done"
}

sec_loops() {
  for c in loops_forms loops_verdicts; do
    s1 "$PINNED" loops "$CONF/driver/$c.stv" --json
    if expect_rc "loops $c --json" 0; then same_out "loops $c --json" "$CONF/driver/$c.expected.json"; fi
  done
  s1 "$PINNED" loops "$CONF/driver/loops_forms.stv"
  if expect_rc "loops loops_forms" 0; then
    for want in \
      " main.product range ready" \
      " main.neighbor range blocked neighbor" \
      " main.plain range sequential not-indexed" \
      " main.others while unread" \
      " main.others loop unread" \
      " main.others element sequential not-indexed" \
      " main.others iter unread" \
      " main.others chunk chunk" \
      " main.Cols.total range blocked call main.Cols.first" \
      " main.copy_all range sequential element-type"; do
      row_ends "loops loops_forms" "$want" || true
    done
    rows=$(($(wc -l <"$OUT/o") - 1))
    last=$(tail -n 1 "$OUT/o")
    checks=$((checks + 1))
    case "$last" in
      "loops: "*" unread")
        total=$(printf '%s\n' "${last#loops: }" | awk -F', ' '{ t = 0; for (i = 1; i <= NF; i++) { split($i, a, " "); t += a[1] } print t }')
        [ "$total" = "$rows" ] || bad "loops loops_forms: the summary counts $total loops, the output has $rows rows"
        ;;
      *) bad "loops loops_forms: last line is not a \`loops: ... unread\` summary: $last" ;;
    esac
  fi
  s1 "$ROOT" loops "$CONF/effects/unknown_effect.stv"
  if expect_rc "loops unknown_effect" 1; then
    no_out "loops unknown_effect" || true
    err_has "loops unknown_effect" "E1404" || true
  fi
  s1 "$ROOT" loops "$CONF/effects/unknown_effect.stv" --json
  if expect_rc "loops unknown_effect --json" 1; then
    no_out "loops unknown_effect --json" || true
    err_has "loops unknown_effect --json" '"code":"E1404"' || true
  fi
  # the check's passes after the call graph reject these: the rank check, the effect pass
  for c in fn_value_writes/once_ptr_store:E1405 trap_neg:E1401; do
    s1 "$ROOT" loops "$CONF/effects/${c%%:*}.stv"
    if expect_rc "loops ${c%%:*}" 1; then
      no_out "loops ${c%%:*}" || true
      err_has "loops ${c%%:*}" "${c#*:}" || true
    fi
  done
  s1 "$ROOT" loops --release
  expect_rc "loops --release" 2 || true
  s1 "$ROOT" loops /no/such/package
  expect_rc "loops /no/such/package" 2 || true
  echo "stage1-guards: loops: done"
}

sec_dup() {
  r="$DUP/report"
  s1 "$PINNED" dup "$r"
  if expect_rc "dup report" 0; then same_out "dup report" "$DUP/expected.txt" || true; fi
  for t in 1 7; do
    S1_THREADS="$t"
    s1 "$PINNED" dup "$r"
    S1_THREADS=""
    if expect_rc "dup report, STAVE_THREADS=$t" 0; then same_out "dup report, STAVE_THREADS=$t" "$DUP/expected.txt" || true; fi
  done
  for t in 1 7; do
    S1_THREADS="$t"
    s1 "$PINNED" dup "$DUP/near" --near
    S1_THREADS=""
    if expect_rc "dup --near, STAVE_THREADS=$t" 0; then same_out "dup --near, STAVE_THREADS=$t" "$DUP/near.txt" || true; fi
  done
  s1 "$PINNED" dup "$DUP/near" --near --json
  if expect_rc "dup --near --json" 0; then same_out "dup --near --json" "$DUP/near.json" || true; fi
  s1 "$PINNED" dup "$DUP/near" --near --baseline "$DUP/baseline.txt"
  expect_rc "dup --near --baseline" 2 || true
  s1 "$PINNED" dup "$r" --write-baseline "$OUT/dup-baseline.txt"
  if expect_rc "dup --write-baseline" 0 && no_out "dup --write-baseline"; then
    checks=$((checks + 1))
    cmp -s "$DUP/baseline.txt" "$OUT/dup-baseline.txt" || bad "dup --write-baseline: the baseline is not $DUP/baseline.txt ($(diff "$DUP/baseline.txt" "$OUT/dup-baseline.txt" | head -n 6 | tr '\n' '|'))"
  fi
  s1 "$PINNED" dup "$r" --baseline "$DUP/baseline.txt"
  if expect_rc "dup --baseline on its own tree" 0 && no_out "dup --baseline on its own tree"; then
    checks=$((checks + 1))
    [ ! -s "$OUT/e" ] || bad "dup --baseline on its own tree: stderr is not empty ($(head -c 200 "$OUT/e" | tr '\n' ' '))"
  fi
  # a planted new duplicate fails and names the fn to call
  pl="$OUT/dup-planted"
  mkdir -p "$pl/src"
  cp "$r/stave.toml" "$pl/"
  for f in main util geo; do cp "$r/src/$f.stv" "$pl/src/"; done
  printf '%s\n' 'pub fn fold31(ws: &[u32]) -> u32 {' '    let mut r: u32 = 0;' '    for j in 0..ws.len() {' '        r = r *% 31u32 +% ws[j];' '    }' '    return r;' '}' >"$pl/src/extra.stv"
  printf '%s\n' 'src/extra.stv:1: new duplicate (exact, size 13): `extra.fold31` is the same code as `util.sum_mix` (src/util.stv:7): call it instead' 'dup: 1 new duplicates not in the baseline' >"$OUT/dup-planted.want"
  s1 "$PINNED" dup "$pl" --baseline "$DUP/baseline.txt"
  if expect_rc "dup planted duplicate" 1; then same_out "dup planted duplicate" "$OUT/dup-planted.want" || true; fi
  # a class that goes away passes, with a note
  fw="$OUT/dup-fewer"
  mkdir -p "$fw/src"
  cp "$r/stave.toml" "$fw/"
  for f in util geo; do cp "$r/src/$f.stv" "$fw/src/"; done
  sed 's/h = h \*% 31u32 +% xs\[i\];/h = h *% 37u32 +% xs[i];/' "$r/src/main.stv" >"$fw/src/main.stv"
  s1 "$PINNED" dup "$fw" --baseline "$DUP/baseline.txt"
  if expect_rc "dup fewer classes" 0 && no_out "dup fewer classes"; then
    err_has "dup fewer classes" "1 baseline classes no longer occur" || true
  fi
  # a 40-deep fn type DAG over `u8` (std's methods make it a `Self` type): 3^40 leaves as a tree
  dd="$OUT/dup-deep"
  mkdir -p "$dd/src"
  printf '%s\n' 'name = "deep"' 'kind = "bin"' 'version = "0.1.0"' >"$dd/stave.toml"
  cp "$CONF/run/doubling_fn_type.stv" "$dd/src/main.stv"
  s1 "$ROOT" dup "$dd"
  if expect_rc "dup doubling fn type" 0; then out_has "dup doubling fn type" "dup: 0 classes (0 exact, 0 up to Self, 0 forwards) over " || true; fi
  # the check's passes after the call graph reject these: the rank check, the effect pass
  for c in fn_value_writes/once_ptr_store:E1405 trap_neg:E1401; do
    s1 "$ROOT" dup "$CONF/effects/${c%%:*}.stv"
    if expect_rc "dup ${c%%:*}" 1; then
      no_out "dup ${c%%:*}" || true
      err_has "dup ${c%%:*}" "${c#*:}" || true
    fi
  done
  # usage errors
  s1 "$PINNED" dup "$r" --baseline "$r/no-such-baseline.txt"
  expect_rc "dup missing baseline" 2 || true
  printf '%s\n' 'exact only.one' >"$OUT/dup-bad-baseline.txt"
  s1 "$PINNED" dup "$r" --baseline "$OUT/dup-bad-baseline.txt"
  if expect_rc "dup bad baseline" 2; then err_has "dup bad baseline" "at least two fn paths" || true; fi
  s1 "$PINNED" dup --json --write-baseline x
  expect_rc "dup --json --write-baseline" 2 || true
  echo "stage1-guards: dup: done"
}

sec_bounds() {
  prog="$CONF/driver/bounds_report.stv"
  s1 "$ROOT" bounds-report "$prog" --json --unknown
  if expect_rc "bounds-report --json --unknown" 0; then same_out "bounds-report --json --unknown" "$CONF/driver/bounds_report.expected.json"; fi
  s1 "$ROOT" bounds-report "$prog" --unknown
  if expect_rc "bounds-report --unknown" 0; then
    rows=$(($(wc -l <"$OUT/o") - 1))
    last=$(tail -n 1 "$OUT/o")
    checks=$((checks + 1))
    case "$last" in
      "bounds-report: always "*", proved "*)
        total=$(printf '%s\n' "${last#bounds-report: }" | awk -F', ' '{ t = 0; for (i = 1; i <= NF; i++) { split($i, a, " "); if (a[1] != "unreached" && a[1] != "proved") t += a[2] } print t }')
        [ "$total" = "$rows" ] || bad "bounds-report --unknown: the summary counts $total rows, the output has $rows"
        ;;
      *) bad "bounds-report --unknown: last line is not a \`bounds-report: ... proved\` summary: $last" ;;
    esac
    grep -E ': [a-z]+ (always|last-turn|weak): ' "$OUT/o" >"$OUT/bounds.few" || true
    printf '%s\n' "$last" >>"$OUT/bounds.few"
  fi
  s1 "$ROOT" bounds-report "$prog"
  if expect_rc "bounds-report" 0; then same_out "bounds-report" "$OUT/bounds.few"; fi
  for c in unknown_effect:E1404 fn_value_writes/once_ptr_store:E1405 trap_neg:E1401; do
    s1 "$ROOT" bounds-report "$CONF/effects/${c%%:*}.stv"
    if expect_rc "bounds-report ${c%%:*}" 1; then
      no_out "bounds-report ${c%%:*}" || true
      err_has "bounds-report ${c%%:*}" "${c#*:}" || true
    fi
  done
  s1 "$ROOT" bounds-report "$CONF/effects/unknown_effect.stv" --json
  if expect_rc "bounds-report unknown_effect --json" 1; then
    no_out "bounds-report unknown_effect --json" || true
    err_has "bounds-report unknown_effect --json" '"code":"E1404"' || true
  fi
  s1 "$ROOT" bounds-report --release
  expect_rc "bounds-report --release" 2 || true
  s1 "$ROOT" bounds-report /no/such/package
  expect_rc "bounds-report /no/such/package" 2 || true
  s1 "$ROOT" loops "$prog" --unknown
  expect_rc "loops --unknown" 2 || true
  echo "stage1-guards: bounds: done"
}

sec_traps() {
  prog="$CONF/driver/trap_report.stv"
  s1 "$ROOT" trap-report "$prog" --json --unknown
  if expect_rc "trap-report --json --unknown" 0; then
    same_out "trap-report --json --unknown" "$CONF/driver/trap_report.expected.json"
    cp "$OUT/o" "$OUT/traps.all"
    rows=$(grep -vc -e '"fn_row":true' -e '"proved_row":true' -e '"summary":true' "$OUT/traps.all")
    checks=$((checks + 2))
    grep -q "^{\"report\":\"trap-report\",\"summary\":true,\"rows\":$rows,\"not_printed\":0," "$OUT/traps.all" || bad "trap-report --json --unknown: the summary counts other rows than the $rows of the output"
    places=$(grep -c -e '"entry":false,"place":"[a-z-]*","at_call":\[\],"inside":\[\]' "$OUT/traps.all")
    total=$(grep '"summary":true' "$OUT/traps.all" | sed 's/"operators".*//' | grep -o '"places":[0-9]*' | awk -F: '{ t += $2 } END { print t }')
    [ "$places" = "$total" ] || bad "trap-report --json --unknown: the kinds count $total places, the output has $places"
  fi
  s1 "$ROOT" trap-report "$prog" --json --unknown --kind overflow
  if expect_rc "trap-report --kind overflow" 0; then
    grep -e '"kind":"overflow"' -e '"at_call":\[[^]]*"overflow"' -e '"inside":\[[^]]*"overflow"' -e '"reach":\[[^]]*"overflow"' -e '"can_trap":null' "$OUT/traps.all" | grep -v '"summary":true' >"$OUT/traps.kind" || true
    grep -v '"summary":true' "$OUT/o" >"$OUT/traps.got" || true
    mv "$OUT/traps.got" "$OUT/o"
    same_out "trap-report --kind overflow" "$OUT/traps.kind"
  fi
  s1 "$ROOT" trap-report "$prog" --unknown
  if expect_rc "trap-report --unknown" 0; then
    grep -E '^[^ ]+: [^ ]+: [a-z-]+ [a-z]+ (always|last-turn|weak): ' "$OUT/o" >"$OUT/traps.few" || true
    left=$(($(grep -vc -e '^trap-report: ' -e ': can trap: ' -e ': not looked at: ' "$OUT/o") - $(wc -l <"$OUT/traps.few")))
    grep '^trap-report: ' "$OUT/o" | sed "s/^trap-report: 0 places not printed/trap-report: $left places not printed/" >>"$OUT/traps.few"
  fi
  s1 "$ROOT" trap-report "$prog"
  if expect_rc "trap-report" 0; then same_out "trap-report" "$OUT/traps.few"; fi
  s1 "$ROOT" bounds-report "$CONF/driver/bounds_report.stv" --json --unknown
  expect_rc "bounds-report --json --unknown" 0 || true
  grep -v '"summary":true' "$OUT/o" | sed 's/"copies":[0-9]*,//' | LC_ALL=C sort >"$OUT/traps.bounds"
  s1 "$ROOT" trap-report "$CONF/driver/bounds_report.stv" --json --unknown --kind bounds
  if expect_rc "trap-report bounds_report" 0; then
    grep '"kind":"bounds","entry":false' "$OUT/o" | grep -v -E '"why":"(guarded|by-type|unreached)"' |
      sed -e 's/"report":"trap-report"/"report":"bounds-report"/' -e 's/,"kind":"bounds".*/}/' -e 's/"copies":[0-9]*,//' | LC_ALL=C sort >"$OUT/traps.got"
    mv "$OUT/traps.got" "$OUT/o"
    same_out "the bounds rows of trap-report" "$OUT/traps.bounds"
  fi
  for c in unknown_effect:E1404 fn_value_writes/once_ptr_store:E1405 trap_neg:E1401; do
    s1 "$ROOT" trap-report "$CONF/effects/${c%%:*}.stv"
    if expect_rc "trap-report ${c%%:*}" 1; then
      no_out "trap-report ${c%%:*}" || true
      err_has "trap-report ${c%%:*}" "${c#*:}" || true
    fi
  done
  for c in "--kind nothing" "--kind" "--release" "/no/such/package" "$CONF/effects/contract_lowering_gap.stv"; do
    # shellcheck disable=SC2086
    s1 "$ROOT" trap-report $c
    expect_rc "trap-report $c" 2 || true
    no_out "trap-report $c" || true
  done
  s1 "$ROOT" bounds-report "$prog" --kind bounds
  expect_rc "bounds-report --kind" 2 || true
  echo "stage1-guards: traps: done"
}

sec_schema() {
  if ! perl -MJSON::PP -e 1 2>/dev/null; then
    bad "perl with JSON::PP is needed"
    return 0
  fi
  : >"$OUT/diag-lines.jsonl"
  find "$CONF" -mindepth 2 -maxdepth 2 -name 'neg_*.stv' | LC_ALL=C sort >"$OUT/neg.list"
  s1_par "$ROOT" "$OUT/neg.list" --diagnostics json
  n=0
  while IFS= read -r f; do
    n=$((n + 1))
    s1_at "$n"
    if [ "$rc" -gt 2 ]; then bad "check $f: exit $rc ($(head -c 200 "$OUT/e" | tr '\n' ' '))"; fi
    grep '^{' "$OUT/e" >>"$OUT/diag-lines.jsonl" || true
  done <"$OUT/neg.list"
  s1 "$ROOT" check "$CONF/langmd/block_0.stv" --timings --diagnostics json
  if expect_rc "check --timings --diagnostics json" 0; then
    grep '^{' "$OUT/e" >>"$OUT/diag-lines.jsonl" || true
  fi
  s1 "$ROOT" check "$CONF/suggest/promise.stv" --suggest=all --diagnostics json
  if expect_rc "check --suggest=all --diagnostics json" 0; then
    grep -q '"severity":"suggestion"' "$OUT/e" || bad "check --suggest=all printed no suggestion"
    grep '^{' "$OUT/e" >>"$OUT/diag-lines.jsonl" || true
  fi
  [ "$n" -ge 100 ] || bad "only $n negative programs: discovery is broken"
  dlines=$(wc -l <"$OUT/diag-lines.jsonl" | tr -d ' \t')
  [ "$dlines" -ge 100 ] || bad "only $dlines JSON diagnostic lines: discovery or --diagnostics json is broken"
  checks=$((checks + 1))
  if ! perl "$ROOT/tools/ci-step/guards/diag-schema.pl" "$ROOT/contracts/diagnostics.schema.json" "$OUT/diag-lines.jsonl" >"$OUT/diag-schema.out" 2>&1; then
    head -n 20 "$OUT/diag-schema.out"
    bad "diagnostic lines break the schema or its rules ($(wc -l <"$OUT/diag-schema.out" | tr -d ' ') output lines, first 20 above)"
  fi
  echo "stage1-guards: schema: $n programs, $(tail -n 1 "$OUT/diag-schema.out")"
}

# out_has NAME TEXT: the last stdout or stderr contains TEXT.
out_has() {
  checks=$((checks + 1))
  if ! cat "$OUT/o" "$OUT/e" | grep -qF -e "$2"; then
    bad "$1: no output holds \`$2\` ($(cat "$OUT/o" "$OUT/e" | head -c 300 | tr '\n' ' '))"
  fi
}

# `stave fix` and the conformance `.fixed` rule: a dry run prints the diagnostics of the files on
# disk; a symlink's target is written; a read-only or hard-linked file, one loaded twice, and one
# whose rewrite would change its group are refused; errors a fix uncovers are listed (not in a
# JSON stream); fixes an error holds back are named; the runner fails a test whose exact suggestion has no `.fixed` file and a
# `.fixed` no rule compares.
sec_fix() {
  w="$OUT/fix"
  mkdir -p "$w/conf/suggest/pkg/src"
  printf '%s\n' 'fn a() -> u32 { return 1u32; } rec fn b() -> u32 { return 1u32; }' '' 'rec fn g<T: Copy>(x: T) -> T {' '    return x;' '}' '' 'fn main() -> i32 {' '    return (a() +% b() +% g::<u32>(1u32)) as% i32;' '}' >"$w/dry.stv"
  cp "$w/dry.stv" "$w/dry.orig"
  s1 "$ROOT" fix "$w/dry.stv" --dry-run
  if expect_rc "fix --dry-run" 0; then
    err_has "fix --dry-run: the positions on disk" "dry.stv:3:8: warning[E1411]" || true
    err_has "fix --dry-run: the summary names the target" "stave: would apply 1 fix to 1 file in 1 round for " || true
    checks=$((checks + 1))
    cmp -s "$w/dry.stv" "$w/dry.orig" || bad "fix --dry-run wrote the file"
  fi
  # a symlinked source file: its target is written, and the link stays a link
  mkdir -p "$w/real" "$w/lpkg/src"
  printf '%s\n' 'rec fn lone(n: u32) -> u32 {' '    return n +% 1u32;' '}' '' 'fn main() -> i32 {' '    return lone(1u32) as% i32;' '}' >"$w/real/main.stv"
  printf '%s\n' 'name = "lpkg"' >"$w/lpkg/stave.toml"
  ln -s ../../real/main.stv "$w/lpkg/src/main.stv"
  s1 "$ROOT" fix "$w/lpkg"
  if expect_rc "fix through a symlink" 0; then
    checks=$((checks + 1))
    [ -L "$w/lpkg/src/main.stv" ] || bad "fix through a symlink replaced the link"
    checks=$((checks + 1))
    [ "$(head -n 1 "$w/real/main.stv")" = 'fn lone(n: u32) -> u32 {' ] || bad "fix through a symlink did not write its target"
  fi
  # a read-only file and one with another hard link are refused before anything is written
  cp "$w/dry.orig" "$w/ro.stv"
  chmod 0444 "$w/ro.stv"
  s1 "$ROOT" fix "$w/ro.stv"
  if expect_rc "fix of a read-only file" 2; then
    err_has "fix of a read-only file" "cannot fix ro.stv: it is read-only; no file was changed" || true
    checks=$((checks + 1))
    cmp -s "$w/ro.stv" "$w/dry.orig" || bad "fix of a read-only file wrote it"
  fi
  cp "$w/dry.orig" "$w/hard.stv"
  ln "$w/hard.stv" "$w/hard2.stv"
  s1 "$ROOT" fix "$w/hard.stv"
  if expect_rc "fix of a hard-linked file" 2; then
    err_has "fix of a hard-linked file" "cannot fix hard.stv: it has other hard links; no file was changed" || true
  fi
  # a fix that lets a later stage run: the fix is written and the errors it uncovers are listed
  printf '%s\n' 'fn get() -> u32 {' '    return 1u32;' '}' '' 'fn main() -> i32 {' '    get();' '    let mut a: u32 = 1u32;' '    let r = &mut a;' '    let s = &mut a;' '    *r = 2u32;' '    *s = 3u32;' '    return a as% i32;' '}' >"$w/uncover.stv"
  cp "$w/uncover.stv" "$w/uncover.orig"
  s1 "$ROOT" fix "$w/uncover.stv"
  if expect_rc "fix that uncovers errors" 1; then
    err_has "fix that uncovers errors" "stave: the fixes uncovered errors an earlier error kept from being checked: E0501 at uncover.stv:" || true
    checks=$((checks + 1))
    grep -q '^    let _ = get();$' "$w/uncover.stv" || bad "fix that uncovers errors did not write the fix"
  fi
  # the uncovered line is human output: a JSON stream has only the records
  cp "$w/uncover.orig" "$w/uncover.stv"
  s1 "$ROOT" fix --diagnostics json "$w/uncover.stv"
  if expect_rc "fix --diagnostics json that uncovers errors" 1; then
    checks=$((checks + 1))
    ! grep -q 'stave: the fixes uncovered' "$OUT/e" || bad "fix --diagnostics json printed the uncovered line"
  fi
  # a warning's fix held back while the program has an error is named
  printf '%s\n' 'fn a(x: u32) -> u32 {' '    if x == 0u32 { return 0u32; }' '    return b(x - 1u32);' '}' '' 'fn b(x: u32) -> u32 {' '    return a(x);' '}' '' 'rec fn lone(x: u32) -> u32 {' '    return x;' '}' '' 'fn main() -> i32 {' '    return (a(3u32) +% lone(1u32)) as% i32;' '}' >"$w/held.stv"
  s1 "$ROOT" fix --class E1411 "$w/held.stv"
  if expect_rc "fix --class of a fix held back by an error" 1; then
    err_has "fix --class of a fix held back by an error" "stave: not applied while the program has errors: E1411; " || true
  fi
  # one file loaded as two modules (a symlink to it): the edit in one was never checked in the other
  mkdir -p "$w/twice/src"
  printf '%s\n' 'name = "tw"' 'kind = "bin"' >"$w/twice/stave.toml"
  printf '%s\n' 'pub fn f(x: u32) -> u32 {' '    return x +% 1u32;' '}' '' 'pub fn t(x: u32) -> u32 {' '    return x - 1u32;' '}' >"$w/twice/src/a.stv"
  ln -s a.stv "$w/twice/src/b.stv"
  printf '%s\n' 'import a;' 'import b;' '' 'fn main() -> i32 {' '    let mut g = a.f;' '    g = a.t;' '    return (g(1u32) +% b.f(2u32)) as% i32;' '}' >"$w/twice/src/main.stv"
  cp "$w/twice/src/a.stv" "$w/twice.orig"
  s1 "$ROOT" fix --suggest=promises "$w/twice"
  if expect_rc "fix of a file loaded twice" 2; then
    err_has "fix of a file loaded twice" "cannot fix src/b.stv: it is the same file as src/a.stv; no file was changed" || true
    checks=$((checks + 1))
    cmp -s "$w/twice/src/a.stv" "$w/twice.orig" || bad "fix of a file loaded twice wrote it"
  fi
  # a write that fails names the file as diagnostics do
  mkdir -p "$w/rodir/src"
  printf '%s\n' 'name = "rodir"' >"$w/rodir/stave.toml"
  cp "$w/real/main.stv" "$w/rodir/src/main.stv"
  sed -i 's/^fn lone/rec fn lone/' "$w/rodir/src/main.stv"
  chmod 0555 "$w/rodir/src"
  s1 "$ROOT" fix "$w/rodir"
  chmod 0755 "$w/rodir/src"
  if expect_rc "fix in a read-only directory" 2; then
    err_has "fix in a read-only directory" "cannot write src/main.stv: " || true
  fi
  # a rewrite that would give the file the caller's group instead of its own is refused
  grp=$(id -Gn | tr ' ' '\n' | grep -vx "$(id -gn)" | head -n 1)
  if [ -n "$grp" ]; then
    cp "$w/dry.orig" "$w/grp.stv"
    chgrp "$grp" "$w/grp.stv" && chmod 0640 "$w/grp.stv"
    s1 "$ROOT" fix "$w/grp.stv"
    if expect_rc "fix of a file of another group" 2; then
      err_has "fix of a file of another group" "cannot fix grp.stv: its rewrite would have another group; no file was changed" || true
      checks=$((checks + 1))
      [ "$(stat -c %G "$w/grp.stv")" = "$grp" ] || bad "fix of a file of another group changed its group"
    fi
  fi
  printf '%s\n' '//~ CHECK-ONLY' '//~ ARGS --suggest=promises' 'pub fn sum(a: u32, b: u32) -> u32 { //~ SUGGEST E1508' '    return a +% b;' '}' '' 'fn main() -> i32 {' '    return sum(1u32, 2u32) as% i32;' '}' >"$w/conf/suggest/sum.stv"
  printf '%s\n' '//~ PARSE-ONLY' 'fn main() {}' >"$w/conf/suggest/parse.stv"
  echo x >"$w/conf/suggest/parse.stv.fixed"
  printf '%s\n' 'name = "pkg"' >"$w/conf/suggest/pkg/stave.toml"
  printf '%s\n' '//~ CHECK-ONLY' 'fn main() {}' >"$w/conf/suggest/pkg/src/main.stv"
  echo x >"$w/conf/suggest/pkg/src/main.stv.fixed"
  s1 "$ROOT" test "$w/conf"
  if expect_rc ".fixed rule" 1; then
    out_has ".fixed rule: an exact suggestion needs one" "fix: a suggestion has an exact fix, and the test has no \`.fixed\` file"
    out_has ".fixed rule: one beside a PARSE-ONLY or package test" "fix: a \`.fixed\` file beside a PARSE-ONLY or package test is never compared"
    out_has ".fixed rule: three failures" "0 passed, 3 failed"
  fi
  echo "stage1-guards: fix: done"
}

sec_limits() {
  w="$OUT/limits"
  mkdir -p "$w"
  # a file over 4 GiB (sparse): one E0002 and nothing else
  truncate -s 4294967297 "$w/sparse.stv"
  s1 "$ROOT" check "$w/sparse.stv" --diagnostics json
  rm -f "$w/sparse.stv"
  if expect_rc "4 GiB file" 1; then
    checks=$((checks + 1))
    [ "$(codes)" = E0002 ] || bad "4 GiB file: codes are not exactly E0002 ($(codes | tr '\n' ' '))"
    err_has "4 GiB file" '"message":"source file is 4294967297 bytes, over the 4 GiB limit"' || true
  fi
  # bracket depth 10,000 is accepted
  { printf 'fn f() { let x = '; rep '(' 9999; printf '1'; rep ')' 9999; printf '; }\n'; } >"$w/d10000.stv"
  s1 "$ROOT" fmt "$w/d10000.stv"
  if expect_rc "depth 10000" 0; then
    checks=$((checks + 1))
    [ ! -s "$OUT/e" ] || bad "depth 10000: diagnostics ($(head -c 200 "$OUT/e" | tr '\n' ' '))"
  fi
  # 10,001 is E0005, after the lexical error E0006 of an earlier item; the syntax error of the
  # other item is not reported
  {
    printf '%s\n' 'fn g() { let s = f"{a+b}"; }' 'fn h() { let = ; }'
    printf 'fn f() { let x = '
    rep '(' 10000
    printf '1'
    rep ')' 10000
    printf '; }\n'
  } >"$w/d10001.stv"
  s1 "$ROOT" check "$w/d10001.stv" --diagnostics json
  if expect_rc "depth 10001" 1; then
    checks=$((checks + 1))
    [ "$(codes | tr '\n' ' ')" = "E0006 E0005 " ] || bad "depth 10001: codes are not E0006, E0005 ($(codes | tr '\n' ' '))"
  fi
  # unbalanced and too deep: E0016 only
  { printf 'fn f() { let x = '; rep '(' 10004; printf '1'; rep ')' 10003; printf '; }\n'; } >"$w/unbalanced.stv"
  s1 "$ROOT" check "$w/unbalanced.stv" --diagnostics json
  if expect_rc "unbalanced and too deep" 1; then
    checks=$((checks + 1))
    [ "$(codes | tr '\n' ' ')" = "E0016 " ] || bad "unbalanced and too deep: codes are not E0016 only ($(codes | tr '\n' ' '))"
  fi
  # long chains: the parser and printer are iterative
  { printf 'fn f(y: bool) -> bool { return '; rep '!' 100000; printf 'y; }\n'; } >"$w/unary.stv"
  { printf 'fn f(a: bool) {\n    if a { }'; yes ' else if a { }' | head -n 100000 | tr -d '\n'; printf ' else { }\n}\n'; } >"$w/elseif.stv"
  for c in unary elseif; do
    s1 "$ROOT" fmt "$w/$c.stv"
    if expect_rc "$c chain fmt" 0; then
      checks=$((checks + 1))
      [ ! -s "$OUT/e" ] || bad "$c chain fmt: diagnostics ($(head -c 200 "$OUT/e" | tr '\n' ' '))"
      s1 "$ROOT" fmt --check "$w/$c.stv"
      if expect_rc "$c chain fmt --check" 0; then no_out "$c chain fmt --check" || true; fi
    fi
  done
  echo "stage1-guards: limits: done"
}

sec_faults() {
  w="$OUT/faults"
  mkdir -p "$w"
  if [ "$(uname -m)" != x86_64 ] || ! command -v python3 >/dev/null 2>&1; then
    echo "stage1-guards: faults: skipped (needs python3 on x86-64)"
    return 0
  fi
  for p in ready_loop ready_thread unwrap_none workers fault_all mtime fault_main dispatch_trace; do
    s1 "$ROOT" build "$ROOT/tests/runtime-faults/$p.stv" -o "$w/$p"
    expect_rc "build $p" 0 || return 0
  done
  timeout 900 python3 -I "$ROOT/tools/ci-step/guards/faults.py" "$w" >"$w/report" 2>&1 || bad "faults.py exit $?"
  checks=$((checks + $(grep -vc '^skip ' "$w/report" || :)))
  while IFS= read -r l; do
    case "$l" in
      "ok "*) ;;
      "skip "*) echo "stage1-guards: faults: $l" ;;
      *) bad "$l" ;;
    esac
  done <"$w/report"
  grep -q '^ok ' "$w/report" || bad "faults.py reported no check"
  echo "stage1-guards: faults: done"
}

sec_order() {
  if ! command -v taskset >/dev/null 2>&1; then
    echo "stage1-guards: order: skipped (needs taskset)"
    return 0
  fi
  cpus=$(taskset -cp $$ | sed 's/.*: //' | awk -F, '{ for (i = 1; i <= NF; i++) { n = split($i, r, "-"); for (c = r[1]; c <= r[n]; c++) print c } }')
  one=$(echo "$cpus" | head -n 1)
  three=$(echo "$cpus" | head -n 3 | paste -sd, -)
  for p in "check drop_order_neg 1" "build drop_order_rec 0"; do
    # shellcheck disable=SC2086
    set -- $p
    n=0
    for set in "$one" "$three" "" "$one" "$three" "" "" "" ""; do
      S1_CPUS="$set"
      if [ "$1" = build ]; then
        s1 "$ROOT" build "$CONF/effects/$2.stv" -o "$OUT/order.bin"
      else
        s1 "$ROOT" "$1" "$CONF/effects/$2.stv"
      fi
      S1_CPUS=""
      expect_rc "$1 $2, CPUs ${set:-all}" "$3" || continue
      grep -v '^compiled on ' "$OUT/e" >"$OUT/order.$n" || :
      if [ "$1" = build ]; then
        err_has "$1 $2" 'unbounded (reaches rec fn `main.gq`)'
        cat "$OUT/order.bin" >>"$OUT/order.$n"
      else
        err_has "$1 $2" "drop_order_neg.stv:27:9: drop on the way"
        err_has "$1 $2" "drop_order_neg.stv:15:12: call on the way"
      fi
      checks=$((checks + 1))
      cmp -s "$OUT/order.0" "$OUT/order.$n" || bad "$1 $2, CPUs ${set:-all}: not the output of the first run"
      n=$((n + 1))
    done
  done
  echo "stage1-guards: order: done"
}

sec_unsafe_core() {
  w="$OUT/unsafe-core"
  g="$ROOT/tools/ci-step/guards"
  t="$ROOT/contracts/tables/unsafe-core.toml"
  gold=tests/golden/unsafe-report
  mkdir -p "$w"
  checks=$((checks + 1))
  if ! python3 -I -c 'import tomllib' 2>/dev/null; then
    bad "needs python3 with tomllib"
    return 0
  fi
  links=$(cd "$ROOT" && find std runtime runtime-wasm runtime-gpu compiler \( -name target -prune \) -o -type l \( -name '*.stv' -o -xtype d \) -print)
  [ -z "$links" ] || bad "a symbolic link is not read: $(echo "$links" | tr '\n' ' ')"
  python3 -I -B "$g/test_unsafe_core.py" >"$w/test.log" 2>&1 || bad "test_unsafe_core.py: $(tail -n 12 "$w/test.log" | tr '\n' '|')"
  for form in text json; do
    f="$ROOT/$gold/report.txt"
    [ "$form" = text ] || f="$ROOT/$gold/report.json"
    # shellcheck disable=SC2046
    s1 "$ROOT" unsafe-report $([ "$form" = text ] || echo --json) --table "$gold/table.toml" "$gold"
    expect_rc "unsafe-report $form" 0 || continue
    [ "${STAVE_GOLDEN:-}" != write ] || cp "$OUT/o" "$f"
    same_out "unsafe-report $form" "$f"
  done
  s1 "$ROOT" unsafe-report --json --table "$t" std runtime runtime-wasm runtime-gpu compiler
  expect_rc "unsafe-report of the tree" 0 || return 0
  cp "$OUT/o" "$w/report.json"
  : >"$w/measured"
  for p in empty map par print sort; do
    s1 "$ROOT" check "$g/unsafe-cost/$p.stv" --target x86_64-linux --timings
    expect_rc "check $p.stv" 0 || continue
    cat "$OUT/o" "$OUT/e" | awk -v p="$p" '$1 == "typeck" && $5 == "fns" { print "bodies", p, $4 }' >>"$w/measured"
  done
  unsafe_core_count "$w" "$g/unsafe-cost/print.stv"
  gate_rc=0
  python3 -I -B "$g/unsafe_core.py" "$ROOT" "$t" "$w/report.json" "$w/measured" >"$w/lines" 2>"$w/err" || gate_rc=$?
  checks=$((checks + 7))
  while IFS= read -r l; do
    case "$l" in
      "bad "*) bad "${l#bad }" ;;
      *) echo "stage1-guards: unsafe-core: ${l#note }" ;;
    esac
  done <"$w/lines"
  if [ "$gate_rc" != 0 ] && ! grep -q '^bad ' "$w/lines"; then
    bad "unsafe_core.py: exit $gate_rc ($(tail -n 3 "$w/err" | tr '\n' '|'))"
  fi
  echo "stage1-guards: unsafe-core: done"
}

unsafe_core_count() {
  vg="${STAVE_VALGRIND:-$(command -v valgrind || :)}"
  if [ -z "$vg" ] || [ "$(uname -m)" != x86_64 ]; then
    [ -z "${UNSAFE_CORE_COUNT:-}" ] || bad "instructions not counted (needs valgrind on x86-64)"
    echo "stage1-guards: unsafe-core: instructions not counted (needs valgrind on x86-64)"
    return 0
  fi
  s1 "$ROOT" build "$ROOT/compiler" --release -o "$1/compiler"
  expect_rc "build the compiler" 0 || return 0
  cpu=$(taskset -cp $$ | sed 's/.*[ ,-]//')
  rc=0
  env -u STAVE_THREADS STAVE_STD_DIR="$ROOT" timeout 600 taskset -c "$cpu" "$vg" --tool=callgrind \
    --callgrind-out-file="$1/calls" "$1/compiler" build "$2" --release --target x86_64-linux -o "$1/print" >"$OUT/o" 2>"$OUT/e" || rc=$?
  expect_rc "count instructions" 0 || return 0
  sed -n 's/.*Collected *: *\([0-9][0-9]*\)$/instructions print \1/p' "$OUT/e" >>"$1/measured"
}

for s in $sections; do
  sec="$s"
  "sec_$(echo "$s" | tr - _)"
done
if [ "$fail" != 0 ]; then
  echo "stage1-guards: FAILED" >&2
  exit 1
fi
echo "stage1-guards: ok ($checks checks: $sections)"
