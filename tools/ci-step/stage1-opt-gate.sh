#!/bin/sh
# stage1 optimizer, end to end (contracts/cli-stage1.md `stage1 ir opt`; opt-passes.md section 9
# "Behaviour"): builds stage0 (the debug build `test` leaves, or STAVE_GATE_PROFILE=release) and
# stage1 with it, then:
#
# Self build: `stave ir emit --release` of the stage1 package, `stage1 ir opt`, `stage1 ir build`
# make `stage1-fast` (verified byte-for-byte equal to `stave ir build`). A link of that chain
# stopped stops the gate with the command and its message.
#
# Fixed point: `stage1-fast ir opt` on the same emitted text prints the bytes the normal stage1
# prints, and `stage1-fast ir build` rebuilds the same bytes.
#
# Behaviour: every program of tests/conformance with run expectations (`//~ STDOUT FILE`, `//~
# EXIT N`, or `//~ STDERR-CONTAINS "..."` of a single-file program that is no part of a package,
# `expected.stdout`, `expected.exit`, or root-module run annotations of a package), built through
# `ir emit --release`, `stage1 ir opt --verify-phases`, `stage1 ir build` on x86-64 (`stave ir
# build` on AArch64, and on x86-64 checked byte-for-byte against `stave ir build`), prints that
# exits and writes stderr (a trap: its kind and site) as the plain `stave build --release` binary
# does (run in the program's directory, stdin empty), once per `TARGET` (`aarch64-linux` under
# qemu-aarch64; a program of tests/conformance/run without one: the host and `aarch64-linux`).
# Not run: the runner's `_selftest` fixtures, programs with `CHECK-ONLY` or `RESOURCE-LIMIT`, an
# `ARGS` other than `--release`, or a `TARGET` the host does not run (`-v4`, SVE, `aarch64-linux`
# without qemu-aarch64); counted by reason. Every run is under STAVE_OPT_GATE_LIMIT seconds
# (default 120). Prints the instruction totals (body lines that are not terminators) before and
# after, and the inlined rows of the `inline` dump.
#
# Times (no threshold; only with STAVE_OPT_TIMES=1, as nothing is judged and it costs six builds
# of the compiler): the normal stage1 (built by stage0), stage0's `--release` build of stage1,
# and stage1-fast, each on `build --dump=tokens,items,ast` of the stage1 sources, best of three.
#   STAVE_GOLDEN=off|write|check|measure  check (default) hashes the compiled ELFs into the
#     manifest dir as opt/elf.sha (golden-lib.sh; non-off modes skip stage0 and AArch64 targets,
#     emit IR via stage1, and check behaviour against conformance expectations); off compares
#     against stage0.
#   STAVE_STAGE1_BIN=PATH                 pre-built stage1 binary (skips stage0/stage1 build
#     when STAVE_GOLDEN is non-off).
#   tools/ci-step/run.sh stage1-opt-gate
# Internal: stage1-opt-gate.sh --one N KIND SRC TARGET EXPECTED compares one program (run in
# parallel by xargs).
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
STAVE_GOLDEN="${STAVE_GOLDEN:-check}"
. "$ROOT/tools/ci-step/golden-lib.sh"
OUT="$ROOT/target/stage1-opt-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
S1="$OUT/stage1"
if [ "$STAVE_GOLDEN" != off ] && [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  case "$STAVE_STAGE1_BIN" in
    /*) S1="$STAVE_STAGE1_BIN" ;;
    *) S1="$CALLER/$STAVE_STAGE1_BIN" ;;
  esac
  if [ ! -x "$S1" ]; then
    echo "stage1-opt-gate: STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN" >&2
    exit 2
  fi
  export STAVE_STAGE1_BIN="$S1"
fi
FAST="$OUT/stave-fast"
LIMIT="${STAVE_OPT_GATE_LIMIT:-120}"
JOBS="${STAVE_OPT_GATE_JOBS:-${STAVE_JOBS:-$(nproc)}}"
CONF="$ROOT/tests/conformance"
export STAVE_STD_DIR="$ROOT"

# lim SECONDS CMD...: the command under an alarm.
lim() { s="$1"; shift; perl -e 'alarm shift; exec @ARGV' "$s" "$@"; }
# ins FILE: the body lines that are no terminator.
ins() { grep '^  ' "$1" | grep -cvE '^  (br|cbr|switch|ret|unreachable)( |$)' || true; }
# fault_site ERR OUT: ERR with each fault's `signal:` line cut after the signal's name. Its
# thread id (spawns of other threads race for ids), pc and fn (another build is other code,
# inlined otherwise) differ between two builds and runs of one program; STDERR-CONTAINS pins
# the line where a test states it (check_expect).
fault_site() { sed -E 's/^(signal: [A-Z]+) .*$/\1/' "$1" > "$2"; }
# check_expect ANN EXP_EXIT BIN_ERR PLAIN_ERR BS PS: verifies expected exit and STDERR-CONTAINS.
check_expect() {
  perl -e '
    use strict;
    use warnings;
    my ($ann, $exp_exit, $bin_err, $plain_err, $bs, $ps) = @ARGV;
    open my $fh, "<:raw", $ann or die "cannot read $ann: $!\n";
    my @pats;
    while (my $line = <$fh>) {
      $line =~ s/\r?\n$//;
      my ($body, $st) = (undef, 0);
      for (my $i = 0; $i < length($line); $i++) {
        my $c = substr($line, $i, 1);
        if ($st == 0) {
          if (substr($line, $i, 2) eq "//") { $body = substr($line, $i + 2); last; }
          $st = 1 if $c eq q(");
          $st = 2 if $c eq q(\x27);
        } elsif ($st == 1) {
          if ($c eq "\\") { $i++; } elsif ($c eq q(")) { $st = 0; }
        } else {
          if ($c eq "\\") { $i++; } elsif ($c eq q(\x27)) { $st = 0; }
        }
      }
      next unless defined $body && $body =~ s/^~ //;
      $body =~ s/\s+$//;
      if ($body =~ /^EXIT\s+([0-9]+)$/) {
        $exp_exit = $1 + 0;
      } elsif ($body =~ /^STDERR-CONTAINS\s+"((?:\\.|[^"\\])*)"$/) {
        my $raw = $1;
        my $pat = "";
        while ($raw =~ /\G(?:([^\\]+)|\\([\\"nt]))/gc) {
          if (defined $1) { $pat .= $1; }
          elsif ($2 eq "n") { $pat .= "\n"; }
          elsif ($2 eq "t") { $pat .= "\t"; }
          else { $pat .= $2; }
        }
        push @pats, $pat;
      }
    }
    close $fh;
    if ($bs != $exp_exit) {
      if ($plain_err eq "-") {
        print "exit $bs, expected $exp_exit\n";
      } else {
        print "exit $bs, expected $exp_exit; plain build ", ($ps == $exp_exit ? "equal" : "exits $ps too"), "\n";
      }
      exit 1;
    }
    my $read_raw = sub {
      open my $f, "<:raw", $_[0] or die "cannot read $_[0]: $!\n";
      local $/;
      my $d = <$f>;
      close $f;
      defined $d ? $d : "";
    };
    my $berr = $read_raw->($bin_err);
    my $perr = $plain_err eq "-" ? "" : $read_raw->($plain_err);
    for my $p (@pats) {
      if (index($berr, $p) < 0) {
        my $disp = $p;
        $disp =~ s/\\/\\\\/g; $disp =~ s/"/\\"/g; $disp =~ s/\n/\\n/g; $disp =~ s/\t/\\t/g;
        if ($plain_err eq "-") {
          print "stderr does not contain \"$disp\"\n";
        } else {
          print "stderr does not contain \"$disp\"; plain build ", (index($perr, $p) >= 0 ? "contains it" : "misses it too"), "\n";
        }
        exit 1;
      }
    }
  ' "$@"
}

if [ "${1:-}" = "--one" ]; then
  n="$2"; kind="$3"; src="$4"; target="$5"; want="$6"
  d="$OUT/w/$n"
  rm -rf "$d"
  mkdir -p "$d"
  name=$(echo "$src" | sed "s|^$ROOT/tests/conformance/||")
  [ "$target" = "-" ] || name="$name@$target"
  tflag=""
  if [ "$target" != "-" ]; then tflag="--target $target"; fi
  if [ "$STAVE_GOLDEN" = off ]; then
    # shellcheck disable=SC2086
    lim "$LIMIT" "$S0" ir emit --release $tflag "$src" -o "$d/in.ir" > /dev/null 2> "$d/emit.err" || { echo "FAIL $name: emit refused ($(head -c 200 "$d/emit.err" | tr '\n' ' '))"; exit 0; }
    lim "$LIMIT" "$S1" ir opt --verify-phases "$d/in.ir" > "$d/out.ir" 2> "$d/opt.err" || { echo "FAIL $name: stage1 ir opt exit $? ($(head -c 300 "$d/opt.err" | tr '\n' ' '))"; exit 0; }
    if [ "$target" != aarch64-linux ] && [ "$(uname -m)" = x86_64 ]; then
      lim "$LIMIT" "$S1" ir build "$d/out.ir" -o "$d/bin" > /dev/null 2> "$d/build.err" || { echo "FAIL $name: stage1 ir build exit $? ($(head -c 300 "$d/build.err" | tr '\n' ' '))"; exit 0; }
      lim "$LIMIT" "$S0" ir build "$d/out.ir" -o "$d/bin.s0" > /dev/null 2> "$d/build0.err" || { echo "FAIL $name: stage0 ir build refused ($(head -c 300 "$d/build0.err" | tr '\n' ' '))"; exit 0; }
      cmp -s "$d/bin" "$d/bin.s0" || { echo "FAIL $name: stage1 ir build ELF differs from stage0"; exit 0; }
      rm -f "$d/bin.s0"
    else
      lim "$LIMIT" "$S0" ir build "$d/out.ir" -o "$d/bin" > /dev/null 2> "$d/build.err" || { echo "FAIL $name: ir build refused ($(head -c 300 "$d/build.err" | tr '\n' ' '))"; exit 0; }
    fi
    # shellcheck disable=SC2086
    lim "$LIMIT" "$S0" build --release $tflag "$src" -o "$d/plain" > /dev/null 2> "$d/plain.err" || { echo "FAIL $name: plain release build refused ($(head -c 200 "$d/plain.err" | tr '\n' ' '))"; exit 0; }
  else
    # shellcheck disable=SC2086
    lim "$LIMIT" "$S1" ir emit --release $tflag "$src" -o "$d/in.ir" > /dev/null 2> "$d/emit.err" || { echo "FAIL $name: stage1 ir emit refused ($(head -c 200 "$d/emit.err" | tr '\n' ' '))"; exit 0; }
    lim "$LIMIT" "$S1" ir opt --verify-phases "$d/in.ir" > "$d/out.ir" 2> "$d/opt.err" || { echo "FAIL $name: stage1 ir opt exit $? ($(head -c 300 "$d/opt.err" | tr '\n' ' '))"; exit 0; }
    lim "$LIMIT" "$S1" ir build "$d/out.ir" -o "$d/bin" > /dev/null 2> "$d/build.err" || { echo "FAIL $name: stage1 ir build exit $? ($(head -c 300 "$d/build.err" | tr '\n' ' '))"; exit 0; }
  fi
  lim "$LIMIT" "$S1" ir opt --dump=inline "$d/in.ir" > "$d/inline.txt" 2> "$d/inline.err" || { echo "FAIL $name: stage1 ir opt --dump=inline exit $? ($(head -c 300 "$d/inline.err" | tr '\n' ' '))"; exit 0; }
  inl=$(grep -c ' inline$' "$d/inline.txt" || true)
  ps=0; bs=0
  cwd="$src"
  ann="$src"
  exp_exit=0
  if [ "$kind" = pkg ]; then
    cwd="$src"
    ann="$src/src/main.stv"
    [ -f "$ann" ] || ann="$src/main.stv"
    [ -f "$ann" ] || ann="$src/src/lib.stv"
    if [ -f "$src/expected.exit" ]; then
      exp_exit=$(tr -d ' \t\r\n' < "$src/expected.exit")
    fi
  else
    cwd=$(dirname "$src")
  fi
  run=""
  [ "$target" = aarch64-linux ] && run=qemu-aarch64
  if [ "$STAVE_GOLDEN" = off ]; then
    # shellcheck disable=SC2086
    (cd "$cwd" && lim "$LIMIT" $run "$d/plain" > "$d/plain.out" 2> "$d/plain.errout" < /dev/null) || ps=$?
  fi
  # shellcheck disable=SC2086
  (cd "$cwd" && lim "$LIMIT" $run "$d/bin" > "$d/bin.out" 2> "$d/bin.errout" < /dev/null) || bs=$?
  if [ "$STAVE_GOLDEN" = off ]; then
    if [ "$want" != "-" ] && ! cmp -s "$want" "$d/bin.out"; then
      echo "FAIL $name: stdout differs from $(basename "$want") (first: $(cmp "$want" "$d/bin.out" 2>&1 | head -1)); plain build $(if cmp -s "$want" "$d/plain.out"; then echo equal; else echo differs too; fi)"
    elif [ "$want" = "-" ] && ! cmp -s "$d/plain.out" "$d/bin.out"; then
      echo "FAIL $name: stdout differs from the plain release build's (first: $(cmp "$d/plain.out" "$d/bin.out" 2>&1 | head -1))"
    elif ! msg=$(check_expect "$ann" "$exp_exit" "$d/bin.errout" "$d/plain.errout" "$bs" "$ps"); then
      printf '%s\n' "FAIL $name: $msg"
    elif [ "$ps" != "$bs" ]; then
      echo "FAIL $name: exit $bs, plain release build $ps"
    elif ! { fault_site "$d/plain.errout" "$d/plain.errsite" && fault_site "$d/bin.errout" "$d/bin.errsite" && cmp -s "$d/plain.errsite" "$d/bin.errsite"; }; then
      echo "FAIL $name: stderr differs from the plain release build's ($(head -c 200 "$d/bin.errout" | tr '\n' ' '))"
    else
      echo "OK $name $inl $(ins "$d/in.ir") $(ins "$d/out.ir")"
    fi
  elif [ "$want" != "-" ] && ! cmp -s "$want" "$d/bin.out"; then
    echo "FAIL $name: stdout differs from $(basename "$want") (first: $(cmp "$want" "$d/bin.out" 2>&1 | head -1))"
  elif ! msg=$(check_expect "$ann" "$exp_exit" "$d/bin.errout" "-" "$bs" "-1"); then
    printf '%s\n' "FAIL $name: $msg"
  else
    echo "OK $name $inl $(ins "$d/in.ir") $(ins "$d/out.ir")"
  fi
  exit 0
fi

fail=0
if [ "$STAVE_GOLDEN" = off ] || [ -z "${STAVE_STAGE1_BIN:-}" ]; then
  rm -rf "$OUT"
  mkdir -p "$OUT"
  if [ "$STAVE_GOLDEN" != off ] && [ ! -d "$ROOT/crates/stave-cli" ]; then
    seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
    PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$S1" > "$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
  else
    if [ "$PROFILE" = release ]; then cargo build -q --locked --release -p stave-cli; else cargo build -q --locked -p stave-cli; fi
    "$S0" build "$ROOT/compiler" -o "$S1" > "$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
  fi
else
  mkdir -p "$OUT"
  rm -rf "$OUT/w" "$OUT/dump" "$OUT/stage1.ir" "$OUT/stage1.opt.ir" "$OUT/stage1.opt.fast.ir" "$FAST" "$OUT/stage1-fast.2" "$OUT/elf.tmp" "$OUT/elf.tmp.sorted"
fi

ms() { echo $(( ($2 - $1) / 1000000 )); }

# Self build.
t0=$(date +%s%N)
if [ "$STAVE_GOLDEN" = off ]; then
  lim 1800 "$S0" ir emit --release "$ROOT/compiler" -o "$OUT/stage1.ir" > /dev/null 2> "$OUT/emit.err" || { echo "stage1-opt-gate: stave ir emit --release stage1 failed: $(head -c 400 "$OUT/emit.err")"; exit 1; }
else
  lim 1800 "$S1" ir emit --release "$ROOT/compiler" -o "$OUT/stage1.ir" > /dev/null 2> "$OUT/emit.err" || { echo "stage1-opt-gate: stave ir emit --release compiler failed: $(head -c 400 "$OUT/emit.err")"; exit 1; }
fi
t1=$(date +%s%N)
lim 1800 "$S1" ir opt "$OUT/stage1.ir" > "$OUT/stage1.opt.ir" 2> "$OUT/opt.err" || { echo "stage1-opt-gate: stage1 ir opt failed on the stage1 text (exit $?): $(head -c 400 "$OUT/opt.err")"; exit 1; }
t2=$(date +%s%N)
lim 1800 "$S1" ir build "$OUT/stage1.opt.ir" -o "$FAST" > /dev/null 2> "$OUT/fast.err" || { echo "stage1-opt-gate: stage1 ir build refused the optimized stage1 text: $(head -c 400 "$OUT/fast.err")"; exit 1; }
t3=$(date +%s%N)
if [ "$STAVE_GOLDEN" = off ]; then
  lim 1800 "$S0" ir build "$OUT/stage1.opt.ir" -o "$OUT/stage1-fast.s0" > /dev/null 2> "$OUT/fast0.err" || { echo "stage1-opt-gate: stave ir build refused the optimized stage1 text: $(head -c 400 "$OUT/fast0.err")"; exit 1; }
  if cmp -s "$FAST" "$OUT/stage1-fast.s0"; then
    echo "stage1-opt-gate: stage1-fast built: emit $(ms "$t0" "$t1") ms, stage1 ir opt $(ms "$t1" "$t2") ms, stage1 ir build $(ms "$t2" "$t3") ms (matches stage0 $(wc -c < "$FAST") bytes); text $(ins "$OUT/stage1.ir") -> $(ins "$OUT/stage1.opt.ir") instructions"
  else
    echo "stage1-opt-gate: stage1-fast ELF DIFF: stage1 ir build and stave ir build produced different binaries ($(cmp "$FAST" "$OUT/stage1-fast.s0" 2>&1 | head -1))"
    fail=1
  fi
else
  echo "stage1-opt-gate: stage1-fast built: emit $(ms "$t0" "$t1") ms, stage1 ir opt $(ms "$t1" "$t2") ms, stage1 ir build $(ms "$t2" "$t3") ms ($(wc -c < "$FAST") bytes); text $(ins "$OUT/stage1.ir") -> $(ins "$OUT/stage1.opt.ir") instructions"
fi

# Fixed point.
lim 1800 "$FAST" ir opt "$OUT/stage1.ir" > "$OUT/stage1.opt.fast.ir" 2> "$OUT/fast-opt.err" || { echo "stage1-opt-gate: stage1-fast ir opt failed (exit $?): $(head -c 400 "$OUT/fast-opt.err")"; exit 1; }
if cmp -s "$OUT/stage1.opt.ir" "$OUT/stage1.opt.fast.ir"; then
  echo "stage1-opt-gate: fixed point: stage1-fast prints the $(wc -c < "$OUT/stage1.opt.ir") bytes the normal stage1 prints"
else
  echo "stage1-opt-gate: FIXED POINT DIFF: stage1-fast and the normal stage1 print different text (first: $(cmp "$OUT/stage1.opt.ir" "$OUT/stage1.opt.fast.ir" 2>&1 | head -1))"
  fail=1
fi
lim 1800 "$FAST" ir build "$OUT/stage1.opt.ir" -o "$OUT/stage1-fast.2" > /dev/null 2> "$OUT/fast-build.err" || { echo "stage1-opt-gate: stage1-fast ir build failed (exit $?): $(head -c 400 "$OUT/fast-build.err")"; exit 1; }
if ! cmp -s "$FAST" "$OUT/stage1-fast.2"; then
  echo "stage1-opt-gate: stage1-fast ir build DIFF ($(cmp "$FAST" "$OUT/stage1-fast.2" 2>&1 | head -1))"
  fail=1
fi

# Behaviour.
find "$CONF" -name stave.toml | sed 's|/stave.toml$||' | LC_ALL=C sort > "$OUT/pkgs.txt"
: > "$OUT/skips.txt"
: > "$OUT/list.txt"
# todo KIND SRC ANNOTATED_FILE WANT: one program, or a skip with its reason.
todo() {
  a="$3"
  case "$2" in "$CONF"/_selftest/*) echo "runner self-test" >> "$OUT/skips.txt"; return ;; esac
  case "$2" in "$CONF"/gpu/run/*|"$CONF"/gpu/run-nodev/*) echo "GPU host run test" >> "$OUT/skips.txt"; return ;; esac
  if grep -q '^//~ \(CHECK-ONLY\|PARSE-ONLY\|RESOURCE-LIMIT\)' "$a"; then echo "check-only, parse-only, or resource-limit" >> "$OUT/skips.txt"; return; fi
  if grep '^//~ ARGS' "$a" | grep -qv '^//~ ARGS --release$'; then echo "other build flags" >> "$OUT/skips.txt"; return; fi
  tgs=$(sed -n 's|^//~ TARGET ||p' "$a")
  # a program of the run suite without a TARGET runs on the host and on AArch64, as stage0's
  # suite runs it
  if [ -z "$tgs" ]; then
    tgs="-"
    case "$2" in "$CONF"/run/*) tgs="- aarch64-linux" ;; esac
  fi
  for tg in $tgs; do
    case "$tg" in
      -|x86_64-linux|x86_64-linux-v2|x86_64-linux-v3) ;;
      aarch64-linux)
        if [ "$STAVE_GOLDEN" != off ]; then
          echo "target $tg (AArch64 programs run here only with STAVE_GOLDEN=off)" >> "$OUT/skips.txt"
          continue
        elif [ -z "$QEMU" ]; then
          echo "target $tg without qemu-aarch64" >> "$OUT/skips.txt"
          continue
        fi
        ;;
      *) echo "target $tg" >> "$OUT/skips.txt"; continue ;;
    esac
    echo "$1 $2 $tg $4" >> "$OUT/list.txt"
  done
}
QEMU=$(command -v qemu-aarch64 || true)
find "$CONF" -name '*.stv' | LC_ALL=C sort | while read -r f; do
  # a file of a package is that package's, not a program of its own
  if awk -v f="$f" '{ if (index(f, $0 "/") == 1) found = 1 } END { exit !found }' "$OUT/pkgs.txt"; then continue; fi
  w=$(sed -n 's|^//~ STDOUT ||p' "$f" | head -1)
  if [ -n "$w" ]; then
    todo file "$f" "$f" "$(dirname "$f")/$w"
  elif grep -q '^//~ \(EXIT\|STDERR-CONTAINS\) ' "$f"; then
    todo file "$f" "$f" "-"
  fi
done
while read -r p; do
  m="$p/src/main.stv"
  [ -f "$m" ] || m="$p/main.stv"
  [ -f "$m" ] || m="$p/src/lib.stv"
  w=""
  if [ -f "$p/expected.stdout" ]; then
    w="$p/expected.stdout"
  elif [ -f "$m" ]; then
    w=$(sed -n 's|^//~ STDOUT ||p' "$m" | head -1)
    [ -z "$w" ] || w="$(dirname "$m")/$w"
  fi
  if [ -n "$w" ] || [ -f "$p/expected.exit" ] || { [ -f "$m" ] && grep -q '^//~ \(EXIT\|STDERR-CONTAINS\) ' "$m"; }; then
    [ -f "$m" ] || { echo "no root module" >> "$OUT/skips.txt"; continue; }
    todo pkg "$p" "$m" "${w:--}"
  fi
done < "$OUT/pkgs.txt"
awk '{ print NR, $0 }' "$OUT/list.txt" > "$OUT/list.n"
total=$(wc -l < "$OUT/list.n")
xargs -P "$JOBS" -L 1 sh "$0" --one < "$OUT/list.n" > "$OUT/result.txt"
ok=$(grep -c '^OK ' "$OUT/result.txt" || true)
if [ "$STAVE_GOLDEN" = off ]; then
  echo "stage1-opt-gate: behaviour $ok / $total program runs match their expected stdout, exit, and stderr as the plain release build"
else
  echo "stage1-opt-gate: behaviour $ok / $total program runs match their conformance expectations"
fi
if [ -s "$OUT/skips.txt" ]; then
  echo "stage1-opt-gate: not run: $(sort "$OUT/skips.txt" | uniq -c | awk '{ c = $1; $1 = ""; sub(/^ /, ""); printf "%s%s (%d)", sep, $0, c; sep = "; " }')"
fi
awk '$1 == "OK" { inl += $3; b += $4; a += $5 } END { print "stage1-opt-gate: inlined rows " inl + 0 ", instructions " b + 0 " -> " a + 0 " over those programs" }' "$OUT/result.txt"
if grep -v '^OK ' "$OUT/result.txt"; then fail=1; fi
[ "$ok" = "$total" ] || fail=1

if [ "$STAVE_GOLDEN" != off ]; then
  if [ "$STAVE_GOLDEN" = write ] && [ "$fail" != 0 ]; then
    echo "stage1-opt-gate: not writing golden manifest after earlier failures" >&2
  else
    golden_manifest_init "$OUT/elf.tmp"
    golden_manifest_add "$OUT/elf.tmp" "stave-fast" "$FAST" || fail=1
    while read -r n kind src target want; do
      name="${src#"$CONF"/}"
      [ "$target" = "-" ] || name="$name@$target"
      if [ -f "$OUT/w/$n/bin" ]; then
        golden_manifest_add "$OUT/elf.tmp" "$name" "$OUT/w/$n/bin" || fail=1
      else
        fail=1
      fi
    done < "$OUT/list.n"
    golden_manifest_finish opt elf.sha "$OUT/elf.tmp" || fail=1
  fi
fi

# Times.
if [ "${STAVE_OPT_TIMES:-}" != 1 ]; then
  if [ "$fail" != 0 ]; then
    echo "stage1-opt-gate: FAILED" >&2
    exit 1
  fi
  echo "stage1-opt-gate: ok (STAVE_OPT_TIMES=1 adds the build times)"
  exit 0
fi
SRCS="$ROOT/compiler"
best() {
  b=""
  for i in 1 2 3; do
    s=$(date +%s%N)
    "$@" --dump=tokens,items,ast --dump-dir "$OUT/dump" > /dev/null 2>&1 || true
    e=$(date +%s%N)
    t=$(ms "$s" "$e")
    if [ -z "$b" ] || [ "$t" -lt "$b" ]; then b="$t"; fi
  done
  echo "$b"
}
mkdir -p "$OUT/dump"
if [ "$STAVE_GOLDEN" = off ]; then
  "$S0" build --release "$SRCS" -o "$OUT/stage1-release" > "$OUT/release.log" 2>&1 || { echo "stage1-opt-gate: stave build --release stage1 failed: $(head -c 300 "$OUT/release.log")"; exit 1; }
  n1=$(best "$S1" build "$SRCS")
  nr=$(best "$OUT/stage1-release" build "$SRCS")
  nf=$(best "$FAST" build "$SRCS")
  echo "stage1-opt-gate: tokens+items+ast of the stage1 sources ($(wc -c < "$OUT/dump/tokens.txt") bytes of tokens): normal stage1 $n1 ms, stage0 --release stage1 $nr ms, stage1-fast $nf ms"
else
  n1=$(best "$S1" build "$SRCS")
  nf=$(best "$FAST" build "$SRCS")
  echo "stage1-opt-gate: tokens+items+ast of the stage1 sources ($(wc -c < "$OUT/dump/tokens.txt") bytes of tokens): stage1 $n1 ms, stage1-fast $nf ms"
fi
if [ "$fail" != 0 ]; then
  echo "stage1-opt-gate: FAILED" >&2
  exit 1
fi
