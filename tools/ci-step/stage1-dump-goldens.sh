#!/bin/sh
# stage1 against the dump goldens of tests/conformance/dumps: runs `stage1 check` on each case's
# `input` against the stand-in library the test uses (`_lib_kinds` for the `kinds_`, `mir_`, and
# `flow_` cases and `ir_drop_flags`, else `_lib`; `STAVE_STD_DIR`), with `--target x86_64-linux`,
# in three runs per case, each for the golden files the case has (STAVE_JOBS cases at once,
# default nproc):
#   check:    tokens items ast strings names sigs kinds types mir flow borrow diags (`.txt`)
#   debug:    ir.txt, lir.txt                       (`--dump=ir,lir`)
#   release:  ir.release.txt, opt.release.txt       (`--release --dump=ir`; opt: see `group`)
# and compares every dump written with its golden byte for byte. A dump stage1 does not write
# because it refuses the program (exit 2, a line starting `stage1:`) is listed with that line in
# tools/ci-step/stage1-dump-goldens-known.txt as `CASE FILE: LINE`; the gate fails on a refusal
# not listed, on a listed one that is gone (equal now, or no longer refused), on a list longer
# than its `cap`, on any dump that differs or is missing without a refusal, and on any exit above
# 2. The list only shrinks: STAVE_BLESS=1 rewrites it (never past its `cap`, never while a dump
# differs). Prints a table of the files: equal, refused, different.
# STAGE1=PATH or STAVE_STAGE1_BIN=PATH uses that stage1 binary instead of building one with the
# pinned seed.
# STAVE_GOLDEN=off|write|check|measure: off/check/write run the check (write notes that
# tests/conformance/dumps/ goldens are existing hand-maintained files); measure also prints the
# golden .txt file count and total byte size.
#   tools/ci-step/run.sh stage1-dump-goldens
# Internal: stage1-dump-goldens.sh --case NAME runs the groups of one case into its records file
# (run in parallel by xargs).
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
. "$ROOT/tools/ci-step/golden-lib.sh"
OUT="$ROOT/target/stage1-dump-goldens"
S1_BIN="${STAVE_STAGE1_BIN:-${STAGE1:-}}"
if [ -n "$S1_BIN" ]; then
  case "$S1_BIN" in /*) S1="$S1_BIN" ;; *) S1="$CALLER/$S1_BIN" ;; esac
  if [ ! -x "$S1" ]; then
    echo "stage1-dump-goldens: STAVE_STAGE1_BIN is not executable: $S1" >&2
    exit 2
  fi
  export STAVE_STAGE1_BIN="$S1"
else
  S1="$OUT/stage1"
fi
DUMPS="$ROOT/tests/conformance/dumps"
KNOWN="$ROOT/tools/ci-step/stage1-dump-goldens-known.txt"
CASES_MIN=39
KINDS="tokens.txt items.txt ast.txt strings.txt names.txt sigs.txt kinds.txt types.txt mir.txt flow.txt borrow.txt diags.txt lir.txt ir.txt ir.release.txt opt.release.txt"

# note CASE FILE STATUS TEXT: one result, tab separated, into $rec.
note() { printf '%s\t%s\t%s\t%s\n' "$1" "$2" "$3" "$4" >>"$rec"; }

# group CASE TAG FLAG GOLDEN:WRITTEN...: one `stage1 check` run for the named golden files of CASE,
# FLAG ("" or --release) added; WRITTEN is the file name the dump has in the dump directory.
# WRITTEN `opt.txt` is not dumped: stage1's `--dump=opt` runs the full release pipeline (inlining
# included), stage0's only the base passes, so the golden is compared with `stage1 ir opt
# --passes=base` of the `ir.txt` the same run dumps (contracts/stage-gates.md, `lir`, `ir`, `opt`).
group() {
  g_case=$1
  g_tag=$2
  g_flag=$3
  shift 3
  g_dir="$OUT/w/$g_case.$g_tag"
  mkdir -p "$g_dir"
  g_dumps=""
  for g_p in "$@"; do
    g_w=${g_p#*:}
    [ "$g_w" != opt.txt ] || g_w=ir.txt
    case ",$g_dumps," in *",${g_w%.txt},"*) ;; *) g_dumps="${g_dumps:+$g_dumps,}${g_w%.txt}" ;; esac
  done
  g_rc=0
  # shellcheck disable=SC2086
  STAVE_STD_DIR="$std" timeout 300 "$S1" check "$DUMPS/$g_case/input" --target x86_64-linux $g_flag \
    --dump="$g_dumps" --dump-dir "$g_dir" >"$g_dir.out" 2>"$g_dir.err" </dev/null || g_rc=$?
  g_why=$(grep -m1 '^stave: ' "$g_dir.err" || true)
  if [ "$g_rc" -gt 2 ] || { [ "$g_rc" = 2 ] && [ -z "$g_why" ]; }; then
    note "$g_case" "($g_tag run)" different "exit $g_rc: $(head -c 200 "$g_dir.err" | tr '\n\t' '  ')"
  fi
  for g_p in "$@"; do
    g_g=${g_p%%:*}
    g_w=${g_p#*:}
    g_src=$g_w
    [ "$g_w" != opt.txt ] || g_src=ir.txt
    if [ -f "$g_dir/$g_src" ]; then
      if [ "$g_w" = opt.txt ]; then
        g_orc=0
        timeout 300 "$S1" ir opt --passes=base "$g_dir/ir.txt" >"$g_dir/opt.txt" 2>"$g_dir/opt.err" </dev/null || g_orc=$?
        g_owhy=$(grep -m1 '^stave: ' "$g_dir/opt.err" || true)
        if [ "$g_orc" != 0 ]; then
          if [ "$g_orc" = 2 ] && [ -n "$g_owhy" ]; then
            note "$g_case" "$g_g" refused "$g_owhy"
          else
            note "$g_case" "$g_g" different "ir opt exit $g_orc"
          fi
          continue
        fi
      fi
      if cmp -s "$DUMPS/$g_case/$g_g" "$g_dir/$g_w"; then
        note "$g_case" "$g_g" equal ""
      else
        note "$g_case" "$g_g" different "$(cmp "$DUMPS/$g_case/$g_g" "$g_dir/$g_w" 2>&1 | sed 's/^cmp: EOF on .* after /golden or dump ends after /; s/.* differ: /differ: /' | head -n 1)"
      fi
    elif [ "$g_rc" = 2 ] && [ -n "$g_why" ]; then
      note "$g_case" "$g_g" refused "$g_why"
    else
      note "$g_case" "$g_g" different "not written (exit $g_rc)"
    fi
  done
}

if [ "${1:-}" = "--case" ]; then
  name=$2
  c="$DUMPS/$name/"
  rec="$OUT/w/$name.rec"
  : >"$rec"
  case "$name" in
    kinds_* | mir_* | flow_* | ir_drop_flags) std="$DUMPS/_lib_kinds" ;;
    *) std="$DUMPS/_lib" ;;
  esac
  check=""
  for f in tokens items ast strings names sigs kinds types mir flow borrow diags; do
    [ ! -f "$c/$f.txt" ] || check="$check $f.txt:$f.txt"
  done
  debug=""
  for f in ir lir; do
    [ ! -f "$c/$f.txt" ] || debug="$debug $f.txt:$f.txt"
  done
  release=""
  [ ! -f "$c/ir.release.txt" ] || release="$release ir.release.txt:ir.txt"
  [ ! -f "$c/opt.release.txt" ] || release="$release opt.release.txt:opt.txt"
  # shellcheck disable=SC2086
  {
    [ -z "$check" ] || group "$name" check "" $check
    [ -z "$debug" ] || group "$name" debug "" $debug
    [ -z "$release" ] || group "$name" release --release $release
  }
  exit 0
fi

cap=$(sed -n 's/^cap //p' "$KNOWN")
case "$cap" in
  '' | *[!0-9]*)
    echo "stage1-dump-goldens: $KNOWN has no \`cap N\` line" >&2
    exit 1
    ;;
esac

rm -rf "$OUT/w"
mkdir -p "$OUT/w"
if [ -z "$S1_BIN" ]; then
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || {
    cat "$OUT/build.log" >&2
    exit 1
  }
fi

if [ "$STAVE_GOLDEN" = write ]; then
  echo "stage1-dump-goldens: note: tests/conformance/dumps/ goldens are existing hand-maintained files; running check"
fi

for c in "$DUMPS"/*/; do
  [ -d "$c/input" ] || continue
  basename "$c"
done >"$OUT/cases.txt"
cases=$(wc -l <"$OUT/cases.txt")
cases=$((cases))
xargs -P "${STAVE_JOBS:-$(nproc)}" -n 1 sh "$0" --case <"$OUT/cases.txt"
rec="$OUT/records.txt"
: >"$rec"
while read -r name; do
  cat "$OUT/w/$name.rec" >>"$rec"
done <"$OUT/cases.txt"
if [ "$cases" -lt "$CASES_MIN" ]; then
  echo "stage1-dump-goldens: $cases cases below tests/conformance/dumps, at least $CASES_MIN expected"
  exit 1
fi

echo "stage1-dump-goldens: $cases cases"
printf '%-16s | %11s | %7s | %9s\n' kind "cases equal" refused different
for k in $KINDS; do
  awk -F'\t' -v k="$k" '$2 == k { n[$3]++ } END { if (n["equal"] + n["refused"] + n["different"] > 0) printf "%-16s | %11d | %7d | %9d\n", k, n["equal"], n["refused"], n["different"] }' "$rec"
done
awk -F'\t' '{ n[$3]++ } END { printf "%-16s | %11d | %7d | %9d\n", "total", n["equal"], n["refused"], n["different"] }' "$rec"

fail=0
awk -F'\t' '$3 == "different" { print "stage1-dump-goldens: DIFF " $1 "/" $2 ": " $4 }' "$rec" >"$OUT/diffs.txt"
cat "$OUT/diffs.txt"
[ ! -s "$OUT/diffs.txt" ] || fail=1

awk -F'\t' '$3 == "refused" { print $1 " " $2 ": " $4 }' "$rec" | LC_ALL=C sort >"$OUT/known.now"
now=$(wc -l <"$OUT/known.now")
if [ -n "${STAVE_BLESS:-}" ]; then
  if [ "$fail" != 0 ] || [ "$now" -gt "$cap" ]; then
    echo "stage1-dump-goldens: not blessed: $now refusals, cap $cap, or a dump differs" >&2
    exit 1
  fi
  { sed -n '/^#/p' "$KNOWN"; echo "cap $now"; cat "$OUT/known.now"; } >"$OUT/known.blessed"
  mv "$OUT/known.blessed" "$KNOWN"
  echo "stage1-dump-goldens: blessed ($now refusals)"
  exit 0
fi
grep -v -e '^#' -e '^cap ' "$KNOWN" | LC_ALL=C sort >"$OUT/known.old" || true
if [ "$(wc -l <"$OUT/known.old")" -gt "$cap" ]; then
  echo "stage1-dump-goldens: $KNOWN lists more than its cap ($cap)"
  fail=1
fi
LC_ALL=C comm -23 "$OUT/known.now" "$OUT/known.old" >"$OUT/known.new"
LC_ALL=C comm -13 "$OUT/known.now" "$OUT/known.old" >"$OUT/known.gone"
sed 's/^/stage1-dump-goldens: new refusal: /' "$OUT/known.new"
sed 's/^/stage1-dump-goldens: no longer refused (STAVE_BLESS=1 drops it): /' "$OUT/known.gone"
if [ -s "$OUT/known.new" ] || [ -s "$OUT/known.gone" ]; then
  if [ "$fail" = 0 ] && [ "$now" -le "$cap" ]; then
    { sed -n '/^#/p' "$KNOWN"; echo "cap $now"; cat "$OUT/known.now"; } >"$OUT/known.blessed"
    golden_bless "${KNOWN#"$ROOT"/}" "$OUT/known.blessed"
  fi
  fail=1
fi
if [ "$fail" != 0 ]; then
  echo "stage1-dump-goldens: FAILED" >&2
  exit 1
fi
echo "stage1-dump-goldens: ok ($now known refusals, cap $cap)"
if [ "$STAVE_GOLDEN" = measure ]; then
  m_stats=$(for f in "$DUMPS"/*/*.txt; do [ -f "$f" ] && wc -c < "$f"; done | awk '{ b += $1; n++ } END { printf "%d %d\n", n + 0, b + 0 }')
  m_files="${m_stats%% *}"
  m_bytes="${m_stats#* }"
  echo "stage1-dump-goldens: measure: $m_files golden .txt files, $m_bytes bytes under tests/conformance/dumps/*/"
  if [ -n "${GOLDEN_MEASURE_LOG:-}" ]; then
    mkdir -p "$(dirname "$GOLDEN_MEASURE_LOG")"
    printf '%s dump-goldens/dumps files=%s\n' "$m_bytes" "$m_files" >> "$GOLDEN_MEASURE_LOG"
  fi
fi
