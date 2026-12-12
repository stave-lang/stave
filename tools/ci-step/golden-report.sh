#!/bin/sh
# Prints changed golden (gate, kind) counts under tests/golden/ and fails if any changed
# kind is not covered by a Golden-Change trailer in BASE..HEAD.
#   tools/ci-step/golden-report.sh [--base REV] [--head REV] [--self-test]
# Env: STAVE_GOLDEN_BASE (default origin/main), STAVE_GOLDEN_HEAD (default HEAD).
set -eu

usage() {
  echo "usage: golden-report.sh [--base REV] [--head REV] [--self-test]" >&2
  exit 2
}

BASE="${STAVE_GOLDEN_BASE:-origin/main}"
HEAD="${STAVE_GOLDEN_HEAD:-HEAD}"
SELF_TEST=0

while [ $# -gt 0 ]; do
  case "$1" in
    --base)
      [ $# -ge 2 ] || usage
      BASE="$2"
      shift 2
      ;;
    --head)
      [ $# -ge 2 ] || usage
      HEAD="$2"
      shift 2
      ;;
    --self-test)
      SELF_TEST=1
      shift
      ;;
    -h | --help)
      usage
      ;;
    *)
      usage
      ;;
  esac
done

SCRIPT_DIR=$(CDPATH= cd "$(dirname "$0")" && pwd)

run_report() {
  _gr_repo="$1"
  _gr_lib="$2"
  _gr_base="$3"
  _gr_head="$4"
  (
    cd "$_gr_repo"
    # shellcheck source=/dev/null
    . "$_gr_lib"

    _gr_diff=$(git diff --name-only --no-renames "$_gr_base" "$_gr_head" -- tests/golden/)
    if [ -z "$_gr_diff" ]; then
      echo "golden-report: no golden changes"
      exit 0
    fi

    _gr_tmp=$(mktemp)
    trap 'rm -f "$_gr_tmp" "$_gr_tmp.old" "$_gr_tmp.new"' EXIT

    printf '%s\n' "$_gr_diff" | while IFS= read -r _gr_path; do
      [ -n "$_gr_path" ] || continue
      case "$_gr_path" in
        tests/golden/gate/diags/*)
          echo "gate/diags" >> "$_gr_tmp"
          ;;
        tests/golden/gate/dumps.sha)
          git show "$_gr_base:$_gr_path" > "$_gr_tmp.old" 2>/dev/null || : > "$_gr_tmp.old"
          git show "$_gr_head:$_gr_path" > "$_gr_tmp.new" 2>/dev/null || : > "$_gr_tmp.new"
          LC_ALL=C awk '
            NR == FNR { old[$1] = $2 " " $3; next }
            {
              new_k[$1] = 1
              val = $2 " " $3
              if (!($1 in old) || old[$1] != val) chg[$1] = 1
            }
            END {
              for (k in old) if (!(k in new_k)) chg[k] = 1
              for (k in chg) {
                n = split(k, p, ":")
                if (n >= 2 && p[n] != "") print "gate/" p[n]
                else print "gate/dumps"
              }
            }
          ' "$_gr_tmp.old" "$_gr_tmp.new" >> "$_gr_tmp"
          ;;
        tests/golden/*/*)
          _gr_rel="${_gr_path#tests/golden/}"
          _gr_gate="${_gr_rel%%/*}"
          _gr_rest="${_gr_rel#*/}"
          _gr_first="${_gr_rest%%/*}"
          _gr_kind="${_gr_first%.txt}"
          _gr_kind="${_gr_kind%.sha}"
          echo "$_gr_gate/$_gr_kind" >> "$_gr_tmp"
          ;;
        *)
          _gr_kind="${_gr_path#tests/golden/}"
          _gr_kind="${_gr_kind%.txt}"
          _gr_kind="${_gr_kind%.sha}"
          echo "golden/$_gr_kind" >> "$_gr_tmp"
          ;;
      esac
    done

    if [ ! -s "$_gr_tmp" ]; then
      echo "golden-report: no golden changes"
      exit 0
    fi

    _gr_counts=$(LC_ALL=C sort "$_gr_tmp" | LC_ALL=C uniq -c | awk '{ print $2, $1 }')
    _gr_kinds=$(printf '%s\n' "$_gr_counts" | awk '{ printf "%s%s", (NR == 1 ? "" : " "), $1 }')
    printf '%s\n' "$_gr_counts" | while read -r _gr_k _gr_n; do
      echo "golden-report: $_gr_k: $_gr_n change(s)"
    done

    golden_check_trailer "$_gr_base..$_gr_head" "$_gr_kinds"
  )
}

if [ "$SELF_TEST" = 1 ]; then
  _st_dir=$(mktemp -d)
  trap 'rm -rf "$_st_dir"' EXIT

  git -C "$_st_dir" init -q
  git -C "$_st_dir" config user.name "test"
  git -C "$_st_dir" config user.email "test@example.com"

  mkdir -p "$_st_dir/tests/golden/gate/diags" "$_st_dir/tests/golden/be"
  echo "unrelated" > "$_st_dir/README.md"
  echo "diag0" > "$_st_dir/tests/golden/gate/diags/parse.txt"
  printf 'a.stv:tokens aaaa 10\na.stv:lir bbbb 20\n' > "$_st_dir/tests/golden/gate/dumps.sha"
  echo "fn0" > "$_st_dir/tests/golden/be/x64fn.sha"
  git -C "$_st_dir" add .
  git -C "$_st_dir" commit -q -m "base"
  git -C "$_st_dir" branch -M main

  # 1. No golden changes -> exit 0.
  echo "doc edit" >> "$_st_dir/README.md"
  git -C "$_st_dir" add README.md
  git -C "$_st_dir" commit -q -m "docs: no golden changes"
  _st_out=$(run_report "$_st_dir" "$SCRIPT_DIR/golden-lib.sh" main HEAD 2>&1) || {
    echo "self-test 1 failed: $_st_out" >&2
    exit 1
  }
  [ "$_st_out" = "golden-report: no golden changes" ] || {
    echo "self-test 1 unexpected output: $_st_out" >&2
    exit 1
  }

  # 2. Undeclared gate/diags change -> exit 1 naming gate/diags.
  git -C "$_st_dir" checkout -q -b test-diag main
  echo "diag1" > "$_st_dir/tests/golden/gate/diags/parse.txt"
  git -C "$_st_dir" add tests/golden/gate/diags/parse.txt
  git -C "$_st_dir" commit -q -m "change diags without trailer"
  if _st_out=$(run_report "$_st_dir" "$SCRIPT_DIR/golden-lib.sh" main HEAD 2>&1); then
    echo "self-test 2 failed: expected error, got 0: $_st_out" >&2
    exit 1
  fi
  printf '%s\n' "$_st_out" | grep -q 'gate/diags' || {
    echo "self-test 2 missing gate/diags: $_st_out" >&2
    exit 1
  }

  # 3. Declared via Golden-Change: gate/diags: update parser msg -> exit 0.
  git -C "$_st_dir" commit -q --allow-empty -m "declare diags" -m "Golden-Change: gate/diags: update parser msg"
  run_report "$_st_dir" "$SCRIPT_DIR/golden-lib.sh" main HEAD >/dev/null || {
    echo "self-test 3 failed" >&2
    exit 1
  }

  # 4. dumps.sha changing tokens + lir with only tokens trailer -> exit 1 naming gate/lir, then both -> exit 0.
  git -C "$_st_dir" checkout -q -b test-dumps main
  printf 'a.stv:tokens cccc 10\na.stv:lir dddd 20\n' > "$_st_dir/tests/golden/gate/dumps.sha"
  git -C "$_st_dir" add tests/golden/gate/dumps.sha
  git -C "$_st_dir" commit -q -m "update tokens and lir" -m "Golden-Change: gate/tokens: reason"
  if _st_out=$(run_report "$_st_dir" "$SCRIPT_DIR/golden-lib.sh" main HEAD 2>&1); then
    echo "self-test 4a failed: expected error, got 0: $_st_out" >&2
    exit 1
  fi
  printf '%s\n' "$_st_out" | grep -q 'gate/lir' || {
    echo "self-test 4a missing gate/lir: $_st_out" >&2
    exit 1
  }
  git -C "$_st_dir" commit -q --allow-empty -m "declare lir" -m "Golden-Change: gate/lir: reason"
  run_report "$_st_dir" "$SCRIPT_DIR/golden-lib.sh" main HEAD >/dev/null || {
    echo "self-test 4b failed" >&2
    exit 1
  }

  # 5. Bare trailer without : reason -> exit 0.
  git -C "$_st_dir" checkout -q -b test-be main
  echo "fn1" > "$_st_dir/tests/golden/be/x64fn.sha"
  git -C "$_st_dir" add tests/golden/be/x64fn.sha
  git -C "$_st_dir" commit -q -m "update x64fn" -m "Golden-Change: be/x64fn"
  run_report "$_st_dir" "$SCRIPT_DIR/golden-lib.sh" main HEAD >/dev/null || {
    echo "self-test 5 failed" >&2
    exit 1
  }

  echo "golden-report: self-test passed (5/5)"
  exit 0
fi

REPO_ROOT=$(CDPATH= cd "$SCRIPT_DIR/../.." && pwd)
run_report "$REPO_ROOT" "$SCRIPT_DIR/golden-lib.sh" "$BASE" "$HEAD"
