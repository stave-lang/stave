#!/bin/sh
# Cross-version run differential guard: builds and runs unchanged conformance run programs
# with BASE_BIN and HEAD_BIN, compares exit status/stdout/stderr, and requires a
# `Golden-Change: run/behavior` trailer in BASE..HEAD if any unchanged program differs.
#   tools/ci-step/golden-run-diff.sh --base-bin PATH --head-bin PATH [--base REV] [--head REV] [--dir DIR] [--timeout SEC] [--self-test]
set -eu

CALLER="$PWD"
usage() {
  echo 'usage: golden-run-diff.sh --base-bin PATH --head-bin PATH [--base REV] [--head REV] [--dir DIR] [--timeout SEC] [--self-test]' >&2
  exit 2
}

BASE_BIN=""
HEAD_BIN=""
BASE_REV="${STAVE_GOLDEN_BASE:-origin/main}"
HEAD_REV="${STAVE_GOLDEN_HEAD:-HEAD}"
TEST_DIR="tests/conformance/run"
TIMEOUT_SEC=60
SELF_TEST=0

while [ $# -gt 0 ]; do
  case "$1" in
    --base-bin) [ $# -ge 2 ] || usage; BASE_BIN="$2"; shift 2 ;;
    --head-bin) [ $# -ge 2 ] || usage; HEAD_BIN="$2"; shift 2 ;;
    --base) [ $# -ge 2 ] || usage; BASE_REV="$2"; shift 2 ;;
    --head) [ $# -ge 2 ] || usage; HEAD_REV="$2"; shift 2 ;;
    --dir) [ $# -ge 2 ] || usage; TEST_DIR="$2"; shift 2 ;;
    --timeout) [ $# -ge 2 ] || usage; TIMEOUT_SEC="$2"; shift 2 ;;
    --self-test) SELF_TEST=1; shift ;;
    -h | --help) usage ;;
    *) usage ;;
  esac
done

abs_path() {
  case "$1" in
    /*) printf '%s\n' "$1" ;;
    *) printf '%s/%s\n' "$2" "$1" ;;
  esac
}

run_with_timeout() {
  _rwt_sec="$1"; shift
  if [ "$_rwt_sec" -gt 0 ] && command -v timeout >/dev/null 2>&1; then
    timeout "$_rwt_sec" "$@"
  else
    "$@"
  fi
}

run_diff() {
  _grd_repo="$1"
  _grd_lib="$2"
  _grd_base_bin="$3"
  _grd_head_bin="$4"
  _grd_base="$5"
  _grd_head="$6"
  _grd_dir="$7"
  _grd_timeout="$8"

  [ -x "$_grd_base_bin" ] || { echo "golden-run-diff: --base-bin is not executable: $_grd_base_bin" >&2; exit 2; }
  [ -x "$_grd_head_bin" ] || { echo "golden-run-diff: --head-bin is not executable: $_grd_head_bin" >&2; exit 2; }

  (
    cd "$_grd_repo"
    . "$_grd_lib"
    [ -d "$_grd_dir" ] || { echo "golden-run-diff: directory not found: $_grd_dir" >&2; exit 2; }

    _grd_tmp=$(mktemp -d)
    trap 'rm -rf "$_grd_tmp"' EXIT

    git diff --name-only --no-renames "$_grd_base" "$_grd_head" -- "$_grd_dir" > "$_grd_tmp/changed.txt"
    find "$_grd_dir" -type f -name '*.stv' | LC_ALL=C sort > "$_grd_tmp/all.txt"

    _grd_checked=0
    _grd_skipped=0
    _grd_diff=0
    while IFS= read -r _f; do
      [ -n "$_f" ] || continue
      if grep -qxF "$_f" "$_grd_tmp/changed.txt"; then
        _grd_skipped=$((_grd_skipped + 1))
        continue
      fi
      if ! grep -qE '//~ *(STDOUT|EXIT)\b' "$_f"; then
        continue
      fi
      if grep -qE '//~ *(CHECK-ONLY|PARSE-ONLY|RESOURCE-LIMIT|ARGS|TARGET)\b' "$_f"; then
        continue
      fi
      _grd_checked=$((_grd_checked + 1))
      _e0=0; _e1=0
      STAVE_STD_DIR="$_grd_repo" run_with_timeout "$_grd_timeout" "$_grd_base_bin" run "$_f" >"$_grd_tmp/o0" 2>"$_grd_tmp/e0" || _e0=$?
      STAVE_STD_DIR="$_grd_repo" run_with_timeout "$_grd_timeout" "$_grd_head_bin" run "$_f" >"$_grd_tmp/o1" 2>"$_grd_tmp/e1" || _e1=$?
      if [ "$_e0" != "$_e1" ] || ! cmp -s "$_grd_tmp/o0" "$_grd_tmp/o1" || ! cmp -s "$_grd_tmp/e0" "$_grd_tmp/e1"; then
        echo "golden-run-diff: DIFF $_f (exit $_e0 -> $_e1)"
        _grd_diff=$((_grd_diff + 1))
      fi
    done < "$_grd_tmp/all.txt"

    if [ "$_grd_diff" -gt 0 ]; then
      if ! golden_check_trailer "$_grd_base..$_grd_head" "run/behavior"; then
        echo "golden-run-diff: $_grd_diff unchanged program(s) differed without Golden-Change: run/behavior" >&2
        exit 1
      fi
      echo "golden-run-diff: $_grd_diff diff(s) declared by Golden-Change trailer ($_grd_checked checked, $_grd_skipped modified skipped)"
    else
      echo "golden-run-diff: ok ($_grd_checked checked, $_grd_skipped modified skipped)"
    fi
  )
}

SCRIPT_DIR=$(CDPATH= cd "$(dirname "$0")" && pwd)
REPO_ROOT=$(CDPATH= cd "$SCRIPT_DIR/../.." && pwd)

if [ "$SELF_TEST" = 1 ]; then
  _st=$(mktemp -d)
  trap 'rm -rf "$_st"' EXIT

  git -C "$_st" init -q
  git -C "$_st" config user.name "test"
  git -C "$_st" config user.email "test@example.com"
  mkdir -p "$_st/tests/conformance/run"
  printf '//~ EXIT 0\nfn main() {}\n' > "$_st/tests/conformance/run/a.stv"
  printf '//~ STDOUT\n//~ hi\nfn main() {}\n' > "$_st/tests/conformance/run/b.stv"
  git -C "$_st" add .
  git -C "$_st" commit -q -m "base"
  git -C "$_st" branch -M main

  cat > "$_st/base.sh" <<'EOF'
#!/bin/sh
case "$2" in
  *a.stv) echo "a-out"; exit 0 ;;
  *b.stv) echo "b-out"; exit 0 ;;
esac
EOF
  cat > "$_st/head_same.sh" <<'EOF'
#!/bin/sh
case "$2" in
  *a.stv) echo "a-out"; exit 0 ;;
  *b.stv) echo "b-out"; exit 0 ;;
esac
EOF
  cat > "$_st/head_diff_a.sh" <<'EOF'
#!/bin/sh
case "$2" in
  *a.stv) echo "a-changed"; exit 0 ;;
  *b.stv) echo "b-out"; exit 0 ;;
esac
EOF
  cat > "$_st/head_diff_b.sh" <<'EOF'
#!/bin/sh
case "$2" in
  *a.stv) echo "a-out"; exit 0 ;;
  *b.stv) echo "b-changed"; exit 1 ;;
esac
EOF
  chmod +x "$_st/base.sh" "$_st/head_same.sh" "$_st/head_diff_a.sh" "$_st/head_diff_b.sh"

  # 1. Identical stdout/exit -> exit 0.
  git -C "$_st" checkout -q -b case1 main
  run_diff "$_st" "$SCRIPT_DIR/golden-lib.sh" "$_st/base.sh" "$_st/head_same.sh" main HEAD tests/conformance/run 10 >/dev/null || {
    echo "self-test 1 failed" >&2; exit 1
  }

  # 2. Differing stdout on unchanged a.stv without trailer -> exit 1 naming a.stv.
  _out=""
  if _out=$(run_diff "$_st" "$SCRIPT_DIR/golden-lib.sh" "$_st/base.sh" "$_st/head_diff_a.sh" main HEAD tests/conformance/run 10 2>&1); then
    echo "self-test 2 failed: expected exit 1: $_out" >&2; exit 1
  fi
  printf '%s\n' "$_out" | grep -q 'tests/conformance/run/a.stv' || {
    echo "self-test 2 missing a.stv: $_out" >&2; exit 1
  }

  # 3. Differing stdout on modified a.stv -> skipped, exit 0.
  git -C "$_st" checkout -q -b case3 main
  printf '//~ EXIT 0\n// edited\nfn main() {}\n' > "$_st/tests/conformance/run/a.stv"
  git -C "$_st" add tests/conformance/run/a.stv
  git -C "$_st" commit -q -m "edit a.stv"
  run_diff "$_st" "$SCRIPT_DIR/golden-lib.sh" "$_st/base.sh" "$_st/head_diff_a.sh" main HEAD tests/conformance/run 10 >/dev/null || {
    echo "self-test 3 failed" >&2; exit 1
  }

  # 4. Differing stdout on unchanged b.stv with Golden-Change: run/behavior -> exit 0.
  git -C "$_st" checkout -q -b case4 main
  git -C "$_st" commit -q --allow-empty -m "intentional runtime change" -m "Golden-Change: run/behavior"
  run_diff "$_st" "$SCRIPT_DIR/golden-lib.sh" "$_st/base.sh" "$_st/head_diff_b.sh" main HEAD tests/conformance/run 10 >/dev/null || {
    echo "self-test 4 failed" >&2; exit 1
  }

  echo "golden-run-diff: self-test passed (4/4)"
  exit 0
fi

[ -n "$BASE_BIN" ] && [ -n "$HEAD_BIN" ] || usage
BASE_ABS=$(abs_path "$BASE_BIN" "$CALLER")
HEAD_ABS=$(abs_path "$HEAD_BIN" "$CALLER")
run_diff "$REPO_ROOT" "$SCRIPT_DIR/golden-lib.sh" "$BASE_ABS" "$HEAD_ABS" "$BASE_REV" "$HEAD_REV" "$TEST_DIR" "$TIMEOUT_SEC"
