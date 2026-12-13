# Shell helpers shared by the AArch64 back-end gate scripts (a64enc, a64simd, a64mod, a64fn,
# a64run, irbuild), sourced by a unit's script in stage1-be-gate.sh (ROOT, OUT, S0, STAGE1,
# BETOOL, TARGETS, run_units, u, fail, corpus_texts). Every name here starts with `a64_`.

# Directory holding frozen AArch64 golden manifests and encoder case files.
a64_gold_dir() {
  printf '%s\n' "${STAVE_A64_GOLD_DIR:-$ROOT/tests/golden/a64}"
}

# a64_sha256 FILE: prints the 64-char lowercase hex SHA-256 digest of FILE.
a64_sha256() {
  _a64_file="${1:-}"
  if [ -z "$_a64_file" ] || [ ! -f "$_a64_file" ]; then
    printf 'a64_sha256: file not found: %s\n' "$_a64_file" >&2
    return 1
  fi
  if command -v sha256sum >/dev/null 2>&1; then
    _a64_out=$(sha256sum "$_a64_file") || return 1
  elif command -v shasum >/dev/null 2>&1; then
    _a64_out=$(shasum -a 256 "$_a64_file") || return 1
  else
    printf 'a64_sha256: neither sha256sum nor shasum found\n' >&2
    return 1
  fi
  _a64_out="${_a64_out#\\}"
  printf '%s\n' "${_a64_out%%[ 	]*}"
}

# a64_norm_err FILE: first stderr line with `stave: ` or `betool: ` stripped.
a64_norm_err() {
  head -n 1 "${1:-}" 2>/dev/null | sed -e 's/^stave: //' -e 's/^betool: //'
}

# a64_landed: landed AArch64 op/feature tokens from tools/ci-step/be-gate/a64-ops-*.txt, sorted.
a64_landed() {
  cat "$ROOT"/tools/ci-step/be-gate/a64-ops-*.txt 2>/dev/null | grep -v -e '^#' -e '^$' -e '^floor ' | LC_ALL=C sort -u
}

# a64_floor: largest `floor N` across tools/ci-step/be-gate/a64-ops-*.txt (0 when none).
a64_floor() {
  cat "$ROOT"/tools/ci-step/be-gate/a64-ops-*.txt 2>/dev/null | awk '$1 == "floor" && $2 + 0 > m { m = $2 + 0 } END { print m + 0 }'
}

# a64_objin TARGET MODE LEVEL: stage0's link input text (contracts/obj-input.md) as T.objin next to
# every corpus text T.txt for TARGET, MODE, LEVEL, skipped if unit `obj` already ran earlier.
a64_objin_made=""
a64_objin() {
  _a64_t="$1"
  _a64_m="$2"
  _a64_lvl="$3"
  case " $a64_objin_made " in *" $_a64_t-$_a64_m "*) return 0 ;; esac
  a64_objin_made="$a64_objin_made $_a64_t-$_a64_m"
  for _a64_u in ${run_units:-}; do
    if [ "$_a64_u" = "${u:-}" ]; then break; fi
    if [ "$_a64_u" = obj ]; then return 0; fi
  done
  mkdir -p "$OUT/cg"
  corpus_texts "$_a64_t" "$_a64_m" "$_a64_lvl" | sed 's/\(.*\)\.txt$/\1.txt \1.objin/' > "$OUT/cg/objin-$_a64_t-$_a64_m.txt"
  if ! STAVE_OBJIN_LIST="$OUT/cg/objin-$_a64_t-$_a64_m.txt" cargo test -q --locked -p stave-driver --lib objin_dump -- --ignored \
    > "$OUT/cg/objin-$_a64_t-$_a64_m.log" 2>&1; then
    tail -n 20 "$OUT/cg/objin-$_a64_t-$_a64_m.log"
    fail=1
  fi
}

# a64_fns_dump LIST_FILE LOG_FILE: dumps stage0 per-fn texts for `IN OUT` pairs in LIST_FILE.
a64_fns_dump() {
  _a64_list="$1"
  _a64_log="$2"
  if ! STAVE_FNS_LIST="$_a64_list" cargo test -q --locked -p stave-driver --lib fns_dump -- --ignored \
    > "$_a64_log" 2>&1; then
    tail -n 20 "$_a64_log"
    return 1
  fi
  return 0
}

# a64_gen_enc_gold GOLD_ENV GOLD_PATH TEST_BIN TEST_FN LOG_FILE: runs stage0's encoder golden
# generator (`enc_gold` or `enc_gold_simd`) to populate GOLD_PATH.
a64_gen_enc_gold() {
  _a64_genv="$1"
  _a64_gpath="$2"
  _a64_tbin="$3"
  _a64_tfn="$4"
  _a64_log="$5"
  mkdir -p "$(dirname "$_a64_gpath")"
  rm -f "$_a64_gpath"
  if ! env "$_a64_genv=$_a64_gpath" cargo test -q --locked -p stave-codegen-a64 --test "$_a64_tbin" -- \
    --ignored --exact "$_a64_tfn" >"$_a64_log" 2>&1 || [ ! -s "$_a64_gpath" ]; then
    cat "$_a64_log"
    return 1
  fi
  return 0
}

# a64_enc_gate UNIT GOLD_ENV OUT_ENV GOLD_FILE FILTER FLOOR: replays GOLD_FILE through
# `stage1/a64` test FILTER and checks `compared == equal` and `compared >= FLOOR`.
a64_enc_gate() {
  _a64_unit="$1"
  _a64_genv="$2"
  _a64_oenv="$3"
  _a64_gold="$4"
  _a64_filter="$5"
  _a64_floor="$6"
  _a64_dir="$OUT/$_a64_unit"
  mkdir -p "$_a64_dir"
  rm -f "$_a64_dir/report.txt"
  if [ ! -s "$_a64_gold" ]; then
    echo "stage1-be-gate: $_a64_unit: missing golden file $_a64_gold"
    fail=1
    return 0
  fi
  if ! { env "$_a64_genv=$_a64_gold" "$_a64_oenv=$_a64_dir/report.txt" \
    "${A64_TEST_BIN:-$S0}" test "$ROOT/compiler/a64" --filter "$_a64_filter" --exact >"$_a64_dir/test.log" 2>&1 || true
    [ -s "$_a64_dir/report.txt" ]; }; then
    cat "$_a64_dir/test.log"
    echo "stage1-be-gate: $_a64_unit: the stage1 comparison did not run"
    fail=1
    return 0
  fi
  read -r _ _a64_n _ _a64_m < "$_a64_dir/report.txt" || true
  echo "stage1-be-gate: $_a64_unit: $_a64_n compared, $_a64_m equal"
  case "$_a64_n" in '' | *[!0-9]*) _a64_n=0 ;; esac
  if [ "$_a64_n" -lt "$_a64_floor" ]; then
    echo "stage1-be-gate: $_a64_unit: $_a64_n cases, the floor is $_a64_floor"
    fail=1
  fi
  if [ "$_a64_n" = 0 ] || [ "$_a64_n" != "$_a64_m" ]; then
    grep -E '^(diff|got) ' "$_a64_dir/report.txt" | head -n 200
    _a64_k=$(grep -c '^diff ' "$_a64_dir/report.txt" || true)
    [ "$_a64_k" -le 100 ] || echo "stage1-be-gate: $_a64_unit: $_a64_k differences, all in $_a64_dir/report.txt"
    fail=1
  fi
}

# a64_require_leg: returns 0 when STAVE_REQUIRE_LEGS includes `aarch64`.
a64_require_leg() {
  case ",${STAVE_REQUIRE_LEGS:-}," in
    *,aarch64,*) return 0 ;;
    *) return 1 ;;
  esac
}

# a64_probe_runner: sets `a64_exec` (`""` on native aarch64 Linux, `"qemu-aarch64"` via QEMU).
# Returns 0 when runnable; otherwise prints skip or fails when `aarch64` leg is required.
a64_exec=""
a64_probe_runner() {
  a64_exec=""
  if [ "$(uname -s)" = Linux ] && [ "$(uname -m)" = aarch64 ]; then
    return 0
  fi
  if command -v qemu-aarch64 >/dev/null 2>&1; then
    a64_exec="qemu-aarch64"
    return 0
  fi
  if a64_require_leg; then
    echo "stage1-be-gate: aarch64 leg required by STAVE_REQUIRE_LEGS, but neither native aarch64 nor qemu-aarch64 is available" >&2
    fail=1
  else
    echo "stage1-be-gate: aarch64: SKIP (no qemu-aarch64 and not an AArch64 Linux host)"
  fi
  return 1
}

# a64_run_elf TIMEOUT BIN STDOUT_FILE STDERR_FILE [ARGS...]: runs an AArch64 static ELF under
# `timeout` (and `qemu-aarch64` on non-AArch64 hosts), storing its exit status in `a64_exit`.
a64_exit=0
a64_run_elf() {
  _a64_to="$1"
  _a64_bin="$2"
  _a64_out="$3"
  _a64_err="$4"
  shift 4
  a64_exit=0
  if [ -n "$a64_exec" ]; then
    timeout "$_a64_to" "$a64_exec" "$_a64_bin" "$@" >"$_a64_out" 2>"$_a64_err" || a64_exit=$?
  else
    timeout "$_a64_to" "$_a64_bin" "$@" >"$_a64_out" 2>"$_a64_err" || a64_exit=$?
  fi
}
