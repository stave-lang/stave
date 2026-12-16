#!/bin/sh
# GPU sanitizer gate: builds runnable programs under tests/conformance/gpu/{pos,run}/ and checks
# each with `compute-sanitizer` (`memcheck`, `racecheck`, `synccheck`, `initcheck`). Exits 0
# cleanly when no programs exist under those directories yet.
#   tools/ci-step/run.sh gpu-sanitize
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/gpu-sanitize"
TESTS_DIR="$ROOT/tests/conformance/gpu"
SAN_TIMEOUT="${STAVE_SANITIZE_TIMEOUT:-120}"
PATH="$PATH:/usr/local/cuda/bin"
export PATH

mkdir -p "$OUT"
: > "$OUT/roots.txt"
for sub in pos run; do
  d="$TESTS_DIR/$sub"
  [ -d "$d" ] || continue
  find "$d" \( -name '.*' -o -name '_*' \) -prune -o -name stave.toml -type f -print | sed 's|/stave.toml$||' | LC_ALL=C sort > "$OUT/pkgs.$sub.txt"
  awk '{ inside = 0; for (i = 1; i <= n; i++) if (index($0, roots[i] "/") == 1) { inside = 1; break }
         if (!inside) { print; roots[++n] = $0 } }' "$OUT/pkgs.$sub.txt" >> "$OUT/roots.txt"
  find "$d" \( -name '.*' -o -name '_*' \) -prune -o -name '*.stv' -type f -print | LC_ALL=C sort | awk -v pk="$OUT/pkgs.$sub.txt" '
    BEGIN { while ((getline p < pk) > 0) pkgs[++n] = p }
    { inside = 0; for (i = 1; i <= n; i++) if (index($0, pkgs[i] "/") == 1) { inside = 1; break }
      if (!inside) print }' >> "$OUT/roots.txt"
done

: > "$OUT/plan.txt"
host_arch="$(uname -m)"

has_check_or_parse_only() {
  awk '
    {
      sub(/\r$/, "")
      if ($0 ~ /^[[:space:]]*\/\/~[[:space:]]+(CHECK-ONLY|PARSE-ONLY)([[:space:]]|$)/) {
        found = 1
        exit
      }
    }
    END { exit !found }
  ' "$1"
}

while IFS= read -r root; do
  [ -n "$root" ] || continue
  if [ -d "$root" ]; then
    if grep -qE '^[[:space:]]*kind[[:space:]]*=[[:space:]]*"lib"' "$root/stave.toml"; then
      continue
    fi
    find "$root" -name '.*' -prune -o -name stave.toml -type f -print | sed 's|/stave.toml$||' > "$OUT/subpkgs.txt"
    find "$root" -name '.*' -prune -o -name '*.stv' -type f -print | LC_ALL=C sort | awk -v self="$root" -v pk="$OUT/subpkgs.txt" '
      BEGIN { while ((getline p < pk) > 0) if (p != self) pkgs[++n] = p; close(pk) }
      { inside = 0; for (i = 1; i <= n; i++) if (index($0, pkgs[i] "/") == 1) { inside = 1; break }
        if (!inside) print }' > "$OUT/pkg_stv.txt"
    skip_case=0
    while IFS= read -r f; do
      [ -n "$f" ] || continue
      if has_check_or_parse_only "$f"; then
        skip_case=1
        break
      fi
    done < "$OUT/pkg_stv.txt"
    [ "$skip_case" = 0 ] || continue
    if [ -f "$root/src/main.stv" ]; then
      entry="$root/src/main.stv"
    elif [ -f "$root/src/lib.stv" ]; then
      entry="$root/src/lib.stv"
    else
      entry=""
    fi
    run_dir="$root"
  else
    [ -s "$root" ] || continue
    if has_check_or_parse_only "$root"; then
      continue
    fi
    entry="$root"
    run_dir="$(dirname "$root")"
  fi

  : > "$OUT/meta.txt"
  if [ -n "$entry" ] && [ -f "$entry" ]; then
    awk '
      {
        sub(/\r$/, "")
        if ($0 ~ /^[[:space:]]*\/\/~[[:space:]]+TARGET[[:space:]]+/) {
          val = $0
          sub(/^[[:space:]]*\/\/~[[:space:]]+TARGET[[:space:]]+/, "", val)
          sub(/[[:space:]]+$/, "", val)
          if (val != "") print "T|" val
        } else if ($0 ~ /^[[:space:]]*\/\/~[[:space:]]+ARGS[[:space:]]+/) {
          if ($0 ~ /(^|[[:space:]])--release([[:space:]]|$)/) print "R|1"
        } else if ($0 ~ /^[[:space:]]*\/\/~[[:space:]]+EXIT[[:space:]]+[0-9]+[[:space:]]*$/) {
          val = $0
          sub(/^[[:space:]]*\/\/~[[:space:]]+EXIT[[:space:]]+/, "", val)
          sub(/[[:space:]]+$/, "", val)
          print "E|" val
        }
      }
    ' "$entry" > "$OUT/meta.txt"
  fi

  : > "$OUT/targets.txt"
  release=0
  want_rc=0
  while IFS='|' read -r kind val; do
    case "$kind" in
      T) printf '%s\n' "$val" >> "$OUT/targets.txt" ;;
      R) release=1 ;;
      E) want_rc="$val" ;;
    esac
  done < "$OUT/meta.txt"
  if [ -d "$root" ] && [ -f "$root/expected.exit" ]; then
    ex="$(tr -d '[:space:]' < "$root/expected.exit")"
    case "$ex" in
      ''|*[!0-9]*) ;;
      *) want_rc="$ex" ;;
    esac
  fi
  if [ ! -s "$OUT/targets.txt" ]; then
    printf '%s\n' "-" > "$OUT/targets.txt"
  fi

  while IFS= read -r target; do
    [ -n "$target" ] || continue
    case "$target" in
      x86_64-linux*)
        [ "$host_arch" = x86_64 ] || continue
        ;;
      aarch64-linux*)
        [ "$host_arch" = aarch64 ] || continue
        ;;
    esac
    printf '%s|%s|%s|%s|%s\n' "$root" "$run_dir" "$target" "$release" "$want_rc" >> "$OUT/plan.txt"
  done < "$OUT/targets.txt"
done < "$OUT/roots.txt"

if [ ! -s "$OUT/plan.txt" ]; then
  echo "gpu-sanitize: ok (0 programs)"
  exit 0
fi

if ! command -v compute-sanitizer >/dev/null 2>&1; then
  echo "gpu-sanitize: compute-sanitizer not found in PATH or /usr/local/cuda/bin" >&2
  exit 1
fi
if [ ! -e /dev/nvidia0 ]; then
  echo "gpu-sanitize: /dev/nvidia0 not found (GPU device required)" >&2
  exit 1
fi

S1_BIN="${STAVE_STAGE1_BIN:-${STAGE1:-}}"
export STAVE_STD_DIR="$ROOT"

if [ -n "$S1_BIN" ]; then
  case "$S1_BIN" in /*) S1="$S1_BIN" ;; *) S1="$CALLER/$S1_BIN" ;; esac
  if [ ! -x "$S1" ]; then
    echo "gpu-sanitize: STAVE_STAGE1_BIN is not executable: $S1_BIN" >&2
    exit 2
  fi
else
  S1="$OUT/stave"
  if [ ! -d "$ROOT/crates/stave-cli" ]; then
    seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
    PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$S1" > "$OUT/build.log" 2>&1 || {
      cat "$OUT/build.log" >&2
      exit 1
    }
  else
    PROFILE="${STAVE_GATE_PROFILE:-debug}"
    S0="$ROOT/target/$PROFILE/stave"
    if [ "$PROFILE" = release ]; then
      cargo build -q --locked --release -p stave-cli
    else
      cargo build -q --locked -p stave-cli
    fi
    timeout 1800 "$S0" build "$ROOT/compiler" -o "$S1" > "$OUT/build.log" 2>&1 || {
      cat "$OUT/build.log" >&2
      exit 1
    }
  fi
fi

mkdir -p "$OUT/bin" "$OUT/logs"
# No writes under $HOME: the built GPU host shim is cached here.
export XDG_CACHE_HOME="$OUT/cache"
fail=0
ran=0
idx=0

while IFS='|' read -r root run_dir target release want_rc; do
  [ -n "$root" ] || continue
  rel="${root#"$TESTS_DIR"/}"
  label="$rel"
  [ "$target" = "-" ] || label="$rel [$target]"
  idx=$((idx + 1))
  bin="$OUT/bin/prog_$idx"
  blog="$OUT/logs/${idx}.build.log"
  set -- "$root"
  [ "$target" = "-" ] || set -- "$@" --target "$target"
  [ "$release" != 1 ] || set -- "$@" --release
  set -- "$@" -o "$bin"
  brc=0
  timeout 300 "$S1" build "$@" > "$blog" 2>&1 || brc=$?
  if [ "$brc" != 0 ]; then
    if [ "$brc" = 2 ] && grep -qE 'is not implemented yet|is not supported by (stave|stage1)' "$blog"; then
      echo "gpu-sanitize: skip $label (stave unsupported)"
      continue
    fi
    echo "gpu-sanitize: build failed for $label (exit $brc):" >&2
    cat "$blog" >&2
    fail=1
    continue
  fi
  san_err_rc=99
  [ "$want_rc" != 99 ] || san_err_rc=98
  for tool in memcheck racecheck synccheck initcheck; do
    log="$OUT/logs/${idx}.${tool}.log"
    rc=0
    san_api_flag=""
    if [ "$tool" = memcheck ] && [ "$label" = "run/open_bad_ordinal.stv" ]; then
      # Expects CUDA_ERROR_INVALID_DEVICE (101) directly from cuDeviceGet(9999).
      san_api_flag="--report-api-errors=no"
    fi
    (cd "$run_dir" && timeout "$SAN_TIMEOUT" compute-sanitizer --tool "$tool" $san_api_flag --error-exitcode "$san_err_rc" "$bin" </dev/null > "$log" 2>&1) || rc=$?
    san_sum_ok=0
    case "$tool" in
      racecheck)
        if grep -q "RACECHECK SUMMARY: 0 hazards displayed (0 errors, 0 warnings)" "$log"; then san_sum_ok=1; fi
        ;;
      *)
        if grep -q "ERROR SUMMARY: 0 errors" "$log"; then san_sum_ok=1; fi
        ;;
    esac
    if [ "$rc" = "$san_err_rc" ] || [ "$rc" = 124 ] || [ "$rc" != "$want_rc" ] || [ "$san_sum_ok" != 1 ]; then
      echo "gpu-sanitize: FAIL $label ($tool, exit $rc, expected $want_rc):" >&2
      cat "$log" >&2
      fail=1
    fi
  done
  ran=$((ran + 1))
done < "$OUT/plan.txt"

if [ "$fail" != 0 ]; then
  echo "gpu-sanitize: FAILED ($ran programs checked)" >&2
  exit 1
fi
echo "gpu-sanitize: ok ($ran programs)"
