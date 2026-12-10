# Shared golden helper library for CI gate scripts (POSIX /bin/sh, sourced).
# Callers set ROOT before invoking golden_text or golden_manifest_finish.
# Mode is controlled by STAVE_GOLDEN=off|write|check|measure (default: off).
# Optional GOLDEN_MEASURE_LOG redirects measure output from stdout to a file.

STAVE_GOLDEN="${STAVE_GOLDEN:-off}"

# golden_mode_check: validates STAVE_GOLDEN and exits 2 on an unknown mode.
golden_mode_check() {
  case "${STAVE_GOLDEN:-off}" in
    off | write | check | measure) return 0 ;;
    *)
      printf 'golden-lib: invalid STAVE_GOLDEN=%s (expected off, write, check, or measure)\n' "$STAVE_GOLDEN" >&2
      exit 2
      ;;
  esac
}

golden_mode_check

# golden_sha256 FILE: prints the 64-char lowercase hex SHA-256 digest of FILE.
golden_sha256() {
  _golden_sha_file="${1:-}"
  if [ -z "$_golden_sha_file" ] || [ ! -f "$_golden_sha_file" ]; then
    printf 'golden_sha256: file not found: %s\n' "$_golden_sha_file" >&2
    return 1
  fi
  if command -v sha256sum >/dev/null 2>&1; then
    _golden_sha_out=$(sha256sum "$_golden_sha_file") || return 1
  elif command -v shasum >/dev/null 2>&1; then
    _golden_sha_out=$(shasum -a 256 "$_golden_sha_file") || return 1
  else
    printf 'golden_sha256: neither sha256sum nor shasum found\n' >&2
    return 1
  fi
  # GNU sha256sum prefixes a backslash when filenames contain special characters.
  _golden_sha_out="${_golden_sha_out#\\}"
  printf '%s\n' "${_golden_sha_out%%[ 	]*}"
}

# golden_text GATE REL_PATH ACTUAL_FILE: records, checks, or measures a golden artifact.
golden_text() {
  golden_mode_check
  _golden_gate="${1:-}"
  _golden_rel="${2:-}"
  _golden_actual="${3:-}"
  if [ -z "${ROOT:-}" ]; then
    printf 'golden_text: ROOT is not set\n' >&2
    return 1
  fi
  if [ -z "$_golden_gate" ] || [ -z "$_golden_rel" ]; then
    printf 'golden_text: usage: golden_text GATE REL_PATH ACTUAL_FILE\n' >&2
    return 1
  fi
  if [ "${STAVE_GOLDEN:-off}" = off ]; then
    return 0
  fi
  if [ ! -f "$_golden_actual" ]; then
    printf 'golden_text: missing actual file for %s/%s: %s\n' "$_golden_gate" "$_golden_rel" "$_golden_actual" >&2
    return 1
  fi
  _golden_path="$ROOT/tests/golden/$_golden_gate/$_golden_rel"
  case "$STAVE_GOLDEN" in
    write)
      mkdir -p "$(dirname "$_golden_path")"
      cp "$_golden_actual" "$_golden_path"
      ;;
    check)
      if [ ! -f "$_golden_path" ]; then
        printf 'golden_text: missing golden %s/%s (%s)\n' "$_golden_gate" "$_golden_rel" "$_golden_path" >&2
        return 1
      fi
      if ! cmp -s "$_golden_path" "$_golden_actual"; then
        printf 'golden_text: mismatch %s/%s\n' "$_golden_gate" "$_golden_rel" >&2
        diff -u "$_golden_path" "$_golden_actual" | head -n 20 >&2 || true
        return 1
      fi
      ;;
    measure)
      _golden_bytes=$(wc -c < "$_golden_actual")
      _golden_bytes=$((_golden_bytes))
      _golden_line="$_golden_bytes $_golden_gate/$_golden_rel"
      if [ -n "${GOLDEN_MEASURE_LOG:-}" ]; then
        mkdir -p "$(dirname "$GOLDEN_MEASURE_LOG")"
        printf '%s\n' "$_golden_line" >> "$GOLDEN_MEASURE_LOG"
      else
        printf '%s\n' "$_golden_line"
      fi
      ;;
  esac
}

# golden_manifest_init TMPFILE: initializes an empty manifest staging file.
golden_manifest_init() {
  golden_mode_check
  _golden_tmp="${1:-}"
  if [ -z "$_golden_tmp" ]; then
    printf 'golden_manifest_init: TMPFILE is required\n' >&2
    return 1
  fi
  mkdir -p "$(dirname "$_golden_tmp")"
  : > "$_golden_tmp"
}

# golden_manifest_add TMPFILE KEY FILE: appends a "KEY SHA256 BYTES" entry to TMPFILE.
golden_manifest_add() {
  golden_mode_check
  _golden_tmp="${1:-}"
  _golden_key="${2:-}"
  _golden_file="${3:-}"
  if [ "${STAVE_GOLDEN:-off}" = off ]; then
    return 0
  fi
  if [ -z "$_golden_tmp" ] || [ -z "$_golden_key" ] || [ ! -f "$_golden_file" ]; then
    printf 'golden_manifest_add: invalid arguments or missing file: %s\n' "$_golden_file" >&2
    return 1
  fi
  _golden_sha=$(golden_sha256 "$_golden_file") || return 1
  _golden_bytes=$(wc -c < "$_golden_file")
  _golden_bytes=$((_golden_bytes))
  printf '%s %s %s\n' "$_golden_key" "$_golden_sha" "$_golden_bytes" >> "$_golden_tmp"
}

# golden_manifest_finish GATE MANIFEST_REL TMPFILE: sorts entries and writes, checks, or measures.
golden_manifest_finish() {
  golden_mode_check
  _golden_gate="${1:-}"
  _golden_rel="${2:-}"
  _golden_tmp="${3:-}"
  if [ -z "${ROOT:-}" ]; then
    printf 'golden_manifest_finish: ROOT is not set\n' >&2
    return 1
  fi
  if [ -z "$_golden_gate" ] || [ -z "$_golden_rel" ] || [ ! -f "$_golden_tmp" ]; then
    printf 'golden_manifest_finish: invalid arguments or missing tmpfile: %s\n' "$_golden_tmp" >&2
    return 1
  fi
  if [ "${STAVE_GOLDEN:-off}" = off ]; then
    return 0
  fi
  _golden_sorted="$_golden_tmp.sorted"
  LC_ALL=C sort "$_golden_tmp" > "$_golden_sorted"
  _golden_path="$ROOT/tests/golden/$_golden_gate/$_golden_rel"
  case "$STAVE_GOLDEN" in
    write)
      mkdir -p "$(dirname "$_golden_path")"
      cp "$_golden_sorted" "$_golden_path"
      rm -f "$_golden_sorted"
      ;;
    check)
      if [ ! -f "$_golden_path" ]; then
        printf 'golden_manifest_finish: missing golden %s/%s (%s)\n' "$_golden_gate" "$_golden_rel" "$_golden_path" >&2
        rm -f "$_golden_sorted"
        return 1
      fi
      if ! cmp -s "$_golden_path" "$_golden_sorted"; then
        printf 'golden_manifest_finish: mismatch %s/%s\n' "$_golden_gate" "$_golden_rel" >&2
        LC_ALL=C awk '
          NR == FNR {
            old_keys[++n_old] = $1
            old_sha[$1] = $2
            old_bytes[$1] = $3
            old_seen[$1] = 1
            next
          }
          {
            new_seen[$1] = 1
            if (!($1 in old_seen)) {
              diffs[++n] = "added: " $1 " (" $2 " " $3 "B)"
            } else if (old_sha[$1] != $2 || old_bytes[$1] != $3) {
              diffs[++n] = "changed: " $1 " (" old_sha[$1] " " old_bytes[$1] "B -> " $2 " " $3 "B)"
            }
          }
          END {
            for (i = 1; i <= n_old; i++) {
              k = old_keys[i]
              if (!(k in new_seen)) {
                diffs[++n] = "removed: " k " (" old_sha[k] " " old_bytes[k] "B)"
              }
            }
            limit = 20
            for (i = 1; i <= n && i <= limit; i++) {
              print diffs[i]
            }
            if (n > limit) {
              printf "... and %d more difference(s)\n", n - limit
            }
          }
        ' "$_golden_path" "$_golden_sorted" >&2
        rm -f "$_golden_sorted"
        return 1
      fi
      rm -f "$_golden_sorted"
      ;;
    measure)
      _golden_mbytes=$(wc -c < "$_golden_sorted")
      _golden_mbytes=$((_golden_mbytes))
      _golden_stats=$(LC_ALL=C awk '{ sum += $3; cnt++ } END { printf "%d %d\n", sum + 0, cnt + 0 }' "$_golden_sorted")
      _golden_pbytes="${_golden_stats%% *}"
      _golden_count="${_golden_stats#* }"
      _golden_line="$_golden_mbytes $_golden_gate/$_golden_rel payload=$_golden_pbytes entries=$_golden_count"
      if [ -n "${GOLDEN_MEASURE_LOG:-}" ]; then
        mkdir -p "$(dirname "$GOLDEN_MEASURE_LOG")"
        printf '%s\n' "$_golden_line" >> "$GOLDEN_MEASURE_LOG"
      else
        printf '%s\n' "$_golden_line"
      fi
      rm -f "$_golden_sorted"
      ;;
  esac
}

# golden_check_trailer RANGE CHANGED_KINDS: verifies Golden-Change trailers in RANGE cover every
# <gate>/<kind> token in CHANGED_KINDS (newline- or space-separated).
golden_check_trailer() {
  _golden_range="${1:-}"
  _golden_kinds="${2:-}"
  if [ -z "$_golden_range" ]; then
    printf 'golden_check_trailer: RANGE is required\n' >&2
    return 1
  fi
  _golden_vals=$(git log --format='%(trailers:key=Golden-Change,valueonly)' "$_golden_range") || return 1
  _golden_missing=$(GOLDEN_TRAILER_VALS="$_golden_vals" GOLDEN_TRAILER_KINDS="$_golden_kinds" LC_ALL=C awk '
    BEGIN {
      vals = ENVIRON["GOLDEN_TRAILER_VALS"]
      kinds = ENVIRON["GOLDEN_TRAILER_KINDS"]
      gsub(/,/, " ", vals)
      n = split(vals, a)
      for (i = 1; i <= n; i++) {
        if (a[i] != "") covered[a[i]] = 1
      }
      m = split(kinds, b)
      for (i = 1; i <= m; i++) {
        if (b[i] != "" && !(b[i] in covered)) {
          miss = (miss == "" ? b[i] : miss " " b[i])
        }
      }
      if (miss != "") print miss
    }
  ')
  if [ -n "$_golden_missing" ]; then
    printf 'golden_check_trailer: missing Golden-Change trailer for: %s\n' "$_golden_missing" >&2
    return 1
  fi
  return 0
}
