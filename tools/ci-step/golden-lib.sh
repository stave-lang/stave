# Shared golden helper library for CI gate scripts (POSIX /bin/sh, sourced).
# Callers set ROOT before invoking golden_text or golden_manifest_finish.
# Mode is controlled by STAVE_GOLDEN=off|write|check|measure (default: off).
# Text goldens (golden_text) live in tests/golden/: write rewrites them, check fails on any
# difference. Hash manifests (golden_manifest_*) and volatile text (golden_artifact) are not in
# git: every non-off mode writes them under golden_manifest_dir, and golden_manifest_compare
# reports how two such dirs differ.
# Optional GOLDEN_MEASURE_LOG redirects measure output from stdout to a file;
# golden_measure_setup sets a default log when unset, and golden_measure_summary
# prints per-gate and per-kind byte totals.

STAVE_GOLDEN="${STAVE_GOLDEN:-off}"

# Item manifests (STAVE_MANIFEST_ITEMS=1): beside each hash manifest, the dumps it hashes split
# into items by tools/ci-step/golden-items.sh, as "KEY#ITEM SHA BYTES" lines in MANIFEST.items.
# GOLDEN_ITEM_KINDS is the set of dump kinds split, in golden-items.sh's names: ir objin fns plan
# layout, and the front-end dumps tokens items ast names types borrow sigs mir flow. Left out are
# the front-end dumps that hold the text of every std file a root links (tokens ast names types
# borrow) or one item per std body (mir flow): splitting them costs about as much CPU as the rest of
# stage1-gate and gives most of all item lines, while a std change already shows by fn and site
# file in the IR items and by module in sigs. A dump that is not split still has its whole-file
# hash. An item hash keeps its first GOLDEN_ITEM_HEX hex digits: it only locates a change the
# whole-file hash records.
GOLDEN_ITEM_KINDS="${GOLDEN_ITEM_KINDS-ir objin fns plan layout items sigs}"
GOLDEN_ITEM_HEX="${GOLDEN_ITEM_HEX:-16}"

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

golden_norm() {
  GOLDEN_NORM_ROOT="${ROOT:-}" LC_ALL=C awk '
    BEGIN { r = ENVIRON["GOLDEN_NORM_ROOT"]; n = length(r) }
    n == 0 { print; next }
    {
      out = ""
      s = $0
      while ((p = index(s, r)) > 0) {
        out = out substr(s, 1, p - 1) "<ROOT>"
        s = substr(s, p + n)
      }
      print out s
    }' | LC_ALL=C sed -E \
    -e 's#(<ROOT>/(std|runtime|runtime-wasm|runtime-gpu)/[^ :"]*):[0-9]+:[0-9]+#\1:LL:CC#g' \
    -e 's#("file":"<ROOT>/(std|runtime|runtime-wasm|runtime-gpu)/[^"]*","line":)[0-9]+(,"col":)[0-9]+(,"len":[0-9]+,"offset":)[0-9]+#\10\30\40#g' \
    -e 's#(of the program take )[0-9]+( bytes together)#\1N\2#g'
}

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

golden_bless() {
  _golden_bpath="$(golden_manifest_dir)/bless/$1"
  if ! mkdir -p "$(dirname "$_golden_bpath")" || ! cp "$2" "$_golden_bpath"; then
    golden_warn "golden_bless: cannot write $_golden_bpath"
  fi
}

golden_bless_keys() {
  if [ -z "${3:-}" ]; then
    golden_bless "$1" "$2"
    return 0
  fi
  _golden_bk="$1.part-$(cksum < "$3" | cut -d ' ' -f 1)"
  golden_bless "$_golden_bk" "$2"
  golden_bless "$_golden_bk.roots" "$3"
  golden_bless "$_golden_bk.all" "$4"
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
        golden_bless "tests/golden/$_golden_gate/$_golden_rel" "$_golden_actual"
        return 1
      fi
      if ! cmp -s "$_golden_path" "$_golden_actual"; then
        printf 'golden_text: mismatch %s/%s\n' "$_golden_gate" "$_golden_rel" >&2
        diff -u "$_golden_path" "$_golden_actual" | head -n 20 >&2 || true
        golden_bless "tests/golden/$_golden_gate/$_golden_rel" "$_golden_actual"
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
  rm -rf "$_golden_tmp.items" "$_golden_tmp.queue" "$_golden_tmp.split" "$_golden_tmp.keys"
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
  # With items, a file golden-items.sh may split (by name or first line, as it decides) is queued:
  # golden_manifest_items splits the queue in parallel, so such a file must stay as it is until
  # then (checked by its hash). Any other file (an ELF, an error text) may go once it is added.
  if [ "${STAVE_MANIFEST_ITEMS:-}" = 1 ]; then
    case "${_golden_file##*/}" in
      tokens.txt | items.txt | ast.txt | names.txt | types.txt | borrow.txt | sigs.txt | mir.txt | flow.txt) _golden_split=1 ;;
      *.elf | *.err | *.norm) _golden_split=0 ;;
      *)
        case "$(head -c 16 "$_golden_file" | tr -d '\000')" in
          "stave.ir "* | "objin "* | "fns "* | "plan "* | "types "*) _golden_split=1 ;;
          *) _golden_split=0 ;;
        esac
        ;;
    esac
    if [ "$_golden_split" = 1 ]; then
      printf '%s\t%s\t%s\n' "$_golden_key" "$_golden_sha" "$_golden_file" >> "$_golden_tmp.queue"
    fi
  fi
}

golden_manifest_add_list() {
  golden_mode_check
  _golden_tmp="${1:-}"
  _golden_list="${2:-}"
  if [ "${STAVE_GOLDEN:-off}" = off ]; then
    return 0
  fi
  if [ -z "$_golden_tmp" ] || [ -z "$_golden_list" ]; then
    printf 'golden_manifest_add_list: TMPFILE and LIST_FILE are required\n' >&2
    return 1
  fi
  [ -s "$_golden_list" ] || return 0
  python3 - "$_golden_tmp" "$_golden_list" "${STAVE_MANIFEST_ITEMS:-0}" "${STAVE_JOBS:-}" <<'PY'
import concurrent.futures
import hashlib
import os
import sys

tmpfile, listfile, want_items_s, jobs_s = sys.argv[1:5]
want_items = want_items_s == "1"
jobs = int(jobs_s) if jobs_s.isdigit() and int(jobs_s) > 0 else (os.cpu_count() or 4)
fe_names = {
    "tokens.txt",
    "items.txt",
    "ast.txt",
    "names.txt",
    "types.txt",
    "borrow.txt",
    "sigs.txt",
    "mir.txt",
    "flow.txt",
}
hdr_prefixes = (b"stave.ir ", b"objin ", b"fns ", b"plan ", b"types ")

entries = []
with open(listfile, "r", encoding="latin1") as fh:
    for raw in fh:
        raw = raw.rstrip("\r\n")
        if not raw:
            continue
        parts = raw.split("\t", 1)
        if len(parts) != 2 or not parts[0] or not parts[1]:
            sys.stderr.write(f"golden_manifest_add_list: bad line: {raw}\n")
            sys.exit(1)
        entries.append((parts[0], parts[1]))


def work(entry):
    key, fpath = entry
    if not os.path.isfile(fpath):
        return (False, key, fpath, "", 0, False)
    h = hashlib.sha256()
    size = 0
    head = b""
    with open(fpath, "rb") as fh:
        while True:
            chunk = fh.read(1 << 20)
            if not chunk:
                break
            if want_items and len(head) < 16:
                head += chunk[: 16 - len(head)]
            h.update(chunk)
            size += len(chunk)
    splittable = False
    if want_items:
        base = os.path.basename(fpath)
        if base in fe_names:
            splittable = True
        elif base.endswith((".elf", ".err", ".norm")):
            splittable = False
        else:
            splittable = head.replace(b"\x00", b"").startswith(hdr_prefixes)
    return (True, key, fpath, h.hexdigest(), size, splittable)


with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
    results = list(pool.map(work, entries))

manifest_lines = []
queue_lines = []
for ok, key, fpath, sha, size, splittable in results:
    if not ok:
        sys.stderr.write(f"golden_manifest_add_list: missing file: {fpath}\n")
        sys.exit(1)
    manifest_lines.append(f"{key} {sha} {size}\n")
    if splittable:
        queue_lines.append(f"{key}\t{sha}\t{fpath}\n")

with open(tmpfile, "a", encoding="latin1") as mf:
    mf.write("".join(manifest_lines))
if queue_lines:
    with open(tmpfile + ".queue", "a", encoding="latin1") as qf:
        qf.write("".join(queue_lines))
PY
}

golden_items_part() {
  if ! GOLDEN_ITEM_KINDS="$GOLDEN_ITEM_KINDS" GOLDEN_ITEM_HEX="$GOLDEN_ITEM_HEX" STAVE_BASE_MANIFEST_FILE="${_golden_base_mfile:-}" \
    sh "$ROOT/tools/ci-step/golden-items.sh" --queue "$1" "$2"; then
    return 1
  fi
}

# golden_manifest_items TMPFILE: splits the files golden_manifest_add queued for TMPFILE into
# items, one job per CPU, appending them to TMPFILE.items. golden_manifest_finish calls it; a
# caller that keeps TMPFILE for a later merge calls it while the files are still there. Items only
# explain a hash change in the report, so a failing split (a tooling fault, or a dump that changed
# after it was hashed) returns 1 with a message on stderr and leaves no TMPFILE.items: the caller
# warns and goes on without those items. Nothing is printed on stdout.
golden_manifest_items() {
  _golden_tmp="${1:-}"
  [ -f "$_golden_tmp.queue" ] || return 0
  _golden_ifail=0
  _golden_qd="$_golden_tmp.split"
  if [ ! -f "${ROOT:-}/tools/ci-step/golden-items.sh" ]; then
    printf 'golden_manifest_items: %s/tools/ci-step/golden-items.sh not found\n' "${ROOT:-}" >&2
    _golden_ifail=1
  elif ! { rm -rf "$_golden_qd" && mkdir -p "$_golden_qd"; }; then
    _golden_ifail=1
  else
    _golden_jobs="${STAVE_JOBS:-}"
    case "$_golden_jobs" in
      '' | *[!0-9]* | 0*) _golden_jobs=$(nproc 2>/dev/null || echo 2) ;;
    esac
    LC_ALL=C awk -v n="$_golden_jobs" -v d="$_golden_qd" '{ print > (d "/q" ((NR - 1) % n)) }' "$_golden_tmp.queue" || _golden_ifail=1
  fi
  if [ "$_golden_ifail" = 0 ]; then
    _golden_pids=""
    for _golden_q in "$_golden_qd"/q*; do
      [ -f "$_golden_q" ] || continue
      golden_items_part "$_golden_q" "$_golden_q.out" &
      _golden_pids="$_golden_pids $!"
    done
    for _golden_p in $_golden_pids; do
      wait "$_golden_p" || _golden_ifail=1
    done
  fi
  if [ "$_golden_ifail" = 0 ]; then
    cat "$_golden_qd"/q*.out >> "$_golden_tmp.items" || _golden_ifail=1
  fi
  rm -rf "$_golden_qd" "$_golden_tmp.queue"
  if [ "$_golden_ifail" != 0 ]; then
    rm -f "$_golden_tmp.items"
    return 1
  fi
}

# golden_warn MESSAGE: prints MESSAGE as a warning on stderr, and as a GitHub Actions warning
# annotation on stdout when run there.
golden_warn() {
  printf 'warning: %s\n' "$*" >&2
  if [ "${GITHUB_ACTIONS:-}" = true ]; then printf '::warning::%s\n' "$*"; fi
}

# golden_manifest_dir: prints the directory hash manifests and other untracked artifacts go to:
# STAVE_MANIFEST_DIR (relative to ROOT when not absolute), default $ROOT/target/golden-manifest.
golden_manifest_dir() {
  _golden_mdir="${STAVE_MANIFEST_DIR:-target/golden-manifest}"
  case "$_golden_mdir" in
    /*) ;;
    *) _golden_mdir="$ROOT/$_golden_mdir" ;;
  esac
  printf '%s\n' "$_golden_mdir"
}

# golden_keys_text MANIFEST DEPTH OUT: writes to OUT the keys of MANIFEST grouped, sorted (C
# locale): one line
# `PREFIX SUFFIX...` per prefix, PREFIX a key up to and including its DEPTH-th last `/` or `:`; a
# key with fewer separators is a line of its own.
golden_keys_text() {
  LC_ALL=C awk -v n="$2" '
    {
      k = $1
      p = length(k)
      for (i = 0; i < n; i++) {
        if (i > 0) p--
        while (p > 0 && substr(k, p, 1) != "/" && substr(k, p, 1) != ":") p--
        if (p <= 0) break
      }
      if (p <= 0) { print k; next }
      pre = substr(k, 1, p)
      g[pre] = g[pre] " " substr(k, p + 1)
    }
    END { for (pre in g) print pre g[pre] }
  ' "$1" > "$3.raw" || return 1
  LC_ALL=C sort "$3.raw" > "$3" || return 1
  rm -f "$3.raw"
}

# golden_keys GATE KEYS_REL ACTUAL [PART ALL]: the key set of a hash manifest as a text golden,
# tests/golden/GATE/KEYS_REL: write rewrites it, check fails on any difference, so an entry that
# appears, vanishes, or turns into another kind (a refusal's `.err`) fails while its hash does
# not. With PART and ALL (files of line prefixes), the run covers only the lines whose first word
# is in PART: write replaces those and drops the lines whose first word is not in ALL; check
# compares those and fails on a line whose first word is not in ALL.
golden_keys() {
  _golden_kpath="$ROOT/tests/golden/$1/$2"
  _golden_kact="$3"
  _golden_kpart="${4:-}"
  _golden_kall="${5:-}"
  _golden_ksel='
    FILENAME == pf { part[$1] = 1; next }
    FILENAME == af { all[$1] = 1; next }
    !($1 in all) { print > stale; next }
    ($1 in part) == want'
  case "$STAVE_GOLDEN" in
    write)
      mkdir -p "$(dirname "$_golden_kpath")" || return 1
      if [ -n "$_golden_kpart" ]; then
        : > "$_golden_kact.rest" || return 1
        if [ -f "$_golden_kpath" ]; then
          LC_ALL=C awk -v pf="$_golden_kpart" -v af="$_golden_kall" -v stale=/dev/null -v want=0 "$_golden_ksel" \
            "$_golden_kpart" "$_golden_kall" "$_golden_kpath" > "$_golden_kact.rest" || return 1
        fi
        LC_ALL=C sort "$_golden_kact.rest" "$_golden_kact" > "$_golden_kpath" || return 1
      else
        cp "$_golden_kact" "$_golden_kpath" || return 1
      fi
      ;;
    check)
      if [ ! -f "$_golden_kpath" ]; then
        printf 'golden_keys: missing golden %s/%s (%s); STAVE_GOLDEN=write makes it\n' "$1" "$2" "$_golden_kpath" >&2
        golden_bless_keys "tests/golden/$1/$2" "$_golden_kact" "$_golden_kpart" "$_golden_kall"
        return 1
      fi
      _golden_kwant="$_golden_kpath"
      if [ -n "$_golden_kpart" ]; then
        _golden_kwant="$_golden_kact.want"
        : > "$_golden_kact.stale" || return 1
        LC_ALL=C awk -v pf="$_golden_kpart" -v af="$_golden_kall" -v stale="$_golden_kact.stale" -v want=1 "$_golden_ksel" \
          "$_golden_kpart" "$_golden_kall" "$_golden_kpath" > "$_golden_kwant" || return 1
        if [ -s "$_golden_kact.stale" ]; then
          printf 'golden_keys: %s/%s has lines of no corpus root; STAVE_GOLDEN=write drops them:\n' "$1" "$2" >&2
          head -n 20 "$_golden_kact.stale" >&2
          golden_bless_keys "tests/golden/$1/$2" "$_golden_kact" "$_golden_kpart" "$_golden_kall"
          return 1
        fi
      fi
      if ! cmp -s "$_golden_kwant" "$_golden_kact"; then
        printf 'golden_keys: mismatch %s/%s: an entry appeared, vanished, or changed kind (a refusal is `.err`); if that is meant, STAVE_GOLDEN=write rewrites it\n' "$1" "$2" >&2
        diff -u "$_golden_kwant" "$_golden_kact" | head -n 40 >&2 || true
        golden_bless_keys "tests/golden/$1/$2" "$_golden_kact" "$_golden_kpart" "$_golden_kall"
        return 1
      fi
      ;;
  esac
}

# golden_manifest_finish GATE MANIFEST_REL TMPFILE [KEYS_REL [DEPTH [PART ALL]]]: sorts entries
# into the manifest dir and checks their keys. Hash manifests are not kept in git and their hashes
# are never compared here: every non-off mode writes $(golden_manifest_dir)/GATE/MANIFEST_REL,
# and CI reports how it differs from main's. The key set is a text golden (golden_keys, keys
# grouped by golden_keys_text with DEPTH, default 1) in tests/golden/GATE/KEYS_REL, default
# MANIFEST_REL with `.sha` replaced by `.keys`; `-` has none, for a manifest whose keys the gate
# checks itself. A copy of the manifest under tests/golden/ fails check mode so a stale one cannot
# pass for an oracle.
golden_manifest_finish() {
  golden_mode_check
  _golden_gate="${1:-}"
  _golden_rel="${2:-}"
  _golden_tmp="${3:-}"
  _golden_krel="${4:-${_golden_rel%.sha}.keys}"
  _golden_kdepth="${5:-1}"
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
  _golden_path="$(golden_manifest_dir)/$_golden_gate/$_golden_rel"
  if ! mkdir -p "$(dirname "$_golden_path")" || ! LC_ALL=C sort "$_golden_tmp" > "$_golden_path" ||
    ! rm -f "$_golden_path.items"; then
    printf 'golden_manifest_finish: cannot write %s\n' "$_golden_path" >&2
    return 1
  fi
  _golden_ffail=0
  if [ "$_golden_krel" != - ] && [ "$STAVE_GOLDEN" != measure ]; then
    if ! golden_keys_text "$_golden_path" "$_golden_kdepth" "$_golden_tmp.keys"; then
      printf 'golden_manifest_finish: cannot list the keys of %s\n' "$_golden_path" >&2
      return 1
    fi
    golden_keys "$_golden_gate" "$_golden_krel" "$_golden_tmp.keys" "${6:-}" "${7:-}" || _golden_ffail=1
  fi
  _golden_base_mfile=""
  if [ -n "${STAVE_BASE_MANIFEST_DIR:-}" ] && [ -f "$STAVE_BASE_MANIFEST_DIR/$_golden_gate/$_golden_rel" ]; then
    _golden_base_mfile="$STAVE_BASE_MANIFEST_DIR/$_golden_gate/$_golden_rel"
  fi
  if ! golden_manifest_items "$_golden_tmp"; then
    golden_warn "golden_manifest_finish: $_golden_gate/$_golden_rel has no item manifest: the split failed"
  elif [ -s "$_golden_tmp.items" ] && ! LC_ALL=C sort "$_golden_tmp.items" > "$_golden_path.items"; then
    rm -f "$_golden_path.items"
    golden_warn "golden_manifest_finish: $_golden_gate/$_golden_rel has no item manifest: cannot write it"
  fi
  _golden_base_mfile=""
  case "$STAVE_GOLDEN" in
    check)
      if [ -e "$ROOT/tests/golden/$_golden_gate/$_golden_rel" ]; then
        printf 'golden_manifest_finish: tests/golden/%s/%s exists; hash manifests live in %s, delete it\n' "$_golden_gate" "$_golden_rel" "$(golden_manifest_dir)" >&2
        return 1
      fi
      ;;
    measure)
      _golden_mbytes=$(wc -c < "$_golden_path")
      _golden_mbytes=$((_golden_mbytes))
      _golden_stats=$(LC_ALL=C awk '{ sum += $3; cnt++ } END { printf "%d %d\n", sum + 0, cnt + 0 }' "$_golden_path")
      _golden_pbytes="${_golden_stats%% *}"
      _golden_count="${_golden_stats#* }"
      _golden_line="$_golden_mbytes $_golden_gate/$_golden_rel payload=$_golden_pbytes entries=$_golden_count"
      if [ -n "${GOLDEN_MEASURE_LOG:-}" ]; then
        mkdir -p "$(dirname "$GOLDEN_MEASURE_LOG")"
        printf '%s\n' "$_golden_line" >> "$GOLDEN_MEASURE_LOG"
      else
        printf '%s\n' "$_golden_line"
      fi
      ;;
  esac
  return "$_golden_ffail"
}

# golden_artifact GATE REL_PATH ACTUAL_FILE: a text output too volatile to review as a golden
# (byte counts that move with any std change): copied verbatim into the manifest dir in every
# non-off mode, like a hash manifest, and reported, never compared here.
golden_artifact() {
  golden_mode_check
  _golden_gate="${1:-}"
  _golden_rel="${2:-}"
  _golden_actual="${3:-}"
  if [ -z "${ROOT:-}" ]; then
    printf 'golden_artifact: ROOT is not set\n' >&2
    return 1
  fi
  if [ -z "$_golden_gate" ] || [ -z "$_golden_rel" ] || [ ! -f "$_golden_actual" ]; then
    printf 'golden_artifact: invalid arguments or missing file: %s\n' "$_golden_actual" >&2
    return 1
  fi
  if [ "${STAVE_GOLDEN:-off}" = off ]; then
    return 0
  fi
  _golden_path="$(golden_manifest_dir)/$_golden_gate/$_golden_rel"
  if ! mkdir -p "$(dirname "$_golden_path")" || ! cp "$_golden_actual" "$_golden_path"; then
    printf 'golden_artifact: cannot write %s\n' "$_golden_path" >&2
    return 1
  fi
  case "$STAVE_GOLDEN" in
    check)
      if [ -e "$ROOT/tests/golden/$_golden_gate/$_golden_rel" ]; then
        printf 'golden_artifact: tests/golden/%s/%s exists; it lives in %s, delete it\n' "$_golden_gate" "$_golden_rel" "$(golden_manifest_dir)" >&2
        return 1
      fi
      ;;
    measure)
      _golden_bytes=$(wc -c < "$_golden_path")
      _golden_line="$((_golden_bytes)) $_golden_gate/$_golden_rel"
      if [ -n "${GOLDEN_MEASURE_LOG:-}" ]; then
        mkdir -p "$(dirname "$GOLDEN_MEASURE_LOG")"
        printf '%s\n' "$_golden_line" >> "$GOLDEN_MEASURE_LOG"
      else
        printf '%s\n' "$_golden_line"
      fi
      ;;
  esac
}

golden_hash_guard() {
  if [ -z "${ROOT:-}" ]; then
    printf 'golden_hash_guard: ROOT is not set\n' >&2
    return 1
  fi
  if git -C "$ROOT" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    _golden_hg=$(git -C "$ROOT" ls-files -- 'tests/golden/*.sha' 'tests/golden/*.items' 'tests/golden/ir/mutants*.txt' tests/golden/gate/stats.txt) || return 1
  else
    _golden_hg=$(cd "$ROOT" && find tests/golden \( -name '*.sha' -o -name '*.items' -o -path 'tests/golden/ir/mutants*.txt' -o -path tests/golden/gate/stats.txt \) -print) || return 1
  fi
  if [ -n "$_golden_hg" ]; then
    printf 'golden_hash_guard: these live in the manifest dir (golden-lib.sh), not in tests/golden/; delete:\n%s\n' "$_golden_hg" >&2
    return 1
  fi
  echo "golden_hash_guard: ok"
}

# golden_manifest_compare BASE_DIR HEAD_DIR: prints a markdown summary of how the manifest dir
# HEAD_DIR differs from BASE_DIR (tools/ci-step/golden-compare.sh). Never fails on a difference;
# returns 1 when the compare itself fails.
golden_manifest_compare() {
  if [ $# -ne 2 ]; then
    printf 'golden_manifest_compare: usage: golden_manifest_compare BASE_DIR HEAD_DIR\n' >&2
    return 2
  fi
  if [ -z "${ROOT:-}" ]; then
    printf 'golden_manifest_compare: ROOT is not set\n' >&2
    return 2
  fi
  sh "$ROOT/tools/ci-step/golden-compare.sh" "$1" "$2"
}

# golden_measure_setup DEFAULT_LOG: initializes GOLDEN_MEASURE_LOG in measure mode.
# Preserves an externally set GOLDEN_MEASURE_LOG so multiple gates can append to one log.
golden_measure_setup() {
  golden_mode_check
  if [ "${STAVE_GOLDEN:-off}" != measure ]; then
    return 0
  fi
  _golden_def_log="${1:-}"
  if [ -z "${GOLDEN_MEASURE_LOG:-}" ]; then
    if [ -z "$_golden_def_log" ]; then
      printf 'golden_measure_setup: DEFAULT_LOG is required when GOLDEN_MEASURE_LOG is unset\n' >&2
      return 1
    fi
    GOLDEN_MEASURE_LOG="$_golden_def_log"
    export GOLDEN_MEASURE_LOG
    mkdir -p "$(dirname "$GOLDEN_MEASURE_LOG")"
    : > "$GOLDEN_MEASURE_LOG"
  else
    mkdir -p "$(dirname "$GOLDEN_MEASURE_LOG")"
  fi
}

# golden_measure_summary [LOG_FILE] [GATE]: prints per-gate and per-kind byte totals in measure mode.
golden_measure_summary() {
  golden_mode_check
  if [ "${STAVE_GOLDEN:-off}" != measure ]; then
    return 0
  fi
  _golden_log="${1:-${GOLDEN_MEASURE_LOG:-}}"
  _golden_filter_gate="${2:-}"
  if [ -z "$_golden_log" ] || [ ! -f "$_golden_log" ]; then
    printf 'golden_measure_summary: measure log not found: %s\n' "$_golden_log" >&2
    return 1
  fi
  GOLDEN_SUMMARY_GATE="$_golden_filter_gate" LC_ALL=C awk '
    function sort_arr(arr, n,    i, j, tmp) {
      for (i = 2; i <= n; i++) {
        tmp = arr[i]
        j = i - 1
        while (j >= 1 && arr[j] > tmp) {
          arr[j + 1] = arr[j]
          j--
        }
        arr[j + 1] = tmp
      }
    }
    BEGIN {
      filter_gate = ENVIRON["GOLDEN_SUMMARY_GATE"]
    }
    NF >= 2 {
      b = $1 + 0
      slash = index($2, "/")
      if (slash == 0) next
      gate = substr($2, 1, slash - 1)
      rel = substr($2, slash + 1)
      if (filter_gate != "" && gate != filter_gate) next

      sub_slash = index(rel, "/")
      if (sub_slash > 0) {
        top = substr(rel, 1, sub_slash - 1)
        base = rel
        sub(/^.*\//, "", base)
        if (match(base, /\.[^.]+$/)) {
          kind = top "/*" substr(base, RSTART, RLENGTH)
        } else {
          kind = top "/*"
        }
      } else {
        kind = rel
      }

      pbytes = 0
      mcnt = 0
      is_manifest = 0
      for (i = 3; i <= NF; i++) {
        if (substr($i, 1, 8) == "payload=") {
          pbytes = substr($i, 9) + 0
          is_manifest = 1
        } else if (substr($i, 1, 8) == "entries=") {
          mcnt = substr($i, 9) + 0
          is_manifest = 1
        }
      }

      if (!(gate in seen_gate)) {
        seen_gate[gate] = 1
        gates[++n_gates] = gate
      }
      gk = gate SUBSEP kind
      if (!(gk in seen_gk)) {
        seen_gk[gk] = 1
        gate_kind_cnt[gate]++
        gate_kinds[gate, gate_kind_cnt[gate]] = kind
      }

      gk_files[gk]++
      gk_bytes[gk] += b
      gk_payload[gk] += pbytes
      gk_entries[gk] += mcnt
      gk_manifests[gk] += is_manifest

      g_files[gate]++
      g_bytes[gate] += b
      g_payload[gate] += pbytes
      g_entries[gate] += mcnt
      g_manifests[gate] += is_manifest

      all_files++
      all_bytes += b
      all_payload += pbytes
      all_entries += mcnt
      all_manifests += is_manifest
    }
    END {
      if (n_gates == 0) {
        if (filter_gate != "") {
          printf "golden-measure: gate=%s (0 artifacts, 0 bytes)\n", filter_gate
        } else {
          print "golden-measure: (0 artifacts, 0 bytes)"
        }
        exit 0
      }
      sort_arr(gates, n_gates)
      for (gi = 1; gi <= n_gates; gi++) {
        g = gates[gi]
        printf "golden-measure: gate=%s\n", g
        nk = gate_kind_cnt[g]
        for (ki = 1; ki <= nk; ki++) tmp_k[ki] = gate_kinds[g, ki]
        sort_arr(tmp_k, nk)
        for (ki = 1; ki <= nk; ki++) {
          k = tmp_k[ki]
          gk = g SUBSEP k
          if (gk_manifests[gk] > 0) {
            printf "  %s/%s: %d manifest(s), %d bytes (payload=%d bytes, entries=%d)\n",
              g, k, gk_files[gk], gk_bytes[gk], gk_payload[gk], gk_entries[gk]
          } else {
            printf "  %s/%s: %d file(s), %d bytes\n",
              g, k, gk_files[gk], gk_bytes[gk]
          }
        }
        if (g_manifests[g] > 0) {
          printf "  total %s: %d artifact(s), %d bytes (manifest_payload=%d bytes, entries=%d)\n",
            g, g_files[g], g_bytes[g], g_payload[g], g_entries[g]
        } else {
          printf "  total %s: %d artifact(s), %d bytes\n",
            g, g_files[g], g_bytes[g]
        }
      }
      if (n_gates > 1) {
        if (all_manifests > 0) {
          printf "golden-measure: total all: %d artifact(s), %d bytes (manifest_payload=%d bytes, entries=%d)\n",
            all_files, all_bytes, all_payload, all_entries
        } else {
          printf "golden-measure: total all: %d artifact(s), %d bytes\n",
            all_files, all_bytes
        }
      }
    }
  ' "$_golden_log"
}
