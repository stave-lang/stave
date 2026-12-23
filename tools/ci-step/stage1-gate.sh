#!/bin/sh
# Roots: every package directory (a `stave.toml`, not descending into it) and every other `.stv`
# file below tests/conformance but gpu/ (fixtures and negative lexical cases included), the
# compiler package, and the compiler package for aarch64-linux. Manifests the tree cannot hold
# are written below target/stage1-gate/gen and are roots too: one without read permission
# (E1002 `unreadable`; read as the owner), and ones with invalid UTF-8, a byte-order mark, and
# CRLF line ends in the text of an E1002 `syntax` row. So are the package layouts with symlinks
# (the tree holds none): a dependency reached directly and through a link (one package), two
# packages of one name ranked by the real directory a link names, and a root reached through a
# link with a dependency on its real directory (the root package itself). Paths are absolute.
# Env:
#   STAVE_GOLDEN=write|check|measure (default: check): write rewrites tests/golden/gate/.
#   STAVE_STAGE1_BIN=PATH: a pre-built compiler binary (else the seed builds compiler/).
#   STAVE_GATE_KEEP=1: keeps every dump (else `mir`, `flow`, `borrow`, and `lir` go once hashed).
#   STAVE_JOBS=N (default: nproc): runs at once.
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
export ROOT
STAVE_GOLDEN="${STAVE_GOLDEN:-check}"
if [ "$STAVE_GOLDEN" = off ]; then
  echo "stage1-gate: STAVE_GOLDEN=off is not a mode (check, write, or measure)" >&2
  exit 2
fi
. "$ROOT/tools/ci-step/golden-lib.sh"
case "${STAVE_GATE_TWICE:-64}" in
  *[!0-9]* | 0?*)
    echo "stage1-gate: STAVE_GATE_TWICE must be a non-negative integer, not \`$STAVE_GATE_TWICE\`" >&2
    exit 2
    ;;
esac
OUT="$ROOT/target/stage1-gate"
S1_BIN="${STAVE_STAGE1_BIN:-}"
if [ -n "$S1_BIN" ]; then
  case "$S1_BIN" in /*) S1="$S1_BIN" ;; *) S1="$CALLER/$S1_BIN" ;; esac
  if [ ! -x "$S1" ]; then
    echo "stage1-gate: STAVE_STAGE1_BIN is not executable: $S1" >&2
    exit 2
  fi
  export STAVE_STAGE1_BIN="$S1"
else
  S1="$OUT/stage1"
fi
export STAVE_STD_DIR="$ROOT"

# root_key ROOT [TARGET]: deterministic key for ROOT under golden manifests/files.
root_key() {
  case "$1" in
    "$ROOT/tests/conformance/"*) _rk="conformance/${1#"$ROOT/tests/conformance/"}" ;;
    "$OUT/gen/"*) _rk="gen/${1#"$OUT/gen/"}" ;;
    "$ROOT/compiler") _rk="compiler" ;;
    *) _rk="$1" ;;
  esac
  if [ -n "${2:-}" ]; then
    printf '%s@%s\n' "$_rk" "$2"
  else
    printf '%s\n' "$_rk"
  fi
}

# root_group KEY: top-level group name for splitting gate diagnostics goldens by directory.
root_group() {
  case "$1" in
    conformance/*/*)
      _rg="${1#conformance/}"
      printf '%s\n' "${_rg%%/*}"
      ;;
    conformance/*) printf '_top\n' ;;
    gen/*) printf 'gen\n' ;;
    compiler*) printf 'compiler\n' ;;
    *) printf 'other\n' ;;
  esac
}

diag_text() {
  LC_ALL=C awk -v m="$1" '
    function flush() {
      if (rec != "" && m == "joined") print rec
      rec = ""
    }
    {
      if (inrec && substr($0, 1, 2) == "  ") {
        if (m == "records") print
        rec = rec "\037" $0
        next
      }
      flush()
      inrec = 0
      if (match($0, /^(error|warning|suggestion)\[E[0-9][0-9][0-9][0-9]\]: /)) {
        k = substr($0, RSTART, RLENGTH - 2)
      } else if (match($0, /: (error|warning|suggestion)\[E[0-9][0-9][0-9][0-9]\]: /)) {
        k = substr($0, RSTART + 2, RLENGTH - 4)
      } else {
        if (m == "other") print
        next
      }
      inrec = 1
      rec = $0
      if (m == "records") print
      if (m == "heads") print
      c = substr(k, index(k, "[") + 1, 5)
      if (!(c in seen)) { seen[c] = 1; codes[++nc] = c }
    }
    END {
      flush()
      if (m == "codes" && nc > 0) {
        for (i = 2; i <= nc; i++) {
          t = codes[i]
          for (j = i - 1; j >= 1 && codes[j] > t; j--) codes[j + 1] = codes[j]
          codes[j + 1] = t
        }
        line = "-- codes:"
        for (i = 1; i <= nc; i++) line = line " " codes[i]
        print line
      }
    }'
}

dump_heads() {
  LC_ALL=C awk '
    function unescape(s,   out, i, c, n, k) {
      out = ""
      while ((i = index(s, "\\")) > 0) {
        out = out substr(s, 1, i - 1)
        c = substr(s, i + 1, 1)
        if (c == "u") {
          n = 0
          for (k = 2; k < 6; k++) n = n * 16 + index("123456789abcdef", tolower(substr(s, i + k, 1)))
          out = out sprintf("%c", n)
          s = substr(s, i + 6)
        } else {
          out = out (c == "n" ? "\n" : c == "t" ? "\t" : c == "r" ? "\r" : c)
          s = substr(s, i + 2)
        }
      }
      return out s
    }
    {
      if (!match($0, /^[{]"kind":"diagnostic","code":"E[0-9][0-9][0-9][0-9]","severity":"[a-z]*","message":"/)) { print; next }
      code = substr($0, 30, 5)
      sev = substr($0, 49)
      sub(/".*/, "", sev)
      msg = substr($0, RLENGTH + 1)
      rest = msg
      sub(/","case":".*/, "", msg)
      rest = substr(rest, length(msg) + 1)
      msg = unescape(msg)
      loc = ""
      if (match(rest, /"primary":[{]"file":"[^"]*","line":[^,]*,"col":[^,]*,/)) {
        loc = substr(rest, RSTART + 19, RLENGTH - 20)
        sub(/","line":/, ":", loc)
        sub(/,"col":/, ":", loc)
        loc = loc ": "
      }
      print loc sev "[" code "]: " msg
    }'
}

eff_rows() {
  LC_ALL=C awk '
    match($0, /^[^:]*:[0-9]+:[0-9]+: /) {
      path = substr($0, 1, RLENGTH - 2)
      sub(/:[0-9]+:[0-9]+$/, "", path)
      rest = substr($0, RLENGTH + 1)
      i = index(rest, ": ")
      if (i > 0) { fn = substr(rest, 1, i - 1); tail = substr(rest, i) } else { fn = rest; tail = "" }
      c = ++seen[path SUBSEP fn]
      if (c > 1) fn = fn "#" c
      print path ": " fn tail
      next
    }
    { print }'
}

if [ "${1:-}" = "--a64" ]; then
  d="$OUT/a64/$2"
  mkdir -p "$d"
  root="$3"
  rc=0
  "$S1" check "$root" --target aarch64-linux > "$d/1.txt" 2>&1 || rc=$?
  if [ "$rc" -gt 2 ]; then
    echo "FAIL stage1 exit $rc: $root --target aarch64-linux ($(head -c 200 "$d/1.txt"))"
    exit 0
  fi
  golden_norm < "$d/1.txt" | diag_text joined | LC_ALL=C sort > "$d/golden.a64.body"
  echo "$rc" > "$d/exit"
  echo "SAME $root"
  exit 0
fi

if [ "${1:-}" = "--json" ]; then
  d="$OUT/json/$2"
  mkdir -p "$d"
  root="$3"
  shift 3
  rc=0
  "$S1" check "$root" "$@" --diagnostics json > "$d/1.txt" 2>&1 || rc=$?
  if [ "$rc" -gt 2 ]; then
    echo "FAIL stage1 exit $rc: $root${*:+ $*} --diagnostics json ($(head -c 200 "$d/1.txt"))"
    exit 0
  fi
  {
    echo "=== $(root_key "$root" "")${*:+ $*} exit $rc"
    golden_norm < "$d/1.txt"
  } > "$d/golden.json"
  echo "SAME $root"
  exit 0
fi

if [ "${1:-}" = "--one" ]; then
  d="$OUT/w/$2"
  one_n="$2"
  mkdir -p "$d"
  rm -f "$d/golden.items-failed"
  rm -f "$d/1/tokens.txt" "$d/1/items.txt" "$d/1/ast.txt" "$d/1/strings.txt" "$d/1/names.txt" "$d/1/sigs.txt" "$d/1/kinds.txt" "$d/1/types.txt" "$d/1/mir.txt" "$d/1/flow.txt" "$d/1/borrow.txt" "$d/1/lir.txt" "$d/1/diags.txt" "$d/1/stats.txt"
  if [ -n "${4:-}" ]; then set -- "$2" "$3" --target "$4"; else set -- "$2" "$3"; fi
  root="$2"
  shift 2
  s1=0
  dumps=tokens,items,ast,strings,names,sigs,kinds,types,mir,flow,borrow,diags,stats,lir
  # 1 in a run for the default target, 0 in one for aarch64-linux
  deftgt=1
  [ "$#" = 0 ] || deftgt=0
  # the root relative to tests/conformance
  rel="${root#"$ROOT/tests/conformance/"}"
  rm -f "$d/golden.exit" "$d/golden.diags" "$d/golden.stats" "$d/golden.eff" "$d/golden.key" "$d/diags.json" "$d/golden.group"
  if [ "$#" -gt 0 ] && [ "$1" = "--target" ]; then
    gkey=$(root_key "$root" "$2")
  else
    gkey=$(root_key "$root" "")
  fi
  root_group "$gkey" > "$d/golden.group"
  "$S1" check "$root" "$@" --dump=$dumps --dump-dir "$d/1" >"$d/stage1.err" 2>&1 || s1=$?
  if [ "$s1" -gt 2 ]; then
    echo "FAIL stage1 exit $s1: $root $* ($(head -c 200 "$d/stage1.err"))"
    exit 0
  fi
  printf '%s %s\n' "$gkey" "$s1" > "$d/golden.exit"
  : > "$d/golden.diags"
  golden_norm < "$d/stage1.err" > "$d/stage1.norm"
  diag_text records < "$d/stage1.norm" > "$d/diags.human"
  if [ -s "$d/diags.human" ]; then
    {
      echo "=== $gkey"
      cat "$d/diags.human"
    } > "$d/golden.diags"
  fi
  diag_text joined < "$d/stage1.norm" | LC_ALL=C sort > "$d/golden.diags.joined"
  diag_text heads < "$d/stage1.norm" > "$d/diags.heads.human"
  : > "$d/diags.heads.json"
  if [ -f "$d/1/diags.txt" ]; then
    golden_norm < "$d/1/diags.txt" | dump_heads | sed -E 's#(<ROOT>/(std|runtime|runtime-wasm|runtime-gpu)/[^ :"]*):[0-9]+:[0-9]+#\1:LL:CC#g' > "$d/diags.heads.json"
  fi
  if ! cmp -s "$d/diags.heads.human" "$d/diags.heads.json"; then
    echo "FAIL stage1 stderr and the diags dump list other diagnostics: $root${*:+ $*} ($(diff "$d/diags.heads.human" "$d/diags.heads.json" | sed -n 2,4p | tr '\n' ' ' | head -c 240))"
    exit 0
  fi
  if [ -s "$d/1/diags.txt" ]; then
    golden_norm < "$d/1/diags.txt" > "$d/diags.json"
  fi
  printf '%s\n' "$gkey" > "$d/golden.key"
  : > "$d/golden.stats"
  if [ -f "$d/1/stats.txt" ]; then
    {
      echo "=== $gkey"
      awk '{ $2 = "X"; print }' "$d/1/stats.txt"
    } > "$d/golden.stats"
  fi
  : > "$d/golden.eff"
  if [ "$deftgt" = 1 ] && [ "$rel" != "$root" ]; then
    fx1=0
    "$S1" effects "$root" >"$d/eff.o1" 2>"$d/eff.e1" || fx1=$?
    golden_norm < "$d/eff.e1" > "$d/eff.e1.norm"
    diag_text other < "$d/eff.e1.norm" > "$d/eff.e1.other"
    diag_text records < "$d/eff.e1.norm" > "$d/eff.human"
    if [ -s "$d/eff.human" ] && ! cmp -s "$d/eff.human" "$d/diags.human"; then
      echo "FAIL effects and check print other diagnostics: $root ($(diff "$d/eff.human" "$d/diags.human" | sed -n 2,4p | tr '\n' ' ' | head -c 240))"
      exit 0
    fi
    {
      echo "=== $gkey exit $fx1"
      golden_norm < "$d/eff.o1" | eff_rows
      diag_text codes < "$d/eff.e1.norm"
      if [ -s "$d/eff.e1.other" ]; then
        echo "-- stderr --"
        cat "$d/eff.e1.other"
      fi
    } > "$d/golden.eff"
  fi
  tw="${STAVE_GATE_TWICE:-64}"
  if [ "$STAVE_GOLDEN" = check ] && [ "$tw" -gt 0 ] && [ $((one_n % tw)) = 0 ] && [ "$root" != "$ROOT/compiler" ]; then
    rm -rf "$d/2"
    s2=0
    "$S1" check "$root" "$@" --dump=$dumps --dump-dir "$d/2" >"$d/stage1.2.err" 2>&1 || s2=$?
    nd=""
    [ "$s2" = "$s1" ] || nd=" exit $s1 then $s2"
    for kind in tokens items ast strings names sigs kinds types mir flow borrow lir diags; do
      if [ -f "$d/1/$kind.txt" ] || [ -f "$d/2/$kind.txt" ]; then
        cmp -s "$d/1/$kind.txt" "$d/2/$kind.txt" 2>/dev/null || nd="$nd $kind"
      fi
    done
    golden_norm < "$d/stage1.2.err" | diag_text records > "$d/diags.human.2"
    cmp -s "$d/diags.human" "$d/diags.human.2" || nd="$nd stderr"
    rm -rf "$d/2" "$d/stage1.2.err" "$d/diags.human.2"
    if [ -n "$nd" ]; then
      echo "DIFF stage1 not deterministic on a second run:$nd: $root${*:+ $*}"
      exit 0
    fi
  fi
  [ "${STAVE_GATE_KEEP:-}" = 1 ] || rm -f "$d/eff.o1" "$d/eff.e1" "$d/eff.e1.norm" "$d/eff.e1.other" "$d/eff.human" "$d/stage1.norm"
  echo "SAME $gkey"
  exit 0
fi

mkdir -p "$OUT"
if [ -z "$S1_BIN" ]; then
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" "$seed" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
fi

GEN="$OUT/gen"
gen() {
  mkdir -p "$GEN/$1/src"
  chmod u+rw "$GEN/$1/stave.toml" 2>/dev/null || true
  printf "$2" > "$GEN/$1/stave.toml"
  printf 'fn main() -> i32 {\n    return 0;\n}\n' > "$GEN/$1/src/main.stv"
}
gen unreadable 'name = "unreadable"\n'
chmod 000 "$GEN/unreadable/stave.toml"
gen invalid_utf8 'name = "invalid_utf8"\n\377\376 = 1\n'
gen invalid_utf8_value 'name = "invalid_utf8_value"\nversion = "\377"\n'
gen utf8_cut 'name = "utf8_cut"\nx = \342\202'
gen bom '\357\273\277name = "bom"\n'
gen crlf 'name = "crlf"\r\nkind = "bin"\r\ncolour = 1\r\nx = 1 y\r\n'
genlib() { # DIR NAME MANIFEST-TAIL SOURCE
  mkdir -p "$1/src"
  printf "name = \"$2\"\nkind = \"lib\"\n$3" > "$1/stave.toml"
  printf "$4" > "$1/src/lib.stv"
}
gen link_dep 'name = "link_dep"\n\n[dependencies]\na = { path = "libs/a" }\nb = { path = "libs/b" }\n'
printf 'import a;\nimport b;\n\nfn main() -> i32 {\n    let x: a.T = b.make();\n    if x.v == 1u32 { return 0; }\n    return 1;\n}\n' > "$GEN/link_dep/src/main.stv"
genlib "$GEN/link_dep/libs/a" a '' 'pub struct T { pub v: u32 }\n\npub fn make() -> T {\n    return T.{ v: 1u32 };\n}\n'
genlib "$GEN/link_dep/libs/b" b '\n[dependencies]\na = { path = "dep_a" }\n' 'import a;\n\npub fn make() -> a.T {\n    return a.make();\n}\n'
ln -sfn ../a "$GEN/link_dep/libs/b/dep_a"
gen link_order 'name = "link_order"\n\n[dependencies]\nxq = { path = "libs/q" }\nxp = { path = "lnk" }\n'
printf 'import xp;\nimport xq;\n\nfn main() -> i32 {\n    return xp.p() + xq.q() - 3;\n}\n' > "$GEN/link_order/src/main.stv"
genlib "$GEN/link_order/libs/p" x '' 'pub fn p() -> i32 {\n    return 1;\n}\n'
genlib "$GEN/link_order/libs/q" x '' 'pub fn q() -> i32 {\n    return 2;\n}\n'
ln -sfn libs/p "$GEN/link_order/lnk"
gen order_comp 'name = "order_comp"\n\n[dependencies]\nxp = { path = "libs/p-q" }\nxq = { path = "libs/p/q" }\n'
printf 'import xp;\nimport xq;\n\nfn main() -> i32 {\n    return xp.p() + xq.q() - 3;\n}\n' > "$GEN/order_comp/src/main.stv"
genlib "$GEN/order_comp/libs/p-q" x '' 'pub fn p() -> i32 {\n    return 1;\n}\n'
genlib "$GEN/order_comp/libs/p/q" x '' 'pub fn q() -> i32 {\n    return 2;\n}\n'
REAL="$OUT/link-root"
mkdir -p "$REAL/src"
printf 'name = "link_root"\n\n[dependencies]\nb = { path = "libs/b" }\n' > "$REAL/stave.toml"
printf 'import b;\n\nfn main() -> i32 {\n    return b.f();\n}\n' > "$REAL/src/main.stv"
genlib "$REAL/libs/b" b '\n[dependencies]\nr = { path = "../../../../link-root" }\n' 'pub fn f() -> i32 {\n    return 0;\n}\n'
ln -sfn "$REAL" "$GEN/link_root"

# The corpus: one line `N ROOT [TARGET]` per run.
LIST="$OUT/roots.txt"
CONF="$ROOT/tests/conformance"
find "$CONF" -path "$CONF/gpu" -prune -o -name stave.toml -print | sed 's|/stave.toml$||' | LC_ALL=C sort > "$OUT/pkgs.txt"
{
  # a package nested in another one is that package's path dependency, not a root
  awk '{ inside = 0; for (i = 1; i <= n; i++) if (index($0, roots[i] "/") == 1) { inside = 1; break }
         if (!inside) { print; roots[++n] = $0 } }' "$OUT/pkgs.txt"
  # `kernel fn` signature checks (E1108) are stave-only.
  find "$CONF" -path "$CONF/gpu" -prune -o -path "$CONF/_selftest/parse_only.stv" -prune -o -path "$CONF/syntax/parse_kernel.stv" -prune -o -name '*.stv' -print | LC_ALL=C sort | awk -v pk="$OUT/pkgs.txt" '
    BEGIN { while ((getline p < pk) > 0) pkgs[++n] = p }
    { inside = 0; for (i = 1; i <= n; i++) if (index($0, pkgs[i] "/") == 1) { inside = 1; break }
      if (!inside) print }'
  for g in "$GEN"/*; do echo "$g"; done
  echo "$ROOT/compiler"
  echo "$ROOT/compiler aarch64-linux"
} | awk '{ print NR, $0 }' > "$LIST"

awk -v c="$CONF" 'NF == 2 && (index($2, c "/simd/") == 1 || index($2, c "/dispatch/") == 1)' "$LIST" > "$OUT/a64-roots.txt"
JSON_ROOTS="types/coherence_neg
suggest/fix_trapping.stv
suggest/promise.stv --suggest=promises
types/neg_ffi_variadic_args.stv
effects/alloc_neg.stv"
printf '%s\n' "$JSON_ROOTS" | awk -v c="$CONF" '{ print NR, c "/" $0 }' > "$OUT/json-roots.txt"
# One pool for every run, the compiler package's first: they take longest by far, and started
# last they would run alone at the end.
{
  awk -v r="$ROOT/compiler" '$2 == r { print "--one", $0 }' "$LIST"
  awk -v r="$ROOT/compiler" '$2 != r { print "--one", $0 }' "$LIST"
  awk '{ print "--a64", $0 }' "$OUT/a64-roots.txt"
  awk '{ print "--json", $0 }' "$OUT/json-roots.txt"
} > "$OUT/jobs.txt"
start=$(date +%s)
xargs -P "${STAVE_JOBS:-$(nproc)}" -L 1 sh "$0" < "$OUT/jobs.txt" > "$OUT/result.txt"
end=$(date +%s)
gfail=0
if grep -v '^SAME' "$OUT/result.txt"; then gfail=1; fi
if [ "$gfail" != 0 ]; then
  echo "stage1-gate: FAILED ($STAVE_GOLDEN mode)" >&2
  exit 1
fi
golden_measure_setup "$OUT/golden-measure.log"
GDIR="$OUT/golden"
rm -rf "$GDIR"
mkdir -p "$GDIR/diags"
: > "$GDIR/exit.txt"
: > "$GDIR/stats.txt"
: > "$GDIR/effects.txt"
: > "$GDIR/a64-diags.txt"
: > "$GDIR/diags-json.txt"
golden_manifest_init "$GDIR/dumps.sha.raw"
golden_manifest_init "$GDIR/diags.sha.raw"
: > "$GDIR/dumps.list"
: > "$GDIR/diags.list"
python3 - "$LIST" "$OUT/w" "$GDIR/dumps.list" "$GDIR/diags.list" <<'PY'
import os
import sys

list_path, w_dir, dumps_out, diags_out = sys.argv[1:5]
kinds = (
    "tokens",
    "items",
    "ast",
    "strings",
    "names",
    "sigs",
    "kinds",
    "types",
    "mir",
    "flow",
    "borrow",
    "lir",
)
dump_lines = []
diag_lines = []
with open(list_path, "r", encoding="latin1") as fh:
    for raw in fh:
        parts = raw.split()
        if not parts:
            continue
        d = os.path.join(w_dir, parts[0])
        key_file = os.path.join(d, "golden.key")
        if not os.path.isfile(key_file):
            continue
        with open(key_file, "r", encoding="latin1") as kf:
            gkey = kf.read().strip()
        dj = os.path.join(d, "diags.json")
        if os.path.isfile(dj):
            diag_lines.append(f"{gkey}:diags\t{dj}\n")
        d1 = os.path.join(d, "1")
        for kind in kinds:
            p = os.path.join(d1, f"{kind}.txt")
            if os.path.isfile(p):
                dump_lines.append(f"{gkey}:{kind}\t{p}\n")
with open(dumps_out, "w", encoding="latin1") as fh:
    fh.write("".join(dump_lines))
with open(diags_out, "w", encoding="latin1") as fh:
    fh.write("".join(diag_lines))
PY
while read -r n nroot; do
  d="$OUT/w/$n"
  [ -f "$d/golden.exit" ] && cat "$d/golden.exit" >> "$GDIR/exit.txt"
  [ -f "$d/golden.stats" ] && cat "$d/golden.stats" >> "$GDIR/stats.txt"
  [ -f "$d/golden.eff" ] && cat "$d/golden.eff" >> "$GDIR/effects.txt"
  grp=$(cat "$d/golden.group")
  if [ ! -f "$GDIR/diags/${grp}.txt" ]; then
    printf '# diags %s\n' "$grp" > "$GDIR/diags/${grp}.txt"
  fi
  [ -s "$d/golden.diags" ] && cat "$d/golden.diags" >> "$GDIR/diags/${grp}.txt"
done < "$LIST"
golden_manifest_add_list "$GDIR/dumps.sha.raw" "$GDIR/dumps.list" || gfail=1
golden_manifest_add_list "$GDIR/diags.sha.raw" "$GDIR/diags.list" || gfail=1
while read -r n nroot; do
  d="$OUT/a64/$n"
  LC_ALL=C comm -13 "$OUT/w/$n/golden.diags.joined" "$d/golden.a64.body" > "$d/only.a64"
  LC_ALL=C comm -23 "$OUT/w/$n/golden.diags.joined" "$d/golden.a64.body" > "$d/only.def"
  a64rc=$(cat "$d/exit")
  defrc=$(cat "$OUT/w/$n/golden.exit")
  defrc="${defrc##* }"
  if [ -s "$d/only.a64" ] || [ -s "$d/only.def" ] || [ "$a64rc" != "$defrc" ]; then
    echo "=== $(root_key "$nroot" aarch64-linux)"
    if [ "$a64rc" != "$defrc" ]; then
      echo "-- exit $a64rc, $defrc for the default target"
    fi
    if [ -s "$d/only.a64" ]; then
      echo "-- only for aarch64-linux"
      tr '\037' '\n' < "$d/only.a64"
    fi
    if [ -s "$d/only.def" ]; then
      echo "-- only for the default target"
      LC_ALL=C awk '{
        h = $0
        sub(/\037.*/, "", h)
        if (match(h, /(error|warning|suggestion)\[E[0-9][0-9][0-9][0-9]\]: /)) {
          h = substr(h, 1, RSTART - 1) substr(h, RSTART + RLENGTH - 8, 5)
        }
        print h
      }' "$d/only.def"
    fi
  fi >> "$GDIR/a64-diags.txt"
done < "$OUT/a64-roots.txt"
while read -r n _; do
  cat "$OUT/json/$n/golden.json" >> "$GDIR/diags-json.txt"
done < "$OUT/json-roots.txt"

golden_text gate exit.txt "$GDIR/exit.txt" || gfail=1
golden_artifact gate stats.txt "$GDIR/stats.txt" || gfail=1
golden_text gate effects.txt "$GDIR/effects.txt" || gfail=1
golden_text gate a64-diags.txt "$GDIR/a64-diags.txt" || gfail=1
golden_text gate diags-json.txt "$GDIR/diags-json.txt" || gfail=1
for gf in $(LC_ALL=C ls "$GDIR/diags"/*.txt 2>/dev/null || true); do
  golden_text gate "diags/$(basename "$gf")" "$gf" || gfail=1
done
golden_manifest_finish gate dumps.sha "$GDIR/dumps.sha.raw" || gfail=1
golden_manifest_finish gate diags.sha "$GDIR/diags.sha.raw" - || gfail=1
if [ "${STAVE_GATE_KEEP:-}" != 1 ]; then
  while read -r n _; do
    rm -f "$OUT/w/$n/diags.json" "$OUT/w/$n/1/mir.txt" "$OUT/w/$n/1/flow.txt" "$OUT/w/$n/1/borrow.txt" "$OUT/w/$n/1/lir.txt"
  done < "$LIST"
fi
for f in "$ROOT"/tests/golden/gate/* "$ROOT"/tests/golden/gate/diags/*; do
  [ -f "$f" ] || continue
  case "${f#"$ROOT/tests/golden/gate/"}" in
    exit.txt | effects.txt | a64-diags.txt | diags-json.txt | dumps.keys) continue ;;
    diags/*) [ ! -f "$GDIR/diags/${f##*/}" ] || continue ;;
  esac
  if [ "$STAVE_GOLDEN" = write ]; then
    rm -f "$f"
  elif [ "$STAVE_GOLDEN" = check ]; then
    echo "stage1-gate: ${f#"$ROOT/"} is not a golden of this gate; STAVE_GOLDEN=write deletes it" >&2
    gfail=1
  fi
done

runs=$(wc -l < "$LIST")
a64runs=$(wc -l < "$OUT/a64-roots.txt")
if [ "$STAVE_GOLDEN" = measure ]; then
  golden_measure_summary "$OUT/golden-measure.log" gate
fi
if [ "$gfail" != 0 ]; then
  echo "stage1-gate: FAILED ($STAVE_GOLDEN mode)" >&2
  exit 1
fi
echo "stage1-gate: golden $STAVE_GOLDEN ok ($runs roots, $a64runs a64 roots, $((end - start)) s)"
exit 0
