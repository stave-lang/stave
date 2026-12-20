#!/bin/sh
# Corpus gate: runs the compiler built from compiler/ once per root of the corpus with
# `check --dump=tokens,items,ast,strings,names,sigs,kinds,types,mir,flow,borrow,diags,stats,lir`
# and holds what it prints to the text goldens of tests/golden/gate/:
# - exit.txt: every root's exit status (a status above 2 fails at once);
# - diags/GROUP.txt: its `diags.txt` ($ROOT written `<ROOT>`), one file per top directory of
#   tests/conformance (`_top`: the files directly in it), `gen`, and `compiler`;
# - effects.txt: `effects ROOT` (stdout, stderr, exit status) of the roots below
#   tests/conformance, in the runs for the default target;
# - a64-diags.txt: the S1_CODES diagnostics of the roots below tests/conformance/simd and
#   dispatch for aarch64-linux (`check --target aarch64-linux --diagnostics json`, no dumps),
#   sorted;
# - dumps.keys: the root and kind of every dump written.
# The dump hashes (dumps.sha) and the phase lines of `stats.txt` (`ms` masked: stats.txt) go to
# the manifest dir (golden-lib.sh); the report shows how they differ from main's, nothing fails
# on them. As the dumps have no golden to differ from, in check mode every STAVE_GATE_TWICE-th
# root (never the compiler package) runs a second time and must give the same exit status,
# dumps, and diagnostics.
#
# Roots: every package directory (a `stave.toml`, not descending into it) and every other `.stv`
# file below tests/conformance but gpu/ (fixtures and negative lexical cases included), the
# compiler package, and the compiler package for aarch64-linux. Manifests the tree cannot hold
# are written below target/stage1-gate/gen and are roots too: one without read permission
# (E1002 `unreadable`; read as the owner), and ones with invalid UTF-8, a byte-order mark, and
# CRLF line ends in the text of an E1002 `syntax` row. So are the package layouts with symlinks
# (the tree holds none): a dependency reached directly and through a link (one package), two
# packages of one name ranked by the real directory a link names, and a root reached through a
# link with a dependency on its real directory (the root package itself). Paths are absolute.
#   tools/ci-step/run.sh stage1-gate
# Env:
#   STAVE_GOLDEN=write|check|measure (default: check): write rewrites tests/golden/gate/.
#   STAVE_STAGE1_BIN=PATH: a pre-built compiler binary (else the seed builds compiler/).
#   STAVE_GATE_TWICE=N (default 16): the determinism sample above; 0: none.
#   STAVE_GATE_KEEP=1: keeps every dump (else `mir`, `flow`, `borrow`, and `lir` go once hashed).
#   STAVE_JOBS=N (default: nproc): runs at once.
# Internal: stage1-gate.sh --one N ROOT [TARGET] and --a64 N ROOT check one root (run in parallel
# by xargs).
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
case "${STAVE_GATE_TWICE:-16}" in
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
# The codes of the lines a64-diags.txt holds.
S1_CODES='E0001|E0002|E0003|E0004|E0006|E0011|E0012|E0013|E0014|E0015|E0016|E0017|E0018|E0019|E0021|E0022|E0023|E0024|E0025|E0026|E0027|E0028|E0029|E0030|E0101|E0102|E0103|E0104|E0105|E0106|E0107|E0108|E0201|E0202|E0203|E0204|E0205|E0206|E0207|E0209|E0210|E0211|E0212|E0213|E0214|E0215|E0216|E0217|E0218|E0219|E0220|E0300|E0301|E0302|E0410|E0412|E0413|E0414|E0415|E0416|E0417|E0418|E0419|E0420|E0421|E0422|E0423|E0501|E0502|E0503|E0504|E0505|E0510|E0512|E0513|E0514|E0515|E0520|E0521|E0601|E0602|E0603|E0604|E0605|E0606|E0607|E0608|E0609|E0700|E0701|E0703|E0704|E0705|E0706|E0707|E0708|E0709|E0718|E0801|E0802|E0803|E0804|E0805|E0806|E0807|E0808|E0809|E0810|E0811|E0812|E0813|E0901|E0903|E0905|E0906|E0907|E0908|E0909|E0910|E1002|E1003|E1004|E1203|E1401|E1403|E1404|E1405|E1406|E1407|E1408|E1410'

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

# norm_root: replaces literal $ROOT prefixes on stdin with <ROOT>.
norm_root() {
  LC_ALL=C awk '
    BEGIN { r = ENVIRON["ROOT"]; n = length(r) }
    {
      if (n > 0) {
        out = ""
        s = $0
        while ((p = index(s, r)) > 0) {
          out = out substr(s, 1, p - 1) "<ROOT>"
          s = substr(s, p + n)
        }
        print out s
      } else {
        print
      }
    }'
}

# Internal: stage1-gate.sh --a64 N ROOT writes the S1_CODES lines of one root on aarch64-linux
# for a64-diags.txt.
if [ "${1:-}" = "--a64" ]; then
  d="$OUT/a64/$2"
  mkdir -p "$d"
  root="$3"
  gkey=$(root_key "$root" "aarch64-linux")
  "$S1" check "$root" --target aarch64-linux --diagnostics json > "$d/1.txt" 2>&1 || true
  pat="^\{\"kind\":\"diagnostic\",\"code\":\"($S1_CODES)\""
  { grep -E "$pat" "$d/1.txt" || true; } | norm_root | LC_ALL=C sort > "$d/golden.a64.body"
  {
    echo "=== $gkey"
    cat "$d/golden.a64.body"
  } > "$d/golden.a64"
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
  rm -f "$d/golden.exit" "$d/golden.diags" "$d/golden.stats" "$d/golden.eff" "$d/golden.dumps.sha" "$d/golden.group"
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
  if [ -s "$d/1/diags.txt" ]; then
    {
      echo "=== $gkey"
      norm_root < "$d/1/diags.txt"
    } > "$d/golden.diags"
  fi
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
    {
      echo "=== $gkey exit $fx1"
      norm_root < "$d/eff.o1"
      if [ -s "$d/eff.e1" ]; then
        echo "-- stderr --"
        norm_root < "$d/eff.e1"
      fi
    } > "$d/golden.eff"
  fi
  golden_manifest_init "$d/golden.dumps.sha"
  for kind in tokens items ast strings names sigs kinds types mir flow borrow lir; do
    if [ -f "$d/1/${kind}.txt" ]; then
      golden_manifest_add "$d/golden.dumps.sha" "${gkey}:${kind}" "$d/1/${kind}.txt"
    fi
  done
  # A failed split only costs the report its items: stderr says why, the merge warns.
  golden_manifest_items "$d/golden.dumps.sha" || : > "$d/golden.items-failed"
  # The dumps have no golden to differ from, so in check mode every STAVE_GATE_TWICE-th root
  # (default 16, 0: none; never the stage1 package) is checked a second time: the same exit,
  # dumps, and diagnostics, or a DIFF line.
  tw="${STAVE_GATE_TWICE:-16}"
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
    rm -rf "$d/2" "$d/stage1.2.err"
    if [ -n "$nd" ]; then
      echo "DIFF stage1 not deterministic on a second run:$nd: $root${*:+ $*}"
      exit 0
    fi
  fi
  [ "${STAVE_GATE_KEEP:-}" = 1 ] || rm -f "$d/eff.o1" "$d/eff.e1" "$d/1/mir.txt" "$d/1/flow.txt" "$d/1/borrow.txt" "$d/1/lir.txt"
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
# One pool for every run, the compiler package's first: they take longest by far, and started
# last they would run alone at the end.
{
  awk -v r="$ROOT/compiler" '$2 == r { print "--one", $0 }' "$LIST"
  awk -v r="$ROOT/compiler" '$2 != r { print "--one", $0 }' "$LIST"
  awk '{ print "--a64", $0 }' "$OUT/a64-roots.txt"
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
golden_manifest_init "$GDIR/dumps.sha.raw"
while read -r n nroot; do
  d="$OUT/w/$n"
  [ -f "$d/golden.exit" ] && cat "$d/golden.exit" >> "$GDIR/exit.txt"
  [ -f "$d/golden.stats" ] && cat "$d/golden.stats" >> "$GDIR/stats.txt"
  [ -f "$d/golden.eff" ] && cat "$d/golden.eff" >> "$GDIR/effects.txt"
  [ -f "$d/golden.dumps.sha" ] && cat "$d/golden.dumps.sha" >> "$GDIR/dumps.sha.raw"
  [ -f "$d/golden.dumps.sha.items" ] && cat "$d/golden.dumps.sha.items" >> "$GDIR/dumps.sha.raw.items"
  if [ -f "$d/golden.items-failed" ]; then
    golden_warn "stage1-gate: no items for the dumps of $nroot: the split failed"
  fi
  grp=$(cat "$d/golden.group")
  if [ ! -f "$GDIR/diags/${grp}.txt" ]; then
    printf '# diags %s\n' "$grp" > "$GDIR/diags/${grp}.txt"
  fi
  [ -s "$d/golden.diags" ] && cat "$d/golden.diags" >> "$GDIR/diags/${grp}.txt"
done < "$LIST"
while read -r n _; do
  d="$OUT/a64/$n"
  [ -f "$d/golden.a64" ] && cat "$d/golden.a64" >> "$GDIR/a64-diags.txt"
done < "$OUT/a64-roots.txt"

golden_text gate exit.txt "$GDIR/exit.txt" || gfail=1
golden_artifact gate stats.txt "$GDIR/stats.txt" || gfail=1
golden_text gate effects.txt "$GDIR/effects.txt" || gfail=1
golden_text gate a64-diags.txt "$GDIR/a64-diags.txt" || gfail=1
for gf in $(LC_ALL=C ls "$GDIR/diags"/*.txt 2>/dev/null || true); do
  golden_text gate "diags/$(basename "$gf")" "$gf" || gfail=1
done
golden_manifest_finish gate dumps.sha "$GDIR/dumps.sha.raw" || gfail=1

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
