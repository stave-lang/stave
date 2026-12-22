#!/bin/sh
# Env:
#   STAVE_GOLDEN=write|check|measure  check (default) compares against tests/golden/explain/;
#     write rewrites it.
#   STAVE_STAGE1_BIN=PATH             pre-built compiler binary (skips the build).
#   tools/ci-step/run.sh stage1-explain-gate
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
STAVE_GOLDEN="${STAVE_GOLDEN:-check}"
if [ "$STAVE_GOLDEN" = off ]; then
  echo "stage1-explain-gate: STAVE_GOLDEN=off is not a mode (check, write, or measure)" >&2
  exit 2
fi
. "$ROOT/tools/ci-step/golden-lib.sh"
OUT="$ROOT/target/stage1-explain-gate"
S1="$OUT/stage1"
export STAVE_STD_DIR="$ROOT"

mkdir -p "$OUT"
if [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  case "$STAVE_STAGE1_BIN" in /*) S1="$STAVE_STAGE1_BIN" ;; *) S1="$CALLER/$STAVE_STAGE1_BIN" ;; esac
  if [ ! -x "$S1" ]; then
    echo "stage1-explain-gate: STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN" >&2
    exit 2
  fi
else
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
fi
rm -f "$OUT"/c.* "$OUT"/cases.*
rm -rf "$OUT/seen" "$OUT/form" "$OUT/all"
mkdir -p "$OUT/seen" "$OUT/form" "$OUT/all"
: >"$OUT/cases.rc"
: >"$OUT/cases.out"
: >"$OUT/cases.err"
SAMPLE="E0001 E0002 E0003 E0004 E0005 E0006 E0014 E0016 E0017 E0020 E0026 E0101 E0201 E0208 E0211 E0216 E1001 E1508"

# The shape of a `--json` entry: the contract's keys, in order.
cat >"$OUT/json-shape.py" <<'PY'
import json, sys

path, code = sys.argv[1], sys.argv[2]
o = json.load(open(path))
assert o["code"] == code
if o["retired"]:
    assert list(o) == ["code", "retired", "rule"]
    sys.exit(0)
assert list(o) == ["code", "retired", "rule", "severity", "area", "located", "holes", "shapes"]
assert o["severity"] in ("error", "warning", "suggestion")
for h in o["holes"]:
    assert list(h) == ["name", "kind", "choices"]
    assert (h["kind"] == "text-literal") == bool(h["choices"])
assert o["shapes"] and o["shapes"][0]["case"] == ""
for s in o["shapes"]:
    keys = list(s)
    assert keys[:3] == ["case", "message", "labels"]
    assert keys[3:] in ([], ["fix"], ["help"], ["fix", "help"])
    for l in s["labels"]:
        assert list(l) == ["at", "text"]
    if "fix" in s:
        f = s["fix"]
        assert list(f) in (["description", "applicability", "edits"], ["description", "applicability", "preserves", "edits"])
        assert f["applicability"] in ("exact", "maybe", "placeholder")
        assert f.get("preserves", "all") in ("all", "non-trapping", "none")
        assert o["severity"] != "suggestion" or ("preserves" in f and f["edits"])
        for e in f["edits"]:
            assert list(e) == ["at", "replacement"]
    assert s.get("help", "x") != ""
PY

fmt_args() {
  _fa=""
  for _a in "$@"; do
    _fa="${_fa:+$_fa }[$_a]"
  done
  printf '%s' "$_fa"
}

n=0
bad=0
keep=1
chk() {
  n=$((n + 1))
  rc1=0
  timeout 60 "$S1" explain "$@" >"$OUT/c.1.out" 2>"$OUT/c.1.err" || rc1=$?
  _desc=$(fmt_args "$@")
  printf 'rc=%s | explain%s\n' "$rc1" "${_desc:+ $_desc}" >>"$OUT/cases.rc"
  for _x in out err; do
    [ -s "$OUT/c.1.$_x" ] || continue
    _seen="$OUT/seen/$_x.$(golden_sha256 "$OUT/c.1.$_x")"
    if [ "$keep" = 1 ]; then
      printf '=== explain%s ===\n' "${_desc:+ $_desc}" >>"$OUT/cases.$_x"
      if [ -f "$_seen" ]; then
        printf '= %s\n' "$(cat "$_seen")" >>"$OUT/cases.$_x"
      else
        golden_norm <"$OUT/c.1.$_x" >>"$OUT/cases.$_x"
      fi
      printf '\n' >>"$OUT/cases.$_x"
    fi
    [ -f "$_seen" ] || printf 'explain%s\n' "${_desc:+ $_desc}" >"$_seen"
  done
}

forms() {
  LC_ALL=C awk '
    /^E[0-9][0-9][0-9][0-9]: retired$/ { print "retired"; next }
    /^E[0-9][0-9][0-9][0-9]: / { t = $0; sub(/^E[0-9]+: /, "", t); sub(/ \(.*/, "", t); print "severity " t; next }
    /^rule: / { print "rule"; next }
    /^location: / { t = $0; sub(/^location: /, "", t); print "location " t; next }
    /^hole </ { t = $0; sub(/^hole <[^>]*>: /, "", t); sub(/,.*/, "", t); print "hole " t; next }
    /^base shape$/ { print "base shape"; next }
    /^case / { print "case"; next }
    /^  message: / { print "message"; next }
    /^  label at primary: / { print "label at primary"; next }
    /^  label at / { print "label at another span"; next }
    /^  fix \(/ { t = $0; sub(/^  fix \(/, "", t); sub(/\): .*/, "", t); print "fix (" t ")"; next }
    /^  edit at / { print "edit"; next }
    /^  help: / { print "help"; next }
    /^$/ { next }
    { t = $0; sub(/[ :].*/, "", t); print "a line starting `" t "`" }
  ' "$OUT/c.1.out" | LC_ALL=C sort -u >"$OUT/form/$1"
}

broken() {
  bad=$((bad + 1))
  echo "BROKEN $*"
}

# After chk on a registry code: exit 0, empty stderr, and the form's shape.
registered() {
  _form=$2
  if [ "$rc1" != 0 ] || [ -s "$OUT/c.1.err" ]; then
    broken "explain $1 $_form: exit $rc1, stderr $(head -c 120 "$OUT/c.1.err")"
  elif [ "$_form" = --json ]; then
    if [ "$(wc -l <"$OUT/c.1.out")" -ne 1 ] || ! python3 -I "$OUT/json-shape.py" "$OUT/c.1.out" "$1" 2>"$OUT/c.1.py"; then
      broken "explain $1 --json: not one JSON line of the contract's shape $(tail -1 "$OUT/c.1.py" 2>/dev/null)"
    fi
  elif ! head -1 "$OUT/c.1.out" | grep -q "^$1: "; then
    broken "explain $1: the first line does not start \`$1: \`"
  fi
}

# After chk on a code the registry does not hold: exit 2, nothing on stdout.
unregistered() {
  if [ "$rc1" != 2 ] || [ -s "$OUT/c.1.out" ]; then
    broken "explain $1 $2: exit $rc1 (want 2), stdout $(wc -c <"$OUT/c.1.out") bytes (want 0)"
  fi
}

codes=$(grep -o '^code = "E[0-9][0-9][0-9][0-9]"' contracts/diagnostics.toml | cut -d'"' -f2)
[ -n "$codes" ] || { echo "FAIL no registry codes found"; exit 1; }
ncodes=0
for c in $codes; do
  ncodes=$((ncodes + 1))
  case " $SAMPLE " in *" $c "*) keep=1 ;; *) keep=0 ;; esac
  chk "$c"
  registered "$c" text
  forms "$c"
  cp "$OUT/c.1.out" "$OUT/all/$c.txt"
  chk "$c" --json
  registered "$c" --json
  cp "$OUT/c.1.out" "$OUT/all/$c.json"
done
if ! python3 -I "$ROOT/tools/ci-step/guards/explain_registry.py" contracts/diagnostics.toml "$OUT/all" >"$OUT/registry.txt" 2>&1; then
  cat "$OUT/registry.txt"
  bad=$((bad + 1))
fi
keep=1
for c in $SAMPLE; do
  [ -f "$OUT/form/$c" ] || broken "SAMPLE code $c is not in contracts/diagnostics.toml"
done
for c in $SAMPLE; do
  [ -f "$OUT/form/$c" ] && cat "$OUT/form/$c"
done | LC_ALL=C sort -u >"$OUT/form.sample"
for c in $codes; do
  LC_ALL=C comm -23 "$OUT/form/$c" "$OUT/form.sample" | sed "s/^/$c /"
done | LC_ALL=C awk '{ c = $1; sub(/^[^ ]* /, "") } !($0 in seen) { seen[$0] = 1; print "BROKEN explain " c ": no SAMPLE code shows the form `" $0 "`; add " c " to SAMPLE" }' >"$OUT/form.missing"
if [ -s "$OUT/form.missing" ]; then
  cat "$OUT/form.missing"
  bad=$((bad + $(wc -l <"$OUT/form.missing")))
fi
want=$(sed -n 's/^pub const DIAG_NUMBER: \[u16; \([0-9]*\)\].*/\1/p' compiler/src/generated/diag_templates.stv)
if [ "$ncodes" != "$want" ]; then
  echo "FAIL contracts/diagnostics.toml lists $ncodes codes, the generated registry holds ${want:-none}"
  exit 1
fi
# not in the registry
for c in E0000 E0200 E9999 E1999; do
  if grep -q "^code = \"$c\"" contracts/diagnostics.toml; then
    echo "FAIL $c is registered: pick another code for the unregistered cases"
    exit 1
  fi
  chk "$c"
  unregistered "$c" text
  chk "$c" --json
  unregistered "$c" --json
done
# the command line
chk
chk --json
chk --compiler gpu
chk E201
chk E02011
chk e0201
chk x0201
chk EABCD
chk 0201
chk E+201
chk ' E0201'
chk 'E0201 '
chk E０００１
chk ''
chk E0201 ''
chk - E0201
chk E0201 -
chk E0201 E0202
chk E0201 E0202 E0203
chk E0201 E0202 --bogus
chk --bogus E0201 E0202
chk E0201 --json
chk --json E0201
chk E0201 --json --json
chk E0201 --json=1
chk E0201 --json=
chk E0201 --compiler gpu
chk E0201 --compiler cpu --json
chk --compiler=auto E0201
chk E0201 --compiler
chk E0201 --compiler=
chk E0201 --compiler ''
chk E0201 --compiler x
chk E0201 --compiler=x
chk E0201 --compiler=cpu --compiler gpu
chk E0201 --compiler gpu --compiler=gpu
chk --compiler --json E0201
chk --compiler E0201
chk E0201 --check
chk E0201 --release
chk E0201 --target x86_64-linux
chk E0201 --target
chk E0201 -o
chk E0201 -o out
chk E0201 --dry-run
chk E0201 --all
chk E0201 --min-size=3
chk E0201 --interp
chk E0201 --help=1
chk E0201 -x
chk E0201 -x=1
chk E0201 --bogus
chk E0201 --=1
chk E0201 --bogus=1
chk E0201 -V
chk E0201 --version
chk E0201 --
chk -- E0201
chk E0201 -- E0202
chk E0201 -h
chk E0201 --help
chk -h
chk --help
chk --help E0201
chk -h --bogus
chk --bogus -h
chk E0201 E0202 -h
chk E201 -h
chk --json --json -h

# An argument that is not UTF-8 (no golden: the golden files are text).
_bad_arg=$(printf '\377')
_rc=0
timeout 60 "$S1" explain "$_bad_arg" >"$OUT/c.1.out" 2>"$OUT/c.1.err" || _rc=$?
printf 'stave: argument 2 is not valid UTF-8\nrun `stave --help` for usage\n' >"$OUT/c.1.want"
if [ "$_rc" != 2 ] || [ -s "$OUT/c.1.out" ] || ! cmp -s "$OUT/c.1.err" "$OUT/c.1.want"; then
  broken "explain with a non-UTF-8 argument: exit $_rc (want 2), or output differs"
fi
_rc=0
timeout 60 "$S1" explain E0201 "$_bad_arg" >"$OUT/c.1.out" 2>"$OUT/c.1.err" || _rc=$?
printf 'stave: argument 3 is not valid UTF-8\nrun `stave --help` for usage\n' >"$OUT/c.1.want"
if [ "$_rc" != 2 ] || [ -s "$OUT/c.1.out" ] || ! cmp -s "$OUT/c.1.err" "$OUT/c.1.want"; then
  broken "explain E0201 with a non-UTF-8 argument: exit $_rc (want 2), or output differs"
fi

for x in rc out err; do
  golden_text explain "cases.$x" "$OUT/cases.$x" || bad=$((bad + 1))
done
for f in "$ROOT"/tests/golden/explain/*; do
  [ -e "$f" ] || continue
  case "${f##*/}" in
    cases.rc | cases.out | cases.err) ;;
    *)
      if [ "$STAVE_GOLDEN" = write ]; then
        rm -f "$f"
      elif [ "$STAVE_GOLDEN" = check ]; then
        echo "stage1-explain-gate: tests/golden/explain/${f##*/} is not a golden of this gate; STAVE_GOLDEN=write deletes it" >&2
        bad=$((bad + 1))
      fi
      ;;
  esac
done

echo "stage1-explain-gate: $n command lines ($ncodes codes in two forms), $bad differ"
[ "$bad" -eq 0 ]
