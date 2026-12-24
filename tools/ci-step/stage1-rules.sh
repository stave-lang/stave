#!/bin/sh
# The house rules of stage1 source (every `.stv` file below stage1/), checked by search:
#   - no parameter `from` clause (a result's `-> R from x` is allowed);
#   - no stored borrow: no `Vec` of references (ids and spans instead);
#   - no recursion: zero `rec fn` in compiler sources (explicit stacks instead);
#   - lowering and the instance facts (`src/lw*.stv`, `mono.stv`, `inst.stv`, `dump_lir.stv`)
#     never name the signatures' type table (`cx.tab`): lowering owns the table while it runs,
#     and the signatures hold an empty one;
#   - the signatures of lowering that several files rely on only grow: every line of
#     tools/ci-step/lw-signatures.txt is still in the sources (tools/ci-step/lw-signatures.sh
#     prints them from the sources; a changed or removed one is an edit of that list).
# Comments and the contents of string and char literals are cut before the search; Stave has no
# block comments and no literal spans lines.
#   tools/ci-step/run.sh stage1-rules
set -eu
cd "$(dirname "$0")/../.."
OUT="target/stage1-rules"
mkdir -p "$OUT"

cat > "$OUT/cut.sed" <<'EOF'
s/"([^"\\]|\\.)*"|'([^'\\]|\\.)[^']*'/""/g
s|//.*||
EOF
# FILE:LINE:CODE of every source line
grep -rn --include='*.stv' '' compiler | LC_ALL=C sort -t: -k1,1 -k2,2n |
  LC_ALL=C sed -E -f "$OUT/cut.sed" > "$OUT/code.txt"
[ -s "$OUT/code.txt" ] || { echo "stage1-rules: no compiler source found" >&2; exit 1; }

fail=0
# rule WHAT PATTERN: no line of code matches PATTERN.
rule() {
  if grep -E -- "$2" "$OUT/code.txt" > "$OUT/hits.txt"; then
    echo "stage1-rules: $1:"
    cat "$OUT/hits.txt"
    fail=1
  fi
}
name='[A-Za-z_][A-Za-z0-9_]*'
origin="(copy +)?$name"
# a `from` clause that `,` or `)` follows is a parameter's: a result's is followed by the body, a
# clause of the fn, or `;`
rule 'parameter `from` clause' "(^|[^A-Za-z0-9_])from +$origin( *\+ *$origin)* *[,)]"
rule 'a lock of `std.sync` (one lock call makes each check of the compiler walk every call for lock ranks)' '^compiler/[^:]*:[0-9]+: *(pub +)?import +std\.sync([^A-Za-z0-9_]|$)'
rule 'stored borrow (a `Vec` of references)' '(^|[^A-Za-z0-9_])Vec(::)?<[^>;{]*&'
rule "the signatures' type table named by lowering" '^compiler/src/(lw(_[a-z_]+)?|mono|inst|dump_lir)\.stv:[0-9]+:.*(^|[^A-Za-z0-9_])cx\.tab([^A-Za-z0-9_]|$)'
rule 'witness.stv must stay data-only (0 fn definitions)' '^compiler/ir/src/witness\.stv:[0-9]+:.*(^|[^A-Za-z0-9_])fn([^A-Za-z0-9_]|$)'
rule 'witness checker and remover must stay isolated from passes/prover/arith/cfg' '^compiler/ir/src/(wcheck|wremove)\.stv:[0-9]+:.*((^|[^A-Za-z0-9_])(bfacts|bsummary|baudit|bprove|bfindings|traps|verify|arith|vtypes|canon|cfg)([^A-Za-z0-9_]|$)|\.width *\()'

if grep -E '^compiler/ir/src/(wcheck|wremove)\.stv:[0-9]+: *(pub +)?import +' "$OUT/code.txt" |
  grep -Ev '^compiler/ir/src/(wcheck|wremove)\.stv:[0-9]+: *(pub +)?import +(model|types|known|witness|generated\.ir_text_terminals|prims\.(col|ragged)|std\.[A-Za-z0-9_]+)( +as +[A-Za-z0-9_]+)?; *$' > "$OUT/hits.txt"; then
  echo "stage1-rules: wcheck.stv / wremove.stv import outside allowed core IR data modules:"
  cat "$OUT/hits.txt"
  fail=1
fi

# No `rec fn` may remain in compiler sources (all tree/container walks use explicit stacks).
: > "$OUT/rec.want"
{ grep -E '(^|[^A-Za-z0-9_])rec +fn([^A-Za-z0-9_]|$)' "$OUT/code.txt" || true; } |
  cut -d: -f1 | uniq -c | awk '{ print $2, $1 }' > "$OUT/rec.got"
if ! cmp -s "$OUT/rec.want" "$OUT/rec.got"; then
  echo "stage1-rules: \`rec fn\` counts differ from the list in $0 (< listed, > found):"
  diff "$OUT/rec.want" "$OUT/rec.got" || true
  fail=1
fi

sh tools/ci-step/lw-signatures.sh > "$OUT/lw-signatures.now"
grep -v '^#' tools/ci-step/lw-signatures.txt | LC_ALL=C sort | LC_ALL=C comm -23 - "$OUT/lw-signatures.now" > "$OUT/lw-signatures.gone"
if [ -s "$OUT/lw-signatures.gone" ]; then
  echo "stage1-rules: signatures of lowering listed in tools/ci-step/lw-signatures.txt are gone from the sources (a signature other files rely on does not change; one that must is removed from the list in the same change):"
  cat "$OUT/lw-signatures.gone"
  fail=1
fi

if [ "$fail" != 0 ]; then
  echo "stage1-rules: FAILED" >&2
  exit 1
fi
echo "stage1-rules: ok ($(wc -l < "$OUT/code.txt") lines of stage1 source)"
