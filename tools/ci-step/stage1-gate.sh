#!/bin/sh
# stage1 `tokens`, `items`, `ast`, `strings`, `names`, `sigs`, `kinds`, `types`, `mir`, `flow`, `borrow`,
# `lir`, and `diags` equivalence gate (contracts/stage-gates.md): builds stage0 (the debug build
# `test` leaves, or STAVE_GATE_PROFILE=release), builds stage1 with it, then runs both once per
# root of the corpus with
# `build --dump=tokens,items,ast,strings,names,sigs,kinds,types,mir,flow,borrow,diags,lir` and
# `tokens.txt`, `items.txt`, `ast.txt`, `strings.txt`, `names.txt`, `sigs.txt`, and `kinds.txt`
# of the two byte for byte, `types.txt` by key, `mir.txt`, `flow.txt`, and `borrow.txt`
# (comparing non-`error`/non-`?` bodies), `lir.txt` byte for byte (below), and stage1's `diags.txt`
# with stage0's
# restricted to the codes of the stages stage1 has (S1_CODES: read, lex, item cut, parse, modules,
# decls, resolve, manifests, signatures, impl checks, types that hold themselves by value (E0423),
# and the body checker's E0201 E0202 E0203 E0204 E0206 E0207 E0210 E0214 E0412 E0413 E0418 E0707,
# its `for` source rules E0219 E0601, its pattern checks E0300 E0301 E0302, its SIMD rules
# E0602-E0605 E0607 E0608, generic vector spellings E0609 (signatures and bodies), its nesting
# limit E0005 `expr` (`type` in part: S1_E0005T), borrow checking's E0501-E0505 E0510 E0512 E0513,
# missing `main` E0108, effects and contracts E0211-E0213 E0215-E0218 E1401 E1403, lowering gates
# E0700 E0701, features a callee needs E0704, explicit `drop` E0909, fns no fn value may name E0807, and lock ranks E1405 E1406,
# `spawn` placement E0801 E0808, `static mut` packages E0809, `Sync` statics E0417, shift amounts
# out of range E0205 (the body checker's and the const evaluator's; a shift by a const or static
# whose value stage1 lacks is refused), and the derived-trait bounds of steps E1407 E1410, the
# row rule of `std.soa` at steps and written types E0910, and the other bounds of steps, written
# types, and alias applications, a member a generic param's bounds do not provide, a trait call
# whose `Self` does not implement the trait, and an f-string hole of a param without `Display`
# E0901, and a method two traits or two instances of one trait supply E0908 (a step, a pattern
# step, a `for` source's `next`))
# and the shapes of other
# codes it has (S1_SHAPES). Every dump covers the whole program, so each root also compares std,
# runtime, and the arch package.
#
#
# Stage0 raises some of those codes in other stages too (a trait expected: E0101; a field
# given twice in a struct literal: E0105; a private field or column: E0106). The shapes with a
# message of their own (LATER) are cut from stage0's lines; a private field or method reached by a
# value has E0106's plain message, so the E0106 lines of stage1 need only be among stage0's. The
# member lookups' E0208 stage1 reports where it decides it (a field, element, method, or
# type-relative step; a struct literal's field name; a pattern's field or path step; a field
# step of an f-string hole), not elsewhere (a struct literal's missing field, an f-string hole's
# `Display`, a step whose lookup it does not decide): of stage0's E0208 lines (but the pattern
# shape of S1_SHAPES), those stage1 also has are kept, in stage0's order and count, and compared
# with stage1's lines like the rest. A line stage1 drops is not seen there, so they are counted:
# a ratchet, moved only toward completion: at least MEMBER_MATCH_MIN of stage0's member lines,
# over the corpus, are stage1's too.
#
# Every root's `sigs.txt` and `kinds.txt` must be stage0's.
#
# `types.txt`: T is the rank among the types the dump names, as in `sigs`. A root of which stage1
# prints no `?` line must be byte-equal to stage0's. For the others, one `?` more or less renumbers
# the rest, so both files are rewritten by key: each `I N t<T>` line becomes `I N c<C>`, C one id per
# key text whose components are themselves replaced by their C (shared by the two files), and the
# lines are compared one by one. stage1 prints `?` as T for an expression node it does not type
# yet; that line is counted, every other difference fails. Two ratchets, each moved only toward
# completion: at least TYPES_EXACT_MIN roots have a `types.txt` byte-equal to stage0's, and at
# most TYPES_UNKNOWN_PPM of every million `types` lines of the corpus are `?` lines (rounded up).
# The ceiling is a share, not a count: every root carries std and runtime, so a count would move
# with each root added. With no `?` line left, the key rewrite and the count go: every
# `types.txt` must be stage0's bytes, as for the other dumps.
#
# `mir.txt`: sections keyed by the header's `d<D>[.<k>]`. A section whose stage0 header is `error`
# (a type error: stage1 may lack the code, and such a program never builds) is not compared,
# nor are its nested sections or stage1's sections for it. Of every other stage0 section, stage1
# has the section with the same `body d<D>[.<k>] I N`, and:
# - stage1 STATE `?` (a top body it does not build yet: the header alone, no nested sections; a
#   nested section is never `?`): the section and its nested sections are counted, not compared;
# - stage0 `internal`: stage1's is `internal` too, the reason not compared (each compiler words
#   its own bug);
# - else the header and every line are stage0's, except that a `drop` line of stage1 may end in
#   RUNS `?` (the init dataflow's answer not taken yet; nothing after it): it matches stage0's
#   line whose words before RUNS are its own, whatever RUNS and its suffix (` due`, ` undue`,
#   ` holder ..`) are, and is counted.
# stage1 `error` where stage0 is not, a section only one side has, or two with one key fail.
# Three ratchets, each moved only toward completion: at least MIR_EXACT_MIN roots have a
# `mir.txt` byte-equal to stage0's; at most MIR_UNKNOWN_PPM of every million compared stage0
# sections (those not `error`) are `?` in stage1; at most MIR_RUNS_UNKNOWN_PPM of every million
# `drop` lines of the sections compared line by line end in RUNS `?` (each rounded up, a share as
# for `types`). With no `?` left, the keyed compare and the counts go: every `mir.txt` must be
# stage0's bytes. Cost: `cmp` first; while stage1 has no line but `?`, `unsupported`, `internal`,
# and `error` headers, only stage0's header lines are read (`grep`); stage0's file is streamed,
# stage1's held. A root's `mir.txt` files are removed once it passes (about 4.8 times the bytes of
# `types.txt` in stage0), unless STAVE_GATE_KEEP=1.
#
# `lir.txt` (debug; every run: x86_64-linux, and aarch64-linux for the stage1 package): compared
# where stage0 wrote one that is not empty (a program without error diagnostics that it lowers);
# stage1 must then have written one too, and it must be stage0's bytes. A record stage1's
# lowering did not make is marked ` ?` in its text (contracts/stage-gates.md `lir`): such a text
# is not stage0's and fails; the `?` records of every run are counted by reason into
# target/stage1-gate/lir-reasons.txt, which must be empty. The counts per run (stage0's fns, and
# those of byte-equal texts) must agree, and at least LIR_EQUAL_MIN fns are compared (a floor
# that only rises: a root that drops out of the compare takes its fns out of the count). The
# runs for aarch64-linux are counted apart, with their floor LIR_A64_EQUAL_MIN. A root's
# `lir.txt` files are removed once it passes, unless STAVE_GATE_KEEP=1.
#
# A program stage0's lowering refuses (a valid program it does not lower: it exits with its
# refusal status, 2 or above, without writing `lir.txt`) is compared too: stage1 must refuse it,
# with the same exit status and no `lir.txt`; a stage1 that refuses a program stage0 lowers fails
# by its exit status.
#
# The recursion check's codes (S1_SOME: E1402 E1409 E1411) stage1 reports only where its call
# graph over source items decides them (stage1 `recursion`): each such line of stage1 must be one
# of stage0's lines, and stage1's lines keep stage0's order and count among the lines compared
# (those lines of stage0 stage1 has are kept, as the plain E0208 lines); stage0's lines it lacks
# are counted. A ratchet, moved only toward
# completion: at least REC_MATCH_MIN of stage0's lines of those codes, over the corpus, are
# stage1's too. When stage1 decides every one, they move to S1_CODES. Where stage1's recursion
# check finds that stage0 may report E1402 / E1409 it does not word (a call cycle that needs a
# marker, surely reported or not decided), it refuses the program (exit 2, its `recursion` refusal
# line) after the diagnostics it printed: allowed only where stage0 exits 1 with more E1402 /
# E1409 lines than stage1 printed; its diagnostics are compared as on any other root. The roots
# that pass through it are counted and at most REC_REFUSED_MAX; the cap moves only down.
#
# E0702 (S1_E0702) the same way, on its own: stage1 reports it where a type is written as a type,
# a path names one, or a built-in returns a wider value (stage1 `gates`), not for a value a body
# holds without writing its type nor in generic instances. At least E0702_MATCH_MIN of stage0's
# E0702 lines, over the corpus, are stage1's too.
#
# E0904 but its case `size` (`e0904_some`, by the case field; case `size` is in S1_SHAPES) the
# same way, on its own: stage1 reports it where const evaluation meets the form, depth, type
# param, cycle, or total, not a diagnostic a const's evaluation defers to the body checker. At
# least E0904_MATCH_MIN of stage0's such lines, over the corpus, are stage1's too.
#
# E0005 case `type` (S1_E0005T) the same way, on its own: stage1 reports it for the written types
# and the types the declarations reach (stage1 `typedepth`), not yet for a type a body's
# expression builds past the limit nor in the bodies' and instances' depth walk. At least
# E0005T_MATCH_MIN of stage0's such lines, over the corpus, are stage1's too.
#
# The target-dependent roots (tests/conformance/simd and dispatch) are also checked for
# aarch64-linux, diagnostics only (`check --diagnostics json`, no dumps): the S1_CODES lines of
# stage1 there are all stage0's, and at least A64_DIAGS_EQUAL_MIN of those roots have stage0's
# S1_CODES lines exactly (stage0's LATER shapes left out).
#
# Exit status: stage1 exits 1 exactly when it printed an error, else 0 (a root with an error of a
# stage stage1 lacks still exits 0 there; a warning alone exits 0). Where stage0's diagnostics are
# all stage1's and there is one, stage0's exit status must be stage1's.
#
# `stats.txt` (both runs dump it too): stage1's lines, the `ms` column masked, are stage0's lines
# in stage0's order (stage1 writes a subset of stage0's lines, contracts/stage-gates.md). A
# ratchet, moved only toward completion: at least STATS_EXACT_MIN roots have every line stage0
# writes up to `borrowck`.
#
# The effect report (`effects ROOT`, both compilers, the roots below tests/conformance in the runs
# for the default target): a root fails where both exit 0 with different reports, and where
# stage1's run above equals stage0's (same exit status, every diagnostic line stage0's) and the
# report or the exit status differs, stage1 not refusing the report (no report, a `lower` refusal
# or a `stage1: not implemented` line: counted), unless it is in
# tools/ci-step/stage1-gate-effects-open.txt (relative to tests/conformance; `#` starts a comment
# line; a list that only shrinks: a listed root that matches fails). Elsewhere a difference is
# counted. A ratchet, moved only toward
# completion: at least EFFECTS_EXACT_MIN roots have stage0's report, stderr (`stage1:` read as
# `stave:`), and exit status.
#
# A call stage1's call graph does not resolve leaves the effect, contract, and recursion checks
# without an answer: stage1 refuses (exit 2, WCALL_LINE), after the diagnostics it printed. Where
# stage0 exits 1 that refusal is the right answer and is counted: at most WCALL_REFUSED_MAX such
# roots. Anywhere else it fails as any other stage1 exit above 1. At most EFFECTS_REFUSED_MAX
# roots whose run above equals stage0's have their effect report refused by stage1.
#
# Where the inherited-feature check (stage1 `inherited`, x86 targets) refuses a caller (stage0 may
# reject it by a code stage1 does not word there), stage1's diagnostics are a part of stage0's
# whatever else it printed: it refuses the program (exit 2, INH_LINE after its diagnostics). Where
# stage0 exits 1 that refusal is the right answer and is counted: at most INH_REFUSED_MAX such
# roots; its diagnostics are compared as on any other root. Anywhere else it fails. A body whose
# error stage1 does not word is refused by the type checker instead (BODY_LINE) and is counted
# with them.
#
# A call graph that cuts an instance at stage0's own limit of instances of one generic on a
# chain (stage1 `callgraph` `CHAIN_LIMIT`) has no answer either: stage1 refuses (exit 2,
# LIMIT_LINE). Where stage0 exits 1 with E0902 as its only error code that refusal is counted the
# same way: at most LIMIT_REFUSED_MAX such roots; anywhere else (another error of stage0 too) it
# fails.
#
# Manifests the tree cannot hold are written below target/stage1-gate/gen and are roots too: one
# without read permission (E1002 `unreadable`; read as the owner), and ones with invalid UTF-8, a
# byte-order mark, and CRLF line ends in the text of an E1002 `syntax` row. So are the package
# layouts with symlinks (the tree holds none): a dependency reached directly and through a link
# (one package), two packages of one name ranked by the real directory a link names, and a root
# reached through a link with a dependency on its real directory (the root package itself).
#
# Roots: every package directory (a `stave.toml`, not descending into it) and every other `.stv`
# file below tests/conformance (fixtures and negative lexical cases included), the stage1 package
# itself, and the stage1 package for aarch64-linux (the other arch package). Paths are absolute.
# Fails on any difference, a missing dump, or a stage1 exit that does not follow its diagnostics.
#   tools/ci-step/run.sh stage1-gate
# STAVE_STAGE1_BIN=PATH uses a pre-built stage1 binary instead of building from stage0 (or seed
# when crates/stave-cli is absent and STAVE_GOLDEN != off).
# STAVE_GOLDEN=off|write|check|measure (default: check):
#   off: compares stage1 outputs/dumps against stage0 and enforces ratchets.
#   write|check|measure: stage0-free golden mode recording/checking/measuring stage1 outputs under
#     tests/golden/gate/ (exit.txt, effects.txt, a64-diags.txt, diags/*.txt, and dumps.keys,
#     the root and dump kind of every dump hashed); the dump hashes (dumps.sha) and phase byte
#     counts (stats.txt) go to the manifest dir (golden-lib.sh).
# STAVE_GATE_TWICE=N (default 16): in check mode every N-th root runs twice (below); 0: none.
# Internal: stage1-gate.sh --one N ROOT [TARGET] compares one root (run in parallel by xargs).
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
export ROOT
STAVE_GOLDEN="${STAVE_GOLDEN:-check}"
. "$ROOT/tools/ci-step/golden-lib.sh"
case "${STAVE_GATE_TWICE:-16}" in
  *[!0-9]* | 0?*)
    echo "stage1-gate: STAVE_GATE_TWICE must be a non-negative integer, not \`$STAVE_GATE_TWICE\`" >&2
    exit 2
    ;;
esac
OUT="$ROOT/target/stage1-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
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
# Codes of the stages stage1 has so far; add a stage's codes with its dump. E0005 is stage1's
# whole as the bracket depth form (the item cut) and the expression form (the body checker); its
# type form is in S1_E0005T.
TYPES_EXACT_MIN=1300
TYPES_UNKNOWN_PPM=0
MIR_EXACT_MIN=1306
MIR_UNKNOWN_PPM=0
MIR_RUNS_UNKNOWN_PPM=0
FLOW_EXACT_MIN=1314
BORROW_EXACT_MIN=1314
LIR_EQUAL_MIN=85559
LIR_A64_EQUAL_MIN=9961
REC_MATCH_MIN=53
REC_REFUSED_MAX=0
MEMBER_MATCH_MIN=78
E0702_MATCH_MIN=53
E0904_MATCH_MIN=71
E0005T_MATCH_MIN=22
E0911_MATCH_MIN=7
STATS_EXACT_MIN=1278
EFFECTS_EXACT_MIN=1294
# The roots whose effect report or exit status differs from stage0's where stage1's check is
# stage0's (tools/ci-step/stage1-gate-effects-open.txt).
EFFECTS_OPEN="$(awk '!/^#/' "$ROOT/tools/ci-step/stage1-gate-effects-open.txt" | tr '\n' ' ')"
WCALL_REFUSED_MAX=0
WCALL_LINE='stave: `typeck` is not implemented yet for this program: the call graph is not whole: a call whose callee is not resolved'
LIMIT_REFUSED_MAX=0
INH_REFUSED_MAX=0
INH_LINE="stave: \`inherited\` is not implemented yet for this program: a call whose instance's features stage0 may reject, without its diagnostic"
BODY_LINE='stave: `typeck` is not implemented yet for this program: a body error without its diagnostic'
LIMIT_LINE="stave: \`typeck\` is not implemented yet for this program: the call graph is not whole: an instance past stage0's instantiation limits"
TC_REFUSED_MAX=0
SIZE_LINE='stave: `typeck` is not implemented yet for this program: a fn whose values or frame may pass the byte limits, sized by stage0'\''s checker as this stage does not'
INST_LINE='stave: `typeck` is not implemented yet for this program: a generic instance or drop glue whose types reach a type nested too deep or a by-value cycle, without its diagnostic'
LITARG_LINE='stave: `typeck` is not implemented yet for this program: a struct or enum whose generic arguments hold the error type, its literal or variant typed by stage0'\''s checker as this stage does not'
LOOKUP_LINE='stave: `typeck` is not implemented yet for this program: a method lookup whose impls the `view` rule refuses, decided by stage0'\''s checker as this stage does not'
EFFECTS_REFUSED_MAX=0
A64_DIAGS_EQUAL_MIN=123
S1_SOME='^\{"kind":"diagnostic","code":"E14(02|09|11)"'
S1_E0702='^\{"kind":"diagnostic","code":"E0702"'
S1_E0005T='^\{"kind":"diagnostic","code":"E0005","severity":"error","message":"type '
# e0904_some FILE: its E0904 error lines but case `size`, selected by the case field
e0904_some() {
  { grep -E '^\{"kind":"diagnostic","code":"E0904","severity":"error"' "$1" || true; } | { grep -vF '"case":"size",' || true; }
}
# e0911_some FILE: its E0911 error lines but the plain no-layout shape (already in S1_SHAPES)
e0911_some() {
  { grep -E '^\{"kind":"diagnostic","code":"E0911","severity":"error"' "$1" || true; } | { grep -vE '"message":"`[^"]*` has no layout for ' || true; }
}
S1_CODES='E0001|E0002|E0003|E0004|E0006|E0011|E0012|E0013|E0014|E0015|E0016|E0017|E0018|E0019|E0021|E0022|E0023|E0024|E0025|E0026|E0027|E0028|E0029|E0030|E0101|E0102|E0103|E0104|E0105|E0106|E0107|E0108|E0201|E0202|E0203|E0204|E0205|E0206|E0207|E0209|E0210|E0211|E0212|E0213|E0214|E0215|E0216|E0217|E0218|E0219|E0220|E0300|E0301|E0302|E0410|E0412|E0413|E0414|E0415|E0416|E0417|E0418|E0419|E0420|E0421|E0422|E0423|E0501|E0502|E0503|E0504|E0505|E0510|E0512|E0513|E0514|E0515|E0520|E0521|E0601|E0602|E0603|E0604|E0605|E0606|E0607|E0608|E0609|E0700|E0701|E0703|E0704|E0705|E0706|E0707|E0708|E0709|E0718|E0801|E0802|E0803|E0804|E0805|E0806|E0807|E0808|E0809|E0810|E0811|E0812|E0813|E0901|E0903|E0905|E0906|E0907|E0908|E0909|E0910|E1002|E1003|E1004|E1203|E1401|E1403|E1404|E1405|E1406|E1407|E1408|E1410'
# Deferred cut of E0300 / E0301: stage1 does not decide a match or a `let` / `for` pattern under a
# value of unknown type; it reports neither there.
# Shapes of codes outside S1_CODES that stage1 has (E0208's pattern that leaves fields out; its
# plain shape, shared with member lookups, is kept where stage1 has the same line, below; E0606's
# cases `power` and `max`, a slice alignment out of range, not an aligned access; E0902: case
# `types`, the type budget, decided by the walk over the declarations' types, the plain shape, the
# instantiation depth check, and case `graph`, the call graph's first cut; E0904's case `size`,
# compile-time data past 64 MiB; E0911's plain shape, a concrete type query without a layout).
S1_SHAPES='"code":"E0208".*"message":"a pattern of `|"code":"E0606".*"message":"slice alignment |"code":"E0902".*"message":"(type instance limit|instantiation depth limit \(64\) exceeded|call graph limit exceeded) |"code":"E0904".*"message":"compile-time data of type |"code":"E0911".*"message":"`[^"]*` has no layout for '
# Messages of the shapes of those codes that later stages raise.
LATER='"code":"E0105".*"message":"field `[^"]*` of `[^"]*` is given twice in one struct literal"'

# types_keyed DIR: compares DIR/0/types.txt and DIR/1/types.txt by key (above); writes
# DIR/types.count (`LINES UNKNOWN EXACT`) and, on a difference, DIR/types.diff (its first line).
types_keyed() {
  rm -f "$1/types.diff" "$1/types.count" "$1/0/types.key" "$1/1/types.key"
  awk -v out0="$1/0/types.key" -v out1="$1/1/types.key" '
    function canon(f, t,    k, n, i, w, s) {
      if ((f SUBSEP t) in memo) return memo[f, t]
      k = key[f, t]
      n = split(k, w, " ")
      s = ""
      for (i = 1; i <= n; i++) {
        if (w[i] ~ /^t[0-9]+$/) w[i] = "c" canon(f, w[i])
        s = s (i > 1 ? " " : "") w[i]
      }
      if (!(s in ids)) ids[s] = ++nid
      memo[f, t] = ids[s]
      return ids[s]
    }
    FNR == 1 { f++ }
    /^t[0-9]+ / { k = $0; sub(/^t[0-9]+ /, "", k); key[f, $1] = k; next }
    { line[f, ++cnt[f]] = $0 }
    END {
      for (g = 1; g <= 2; g++) {
        o = g == 1 ? out0 : out1
        printf "" > o
        for (i = 1; i <= cnt[g]; i++) {
          split(line[g, i], w, " ")
          if (w[3] ~ /^t[0-9]+$/) w[3] = "c" canon(g, w[3])
          print w[1], w[2], w[3] > o
        }
        close(o)
      }
    }' "$1/0/types.txt" "$1/1/types.txt"
  exact=0
  if cmp -s "$1/0/types.txt" "$1/1/types.txt"; then exact=1; fi
  paste -d ' ' "$1/0/types.key" "$1/1/types.key" | awk -v cnt="$1/types.count" -v diff="$1/types.diff" -v exact="$exact" '
    NF != 6 || $1 != $4 || $2 != $5 { if (!bad) bad = "line " NR ": " $0; next }
    $6 == "?" { unk++; next }
    $3 != $6 { if (!bad) bad = "line " NR ": " $0 }
    END {
      print NR, unk + 0, exact > cnt
      if (bad) { print bad > diff; exit 1 }
    }' || return 1
  if [ "$exact" = 0 ] && ! grep -q ' ?$' "$1/1/types.txt"; then
    diff "$1/0/types.txt" "$1/1/types.txt" | sed -n 2p > "$1/types.diff"
    return 1
  fi
}

# mir_keyed DIR: compares DIR/0/mir.txt and DIR/1/mir.txt by section (above); writes DIR/mir.count
# (`SECTIONS UNKNOWN DROPS RUNS_UNKNOWN EXACT`: stage0's sections not `error`, those `?` in
# stage1, the `drop` lines compared, those with RUNS `?`) and, on a difference, DIR/mir.diff (its
# first line).
mir_keyed() {
  rm -f "$1/mir.diff" "$1/mir.count"
  if cmp -s "$1/0/mir.txt" "$1/1/mir.txt"; then
    awk -v cnt="$1/mir.count" '
      $1 == "body" && $5 != "error" { s++ }
      $1 == "drop" { r++ }
      END { print s + 0, 0, r + 0, 0, 1 > cnt }' "$1/0/mir.txt"
    return 0
  fi
  # an `ok` section of stage1 is compared line by line, so stage0's lines are read whole
  full=0
  if grep -qv '^body ' "$1/1/mir.txt" || grep -q '^body .* ok$' "$1/1/mir.txt"; then full=1; fi
  { if [ "$full" = 1 ]; then cat "$1/0/mir.txt"; else grep '^body ' "$1/0/mir.txt" || true; fi; } | awk -v s1="$1/1/mir.txt" -v cnt="$1/mir.count" -v diff="$1/mir.diff" '
    function fail(m) { if (bad == "") bad = m }
    function top(k,    t) { t = k; sub(/\..*$/, "", t); return t }
    # the words before RUNS equal, stage0 has a RUNS there and after it only what follows a RUNS
    # (a `temp -` OWNER has a `-` where a RUNS could stand: its A:B comes next)
    function runs_q(a, b,    x, y, n, m, j) {
      n = split(a, x, " ")
      m = split(b, y, " ")
      if (x[n] != "?" || m < n) return 0
      for (j = 1; j < n; j++) if (x[j] != y[j]) return 0
      if (m > n && y[n + 1] != "due" && y[n + 1] != "undue" && y[n + 1] != "holder") return 0
      return y[n] == "always" || y[n] == "never" || y[n] == "flag" || y[n] == "-"
    }
    function close_sec() {
      if (mode == "cmp" && i != n1[key]) fail("section " key ": stage0 " i " lines, stage1 " n1[key])
      mode = "skip"
    }
    BEGIN {
      cur = ""
      while ((getline l < s1) > 0) {
        nw = split(l, w, " ")
        if (w[1] == "body") {
          cur = w[2]
          if (cur in h1) fail("stage1 has two sections " cur)
          h1[cur] = l
          st1[cur] = w[5]
          if (w[5] == "?" && nw != 5) fail("stage1 ? header with more words: " l)
          pre1[cur] = w[1] " " w[2] " " w[3] " " w[4]
          n1[cur] = 0
          keys[++nk] = cur
        } else if (cur == "") {
          fail("stage1 line before any header: " l)
        } else {
          n1[cur]++
          ln1[cur, n1[cur]] = l
        }
      }
      close(s1)
      mode = "skip"
    }
    bad != "" { next }
    $1 == "body" {
      close_sec()
      key = $2
      i = 0
      if (key in seen0) { fail("stage0 has two sections " key); next }
      seen0[key] = 1
      if ($5 == "error") { err0[key] = 1; next }
      sec++
      t = top(key)
      if (t != key && (t in st1) && st1[t] == "?") {
        unk++
        if (key in h1) fail("stage1 has a section nested in a ? body: " h1[key])
        next
      }
      if (!(key in h1)) { fail("only stage0 has " $0); next }
      if (pre1[key] != $1 " " $2 " " $3 " " $4) { fail("stage0 " $0 ", stage1 " h1[key]); next }
      if (st1[key] == "?") {
        if (t != key) fail("stage1 ? on a nested section: " h1[key])
        unk++
        next
      }
      if (st1[key] == "error") { fail("stage0 " $0 ", stage1 " h1[key]); next }
      if ($5 == "internal") {
        if (st1[key] != "internal") fail("stage0 " $0 ", stage1 " h1[key])
      } else if (h1[key] != $0) {
        fail("stage0 " $0 ", stage1 " h1[key])
      }
      mode = "cmp"
      next
    }
    mode == "cmp" {
      i++
      if ($1 == "drop") drops++
      if (i > n1[key]) { fail("section " key " line " i ": stage0 " $0 ", stage1 none"); next }
      l = ln1[key, i]
      if (l == $0) next
      if ($1 == "drop" && runs_q(l, $0)) { runk++; next }
      fail("section " key " line " i ": stage0 " $0 ", stage1 " l)
    }
    END {
      if (bad == "") close_sec()
      for (j = 1; j <= nk && bad == ""; j++) {
        k = keys[j]
        t = top(k)
        if (!(k in seen0) && !(t in err0)) fail("only stage1 has " h1[k])
        if (st1[k] == "?" && n1[k] > 0) fail("stage1 ? section with lines: " h1[k])
      }
      print sec + 0, unk + 0, drops + 0, runk + 0, 0 > cnt
      if (bad != "") { print bad > diff; exit 1 }
    }' || return 1
}

# flow_keyed DIR: compares DIR/0/flow.txt and DIR/1/flow.txt (byte-equal when every body is
# built, else per-section excluding bodies where stage0 mir is `error` or stage1 mir is `?`);
# writes DIR/flow.count (`SECS EXACT`) and, on a difference, DIR/flow.diff.
flow_keyed() {
  rm -f "$1/flow.diff" "$1/flow.count"
  if cmp -s "$1/0/flow.txt" "$1/1/flow.txt"; then
    awk -v cnt="$1/flow.count" '$1 == "flow" { s++ } END { print s + 0, 1 > cnt }' "$1/0/flow.txt"
    return 0
  fi
  awk -v m0="$1/0/mir.txt" -v m1="$1/1/mir.txt" -v f1="$1/1/flow.txt" -v cnt="$1/flow.count" -v diff="$1/flow.diff" '
    function fail(m) { if (bad == "") bad = m }
    function top(k,    t) { t = k; sub(/\..*$/, "", t); return t }
    function skip(k,    t) { t = top(k); return (k in err0) || (t in err0) || (k in unk1) || (t in unk1) }
    function close_sec() {
      if (mode == "cmp" && i != n1[key]) fail("flow section " key ": stage0 " i " lines, stage1 " n1[key])
      mode = "skip"
    }
    BEGIN {
      while ((getline l < m0) > 0) {
        split(l, w, " ")
        if (w[1] == "body" && w[5] == "error") err0[w[2]] = 1
      }
      close(m0)
      while ((getline l < m1) > 0) {
        split(l, w, " ")
        if (w[1] == "body" && w[5] == "?") unk1[w[2]] = 1
      }
      close(m1)
      cur = ""
      while ((getline l < f1) > 0) {
        split(l, w, " ")
        if (w[1] == "flow") {
          cur = w[2]
          if (cur in h1) fail("stage1 has two flow sections " cur)
          h1[cur] = l
          st1[cur] = w[3]
          n1[cur] = 0
          keys[++nk] = cur
        } else if (cur == "") {
          fail("stage1 flow line before any header: " l)
        } else {
          n1[cur]++
          ln1[cur, n1[cur]] = l
        }
      }
      close(f1)
      mode = "skip"
    }
    bad != "" { next }
    $1 == "flow" {
      close_sec()
      key = $2
      i = 0
      if (key in seen0) { fail("stage0 has two flow sections " key); next }
      seen0[key] = 1
      sec++
      if (skip(key)) next
      if (!(key in h1)) { fail("only stage0 has flow " $0); next }
      if ($3 == "internal") {
        if (st1[key] != "internal") fail("flow stage0 " $0 ", stage1 " h1[key])
      } else if (h1[key] != $0) {
        fail("flow stage0 " $0 ", stage1 " h1[key])
      }
      mode = "cmp"
      next
    }
    mode == "cmp" {
      i++
      if (i > n1[key]) { fail("flow section " key " line " i ": stage0 " $0 ", stage1 none"); next }
      if (ln1[key, i] != $0) fail("flow section " key " line " i ": stage0 " $0 ", stage1 " ln1[key, i])
    }
    END {
      if (bad == "") close_sec()
      for (j = 1; j <= nk && bad == ""; j++) {
        k = keys[j]
        if (!(k in seen0) && !skip(k)) fail("only stage1 has flow " h1[k])
      }
      print sec + 0, 0 > cnt
      if (bad != "") { print bad > diff; exit 1 }
    }' "$1/0/flow.txt" || return 1
}

# borrow_keyed DIR: compares DIR/0/borrow.txt and DIR/1/borrow.txt (byte-equal when every body
# is built, else excluding AST subtrees of bodies where stage0 mir is `error` or stage1 mir is
# `?`); writes DIR/borrow.count (`LINES EXACT`) and, on a difference, DIR/borrow.diff.
borrow_keyed() {
  rm -f "$1/borrow.diff" "$1/borrow.count"
  if cmp -s "$1/0/borrow.txt" "$1/1/borrow.txt"; then
    echo "$(wc -l < "$1/0/borrow.txt") 1" > "$1/borrow.count"
    return 0
  fi
  awk -v m0="$1/0/mir.txt" -v m1="$1/1/mir.txt" -v ast="$1/0/ast.txt" -v b1="$1/1/borrow.txt" -v cnt="$1/borrow.count" -v diff="$1/borrow.diff" '
    function is_skipped(it, nd,    j) {
      for (j = 1; j <= rcnt[it]; j++) {
        if (nd >= rlo[it, j] && nd <= rhi[it, j]) return 1
      }
      return 0
    }
    BEGIN {
      nskip = 0
      while ((getline l < m0) > 0) {
        split(l, w, " ")
        if (w[1] == "body" && w[5] == "error") { skip[w[3], w[4]] = 1; nskip++ }
      }
      close(m0)
      while ((getline l < m1) > 0) {
        split(l, w, " ")
        if (w[1] == "body" && w[5] == "?") { skip[w[3], w[4]] = 1; nskip++ }
      }
      close(m1)
      if (nskip > 0) {
        while ((getline l < ast) > 0) {
          split(l, w, " ")
          if ((w[1], w[2]) in skip) {
            c = ++rcnt[w[1]]
            rlo[w[1], c] = w[2] - w[5]
            rhi[w[1], c] = w[2] + 0
          }
        }
        close(ast)
      }
      n1 = 0
      while ((getline l < b1) > 0) {
        split(l, w, " ")
        if (!is_skipped(w[1], w[2] + 0)) l1[++n1] = l
      }
      close(b1)
    }
    {
      if (!is_skipped($1, $2 + 0)) l0[++n0] = $0
    }
    END {
      if (nskip == 0) {
        bad = "differs with no error/? bodies"
      } else {
        m = n0 < n1 ? n0 : n1
        for (i = 1; i <= m; i++) {
          if (l0[i] != l1[i]) { bad = "line " i ": stage0 " l0[i] ", stage1 " l1[i]; break }
        }
        if (bad == "" && n0 != n1) bad = "stage0 " n0 " lines, stage1 " n1 " lines"
      }
      print n0 + 0, 0 > cnt
      if (bad != "") { print bad > diff; exit 1 }
    }' "$1/0/borrow.txt" || return 1
}

# filter_err_diags DIR ROOT: drops borrow diagnostics (`E0501`-`E0513`) in DIR/0/diags.in and
# DIR/1/diags.txt whose primary offset lies inside a body that stage0's mir marked `error`
# (stage0 skipped borrowck on that body, and may have emitted `typeck`'s E0503 there). Each
# error item's FileId is bound to at most one candidate path verified against module metadata
# and the on-disk file's size and token stream so sibling files never collide by byte offset.
filter_err_diags() {
  fed_rdir="$2"
  fed_sfile=0
  fed_sbase=""
  if [ -f "$2" ]; then
    fed_rdir="$(dirname "$2")"
    fed_sfile=1
    fed_sbase="$(basename "$2")"
  fi
  FED_DIR="$1" FED_RDIR="$fed_rdir" FED_SFILE="$fed_sfile" FED_SBASE="$fed_sbase" LC_ALL=C awk '
    function get_file(l,    p, r, q) {
      p = index(l, "\"primary\":{\"file\":\"")
      if (p == 0) return ""
      r = substr(l, p + 19)
      q = index(r, "\",\"line\":")
      return q > 0 ? substr(r, 1, q - 1) : ""
    }
    function get_off(l,    p) {
      p = index(l, "\"offset\":")
      return p > 0 ? substr(l, p + 9) + 0 : -1
    }
    function unesc_json(s,    out, p, c) {
      out = ""
      while ((p = index(s, "\\")) > 0) {
        out = out substr(s, 1, p - 1)
        c = substr(s, p + 1, 1)
        if (c == "\"" || c == "\\" || c == "/") out = out c
        else out = out "\\" c
        s = substr(s, p + 2)
      }
      return out s
    }
    function stem_ok(f, raw_fn,    u, n, parts, base, seg) {
      if (!(f in mod_last) || !(mod_last[f] in sval)) return 1
      seg = sval[mod_last[f]]
      u = unesc_json(raw_fn)
      n = split(u, parts, "/")
      base = parts[n]
      if (sfile == 1) {
        if (mod_depth[f] == 1 && seg == "main") return (u == sbase || base == sbase)
        return (base == seg ".stv")
      }
      if (base == seg ".stv") return 1
      if (mod_depth[f] == 1 && (base == "lib.stv" || base == "main.stv")) return 1
      return 0
    }
    function disk_ok(f, raw_fn,    u, disk, dl, nlines, pos, lstart, ltxt, llen, ntok, idx, ln, o, col0, k, kl, nxt, m, tail_s) {
      u = unesc_json(raw_fn)
      disk = (substr(u, 1, 1) == "/" ? u : rdir "/" u)
      nlines = 0
      pos = 0
      while ((getline dl < disk) > 0) {
        nlines++
        lstart[nlines] = pos
        ltxt[nlines] = dl
        llen[nlines] = length(dl)
        pos += llen[nlines] + 1
      }
      close(disk)
      if (nlines == 0 || f_max_hi[f] > pos) return 0
      ntok = ftc[f] + 0
      if (ntok == 0) return 0
      ln = 1
      for (idx = 0; idx < ntok; idx++) {
        o = toff_all[f, idx]
        while (ln <= nlines && lstart[ln] + llen[ln] <= o) ln++
        if (ln > nlines || o < lstart[ln]) return 0
        col0 = o - lstart[ln]
        k = tkind_all[f, idx]
        if (k == "Ident") {
          if (substr(ltxt[ln], col0 + 1, 1) !~ /[A-Za-z_]/) return 0
        } else if (k == "IntLit" || k == "FloatLit") {
          if (substr(ltxt[ln], col0 + 1, 1) !~ /[0-9]/) return 0
        } else if (k == "StrLit") {
          if (substr(ltxt[ln], col0 + 1, 1) != "\"") return 0
        } else if (k == "CharLit") {
          if (substr(ltxt[ln], col0 + 1, 1) != "\047") return 0
        } else if (k == "FmtLit") {
          if (substr(ltxt[ln], col0 + 1, 2) != "f\"") return 0
        } else if (k != "ERROR") {
          kl = length(k)
          if (substr(ltxt[ln], col0 + 1, kl) != k) return 0
          if (k ~ /^[a-z]+$/) {
            nxt = substr(ltxt[ln], col0 + kl + 1, 1)
            if (nxt != "" && nxt ~ /[A-Za-z0-9_]/) return 0
          }
        }
      }
      for (m = ln; m <= nlines; m++) {
        if (lstart[m] + llen[m] <= f_max_hi[f]) continue
        tail_s = (lstart[m] < f_max_hi[f] ? substr(ltxt[m], (f_max_hi[f] - lstart[m]) + 1) : ltxt[m])
        sub(/\/\/.*$/, "", tail_s)
        if (tail_s ~ /[^ \t\r]/) return 0
      }
      return 1
    }
    BEGIN {
      dir = ENVIRON["FED_DIR"]
      rdir = ENVIRON["FED_RDIR"]
      sfile = ENVIRON["FED_SFILE"] + 0
      sbase = ENVIRON["FED_SBASE"]
      m0 = dir "/0/mir.txt"
      it0 = dir "/0/items.txt"
      ast0 = dir "/0/ast.txt"
      tok0 = dir "/0/tokens.txt"
      sig0 = dir "/0/sigs.txt"
      str0 = dir "/0/strings.txt"
      d0 = dir "/0/diags.txt"
      in0 = dir "/0/diags.in"
      d1 = dir "/1/diags.txt"
      o0 = dir "/0/diags.in.f"
      o1 = dir "/1/diags.f"
      while ((getline l < m0) > 0) {
        split(l, w, " ")
        if (w[1] == "body" && w[2] !~ /\./) {
          it = w[3]; nd = w[4]
          nb[it]++; bn[it, nb[it]] = nd
          is_err[it, nd] = (w[5] == "error")
          if (w[5] == "error") err_it[it] = 1
        }
      }
      close(m0)
      while ((getline l < it0) > 0) {
        split(l, w, " ")
        hi_n = w[4] + 0
        if (hi_n > f_max_hi[w[2]]) f_max_hi[w[2]] = hi_n
        if (w[1] in err_it) {
          it_file[w[1]] = w[2]
          it_lo[w[1]] = w[3] + 0
          it_hi[w[1]] = hi_n
          need_f[w[2]] = 1
        }
      }
      close(it0)
      while ((getline l < ast0) > 0) {
        split(l, w, " ")
        if ((w[1], w[2]) in is_err) {
          f = it_file[w[1]]
          btok[w[1], w[2]] = w[4] + 0
          need_tok[f, w[4] + 0] = 1
        }
      }
      close(ast0)
      while ((getline l < tok0) > 0) {
        split(l, w, " ")
        f = w[1]
        if (f in need_f) {
          idx = ftc[f] + 0
          ftc[f] = idx + 1
          toff_all[f, idx] = w[2] + 0
          tkind_all[f, idx] = w[3]
          if ((f, idx) in need_tok) toff[f, idx] = w[2] + 0
        }
      }
      close(tok0)
      while ((getline l < sig0) > 0) {
        split(l, w, " ")
        if (w[2] == "module" && w[10] == "file" && (w[11] in need_f)) {
          mf = w[11]
          p0 = index(l, " path[")
          if (p0 > 0) {
            ps = substr(l, p0 + 6)
            sub(/\].*$/, "", ps)
            np = split(ps, pw, " ")
            if (np >= 1) {
              mod_depth[mf] = np
              mod_last[mf] = pw[np]
              need_s[pw[np]] = 1
            }
          }
        }
      }
      close(sig0)
      while ((getline l < str0) > 0) {
        q1 = index(l, " ")
        if (q1 > 0) {
          sid = substr(l, 1, q1 - 1)
          if (sid in need_s) {
            q2 = index(l, "\"")
            if (q2 > 0 && index(substr(l, q2 + 1), "\\") == 0) {
              sval[sid] = substr(l, q2 + 1, length(l) - q2 - 1)
            }
          }
        }
      }
      close(str0)
      nc = 0
      for (cpass = 1; cpass <= 2; cpass++) {
        csrc = (cpass == 1 ? d0 : d1)
        while ((getline l < csrc) > 0) {
          fn = get_file(l)
          if (fn != "" && !(fn in seen_cand)) {
            seen_cand[fn] = 1
            cands[++nc] = fn
          }
        }
        close(csrc)
      }
      for (f in need_f) {
        hits = 0
        hit_fn = ""
        for (ci = 1; ci <= nc; ci++) {
          fn = cands[ci]
          if (stem_ok(f, fn) && disk_ok(f, fn)) {
            hits++
            hit_fn = fn
          }
        }
        if (hits == 1 && !(hit_fn in used_fn)) {
          fname[f] = hit_fn
          used_fn[hit_fn] = 1
        }
      }
      nr = 0
      for (it in err_it) {
        f = it_file[it]; fn = fname[f]
        if (fn == "") continue
        for (j = 1; j <= nb[it]; j++) {
          nd = bn[it, j]
          if (!is_err[it, nd]) continue
          lo = toff[f, btok[it, nd]]
          hi = it_hi[it]
          for (k = 1; k <= nb[it]; k++) {
            nd2 = bn[it, k]
            o2 = toff[f, btok[it, nd2]]
            if (o2 > lo && o2 < hi) hi = o2
          }
          nr++
          rfn[nr] = fn; rlo[nr] = lo; rhi[nr] = hi
        }
      }
      for (pass = 1; pass <= 2; pass++) {
        src = (pass == 1 ? in0 : d1)
        dst = (pass == 1 ? o0 : o1)
        printf "" > dst
        while ((getline l < src) > 0) {
          skip = 0
          if (l ~ /^\{"kind":"diagnostic","code":"E05(0[12345]|1[023])"/) {
            fn = get_file(l); off = get_off(l)
            for (j = 1; j <= nr; j++) {
              if (rfn[j] == fn && off >= rlo[j] && off < rhi[j]) { skip = 1; break }
            }
          }
          if (!skip) print l > dst
        }
        close(src)
        close(dst)
      }
    }' < /dev/null
  mv "$1/0/diags.in.f" "$1/0/diags.in"
  mv "$1/1/diags.f" "$1/1/diags.txt"
}

# lir_reasons DIR: the `?` records of DIR/1/lir.txt, if stage1 marked any, into DIR/lir.reasons
# (a line per record: its reason and word; `run REASON [WORD]` for a run line).
lir_reasons() {
  : > "$1/lir.reasons"
  [ -f "$1/1/lir.txt" ] && head -1 "$1/1/lir.txt" | grep -q ' ?$' || return 0
  awk 'NR > 1 && ((p = index($0, " ? ")) > 0 || $0 ~ / \?$/) { if (p > 0) print ($1 == "run" ? "run " : "") substr($0, p + 3); else print $1 }' \
    "$1/1/lir.txt" > "$1/lir.reasons"
}

# lir_exact DIR: DIR/1/lir.txt is DIR/0/lir.txt byte for byte. Writes DIR/lir.count (`FNS EQUAL
# UNKNOWN EXACT REFUSED REFUSED_TOO`: stage0's fns, the same number again, 0, 1, and two counts of
# `lir_refused`, 0 here), and, on a difference, DIR/lir.diff (its first line: the first `?`
# record where stage1 marked its text) and DIR/lir.reasons.
lir_exact() {
  rm -f "$1/lir.diff" "$1/lir.count"
  : > "$1/lir.reasons"
  if cmp -s "$1/0/lir.txt" "$1/1/lir.txt"; then
    n=$(grep -c '^fn @' "$1/0/lir.txt" || true)
    echo "$n $n 0 1 0 0" > "$1/lir.count"
    return 0
  fi
  lir_reasons "$1"
  if [ -s "$1/lir.reasons" ]; then
    echo "stage1's lowering left records out (\` ? $(head -1 "$1/lir.reasons")\`, $(wc -l < "$1/lir.reasons") records)" > "$1/lir.diff"
  else
    cmp "$1/0/lir.txt" "$1/1/lir.txt" > "$1/lir.diff" 2>&1 || true
  fi
  return 1
}

# lir_refused DIR S0 S1: stage0's lowering refused the program with exit status S0 (above).
# Passes when stage1, with exit status S1, refused it too: S1 = S0 and no DIR/1/lir.txt. Writes
# DIR/lir.count and, on a difference, DIR/lir.diff and DIR/lir.reasons.
lir_refused() {
  rm -f "$1/lir.diff"
  lir_reasons "$1"
  if [ "$3" = "$2" ] && [ ! -f "$1/1/lir.txt" ]; then
    echo "0 0 0 0 1 1" > "$1/lir.count"
    return 0
  fi
  if [ -f "$1/1/lir.txt" ]; then
    echo "stage0's lowering refuses the program (exit $2); stage1 (exit $3) wrote a lir.txt" > "$1/lir.diff"
  else
    echo "stage0's lowering refuses the program (exit $2); stage1 exits $3" > "$1/lir.diff"
  fi
  return 1
}

# body_dumps K: DIR/K has the dumps of the walks over types (`kinds`, `types`, `mir`) exactly when
# the root is not past the type budget (E0902 `types`: the run stops after the signatures), and
# `sigs` when it is under the budget. Past it, `sigs` is written when the budget passed in the
# declaration walk (the table is whole) and not when it passed in the signatures (cut there):
# both compilers must agree (`has_sigs`), and a written one is compared.
has_sigs() {
  if [ -f "$d/$1/sigs.txt" ]; then echo 1; else echo 0; fi
}

body_dumps() {
  if [ "$over" = 0 ] && [ ! -f "$d/$1/sigs.txt" ]; then return 1; fi
  for f in kinds types mir; do
    if [ "$over" = 1 ]; then
      [ ! -f "$d/$1/$f.txt" ] || return 1
    else
      [ -f "$d/$1/$f.txt" ] || return 1
    fi
  done
}

# stats_lines DIR: the lines of DIR/1/stats.txt are lines of DIR/0/stats.txt in its order, `ms`
# masked (DIR/K/stats.m); DIR/stats.count is 1 when stage1 has every line stage0 writes up to
# `borrowck`, else 0.
stats_lines() {
  echo 0 > "$1/stats.count"
  : > "$1/0/stats.m"
  : > "$1/1/stats.m"
  [ -f "$1/0/stats.txt" ] && awk '$1 != "lower" && $1 != "codegen" && $1 != "link" { $2 = "X"; print }' "$1/0/stats.txt" > "$1/0/stats.m"
  [ -f "$1/1/stats.txt" ] && awk '{ $2 = "X"; print }' "$1/1/stats.txt" > "$1/1/stats.m"
  awk 'NR == FNR { a[++n] = $0; next } { f = 0; while (j < n) { j++; if (a[j] == $0) { f = 1; break } } if (!f) bad = 1 } END { exit bad }' "$1/0/stats.m" "$1/1/stats.m" || return 1
  if [ -s "$1/1/stats.m" ] && cmp -s "$1/0/stats.m" "$1/1/stats.m"; then echo 1 > "$1/stats.count"; fi
}

# effects_report DIR LIR ROOT REL CHECK: `effects ROOT` of both compilers for a root below
# tests/conformance (REL its path there) in a run for the default target (LIR 1). Fails where both
# exit 0 and the reports differ, and where stage1's check is stage0's (CHECK 1) and stage1 does
# not refuse the report (no report, a `lower` refusal or `not implemented` line) and the
# report or the exit status differs, unless REL is in EFFECTS_OPEN (DIR/eff.open). DIR/eff.count
# is `EQUAL RUN REFUSED`: 1 1 0 for the same report, stderr (`stage1:` read as `stave:`), and exit
# status; REFUSED 1 where CHECK is 1 and stage1 refuses the report.
effects_report() {
  echo "0 0 0" > "$1/eff.count"
  rm -f "$1/eff.open"
  if [ "$2" != 1 ] || [ "$4" = "$3" ]; then return 0; fi
  fx0=0
  fx1=0
  "$S0" effects "$3" >"$1/eff.o0" 2>"$1/eff.e0" || fx0=$?
  "$S1" effects "$3" >"$1/eff.o1" 2>"$1/eff.e1" || fx1=$?
  sed 's/^stage1:/stave:/' "$1/eff.e1" > "$1/eff.e1n"
  fxref=0
  if [ ! -s "$1/eff.o1" ] && grep -qE '^stave: `[a-z]+` is not implemented yet for this program:' "$1/eff.e1"; then fxref=1; fi
  if [ "$fx0" = "$fx1" ] && cmp -s "$1/eff.o0" "$1/eff.o1" && cmp -s "$1/eff.e0" "$1/eff.e1n"; then
    echo "1 1 0" > "$1/eff.count"
  else
    echo "0 1 $([ "$5" = 1 ] && [ "$fxref" = 1 ] && echo 1 || echo 0)" > "$1/eff.count"
  fi
  if { [ "$fx0" = 0 ] && [ "$fx1" = 0 ]; } || { [ "$5" = 1 ] && [ "$fxref" = 0 ]; }; then
    if [ "$fx0" != "$fx1" ] || ! cmp -s "$1/eff.o0" "$1/eff.o1"; then
      case " $EFFECTS_OPEN " in *" $4 "*) : > "$1/eff.open"; return 0 ;; esac
      return 1
    fi
  fi
}

# graph_refused DIR S0 S1 LINE: stage1 refused (exit 2, and its only `stage1:` line but the
# `stats` notes is LINE) where stage0 exits 1 with an error stage1 does not report.
graph_refused() {
  [ "$2" = 1 ] && [ "$3" = 2 ] || return 1
  [ "$(grep '^stave: ' "$1/stage1.err" | grep -v '^stave: dump `stats`: ')" = "$4" ]
}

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

# Internal: stage1-gate.sh --a64 N ROOT compares the S1_CODES lines of one root on aarch64-linux:
# SAME (equal), PART (stage1 has some of them), or a DIFF line (one stage0 lacks).
if [ "${1:-}" = "--a64" ]; then
  d="$OUT/a64/$2"
  mkdir -p "$d"
  root="$3"
  if [ "$STAVE_GOLDEN" != off ]; then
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
  "$S0" check "$root" --target aarch64-linux --diagnostics json > "$d/0.txt" 2>&1 || true
  "$S1" check "$root" --target aarch64-linux --diagnostics json > "$d/1.txt" 2>&1 || true
  pat="^\{\"kind\":\"diagnostic\",\"code\":\"($S1_CODES)\""
  { grep -E "$pat" "$d/0.txt" || true; } | { grep -vE "$LATER" || true; } | sort > "$d/0.in"
  { grep -E "$pat" "$d/1.txt" || true; } | sort > "$d/1.in"
  comm -13 "$d/0.in" "$d/1.in" > "$d/extra"
  if [ -s "$d/extra" ]; then
    echo "DIFF a64 diags of stage1 not among stage0's: $root ($(head -1 "$d/extra" | head -c 300))"
  elif cmp -s "$d/0.in" "$d/1.in"; then
    echo "SAME $root"
  else
    echo "PART $root"
  fi
  exit 0
fi

if [ "${1:-}" = "--one" ]; then
  d="$OUT/w/$2"
  one_n="$2"
  mkdir -p "$d"
  rm -f "$d/golden.items-failed"
  for k in 0 1; do
    rm -f "$d/$k/tokens.txt" "$d/$k/items.txt" "$d/$k/ast.txt" "$d/$k/strings.txt" "$d/$k/names.txt" "$d/$k/sigs.txt" "$d/$k/kinds.txt" "$d/$k/types.txt" "$d/$k/mir.txt" "$d/$k/flow.txt" "$d/$k/borrow.txt" "$d/$k/lir.txt" "$d/$k/diags.txt" "$d/$k/stats.txt"
  done
  if [ -n "${4:-}" ]; then set -- "$2" "$3" --target "$4"; else set -- "$2" "$3"; fi
  root="$2"
  shift 2
  s0=0
  s1=0
  dumps=tokens,items,ast,strings,names,sigs,kinds,types,mir,flow,borrow,diags,stats,lir
  # 1 in a run for the default target, 0 in one for aarch64-linux
  deftgt=1
  [ "$#" = 0 ] || deftgt=0
  echo "0 0 0 0 0 0" > "$d/lir.count"
  rm -f "$d/rec.refused" "$d/lir-a64.count" "$d/inh.refused"
  # the root relative to tests/conformance
  rel="${root#"$ROOT/tests/conformance/"}"
  : > "$d/lir.reasons"
  if [ "$STAVE_GOLDEN" != off ]; then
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
  "$S0" build "$root" "$@" -o "$d/exe" --dump=$dumps --dump-dir "$d/0" >"$d/stage0.err" 2>&1 || s0=$?
  # On NO_MAIN roots (`E0108` without `0/lir.txt`), run `stage1 build` without `,lir` so
  # `E0108` matches stage0 before `effects`/`ranks` (e.g. `CHECK-ONLY` roots omitting `main`)
  # and stage1 never tries lowering when stage0 stopped at `E0108`.
  if [ ! -f "$d/0/lir.txt" ] && grep -q '"code":"E0108"' "$d/0/diags.txt" 2>/dev/null; then
    "$S1" build "$root" "$@" -o "$d/exe1" --dump="${dumps%,lir}" --dump-dir "$d/1" >"$d/stage1.err" 2>&1 || s1=$?
  else
    "$S1" check "$root" "$@" --dump=$dumps --dump-dir "$d/1" >"$d/stage1.err" 2>&1 || s1=$?
  fi
  over=0
  if grep -q '"code":"E0902".*"message":"type instance limit ' "$d/0/diags.txt" 2>/dev/null; then over=1; fi
  # stage0's lowering refused the program: its refusal status, no `lir.txt`, and `lower`/`mono`
  # named as the unimplemented stage
  refused=0
  if [ "$s0" -ge 2 ] && [ ! -f "$d/0/lir.txt" ] && grep -qE '^stave: `(lower|mono)` is not implemented yet for this program:' "$d/stage0.err"; then refused=1; fi
  cg_refused=0
  if [ "$s0" = 2 ] && grep -qE '^stave: `(codegen|link)` is not implemented yet for this program:' "$d/stage0.err"; then cg_refused=1; fi
  # stage1 refused a recursion error stage0 reports and stage1 does not word
  rec_refused=0
  if [ "$s1" = 2 ] && [ "$s0" = 1 ] && grep -q '^stave: `recursion` is not implemented yet for this program:' "$d/stage1.err" && [ "$(grep -cE '"code":"E14(02|09)"' "$d/1/diags.txt" 2>/dev/null)" -lt "$(grep -cE '"code":"E14(02|09)"' "$d/0/diags.txt" 2>/dev/null)" ]; then rec_refused=1; : > "$d/rec.refused"; fi
  wcall=0
  if graph_refused "$d" "$s0" "$s1" "$WCALL_LINE"; then wcall=1; fi
  limit=0
  if graph_refused "$d" "$s0" "$s1" "$LIMIT_LINE" && [ "$(grep -o '"code":"E[0-9]*","severity":"error"' "$d/0/diags.txt" 2>/dev/null | sort -u)" = '"code":"E0902","severity":"error"' ]; then limit=1; fi
  inh=0
  if graph_refused "$d" "$s0" "$s1" "$INH_LINE" || graph_refused "$d" "$s0" "$s1" "$BODY_LINE"; then inh=1; : > "$d/inh.refused"; fi
  tc_ref=0
  if graph_refused "$d" "$s0" "$s1" "$SIZE_LINE" || graph_refused "$d" "$s0" "$s1" "$INST_LINE" || graph_refused "$d" "$s0" "$s1" "$LITARG_LINE" || graph_refused "$d" "$s0" "$s1" "$LOOKUP_LINE"; then tc_ref=1; fi
  if [ "$s0" -gt 2 ] || { [ "$s0" = 2 ] && [ "$refused" = 0 ] && [ "$cg_refused" = 0 ]; }; then
    echo "FAIL stage0 exit $s0: $root $* ($(head -c 200 "$d/stage0.err"))"
  elif [ "$s1" -gt 1 ] && [ "$rec_refused" = 0 ] && [ "$wcall" = 0 ] && [ "$limit" = 0 ] && [ "$inh" = 0 ] && [ "$tc_ref" = 0 ] && { [ "$refused" = 0 ] || [ "$s1" != "$s0" ]; }; then
    echo "FAIL stage1 exit $s1: $root $* ($(head -c 200 "$d/stage1.err"))"
  elif [ ! -f "$d/0/tokens.txt" ] || [ ! -f "$d/0/items.txt" ] || [ ! -f "$d/0/ast.txt" ] || [ ! -f "$d/0/strings.txt" ] || [ ! -f "$d/0/names.txt" ] || ! body_dumps 0 || [ ! -f "$d/0/flow.txt" ] || [ ! -f "$d/0/borrow.txt" ] || [ ! -f "$d/0/diags.txt" ]; then
    echo "FAIL no stage0 dump: $root $*"
  elif [ ! -f "$d/1/strings.txt" ] || [ ! -f "$d/1/names.txt" ] || [ ! -f "$d/1/flow.txt" ] || [ ! -f "$d/1/borrow.txt" ] || [ ! -f "$d/1/diags.txt" ]; then
    echo "FAIL no stage1 dump: $root $* ($(head -c 200 "$d/stage1.err"))"
  elif ! cmp -s "$d/0/tokens.txt" "$d/1/tokens.txt"; then
    echo "DIFF tokens $root $* (first: $(cmp "$d/0/tokens.txt" "$d/1/tokens.txt" 2>&1 | head -1))"
  elif ! cmp -s "$d/0/items.txt" "$d/1/items.txt"; then
    echo "DIFF items $root $* (first: $(cmp "$d/0/items.txt" "$d/1/items.txt" 2>&1 | head -1))"
  elif ! cmp -s "$d/0/ast.txt" "$d/1/ast.txt"; then
    echo "DIFF ast $root $* (first: $(cmp "$d/0/ast.txt" "$d/1/ast.txt" 2>&1 | head -1))"
  elif ! cmp -s "$d/0/strings.txt" "$d/1/strings.txt"; then
    echo "DIFF strings $root $* (first: $(cmp "$d/0/strings.txt" "$d/1/strings.txt" 2>&1 | head -1))"
  elif ! cmp -s "$d/0/names.txt" "$d/1/names.txt"; then
    echo "DIFF names $root $* (first: $(cmp "$d/0/names.txt" "$d/1/names.txt" 2>&1 | head -1))"
  elif ! body_dumps 1; then
    echo "FAIL stage1 sigs, kinds, types, mir written past the type budget or missing before it: $root $* ($(grep '^stave: ' "$d/stage1.err" | head -c 200))"
  elif [ "$(has_sigs 0)" != "$(has_sigs 1)" ]; then
    echo "DIFF sigs written by one compiler only: $root $*"
  elif [ -f "$d/0/sigs.txt" ] && ! cmp -s "$d/0/sigs.txt" "$d/1/sigs.txt"; then
    echo "DIFF sigs $root $* (first: $(cmp "$d/0/sigs.txt" "$d/1/sigs.txt" 2>&1 | head -1))"
  elif [ "$over" = 0 ] && ! cmp -s "$d/0/kinds.txt" "$d/1/kinds.txt"; then
    echo "DIFF kinds $root $* (first: $(cmp "$d/0/kinds.txt" "$d/1/kinds.txt" 2>&1 | head -1))"
  elif [ "$over" = 0 ] && [ ! -f "$d/1/types.txt" ]; then
    echo "FAIL no stage1 types: $root $* ($(grep '^stave: ' "$d/stage1.err" | head -c 200))"
  elif [ "$over" = 0 ] && ! types_keyed "$d"; then
    echo "DIFF types $root $* (first: $(head -c 300 "$d/types.diff"))"
  elif [ "$over" = 0 ] && [ ! -f "$d/1/mir.txt" ]; then
    echo "FAIL no stage1 mir: $root $* ($(grep '^stave: ' "$d/stage1.err" | head -c 200))"
  elif [ "$over" = 0 ] && ! mir_keyed "$d"; then
    echo "DIFF mir $root $* (first: $(head -c 300 "$d/mir.diff"))"
  elif ! flow_keyed "$d"; then
    echo "DIFF flow $root $* (first: $(head -c 300 "$d/flow.diff"))"
  elif ! borrow_keyed "$d"; then
    echo "DIFF borrow $root $* (first: $(head -c 300 "$d/borrow.diff"))"
  elif [ "$refused" = 1 ] && ! lir_refused "$d" "$s0" "$s1"; then
    echo "DIFF lir $root $* (first: $(head -c 300 "$d/lir.diff"))"
  elif [ "$refused" = 0 ] && ! grep -q '"severity":"error"' "$d/0/diags.txt" && [ ! -s "$d/0/lir.txt" ]; then
    echo "FAIL no stage0 lir: $root $* ($(head -c 200 "$d/stage0.err"))"
  elif [ -s "$d/0/lir.txt" ] && [ ! -f "$d/1/lir.txt" ]; then
    echo "FAIL no stage1 lir: $root $* ($(grep '^stave: ' "$d/stage1.err" | head -c 200))"
  elif [ -s "$d/0/lir.txt" ] && ! lir_exact "$d"; then
    echo "DIFF lir $root $* (first: $(head -c 300 "$d/lir.diff"))"
  else
    if [ "$over" = 1 ]; then
      echo "0 0 0" > "$d/types.count"
      echo "0 0 0 0 0" > "$d/mir.count"
      sigs="$( [ -f "$d/0/sigs.txt" ] && wc -l < "$d/0/sigs.txt" || echo 0) 0"
    else
      sigs="$(wc -l < "$d/0/sigs.txt") $(wc -l < "$d/0/kinds.txt")"
    fi
    member='^\{"kind":"diagnostic","code":"E0208","severity":"error","message":"'
    lit_dup='^\{"kind":"diagnostic","code":"E0105","severity":"error","message":"field `[^"]*` of `[^"]*` is given twice in one struct literal"'
    { grep -E "$member" "$d/1/diags.txt" || true; } | grep -v '"message":"a pattern of `' > "$d/1/diags.plain" || true
    grep -E "$lit_dup" "$d/1/diags.txt" > "$d/1/diags.lit" || true
    grep -E "$S1_SOME" "$d/1/diags.txt" > "$d/1/diags.rec" || true
    grep -E "$S1_E0702" "$d/1/diags.txt" > "$d/1/diags.w702" || true
    e0904_some "$d/1/diags.txt" > "$d/1/diags.e0904"
    grep -E "$S1_E0005T" "$d/1/diags.txt" > "$d/1/diags.e5t" || true
    e0911_some "$d/1/diags.txt" > "$d/1/diags.e0911"
    # stage0's lines of stage1's codes and shapes, and its member lookup, recursion, E0702,
    # E0904, E0005 `type`, and E0911 lines
    # stage1 also has, in stage0's order and count
    { grep -nE "^\{\"kind\":\"diagnostic\",(\"code\":\"(($S1_CODES)\"|E0005\",\"severity\":\"error\",\"message\":\"(brackets|expression))|$S1_SHAPES)" "$d/0/diags.txt" | grep -vE "$LATER" || true
      grep -nxFf "$d/1/diags.plain" "$d/0/diags.txt" || true
      grep -nxFf "$d/1/diags.lit" "$d/0/diags.txt" || true
      grep -nxFf "$d/1/diags.rec" "$d/0/diags.txt" || true
      grep -nxFf "$d/1/diags.w702" "$d/0/diags.txt" || true
      grep -nxFf "$d/1/diags.e0904" "$d/0/diags.txt" || true
      grep -nxFf "$d/1/diags.e5t" "$d/0/diags.txt" || true
      grep -nxFf "$d/1/diags.e0911" "$d/0/diags.txt" || true
    } | sort -t: -k1,1n | cut -d: -f2- > "$d/0/diags.in"
    errs=$(grep -c '"severity":"error"' "$d/1/diags.txt" || true)
    ours=$(wc -l < "$d/1/diags.txt")
    all=$(wc -l < "$d/0/diags.txt")
    if [ "$over" = 0 ] && grep -q ' error$' "$d/0/mir.txt" && { grep -qE '"code":"E05(0[12345]|1[023])"' "$d/0/diags.in" || grep -qE '"code":"E05(0[12345]|1[023])"' "$d/1/diags.txt"; }; then
      filter_err_diags "$d" "$root"
    fi
    priv='^{"kind":"diagnostic","code":"E0106"'
    grep -v "$priv" "$d/0/diags.in" > "$d/0/diags.rest" || true
    grep -v "$priv" "$d/1/diags.txt" > "$d/1/diags.rest" || true
    rec_extra=$(grep -cvxFf "$d/0/diags.txt" "$d/1/diags.rec" || true)
    rec_ours=$(wc -l < "$d/1/diags.rec")
    rec_all=$(grep -cE "$S1_SOME" "$d/0/diags.txt" || true)
    w702_extra=$(grep -cvxFf "$d/0/diags.txt" "$d/1/diags.w702" || true)
    w702_ours=$(wc -l < "$d/1/diags.w702")
    w702_all=$(grep -cE "$S1_E0702" "$d/0/diags.txt" || true)
    e0904_extra=$(grep -cvxFf "$d/0/diags.txt" "$d/1/diags.e0904" || true)
    e0904_ours=$(wc -l < "$d/1/diags.e0904")
    e0904_all=$(e0904_some "$d/0/diags.txt" | wc -l)
    e5t_extra=$(grep -cvxFf "$d/0/diags.txt" "$d/1/diags.e5t" || true)
    e5t_ours=$(wc -l < "$d/1/diags.e5t")
    e5t_all=$(grep -cE "$S1_E0005T" "$d/0/diags.txt" || true)
    e0911_extra=$(grep -cvxFf "$d/0/diags.txt" "$d/1/diags.e0911" || true)
    e0911_ours=$(wc -l < "$d/1/diags.e0911")
    e0911_all=$(e0911_some "$d/0/diags.txt" | wc -l)
    # (grep prints no count for an empty pattern file)
    mem_ours=0
    if [ -s "$d/1/diags.plain" ]; then mem_ours=$(grep -cxFf "$d/1/diags.plain" "$d/0/diags.txt" || true); fi
    { grep -E "$member" "$d/0/diags.txt" || true; } | grep -v '"message":"a pattern of `' > "$d/0/diags.member" || true
    mem_all=$(wc -l < "$d/0/diags.member")
    grep "$priv" "$d/0/diags.in" > "$d/0/diags.priv" || true
    grep "$priv" "$d/1/diags.txt" > "$d/1/diags.priv" || true
    extra=$(grep -cvxFf "$d/0/diags.priv" "$d/1/diags.priv" || true)
    if [ "$rec_extra" -gt 0 ]; then
      echo "DIFF diags recursion of stage1 not among stage0's: $root $* ($(grep -vxFf "$d/0/diags.txt" "$d/1/diags.rec" | head -1 | head -c 300))"
    elif [ "$w702_extra" -gt 0 ]; then
      echo "DIFF diags E0702 of stage1 not among stage0's: $root $* ($(grep -vxFf "$d/0/diags.txt" "$d/1/diags.w702" | head -1 | head -c 300))"
    elif [ "$e0904_extra" -gt 0 ]; then
      echo "DIFF diags E0904 of stage1 not among stage0's: $root $* ($(grep -vxFf "$d/0/diags.txt" "$d/1/diags.e0904" | head -1 | head -c 300))"
    elif [ "$e5t_extra" -gt 0 ]; then
      echo "DIFF diags E0005 type of stage1 not among stage0's: $root $* ($(grep -vxFf "$d/0/diags.txt" "$d/1/diags.e5t" | head -1 | head -c 300))"
    elif [ "$e0911_extra" -gt 0 ]; then
      echo "DIFF diags E0911 of stage1 not among stage0's: $root $* ($(grep -vxFf "$d/0/diags.txt" "$d/1/diags.e0911" | head -1 | head -c 300))"
    elif ! cmp -s "$d/0/diags.rest" "$d/1/diags.rest"; then
      echo "DIFF diags $root $* (first: $(cmp "$d/0/diags.rest" "$d/1/diags.rest" 2>&1 | head -1))"
    elif [ "$extra" -gt 0 ]; then
      echo "DIFF diags E0106 of stage1 not among stage0's: $root $*"
    elif [ "$s1" -le 1 ] && [ "$s1" != "$([ "$errs" -gt 0 ] && echo 1 || echo 0)" ]; then
      echo "FAIL stage1 exit $s1 with $errs errors: $root $*"
    elif [ "$ours" -gt 0 ] && [ "$ours" = "$all" ] && [ "$s0" != "$s1" ] && [ "$rec_refused" = 0 ] && [ "$wcall" = 0 ] && [ "$limit" = 0 ] && [ "$inh" = 0 ] && [ "$tc_ref" = 0 ]; then
      echo "FAIL exit stage0 $s0 stage1 $s1: $root $*"
    elif ! stats_lines "$d"; then
      echo "DIFF stats $root $* (stage1: $(tr '\n' ';' < "$d/1/stats.m" | head -c 200) stage0: $(tr '\n' ';' < "$d/0/stats.m" | head -c 200))"
    elif ! effects_report "$d" "$deftgt" "$root" "$rel" "$([ "$s0" = "$s1" ] && [ "$ours" = "$all" ] && echo 1 || echo 0)"; then
      echo "DIFF effects $root $* (first: $(diff "$d/eff.o0" "$d/eff.o1" | head -3 | tr '\n' ' ' | head -c 300))"
    else
      # an aarch64 run's `lir` counts go to their own ratchets (DIR/lir-a64.count), not to the
      # default target's columns
      if [ "$deftgt" = 0 ]; then mv "$d/lir.count" "$d/lir-a64.count"; echo "0 0 0 0 0 0" > "$d/lir.count"; fi
      echo "SAME $(wc -l < "$d/0/tokens.txt") $(wc -l < "$d/0/items.txt") $(wc -l < "$d/0/ast.txt") $(wc -l < "$d/0/strings.txt") $(wc -l < "$d/0/names.txt") $ours $sigs $(cat "$d/types.count") $(cat "$d/mir.count") $rec_ours $rec_all $mem_ours $mem_all $(cat "$d/lir.count") $(cat "$d/flow.count") $(cat "$d/borrow.count") $w702_ours $w702_all $e0904_ours $e0904_all $e5t_ours $e5t_all $(cat "$d/stats.count") $(cat "$d/eff.count") $wcall $limit $e0911_ours $e0911_all $tc_ref"
      [ "${STAVE_GATE_KEEP:-}" = 1 ] || rm -f "$d/eff.o0" "$d/eff.o1" "$d/eff.e0" "$d/eff.e1" "$d/eff.e1n" "$d/0/mir.txt" "$d/1/mir.txt" "$d/0/flow.txt" "$d/1/flow.txt" "$d/0/borrow.txt" "$d/1/borrow.txt" "$d/0/lir.txt" "$d/1/lir.txt"
    fi
  fi
  exit 0
fi

mkdir -p "$OUT"
if [ "$STAVE_GOLDEN" != off ] && [ -n "$S1_BIN" ]; then
  :
elif [ "$STAVE_GOLDEN" != off ] && [ ! -d "$ROOT/crates/stave-cli" ]; then
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" "$seed" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
else
  if [ "$PROFILE" = release ]; then cargo build -q --locked --release -p stave-cli; else cargo build -q --locked -p stave-cli; fi
  if [ -z "$S1_BIN" ]; then
    "$S0" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
  fi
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

start=$(date +%s)
xargs -P "$(nproc)" -L 1 sh "$0" --one < "$LIST" > "$OUT/result.txt"
end=$(date +%s)
awk -v c="$CONF" 'NF == 2 && (index($2, c "/simd/") == 1 || index($2, c "/dispatch/") == 1)' "$LIST" > "$OUT/a64-roots.txt"
xargs -P "$(nproc)" -L 1 sh "$0" --a64 < "$OUT/a64-roots.txt" > "$OUT/a64.txt"
a64end=$(date +%s)
if [ "$STAVE_GOLDEN" != off ]; then
  gfail=0
  if grep -v '^SAME' "$OUT/result.txt"; then gfail=1; fi
  if grep -v '^SAME' "$OUT/a64.txt"; then gfail=1; fi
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
  echo "stage1-gate: golden $STAVE_GOLDEN ok ($runs roots, $a64runs a64 roots, $((a64end - start)) s)"
  exit 0
fi
a64same=$(grep -c '^SAME' "$OUT/a64.txt" || true)
a64runs=$(wc -l < "$OUT/a64-roots.txt")
runs=$(wc -l < "$LIST")
same=$(grep -c '^SAME' "$OUT/result.txt" || true)
tlines=$(awk '$1 == "SAME" { s += $2 } END { print s + 0 }' "$OUT/result.txt")
ilines=$(awk '$1 == "SAME" { s += $3 } END { print s + 0 }' "$OUT/result.txt")
alines=$(awk '$1 == "SAME" { s += $4 } END { print s + 0 }' "$OUT/result.txt")
slines=$(awk '$1 == "SAME" { s += $5 } END { print s + 0 }' "$OUT/result.txt")
nlines=$(awk '$1 == "SAME" { s += $6 } END { print s + 0 }' "$OUT/result.txt")
dlines=$(awk '$1 == "SAME" { s += $7 } END { print s + 0 }' "$OUT/result.txt")
glines=$(awk '$1 == "SAME" { s += $8 } END { print s + 0 }' "$OUT/result.txt")
klines=$(awk '$1 == "SAME" { s += $9 } END { print s + 0 }' "$OUT/result.txt")
ylines=$(awk '$1 == "SAME" { s += $10 } END { print s + 0 }' "$OUT/result.txt")
yunk=$(awk '$1 == "SAME" { s += $11 } END { print s + 0 }' "$OUT/result.txt")
yexact=$(awk '$1 == "SAME" { s += $12 } END { print s + 0 }' "$OUT/result.txt")
msec=$(awk '$1 == "SAME" { s += $13 } END { print s + 0 }' "$OUT/result.txt")
munk=$(awk '$1 == "SAME" { s += $14 } END { print s + 0 }' "$OUT/result.txt")
mdrops=$(awk '$1 == "SAME" { s += $15 } END { print s + 0 }' "$OUT/result.txt")
mrunk=$(awk '$1 == "SAME" { s += $16 } END { print s + 0 }' "$OUT/result.txt")
mexact=$(awk '$1 == "SAME" { s += $17 } END { print s + 0 }' "$OUT/result.txt")
rmatch=$(awk '$1 == "SAME" { s += $18 } END { print s + 0 }' "$OUT/result.txt")
rall=$(awk '$1 == "SAME" { s += $19 } END { print s + 0 }' "$OUT/result.txt")
gmatch=$(awk '$1 == "SAME" { s += $20 } END { print s + 0 }' "$OUT/result.txt")
gall=$(awk '$1 == "SAME" { s += $21 } END { print s + 0 }' "$OUT/result.txt")
lfns=$(awk '$1 == "SAME" { s += $22 } END { print s + 0 }' "$OUT/result.txt")
lsame=$(awk '$1 == "SAME" { s += $23 } END { print s + 0 }' "$OUT/result.txt")
lunk=$(awk '$1 == "SAME" { s += $24 } END { print s + 0 }' "$OUT/result.txt")
lexact=$(awk '$1 == "SAME" { s += $25 } END { print s + 0 }' "$OUT/result.txt")
lroots=$(awk '$1 == "SAME" && $22 > 0 { s++ } END { print s + 0 }' "$OUT/result.txt")
lref=$(awk '$1 == "SAME" { s += $26 } END { print s + 0 }' "$OUT/result.txt")
lreftoo=$(awk '$1 == "SAME" { s += $27 } END { print s + 0 }' "$OUT/result.txt")
fsecs=$(awk '$1 == "SAME" { s += $28 } END { print s + 0 }' "$OUT/result.txt")
fexact=$(awk '$1 == "SAME" { s += $29 } END { print s + 0 }' "$OUT/result.txt")
blines=$(awk '$1 == "SAME" { s += $30 } END { print s + 0 }' "$OUT/result.txt")
bexact=$(awk '$1 == "SAME" { s += $31 } END { print s + 0 }' "$OUT/result.txt")
wmatch=$(awk '$1 == "SAME" { s += $32 } END { print s + 0 }' "$OUT/result.txt")
wall=$(awk '$1 == "SAME" { s += $33 } END { print s + 0 }' "$OUT/result.txt")
ematch=$(awk '$1 == "SAME" { s += $34 } END { print s + 0 }' "$OUT/result.txt")
eall=$(awk '$1 == "SAME" { s += $35 } END { print s + 0 }' "$OUT/result.txt")
tmatch=$(awk '$1 == "SAME" { s += $36 } END { print s + 0 }' "$OUT/result.txt")
tall5=$(awk '$1 == "SAME" { s += $37 } END { print s + 0 }' "$OUT/result.txt")
sexact=$(awk '$1 == "SAME" { s += $38 } END { print s + 0 }' "$OUT/result.txt")
fxexact=$(awk '$1 == "SAME" { s += $39 } END { print s + 0 }' "$OUT/result.txt")
fxroots=$(awk '$1 == "SAME" { s += $40 } END { print s + 0 }' "$OUT/result.txt")
fxref=$(awk '$1 == "SAME" { s += $41 } END { print s + 0 }' "$OUT/result.txt")
wref=$(awk '$1 == "SAME" { s += $42 } END { print s + 0 }' "$OUT/result.txt")
lref_cut=$(awk '$1 == "SAME" { s += $43 } END { print s + 0 }' "$OUT/result.txt")
e911match=$(awk '$1 == "SAME" { s += $44 } END { print s + 0 }' "$OUT/result.txt")
e911all=$(awk '$1 == "SAME" { s += $45 } END { print s + 0 }' "$OUT/result.txt")
tcref=$(awk '$1 == "SAME" { s += $46 } END { print s + 0 }' "$OUT/result.txt")
rrefused=$(awk '{ print $1 }' "$LIST" | while read -r n; do [ -f "$OUT/w/$n/rec.refused" ] && echo "$n"; done | wc -l)
irefused=$(awk '{ print $1 }' "$LIST" | while read -r n; do [ -f "$OUT/w/$n/inh.refused" ] && echo "$n"; done | wc -l)
# the `?` records of stage1's `lir` by reason and word, and by reason alone
awk '{ print $1 }' "$LIST" | while read -r n; do cat "$OUT/w/$n/lir.reasons" 2>/dev/null || true; done |
  sort | uniq -c | sort -k1,1nr -k2 > "$OUT/lir-reasons.txt"
lwhy=$(awk '$2 != "run" { c[$2] += $1 } END { for (r in c) print c[r], r }' "$OUT/lir-reasons.txt" | sort -k1,1nr -k2 | awk '{ printf "%s%s %s", (NR == 1 ? "" : ", "), $2, $1 }')
echo "stage1-gate: $same of $runs roots equal (tokens $tlines lines, items $ilines lines, ast $alines lines, strings $slines lines, names $nlines lines, sigs $same roots $glines lines, kinds $same roots $klines lines, types $yexact roots exact, $yunk ? of $ylines lines, mir $mexact roots exact, $munk ? of $msec sections, $mrunk runs ? of $mdrops drops, flow $fexact roots exact $fsecs secs, borrow $bexact roots exact $blines lines, recursion $rmatch of $rall lines, $rrefused refused, E0702 $wmatch of $wall lines, E0904 $ematch of $eall lines, E0005 type $tmatch of $tall5 lines, E0911 $e911match of $e911all lines, member $gmatch of $gall lines, stats $sexact roots exact, effects $fxexact of $fxroots roots exact, $fxref refused where check is stage0's, $wref refused for an unresolved call, $lref_cut refused for an instance past stage0's limits, $irefused refused by the inherited-feature check, $tcref refused by the type checker, lir $lexact of $lroots roots exact, $lsame of $lfns fns equal, $lunk ? (${lwhy:-none}), $lref refused by stage0 and $lreftoo of them by stage1, diags $dlines lines), $((end - start)) s; aarch64 diags $a64same of $a64runs roots equal, $((a64end - end)) s"
# the `lir` counts of the runs for aarch64-linux (`FNS EQUAL ? EXACT`, and the roots with a fn)
read -r afns asame aunk aexact aroots <<EOF
$(awk '$3 == "aarch64-linux" { print $1 }' "$LIST" | while read -r n; do cat "$OUT/w/$n/lir-a64.count" 2>/dev/null || true; done |
  awk '{ f += $1; s += $2; u += $3; e += $4; if ($1 > 0) r++ } END { print f + 0, s + 0, u + 0, e + 0, r + 0 }')
EOF
echo "stage1-gate: lir aarch64-linux: $aexact of $aroots roots exact, $asame of $afns fns equal, $aunk ?"
fail=0
if grep -v '^SAME' "$OUT/result.txt"; then fail=1; fi
if grep '^DIFF' "$OUT/a64.txt"; then fail=1; fi
if [ "$a64same" -lt "$A64_DIAGS_EQUAL_MIN" ]; then echo "stage1-gate: aarch64 diags: $a64same roots equal, fewer than $A64_DIAGS_EQUAL_MIN"; fail=1; fi
if [ "$yexact" -lt "$TYPES_EXACT_MIN" ]; then echo "stage1-gate: types: $yexact roots exact, fewer than $TYPES_EXACT_MIN"; fail=1; fi
yppm=0
if [ "$ylines" -gt 0 ]; then yppm=$(( (yunk * 1000000 + ylines - 1) / ylines )); fi
if [ "$yppm" -gt "$TYPES_UNKNOWN_PPM" ]; then echo "stage1-gate: types: $yunk ? of $ylines lines = $yppm per million, more than $TYPES_UNKNOWN_PPM"; fail=1; fi
if [ "$mexact" -lt "$MIR_EXACT_MIN" ]; then echo "stage1-gate: mir: $mexact roots exact, fewer than $MIR_EXACT_MIN"; fail=1; fi
mppm=0
if [ "$msec" -gt 0 ]; then mppm=$(( (munk * 1000000 + msec - 1) / msec )); fi
if [ "$mppm" -gt "$MIR_UNKNOWN_PPM" ]; then echo "stage1-gate: mir: $munk ? of $msec sections = $mppm per million, more than $MIR_UNKNOWN_PPM"; fail=1; fi
rppm=0
if [ "$mdrops" -gt 0 ]; then rppm=$(( (mrunk * 1000000 + mdrops - 1) / mdrops )); fi
if [ "$rppm" -gt "$MIR_RUNS_UNKNOWN_PPM" ]; then echo "stage1-gate: mir: $mrunk runs ? of $mdrops drops = $rppm per million, more than $MIR_RUNS_UNKNOWN_PPM"; fail=1; fi
if [ "$lsame" != "$lfns" ] || [ "$lunk" != 0 ]; then echo "stage1-gate: lir: $lsame of $lfns fns equal, $lunk ?: every compared lir.txt must be stage0's bytes"; fail=1; fi
if [ "$lsame" -lt "$LIR_EQUAL_MIN" ]; then echo "stage1-gate: lir: $lsame fns with an equal stage1 body, fewer than $LIR_EQUAL_MIN"; fail=1; fi
if [ "$asame" != "$afns" ] || [ "$aunk" != 0 ]; then echo "stage1-gate: lir aarch64-linux: $asame of $afns fns equal, $aunk ?: every compared lir.txt must be stage0's bytes"; fail=1; fi
if [ "$asame" -lt "$LIR_A64_EQUAL_MIN" ]; then echo "stage1-gate: lir aarch64-linux: $asame fns with an equal stage1 body, fewer than $LIR_A64_EQUAL_MIN"; fail=1; fi
# no `?` record in any run, a root that failed included
if [ -s "$OUT/lir-reasons.txt" ]; then echo "stage1-gate: lir: stage1 left records out (target/stage1-gate/lir-reasons.txt): ${lwhy:-run lines only}"; fail=1; fi
if [ "$rmatch" -lt "$REC_MATCH_MIN" ]; then echo "stage1-gate: recursion: $rmatch of stage0's lines, fewer than $REC_MATCH_MIN"; fail=1; fi
if [ "$rrefused" -gt "$REC_REFUSED_MAX" ]; then echo "stage1-gate: recursion: $rrefused roots refused, more than $REC_REFUSED_MAX"; fail=1; fi
if [ "$wmatch" -lt "$E0702_MATCH_MIN" ]; then echo "stage1-gate: E0702: $wmatch of stage0's lines, fewer than $E0702_MATCH_MIN"; fail=1; fi
if [ "$ematch" -lt "$E0904_MATCH_MIN" ]; then echo "stage1-gate: E0904: $ematch of stage0's lines, fewer than $E0904_MATCH_MIN"; fail=1; fi
if [ "$tmatch" -lt "$E0005T_MATCH_MIN" ]; then echo "stage1-gate: E0005 type: $tmatch of stage0's lines, fewer than $E0005T_MATCH_MIN"; fail=1; fi
if [ "$e911match" -lt "$E0911_MATCH_MIN" ]; then echo "stage1-gate: E0911: $e911match of stage0's lines, fewer than $E0911_MATCH_MIN"; fail=1; fi
if [ "$tcref" -gt "$TC_REFUSED_MAX" ]; then echo "stage1-gate: $tcref roots refused by the type checker where stage0 exits 1, more than $TC_REFUSED_MAX"; fail=1; fi
if [ "$gmatch" -lt "$MEMBER_MATCH_MIN" ]; then echo "stage1-gate: member: $gmatch of stage0's lines, fewer than $MEMBER_MATCH_MIN"; fail=1; fi
if [ "$fexact" -lt "$FLOW_EXACT_MIN" ]; then echo "stage1-gate: flow: $fexact roots exact, fewer than $FLOW_EXACT_MIN"; fail=1; fi
if [ "$bexact" -lt "$BORROW_EXACT_MIN" ]; then echo "stage1-gate: borrow: $bexact roots exact, fewer than $BORROW_EXACT_MIN"; fail=1; fi
if [ "$sexact" -lt "$STATS_EXACT_MIN" ]; then echo "stage1-gate: stats: $sexact roots exact, fewer than $STATS_EXACT_MIN"; fail=1; fi
if [ "$lref_cut" -gt "$LIMIT_REFUSED_MAX" ]; then echo "stage1-gate: $lref_cut roots refused for an instance past stage0's limits where E0902 is stage0's only error code, more than $LIMIT_REFUSED_MAX"; fail=1; fi
if [ "$irefused" -gt "$INH_REFUSED_MAX" ]; then echo "stage1-gate: $irefused roots refused by the inherited-feature check where stage0 exits 1, more than $INH_REFUSED_MAX"; fail=1; fi
if [ "$wref" -gt "$WCALL_REFUSED_MAX" ]; then echo "stage1-gate: $wref roots refused for an unresolved call where stage0 exits 1, more than $WCALL_REFUSED_MAX"; fail=1; fi
if [ "$fxref" -gt "$EFFECTS_REFUSED_MAX" ]; then echo "stage1-gate: effects: $fxref roots whose check is stage0's have their report refused, more than $EFFECTS_REFUSED_MAX"; fail=1; fi
if [ "$fxexact" -lt "$EFFECTS_EXACT_MIN" ]; then echo "stage1-gate: effects: $fxexact roots exact, fewer than $EFFECTS_EXACT_MIN"; fail=1; fi
# every root of EFFECTS_OPEN still differs: the list holds no line that is done
for r in $EFFECTS_OPEN; do
  n=$(awk -v r="$ROOT/tests/conformance/$r" '$2 == r && NF == 2 { print $1 }' "$LIST")
  if [ -z "$n" ] || [ ! -f "$OUT/w/$n/eff.open" ]; then
    echo "stage1-gate: effects: $r is in tools/ci-step/stage1-gate-effects-open.txt and its report and exit status are stage0's (or it was not compared): remove its line"
    fail=1
  fi
done
if [ "$fail" = 1 ]; then
  echo "stage1-gate: FAILED" >&2
  exit 1
fi
