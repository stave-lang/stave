# Gate of the x86-64 fn code: the fn core and every op lowering that plugs into it, sourced by
# stage1-be-gate.sh. For every corpus text T.txt of x86_64-linux in debug (`ir`) and release
# (`opt`) mode, and every text of the tracked set tools/ci-step/be-gate/x64fn-texts/*.ir
# (hand-written fns that reach the core's paths the corpus does not), it compares, fn by fn, the
# code stage0 generates with the code stage1 generates:
#   T.fns      stage0's per-fn text of the image `stave ir build T.txt` is about to link (the
#              ignored stave-driver test `fns_dump`; a text stage0 does not build has none and
#              is not compared)
#   T.s1.fns   `betool fns T.txt`
#
# The per-fn text. ASCII, one record per line, one space between fields; numbers, STR, and HEX
# as in contracts/obj-input.md. `fns 1`, then per fn with a body, by ascending FuncId:
#   fn ID LEN                           the fn's code has LEN bytes
#   needs TOKEN...                      stage0's text only: what the fn asks of the generator
#   hex HEX                             the code, 64 bytes per line
#   reloc OFFSET KIND ROLE ADDEND       in the order held; KIND `x86_pc32` or `abs64`
#   row OFFSET FILE LINE COLUMN         line rows in the order held
#   stack FRAME TRAPS                   the fn's stack use: frame bytes, and 0 or 1: it may trap
# then `end`. In stage1's text a fn the generator does not lower yet is the one line
#   fn ID unsupported ENTRY             ENTRY (STR): the entry that is not built, `ops.int_bin`
# and one the generator refuses is `fn ID fault TEXT`.
#
# ROLE. A relocation names its target by the role of the symbol, never by its name or id, so a
# fn's record needs no symbol table and compares without the module level. Every printer of
# this text (stage0's test, `betool fns`, a later unit's) spells the roles so:
#   fn.F  str.S  static.K               fn F (a FuncId), string row S, static K
#   trap                                the trap fallback of a module without `runtime.panic.trap`
#                                       (with it, traps call that fn: `fn.F`)
#   main  signal  thread                `__stave_main`, `__stave_signal`, `__stave_thread_start`
#   site_table  pc_table  stack_table  reserve_table
#   fma32  fma64  ctab.K                the software `fma` routines; `compress` table K
# FILE is the FileId the image gives the site's file: a path splits at its last `/` into
# directory and name (no `/`: directory `.`), an equal (directory, name) pair is one file
# (`a.stv` and `./a.stv` are), and files are numbered from 0 by first use in site row order.
#
# TOKEN: what a fn asks of the generator, each landed by one unit:
#   an op spelling of the IR text      every instruction op and terminator the fn holds (`add`,
#                                       `call`, `cbr`, `vec.load`), an intrinsic as
#                                       `intrinsic.NAME`
#   vec                                 a value, param, or return type of the fn is a vector or
#                                       mask type, or a type that may hold a mask
#   kmode                               `vec`, in a fn compiled for the AVX-512 set
#   release                             the text is a release one
#   reserve                             the fn probes a reserve-table slot at entry
#
# Progress. The landed tokens are the union of tools/ci-step/be-gate/ops-UNIT.txt, one file per
# unit, which only that unit edits (be-gate/lib.sh). A fn is compared when every token of its
# `needs` is landed: its record in T.s1.fns must then equal stage0's (the `needs` line apart),
# and an `unsupported` mark or any difference fails the gate. A fn with a token that is not
# landed is not yet supported: its stage1 record is not judged. The gate prints
#   stage1-be-gate: x64fn: N compared, M equal, K not yet supported
# and the tokens most fns wait for. It fails when stage0's dump did not run, when nothing was
# compared, when N is below the largest `floor` of the ops files, or when fewer texts have a
# T.fns than the floors here: all only rise. A unit that lands adds its tokens and its `floor`
# (the N it reached) to its own ops file.
. "$ROOT/tools/ci-step/be-gate/lib.sh"
# texts stage0 builds: the corpus (as the unit `obj` counts them), and the tracked set
x64fn_floor_corpus=1015
x64fn_floor_set=18
x64fn_dir="$OUT/x64fn"
rm -rf "$x64fn_dir"
mkdir -p "$x64fn_dir/set"
{ echo '#'; be_landed; } > "$x64fn_dir/landed.txt"
# IN, stage0's text, stage1's text per line
{
  corpus_texts x86_64-linux debug ir
  corpus_texts x86_64-linux release opt
} | sed 's/\(.*\)\.txt$/\1.txt \1.fns \1.s1.fns/' > "$x64fn_dir/texts.txt"
x64fn_ncorpus=$(wc -l < "$x64fn_dir/texts.txt")
for x64fn_f in "$ROOT"/tools/ci-step/be-gate/x64fn-texts/*.ir; do
  [ -f "$x64fn_f" ] || continue
  x64fn_b="$x64fn_dir/set/$(basename "$x64fn_f" .ir)"
  echo "$x64fn_f $x64fn_b.fns $x64fn_b.s1.fns" >> "$x64fn_dir/texts.txt"
done
cut -d' ' -f1,2 "$x64fn_dir/texts.txt" > "$x64fn_dir/dump.txt"
cut -d' ' -f2,3 "$x64fn_dir/texts.txt" | xargs rm -f
if ! STAVE_FNS_LIST="$x64fn_dir/dump.txt" cargo test -q --locked -p stave-driver --lib fns_dump -- --ignored \
  > "$x64fn_dir/dump.log" 2>&1; then
  tail -n 20 "$x64fn_dir/dump.log"
  echo "stage1-be-gate: x64fn: stage0's dump did not run"
  fail=1
fi
xargs -P "$(nproc)" -L 1 sh -c '
  [ -f "$4" ] || exit 0
  timeout 300 "$0" fns "$3" > "$5" 2> "$5.err" || true
  awk -f "$1" "$2" "$4" "$5" > "$5.cmp" 2>&1 || echo "diff $4: the comparison failed" >> "$5.cmp"' \
  "$BETOOL" "$ROOT/tools/ci-step/be-gate/x64fn.awk" "$x64fn_dir/landed.txt" < "$x64fn_dir/texts.txt" || true
x64fn_have=0
x64fn_have_set=0
: > "$x64fn_dir/all.cmp"
x64fn_k=0
while read -r x64fn_in x64fn_s0 x64fn_s1; do
  x64fn_k=$((x64fn_k + 1))
  [ -f "$x64fn_s0" ] || continue
  if [ "$x64fn_k" -le "$x64fn_ncorpus" ]; then x64fn_have=$((x64fn_have + 1)); else x64fn_have_set=$((x64fn_have_set + 1)); fi
  if [ -f "$x64fn_s1.cmp" ]; then
    cat "$x64fn_s1.cmp" >> "$x64fn_dir/all.cmp"
  else
    echo "diff $x64fn_s0: not compared" >> "$x64fn_dir/all.cmp"
  fi
done < "$x64fn_dir/texts.txt"
x64fn_sum=$(awk '$1 == "sum" { c += $2; e += $3; w += $4 } END { print c + 0, e + 0, w + 0 }' "$x64fn_dir/all.cmp")
x64fn_n=${x64fn_sum%% *}
x64fn_rest=${x64fn_sum#* }
x64fn_eq=${x64fn_rest%% *}
x64fn_wait=${x64fn_rest#* }
x64fn_diffs=$(grep -c '^diff ' "$x64fn_dir/all.cmp" || true)
grep '^diff ' "$x64fn_dir/all.cmp" | head -n 40 || true
echo "stage1-be-gate: x64fn: $x64fn_n compared, $x64fn_eq equal, $x64fn_wait not yet supported ($x64fn_have corpus texts, $x64fn_have_set of the set; $(($(wc -l < "$x64fn_dir/landed.txt") - 1)) tokens landed)"
echo "stage1-be-gate: x64fn: fns waiting, by token: $(awk '$1 == "miss" { m[$2] += $3 } END { for (t in m) print m[t], t }' "$x64fn_dir/all.cmp" | sort -k1,1nr -k2 | head -n 12 | awk '{ printf "%s %s; ", $2, $1 }')"
if [ "$x64fn_diffs" != 0 ] || [ "$x64fn_n" != "$x64fn_eq" ]; then
  echo "stage1-be-gate: x64fn: $x64fn_diffs differences"
  fail=1
fi
x64fn_floor=$(be_floor)
if [ "$x64fn_n" = 0 ] || [ "$x64fn_n" -lt "$x64fn_floor" ]; then
  echo "stage1-be-gate: x64fn: $x64fn_n compared, the floor is $x64fn_floor (and nothing compared is no pass)"
  fail=1
fi
if [ "$x64fn_have" -lt "$x64fn_floor_corpus" ] || [ "$x64fn_have_set" -lt "$x64fn_floor_set" ]; then
  echo "stage1-be-gate: x64fn: stage0 built $x64fn_have corpus texts and $x64fn_have_set of the set, the floors are $x64fn_floor_corpus and $x64fn_floor_set"
  fail=1
fi
