# Shell shared by the gates of the code generator units (`x64mod`, `x64fn`): sourced by a unit's
# script, which runs in the driver's shell (ROOT, OUT, S0, BETOOL, TARGETS, run_units, u, fail,
# corpus_texts). Every name here starts with `be_`.

# be_objin TARGET MODE LEVEL: stage0's link input text (contracts/obj-input.md) of every corpus
# text T.txt of that target, mode, and level, as T.objin next to it: the image `stave ir build
# T.txt` links, written by the ignored stave-driver test `objin_dump`. A text stage0 does not
# build (no `main`, or a lowering it has not) gets no T.objin. The texts are made once per
# driver run: not again for a second call, and not when the unit `obj`, which writes the same
# files for every target and mode, ran earlier in this run.
be_objin_made=""
be_objin() {
  case " $be_objin_made " in *" $1-$2 "*) return 0 ;; esac
  be_objin_made="$be_objin_made $1-$2"
  for be_u in $run_units; do
    if [ "$be_u" = "$u" ]; then break; fi
    if [ "$be_u" = obj ]; then return 0; fi
  done
  mkdir -p "$OUT/cg"
  corpus_texts "$1" "$2" "$3" | sed 's/\(.*\)\.txt$/\1.txt \1.objin/' > "$OUT/cg/objin-$1-$2.txt"
  if ! STAVE_OBJIN_LIST="$OUT/cg/objin-$1-$2.txt" cargo test -q --locked -p stave-driver --lib objin_dump -- --ignored \
    > "$OUT/cg/objin-$1-$2.log" 2>&1; then
    tail -n 20 "$OUT/cg/objin-$1-$2.log"
    fail=1
  fi
}

# The landed lowerings. A unit of the code generator lists what it lowers in its own file
# tools/ci-step/be-gate/ops-UNIT.txt, the only file it adds for this: one token per line (the
# tokens: be-gate/x64fn.sh), `#` comment lines, and one line `floor N`: the number of fns the
# gate `x64fn` compared when the unit landed.
#
# be_landed: the tokens of every such file, sorted, each once.
be_landed() {
  cat "$ROOT"/tools/ci-step/be-gate/ops-*.txt 2>/dev/null | grep -v -e '^#' -e '^$' -e '^floor ' | sort -u
}

# be_floor: the largest `floor` of those files (0 with none): landing a unit only adds fns to
# the compared ones, so every unit's floor holds from then on.
be_floor() {
  cat "$ROOT"/tools/ci-step/be-gate/ops-*.txt 2>/dev/null | awk '$1 == "floor" && $2 + 0 > m { m = $2 + 0 } END { print m + 0 }'
}
