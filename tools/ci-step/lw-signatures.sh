#!/bin/sh
# The signatures of stage1's lowering that more than one file relies on, one per line as
# `FILE: SOURCE LINE` (leading space, a fn's ` {`, and a field's `,` cut), sorted: every `pub fn`
# of `stage1/src/lw*.stv`, `mono.stv`, and `dump_lir.stv` (each module's private state file,
# `lw_<mod>_st.stv`, left out), and every `pub const` and pub field of the shared state (`lw.stv`,
# `lw_fn_st.stv`, `lw_build_st.stv`, `lw_job_st.stv`, `lw_known.stv`).
#   tools/ci-step/lw-signatures.sh           prints them
#   tools/ci-step/lw-signatures.sh --write   rewrites tools/ci-step/lw-signatures.txt
# `lw-signatures.txt` is the list that only grows: `stage1-rules` fails when a line of it is not
# among the lines printed here, so a signature, an op or reason number, or a field's type that
# changes shows as a removed line of that file in the same change. New signatures are added to
# it with `--write`. A line is keyed by its file, not by its struct or impl: a field moved from
# one struct to another inside one file leaves its line as it is, and is not seen here.
set -eu
cd "$(dirname "$0")/../.."
list() {
  for f in compiler/src/lw.stv compiler/src/lw_*.stv compiler/src/mono.stv compiler/src/dump_lir.stv; do
    case "$f" in
      compiler/src/lw.stv|compiler/src/lw_fn_st.stv|compiler/src/lw_build_st.stv|compiler/src/lw_job_st.stv|compiler/src/lw_known.stv) all=1 ;;
      *_st.stv) continue ;;
      *) all=0 ;;
    esac
    awk -v f="${f#compiler/src/}" -v all="$all" '
      { l = $0; sub(/^[ \t]+/, "", l) }
      l ~ /^pub fn / { sub(/ \{$/, "", l); print f ": " l; next }
      all == 1 && (l ~ /^pub const / || l ~ /^pub [a-z_0-9]+: /) { sub(/,$/, "", l); print f ": " l }' "$f"
  done | LC_ALL=C sort
}
if [ "${1:-}" = "--write" ]; then
  {
    echo '# The signatures of stage1 lowering that may not change (tools/ci-step/lw-signatures.sh).'
    list
  } > tools/ci-step/lw-signatures.txt
else
  list
fi
