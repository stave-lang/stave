# The IR text corpus of the stage1 gates, as shell functions (sourced, not run). The caller sets
# ROOT, the repository root.
#
# The roots of the corpus: every package and other `.stv` file below tests/conformance, the bench
# programs, and the stage1 package itself.

# corpus_roots DIR: the roots, one per line (stage1 last). DIR gets `pkgs.txt`, the packages found.
corpus_roots() {
  _conf="$ROOT/tests/conformance"
  find "$_conf" -name stave.toml | sed 's|/stave.toml$||' | LC_ALL=C sort > "$1/pkgs.txt"
  # a package nested in another one is that package's path dependency, not a root
  awk '{ inside = 0; for (i = 1; i <= n; i++) if (index($0, roots[i] "/") == 1) { inside = 1; break }
         if (!inside) { print; roots[++n] = $0 } }' "$1/pkgs.txt"
  find "$_conf" -name '*.stv' | LC_ALL=C sort | awk -v pk="$1/pkgs.txt" '
    BEGIN { while ((getline p < pk) > 0) pkgs[++n] = p }
    { inside = 0; for (i = 1; i <= n; i++) if (index($0, pkgs[i] "/") == 1) { inside = 1; break }
      if (!inside) print }'
  # byte order whatever the locale: the order numbers the roots (stack.sh samples by that number)
  for _b in $(printf '%s\n' "$ROOT"/bench/kernels/* "$ROOT"/bench/simd/* | LC_ALL=C sort); do
    if [ -f "$_b/stave.toml" ] || { [ -f "$_b" ] && [ "${_b%.stv}" != "$_b" ]; }; then echo "$_b"; fi
  done
  echo "$ROOT/compiler"
}

# corpus_norm_root FILE: when STAVE_GOLDEN != off, replaces embedded "$ROOT/" paths in IR text
# with "/stave/" so golden manifests and compiled outputs do not depend on the checkout directory.
corpus_norm_root() {
  [ "${STAVE_GOLDEN:-off}" != off ] || return 0
  [ -n "${ROOT:-}" ] || return 0
  [ -s "$1" ] || return 0
  grep -qF "\"$ROOT/" "$1" || return 0
  awk -v old="\"$ROOT/" -v rep='"/stave/' '{
    out = ""
    s = $0
    while ((i = index(s, old)) > 0) {
      out = out substr(s, 1, i - 1) rep
      s = substr(s, i + length(old))
    }
    print out s
  }' "$1" > "$1.norm" && mv "$1.norm" "$1"
}

# corpus_dump_as LABEL BIN ROOT DIR TARGET MODE FLAGS...: `BIN check ROOT --target TARGET FLAGS
# --dump-dir DIR`, its stderr in DIR/LABEL.err. An exit of 0, 1 (error diagnostics), or 2 (not
# implemented) is expected; any other status prints an `ICE` line (a compiler bug). MODE (`debug`
# or `release`) is only a label of that line.
corpus_dump_as() {
  _label="$1"
  _bin="$2"
  _root="$3"
  _dir="$4"
  _target="$5"
  _mode="$6"
  shift 6
  _status=0
  "$_bin" check "$_root" --target "$_target" "$@" --dump-dir "$_dir" >/dev/null 2>"$_dir/$_label.err" || _status=$?
  case "$_status" in
    0 | 1 | 2)
      for _f in "$_dir/lir.txt" "$_dir/ir.txt" "$_dir/opt.txt"; do
        corpus_norm_root "$_f"
      done
      ;;
    *)
      _why=$({ grep -m1 -E 'internal compiler error|overflowed its stack' "$_dir/$_label.err" || tail -n 3 "$_dir/$_label.err"; } | tr '\n' ' ' | head -c 300)
      echo "ICE $_target $_mode $_root: $_label exit $_status ($_why)"
      ;;
  esac
}

# corpus_dump S0 ROOT DIR TARGET MODE FLAGS...: stage0 shorthand for corpus_dump_as.
corpus_dump() {
  corpus_dump_as stage0 "$@"
}
