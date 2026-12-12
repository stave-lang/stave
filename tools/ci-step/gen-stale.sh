#!/bin/sh
# Generated files are current with their inputs, by search and `sha256sum` (no build): line 2 of
# every file under `*/src/generated/` is `// inputs sha256: PATH=HEX ...`, the SHA-256 of each input
# the generator read (tools/gen-hash). A file whose line is missing, or whose inputs hash
# differently now, is stale: it fails naming the file and the inputs that changed; `run.sh gen`
# rewrites them. `gen-check` rebuilds the generators and compares whole files; this step catches
# an edited input without a rebuild, not an edited generator.
#   tools/ci-step/run.sh gen-stale
set -eu
cd "$(dirname "$0")/../.."
fail=0
n=0
roots=""
[ -d crates ] && roots="$roots crates"
[ -d stage1 ] && roots="$roots stage1"
[ -n "$roots" ] || { echo "gen-stale: no source root found" >&2; exit 1; }
# shellcheck disable=SC2086
files=$(find $roots -path '*/src/generated/*' -type f \( -name '*.rs' -o -name '*.stv' \) | LC_ALL=C sort)
[ -n "$files" ] || { echo "gen-stale: no generated file found" >&2; exit 1; }
for f in $files; do
  n=$((n + 1))
  line=$(sed -n '2p' "$f")
  case "$line" in
    "// inputs sha256: "*) ;;
    *) echo "gen-stale: $f: no inputs line (run \`tools/ci-step/run.sh gen\`)" >&2; fail=1; continue ;;
  esac
  changed=""
  for entry in ${line#"// inputs sha256: "}; do
    path=${entry%%=*}
    want=${entry#*=}
    if [ ! -f "$path" ]; then
      changed="$changed $path (missing)"
      continue
    fi
    have=$(sha256sum "$path" | cut -d' ' -f1)
    [ "$have" = "$want" ] || changed="$changed $path"
  done
  if [ -n "$changed" ]; then
    echo "gen-stale: $f is stale: changed input(s):$changed (run \`tools/ci-step/run.sh gen\`)" >&2
    fail=1
  fi
done
[ "$fail" -eq 0 ] || exit 1
echo "gen-stale: $n generated files current"
