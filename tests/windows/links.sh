#!/bin/sh
set -eu
[ $# -eq 2 ] || { echo "usage: links.sh x86_64-windows|aarch64-windows OUT" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
case "$1" in
  x86_64-windows) machine=IMAGE_FILE_MACHINE_AMD64; banned='\b(syscall|sysenter|int[[:space:]]+\$?0x2e)\b' ;;
  aarch64-windows) machine=IMAGE_FILE_MACHINE_ARM64; banned='\b(svc|[xw]18)\b' ;;
  *) echo "links.sh: no such target: $1" >&2; exit 2 ;;
esac
out=$2
oldest=10.0.17763
find_tool() {
  for cand in "$1" "$1-19" "$1-18"; do
    if command -v "$cand" > /dev/null 2>&1; then command -v "$cand"; return 0; fi
  done
  echo "links.sh: missing tool: $1" >&2
  exit 1
}
readobj=$(find_tool llvm-readobj)
objdump=$(find_tool llvm-objdump)
awk -F '\t' -v oldest="$oldest" '
  function part(v, k, a, n) { n = split(v, a, "."); return k <= n ? a[k] + 0 : 0 }
  NF != 3 || $3 !~ /^[0-9.]+$/ { print "imports.tsv wants NAME, DLL and the oldest version, with tabs: " $0; bad = 1; next }
  { for (k = 1; k <= 3; k++) {
      if (part($3, k) < part(oldest, k)) break
      if (part($3, k) > part(oldest, k)) { print "imports.tsv: " $1 " is newer than " oldest; bad = 1; break }
    } }
  END { exit bad }
' "$here/imports.tsv"
count=0
bad=0
fail() {
  echo "$1: $2"
  bad=1
}
info=$(mktemp)
code=$(mktemp)
trap 'rm -f "$info" "$code"' EXIT
for exe in "$out"/*/*.exe; do
  [ -f "$exe" ] || continue
  count=$((count + 1))
  name=${exe#"$out"/}
  "$readobj" --file-headers --coff-imports "$exe" > "$info"
  for want in "Machine: $machine" "Subsystem: IMAGE_SUBSYSTEM_WINDOWS_CUI" IMAGE_DLL_CHARACTERISTICS_DYNAMIC_BASE IMAGE_DLL_CHARACTERISTICS_NX_COMPAT IMAGE_DLL_CHARACTERISTICS_HIGH_ENTROPY_VA; do
    grep -qF "$want" "$info" || fail "$name" "no $want"
  done
  reserve=$(sed -n 's/^ *SizeOfStackReserve: //p' "$info")
  commit=$(sed -n 's/^ *SizeOfStackCommit: //p' "$info")
  [ -n "$reserve" ] && [ "$reserve" = "$commit" ] || fail "$name" "stack of $reserve bytes, $commit committed"
  missing=$(awk -F '\t' '
    FNR == NR { known[tolower($2) " " $1] = 1; next }
    /^Import \{/ { inside = 1 }
    inside && /^  Name: / { dll = tolower(substr($0, 9)) }
    inside && /^  Symbol: / { split($0, w, " "); if (!((dll " " w[2]) in known) && !((dll " *") in known)) printf "%s of %s; ", w[2], dll }
  ' "$here/imports.tsv" "$info")
  [ -z "$missing" ] || fail "$name" "not in imports.tsv: $missing"
  "$objdump" -d --no-show-raw-insn "$exe" > "$code"
  grep -qE '^[[:space:]]*[0-9a-f]+:[[:space:]]+(ret|retq)$' "$code" || fail "$name" "its code could not be read"
  if grep -m 3 -E "$banned" "$code"; then fail "$name" "uses an instruction or a register that belongs to the system"; fi
done
echo "$count programs looked at"
[ "$count" -gt 0 ] && [ "$bad" -eq 0 ]
