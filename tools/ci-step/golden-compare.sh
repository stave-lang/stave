#!/bin/sh
# Prints a markdown summary of how the manifest dir HEAD_DIR differs from BASE_DIR, one row per
# file (GATE/NAME). `*.sha` and `*.items` files are "KEY SHA256 BYTES" lines compared by key;
# other files are text compared by line. Minimal: counts and a few keys per file, no grouping.
#   tools/ci-step/golden-compare.sh BASE_DIR HEAD_DIR
# Exit: 0 whatever differs, 2 on a usage error.
set -eu

if [ $# -ne 2 ] || [ ! -d "$2" ]; then
  echo "usage: golden-compare.sh BASE_DIR HEAD_DIR (HEAD_DIR must exist)" >&2
  exit 2
fi
BASE="$1"
HEAD="$2"
SAMPLE="${GOLDEN_COMPARE_SAMPLE:-10}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

list() {
  if [ -d "$1" ]; then
    (cd "$1" && find . -type f | sed 's|^\./||' | LC_ALL=C sort)
  fi
}
list "$BASE" > "$tmp/base.list"
list "$HEAD" > "$tmp/head.list"
LC_ALL=C sort -u "$tmp/base.list" "$tmp/head.list" > "$tmp/all.list"

if [ ! -s "$tmp/base.list" ]; then
  echo "No base manifest: every file below is new."
  echo
fi

same=0
: > "$tmp/rows"
: > "$tmp/keys"
while IFS= read -r f; do
  [ -n "$f" ] || continue
  b="$BASE/$f"
  h="$HEAD/$f"
  if [ -f "$b" ] && [ -f "$h" ] && cmp -s "$b" "$h"; then
    same=$((same + 1))
    continue
  fi
  [ -f "$b" ] || b=/dev/null
  [ -f "$h" ] || h=/dev/null
  state=changed
  [ "$b" != /dev/null ] || state=new
  [ "$h" != /dev/null ] || state=gone
  case "$f" in
    *.sha | *.items)
      LC_ALL=C awk -v f="$f" -v st="$state" -v sample="$SAMPLE" -v keys="$tmp/keys" '
        NR == FNR { old[$1] = $2 " " $3; nb++; next }
        {
          nh++
          seen[$1] = 1
          if (!($1 in old)) { add++; if (ks < sample) { kl[++ks] = "+ " $1 } }
          else if (old[$1] != $2 " " $3) { chg++; if (ks < sample) { kl[++ks] = "~ " $1 } }
        }
        END {
          for (k in old) if (!(k in seen)) { rem++; if (ks < sample) kl[++ks] = "- " k }
          printf "| `%s` | %s | %d | %d | %d | %d | %d |\n", f, st, nb, nh, chg, add, rem
          for (i = 1; i <= ks; i++) printf "%s: %s\n", f, kl[i] >> keys
        }' "$b" "$h" >> "$tmp/rows"
      ;;
    *)
      nb=$(wc -l < "$b")
      nh=$(wc -l < "$h")
      d=$(diff "$b" "$h" | grep -c '^[<>]' || true)
      printf '| `%s` | %s | %d | %d | %d lines | | |\n' "$f" "$state" "$nb" "$nh" "$d" >> "$tmp/rows"
      ;;
  esac
done < "$tmp/all.list"

if [ ! -s "$tmp/rows" ]; then
  echo "Golden manifests: no difference ($same files equal)."
  exit 0
fi
echo "Golden manifests: $(wc -l < "$tmp/rows" | tr -d ' ') files differ, $same equal."
echo
echo "| file | state | base | head | changed | added | removed |"
echo "|---|---|---:|---:|---:|---:|---:|"
cat "$tmp/rows"
if [ -s "$tmp/keys" ]; then
  echo
  echo "<details><summary>First keys per file (~ changed, + added, - removed)</summary>"
  echo
  echo '```'
  cat "$tmp/keys"
  echo '```'
  echo "</details>"
fi
exit 0
