#!/bin/sh
set -eu

base=${1:-origin/main}
head=${2:-HEAD}
budget=${GOLDEN_ADD_BUDGET:-1000}
case "$budget" in
  '' | *[!0-9]*)
    echo "golden-churn: GOLDEN_ADD_BUDGET is not a number: $budget" >&2
    exit 2
    ;;
esac
top=$(git rev-parse --show-toplevel) || exit 2
mb=$(git -C "$top" merge-base "$base" "$head") || {
  echo "golden-churn: no merge base of $base and $head (a shallow clone?)" >&2
  exit 2
}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git -C "$top" -c core.quotepath=off diff --numstat --text -M "$mb" "$head" -- \
  tests/golden 'tools/ci-step/*baseline*.txt' >"$tmp/numstat" || exit 2
tab=$(printf '\t')
LC_ALL=C sort -t "$tab" -k1,1nr -k2,2nr -k3,3 "$tmp/numstat" >"$tmp/sorted" || exit 2
added=$(awk -F'\t' '{ n += $1 } END { print n + 0 }' "$tmp/sorted")
deleted=$(awk -F'\t' '{ n += $2 } END { print n + 0 }' "$tmp/sorted")
files=$(($(wc -l <"$tmp/sorted")))

echo "## Golden churn"
echo
echo "$added lines added, $deleted deleted ($((added + deleted)) changed) in $files files; budget: $budget added."
if [ "$files" != 0 ]; then
  echo
  echo "| added | deleted | file |"
  echo "|---:|---:|---|"
  awk -F'\t' 'NR <= 300 { printf "| %s | %s | `%s` |\n", $1, $2, $3 }' "$tmp/sorted"
  if [ "$files" -gt 300 ]; then
    echo
    echo "$((files - 300)) more files with fewer added lines not shown."
  fi
fi
if [ "$added" -gt "$budget" ]; then
  echo
  if [ "${GOLDEN_BULK:-0}" = 1 ]; then
    echo "Over budget, allowed as a bulk change."
  else
    echo "**Over budget.** Make the goldens smaller, or, for a change that must rewrite many of them, label the pull request \`golden-bulk\`."
    exit 1
  fi
fi
