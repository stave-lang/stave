#!/bin/sh
# LANG.md stays within its token budget. The count is pinned to ceil(bytes / 4) of the file:
# deterministic, offline, independent of any vocabulary.
#   tools/ci-step/lang-budget.sh [FILE] [LIMIT]     defaults: LANG.md, 18000
# Prints `FILE: <n> tokens (limit N, <bytes> bytes / 4)`; exits 1 above the limit, 2 on bad input.
set -eu
cd "$(dirname "$0")/../.."
file="${1:-LANG.md}"
limit="${2:-18000}"
case "$limit" in
  ''|*[!0-9]*) echo "lang-budget: limit needs an unsigned integer" >&2; exit 2 ;;
esac
[ -f "$file" ] || { echo "lang-budget: $file: no such file" >&2; exit 2; }
bytes=$(wc -c < "$file" | tr -d ' ')
n=$(( (bytes + 3) / 4 ))
echo "$file: $n tokens (limit $limit, $bytes bytes / 4)"
if [ "$n" -gt "$limit" ]; then
  echo "lang-budget: $file is $((n - limit)) tokens over the limit" >&2
  exit 1
fi
