#!/bin/sh
# Content key of the stage1 binary B: sha256 over the pinned seed's hash, every file of the
# packages `compiler` builds from (its path dependencies, transitively), `std/`, and `runtime/`.
# Files are hashed directly, so the key does not need `.git`. Packages the compiler does not
# import (a64, betool, irmut, the gpu_* ones, daemon) are not inputs of B.
#
#   tools/ci-step/stage1-key.sh              the key of B, 64 hex digits on stdout
#   tools/ci-step/stage1-key.sh tool PKG     the key of the binary B builds from PKG (a path
#                                            below the repository root, e.g. compiler/betool):
#                                            B's key plus every file of PKG's package closure
set -eu
cd "$(dirname "$0")/../.."
ROOT="$PWD"
PIN=tools/seed/SEED
# Bump when the way B is built (flags, mode) or this hashing changes.
SCHEME=1

pin_sha=$(sed -n 's/^sha256 //p' "$PIN" | head -n 1)
case "$pin_sha" in '' | *[!0-9a-f]*) echo "stage1-key: $PIN has no sha256" >&2; exit 1 ;; esac

# deps_of DIR: the package directories (relative to the root) DIR's stave.toml names by `path`.
deps_of() {
  sed -n 's/.*path *= *"\([^"]*\)".*/\1/p' "$1/stave.toml" | while read -r rel; do
    (cd "$1/$rel" && pwd -P) | sed "s|^$ROOT/||"
  done
}

# closure DIR...: DIR... and every package they depend on, sorted, one per line.
closure() {
  seen=""
  todo="$*"
  while :; do
    set -- $todo
    [ $# -gt 0 ] || break
    d="$1"
    shift
    todo="$*"
    case " $seen " in *" $d "*) continue ;; esac
    seen="$seen $d"
    [ -f "$d/stave.toml" ] || { echo "stage1-key: $d has no stave.toml" >&2; exit 1; }
    todo="$todo $(deps_of "$d" | tr '\n' ' ')"
  done
  printf '%s\n' $seen | LC_ALL=C sort
}

# hash_dirs DIR...: sha256 of every file of the packages, a nested package left to its own entry.
hash_dirs() {
  for d in "$@"; do
    find "$d" -mindepth 1 -type d -exec test -e '{}/stave.toml' ';' -prune -o -type f -print
  done | LC_ALL=C sort | while read -r f; do sha256sum "$f"; done
}

if [ $# -eq 0 ]; then
  pkgs=$(closure compiler)
  # shellcheck disable=SC2086
  { echo "scheme $SCHEME"; echo "seed $pin_sha"; hash_dirs $pkgs; hash_dirs std runtime; } | sha256sum | cut -d' ' -f1
elif [ "$1" = tool ] && [ $# -eq 2 ]; then
  b=$(sh "$0")
  pkgs=$(closure "$2")
  # shellcheck disable=SC2086
  { echo "tool $2"; echo "b $b"; hash_dirs $pkgs; } | sha256sum | cut -d' ' -f1
else
  echo "usage: stage1-key.sh [tool PKG]" >&2
  exit 2
fi
