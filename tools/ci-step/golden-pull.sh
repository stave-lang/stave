#!/bin/sh
set -eu

allowed() {
  case "$1" in
    *..*) return 1 ;;
    tests/golden/?*) return 0 ;;
    tools/ci-step/dup-baseline*.txt | tools/ci-step/stage1-*-known.txt) return 0 ;;
    *) return 1 ;;
  esac
}

die() {
  echo "golden-pull: $*" >&2
  exit 1
}

apply() {
  [ -f "$1" ] || die "no patch at $1"
  patch=$(CDPATH= cd "$(dirname "$1")" && pwd)/$(basename "$1")
  top=$(git rev-parse --show-toplevel) || die "not in a git checkout"
  if grep -qE '^(new file mode|new mode|old mode|deleted file mode) (120000|160000|100755)$|^(rename|copy) (from|to) ' "$patch"; then
    die "the patch changes a file mode, a link or a name: not applied"
  fi
  numstat=$(git -C "$top" apply --numstat "$patch") || die "cannot read the patch"
  printf '%s\n' "$numstat" | while IFS='	' read -r _ _ path; do
    allowed "$path" || die "the patch writes $path, which is not a golden: not applied"
  done
  sed -n '/^diff --git /q; s/^# /golden-pull: /p' "$patch"
  git -C "$top" apply --index --whitespace=nowarn "$patch" ||
    die "the patch does not apply: it is for the head CI tested; check that out, with no local change to the goldens"
  git -C "$top" diff --cached --stat
}

make_patch() {
  bless=$1
  tree=$2
  out=$3
  base=${4:-}
  mkdir -p "$out"
  out=$(CDPATH= cd "$out" && pwd)
  rm -f "$out/golden-bless.patch" "$out/head" "$out/summary.md"
  [ -z "$(git -C "$tree" status --porcelain)" ] || die "$tree has local changes"
  head=$(git -C "$tree" rev-parse HEAD)
  echo "$head" >"$out/head"
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  : >"$tmp/files"
  if [ -d "$bless" ]; then
    (CDPATH= cd "$bless" && find . -type f | sed 's|^\./||' | LC_ALL=C sort) >"$tmp/found"
  else
    : >"$tmp/found"
  fi
  while IFS= read -r rel; do
    case "$rel" in
      *.part-*.roots | *.part-*.all) continue ;;
      *.part-*) target=${rel%.part-*} ;;
      *) target=$rel ;;
    esac
    allowed "$target" || die "$bless/$rel is not a golden"
    mkdir -p "$tree/$(dirname "$target")"
    if [ "$target" = "$rel" ]; then
      cp "$bless/$rel" "$tree/$target"
    else
      : >"$tmp/rest"
      if [ -f "$tree/$target" ]; then
        LC_ALL=C awk -v pf="$bless/$rel.roots" -v af="$bless/$rel.all" '
          FILENAME == pf { part[$1] = 1; next }
          FILENAME == af { all[$1] = 1; next }
          ($1 in all) && !($1 in part)' "$bless/$rel.roots" "$bless/$rel.all" "$tree/$target" >"$tmp/rest"
      fi
      LC_ALL=C sort "$tmp/rest" "$bless/$rel" >"$tree/$target"
    fi
    echo "$target" >>"$tmp/files"
  done <"$tmp/found"
  stale=""
  if [ -n "$base" ] && ! git -C "$tree" merge-base --is-ancestor "$base" HEAD 2>/dev/null; then
    stale="STALE BASE: the gates tested this head merged onto $base, which it does not contain; rebase on it first or the patch may carry, or miss, changes of the base."
  fi
  LC_ALL=C sort -u "$tmp/files" >"$tmp/uniq"
  while IFS= read -r f; do
    git -C "$tree" add -f -- "$f"
  done <"$tmp/uniq"
  git -C "$tree" -c core.quotepath=off diff --cached --binary --no-renames --no-ext-diff --no-textconv \
    --src-prefix=a/ --dst-prefix=b/ >"$tmp/patch"
  {
    echo "## Golden bless patch"
    echo
    if [ ! -s "$tmp/patch" ]; then
      echo "No golden differs from head $head."
    else
      [ -z "$stale" ] || printf '**%s**\n\n' "$stale"
      echo "Artifact \`golden-bless\`, for head $head: \`tools/ci-step/golden-pull.sh\`. It holds what"
      echo "the failed checks produced, right or wrong: review it."
      echo
      echo "| added | deleted | file |"
      echo "|---:|---:|---|"
      git -C "$tree" -c core.quotepath=off diff --cached --numstat --text --no-renames |
        awk -F'\t' '{ printf "| %s | %s | `%s` |\n", $1, $2, $3 }'
    fi
  } >"$out/summary.md"
  if [ -s "$tmp/patch" ]; then
    {
      [ -z "$stale" ] || echo "# $stale"
      cat "$tmp/patch"
    } >"$out/golden-bless.patch"
  fi
}

pull() {
  command -v gh >/dev/null 2>&1 || die "needs gh"
  arg=${1:-}
  case "$arg" in
    '') arg=$(gh pr view --json number -q .number) || die "no pull request for this branch" ;;
    *[!0-9]*) die "not a run or pull request number: $arg" ;;
  esac
  if [ "${#arg}" -ge 8 ]; then
    run=$arg
  else
    sha=$(gh pr view "$arg" --json headRefOid -q .headRefOid) || die "no pull request $arg"
    run=$(gh run list --workflow check.yml --event pull_request --commit "$sha" --limit 1 \
      --json databaseId -q '.[0].databaseId') || die "cannot list runs"
    [ -n "$run" ] || die "no check run for $sha"
  fi
  dl=$(mktemp -d)
  trap 'rm -rf "$dl"' EXIT
  gh run download "$run" -n golden-bless -D "$dl" ||
    die "run $run has no golden-bless artifact: no golden differed, or its golden-manifest job has not finished"
  if [ -f "$dl/head" ] && [ "$(cat "$dl/head")" != "$(git rev-parse HEAD)" ]; then
    echo "golden-pull: warning: the patch is for head $(cat "$dl/head"), not the one checked out" >&2
  fi
  apply "$dl/golden-bless.patch"
}

case "${1:-}" in
  --apply)
    [ $# -eq 2 ] || die "usage: golden-pull.sh --apply PATCH"
    apply "$2"
    ;;
  --make)
    [ $# -ge 4 ] || die "usage: golden-pull.sh --make BLESS_DIR TREE OUT_DIR [BASE]"
    shift
    make_patch "$@"
    ;;
  -*) die "usage: golden-pull.sh [RUN|PR] | --apply PATCH | --make BLESS_DIR TREE OUT_DIR [BASE]" ;;
  *) pull "$@" ;;
esac
