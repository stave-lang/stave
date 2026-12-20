#!/bin/sh
# The seed: the stage1 binary every build starts from once the Rust compiler is gone. The rule
# this script enforces: the seed is the one file whose SHA-256 and size `tools/seed/SEED` names
# (never a binary in git), and stage1 is a fixed point of the tree that ships with it: the seed
# builds stage1 into A, A into B, B into C, and B and C are the same bytes (A may differ from B
# when the seed is older than the tree's code generation). A new seed is B of a chain from the old
# one over the committed tree it ships with, and CI re-derives it.
#
#   tools/ci-step/run.sh seed fetch
#       Prints the path of the pinned seed on stdout (all else on stderr). Downloads the `url` of
#       the pin into $XDG_CACHE_HOME/stave/seed/<sha256> (else $HOME/.cache/...) unless a file of
#       that name with the pinned hash is there; the download must have the pinned `xz-sha256`,
#       and the unpacked file the pinned `sha256` and `bytes`. STAVE_SEED=FILE uses that file
#       instead (offline and host runs), held to the same hash and size.
#   tools/ci-step/run.sh seed verify [release] [debug]
#       The fixed point above, once per named mode (default: both). Prints the size and sha256 of B.
#       B is cached by content key (tools/ci-step/stage1-key.sh) under <cache>/stave/b/<key>/B,
#       where <cache> is $XDG_CACHE_HOME or $HOME/.cache: a hit copies B to target/seed/verify/
#       release/B and skips the seed and the three builds, since only a verified B is stored.
#       `B.verified` beside it names the key and sha256 of B: a gate that finds its own tree's
#       key there may rely on B == C.
#       STAVE_B_REVERIFY=1 builds anyway and requires the bytes to equal a cached B.
#   tools/ci-step/run.sh seed tools
#       betool and irmut, built by the verified release B into target/seed/verify/release/ and
#       cached under <cache>/stave/tools/<key>/ by their own keys.
#   tools/ci-step/run.sh seed cached-b KEY OUT
#       Copies the cached B of KEY to OUT; exit 1 when there is none.
#   tools/ci-step/run.sh seed make --tag TAG [--from stage0|FILE] [--ddc]
#       Maker (host): builds the fixed point of the committed tree starting from the pinned seed
#       (`--from FILE`: another stage1 binary; `--from stage0`: the Rust compiler built from this
#       tree) as start -> A -> B -> C, requires B == C, writes target/seed/make/ with the xz
#       (stave-seed-x86_64-linux-<sha8>.xz, to be uploaded as the asset of release TAG) and
#       rewrites tools/seed/SEED for B. `--ddc` also builds stage0's chain (stage0 -> D0 -> D1 ->
#       D2) and requires D1 == D2 == B: two compilers with no common ancestor give the same seed.
#   tools/ci-step/run.sh seed verify-rotation
#       When tools/seed/SEED differs from the one at $STAVE_SEED_BASE (default origin/main): its
#       `parent` is the old pin, its `source` commit holds the same stage1/, std/, runtime/ as
#       HEAD, and old seed -> A -> B gives B byte-equal to the new seed. Unchanged pin: nothing to
#       do. No pin at the base: the pin must have no parent.
#
# tools/seed/SEED: lines `KEY VALUE` (other lines are ignored):
#   format 1
#   target x86_64-linux      the target the binary runs on
#   mode release             the build mode of the binary
#   sha256 HEX64             of the uncompressed ELF
#   bytes N                  its size
#   xz-sha256 HEX64         of the downloaded .xz
#   url URL                  the .xz (https, or file for a local copy)
#   source HEX40             commit whose stage1/, std/, runtime/ the seed was built from
#   parent HEX64|none        sha256 of the seed that built it (none: built by stage0)
#   ddc HEX40|none           stage0 commit that rebuilt the same source to the same bytes
#   ddc-seed HEX64|none      sha256 of the seed that rebuild covered
# Env: STAVE_B_REVERIFY, STAVE_SEED, STAVE_SEED_BASE, STAVE_SEED_REPO (default stave-lang/stave: the release host of
# `make`'s url), STAVE_SEED_SOURCE (40-hex commit SHA when `make` runs without git),
# XDG_CACHE_HOME. Exit: 0 ok, 1 a check failed, 2 bad command line.
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
PIN=tools/seed/SEED
OUT="$ROOT/target/seed"
TMP=""
trap 'if [ -n "$TMP" ]; then rm -rf "$TMP"; fi' EXIT

usage() {
  echo "usage: seed.sh fetch|verify [release] [debug]|tools|cached-b KEY OUT|make --tag TAG [--from stage0|FILE] [--ddc]|verify-rotation" >&2
  exit 2
}
die() {
  echo "seed: $*" >&2
  exit 1
}

# is_hex VALUE LENGTH: VALUE is LENGTH lower-case hex digits.
is_hex() {
  case "$1" in '' | *[!0-9a-f]*) return 1 ;; esac
  [ "${#1}" -eq "$2" ]
}
sha_of() { sha256sum "$1" | cut -d' ' -f1; }
size_of() { wc -c <"$1" | tr -d ' \t'; }
short() { printf '%.8s' "$1"; }
# get KEY FILE: the value of the first `KEY VALUE` line.
get() { sed -n "s/^$1 //p" "$2" | head -n 1; }

# load_pin FILE: the fields of a pin file in p_*, each checked.
load_pin() {
  [ -f "$1" ] || die "$1: no such file"
  p_format=$(get format "$1")
  [ "$p_format" = 1 ] || die "$1: \`format 1\` expected"
  p_target=$(get target "$1")
  [ "$p_target" = x86_64-linux ] || die "$1: \`target x86_64-linux\` expected"
  p_mode=$(get mode "$1")
  [ "$p_mode" = release ] || die "$1: \`mode release\` expected"
  p_sha=$(get sha256 "$1")
  is_hex "$p_sha" 64 || die "$1: \`sha256\` is not 64 hex digits"
  p_bytes=$(get bytes "$1")
  case "$p_bytes" in '' | *[!0-9]*) die "$1: \`bytes\` is not a number" ;; esac
  p_xz=$(get xz-sha256 "$1")
  is_hex "$p_xz" 64 || die "$1: \`xz-sha256\` is not 64 hex digits"
  p_url=$(get url "$1")
  [ -n "$p_url" ] || die "$1: no \`url\`"
  p_source=$(get source "$1")
  is_hex "$p_source" 40 || die "$1: \`source\` is not 40 hex digits"
  p_parent=$(get parent "$1")
  [ "$p_parent" = none ] || is_hex "$p_parent" 64 || die "$1: \`parent\` is neither none nor 64 hex digits"
  p_ddc=$(get ddc "$1")
  [ "$p_ddc" = none ] || is_hex "$p_ddc" 40 || die "$1: \`ddc\` is neither none nor 40 hex digits"
  p_ddc_seed=$(get ddc-seed "$1")
  [ "$p_ddc_seed" = none ] || is_hex "$p_ddc_seed" 64 || die "$1: \`ddc-seed\` is neither none nor 64 hex digits"
}

# check_elf FILE: FILE has the sha256 and size of the loaded pin.
check_elf() {
  ce_sha=$(sha_of "$1")
  ce_n=$(size_of "$1")
  if [ "$ce_sha" != "$p_sha" ] || [ "$ce_n" != "$p_bytes" ]; then
    echo "seed: $1: sha256 $ce_sha ($ce_n bytes), the pin has $p_sha ($p_bytes bytes)" >&2
    return 1
  fi
}

need_host() {
  { [ "$(uname -s)" = Linux ] && [ "$(uname -m)" = x86_64 ]; } || die "the seed is x86_64-linux; this host is $(uname -s) $(uname -m)"
}

# cache_base: the directory of the stave caches ($XDG_CACHE_HOME/stave, else $HOME/.cache/stave).
cache_base() {
  if [ -n "${XDG_CACHE_HOME:-}" ]; then
    echo "$XDG_CACHE_HOME/stave"
  elif [ -n "${HOME:-}" ]; then
    echo "$HOME/.cache/stave"
  else
    die "neither XDG_CACHE_HOME nor HOME is set"
  fi
}

# cache_get KIND KEY NAME OUT: copies the cached file NAME of KEY to OUT when its sha256 is the
# recorded one.
cache_get() {
  cg_dir="$(cache_base)/$1/$2"
  [ -f "$cg_dir/$3" ] && [ -f "$cg_dir/$3.sha256" ] || return 1
  [ "$(sha_of "$cg_dir/$3")" = "$(cat "$cg_dir/$3.sha256")" ] || return 1
  cp "$cg_dir/$3" "$4" || return 1
  chmod 0755 "$4"
}

# cache_put KIND KEY NAME FILE: stores FILE as NAME of KEY unless KEY is there; the entry appears
# whole or not at all.
cache_put() {
  cp_root="$(cache_base)/$1"
  [ ! -d "$cp_root/$2" ] || return 0
  mkdir -p "$cp_root"
  TMP=$(mktemp -d "$cp_root/tmp.XXXXXX")
  # A cache that cannot be written (disk full, read-only home) costs the next run a rebuild only.
  if cp "$4" "$TMP/$3" && sha_of "$4" >"$TMP/$3.sha256"; then
    mv "$TMP" "$cp_root/$2" 2>/dev/null || rm -rf "$TMP"
  else
    rm -rf "$TMP"
  fi
  TMP=""
}

key_of() { sh "$ROOT/tools/ci-step/stage1-key.sh" "$@"; }

# fetch_pin PINFILE: the seed of that pin file, from the cache or downloaded; its path in seed_path.
fetch_pin() {
  load_pin "$1"
  need_host
  cache="$(cache_base)/seed"
  dest="$cache/$p_sha"
  if [ -f "$dest" ] && check_elf "$dest" 2>/dev/null; then
    seed_path="$dest"
    return 0
  fi
  command -v curl >/dev/null 2>&1 || die "curl not found"
  command -v xz >/dev/null 2>&1 || die "xz not found"
  mkdir -p "$cache"
  TMP=$(mktemp -d "$cache/tmp.XXXXXX")
  echo "seed: downloading $p_url" >&2
  curl -fsSL --proto '=https,file' --retry 3 -o "$TMP/seed.xz" "$p_url" || die "download of $p_url failed"
  [ "$(sha_of "$TMP/seed.xz")" = "$p_xz" ] || die "$p_url: its sha256 is not the pinned xz-sha256"
  xz -dc "$TMP/seed.xz" >"$TMP/seed" || die "$p_url: not an xz file"
  check_elf "$TMP/seed" || exit 1
  chmod 0755 "$TMP/seed"
  mv "$TMP/seed" "$dest"
  rm -rf "$TMP"
  TMP=""
  seed_path="$dest"
}

# use_pin: the seed of tools/seed/SEED (STAVE_SEED instead of the download) in seed_path.
use_pin() {
  load_pin "$PIN"
  if [ -n "${STAVE_SEED:-}" ]; then
    case "$STAVE_SEED" in /*) seed_path="$STAVE_SEED" ;; *) seed_path="$CALLER/$STAVE_SEED" ;; esac
    [ -f "$seed_path" ] || die "STAVE_SEED=$STAVE_SEED: no such file"
    check_elf "$seed_path" || exit 1
  else
    fetch_pin "$PIN"
  fi
}

# run SECS BIN ARGS...: a compiler binary under a timeout, with the tools of a bare system only.
run() {
  r_secs="$1"
  r_bin="$2"
  shift 2
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout "$r_secs" "$r_bin" "$@"
}

# build_with COMPILER MODE OUT LOG: COMPILER builds the stage1 package (MODE release or debug).
build_with() {
  bw_flag=""
  [ "$2" != release ] || bw_flag="--release"
  # shellcheck disable=SC2086
  if ! run 1800 "$1" build $bw_flag "$ROOT/compiler" -o "$3" >"$4" 2>&1; then
    tail -n 40 "$4" >&2
    return 1
  fi
}

# differ A B: the first differing bytes, on stderr.
differ() { cmp -l "$1" "$2" | head -n 5 >&2 || true; }

cmd_verify() {
  modes=""
  for m in "$@"; do
    case "$m" in release | debug) modes="$modes $m" ;; *) usage ;; esac
  done
  [ -n "$modes" ] || modes=" release debug"
  load_pin "$PIN"
  seed=""
  key=$(key_of)
  for mode in $modes; do
    d="$OUT/verify/$mode"
    rm -rf "$d"
    mkdir -p "$d"
    cached=""
    if [ "$mode" = release ] && cache_get b "$key" B "$d/B"; then
      cached="$d/B.cached"
      mv "$d/B" "$cached"
      if [ -z "${STAVE_B_REVERIFY:-}" ]; then
        mv "$cached" "$d/B"
        printf '%s %s\n' "$key" "$(sha_of "$d/B")" >"$d/B.verified"
        echo "seed: [release] cached B of key $(short "$key") (fixed point verified when stored; $(size_of "$d/B") bytes, sha256 $(sha_of "$d/B"))"
        continue
      fi
    fi
    if [ -z "$seed" ]; then
      use_pin
      seed="$seed_path"
    fi
    echo "seed: [$mode] seed -> A"
    build_with "$seed" "$mode" "$d/A" "$d/a.log" || die "[$mode] the seed does not build stage1"
    echo "seed: [$mode] A -> B"
    build_with "$d/A" "$mode" "$d/B" "$d/b.log" || die "[$mode] A does not build stage1"
    echo "seed: [$mode] B -> C"
    build_with "$d/B" "$mode" "$d/C" "$d/c.log" || die "[$mode] B does not build stage1"
    if ! cmp -s "$d/B" "$d/C"; then
      differ "$d/B" "$d/C"
      die "[$mode] B != C: stage1 is not a fixed point of this tree"
    fi
    if cmp -s "$d/A" "$d/B"; then
      echo "seed: [$mode] fixed point ok, A == B == C ($(size_of "$d/B") bytes, sha256 $(sha_of "$d/B"))"
    else
      echo "seed: [$mode] fixed point ok, B == C ($(size_of "$d/B") bytes, sha256 $(sha_of "$d/B")); A differs (the seed's code generation is older than the tree's)"
    fi
    if [ "$mode" = release ] && cmp -s "$seed" "$d/B"; then
      echo "seed: [release] the seed is this tree's stage1"
    fi
    if [ "$mode" = release ]; then
      if [ -n "$cached" ] && ! cmp -s "$cached" "$d/B"; then
        differ "$cached" "$d/B"
        die "[release] B differs from the cached B of key $(short "$key"): the build is not deterministic"
      fi
      printf '%s %s\n' "$key" "$(sha_of "$d/B")" >"$d/B.verified"
      cache_put b "$key" B "$d/B"
    fi
  done
  echo "seed: verify ok (${modes# })"
}

# cmd_tools: betool and irmut next to the verified release B.
cmd_tools() {
  d="$OUT/verify/release"
  key=$(key_of)
  [ -f "$d/B.verified" ] && [ "$(cut -d' ' -f1 "$d/B.verified")" = "$key" ] || die "no verified release B for this tree: run \`seed verify release\` first"
  for t in betool irmut; do
    tkey=$(key_of tool "compiler/$t")
    if cache_get tools "$tkey" "$t" "$d/$t"; then
      echo "seed: $t: cached (key $(short "$tkey"))"
      continue
    fi
    echo "seed: B -> $t"
    if ! run 1800 "$d/B" build "$ROOT/compiler/$t" -o "$d/$t" >"$d/$t.log" 2>&1; then
      tail -n 40 "$d/$t.log" >&2
      die "B does not build $t"
    fi
    cache_put tools "$tkey" "$t" "$d/$t"
  done
  echo "seed: tools ok"
}

cmd_make() {
  tag=""
  from=""
  ddc=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --tag) [ $# -ge 2 ] || usage; tag="$2"; shift 2 ;;
      --from) [ $# -ge 2 ] || usage; from="$2"; shift 2 ;;
      --ddc) ddc=1; shift ;;
      *) usage ;;
    esac
  done
  case "$tag" in '' | *[!A-Za-z0-9._-]*) echo "seed: make needs --tag TAG (letters, digits, . _ -)" >&2; exit 2 ;; esac
  need_host
  command -v xz >/dev/null 2>&1 || die "xz not found"
  if command -v git >/dev/null 2>&1 && git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    s_dirty=$(git status --porcelain -- compiler std runtime) || die "git status failed"
    [ -z "$s_dirty" ] || die "compiler, std, or runtime have uncommitted changes: the seed ships with a committed tree"
    source=$(git rev-parse HEAD)
    if [ -n "${STAVE_SEED_SOURCE:-}" ] && [ "$STAVE_SEED_SOURCE" != "$source" ]; then
      die "STAVE_SEED_SOURCE=$STAVE_SEED_SOURCE does not match HEAD ($source)"
    fi
  elif [ -n "${STAVE_SEED_SOURCE:-}" ]; then
    is_hex "$STAVE_SEED_SOURCE" 40 || die "STAVE_SEED_SOURCE is not 40 hex digits"
    source="$STAVE_SEED_SOURCE"
  else
    die "git is not available (or not a git worktree); set STAVE_SEED_SOURCE to the 40-hex commit SHA"
  fi

  inh_ddc=""
  inh_ddc_seed=""
  case "$from" in
    '')
      use_pin
      start="$seed_path"
      parent="$p_sha"
      inh_ddc="$p_ddc"
      inh_ddc_seed="$p_ddc_seed"
      ;;
    stage0)
      stage0_bin
      start="$s0"
      parent=none
      ;;
    *)
      case "$from" in /*) start="$from" ;; *) start="$CALLER/$from" ;; esac
      [ -f "$start" ] || die "--from $from: no such file"
      parent=$(sha_of "$start")
      ;;
  esac

  d="$OUT/make"
  rm -rf "$d"
  mkdir -p "$d"
  echo "seed: make: start -> A"
  build_with "$start" release "$d/A" "$d/a.log" || die "the start compiler does not build stage1"
  echo "seed: make: A -> B"
  build_with "$d/A" release "$d/B" "$d/b.log" || die "A does not build stage1"
  echo "seed: make: B -> C"
  build_with "$d/B" release "$d/C" "$d/c.log" || die "B does not build stage1"
  if ! cmp -s "$d/B" "$d/C"; then
    differ "$d/B" "$d/C"
    die "B != C: stage1 is not a fixed point of this tree"
  fi

  verified=0
  [ "$from" != stage0 ] || verified=1
  if [ "$ddc" = 1 ] && [ "$from" != stage0 ]; then
    stage0_bin
    echo "seed: make: stage0 -> D0 -> D1 -> D2"
    build_with "$s0" release "$d/D0" "$d/d0.log" || die "stage0 does not build stage1"
    build_with "$d/D0" release "$d/D1" "$d/d1.log" || die "D0 does not build stage1"
    build_with "$d/D1" release "$d/D2" "$d/d2.log" || die "D1 does not build stage1"
    cmp -s "$d/D1" "$d/D2" || die "D1 != D2: the stage0 chain is not a fixed point"
    if ! cmp -s "$d/D1" "$d/B"; then
      differ "$d/D1" "$d/B"
      die "D1 != B: the stage0 chain and the seed chain give different bytes"
    fi
    verified=1
  fi

  new_sha=$(sha_of "$d/B")
  bytes=$(size_of "$d/B")
  if [ "$verified" = 1 ]; then
    ddc_commit="$source"
    ddc_seed="$new_sha"
  else
    { [ -n "$inh_ddc" ] && [ "$inh_ddc" != none ]; } || die "no earlier stage0 cross-check to inherit: use --from stage0 or --ddc"
    ddc_commit="$inh_ddc"
    ddc_seed="$inh_ddc_seed"
  fi

  name="stave-seed-x86_64-linux-$(short "$new_sha").xz"
  xz -9e -T1 -c "$d/B" >"$d/$name" || die "xz failed"
  xz_sha=$(sha_of "$d/$name")
  repo="${STAVE_SEED_REPO:-stave-lang/stave}"
  mkdir -p tools/seed
  {
    echo "# The pinned stage1 seed; written by tools/ci-step/seed.sh make."
    echo "format 1"
    echo "target x86_64-linux"
    echo "mode release"
    echo "sha256 $new_sha"
    echo "bytes $bytes"
    echo "xz-sha256 $xz_sha"
    echo "url https://github.com/$repo/releases/download/$tag/$name"
    echo "source $source"
    echo "parent $parent"
    echo "ddc $ddc_commit"
    echo "ddc-seed $ddc_seed"
  } >"$d/SEED"
  mv "$d/SEED" "$PIN"
  echo "seed: make ok: $d/$name ($bytes bytes, sha256 $new_sha), pinned in $PIN"
  echo "seed: next: upload the .xz as an asset of release $tag, then commit $PIN"
}

# stage0_bin: builds the Rust compiler of this tree; its path in s0.
stage0_bin() {
  [ -d crates/stave-cli ] || die "this tree has no stage0 (crates/stave-cli)"
  PATH="${HOME:-/nonexistent}/.cargo/bin:$PATH"
  export PATH
  cargo build -q --locked --release -p stave-cli || die "stage0 does not build"
  s0="$ROOT/target/release/stave"
}

cmd_verify_rotation() {
  command -v git >/dev/null 2>&1 || die "git not found"
  base="${STAVE_SEED_BASE:-origin/main}"
  git rev-parse --verify -q "$base^{commit}" >/dev/null || die "base revision $base not found (STAVE_SEED_BASE; a shallow clone lacks it)"
  use_pin
  new_path="$seed_path"
  new_sha="$p_sha"
  new_parent="$p_parent"
  new_source="$p_source"
  d="$OUT/rotation"
  rm -rf "$d"
  mkdir -p "$d"
  if ! git cat-file -e "$base:$PIN" 2>/dev/null; then
    [ "$new_parent" = none ] || die "$PIN has a parent, but there is no pin at $base"
    echo "seed: rotation: no pin at $base: the first seed, nothing to rotate from"
    exit 0
  fi
  git show "$base:$PIN" >"$d/SEED.old"
  load_pin "$d/SEED.old"
  old_sha="$p_sha"
  if [ "$old_sha" = "$new_sha" ]; then
    echo "seed: rotation: the pin is unchanged ($(short "$new_sha"))"
    exit 0
  fi
  [ "$new_parent" = "$old_sha" ] || die "$PIN: parent is $new_parent, the pin at $base is $old_sha"
  git cat-file -e "$new_source^{commit}" 2>/dev/null || die "$PIN: source commit $new_source is not in this clone"
  git diff --quiet "$new_source" HEAD -- compiler std runtime || die "compiler, std, or runtime differ from source commit $new_source: a seed ships with the tree it was built from"
  fetch_pin "$d/SEED.old"
  old_path="$seed_path"
  echo "seed: rotation: old seed -> A"
  build_with "$old_path" release "$d/A" "$d/a.log" || die "the old seed does not build stage1"
  echo "seed: rotation: A -> B"
  build_with "$d/A" release "$d/B" "$d/b.log" || die "A does not build stage1"
  if ! cmp -s "$d/B" "$new_path"; then
    differ "$d/B" "$new_path"
    die "old seed -> A -> B is not the new seed of $PIN"
  fi
  echo "seed: rotation ok: $(short "$old_sha") -> $(short "$new_sha")"
}

cmd="${1:-}"
[ $# -gt 0 ] && shift
case "$cmd" in
  fetch)
    [ $# -eq 0 ] || usage
    use_pin
    echo "$seed_path"
    ;;
  verify) cmd_verify "$@" ;;
  tools)
    [ $# -eq 0 ] || usage
    cmd_tools
    ;;
  cached-b)
    [ $# -eq 2 ] || usage
    case "$2" in /*) cb_out="$2" ;; *) cb_out="$CALLER/$2" ;; esac
    cache_get b "$1" B "$cb_out"
    ;;
  make) cmd_make "$@" ;;
  verify-rotation)
    [ $# -eq 0 ] || usage
    cmd_verify_rotation
    ;;
  *) usage ;;
esac
