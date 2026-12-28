#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/release-pack"
B="$ROOT/target/seed/verify/release/B"
TARGETS="x86_64-linux aarch64-linux"

die() {
  echo "release: $*" >&2
  exit 1
}

usage() {
  echo "usage: run.sh release pack TAG | run.sh release test ARCHIVE" >&2
  exit 2
}

pack_target() {
  target="$1"
  name="stave-${tag#v}-$target"
  top="$OUT/$name"
  lib="$top/lib/stave"
  doc="$top/share/doc/stave"
  mkdir -p "$top/bin" "$lib" "$doc"
  if [ "$target" = x86_64-linux ]; then
    cp "$B" "$top/bin/stave"
  else
    STAVE_STD_DIR="$ROOT" timeout 1800 "$B" build compiler --release --target "$target" -o "$top/bin/stave"
  fi
  cp -R std runtime runtime-wasm runtime-gpu "$lib/"
  cp LICENSE-MIT LICENSE-APACHE "$top/"
  cp LANG.md contracts/native-lib.md "$doc/"
  printf 'version %s\ntarget %s\ncommit %s\nstave-sha256 %s\n' "${tag#v}" "$target" "$commit" \
    "$(sha256sum "$top/bin/stave" | cut -d' ' -f1)" >"$top/RELEASE"
  find "$top" -type d -exec chmod 755 {} +
  find "$top" -type f -exec chmod 644 {} +
  chmod 755 "$top/bin/stave"

  if grep -raFl -e "$ROOT" -e "$HOME/" "$top" >"$OUT/found" || grep -raEl '/(hom[e]|User[s])/' "$top" >"$OUT/found"; then
    cat "$OUT/found" >&2
    die "the files above hold a path of the build machine"
  fi
  rm -f "$OUT/found"

  tar -C "$OUT" --sort=name --format=ustar --owner=0 --group=0 --numeric-owner --mtime="@$epoch" \
    -cf "$OUT/$name.tar" "$name"
  xz -9 -T1 "$OUT/$name.tar"
  echo "release: $name.tar.xz ($(wc -c <"$OUT/$name.tar.xz" | tr -d ' ') bytes), commit $commit"
}

cmd_pack() {
  tag="$1"
  version=$(sed -n 's/^version = "\(.*\)"$/\1/p' Cargo.toml | head -n 1)
  case "$tag" in
    "v$version" | "v$version"-[a-z]*) ;;
    *) die "tag $tag does not name version $version: use v$version or v$version-alpha.N" ;;
  esac
  case "$tag" in *[!0-9A-Za-z.-]*) die "tag $tag has a character other than letters, digits, '.' and '-'" ;; esac

  key=$(sh tools/ci-step/stage1-key.sh)
  [ -f "$B.verified" ] || die "no verified compiler: run \`seed verify release\` first"
  sha=$(sha256sum "$B" | cut -d' ' -f1)
  [ "$(cat "$B.verified")" = "$key $sha" ] || die "the verified compiler is of another tree: run \`seed verify release\` first"

  commit="${STAVE_RELEASE_COMMIT:-$(git rev-parse HEAD 2>/dev/null || echo unknown)}"
  epoch="${SOURCE_DATE_EPOCH:-$(git log -1 --format=%ct 2>/dev/null || echo 0)}"
  rm -rf "$OUT"
  for t in $TARGETS; do pack_target "$t"; done
  (cd "$OUT" && sha256sum ./*.tar.xz | sed 's|\./||' >SHA256SUMS)
  cmd_test "$OUT/stave-${tag#v}-x86_64-linux.tar.xz"
}

cmd_test() {
  archive=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
  (cd "$(dirname "$archive")" && sha256sum -c --quiet SHA256SUMS) || die "SHA256SUMS does not match"
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  tar -C "$work" -xf "$archive"
  top="$work/$(basename "$archive" .tar.xz)"
  stave="$top/bin/stave"
  unset STAVE_STD_DIR STAVE_SHIM_DIR
  export XDG_CACHE_HOME="$work/cache"

  version=$(sed -n 's/^version //p' "$top/RELEASE")
  target=$(sed -n 's/^target //p' "$top/RELEASE")
  [ "$("$stave" --version)" = "stave ${version%%-*}" ] || die "--version prints $("$stave" --version), the release is $version"

  cp -R tests/nativelib/hooked "$work/hooked"
  mkdir -p "$work/hello/src"
  printf 'name = "hello"\nkind = "bin"\n' >"$work/hello/stave.toml"
  cat >"$work/hello/src/main.stv" <<'S'
import std.io;

fn main() {
    io.print("hello\n");
}
S
  cd "$work"
  for mode in "" --release; do
    "$stave" build hello $mode -o "$work/hello.out"
    [ "$("$work/hello.out")" = hello ] || die "the hello program ${mode:-(debug)} prints something else"
    if [ "$target" = x86_64-linux ]; then
      "$stave" build hooked $mode -o "$work/hooked.o"
      nm "$work/hooked.o" | grep -q ' T stave_set_hooks$' || die "the C library ${mode:-(debug)} does not define stave_set_hooks"
    fi
  done
  "$stave" check hello --target wasm32
  (PATH="$top/bin:$PATH" stave check hello) || die "stave found through PATH does not find its std folder"
  ln -s "$stave" "$work/stave-link"
  "$work/stave-link" check hello || die "stave started through a link does not find its std folder"
  made="a program and a C library"
  if [ "$target" != x86_64-linux ]; then
    made="a program and itself"
    "$stave" build "$ROOT/compiler" --release -o "$work/self"
    cmp "$work/self" "$stave" || die "the compiler built by the release is not the released compiler"
  fi
  echo "release: ok: $(basename "$archive") builds $made"
}

step="${1:-}"
[ $# -gt 0 ] && shift
case "$step" in
  pack) [ $# -eq 1 ] || usage; cmd_pack "$1" ;;
  test) [ $# -eq 1 ] || usage; cmd_test "$1" ;;
  *) usage ;;
esac
