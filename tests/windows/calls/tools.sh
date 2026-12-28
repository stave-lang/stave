case "$1" in
  x86_64-windows) triple=x86_64-pc-windows-msvc; machine=i386:x86-64; link=x64 ;;
  aarch64-windows) triple=aarch64-pc-windows-msvc; machine=arm64; link=arm64 ;;
  *) echo "tools.sh: no such target: $1" >&2; exit 2 ;;
esac
find_tool() {
  for cand in "$1" "$1-19" "$1-18"; do
    if command -v "$cand" > /dev/null 2>&1; then command -v "$cand"; return 0; fi
  done
  echo "tools.sh: missing tool: $1" >&2
  exit 1
}
clang=$(find_tool clang)
dlltool=$(find_tool llvm-dlltool)
lld=$(find_tool lld-link)
lib() {
  printf 'LIBRARY %s.dll\nEXPORTS\n' "$1" > "$work/$1.def"
  dllname=$1
  shift
  printf '  %s\n' "$@" >> "$work/$dllname.def"
  "$dlltool" -m "$machine" -d "$work/$dllname.def" -l "$work/$dllname.lib"
}
