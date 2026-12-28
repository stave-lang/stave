#!/bin/sh
set -eu
[ $# -eq 3 ] || { echo "usage: librec.sh x86_64-windows|aarch64-windows WORK DLL" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
ccall=$(cd "$here/../../ccall" && pwd)
work=$2
dll=$3
. "$here/tools.sh"
mkdir -p "$work/include" "$(dirname "$dll")"
for h in errno inttypes stdio string unistd; do : > "$work/include/$h.h"; done
sed -e '/"\.hidden /d' -e '/"\.type /d' -e '/"\.size /d' -e 's/"sub \$8, %rsp/"sub $40, %rsp/' -e 's/"add \$8, %rsp/"add $40, %rsp/' "$ccall/librec.c" > "$work/librec.c"
lib kernel32 ExitProcess GetStdHandle WriteFile
lib ucrtbase __stdio_common_vsprintf
lib msvcrt memcpy memset strlen
{
  printf 'LIBRARY librec.dll\nEXPORTS\n'
  sed -nE 's/^[^#]*[ *](rec_[a-z0-9_]+)\(.*/  \1/p' "$ccall/librec.h" | sort -u
} > "$work/librec.def"
"$clang" --target="$triple" -O2 -Wall -Wextra -Wno-unused-function -ffreestanding -fno-stack-protector -mno-stack-arg-probe \
  -I "$work/include" -I "$work" -I "$ccall" -c "$here/librec_dll.c" -o "$work/librec.obj"
"$lld" /dll /machine:"$link" /entry:DllMain /nodefaultlib /Brepro /def:"$work/librec.def" /out:"$dll" /implib:"$work/librec.lib" \
  "$work/librec.obj" "$work/kernel32.lib" "$work/ucrtbase.lib" "$work/msvcrt.lib"
