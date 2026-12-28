#!/bin/sh
set -eu
[ $# -eq 3 ] || { echo "usage: guard.sh x86_64-windows|aarch64-windows WORK DLL" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
work=$2
dll=$3
. "$here/tools.sh"
mkdir -p "$work" "$(dirname "$dll")"
lib kernel32 AddVectoredExceptionHandler GetModuleHandleW RemoveVectoredExceptionHandler VirtualAlloc
lib ntdll __C_specific_handler
"$clang" --target="$triple" -O2 -Wall -Wextra -fms-extensions -ffreestanding -fno-stack-protector -mno-stack-arg-probe \
  -c "$here/guard_dll.c" -o "$work/guard.obj"
"$lld" /dll /machine:"$link" /entry:DllMain /nodefaultlib /Brepro /out:"$dll" /implib:"$work/guard.lib" \
  "$work/guard.obj" "$work/kernel32.lib" "$work/ntdll.lib"
