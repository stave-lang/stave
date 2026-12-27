#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
formal=$(cd "$here/../.." && pwd)
work=${A64FP_WORK:-$formal/.lake/a64fp}
n=${1:-20000}
seed=${2:-1}
plant=${3:-}
mkdir -p "$work"
cc -O2 -Wall -o "$work/cpu_memory" "$here/cpu.c"
"$work/cpu_memory" memory "$n" "$seed" | "$formal/.lake/build/bin/a64fpmem" "$plant"
