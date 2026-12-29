#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=$1
shift
python3 "$here/ub_gen.py" "$out" "$@"
python3 "$here/ub_build.py" "$out" --jobs "${UB_JOBS:-4}" --tools "${UB_TOOLS:-gcc,clang}"
python3 "$here/ub_truth.py" "$out" --jobs "${UB_JOBS:-4}"
