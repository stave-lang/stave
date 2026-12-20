#!/bin/sh
# Prints the markdown summary of how the hash manifest dir HEAD_DIR differs from BASE_DIR
# (golden_manifest_compare); exits 0 whatever differs, 1 when the compare fails, 2 on usage:
#   tools/ci-step/golden-report.sh --manifests BASE_DIR HEAD_DIR
set -eu

if [ $# -ne 3 ] || [ "$1" != --manifests ]; then
  echo "usage: golden-report.sh --manifests BASE_DIR HEAD_DIR" >&2
  exit 2
fi
ROOT=$(CDPATH= cd "$(dirname "$0")/../.." && pwd)
# shellcheck source=/dev/null
. "$ROOT/tools/ci-step/golden-lib.sh"
golden_manifest_compare "$2" "$3"
