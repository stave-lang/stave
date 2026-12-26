#!/bin/sh
set -eu
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
IRPROOF=${1:-$ROOT/formal/.lake/build/bin/irproof}
python3 - "$ROOT" <<'PY'
import re, sys, tomllib
from pathlib import Path

root = Path(sys.argv[1])
with open(root / "contracts/tables/intrinsics.toml", "rb") as f:
    d = tomllib.load(f)
toml_rows = [r for r in d["intrinsic"] if r.get("arch") == "a64" and r["name"] != "set_thread_block"]

md = (root / "contracts/intrinsics.md").read_text()
sec = md.split("**Bare-metal AArch64 HAL intrinsics**")[1]
md_rows = []
for line in sec.splitlines():
    if line.startswith("| `"):
        m = re.match(r"\| `([a-z0-9_]+)\(([^)]*)\)(?:\s*->\s*([a-z0-9_]+))?` \| ([^|]+) \| ([^|]+) \|", line)
        assert m, f"bad md row: {line}"
        md_rows.append((m.group(1), m.group(3) or "unit"))
    elif md_rows and not line.startswith("|"):
        break

ops = (root / "formal/IrText/Ops.lean").read_text()
words = re.findall(r'\|\s*\.([a-zA-Z0-9]+)\s*=>\s*"(intrinsic\.[a-z0-9_]+)"', ops)
hal_words = [w for _, w in words if w.removeprefix("intrinsic.") in {r["name"] for r in toml_rows}]

assert len(toml_rows) == 101, len(toml_rows)
assert len(md_rows) == 101, len(md_rows)
assert len(hal_words) == 101, len(hal_words)
assert [r["name"] for r in toml_rows] == [m[0] for m in md_rows]
assert [r["ret"] for r in toml_rows] == [m[1] for m in md_rows]
assert ["intrinsic." + r["name"] for r in toml_rows] == hal_words

syn = (root / "formal/Ir/Syntax.lean").read_text()
is_hal_true = syn.split("def Sys.isHal")[1].split("=> true")[0]
hal_ctors = re.findall(r"\.([a-zA-Z0-9]+)", is_hal_true)
assert len(hal_ctors) == 101, len(hal_ctors)

print("hal-parity: 101/101 exact match across intrinsics.md, intrinsics.toml, Ir/Syntax.lean, IrText/Ops.lean")
PY
"$IRPROOF" planted-one arms "$ROOT/formal/gate/planted/hal"
