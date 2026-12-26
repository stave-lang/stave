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
toml_by_name = {r["name"]: r for r in toml_rows}
hal_pairs = [(ctor, w) for ctor, w in words if w.removeprefix("intrinsic.") in toml_by_name]
hal_words = [w for _, w in hal_pairs]

abi_map = {
    "u8": "u8",
    "u16": "u16",
    "u32": "u32",
    "u64": "u64",
    "usize": "usize",
    "constPtrU8": "const_ptr_u8",
    "constPtrU16": "const_ptr_u16",
    "constPtrU32": "const_ptr_u32",
    "constPtrU64": "const_ptr_u64",
    "mutPtrU8": "mut_ptr_u8",
    "mutPtrU16": "mut_ptr_u16",
    "mutPtrU32": "mut_ptr_u32",
    "mutPtrU64": "mut_ptr_u64",
}

params_sec = ops.split("def Sys.params")[1].split("def Sys.answers")[0]
lean_params = {}
for m in re.finditer(r'\|\s*\.([a-zA-Z0-9]+)\s*=>\s*\[([^\]]*)\]', params_sec):
    ctor, body = m.group(1), m.group(2).strip()
    if not body:
        lean_params[ctor] = []
    else:
        ps = [tok.strip().lstrip(".") for tok in body.split(",")]
        lean_params[ctor] = [abi_map[p] for p in ps]

answers_sec = ops.split("def Sys.answers")[1].split("#guard")[0]
lean_answers = {}
for m in re.finditer(r'\|\s*([^=]+?)\s*=>\s*(true|false)', answers_sec):
    lhs, val = m.group(1), m.group(2) == "true"
    for ctor in re.findall(r'\.([a-zA-Z0-9]+)', lhs):
        lean_answers[ctor] = val

assert len(toml_rows) == 101, len(toml_rows)
assert len(md_rows) == 101, len(md_rows)
assert len(hal_words) == 101, len(hal_words)
assert [r["name"] for r in toml_rows] == [m[0] for m in md_rows]
assert [r["ret"] for r in toml_rows] == [m[1] for m in md_rows]
assert ["intrinsic." + r["name"] for r in toml_rows] == hal_words

for ctor, w in hal_pairs:
    row = toml_by_name[w.removeprefix("intrinsic.")]
    want_params = row.get("params", [])
    want_ans = row["ret"] != "unit"
    assert ctor in lean_params, f"missing Sys.params for {ctor}"
    assert lean_params[ctor] == want_params, f"params mismatch for {ctor}: {lean_params[ctor]} != {want_params}"
    assert ctor in lean_answers, f"missing Sys.answers for {ctor}"
    assert lean_answers[ctor] == want_ans, f"answers mismatch for {ctor}: {lean_answers[ctor]} != {want_ans}"

syn = (root / "formal/Ir/Syntax.lean").read_text()
is_hal_true = syn.split("def Sys.isHal")[1].split("=> true")[0]
hal_ctors = set(re.findall(r"\.([a-zA-Z0-9]+)", is_hal_true))
assert hal_ctors == {c for c, _ in hal_pairs}, f"isHal mismatch: {hal_ctors ^ {c for c, _ in hal_pairs}}"

print("hal-parity: 101/101 exact match across intrinsics.md, intrinsics.toml, Ir/Syntax.lean, IrText/Ops.lean")
PY
"$IRPROOF" planted-one arms "$ROOT/formal/gate/planted/hal"
