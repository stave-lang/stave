#!/bin/sh
set -u
usage() {
  echo "usage: gpu.sh names | faults IRPROOF | programs IRPROOF STAVE OUT_DIR [JOBS]" >&2
  exit 2
}
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
ME=$ROOT/formal/scripts/irproof/gpu.sh
TAB=$(printf '\t')

names() {
  python3 - "$ROOT" <<'PY'
import re, sys, tomllib
from pathlib import Path

root = Path(sys.argv[1])
rows = [r for r in tomllib.loads((root / "contracts/tables/intrinsics.toml").read_text())["intrinsic"] if r["arch"] == "ptx"]
ops = (root / "formal/IrText/Ops.lean").read_text()
syntax = (root / "formal/Ir/Syntax.lean").read_text()
rule = (root / "formal/IrWf/Rule.lean").read_text()

def part(text, start, end):
    return text.split(start, 1)[1].split(end, 1)[0]

def named(text):
    return set(re.findall(r"\.([a-z][A-Za-z0-9]*)", text))

word = {w.removeprefix("intrinsic."): c for c, w in re.findall(r'\| \.(\w+) => "([^"]*)"', part(ops, "def Sys.word :", "def Sys.params"))}
takes = {}
for cs, ps in re.findall(r"((?:\| \.\w+ *)+)=> (.*)", part(ops, "def Sys.params", "def Sys.answers")):
    for c in named(cs):
        takes[c] = re.findall(r"\.(\w+)", ps)
silent, speaking = part(ops, "def Sys.answers", "#guard").rsplit("=> false", 1)
device = named(part(syntax, "def Sys.isPtx", "=> true"))
gives = {}
for cs, t in re.findall(r"((?:\| [.\w |\n]+))=> (.*)", part(rule, "def gives", "def tidy")):
    width = re.search(r"\.int false \.(w32|w64|size)", t)
    for c in named(cs):
        gives[c] = {"w32": "u32", "w64": "u64", "size": "usize"}[width.group(1)] if width else "unit"
axes = set(re.findall(r"\w+", part(syntax, "inductive Axis", "deriving")))
for c, w in re.findall(r'\| \.(\w+) => "([^"]*)"', part(ops, "def Axis.word :", "def Sys.words")):
    word[w.removeprefix("intrinsic.")] = c
    takes[c] = []
    speaking += f".{c} "
    gives[c] = "u32" if "| .axis _ => need (T.key t == .int false .w32)" in rule else "unknown"
device |= axes
bad = []
for r in rows:
    c = word.get(r["name"])
    if c is None:
        bad.append(f"{r['name']}: the reader does not know it")
        continue
    if takes.get(c) != r["params"]:
        bad.append(f"{r['name']}: takes {takes.get(c)}, the contract says {r['params']}")
    if (c in named(silent)) != (r["ret"] == "unit") or (c in named(speaking)) == (r["ret"] == "unit"):
        bad.append(f"{r['name']}: has a result here or in the contract only")
    if gives.get(c, "usize") != r["ret"]:
        bad.append(f"{r['name']}: gives {gives.get(c, 'usize')}, the contract says {r['ret']}")
    if c not in device:
        bad.append(f"{r['name']}: is no operation of the device")
known = {word.get(r["name"]) for r in rows}
bad += [f"{c}: is in no row of the contract" for c in sorted(device - known)]
for b in bad:
    print("FAULT:", b)
print(f"{len(rows)} device operations, {len(bad)} faults")
sys.exit(1 if bad or not rows else 0)
PY
}

faults() {
  bad=0
  for step in elide calls arms base load; do
    if out=$("$1" planted-one "$step" "$ROOT/formal/gate/planted/gpu/$step"); then :; else bad=1; fi
    printf '%s\n' "$out" | sed "s/^/$step: /"
  done
  return $bad
}

one() {
  root=$1 irproof=$2 stave=$3 out=$4
  name=${root#"$ROOT"/}
  d=$out/$(printf '%s' "$name" | tr '/' '+')
  if [ -e "$d" ]; then
    printf 'BROKEN\t%s\tthe output directory is in use\n' "$name"
    return
  fi
  steps=$("$irproof" steps | tr '\n' ' ')
  for m in release debug; do
    p=$d/$m
    mkdir -p "$p"
    if [ $m = release ]; then set -- --release --dump=lir,ir,opt,off,late; else set -- --dump=lir,ir; fi
    if ! "$stave" check "$root" --target gpu-sm86 "$@" --dump-dir "$p" > "$p/log" 2>&1; then
      printf 'notext\t%s gpu-sm86 %s\n' "$name" $m
      continue
    fi
    set -- "$p/lir.txt" "$p/ir.txt"
    names=elide
    if [ $m = release ]; then
      off=
      [ ! -s "$p/off.txt" ] || off="--off $p/off.txt"
      for pair in $steps; do
        s=${pair%:*} t=${pair#*:}
        case $t in
          ir) continue ;;
          opt | late) ;;
          *)
            # shellcheck disable=SC2086
            "$stave" ir opt "--dump-phase=$t" $off "$p/ir.txt" > "$p/$t.txt" 2>> "$p/log" || printf 'BROKEN\t%s\tno text %s\n' "$name" "$t"
            ;;
        esac
        names=$names,$s
        set -- "$@" "$p/$t.txt"
      done
    fi
    got=0
    timeout 900 "$irproof" "$names" --name "$name gpu-sm86 $m" "$@" > "$p/out" 2>&1 || got=$?
    cat "$p/out"
    grep -q "^program$TAB" "$p/out" || printf 'BROKEN\t%s\tirproof exits %s without a result\n' "$name $m" "$got"
    rm -f "$p"/*.txt
  done
}

programs() {
  irproof=$1 stave=$2 out=$3 jobs=${4:-4}
  mkdir -p "$out"
  { ls "$ROOT"/tests/conformance/gpu/run/*.stv && ls -d "$ROOT"/tests/conformance/gpu/pos/*; } > "$out/roots" || return 1
  xargs -P "$jobs" -I '{}' sh -c 'sh "$1" one "$2" "$3" "$4" "$5" > "$5/$(basename "$2").told" 2>&1' - "$ME" '{}' "$irproof" "$stave" "$out" < "$out/roots" || return 1
  cat "$out"/*.told > "$out/result"
  awk -F '\t' '
    $1 == "program" { p++; w = $3 ~ /^whole under/ ? "whole under an assumption" : $3; state[w]++ }
    $1 == "refused" { r[$4 ", " $5]++ }
    $1 == "stage" { split($4, a, " "); split($5, b, " "); split($6, c, " "); if (!($3 in e)) order[++n] = $3; e[$3] += a[1]; f[$3] += b[1]; g[$3] += c[1]; all += a[1] + b[1] + c[1] }
    $1 == "BROKEN" || $1 == "stopped" { print; bad++ }
    $1 == "notext" { t++ }
    END {
      for (i = 1; i <= n; i++) if (f[order[i]] + g[order[i]]) print order[i] ": " e[order[i]] " functions equal, " f[order[i]] " accepted, " g[order[i]] " refused"
      for (k in r) print "refused: " k ": " r[k]
      l = ""
      for (k in state) l = l ", " state[k] " " k
      print p + 0 " programs for gpu-sm86" l "; " t + 0 " without a text, " bad + 0 " broken"
      exit !(p > 0 && all > 0 && !bad && !t)
    }' "$out/result"
}

[ $# -ge 1 ] || usage
word=$1
shift
case $word in
  names) names ;;
  faults) [ $# -eq 1 ] || usage; faults "$@" ;;
  programs) [ $# -ge 3 ] || usage; programs "$@" ;;
  one) one "$@" ;;
  *) usage ;;
esac
