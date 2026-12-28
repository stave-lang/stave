#!/bin/sh
set -u
if [ $# -lt 3 ] || [ $# -gt 5 ]; then echo "usage: text-is-program.sh STAVE ROOT DIR [TARGET [release|debug]]" >&2; exit 2; fi
S=$1
R=$2
D=$3
T=${4:-x86_64-linux}
M=${5:-release}
case $M in
  release) set -- --release ;;
  debug) set -- ;;
  *) echo "text-is-program.sh: release or debug" >&2; exit 2 ;;
esac
name="${R#"$STAVE_STD_DIR"/} $T $M"
mkdir -p "$D"
end() {
  printf '%s\n' "$1"
  for f in a b ir opt late err ir.txt opt.txt late.txt plain stack; do rm -f "${D:?}/$f"; done
  exit 0
}
none() { end "$(printf '%s\t%s\t%s' "$1" "$name" "$2")"; }
other() { end "$(printf 'found\ttext\t%s\t%s' "$name" "$1")"; }
first() { head -c 100 "$D/err" | tr '\n\t' '  '; }
case $T in gpu-*) none nobuild "the compiler links no file for the GPU from a text" ;; esac
"$S" build "$R" --target "$T" "$@" -o "$D/a" > /dev/null 2> "$D/err" || none nobuild "$(first)"
if ! "$S" ir emit "$R" --target "$T" "$@" > "$D/ir" 2> "$D/err"; then
  if [ -f "$R/stave.toml" ] && grep -q '^kind *= *"lib"' "$R/stave.toml"; then none noemit "a library"; fi
  other "no text: $(first)"
fi
if [ "$M" = release ]; then
  "$S" ir opt "$D/ir" > "$D/opt" 2> "$D/err" || other "its text can not be optimized: $(first)"
  levels=ir,opt,late
  last=opt
else
  levels=ir
  last=ir
fi
"$S" check "$R" --target "$T" "$@" --dump=$levels --dump-dir "$D" > /dev/null 2> "$D/err" || other "no dumped text: $(first)"
for f in ir opt; do
  [ -e "$D/$f" ] || continue
  grep -v '^nodes* \|^edge \|^runstack ' "$D/$f" > "$D/plain"
  cmp -s "$D/plain" "$D/$f.txt" || other "the $f text that the program is built from is not the dumped one"
done
"$S" ir build "$D/$last" -o "$D/b" > /dev/null 2> "$D/err" || other "its text can not be built: $(first)"
cmp -s "$D/a" "$D/b" || other "the file built from the text is another one"
if [ "$M" = release ]; then
  grep '^nodes* \|^edge \|^runstack ' "$D/opt" > "$D/stack"
  awk -v stack="$D/stack" '/^fn / && !put { while ((getline line < stack) > 0) print line; put = 1 } { print }' "$D/late.txt" > "$D/late"
  STAVE_OPT_LIMITS=late=0 "$S" ir build "$D/late" -o "$D/b" > /dev/null 2> "$D/err" || other "its text behind the last phase can not be built: $(first)"
  cmp -s "$D/a" "$D/b" || other "the file built from the text behind the last phase is another one"
fi
none same "$(wc -c < "$D/a" | tr -d ' ') bytes"
