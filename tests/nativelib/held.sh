#!/bin/sh
set -eu
[ "$#" = 2 ] || { echo "usage: held.sh STAVE OUT" >&2; exit 2; }
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../.." && pwd)
out=$2
mkdir -p "$out"
rc=0
for m in dbg rel; do
  flag=
  [ "$m" = dbg ] || flag=--release
  for p in held late; do
    timeout -k 5 300 "$1" build "$src/$p" $flag -o "$out/$p-$m.o" >"$out/$p-$m.log" 2>&1 || { cat "$out/$p-$m.log" >&2; exit 1; }
    timeout -k 5 120 "${CC:-gcc}" -O2 -Wall -Wextra -pthread -o "$out/$p-$m" "$src/$p.c" "$out/$p-$m.o"
  done
  for part in set lists dies drops memory sleeps kept refused given pair0 pair1 pair2 pair3; do
    timeout -k 5 120 "$out/held-$m" "$part" >"$out/held.run" 2>&1 || { rc=1; echo "held.sh: $m $part failed" >&2; head -n 20 "$out/held.run" >&2; }
  done
  timeout -k 5 60 "$out/late-$m" || rc=1
done

tree="$out/wrong"
mkdir -p "$tree"
cp -R "$root/std" "$root/runtime" "$root/runtime-wasm" "$root/runtime-gpu" "$tree/"
with() {
  { cat "$root/std/sync.stv"; printf '\n%s\n' "$2"; } >"$tree/std/sync.stv"
  STAVE_STD_DIR="$tree" timeout -k 5 120 "$1" check "$src/held" >"$out/wrong.log" 2>&1
}
wrong() {
  if with "$1" "$3"; then rc=1; echo "held.sh: accepted: $3" >&2; return 0; fi
  grep "error\\[" "$out/wrong.log" | grep -v "std/sync.stv:.*error\\[$2\\]" >"$out/wrong.other" || :
  if [ -s "$out/wrong.other" ] || ! grep -q "error\\[$2\\]" "$out/wrong.log"; then rc=1; echo "held.sh: want $2 alone: $3" >&2; head -n 20 "$out/wrong.log" >&2; fi
}
with "$1" 'fn right(w: &word.Word32) { let g = host.lock(w, Poisoned.{}); mem.drop(g); mem.drop(host.try_lock(w)); mem.drop(host.once_begin(w)); }' || { cat "$out/wrong.log" >&2; exit 1; }
new='let w = word.Word32.{ v: cell.UnsafeCell::<u32>.new(0) };'
wrong "$1" E0412 'fn wrong(w: &word.Word32) { mem.forget(host.lock(w, Poisoned.{})); }'
wrong "$1" E0412 'fn wrong(w: &word.Word32) { mem.forget(host.try_lock(w)); }'
wrong "$1" E0412 'fn wrong(w: &word.Word32) { mem.forget(host.once_begin(w)); }'
wrong "$1" E0512 "fn wrong() -> host.Held { $new return host.lock(&w, Poisoned.{}); }"
wrong "$1" E0512 "fn wrong() -> Option<host.Held> { $new return host.try_lock(&w); }"
wrong "$1" E0512 "fn wrong() -> Option<host.Running> { $new return host.once_begin(&w); }"
wrong "$1" E0501 'fn wrong(w: word.Word32) { let g = host.lock(&w, Poisoned.{}); mem.drop(w); mem.drop(g); }'
wrong "$1" E0501 'fn wrong(w: word.Word32) { let g = host.once_begin(&w); mem.drop(w); mem.drop(g); }'
wrong "$1" E0502 'fn wrong(w: &word.Word32) { let g = host.lock(w, Poisoned.{}); mem.drop(g); mem.drop(g); }'
wrong "$1" E0106 'fn wrong(w: &word.Word32) { mem.drop(host.Held.{ w: w, here: [] }); }'
wrong "$1" E0106 'fn wrong(w: &word.Word32) { mem.drop(host.Running.{ w: w, here: [] }); }'
wrong "$1" E0106 'fn wrong(w: &word.Word32) { host.unlock(w); }'
wrong "$1" E0207 'struct Quiet {} impl host.Refuse for Quiet { fn refuse(self) -> never {} } fn wrong(w: &word.Word32) { mem.drop(host.lock(w, Quiet.{})); }'
wrong "$1" E0802 'fn wrong(w: &word.Word32) { let mut g = Option.Some(host.lock(w, Poisoned.{})); scope { spawn { g = Option.None; } } }'
wrong "$1" E0802 'fn wrong(w: &word.Word32) { let mut g = host.once_begin(w); scope { spawn { g = Option.None; } } }'
[ "$rc" != 0 ] || echo "held.sh: ok"
exit "$rc"
