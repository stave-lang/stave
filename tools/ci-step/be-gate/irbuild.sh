# Gate of `stage1 ir build` (`stage1/src/ir_build.stv`, `std/io.stv` atomic writes): builds
# `stage1`, then compares `stage1 ir build` against `stave ir build` (exit status 0/1/2/3 and
# byte-for-byte ELF64 equality via `cmp -s`) across:
# - every corpus `x86_64-linux` text (`debug ir`, `release opt`);
# - `debug lowered` and `release lowered` texts (`lir` -> `checked` proven-check removal + ELF64),
#   `release checked` texts, `debug checked` emit-form texts (stack section), `release checked`
#   emit-form texts (base passes + stack section), and `release opt` emit-form texts (stack
#   section) for a slice of roots, `bounds`/`contract`/`effects` conformance roots, plus `stage1`
#   and `stage1/betool`;
# - the fixed `accept/*.ir` and `refuse/*.ir` texts of `tools/ci-step/be-gate/x64mod-texts`.
if [ -z "${STAVE_GOLDEN:-}" ] || ! command -v golden_manifest_init >/dev/null 2>&1; then . "$ROOT/tools/ci-step/golden-lib.sh"; fi
ib_min_debug=507
ib_min_release=508
ib_min_lowered=40
ib_min_accept=14
ib_min_refuse=20
ib_min_stack=10

ib_dir="$OUT/irbuild"
rm -rf "$ib_dir"
mkdir -p "$ib_dir/extras" "$ib_dir/run" "$ib_dir/probes" "$ib_dir/probes/def/sub"

if [ "$STAVE_GOLDEN" = off ]; then
  be_stage1
  ib_gen="$S0"
elif [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  if [ ! -x "$STAVE_STAGE1_BIN" ]; then
    echo "stage1-be-gate: irbuild: STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN" >&2
    exit 2
  fi
  STAGE1="$STAVE_STAGE1_BIN"
  ib_gen="$STAGE1"
else
  if [ ! -x "$STAGE1" ]; then be_stage1; fi
  ib_gen="$STAGE1"
fi

ib_t0=$(date +%s)
{
  printf 'compiler %s/compiler\n' "$ROOT"
  printf 'betool %s/compiler/betool\n' "$ROOT"
  head -n 15 "$OUT/roots.txt"
  awk '$2 ~ /\/conformance\/effects\// || $2 ~ /\/conformance\/run\/(bounds_|contract_)/' "$OUT/roots.txt"
} | awk '!seen[$2]++' > "$ib_dir/extra-roots.txt"

awk '{
  print "erel", $1, $2
  print "rlir", $1, $2
  print "edbg", $1, $2
  print "dlir", $1, $2
}' "$ib_dir/extra-roots.txt" > "$ib_dir/extra-jobs.txt"

ROOT="$ROOT" STAVE_GOLDEN="$STAVE_GOLDEN" IB_S0="$ib_gen" IB_S1="$STAGE1" IB_EDIR="$ib_dir/extras" xargs -P "${STAVE_JOBS:-$(nproc)}" -L 1 sh -c '
  . "$ROOT/tools/ci-step/corpus-lib.sh"
  kind="$1"; id="$2"; root="$3"
  d="$IB_EDIR/$id"
  mkdir -p "$d"
  case "$kind" in
    dlir)
      mkdir -p "$d/dlir"
      timeout 120 "$IB_S0" check --dump=lir --dump-dir "$d/dlir" "$root" > /dev/null 2>&1 && mv "$d/dlir/lir.txt" "$d/debug.lir" || rm -f "$d/debug.lir"
      rm -rf "$d/dlir"
      [ -s "$d/debug.lir" ] && corpus_norm_root "$d/debug.lir" || rm -f "$d/debug.lir"
      ;;
    rlir)
      mkdir -p "$d/chk"
      timeout 120 "$IB_S0" check --release --dump=lir,ir --dump-dir "$d/chk" "$root" > /dev/null 2>&1 || true
      [ -s "$d/chk/lir.txt" ] && mv "$d/chk/lir.txt" "$d/rel.lir" || rm -f "$d/rel.lir"
      [ -s "$d/chk/ir.txt" ] && mv "$d/chk/ir.txt" "$d/rel.checked.ir" || rm -f "$d/rel.checked.ir"
      rm -rf "$d/chk"
      [ -s "$d/rel.lir" ] && corpus_norm_root "$d/rel.lir" || rm -f "$d/rel.lir"
      [ -s "$d/rel.checked.ir" ] && corpus_norm_root "$d/rel.checked.ir" || rm -f "$d/rel.checked.ir"
      ;;
    edbg)
      timeout 120 "$IB_S0" ir emit "$root" -o "$d/emit.debug.ir" > /dev/null 2>&1 || rm -f "$d/emit.debug.ir"
      [ -s "$d/emit.debug.ir" ] && corpus_norm_root "$d/emit.debug.ir" || rm -f "$d/emit.debug.ir"
      ;;
    erel)
      timeout 120 "$IB_S0" ir emit --release "$root" -o "$d/emit.rel.ir" > /dev/null 2>&1 || rm -f "$d/emit.rel.ir"
      if [ -s "$d/emit.rel.ir" ]; then
        corpus_norm_root "$d/emit.rel.ir"
        timeout 120 "$IB_S1" ir opt "$d/emit.rel.ir" > "$d/emit.opt.ir" 2>/dev/null || rm -f "$d/emit.opt.ir"
        [ -s "$d/emit.opt.ir" ] || rm -f "$d/emit.opt.ir"
      else
        rm -f "$d/emit.rel.ir"
      fi
      ;;
  esac
' _ < "$ib_dir/extra-jobs.txt"

{
  corpus_texts x86_64-linux debug ir | sed 's/^/debug /'
  corpus_texts x86_64-linux release opt | sed 's/^/release /'
  find "$ib_dir/extras" -name 'debug.lir' -o -name 'rel.lir' | LC_ALL=C sort | sed 's/^/lowered /'
  find "$ib_dir/extras" -name 'rel.checked.ir' | LC_ALL=C sort | sed 's/^/rchecked /'
  find "$ib_dir/extras" \( -name 'emit.debug.ir' -o -name 'emit.rel.ir' -o -name 'emit.opt.ir' \) | LC_ALL=C sort | sed 's/^/stack /'
  find "$ROOT/tools/ci-step/be-gate/x64mod-texts/accept" -name '*.ir' | LC_ALL=C sort | sed 's/^/accept /'
  find "$ROOT/tools/ci-step/be-gate/x64mod-texts/refuse" -name '*.ir' | LC_ALL=C sort | sed 's/^/refuse /'
} | awk '{ print NR, $0 }' > "$ib_dir/inputs.txt"

ib_t1=$(date +%s)
if [ "$STAVE_GOLDEN" = off ]; then
IB_S0="$S0" IB_S1="$STAGE1" IB_RDIR="$ib_dir/run" xargs -P "${STAVE_JOBS:-$(nproc)}" -L 1 sh -c '
  id="$1"; tag="$2"; f="$3"
  d="$IB_RDIR/$id"
  mkdir -p "$d"
  x0=0; timeout 300 "$IB_S0" ir build "$f" -o "$d/s0.elf" > /dev/null 2> "$d/s0.err" || x0=$?
  x1=0; timeout 300 "$IB_S1" ir build "$f" -o "$d/s1.elf" > /dev/null 2> "$d/s1.err" || x1=$?
  res="OK $tag $x0"
  if [ "$x0" != "$x1" ]; then
    m0=$(head -n 1 "$d/s0.err" 2>/dev/null | tr "\n" " ")
    m1=$(head -n 1 "$d/s1.err" 2>/dev/null | tr "\n" " ")
    res="FAIL $tag $f: exit stage0=$x0 stage1=$x1 (stage0: $m0| stage1: $m1)"
  elif [ "$x0" = 0 ]; then
    if [ ! -f "$d/s0.elf" ] || [ ! -f "$d/s1.elf" ]; then
      res="FAIL $tag $f: exited 0 but ELF output missing"
    elif [ "$(stat -c %a "$d/s1.elf")" != "755" ]; then
      res="FAIL $tag $f: mode is $(stat -c %a "$d/s1.elf"), expected 755"
    elif ! cmp -s "$d/s0.elf" "$d/s1.elf"; then
      res="FAIL $tag $f: ELF bytes differ ($(cmp "$d/s0.elf" "$d/s1.elf" 2>&1 | head -n 1))"
    elif [ "$tag" = "refuse" ]; then
      res="FAIL $tag $f: fixed refuse text exited 0"
    fi
  elif [ "$tag" = "accept" ]; then
    res="FAIL $tag $f: fixed accept text exited $x0"
  fi
  rm -f "$d/s0.elf" "$d/s1.elf"
  printf "%s\n" "$res"
' _ < "$ib_dir/inputs.txt" > "$ib_dir/results.txt"
else
IB_S1="$STAGE1" IB_RDIR="$ib_dir/run" xargs -P "${STAVE_JOBS:-$(nproc)}" -L 1 sh -c '
  id="$1"; tag="$2"; f="$3"
  d="$IB_RDIR/$id"
  mkdir -p "$d"
  x1=0; timeout 300 "$IB_S1" ir build "$f" -o "$d/s1.elf" > /dev/null 2> "$d/s1.err" || x1=$?
  res="OK $tag $x1"
  if [ "$x1" = 0 ]; then
    if [ ! -f "$d/s1.elf" ]; then
      res="FAIL $tag $f: exited 0 but ELF output missing"
    elif [ "$(stat -c %a "$d/s1.elf")" != "755" ]; then
      res="FAIL $tag $f: mode is $(stat -c %a "$d/s1.elf"), expected 755"
    elif [ "$tag" = "refuse" ]; then
      res="FAIL $tag $f: fixed refuse text exited 0"
    fi
  elif [ "$tag" = "accept" ]; then
    res="FAIL $tag $f: fixed accept text exited $x1"
  elif [ "$tag" = "refuse" ]; then
    if [ "$x1" != 1 ] && [ "$x1" != 2 ] && [ "$x1" != 3 ]; then
      res="FAIL $tag $f: fixed refuse text exited $x1, expected 1, 2, or 3"
    fi
  elif [ "$x1" != 1 ] && [ "$x1" != 2 ]; then
    m1=$(head -n 1 "$d/s1.err" 2>/dev/null | tr "\n" " ")
    res="FAIL $tag $f: unexpected exit $x1 ($m1)"
  fi
  printf "%s\n" "$res"
' _ < "$ib_dir/inputs.txt" > "$ib_dir/results.txt"
ib_manifest="$ib_dir/manifest.tmp"
golden_manifest_init "$ib_manifest"
: > "$ib_dir/add.list"
: > "$ib_dir/elfs.rm"
awk -v root="$ROOT/" -v w="$OUT/w/" -v ed="$ib_dir/extras/" '
  FILENAME == ARGV[1] { r = $2; if (index(r, root) == 1) r = substr(r, length(root) + 1); roots[$1] = r; next }
  FILENAME == ARGV[2] { r = $2; if (index(r, root) == 1) r = substr(r, length(root) + 1); eroot[$1] = r; next }
  {
    id = $1; tag = $2; f = $3
    if (tag == "debug" || tag == "release") {
      rel = f; if (index(rel, w) == 1) rel = substr(rel, length(w) + 1)
      split(rel, a, "/"); rid = a[1]; lvl = a[3]; sub(/\.txt$/, "", lvl)
      rpath = (rid in roots) ? roots[rid] : rid
      key = tag "/" rpath "/" lvl ".elf"
    } else if (tag == "lowered" || tag == "rchecked" || tag == "stack") {
      rel = f; if (index(rel, ed) == 1) rel = substr(rel, length(ed) + 1)
      split(rel, a, "/"); eid = a[1]; fname = a[2]
      rpath = (eid in eroot) ? eroot[eid] : eid
      key = tag "/" rpath "/" fname ".elf"
    } else {
      m = split(f, a, "/"); fname = a[m]; sub(/\.ir$/, "", fname)
      key = tag "/" fname
    }
    print id, tag, f, key
  }' "$OUT/roots.txt" "$ib_dir/extra-roots.txt" "$ib_dir/inputs.txt" > "$ib_dir/keys.txt"
while read -r ib_id ib_tag ib_f ib_key; do
  [ -n "$ib_id" ] || continue
  ib_d="$ib_dir/run/$ib_id"
  if [ -f "$ib_d/s1.elf" ]; then
    printf '%s\t%s\n' "$ib_key" "$ib_d/s1.elf" >> "$ib_dir/add.list"
    printf '%s\n' "$ib_d/s1.elf" >> "$ib_dir/elfs.rm"
  elif [ "$ib_tag" = refuse ] && [ -f "$ib_d/s1.err" ]; then
    awk -v old="$ib_f" -v rep="$ib_key.ir" '
      { while ((idx = index($0, old)) > 0) $0 = substr($0, 1, idx - 1) rep substr($0, idx + length(old)); print }' "$ib_d/s1.err" > "$ib_d/s1.err.norm"
    printf '%s\t%s\n' "$ib_key.err" "$ib_d/s1.err.norm" >> "$ib_dir/add.list"
  fi
done < "$ib_dir/keys.txt"
golden_manifest_add_list "$ib_manifest" "$ib_dir/add.list" || fail=1
if [ -s "$ib_dir/elfs.rm" ]; then xargs rm -f < "$ib_dir/elfs.rm"; fi
fi
ib_t2=$(date +%s)

if grep '^FAIL ' "$ib_dir/results.txt"; then
  fail=1
fi
ib_total=$(grep -c . "$ib_dir/results.txt" || true)
ib_eq=$(grep -c -E '^OK [^ ]+ 0$' "$ib_dir/results.txt" || true)
ib_dbg=$(grep -c '^OK debug 0$' "$ib_dir/results.txt" || true)
ib_rel=$(grep -c '^OK release 0$' "$ib_dir/results.txt" || true)
ib_low=$(grep -c '^OK lowered 0$' "$ib_dir/results.txt" || true)
ib_rchk=$(grep -c '^OK rchecked 0$' "$ib_dir/results.txt" || true)
ib_stk=$(grep -c '^OK stack 0$' "$ib_dir/results.txt" || true)
ib_acc=$(grep -c '^OK accept 0$' "$ib_dir/results.txt" || true)
ib_ref=$(grep -c -E '^OK refuse [123]$' "$ib_dir/results.txt" || true)
ib_othref=$(grep -c -E '^OK (debug|release|lowered|rchecked|stack) [123]$' "$ib_dir/results.txt" || true)

# CLI, target, level, default-output, umask 077, symlink replacement, and running-binary overwrite probes.
ib_p="$ib_dir/probes"
cat > "$ib_p/hello.ir" <<'EOF'
stave.ir 4 "x86_64-linux-v2" debug checked
type t0 int u size
type t1 ptr const t0
type t2 int s 32
main @1
fn @0 runtime.start.entry(t1) known {
b0(%0: t1):
  %1 = call t2 @1
  unreachable
}
fn @1 main.main() -> t2 {
b0():
  ret 0
}
EOF
sed 's/"x86_64-linux-v2"/"aarch64-linux"/' "$ib_p/hello.ir" > "$ib_p/a64.ir"
sed 's/"x86_64-linux-v2"/"gpu-sm86"/' "$ib_p/hello.ir" > "$ib_p/gpu.ir"
sed 's/debug checked/release lowered/' "$ib_p/hello.ir" > "$ib_p/lowered.ir"
sed 's/"x86_64-linux-v2"/"aarch64-linux"/' "$ib_p/lowered.ir" > "$ib_p/a64_lowered.ir"
sed 's/"x86_64-linux-v2"/"aarch64-linux+sve"/' "$ib_p/hello.ir" > "$ib_p/sve.ir"
cat > "$ib_p/lowered_refuted.ir" <<'EOF'
stave.ir 4 "x86_64-linux-v2" debug lowered
type t0 int u size
type t1 ptr const t0
type t2 int s 32
type t3 bool
site 0 "src/main.stv" 3 5 main.main
main @2
fn @0 runtime.panic.requires_failed() known {
b0():
  panic.contract ()
  unreachable
}
fn @1 runtime.start.entry(t1) known {
b0(%0: t1):
  %1 = call t2 @2
  unreachable
}
fn @2 main.main() -> t2 {
b0():
  %0 = lt t3 5 3
  cbr %0 b1() b2()
b1():
  ret 0
b2():
  call () @0 !0
  unreachable
}
EOF
cp "$ib_p/hello.ir" "$ib_p/def/sub/hello.ir"
cp "$ib_p/hello.ir" "$ib_p/def/..ir"
cp "$ib_p/hello.ir" "$ib_p/def/-bad.ir"

ib_expect_exit() {
  want="$1"; label="$2"; shift 2
  got=0
  "$@" > /dev/null 2> "$ib_p/probe.err" || got=$?
  if [ "$got" != "$want" ]; then
    echo "stage1-be-gate: irbuild: probe '$label' exited $got, expected $want ($(head -n 1 "$ib_p/probe.err" 2>/dev/null))"
    fail=1
  fi
}

ib_expect_exit 0 "aarch64 target" "$STAGE1" ir build "$ib_p/a64.ir" -o "$ib_p/a64.elf"
ib_expect_exit 0 "aarch64 lowered target" "$STAGE1" ir build "$ib_p/a64_lowered.ir" -o "$ib_p/a64l.elf"
for ib_a in a64 a64l; do
  if [ "$(od -An -tu2 -j18 -N2 "$ib_p/$ib_a.elf" 2>/dev/null | tr -d ' ')" != 183 ]; then
    echo "stage1-be-gate: irbuild: $ib_a.elf is no EM_AARCH64 file"
    fail=1
  fi
done
ib_expect_exit 2 "sve target" "$STAGE1" ir build "$ib_p/sve.ir" -o "$ib_p/sve.elf"
ib_expect_exit 2 "gpu target" "$STAGE1" ir build "$ib_p/gpu.ir" -o "$ib_p/gpu.elf"
if [ "$STAVE_GOLDEN" = off ]; then
  ib_expect_exit 0 "level lowered stage0" "$S0" ir build "$ib_p/lowered.ir" -o "$ib_p/low.s0"
  ib_expect_exit 0 "level lowered stage1" "$STAGE1" ir build "$ib_p/lowered.ir" -o "$ib_p/low.elf"
  if [ ! -f "$ib_p/low.elf" ] || ! cmp -s "$ib_p/low.s0" "$ib_p/low.elf"; then
    echo "stage1-be-gate: irbuild: lowered ELF missing or differs from stage0"
    fail=1
  fi
  ib_expect_exit 1 "refuted lowered contract stage0" "$S0" ir build "$ib_p/lowered_refuted.ir" -o "$ib_p/ref.s0"
  ib_expect_exit 1 "refuted lowered contract stage1" "$STAGE1" ir build "$ib_p/lowered_refuted.ir" -o "$ib_p/ref.s1"
else
  ib_expect_exit 0 "level lowered stage1" "$STAGE1" ir build "$ib_p/lowered.ir" -o "$ib_p/low.elf"
  if [ ! -f "$ib_p/low.elf" ] || [ "$(stat -c %a "$ib_p/low.elf")" != "755" ]; then
    echo "stage1-be-gate: irbuild: lowered ELF missing or bad mode"
    fail=1
  else
    golden_manifest_add "$ib_manifest" "probes/lowered.elf" "$ib_p/low.elf" || fail=1
  fi
  ib_expect_exit 1 "refuted lowered contract stage1" "$STAGE1" ir build "$ib_p/lowered_refuted.ir" -o "$ib_p/ref.s1"
fi
cat > "$ib_p/lowered_call_refuted.ir" <<'EOF'
stave.ir 4 "x86_64-linux-v2" debug lowered
type t0 int u size
type t1 ptr const t0
type t2 int s 32
type t3 int u 32
type t4 bool
site 0 "src/main.stv" 2 5 main.need_pos
site 1 "src/main.stv" 6 12 main.main
main @3
fn @0 runtime.panic.requires_failed() known {
b0():
  panic.contract ()
  unreachable
}
fn @1 runtime.start.entry(t1) known {
b0(%0: t1):
  %1 = call t2 @3
  unreachable
}
fn @2 main.need_pos(t3) -> t3 {
b0(%0: t3):
  %1 = gt t4 %0 0
  cbr %1 b1() b2()
b1():
  ret %0
b2():
  call () @0 !0
  unreachable
}
fn @3 main.main() -> t2 {
b0():
  %0 = call t3 @2 0 !1
  %1 = cast.wrap t2 %0
  ret %1
}
EOF
if [ "$STAVE_GOLDEN" = off ]; then
  ib_expect_exit 1 "refuted lowered call stage0" "$S0" ir build "$ib_p/lowered_call_refuted.ir" -o "$ib_p/cref.s0"
fi
ib_expect_exit 1 "refuted lowered call stage1" "$STAGE1" ir build "$ib_p/lowered_call_refuted.ir" -o "$ib_p/cref.s1"
ib_expect_exit 2 "bad stem ..ir" sh -c "cd '$ib_p/def' && '$STAGE1' ir build ..ir"
ib_expect_exit 2 "bad stem -bad.ir" sh -c "cd '$ib_p/def' && '$STAGE1' ir build -bad.ir"
ib_expect_exit 2 "unknown flag -o=foo" "$STAGE1" ir build "$ib_p/hello.ir" -o=foo

ib_expect_exit 0 "default output ./hello" sh -c "cd '$ib_p/def' && '$STAGE1' ir build sub/hello.ir"
if [ "$STAVE_GOLDEN" = off ]; then
  "$S0" ir build "$ib_p/def/sub/hello.ir" -o "$ib_p/def/hello.s0" 2> /dev/null || { echo "stage1-be-gate: irbuild: stage0 failed default-out probe"; fail=1; }
  if [ ! -f "$ib_p/def/hello" ] || ! cmp -s "$ib_p/def/hello" "$ib_p/def/hello.s0"; then
    echo "stage1-be-gate: irbuild: default output ./hello missing or differs from stage0"
    fail=1
  fi
elif [ ! -f "$ib_p/def/hello" ] || [ "$(stat -c %a "$ib_p/def/hello")" != "755" ]; then
  echo "stage1-be-gate: irbuild: default output ./hello missing or bad mode"
  fail=1
else
  golden_manifest_add "$ib_manifest" "probes/default_hello.elf" "$ib_p/def/hello" || fail=1
fi

(umask 077 && "$STAGE1" ir build "$ib_p/hello.ir" -o "$ib_p/um755")
if [ "$(stat -c '%a' "$ib_p/um755")" != "755" ]; then
  echo "stage1-be-gate: irbuild: umask 077 gave mode $(stat -c '%a' "$ib_p/um755"), expected 755"
  fail=1
elif [ "$STAVE_GOLDEN" != off ]; then
  golden_manifest_add "$ib_manifest" "probes/um755.elf" "$ib_p/um755" || fail=1
fi

cat > "$ib_p/wmode.stv" <<EOF
import std.io;
import std.mem;

fn main() -> i32 {
    if io.write_file_mode("$ib_p/wm755", mem.str_bytes("a"), 493).is_err() { return 1; }
    if io.write_file_mode("$ib_p/wm640", mem.str_bytes("b"), 416).is_err() { return 2; }
    return 0;
}
EOF
"$ib_gen" ir emit "$ib_p/wmode.stv" -o "$ib_p/wmode.ir"
"$STAGE1" ir build "$ib_p/wmode.ir" -o "$ib_p/wmode"
(umask 077 && "$ib_p/wmode")
if [ "$(stat -c '%a' "$ib_p/wm755")" != "755" ] || [ "$(stat -c '%a' "$ib_p/wm640")" != "640" ]; then
  echo "stage1-be-gate: irbuild: write_file_mode under umask 077 gave $(stat -c '%a' "$ib_p/wm755")/$(stat -c '%a' "$ib_p/wm640"), expected 755/640"
  fail=1
fi

printf 'keep' > "$ib_p/sym_target"
ln -s "$ib_p/sym_target" "$ib_p/sym_out"
"$STAGE1" ir build "$ib_p/hello.ir" -o "$ib_p/sym_out"
if [ -L "$ib_p/sym_out" ] || [ "$(cat "$ib_p/sym_target")" != "keep" ]; then
  echo "stage1-be-gate: irbuild: output symlink was followed instead of replaced"
  fail=1
elif [ "$STAVE_GOLDEN" != off ]; then
  golden_manifest_add "$ib_manifest" "probes/sym_out.elf" "$ib_p/sym_out" || fail=1
fi

cat > "$ib_p/slow.stv" <<EOF
import std.io;
import std.mem;
import std.time;

fn main() -> i32 {
    let _ = io.write_file("$ib_p/ready", mem.str_bytes("1"));
    let t0 = time.now_ns();
    while time.now_ns() - t0 < 400000000 {}
    return 11;
}
EOF
cat > "$ib_p/fast.stv" <<'EOF'
fn main() -> i32 {
    return 22;
}
EOF
"$ib_gen" ir emit "$ib_p/slow.stv" -o "$ib_p/slow.ir"
"$ib_gen" ir emit "$ib_p/fast.stv" -o "$ib_p/fast.ir"
"$STAGE1" ir build "$ib_p/slow.ir" -o "$ib_p/runbin"
"$ib_p/runbin" &
ib_bg=$!
ib_wait=0
while [ ! -f "$ib_p/ready" ] && [ "$ib_wait" -lt 400 ]; do
  ib_wait=$((ib_wait + 1))
  perl -e 'select undef, undef, undef, 0.01'
done
if [ ! -f "$ib_p/ready" ]; then
  echo "stage1-be-gate: irbuild: slow test binary did not reach running state"
  fail=1
elif ! "$STAGE1" ir build "$ib_p/fast.ir" -o "$ib_p/runbin" 2> "$ib_p/etxt.err"; then
  echo "stage1-be-gate: irbuild: overwrite of running binary failed: $(cat "$ib_p/etxt.err")"
  fail=1
fi
ib_bg_exit=0
wait "$ib_bg" || ib_bg_exit=$?
ib_new_exit=0
"$ib_p/runbin" || ib_new_exit=$?
ib_leftovers=$(find "$ib_p" -maxdepth 1 -name '.runbin.tmp.*' | wc -l)
if [ "$ib_bg_exit" != 11 ] || [ "$ib_new_exit" != 22 ] || [ "$ib_leftovers" != 0 ]; then
  echo "stage1-be-gate: irbuild: running-binary overwrite mismatch (old=$ib_bg_exit new=$ib_new_exit leftovers=$ib_leftovers)"
  fail=1
fi

for ib_chk in "debug:$ib_dbg:$ib_min_debug" "release:$ib_rel:$ib_min_release" "lowered:$ib_low:$ib_min_lowered" "stack:$ib_stk:$ib_min_stack" "accept:$ib_acc:$ib_min_accept" "refuse:$ib_ref:$ib_min_refuse"; do
  ib_name="${ib_chk%%:*}"
  ib_rest="${ib_chk#*:}"
  if [ "${ib_rest%%:*}" -lt "${ib_rest#*:}" ]; then
    echo "stage1-be-gate: irbuild: $ib_name: ${ib_rest%%:*} texts, floor is ${ib_rest#*:}"
    fail=1
  fi
done
if [ "$ib_eq" = 0 ]; then
  echo "stage1-be-gate: irbuild: 0 compared equal"
  fail=1
fi

if [ "$STAVE_GOLDEN" != off ]; then
  golden_manifest_finish be irbuild.sha "$ib_manifest" || fail=1
fi

echo "stage1-be-gate: irbuild: $ib_total compared, $ib_eq equal (debug $ib_dbg, release $ib_rel, lowered $ib_low, release-checked $ib_rchk, stack $ib_stk, fixed $ib_acc); refused $ib_ref fixed + $ib_othref corpus; $((ib_t1 - ib_t0)) s prep, $((ib_t2 - ib_t1)) s compare"
