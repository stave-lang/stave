. "$ROOT/tools/ci-step/be-gate/a64_lib.sh"
ac_dir="$OUT/a64c"
rm -rf "$ac_dir"
mkdir -p "$ac_dir"
ac_bad() {
  echo "stage1-be-gate: a64c: $*"
  fail=1
}
ac_skip() {
  if a64_require_leg; then ac_bad "$* (required by STAVE_REQUIRE_LEGS)"; else echo "stage1-be-gate: a64c: SKIP ($*)"; fi
}
ac_emit() {
  _ac_w="$ac_dir/$2"
  mkdir -p "$_ac_w"
  _ac_rel=""
  if [ "$1" = opt ]; then _ac_rel=--release; fi
  if ! timeout 300 "$STAGE1" check --target aarch64-linux $_ac_rel "--dump=$1" --dump-dir "$_ac_w" "$3" > "$_ac_w/check.log" 2>&1; then
    ac_bad "$3 ($1): $(head -n 1 "$_ac_w/check.log")"
    return 1
  fi
  if ! timeout 300 "$BETOOL" emit "$_ac_w/$1.txt" > "$_ac_w/$1.objin" 2> "$_ac_w/emit.log"; then
    ac_bad "$3 ($1): $(head -n 1 "$_ac_w/emit.log")"
    return 1
  fi
}
ac_callers() {
  ac_cc=""
  if command -v clang >/dev/null 2>&1; then
    ac_cc="clang --target=aarch64-linux-gnu"
  elif command -v aarch64-linux-gnu-gcc >/dev/null 2>&1; then
    ac_cc=aarch64-linux-gnu-gcc
  fi
  ac_ld=$(command -v aarch64-linux-gnu-ld || command -v ld.lld || :)
  if [ -z "$ac_cc" ] || [ -z "$ac_ld" ]; then
    ac_skip "C callers: no C compiler or linker for aarch64-linux"
    return 0
  fi
  ac_n=0
  for ac_o in -O0 -O2; do
    # shellcheck disable=SC2086
    if ! $ac_cc $ac_o -ffreestanding -fno-pic -fno-stack-protector -Wall -Werror -c "$ROOT/tests/c-callers/exports.c" -o "$ac_dir/caller$ac_o.o" 2> "$ac_dir/cc.log"; then
      ac_bad "exports.c $ac_o: $(head -n 1 "$ac_dir/cc.log")"
      return 0
    fi
  done
  for ac_m in ir opt; do
    ac_emit "$ac_m" "callers-$ac_m" "$ROOT/tests/c-callers/exports.stv" || continue
    ac_b="$ac_dir/callers-$ac_m/$ac_m"
    # shellcheck disable=SC2086
    if ! awk -f "$ROOT/tools/ci-step/be-gate/objin_as.awk" "$ac_b.objin" > "$ac_b.s" || ! $ac_cc -c "$ac_b.s" -o "$ac_b.o" 2> "$ac_b.log"; then
      ac_bad "exports.stv ($ac_m) as assembly: $(head -n 1 "$ac_b.log")"
      continue
    fi
    for ac_o in -O0 -O2; do
      if ! "$ac_ld" -static -e ca_start -o "$ac_b$ac_o.elf" "$ac_dir/caller$ac_o.o" "$ac_b.o" 2> "$ac_b.log"; then
        ac_bad "C caller $ac_o ($ac_m): $(head -n 1 "$ac_b.log")"
        continue
      fi
      a64_run_elf 60 "$ac_b$ac_o.elf" "$ac_b.out" "$ac_b.err" < /dev/null
      if [ "$a64_exit" != 0 ] || [ "$(cat "$ac_b.out")" != "exports ok" ]; then
        ac_bad "C caller $ac_o ($ac_m): exit $a64_exit, the number of the first failing check of tests/c-callers/exports.c"
        continue
      fi
      ac_n=$((ac_n + 1))
    done
  done
  echo "stage1-be-gate: a64c: $ac_n of 4 C callers passed"
}
ac_faults() {
  if ! command -v python3 >/dev/null 2>&1; then
    ac_skip "faults: no python3"
    return 0
  fi
  for ac_m in debug release; do
    mkdir -p "$ac_dir/faults-$ac_m"
    ac_rel=""
    if [ "$ac_m" = release ]; then ac_rel=--release; fi
    for ac_p in ready_loop ready_thread unwrap_none workers fault_all mtime fault_main dispatch_trace; do
      if ! timeout 300 "$STAGE1" build --target aarch64-linux $ac_rel "$ROOT/tests/runtime-faults/$ac_p.stv" -o "$ac_dir/faults-$ac_m/$ac_p" > "$ac_dir/build.log" 2>&1; then
        ac_bad "$ac_p ($ac_m): $(head -n 1 "$ac_dir/build.log")"
        return 0
      fi
    done
    # shellcheck disable=SC2086
    timeout 900 python3 -I "$ROOT/tools/ci-step/guards/faults.py" "$ac_dir/faults-$ac_m" $a64_exec > "$ac_dir/faults-$ac_m.txt" 2>&1 || ac_bad "faults ($ac_m): faults.py exit $?"
    while IFS= read -r ac_l; do
      case "$ac_l" in
        "ok "*) ;;
        "skip "*) echo "stage1-be-gate: a64c: faults ($ac_m): $ac_l" ;;
        *) ac_bad "faults ($ac_m): $ac_l" ;;
      esac
    done < "$ac_dir/faults-$ac_m.txt"
    ac_n=$(grep -c '^ok ' "$ac_dir/faults-$ac_m.txt" || :)
    if [ "$ac_n" = 0 ]; then ac_bad "faults ($ac_m): faults.py reported no check"; fi
    echo "stage1-be-gate: a64c: $ac_n fault checks passed ($ac_m)"
  done
}
if a64_probe_runner; then
  be_stage1
  ac_callers
  ac_faults
fi
