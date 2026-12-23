# Gate of the object writer's dynamic file (contracts/obj-input.md "Dynamic file"), sourced by
# stage1-be-gate.sh. stage0 writes no dynamic image, so the inputs are the checked-in texts
# tests/objin/*.objin. For each T.objin:
#   - `betool objin T.objin` (the text read and printed back): equal to T.objin;
#   - `betool link T.objin -o FILE`; R = `readelf -lWdr --dyn-syms FILE`, then the `.symtab` part
#     of `readelf -sW FILE`: R shows the lines `objdyn_want T` lists, in that order, and none of
#     the lines it marks absent; when T.readelf exists, `readelf -lWdr --dyn-syms FILE` equals it
#     (STAVE_BLESS=1 rewrites every T.readelf);
#   - on an x86-64 host, FILE runs and exits 0 (each program checks what it loaded itself).
if [ "${BE_K:-1}" -gt 1 ]; then
  echo "stage1-be-gate: objdyn: skipped on shard ${BE_SHARD:-$BE_K/${BE_N:-?}}"
else
objdyn_dir="$OUT/objdyn"
mkdir -p "$objdyn_dir"
objdyn_n=0
objdyn_eq=0
objdyn_ran=0
if [ "$STAVE_GOLDEN" != off ]; then
  golden_manifest_init "$objdyn_dir/manifest.tmp"
  : > "$objdyn_dir/transcript.txt"
fi

# objdyn_want T: one extended regular expression per line, which lines of R match in this order;
# a line `!RE`: no line of R matches RE.
objdyn_want() {
  echo '^ +INTERP '
  echo 'Requesting program interpreter: /lib64/ld-linux-x86-64\.so\.2\]$'
  if [ "$1" = data_after_got ]; then
    # .dynamic 0x4022c0, the GOT 0x402350..0x402368, .data at the next 64 (0x402380, file
    # 0x380), .bss at 0x402390
    echo '^ +LOAD +0x0002c0 0x00000000004022c0 0x00000000004022c0 0x0000c8 0x0000e0 RW +0x1000$'
  fi
  echo '^ +DYNAMIC .* RW +0x8$'
  echo '^ +GNU_STACK .* RW +0x10$'
  case "$1" in
    dlsym_getpid|needed_two)
      echo '^ +03 +\.dynamic \.got *$'
      if [ "$1" = needed_two ]; then
        echo 'contains 10 entries:$'
        echo '\(NEEDED\) +Shared library: \[libc\.so\.6\]$'
        echo '\(NEEDED\) +Shared library: \[libm\.so\.6\]$'
      else
        echo 'contains 9 entries:$'
        echo '\(NEEDED\) +Shared library: \[libc\.so\.6\]$'
      fi
      echo '\(RELASZ\) +72 \(bytes\)$'
      echo "'\\.rela\\.dyn' at offset .* contains 3 entries:\$"
      echo 'R_X86_64_GLOB_DAT .* dlopen \+ 0$'
      echo 'R_X86_64_GLOB_DAT .* dlsym \+ 0$'
      echo 'R_X86_64_GLOB_DAT .* dlerror \+ 0$'
      echo "'\\.dynsym' contains 4 entries:\$"
      echo "'\\.symtab'"
      echo 'FUNC +GLOBAL +DEFAULT +UND dlopen$'
      echo 'FUNC +GLOBAL +DEFAULT +UND dlsym$'
      echo 'FUNC +GLOBAL +DEFAULT +UND dlerror$'
      ;;
    needed_no_import)
      # no GOT, no .rela.dyn, no DT_RELA*; .dynsym holds the null symbol only
      echo '^ +03 +\.dynamic *$'
      echo 'Dynamic section at offset 0x1f0 contains 6 entries:$'
      echo '\(NEEDED\) +Shared library: \[libc\.so\.6\]$'
      echo 'There are no relocations in this file'
      echo "'\\.dynsym' contains 1 entr"
      echo '!RELA'
      echo '!GLOB_DAT'
      echo '!\.got'
      ;;
    data_after_got)
      echo '^ +03 +\.dynamic \.got \.data \.bss *$'
      echo 'Dynamic section at offset 0x2c0 contains 9 entries:$'
      echo "'\\.rela\\.dyn' at offset .* contains 3 entries:\$"
      echo '^0+402360 .* R_X86_64_GLOB_DAT .* dlerror \+ 0$'
      echo "'\\.symtab'"
      echo 'FUNC +GLOBAL +DEFAULT +UND dlsym$'
      echo '0+402380 +8 OBJECT +GLOBAL +DEFAULT +[0-9]+ d$'
      echo '0+402390 +16 OBJECT +GLOBAL +DEFAULT +[0-9]+ z$'
      ;;
    *) echo '!' ;;
  esac
}

# objdyn_check T R: 0 when R shows what `objdyn_want T` lists; prints each miss.
objdyn_check() {
  objdyn_at=0
  objdyn_bad=0
  objdyn_want "$1" > "$2.want"
  while IFS= read -r objdyn_re; do
    case "$objdyn_re" in
      '!')
        echo "stage1-be-gate: objdyn: no expectations for $1 in be-gate/objdyn.sh"
        objdyn_bad=1
        ;;
      '!'*)
        if grep -Eq -- "${objdyn_re#!}" "$2"; then
          echo "stage1-be-gate: objdyn: $1: a line matches ${objdyn_re#!}"
          objdyn_bad=1
        fi
        ;;
      *)
        objdyn_hit=$(tail -n "+$((objdyn_at + 1))" "$2" | grep -En -m 1 -- "$objdyn_re" | cut -d: -f1)
        if [ -z "$objdyn_hit" ]; then
          echo "stage1-be-gate: objdyn: $1: no line matches $objdyn_re (after line $objdyn_at)"
          objdyn_bad=1
        else
          objdyn_at=$((objdyn_at + objdyn_hit))
        fi
        ;;
    esac
  done < "$2.want"
  return "$objdyn_bad"
}

for objdyn_f in "$ROOT"/tests/objin/*.objin; do
  [ -f "$objdyn_f" ] || continue
  objdyn_n=$((objdyn_n + 1))
  objdyn_t=$(basename "${objdyn_f%.objin}")
  objdyn_b="$objdyn_dir/$objdyn_t"
  objdyn_ok=1
  timeout 60 "$BETOOL" objin "$objdyn_f" > "$objdyn_b.rt.objin" 2>"$objdyn_b.err" || true
  if ! cmp -s "$objdyn_f" "$objdyn_b.rt.objin"; then
    echo "stage1-be-gate: objdyn: text read back differs: $objdyn_f $(head -c 300 "$objdyn_b.err" | tr '\n' ' ')"
    objdyn_ok=0
  fi
  rm -f "$objdyn_b"
  if ! timeout 60 "$BETOOL" link "$objdyn_f" -o "$objdyn_b" 2>"$objdyn_b.err"; then
    echo "stage1-be-gate: objdyn: link refused $objdyn_f: $(head -c 300 "$objdyn_b.err" | tr '\n' ' ')"
    fail=1
    continue
  fi
  timeout 60 readelf -lWdr --dyn-syms "$objdyn_b" > "$objdyn_b.readelf" 2>&1 || true
  cp "$objdyn_b.readelf" "$objdyn_b.all"
  timeout 60 readelf -sW "$objdyn_b" 2>&1 | sed -n "/'\\.symtab'/,\$p" >> "$objdyn_b.all" || true
  if ! objdyn_check "$objdyn_t" "$objdyn_b.all"; then objdyn_ok=0; fi
  if [ -n "${STAVE_BLESS:-}" ] && [ -f "${objdyn_f%.objin}.readelf" ]; then cp "$objdyn_b.readelf" "${objdyn_f%.objin}.readelf"; fi
  if [ -f "${objdyn_f%.objin}.readelf" ] && ! cmp -s "$objdyn_b.readelf" "${objdyn_f%.objin}.readelf"; then
    echo "stage1-be-gate: objdyn: readelf differs: $objdyn_f"
    diff "${objdyn_f%.objin}.readelf" "$objdyn_b.readelf" | head -20
    objdyn_ok=0
  fi
  if [ "$(uname -m)" = x86_64 ]; then
    chmod +x "$objdyn_b"
    objdyn_s=0
    timeout 60 "$objdyn_b" >/dev/null 2>&1 || objdyn_s=$?
    if [ "$objdyn_s" = 0 ]; then
      objdyn_ran=$((objdyn_ran + 1))
    else
      echo "stage1-be-gate: objdyn: $objdyn_f: the program exits $objdyn_s"
      objdyn_ok=0
    fi
  fi
  if [ "$objdyn_ok" = 1 ]; then objdyn_eq=$((objdyn_eq + 1)); else fail=1; fi
  if [ "$STAVE_GOLDEN" != off ]; then
    golden_manifest_add "$objdyn_dir/manifest.tmp" "$objdyn_t.rt.objin" "$objdyn_b.rt.objin" || fail=1
    golden_manifest_add "$objdyn_dir/manifest.tmp" "$objdyn_t.elf" "$objdyn_b" || fail=1
    golden_manifest_add "$objdyn_dir/manifest.tmp" "$objdyn_t.readelf" "$objdyn_b.all" || fail=1
    if [ "$(uname -m)" = x86_64 ]; then
      printf '%s ok=%s run=%s\n' "$objdyn_t" "$objdyn_ok" "$objdyn_s" >> "$objdyn_dir/transcript.txt"
    else
      printf '%s ok=%s\n' "$objdyn_t" "$objdyn_ok" >> "$objdyn_dir/transcript.txt"
    fi
  fi
done
if [ "$objdyn_n" = 0 ]; then
  echo "stage1-be-gate: objdyn: no text under tests/objin"
  fail=1
fi
echo "stage1-be-gate: objdyn: $objdyn_n compared, $objdyn_eq equal, $objdyn_ran ran"
if [ "$STAVE_GOLDEN" != off ]; then
  printf 'stage1-be-gate: objdyn: %s compared, %s equal, %s ran\n' "$objdyn_n" "$objdyn_eq" "$objdyn_ran" >> "$objdyn_dir/transcript.txt"
  golden_manifest_add "$objdyn_dir/manifest.tmp" "transcript.txt" "$objdyn_dir/transcript.txt" || fail=1
  golden_manifest_finish be objdyn.sha "$objdyn_dir/manifest.tmp" || fail=1
fi
fi
