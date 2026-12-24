function name(q) {
  sub(/^"/, "", q)
  sub(/"$/, "", q)
  if (q ~ /^[A-Za-z_][A-Za-z0-9_]*$/) return q
  if (!(q in ids)) ids[q] = "objin.s" (++nids)
  return ids[q]
}
function quoted(line, at, end) {
  at = index(line, "\"")
  end = length(line)
  while (substr(line, end, 1) != "\"") end--
  after = substr(line, end + 2)
  return name(substr(line, at, end - at + 1))
}
function begin(section, kind, align) {
  print "  .section " section
  print "  .balign " align
  print "  .globl " cur
  print "  .type " cur ", %" kind
  print cur ":"
}
$1 == "machine" && $2 != "aarch64" { print "objin_as: machine " $2 > "/dev/stderr"; exit 1 }
$1 == "func" { cur = quoted($0); begin(".text", "function", 4) }
$1 == "rodata" || $1 == "data" { sec = $1; cur = quoted($0); split(after, f, " "); begin("." sec, "object", f[2]) }
$1 == "bss" { cur = quoted($0); split(after, f, " "); begin(".bss", "object", f[2]); print "  .zero " f[1] }
$1 == "hex" {
  s = "  .byte "
  for (i = 1; i < length($2); i += 2) s = s (i > 1 ? "," : "") "0x" substr($2, i, 2)
  print s
}
$1 == "reloc" {
  t = quoted($0)
  k = $3
  if (k == "abs64" || k == "abs64_body") r = "ABS64"
  else if (k == "a64_branch26") r = "JUMP26"
  else if (k == "a64_adr_page21") r = "ADR_PREL_PG_HI21"
  else if (k == "a64_add_lo12") r = "ADD_ABS_LO12_NC"
  else if (k ~ /^a64_ldst_lo12_[0-4]$/) r = "LDST" 2 ^ (3 + substr(k, 15)) "_ABS_LO12_NC"
  else { print "objin_as: reloc " k > "/dev/stderr"; exit 1 }
  print "  .reloc " cur "+" $2 ", R_AARCH64_" r ", " t "+(" after ")"
}
