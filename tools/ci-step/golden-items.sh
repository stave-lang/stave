#!/bin/sh
# Splits one dump into its items for tools/ci-step/golden-compare.sh: one line `KEY SHA256 BYTES`
# per item (the item's normalized text), sorted by key (C locale); nothing for a format without
# items (ELF bytes, `strings`, `kinds`, `diags`, `stats`, stack dumps, anything unrecognized).
#   tools/ci-step/golden-items.sh DUMP_FILE
#
# The whole-dump hash stays the gate's record: an item only says where a dump changed. So a key
# must name the same thing in every dump that has it (a fn path, a module, a symbol), and the
# numbering that a change elsewhere shifts is rewritten inside an item. A change made only of such
# numbering shows as a dump that changed with no item that did.
#
# Formats, by first line or file name:
#   IR text (`stave.ir`: lir/ir/opt dumps, emit form): `module` (header), `decls`, `types`,
#     `strs`, `shape:<type>`, `static:<path>`, `main`, `cell`, `stack` (stack section),
#     `sites:<file>`, `fn:<path><args>` (header, body, claims; a closure `.k` after its fn).
#     Rewritten: `t<T>` to the type's key text, `d<D>` to the decl path, `s<S>` to the string,
#     `@<inst>` to the fn's key, static indexes and stack node numbers to paths. A site row
#     (`!<row>`, the header's `site <row>`, the constant a call to a site hook of
#     contracts/intrinsics.md takes, the constant an inlined `runtime.panic.set_user_site`
#     stores) becomes file, line, and column, the line relative to the header site line of the
#     fn the row names, or absolute when the module has no such fn. Absolute site lines are in
#     `sites:<file>` only, so a line inserted in a file moves that item, not every later fn.
#   Link input text (`objin`, with the IR text it was made from when that is beside it: the dump
#     name with its suffix replaced by `.txt` or `.ir`): `options` (the lines before the
#     symbols), `entry`, `sym:<name>`. Symbols named by build numbers are renamed: site table
#     strings and string constants by their bytes, `path@inst` and `path` fns by the fn key.
#   Per-fn code text (`fns`), plan text (`plan`), layout dump (`types N`), only with that IR
#     text: `fn:<key>` (a FuncId is the position of the fn among the IR text's fn headers) and
#     `type:<type>`. In `objin` and `fns` code, a `row` names its file and has its line relative
#     to the record's first row line in that file (`rows:<file>` holds each record's first line),
#     and the site row of a hook call (x86-64 `mov esi|edi, imm32`, AArch64 `movz`, just before
#     the call) is rewritten as above; other numbers code embeds are not.
#   Front-end dumps (contracts/stage-gates.md), with `strings.txt`, `sigs.txt`, and `items.txt`
#     of the same directory: `tokens`, `items`, `ast`, `names`, `types`, `borrow` per source file
#     (`file:<module path>`, item ids as ranks within the file, decl ids as decl paths, type ids
#     as key text); `sigs` per module (`module:<path>`, string ids of paths and generic names as
#     the strings); `mir` and `flow` per body (`body:<decl path>[.k]`, `flow:...`), the file
#     token indexes of a `mir` section relative to the lowest of the section.
# A key that repeats within one dump gets `~2`, `~3`, ... in file order.
set -eu

usage() {
  echo "usage: golden-items.sh DUMP_FILE | --queue QUEUE_FILE OUT_FILE" >&2
  exit 2
}
QUEUE_MODE=0
if [ "${1:-}" = "--queue" ]; then
  [ "$#" = 3 ] || usage
  QUEUE_MODE=1
  QFILE=$2
  OFILE=$3
  [ -f "$QFILE" ] || usage
else
  [ "$#" = 1 ] || usage
  f=$1
  [ -f "$f" ] || usage
  [ -s "$f" ] || exit 0
fi

export LC_ALL=C

AWK_PROG='
function san(k) { gsub(/[ \t]+/, "_", k); gsub(/#/, "_", k); return k }
# A type key text can grow with the depth of the type (a fn type of fn types doubles per level),
# so a component longer than 120 bytes is written as a hash of its text, and a key longer than
# 200 bytes as its start and a hash.
function hsh(s,   i, a, b, c) {
  a = 0; b = 0
  for (i = 1; i <= length(s); i++) {
    c = index(chars, substr(s, i, 1))
    a = (a * 31 + c) % 2147483629
    b = (b * 37 + c) % 2147483587
  }
  return sprintf("%08x%08x", a, b)
}
function ibegin(k) {
  iend()
  k = san(k)
  if (length(k) > 200) k = substr(k, 1, 120) "~" hsh(k)
  if (k in seen) { seen[k]++; k = k "~" seen[k] } else seen[k] = 1
  iopen = 1
  printf "=%s\n", k
}
function iline(s) { if (!iopen) ibegin("misc"); printf "+%d\n%s\n", length(s) + 1, s }
function iend() { iopen = 0 }

# nz S TAB: S with its id tokens rewritten; TAB names the type table (`` for none).
function nz(s, tab,   out, tok, c) {
  out = ""
  while (match(s, /"([^"\\]|\\.)*"|[@!][0-9]+(\.[0-9u]+)*|[A-Za-z_][A-Za-z0-9_.]*/)) {
    out = out substr(s, 1, RSTART - 1)
    tok = substr(s, RSTART, RLENGTH)
    s = substr(s, RSTART + RLENGTH)
    c = substr(tok, 1, 1)
    if (c == "\"") out = out tok
    else if (c == "@") out = out "@" fref(substr(tok, 2))
    else if (c == "!") out = out "!" sref(substr(tok, 2))
    else if (tok ~ /^t[0-9]+$/) {
      tok = texp(substr(tok, 2), tab)
      if (length(tok) > 120) tok = "#" hsh(tok)
      out = out ((tok ~ / /) ? "(" tok ")" : tok)
    }
    else if (tok ~ /^s[0-9]+$/ && fmt != "fe") out = out ((substr(tok, 2) in sraw) ? sraw[substr(tok, 2)] : tok)
    else if (tok ~ /^d[0-9]+$/) out = out dref(substr(tok, 2))
    else out = out tok
  }
  return out s
}
function texp(t, tab,   k) {
  k = tab SUBSEP t
  if (tab == "" || !(k in traw)) return "t" t
  if (k in te) return te[k]
  te[k] = "t" t "?"
  te[k] = nz(traw[k], tab)
  return te[k]
}
function dref(d) {
  if (fmt == "fe") return declkey(d)
  return (d in dpath) ? dpath[d] : "d" d
}
function fref(x,   p) {
  if (x in fk) return fk[x]
  if (x in fnm) {
    if (x ~ /\./) { p = x; sub(/\..*/, "", p); fk[x] = fref(p) substr(x, length(p) + 1) }
    else fk[x] = san(nz(fnm[x], "i"))
    return fk[x]
  }
  return x
}
# sref ROW: a site row as file:line:col, the line relative to the fn the row names.
function sref(r,   f, l, p) {
  if (!(r in sfile)) return r
  f = sfile[r]; l = sline[r]; p = spath[r]
  if (p == cpath && f == cfile) return "+" (l - cline) ":" scol[r]
  if ((p in pline) && pfile[p] == f) return p "+" (l - pline[p]) ":" scol[r]
  return f ":" l ":" scol[r]
}
function nodekey(n) { return (n in nodeinst) ? "@" fref(nodeinst[n]) : "n" n }

# IR tables (pass 1 over an IR text).
function irctx(   rest, a, r, i, name, p) {
  if ($1 == "decl") dpath[substr($2, 2)] = $4
  else if ($1 == "type") traw["i" SUBSEP substr($2, 2)] = substr($0, length($2) + 7)
  else if ($1 == "str") sraw[substr($2, 2)] = substr($0, length($2) + 6)
  else if ($1 == "site") {
    r = $2
    rest = substr($0, length(r) + 7)
    if (match(rest, /^"([^"\\]|\\.)*"/)) {
      sfile[r] = substr(rest, 2, RLENGTH - 2)
      if (!(sfile[r] in sfseen)) { sfseen[sfile[r]] = 1; sfid[nsf++] = sfile[r] }
      split(substr(rest, RLENGTH + 2), a, " ")
      sline[r] = a[1]; scol[r] = a[2]; spath[r] = a[3]
    }
  }
  else if ($1 == "static") stp[$2] = $4
  else if (ctxfn && $3 == "addr.field" && $6 ~ /^[0-9]+$/) { usty = $4; usk = $6 }
  else if ($1 == "nodes") { for (i = 3; i <= NF; i++) if (!($i in nodeinst)) nodeinst[$i] = substr($2, 2) }
  else if ($1 == "fn" && substr($2, 1, 1) == "@") {
    ctxfn = (index($0, " runtime.panic.set_user_site(") > 0)
    r = substr($2, 2)
    rest = substr($0, length($2) + 5)
    i = index(rest, "(")
    name = (i > 0) ? substr(rest, 1, i - 1) : rest
    fnm[r] = name
    fnord[nfn++] = r
    p = name; sub(/<.*/, "", p)
    if (!(p in pathinst)) pathinst[p] = r
    if (match($0, / site [0-9]+/)) {
      fsite[r] = substr($0, RSTART + 6, RLENGTH - 6)
      if (!(p in pline) && (fsite[r] in sline)) { pline[p] = sline[fsite[r]]; pfile[p] = sfile[fsite[r]] }
    }
  }
}
function flushsites(   k) {
  for (k in sitebuf) { ibegin("sites:" k); iline(substr(sitebuf[k], 1, length(sitebuf[k]) - 1)) }
  for (k in sitebuf) delete sitebuf[k]
  insites = 0
}
function irline(   r, rest, i, s, p) {
  if (insites && $1 != "site") flushsites()
  if (infn && $1 != "fn") { iline(usersite(siteargs(nz($0, "i")))); return }
  if (FNR == 1) { ibegin("module"); iline($0); return }
  if ($1 == "decl") { if (sec != "decl") { ibegin("decls"); sec = "decl" } iline($3 " " $4); return }
  if ($1 == "type") { if (sec != "type") { ibegin("types"); sec = "type" } iline(texp(substr($2, 2), "i")); return }
  if ($1 == "shape") { sec = "shape"; ibegin("shape:" texp(substr($2, 2), "i")); iline("shape " nz(substr($0, length($2) + 8), "i")); return }
  if ($1 == "str") { if (sec != "str") { ibegin("strs"); sec = "str" } iline(substr($0, length($2) + 6)); return }
  if ($1 == "site") {
    sec = "site"; insites = 1; r = $2
    if (r in sfile) sitebuf[sfile[r]] = sitebuf[sfile[r]] sline[r] " " scol[r] " " spath[r] "\n"
    else sitebuf["?"] = sitebuf["?"] $0 "\n"
    return
  }
  if ($1 == "static") { sec = "static"; ibegin("static:" $4); iline("static " nz($3, "i")); return }
  if ($1 == "data") { iline($0); return }
  if ($1 == "ref") {
    s = ($3 ~ /^[0-9]+$/) ? "static:" stp[$3] : nz($3, "i")
    iline("ref " $2 " " s substr($0, length($1 " " $2 " " $3) + 1)); return
  }
  if ($1 == "main" || $1 == "cell") { sec = $1; ibegin($1); iline($1 " " nz($2, "i")); return }
  if ($1 == "runstack" || $1 == "truncated" || $1 == "node" || $1 == "edge" || $1 == "nodes") {
    if (sec != "stack") { ibegin("stack"); sec = "stack" }
    if ($1 == "node") { s = "node " nodekey($2); for (i = 3; i <= NF; i++) s = s " " $i; iline(s) }
    else if ($1 == "edge") { s = "edge " nodekey($2) " " nodekey($3); for (i = 4; i <= NF; i++) s = s " " $i; iline(s) }
    else if ($1 == "nodes") { s = "nodes " fref(substr($2, 2)); for (i = 3; i <= NF; i++) s = s " " nodekey($i); iline(s) }
    else iline($0)
    return
  }
  if ($1 == "fn" && substr($2, 1, 1) == "@") {
    infn = 1; sec = "fn"
    for (i in tb) delete tb[i]
    for (i in us) delete us[i]
    r = substr($2, 2)
    ibegin("fn:" fref(r))
    cpath = fnm[r]; sub(/<.*/, "", cpath)
    cfile = ""; cline = ""
    if ((r in fsite) && (fsite[r] in sfile)) { cfile = sfile[fsite[r]]; cline = sline[fsite[r]] }
    rest = substr($0, length($2) + 5)
    if (match(rest, / site [0-9]+/)) rest = substr(rest, 1, RSTART - 1) " site \"" cfile "\"" substr(rest, RSTART + RLENGTH)
    iline("fn " nz(rest, "i"))
    return
  }
  iline(nz($0, "i"))
}
# The site row a call passes to a compiler-fixed hook as a constant (contracts/intrinsics.md
# "Paths fixed by the compiler") is a site reference like `!<row>`.
function siteargs(s,   pre, n) {
  if (!match(s, /@runtime\.(panic\.set_user_site|panic\.ensures_failed|errtrace\.push|errtrace\.restart) [0-9]+/)) return s
  pre = substr(s, 1, RSTART + RLENGTH - 1); n = pre; sub(/.* /, "", n); sub(/[0-9]+$/, "", pre)
  return pre "!" sref(n) substr(s, RSTART + RLENGTH)
}

# Inlined `runtime.panic.set_user_site` (release `opt`): a constant stored to the field of the
# thread block that fn stores its param to is a site row.
function usersite(s,   n) {
  if ($3 == "intrinsic.thread_block" || ($3 == "call" && fref(substr($5, 2)) == "runtime.state.block") || ($3 == "cast" && ($5 in tb))) { tb[$1] = 1; return s }
  if ($3 == "addr.field" && $4 == usty && $6 == usk && ($5 in tb)) { us[$1] = 1; return s }
  if ($1 == "store" && ($3 in us) && $4 ~ /^[0-9]+$/ && NF == 4) { n = $4; sub(/[0-9]+$/, "", s); return s "!" sref(n) }
  return s
}

# Rows of code text (objin, fns): the line relative to the first row line of the record in the
# same file; that first line goes to rows:<file>.
function rowline(fname,   l) {
  l = $4
  if (rbase == "") { rbase = l; rfile = fname; rowbuf[fname] = rowbuf[fname] rkey " " l "\n" }
  if (fname == rfile) return "row " $2 " \"" fname "\" +" (l - rbase) " " $5
  return "row " $2 " \"" fname "\" " l " " $5
}
function flushrows(   k) {
  for (k in rowbuf) { ibegin("rows:" k); iline(substr(rowbuf[k], 1, length(rowbuf[k]) - 1)) }
}
# Link symbols named by a number the build gives: the file and fn path strings of the site table
# and string constants are named by their bytes, fns (`path`, or `path@inst` when the path has
# several instances) by the fn key.
function unhex(h, len,   o, i, n) {
  o = ""
  for (i = 1; i < length(h) && i < 160; i += 2) {
    n = hx[substr(h, i, 1)] * 16 + hx[substr(h, i + 1, 1)]
    o = o ((n >= 32 && n < 127 && n != 34 && n != 92) ? sprintf("%c", n) : sprintf("\\x%02x", n))
  }
  if (len > 160) o = o "..." (len / 2)
  return o
}
function symkey(n,   i) {
  if (n ~ /^__stave_(file|fnpath|str)\.[0-9]+$/ && (n in symhex)) { i = n; sub(/\.[0-9]+$/, "", i); return i ":" unhex(symhex[n], symlen[n]) }
  if (havectx && match(n, /@[0-9]+(\.[0-9u]+)*$/)) return fref(substr(n, RSTART + 1))
  if (havectx && (n in pathinst)) return fref(pathinst[n])
  return n
}
function symname(   n) {
  n = $2
  if (match($0, /"([^"\\]|\\.)*"/)) n = substr($0, RSTART + 1, RLENGTH - 2)
  return n
}
function objinctx() {
  if ($1 == "undef" || $1 == "func" || $1 == "rodata" || $1 == "data" || $1 == "bss" || $1 == "import") { osym = symname(); return }
  # A name keeps only the first 80 bytes, so no more hex is held (a string constant can be large).
  if ($1 == "hex" && osym ~ /^__stave_(file|fnpath|str)\.[0-9]+$/) {
    if (length(symhex[osym]) < 162) symhex[osym] = symhex[osym] $2
    symlen[osym] += length($2)
  }
}
# A code record (an objin symbol, a fns fn) is held until its end: the site row a call to a hook
# takes as an immediate is rewritten like `!<row>` in IR text. x86-64: `mov esi|edi, imm32`
# (`be`/`bf`) within 30 bytes before the `call` whose `x86_pc32` field the relocation names;
# AArch64: `movz w0|w1|x0|x1, #imm16` within 6 instructions before the `bl`. Only a value that is a row
# of the module is taken.
function fnctx(inst) {
  cpath = ""; cfile = ""; cline = ""
  if (!(inst in fnm)) return
  cpath = fnm[inst]; sub(/<.*/, "", cpath)
  if ((inst in fsite) && (fsite[inst] in sfile)) { cfile = sfile[fsite[inst]]; cline = sline[fsite[inst]] }
}
function hook(n) { return n ~ /^runtime\.(panic\.(trap|trap_msg|trap_err|trap_err_msg|set_user_site|ensures_failed)|errtrace\.(push|restart))$/ }
function byteat(b) { return hx[substr(chex, 2 * b + 1, 1)] * 16 + hx[substr(chex, 2 * b + 2, 1)] }
function maskat(b, n, v) { mpos[++nm] = b; mval[nm] = v }
function recmask(x, k,   q, v, w) {
  if (k == "x86_pc32" && x >= 6 && substr(chex, 2 * (x - 1) + 1, 2) == "e8") {
    for (q = x - 6; q >= 0 && q >= x - 30; q--) {
      w = substr(chex, 2 * q + 1, 2)
      if (w != "be" && w != "bf") continue
      v = byteat(q + 1) + byteat(q + 2) * 256 + byteat(q + 3) * 65536 + byteat(q + 4) * 16777216
      if (v in sfile) { maskat(q + 1, 4, v); return }
    }
  }
  if (k == "a64_branch26") {
    for (q = x - 4; q >= 0 && q >= x - 24; q -= 4) {
      w = byteat(q) + byteat(q + 1) * 256 + byteat(q + 2) * 65536 + byteat(q + 3) * 16777216
      if ((int(w / 2097152) != 660 && int(w / 2097152) != 1684) || w % 32 > 1) continue
      v = int(w / 32) % 65536
      if (v in sfile) { maskat(q, 4, v); return }
    }
  }
}
# The hex lines of a record joined in halves: appending each line to the whole would copy a large
# record (a data table) once per line.
function hjoin(lo, hi,   m) {
  if (lo > hi) return ""
  if (lo == hi) return hexl[lo]
  m = int((lo + hi) / 2)
  return hjoin(lo, m) hjoin(m + 1, hi)
}
function recflush(   i, j, b, v) {
  if (!inrec) return
  chex = hjoin(1, nhex)
  nm = 0
  for (i = 1; i <= nrel; i++) if (relhook[i]) recmask(reloff[i], relkind[i])
  # Rewrites go from the highest offset down, so none moves the bytes of another.
  for (i = 2; i <= nm; i++) {
    b = mpos[i]; v = mval[i]
    for (j = i - 1; j >= 1 && mpos[j] < b; j--) { mpos[j + 1] = mpos[j]; mval[j + 1] = mval[j] }
    mpos[j + 1] = b; mval[j + 1] = v
  }
  for (i = 1; i <= nm; i++) if (i == 1 || mpos[i] != mpos[i - 1]) chex = substr(chex, 1, 2 * mpos[i]) "[" sref(mval[i]) "]" substr(chex, 2 * mpos[i] + 9)
  if (chex != "") iline("hex " chex)
  for (i = 1; i <= nrel; i++) iline(rell[i])
  for (i = 1; i <= nrecl; i++) iline(recl[i])
  inrec = 0; chex = ""; nhex = 0; nrel = 0; nrecl = 0
}
function recbegin(key, inst) {
  recflush()
  rkey = key; rbase = ""; inrec = 1
  fnctx(inst)
  ibegin(key)
}
function recline() {
  if ($1 == "hex") { hexl[++nhex] = $2; return 1 }
  if ($1 == "row" || $1 == "stack") { recl[++nrecl] = ($1 == "row") ? rowline(rowfile()) : $0; return 1 }
  return 0
}
function addrel(target, ishook) {
  rell[++nrel] = "reloc " $2 " " $3 " " target " " $NF
  reloff[nrel] = $2 + 0; relkind[nrel] = $3; relhook[nrel] = ishook
}
# A row names its file by FileId: in objin the n-th `file` line, in fns the n-th distinct file of
# the site rows of the IR text (the order the builder adds them).
function rowfile() {
  if (fmt == "objin") return ($3 in ofile) ? ofile[$3] : $3
  return ($3 in sfid) ? sfid[$3] : $3
}
function objinline(   name, s, inst) {
  if ($1 == "undef" || $1 == "func" || $1 == "rodata" || $1 == "data" || $1 == "bss" || $1 == "import") {
    name = symname(); inst = ""
    if (match(name, /@[0-9]+(\.[0-9u]+)*$/)) inst = substr(name, RSTART + 1)
    else if (name in pathinst) inst = pathinst[name]
    recbegin("sym:" symkey(name), inst)
    s = $0
    if (match($0, /"([^"\\]|\\.)*"/)) s = $1 " \"" symkey(name) "\"" substr($0, RSTART + RLENGTH)
    iline(s); return
  }
  if (inrec && recline()) return
  if ($1 == "reloc") {
    name = $4
    if (match($0, /"([^"\\]|\\.)*"/)) name = substr($0, RSTART + 1, RLENGTH - 2)
    name = symkey(name)
    addrel("\"" name "\"", hook(name)); return
  }
  recflush()
  if ($1 == "file") {
    if (match($0, /"([^"\\]|\\.)*" "([^"\\]|\\.)*"/)) { s = substr($0, RSTART, RLENGTH); gsub(/"/, "", s); sub(/ /, "/", s); ofile[nofile++] = s }
    if (!iopen || ikey != "options") ibegin("options")
    iline($0); return
  }
  if ($1 == "entry" || $1 == "end") { if (ikey != "entry") ibegin("entry"); iline($0); return }
  if (!iopen) ibegin("options")
  iline($0)
}
# fns and plan name a fn by its FuncId, its position among the fn headers of the IR text.
function fid(x) { return (x in fnord) ? fref(fnord[x]) : x }
function fnsline(   s, r, p) {
  if ($1 == "fns") return
  if ($1 == "end") { recflush(); iend(); return }
  if ($1 == "fn") {
    recbegin("fn:" fid($2), ($2 in fnord) ? fnord[$2] : "")
    s = "fn"; for (r = 3; r <= NF; r++) s = s " " $r
    iline(s); return
  }
  if (inrec && recline()) return
  if ($1 == "reloc") {
    p = $4
    if (p ~ /^fn\./) p = "fn." fid(substr(p, 4))
    else if (p ~ /^str\./) p = "str." ((substr(p, 5) in sraw) ? sraw[substr(p, 5)] : substr(p, 5))
    else if (p ~ /^static\./) p = "static." ((substr(p, 8) in stp) ? stp[substr(p, 8)] : substr(p, 8))
    addrel(p, p ~ /^fn\./ && hook(substr(p, 4))); return
  }
  iline($0)
}
function planline(   s, i) {
  if ($1 == "plan") return
  if ($1 == "end") { iend(); return }
  if ($1 == "fn") { ibegin("fn:" (($2 in fnord) ? fid($2) : $3)); s = "fn"; for (i = 3; i <= NF; i++) s = s " " $i; iline(s); return }
  iline($0)
}
function layoutline() {
  if ($1 ~ /^t[0-9]+$/) { ibegin("type:" texp(substr($1, 2), "i")); iline(nz($0, "i")); return }
  if ($1 == "types") return
  iline(nz($0, "i"))
}

# Front-end context: strings, sigs (type table, decls), items.
function fectx(   d, s, F, n, a, p, i) {
  if (fi == 1) { str[$1] = substr($0, length($1 " " $2 " ") + 2); sub(/"$/, "", str[$1]); return }
  if (fi == 2) {
    if ($1 ~ /^t[0-9]+$/) { traw["s" SUBSEP substr($1, 2)] = substr($0, length($1) + 2); return }
    if ($1 ~ /^d[0-9]+$/) {
      d = substr($1, 2)
      dk[d] = $2; dm[d] = substr($3, 2); dp[d] = ($4 == "-") ? "" : substr($4, 2); dn[d] = $5
      dline[d] = $0
      if ($2 == "module" && match($0, / file [0-9]+ path\[[0-9 ]*\]/)) {
        s = substr($0, RSTART + 6, RLENGTH - 6)
        F = s; sub(/ .*/, "", F)
        sub(/^[0-9]+ path\[/, "", s); sub(/\]$/, "", s)
        n = split(s, a, " "); p = ""
        for (i = 1; i <= n; i++) p = p (i > 1 ? "." : "") ((a[i] in str) ? str[a[i]] : a[i])
        modpath[d] = p
        if (!(F in filekey)) filekey[F] = p
      }
    }
    return
  }
  if (fi == 3) { ifile[$1] = $2; if (!($2 in ifirst)) ifirst[$2] = $1 }
}
function declkey(d,   k, a, n, i, self, tr) {
  if (d in dkey) return dkey[d]
  if (!(d in dk)) return "d" d
  dkey[d] = "d" d "?"
  if (dk[d] == "module") k = modpath[d]
  else if (dk[d] == "impl") {
    n = split(dline[d], a, " "); self = ""; tr = ""
    for (i = 9; i < n; i++) {
      if (a[i] == "self" && self == "") self = nz(a[i + 1], "s")
      if (a[i] == "trait" && a[i + 1] ~ /^d[0-9]+$/) tr = declkey(substr(a[i + 1], 2))
    }
    k = declkey(dm[d]) ".impl[" self (tr != "" ? " for " tr : "") "]"
  } else k = ((dp[d] != "") ? declkey(dp[d]) : declkey(dm[d])) "." ((dn[d] in str) ? str[dn[d]] : dn[d])
  dkey[d] = san(k)
  return dkey[d]
}
function fkeyf(F) { return (F in filekey) ? filekey[F] : "file" F }
function rank(I) { return (I in ifile) ? I - ifirst[ifile[I]] : I }
function perfile(F) { if (F != curF || !iopen) { curF = F; ibegin("file:" fkeyf(F)) } }

# mir: file token indexes of a section, relative to its lowest.
# A token field: `tok T`, `return|try|jump T`, or a range `A:B` standing alone (a place such as
# `l11.v0:0:t13` is not one).
function mirflush(   i, s, m, out, mn, v, tok, pre, post) {
  if (nmb == 0) return
  mn = -1
  for (i = 2; i <= nmb; i++) {
    s = mb[i]
    while (match(s, /(tok|return|try|jump) [0-9]+|(^| )[0-9]+:[0-9]+( |$)/)) {
      tok = substr(s, RSTART, RLENGTH); s = substr(s, RSTART + RLENGTH)
      gsub(/ /, "", tok); sub(/^[a-z]+/, "", tok); split(tok, m, ":")
      v = m[1] + 0; if (mn < 0 || v < mn) mn = v
      if (2 in m) { v = m[2] + 0; if (v < mn) mn = v }
      delete m
    }
  }
  iline(mb[1])
  for (i = 2; i <= nmb; i++) {
    s = mb[i]; out = ""
    while (match(s, /(tok|return|try|jump) [0-9]+|(^| )[0-9]+:[0-9]+( |$)/)) {
      out = out substr(s, 1, RSTART - 1); tok = substr(s, RSTART, RLENGTH); s = substr(s, RSTART + RLENGTH)
      if (tok ~ /:/) {
        pre = (substr(tok, 1, 1) == " ") ? " " : ""; post = (substr(tok, length(tok), 1) == " ") ? " " : ""
        gsub(/ /, "", tok); split(tok, m, ":"); out = out pre (m[1] - mn) ":" (m[2] - mn) post
      } else { v = tok; sub(/ [0-9]+$/, "", v); sub(/^[a-z]+ /, "", tok); out = out v " " (tok - mn) }
    }
    iline(nz(out s, ""))
  }
  nmb = 0
}
# String ids of a sigs line: the module path and the generic parameter names (first number of
# each `, ` group of `gen[..]`).
function sigstr(s,   a, n, i, p, q, out, depth, c, g, gs) {
  if (match(s, /path\[[0-9 ]*\]/)) {
    p = substr(s, RSTART + 5, RLENGTH - 6); n = split(p, a, " "); q = ""
    for (i = 1; i <= n; i++) q = q (i > 1 ? " " : "") ((a[i] in str) ? str[a[i]] : a[i])
    s = substr(s, 1, RSTART + 4) q substr(s, RSTART + RLENGTH - 1)
  }
  p = index(s, "gen[")
  if (p == 0) return s
  depth = 0
  for (i = p + 4; i <= length(s); i++) {
    c = substr(s, i, 1)
    if (c == "[") depth++
    else if (c == "]") { if (depth == 0) break; depth-- }
  }
  g = substr(s, p + 4, i - p - 4)
  n = split(g, gs, ", "); out = ""
  for (q = 1; q <= n; q++) {
    c = gs[q]
    if (match(c, /^[0-9]+/)) c = ((substr(c, 1, RLENGTH) in str) ? str[substr(c, 1, RLENGTH)] : substr(c, 1, RLENGTH)) substr(c, RLENGTH + 1)
    out = out (q > 1 ? ", " : "") c
  }
  return substr(s, 1, p + 3) out substr(s, i)
}
function feline(   d, k, s, i, F, m) {
  if (kind == "tokens") { perfile($1); iline($2 " " $3); return }
  if (kind == "items") { perfile($2); iline(rank($1) " " $3 " " $4 " " $5); return }
  if (kind == "ast" || kind == "borrow") { perfile(ifile[$1]); s = rank($1); for (i = 2; i <= NF; i++) s = s " " $i; iline(s); return }
  if (kind == "names") {
    perfile(ifile[$1])
    if ($4 == "decl") iline(rank($1) " " $2 " -> decl " declkey($5))
    else { s = rank($1) " " $2 " -> " $4 " " rank($5); for (i = 6; i <= NF; i++) s = s " " $i; iline(s) }
    return
  }
  if (kind == "types") {
    if ($1 ~ /^t[0-9]+$/) { traw["y" SUBSEP substr($1, 2)] = substr($0, length($1) + 2); return }
    perfile(ifile[$1])
    iline(rank($1) " " $2 " " (($3 ~ /^t[0-9]+$/) ? texp(substr($3, 2), "y") : $3))
    return
  }
  if (kind == "sigs") {
    if ($1 ~ /^t[0-9]+$/) return
    d = substr($1, 2)
    m = (dk[d] == "module") ? d : dm[d]
    s = declkey(d) " " $2 " " (($6 ~ /^[0-9]+$/) ? rank($6) : $6) " " $7 " " $8
    for (i = 9; i <= NF; i++) s = s " " $i
    sub(/ file [0-9]+ /, " file ", s)
    sigbuf[declkey(m)] = sigbuf[declkey(m)] nz(sigstr(s), "s") "\n"
    return
  }
  if (kind == "mir") {
    if ($1 == "body") {
      mirflush()
      k = $2; sub(/^d/, "", k); s = ""
      if (index(k, ".")) { s = substr(k, index(k, ".")); k = substr(k, 1, index(k, ".") - 1) }
      ibegin("body:" declkey(k) s)
      s = "body"; for (i = 4; i <= NF; i++) s = s " " $i
      nmb = 1; mb[1] = s
      return
    }
    mb[++nmb] = $0
    return
  }
  if (kind == "flow") {
    if ($1 == "flow") {
      k = $2; sub(/^d/, "", k); s = ""
      if (index(k, ".")) { s = substr(k, index(k, ".")); k = substr(k, 1, index(k, ".") - 1) }
      ibegin("flow:" declkey(k) s)
      s = "flow"; for (i = 3; i <= NF; i++) s = s " " $i
      iline(s); return
    }
    iline(nz($0, ""))
  }
}

BEGIN {
  for (i = 0; i < 16; i++) hx[substr("0123456789abcdef", i + 1, 1)] = i
  for (i = 32; i < 127; i++) chars = chars sprintf("%c", i)
}
# fi is the argument index of the file being read: awk never reads an empty file, so it skips
# past the empty context files.
FNR == 1 { fi++; while (fi < ARGC && ARGV[fi] != FILENAME) fi++ }
fmt == "ir" && fi == 1 { irctx(); next }
fmt == "ir" { irline(); next }
fmt == "objin" && fi == nfiles - 2 { havectx = 1; irctx(); next }
fmt == "objin" && fi == nfiles - 1 { objinctx(); next }
fmt == "objin" { objinline(); next }
(fmt == "fns" || fmt == "plan" || fmt == "layout") && fi == 1 { irctx(); next }
fmt == "fns" { fnsline(); next }
fmt == "plan" { planline(); next }
fmt == "layout" { layoutline(); next }
fmt == "fe" && fi < nfiles { fectx(); next }
fmt == "fe" { feline(); next }
END {
  if (insites) flushsites()
  if (fmt == "objin" || fmt == "fns") { recflush(); flushrows() }
  if (fmt == "fe" && kind == "mir") mirflush()
  if (fmt == "fe" && kind == "sigs") for (k in sigbuf) { ibegin("module:" k); iline(substr(sigbuf[k], 1, length(sigbuf[k]) - 1)) }
  iend()
}
'

GOLDEN_ITEMS_AWK="$AWK_PROG" exec python3 - "$QUEUE_MODE" "${f:-}" "${QFILE:-}" "${OFILE:-}" <<'PY'
import hashlib
import os
import subprocess
import sys

queue_mode = sys.argv[1] == "1"
single_file = sys.argv[2]
qfile = sys.argv[3]
ofile = sys.argv[4]
awk_prog = os.environ["GOLDEN_ITEMS_AWK"]
kinds_env = os.environ.get("GOLDEN_ITEM_KINDS")
kinds_set = set(kinds_env.split()) if kinds_env is not None else None
hex_n = int(os.environ.get("GOLDEN_ITEM_HEX", "16") or "16")
fe_names = {
    "tokens.txt",
    "items.txt",
    "ast.txt",
    "names.txt",
    "types.txt",
    "borrow.txt",
    "sigs.txt",
    "mir.txt",
    "flow.txt",
}


def ir_for(path, suffixes):
    for s in suffixes:
        if path.endswith(s):
            stem = path[: -len(s)]
            for ext in (".txt", ".ir"):
                cand = stem + ext
                if os.path.isfile(cand):
                    return cand
    return None


def classify(path):
    if not os.path.isfile(path) or os.path.getsize(path) == 0:
        return None
    with open(path, "rb") as fh:
        head = fh.read(64).replace(b"\x00", b"")
    head1 = head.split(b"\n", 1)[0].decode("latin1")
    dname = os.path.dirname(path) or "."
    base = os.path.basename(path)
    if head1.startswith("stave.ir "):
        fmt = "ir"
        args = [path, path]
    elif head1.startswith("objin "):
        fmt = "objin"
        ctx = ir_for(path, (".s1.objin", ".rt.objin", ".objin"))
        args = [ctx, path, path] if ctx else [path, path]
    elif head1.startswith("fns "):
        fmt = "fns"
        ctx = ir_for(path, (".s1.fns", ".fns"))
        if not ctx:
            return None
        args = [ctx, path]
    elif head1.startswith("plan "):
        fmt = "plan"
        ctx = ir_for(path, (".s1.plan", ".plan"))
        if not ctx:
            return None
        args = [ctx, path]
    elif head1.startswith("types "):
        fmt = "layout"
        ctx = ir_for(path, (".layout1", ".layout0", ".layout"))
        if not ctx:
            return None
        args = [ctx, path]
    elif base in fe_names:
        ctxs = [os.path.join(dname, name) for name in ("strings.txt", "sigs.txt", "items.txt")]
        if not all(os.path.isfile(c) for c in ctxs):
            return None
        fmt = "fe"
        args = ctxs + [path]
    else:
        return None
    kind = base[:-4] if base.endswith(".txt") else base
    if kinds_set is not None:
        check_k = kind if fmt == "fe" else fmt
        if check_k not in kinds_set:
            return None
    return fmt, kind, args


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def split_file(path):
    info = classify(path)
    if info is None:
        return []
    fmt, kind, args = info
    env = os.environ.copy()
    env.pop("GOLDEN_ITEMS_AWK", None)
    env["LC_ALL"] = "C"
    cmd = [
        "awk",
        "-v",
        f"fmt={fmt}",
        "-v",
        f"kind={kind}",
        "-v",
        f"nfiles={len(args)}",
        awk_prog,
    ] + args
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, env=env)
    items = []
    cur_key = None
    cur_hash = None
    cur_bytes = 0
    stdout = proc.stdout
    try:
        while True:
            line = stdout.readline()
            if not line:
                break
            if line.startswith(b"="):
                if cur_key is not None:
                    items.append((cur_key, cur_hash.hexdigest(), cur_bytes))
                cur_key = line[1:].rstrip(b"\r\n").decode("latin1")
                cur_hash = hashlib.sha256()
                cur_bytes = 0
            elif line.startswith(b"+"):
                if cur_key is None:
                    sys.stderr.write(f"golden-items: stray chunk in {path}\n")
                    proc.kill()
                    proc.wait()
                    sys.exit(1)
                try:
                    klen = int(line[1:].strip())
                except ValueError:
                    sys.stderr.write(f"golden-items: bad chunk length in {path}\n")
                    proc.kill()
                    proc.wait()
                    sys.exit(1)
                chunk = stdout.read(klen)
                if len(chunk) != klen:
                    sys.stderr.write(f"golden-items: truncated chunk in {path}\n")
                    proc.kill()
                    proc.wait()
                    sys.exit(1)
                cur_hash.update(chunk)
                cur_bytes += klen
            else:
                sys.stderr.write(f"golden-items: bad frame in {path}\n")
                proc.kill()
                proc.wait()
                sys.exit(1)
    finally:
        stdout.close()
    rc = proc.wait()
    if rc != 0:
        sys.stderr.write(f"golden-items: awk failed ({rc}) on {path}\n")
        sys.exit(1)
    if cur_key is not None:
        items.append((cur_key, cur_hash.hexdigest(), cur_bytes))
    return items


if not queue_mode:
    items = split_file(single_file)
    lines = [f"{ikey} {isha} {ibytes}\n" for ikey, isha, ibytes in items]
    lines.sort()
    sys.stdout.write("".join(lines))
else:
    base_map = {}
    base_file = os.environ.get("STAVE_BASE_MANIFEST_FILE", "")
    if base_file and os.path.isfile(base_file):
        with open(base_file, "r", encoding="latin1") as fh:
            for raw in fh:
                parts = raw.split()
                if len(parts) == 3:
                    base_map[parts[0]] = parts[1]
    out_lines = []
    with open(qfile, "r", encoding="latin1") as fh:
        for raw in fh:
            raw = raw.rstrip("\r\n")
            if not raw:
                continue
            parts = raw.split("\t", 2)
            if len(parts) != 3:
                sys.stderr.write(f"golden-items: bad queue line in {qfile}: {raw}\n")
                sys.exit(1)
            dkey, exp_sha, fpath = parts
            if base_map.get(dkey) == exp_sha:
                continue
            items = split_file(fpath)
            if not items:
                continue
            if sha256_file(fpath) != exp_sha:
                sys.stderr.write(
                    f"golden_manifest_items: {fpath} changed after golden_manifest_add hashed it\n"
                )
                sys.exit(1)
            dump_lines = [
                f"{dkey}#{ikey} {isha[:hex_n]} {ibytes}\n" for ikey, isha, ibytes in items
            ]
            dump_lines.sort()
            out_lines.extend(dump_lines)
    with open(ofile, "w", encoding="latin1") as out_fh:
        out_fh.write("".join(out_lines))
PY
