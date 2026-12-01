# The keyed compare of two `lir` dumps (tools/ci-step/stage1-gate.sh): stage0's whole text and
# stage1's partial one, whose ids differ wherever stage1 left a record out. Every id is
# replaced by what it names, the same in both files, and the records are compared by key:
#   t<T>            c<C>, C one id per key text whose components are themselves replaced
#   @<n>[.<k>]      the fn's key: its path, generic arguments (types replaced; of a closure
#                   body `@<n>.<k>` those of fn `@<n>`, whose header alone has them), `.<k>`,
#                   and its name site's text (two methods of one name in two impls of a
#                   module have one path)
#   s<S>            the string's text
#   !<row>, a header's `site <row>`, the row a call passes to a fn that takes one
#                   the site row's text (`"file" line col fn`)
#   intrinsic.static_addr <i>, `static <i>` in a `ref` line
#                   the static's path
# Records: per fn its header (H: params, return, needs, flags, symbol, name site), its body (B),
# and its claims; the first line; the strings; the decls and shapes; per static its type and image; `main`;
# `cell`; the order of the fn keys.
#
# Rules (a difference is written to `diff`, first one only, and the exit status is 1):
# - a fn of stage1 has a key stage0 has, and stage0's H;
# - a fn stage1 lowered has stage0's B and claims; one it did not (`? REASON [WORD]`) is counted by reason;
# - stage1's fn keys are in stage0's order;
# - stage1's strings, decls, and shapes are among stage0's; a static of stage1 has stage0's type,
#   and with a value stage0's image; `main` and `cell`, when stage1 has them, are stage0's;
# - a REASON listed in `forms` (the reasons whose forms are done: the forms-<part>.txt lists) is
#   a failure;
# - stage1's `run ? ..` and `job .. ? ..` lines are counted by reason.
# Written: `cnt`: `FNS MATCHED UNKNOWN` (stage0's fns; those of them stage1 has with an equal
# body; stage1's `?` fns and jobs); `reasons`: one line `REASON [WORD]` per `?` fn or job, and
# `run REASON [WORD]` per run line.
#
# Called as: awk -v forms=.. -v cnt=.. -v reasons=.. -v diff=.. -f keyed.awk \
#   g=0 pass=1 LIR0 pass=2 LIR0 g=1 pass=1 LIR1 pass=2 LIR1
# Pass 1 reads a file's tables, pass 2 its records. stage0's bodies are kept as written and
# rewritten only for the fns stage1 lowered.

function fail(m) { if (bad == "") bad = m }

# The shared id of type t of file f.
function canon(f, t,    k, n, i, w, s) {
  if ((f SUBSEP t) in memo) return memo[f, t]
  if (!((f SUBSEP t) in tkey)) return "?" t
  k = tkey[f, t]
  n = split(k, w, " ")
  s = ""
  for (i = 1; i <= n; i++) {
    if (w[i] ~ /^t[0-9]+$/) w[i] = "c" canon(f, w[i])
    s = s (i > 1 ? " " : "") w[i]
  }
  if (!(s in ids)) ids[s] = ++nid
  memo[f, t] = ids[s]
  return ids[s]
}

# The key of the fn whose header names it `name` (path and generic arguments) with instance id
# `inst` (`<n>` or `<n>.<k>`).
function fn_key(f, name, inst,    p, a, n, i, w, s, d) {
  p = index(name, "<")
  s = name
  if (p > 0) {
    a = substr(name, p + 1, length(name) - p - 1)
    n = split(a, w, ",")
    s = substr(name, 1, p)
    for (i = 1; i <= n; i++) {
      if (w[i] ~ /^t[0-9]+$/) w[i] = "c" canon(f, w[i])
      s = s (i > 1 ? "," : "") w[i]
    }
    s = s ">"
  }
  d = index(inst, ".")
  if (d > 0) s = s substr(inst, d)
  return s
}

function fn_ref(f, r) {
  r = substr(r, 2)
  return (f SUBSEP r) in fkey ? "@{" fkey[f, r] "}" : "@?" r
}

function site_ref(f, r) {
  return (f SUBSEP r) in site ? "{" site[f, r] "}" : "?" r
}

# One operand or type word x of file f.
function word(f, x) {
  if (x ~ /^t[0-9]+$/) return "c" canon(f, x)
  if (x ~ /^@[0-9]+(\.[0-9u]+)*$/) return fn_ref(f, x)
  if (x ~ /^s[0-9]+$/) return (f SUBSEP x) in str ? "s{" str[f, x] "}" : "s?" x
  return x
}

# Line l of file f (a fn header's tail, a block header, an instruction, a terminator, a claim)
# with every id replaced.
function rewrite(f, l,    n, i, w, x, pre, suf, p, o, op, callee, path, q, lit) {
  n = split(l, w, " ")
  op = w[2] == "=" ? 3 : 1
  lit = 0
  if (w[op] == "intrinsic.static_addr" && n >= op + 2) {
    lit = op + 2
    w[lit] = (f SUBSEP w[lit]) in stpath ? "{" stpath[f, w[lit]] "}" : "?" w[lit]
  } else if (w[op] == "call" && n >= op + 3 && w[op + 2] ~ /^@[0-9]+$/) {
    callee = substr(w[op + 2], 2)
    if ((f SUBSEP callee) in fpath) {
      path = fpath[f, callee]
      if (path in site_param && n >= op + 3 + site_param[path] && w[op + 3 + site_param[path]] ~ /^[0-9]+$/) {
        lit = op + 3 + site_param[path]
        w[lit] = site_ref(f, w[lit])
      }
    }
  }
  o = ""
  for (i = 1; i <= n; i++) {
    x = w[i]
    if (i == lit) {
      lit = 0
    } else if (x ~ /^![0-9]+$/) {
      x = "!" site_ref(f, substr(x, 2))
    } else if (x == "site" && i < n && w[i + 1] ~ /^[0-9]+$/) {
      lit = i + 1
      w[lit] = site_ref(f, w[lit])
    } else if (x ~ /[ts@]/) {
      pre = ""
      suf = ""
      if (match(x, /[,):]+$/)) {
        suf = substr(x, RSTART)
        x = substr(x, 1, RSTART - 1)
      }
      p = 0
      while ((q = index(substr(x, p + 1), "(")) > 0) p = p + q
      if (p > 0) {
        pre = substr(x, 1, p)
        x = substr(x, p + 1)
      }
      x = pre word(f, x) suf
    }
    o = o (i > 1 ? " " : "") x
  }
  return o
}

# The H record of header line l of file f: everything after the fn's name, ids replaced, without
# the ` {` of a body.
function header(f, l,    p) {
  p = index(l, "(")
  l = substr(l, p)
  sub(/ \{$/, "", l)
  return rewrite(f, l)
}

# The B record of the raw body text b (lines joined by "\n") of file f.
function body(f, b,    n, i, w, o) {
  n = split(b, w, "\n")
  o = ""
  for (i = 1; i <= n; i++) if (w[i] != "") o = o rewrite(f, w[i]) "\n"
  return o
}

function note(r) {
  split(r, rw, " ")
  if (rw[1] in done) fail("reason `" rw[1] "` is listed in a forms file as done: " $0)
  nreason++
  rlines[nreason] = r
}

function end_fn(    k) {
  k = curkey
  if (g == 0) {
    b0[k] = cur
    return
  }
  if (bad != "" || curq) return
  if (body(1, cur) != body(0, b0[k])) { fail("body of " k " differs"); return }
  lowered[k] = 1
  matched++
}

BEGIN {
  n = split(forms, fw, " ")
  for (i = 1; i <= n; i++) done[fw[i]] = 1
  site_param["runtime.panic.ensures_failed"] = 0
  site_param["runtime.panic.set_user_site"] = 0
  site_param["runtime.errtrace.push"] = 0
  site_param["runtime.errtrace.restart"] = 0
  infn = 0
}

# ---------- pass 1: the tables ----------
pass == 1 {
  if ($1 == "type") { k = $0; sub(/^type t[0-9]+ /, "", k); tkey[g, $2] = k }
  else if ($1 == "str") { k = $0; sub(/^str s[0-9]+ /, "", k); str[g, $2] = k }
  else if ($1 == "site") { k = $0; sub(/^site [0-9]+ /, "", k); site[g, $2] = k }
  else if ($1 == "static") { stpath[g, $2] = $4 }
  else if ($1 == "fn") {
    inst = substr($2, 2)
    name = substr($3, 1, index($3, "(") - 1)
    d = index(inst, ".")
    if (d > 0 && (g SUBSEP substr(inst, 1, d - 1)) in fbase) k = fbase[g, substr(inst, 1, d - 1)] substr(inst, d)
    else k = fn_key(g, name, inst)
    if (d == 0) fbase[g, inst] = k
    if (match($0, / site [0-9]+/)) k = k " at " site_ref(g, substr($0, RSTART + 6, RLENGTH - 6))
    fkey[g, inst] = k
    p = index(name, "<")
    fpath[g, inst] = p > 0 ? substr(name, 1, p - 1) : name
  }
  next
}

# ---------- pass 2: the records ----------
FNR == 1 {
  l = $0
  if (g == 1 && l !~ / \?$/) fail("first line of stage1 is not marked `?`: " l)
  sub(/ \?$/, "", l)
  if (g == 0) first0 = l
  else if (l != first0) fail("first line: stage0 " first0 ", stage1 " $0)
  next
}
bad != "" { next }
infn {
  if ($0 == "}") { infn = 0; end_fn(); next }
  cur = cur $0 "\n"
  next
}
$1 == "fn" {
  inst = substr($2, 2)
  curkey = fkey[g, inst]
  cur = ""
  l = $0
  curq = 0
  if (g == 1 && (p = index(l, " ? ")) > 0) {
    curq = 1
    note(substr(l, p + 3))
    unknown++
    l = substr(l, 1, p - 1)
  }
  infn = l ~ / \{$/
  if (g == 0) {
    if (curkey in h0) { fail("stage0 has two fns " curkey); next }
    h0[curkey] = l
    order0[curkey] = ++n0
    if (!infn) b0[curkey] = ""
    next
  }
  if (curkey in seen1) { fail("stage1 has two fns " curkey); next }
  seen1[curkey] = 1
  if (!(curkey in h0)) { fail("stage1 has a fn stage0 lacks: " curkey); next }
  if (order0[curkey] < last) { fail("fn order: stage1 has " curkey " after a fn stage0 has behind it"); next }
  last = order0[curkey]
  h = h0[curkey]
  if (curq) sub(/ \{$/, "", h)
  else if ((h ~ / \{$/) != infn) { fail("stage0 " h0[curkey] ", stage1 " $0); next }
  if (header(1, l) != header(0, h)) { fail("header of " curkey ": stage0 " h0[curkey] ", stage1 " $0); next }
  if (!infn && !curq) end_fn()
  next
}
$1 == "claim" {
  inst = substr($2, 2)
  k = fkey[g, inst]
  l = $0
  sub(/^claim @[0-9.u]+ /, "claim ", l)
  if (g == 0) claim0[k] = claim0[k] l "\n"
  else claim1[k] = claim1[k] l "\n"
  next
}
$1 == "decl" {
  if (g == 0) decl0[$0] = 1
  else if (!($0 in decl0)) fail("stage1 has a decl stage0 lacks: " $0)
  next
}
$1 == "type" { next }
$1 == "shape" {
  l = rewrite(g, $0)
  if (g == 0) shape0[l] = 1
  else if (!(l in shape0)) fail("stage1 has a shape stage0 lacks: " $0)
  next
}
$1 == "str" {
  k = str[g, $2]
  if (g == 0) str0[k] = 1
  else if (!(k in str0)) fail("stage1 has a string stage0 lacks: " $0)
  next
}
$1 == "site" { next }
$1 == "static" {
  cst = $4
  ty = "c" canon(g, $3)
  if (g == 0) { st0[cst] = ty; img0[cst] = ""; next }
  if (!(cst in st0)) { fail("stage1 has a static stage0 lacks: " $0); next }
  if (st0[cst] != ty) { fail("static " cst ": its type differs"); next }
  stq[cst] = $NF == "?"
  if (stq[cst]) marked++
  img1[cst] = ""
  nst1++
  st1name[nst1] = cst
  next
}
$1 == "data" || $1 == "ref" {
  p = stpath[g, $2]
  l = $0
  sub(/^(data|ref) [0-9]+ /, $1 " ", l)
  if ($1 == "ref") {
    if ($4 == "static") l = "ref " $3 " static {" stpath[g, $5] "} " $6
    else l = "ref " $3 " s{" str[g, $4] "} " $5
  }
  if (g == 0) img0[p] = img0[p] l "\n"
  else img1[p] = img1[p] l "\n"
  next
}
$1 == "main" {
  k = fkey[g, substr($2, 2)]
  if (g == 0) main0 = k
  else if (k != main0) fail("main: stage0 " main0 ", stage1 " k)
  next
}
$1 == "cell" {
  if (g == 0) cell0 = $0
  else if ($0 != cell0) fail("cell: stage0 " cell0 ", stage1 " $0)
  next
}
g == 1 && $1 == "run" && $2 == "?" {
  r = $0
  sub(/^run \? /, "", r)
  split(r, rw, " ")
  if (rw[1] in done) fail("reason `" rw[1] "` is listed in a forms file as done: " $0)
  nrun++
  runlines[nrun] = r
  next
}
g == 1 && $1 == "job" && (p = index($0, " ? ")) > 0 {
  note(substr($0, p + 3))
  unknown++
  next
}
{ fail("line " FNR " of " (g == 0 ? "stage0" : "stage1") " is no record: " $0) }

END {
  if (bad == "" && infn) fail("a body without its end")
  for (i = 1; i <= nst1 && bad == ""; i++) {
    k = st1name[i]
    if (!stq[k] && img1[k] != img0[k]) fail("static " k ": its image differs")
    if (stq[k] && img1[k] != "") fail("static " k " is marked `?` and has an image")
  }
  if (bad == "" && unknown + nrun + marked == 0) fail("stage1's first line is marked `?` and no record is")
  for (k in lowered) if (bad == "" && claim1[k] != claim0[k]) fail("claims of " k " differ")
  printf "" > reasons
  for (i = 1; i <= nreason; i++) print rlines[i] > reasons
  for (i = 1; i <= nrun; i++) print "run " runlines[i] > reasons
  print n0 + 0, matched + 0, unknown + 0 > cnt
  if (bad != "") { print bad > diff; exit 1 }
}
