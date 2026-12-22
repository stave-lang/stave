#!/bin/sh
# Compares the golden manifests of a head tree with those of its base and prints a markdown
# report on stdout. Exit 0 whatever differs, 1 when the compare itself fails (a manifest it
# cannot read, a failing tool: the report is then partial), 2 on a usage error.
#   tools/ci-step/golden-compare.sh BASE_DIR HEAD_DIR
#   tools/ci-step/golden-compare.sh --self-test
#
# Each directory holds manifest files (any depth; the gate of a line is its file's path below the
# directory). A manifest line is `ENTRY SHA256 BYTES` for a whole dump, or `ENTRY#ITEM SHA256
# BYTES` for one item of it (tools/ci-step/golden-items.sh). A file whose lines start with `=== `
# is a stats file (the form of gate/stats.txt, which stage1-gate writes: `=== KEY`, then `PHASE MS
# ITEMS ROUNDS FALLBACKS PEAK_BYTES` lines).
#
# Report: per gate the entries added, removed, changed, and bytes; then the items that changed in
# the changed entries, one row per item and the gates and kinds it changed in: the number of
# entries, and the base and head hash when it changed the same way in all of them, else the
# number of distinct (base, head) variants; most entries first, then fewest variants (at most
# GOLDEN_COMPARE_TOP, default 50, rows); then the changed entries no item explains (no item
# differs, or one side has no items), per gate and kind; then, with stats files, the ITEMS and
# PEAK_BYTES sums per phase. A BASE_DIR that is missing or holds no file prints `no baseline` and
# the head totals; one whose files hold no manifest line is an error.
set -u

usage() {
  echo "usage: golden-compare.sh BASE_DIR HEAD_DIR | --self-test" >&2
  exit 2
}

export LC_ALL=C
TOP="${GOLDEN_COMPARE_TOP:-50}"
case "$TOP" in '' | *[!0-9]*) usage ;; esac

# collect DIR OUT: OUT.e (gate entry sha bytes), OUT.i (gate entry item sha bytes), OUT.s (gate
# phase items peak), tab separated. Returns 1 when DIR cannot be read.
collect() {
  : >"$2.e" || return 1
  : >"$2.i" || return 1
  : >"$2.s" || return 1
  [ -d "$1" ] || return 0
  find "$1" -path "$1/bless" -prune -o -type f -print >"$2.found" || return 1
  sort "$2.found" >"$2.files" || return 1
  [ -s "$2.files" ] || return 0
  # Lines are read with getline: file names come from a list, so none is taken for an awk
  # assignment operand.
  awk -v pre="$1/" -v e="$2.e" -v it="$2.i" -v st="$2.s" '
    {
      file = $0
      gate = substr(file, length(pre) + 1)
      sub(/^\/+/, "", gate)
      # golden-lib writes the items of MANIFEST in MANIFEST.items: the same gate.
      sub(/\.items$/, "", gate)
      stats = -1
      while ((r = (getline line < file)) > 0) {
        if (stats < 0) stats = (substr(line, 1, 4) == "=== ")
        n = split(line, a, " ")
        if (stats) {
          if (a[1] != "===" && n >= 3) printf "%s\t%s\t%s\t%s\n", gate, a[1], a[3], (n >= 6 ? a[6] : "-") > st
          continue
        }
        if (n != 3 || a[2] !~ /^[0-9a-f]+$/) continue
        h = index(a[1], "#")
        if (h) printf "%s\t%s\t%s\t%s\t%s\n", gate, substr(a[1], 1, h - 1), substr(a[1], h + 1), a[2], a[3] > it
        else printf "%s\t%s\t%s\t%s\n", gate, a[1], a[2], a[3] > e
      }
      if (r < 0) { printf "golden-compare: cannot read %s\n", file > "/dev/stderr"; bad = 1 }
      close(file)
    }
    END { exit bad }
  ' "$2.files" || return 1
  if [ ! -s "$2.e" ] && [ ! -s "$2.i" ] && [ ! -s "$2.s" ]; then
    echo "golden-compare: $1 holds files but no manifest line" >&2
    return 1
  fi
}

report() {
  t=$3
  collect "$1" "$t/b" || return 1
  collect "$2" "$t/h" || return 1

  # Entry kind: what an entry key names after its case (`case:lir` -> lir, `.../x86_64-linux-
  # debug/ir.txt` -> ir.txt, `T.s1.fns` -> s1.fns).
  kindfn='
    function kind(k,   n, a, c) {
      if (index(k, ":")) { sub(/.*:/, "", k); return k }
      n = split(k, a, "/"); c = a[n]
      if (c ~ /\..*\./) { sub(/^[^.]*\./, "", c); return c }
      if (c ~ /^[a-z0-9]+\.[a-z0-9]+$/ && length(c) <= 12) return c
      if (c ~ /\./) { sub(/^.*\./, ".", c); return c }
      return (length(c) <= 8 && c !~ /_/) ? c : "(other)"
    }
    function md(s) { gsub(/\|/, "\\|", s); gsub(/`/, "'"'"'", s); return s }'

  echo "## Golden hashes"
  echo
  if [ ! -s "$t/b.e" ] && [ ! -s "$t/b.i" ] && [ ! -s "$t/b.s" ]; then
    echo "no baseline"
    echo
    echo "| gate | entries | bytes |"
    echo "|---|---:|---:|"
    awk -F'\t' '{ n[$1]++; b[$1] += $4 } END { for (g in n) printf "| %s | %d | %d |\n", g, n[g], b[g] }' "$t/h.e" >"$t/htotals" || return 1
    sort "$t/htotals" || return 1
    return 0
  fi

  # Entries: totals per gate, the changed list, examples of added and removed ones.
  awk -F'\t' -v ch="$t/changed" -v ar="$t/addrem" '
    FNR == NR { k = $1 SUBSEP $2; bs[k] = $3; bb[k] = $4; g[$1] = 1; next }
    {
      k = $1 SUBSEP $2; g[$1] = 1; hb[$1] += $4; hn[$1]++
      if (!(k in bs)) { add[$1]++; printf "added\t%s\t%s\n", $1, $2 > ar; next }
      seen[k] = 1
      if (bs[k] != $3) { chg[$1]++; printf "%s\t%s\n", $1, $2 > ch } else same[$1]++
    }
    END {
      for (k in bs) {
        split(k, a, SUBSEP); bb2[a[1]] += bb[k]; bn[a[1]]++
        if (!(k in seen)) { rem[a[1]]++; printf "removed\t%s\t%s\n", a[1], a[2] > ar }
      }
      for (x in g) printf "%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n", x, bn[x], hn[x], add[x], rem[x], chg[x], bb2[x], hb[x]
    }
  ' "$t/b.e" "$t/h.e" >"$t/totals.raw" || return 1
  sort "$t/totals.raw" >"$t/totals" || return 1
  : >>"$t/changed"
  : >>"$t/addrem"

  echo "| gate | entries base | entries head | added | removed | changed | bytes base | bytes head | bytes Δ% |"
  echo "|---|---:|---:|---:|---:|---:|---:|---:|---:|"
  awk -F'\t' '{
    d = ($7 > 0) ? sprintf("%+.2f", ($8 - $7) * 100 / $7) : "-"
    printf "| %s | %d | %d | %d | %d | %d | %d | %d | %s |\n", $1, $2, $3, $4, $5, $6, $7, $8, d
  }' "$t/totals" || return 1
  echo

  if [ -s "$t/addrem" ]; then
    awk -F'\t' '{ n[$1]++ } END { printf "Added entries: %d, removed: %d.\n", n["added"], n["removed"] }' "$t/addrem" || return 1
    sort "$t/addrem" >"$t/addrem.sorted" || return 1
    awk -F'\t' '{ c[$1]++; if (c[$1] <= 10) printf "- %s `%s` %s\n", $1, $2, $3 }' "$t/addrem.sorted" || return 1
    echo
  fi

  # Items of the changed entries only; an entry gets an item explanation when both sides have
  # items for it.
  awk -F'\t' -v cnt="$t/icount" '
    FILENAME == ARGV[1] { ch[$1 SUBSEP $2] = 1; next }
    {
      k = $1 SUBSEP $2
      if (!(k in ch)) next
      side = (FILENAME == ARGV[2]) ? "b" : "h"
      c[k SUBSEP side]++
      printf "%s\t%s\t%s\t%s\t%s\t%s\n", $1, $2, $3, side, $4, $5
    }
    END { for (x in c) { split(x, a, SUBSEP); printf "%s\t%s\t%s\n", a[1], a[2], a[3] > cnt } }
  ' "$t/changed" "$t/b.i" "$t/h.i" >"$t/items.raw" || return 1
  sort -t "$(printf '\t')" -k1,1 -k2,2 -k3,3 -k4,4 "$t/items.raw" >"$t/items" || return 1
  : >>"$t/icount"

  awk -F'\t' -v ex="$t/explained" '
    FILENAME == ARGV[1] { has[$1 SUBSEP $2 SUBSEP $3] = 1; next }
    function flush() {
      if (cur == "") return
      if (bsha != hsha && ((pg SUBSEP pe SUBSEP "b") in has) && ((pg SUBSEP pe SUBSEP "h") in has)) {
        printf "%s\t%s\t%s\t%d\t%s\t%s\n", pi, (bsha == "" ? "-" : bsha), (hsha == "" ? "-" : hsha), hb - bb, pg, pe
        if (!((pg SUBSEP pe) in done)) { done[pg SUBSEP pe] = 1; printf "%s\t%s\n", pg, pe > ex }
      }
      bsha = ""; hsha = ""; bb = 0; hb = 0
    }
    {
      k = $1 SUBSEP $2 SUBSEP $3
      if (k != cur) { flush(); cur = k; pg = $1; pe = $2; pi = $3 }
      if ($4 == "b") { bsha = $5; bb = $6 } else { hsha = $5; hb = $6 }
    }
    END { flush() }
  ' "$t/icount" "$t/items" >"$t/ichanges.raw" || return 1
  sort -t "$(printf '\t')" -k1,1 -k2,2 -k3,3 "$t/ichanges.raw" >"$t/ichanges" || return 1
  : >>"$t/explained"

  # Groups: one per (item, base hash, head hash), with the gates and kinds it is in; then one row
  # per (item, gates and kinds) over its groups: a change made the same way everywhere is one
  # variant, one whose text differs per entry (code that embeds a module-wide number) many.
  awk -F'\t' "$kindfn"'
    function flush() {
      if (cur != "") printf "%s\t%s\t%d\t%s\t%s\t%d\t%s\n", gi, gw (nw > 3 ? " +" (nw - 3) : ""), n, gb, gh, gd, ge
    }
    {
      k = $1 SUBSEP $2 SUBSEP $3
      if (k != cur) { flush(); cur = k; n = 0; gi = $1; gb = $2; gh = $3; gd = $4; ge = $6; gw = ""; nw = 0; delete gs }
      n++
      w = $5 " " kind($6)
      if (!(w in gs)) { gs[w] = 1; if (++nw <= 3) gw = gw (nw > 1 ? ", " : "") w }
    }
    END { flush() }
  ' "$t/ichanges" >"$t/groups1" || return 1
  sort -t "$(printf '\t')" -k1,1 -k2,2 -k3,3nr "$t/groups1" >"$t/groups2" || return 1
  awk -F'\t' '
    function flush() {
      if (cur != "") printf "%d\t%d\t%s\t%s\t%s\t%s\t%d\t%s\n", n, v, gi, gw, gb, gh, gd, ge
    }
    {
      k = $1 SUBSEP $2
      if (k != cur) { flush(); cur = k; n = 0; v = 0; gi = $1; gw = $2; gb = $4; gh = $5; gd = $6; ge = $7 }
      n += $3; v++
    }
    END { flush() }
  ' "$t/groups2" >"$t/groups3" || return 1
  sort -t "$(printf '\t')" -k1,1nr -k2,2n -k3,3 "$t/groups3" >"$t/groups" || return 1

  ngroups=$(wc -l <"$t/groups" | tr -d ' ')
  nchanges=$(wc -l <"$t/ichanges" | tr -d ' ')
  nexpl=$(wc -l <"$t/explained" | tr -d ' ')
  nchanged=$(wc -l <"$t/changed" | tr -d ' ')
  if [ "$nchanged" = 0 ]; then
    echo "No entry changed."
  else
    echo "### Changed items"
    echo
    if [ "$ngroups" = 0 ]; then
      echo "No item-level changes."
    else
      echo "$nchanges item changes in $nexpl of $nchanged changed entries, $ngroups items."
      echo
      echo "| entries | item | gate kind | base → head | Δbytes | example entry |"
      echo "|---:|---|---|---|---:|---|"
      head -n "$TOP" "$t/groups" | awk -F'\t' "$kindfn"'
        {
          if ($2 > 1) { c = $2 " variants"; d = "" }
          else {
            c = (($5 == "-") ? "added" : substr($5, 1, 8)) " → " (($6 == "-") ? "removed" : substr($6, 1, 8))
            d = sprintf("%+d", $7)
          }
          printf "| %d | `%s` | %s | %s | %s | `%s` |\n", $1, md($3), md($4), c, d, md($8)
        }' || return 1
      if [ "$ngroups" -gt "$TOP" ]; then
        echo
        echo "$((ngroups - TOP)) more items not shown."
      fi
    fi
    echo
    # Changed entries without an item explanation, per gate and kind.
    awk -F'\t' "$kindfn"'
      FILENAME == ARGV[1] { ex[$1 SUBSEP $2] = 1; next }
      !(($1 SUBSEP $2) in ex) {
        k = $1 SUBSEP kind($2); n[k]++
        if (n[k] <= 3) eg[k] = eg[k] (n[k] > 1 ? ", " : "") "`" md($2) "`"
      }
      END { for (k in n) { split(k, a, SUBSEP); printf "%d\t%s\t%s\t%s\n", n[k], a[1], a[2], eg[k] } }
    ' "$t/explained" "$t/changed" >"$t/unexpl.raw" || return 1
    sort -t "$(printf '\t')" -k1,1nr -k2,2 "$t/unexpl.raw" >"$t/unexpl" || return 1
    if [ -s "$t/unexpl" ]; then
      echo "### Changed entries without item-level explanation"
      echo
      echo "| entries | gate | kind | examples |"
      echo "|---:|---|---|---|"
      awk -F'\t' '{ printf "| %d | %s | %s | %s |\n", $1, $2, $3, $4 }' "$t/unexpl" || return 1
      echo
    fi
  fi

  if [ -s "$t/b.s" ] || [ -s "$t/h.s" ]; then
    echo "### Stats per phase"
    echo
    echo "| phase | items base | items head | Δ% | peak bytes base | peak bytes head | Δ% |"
    echo "|---|---:|---:|---:|---:|---:|---:|"
    awk -F'\t' '
      function pct(a, b) { return (a > 0) ? sprintf("%+.2f", (b - a) * 100 / a) : "-" }
      {
        s = (FILENAME == ARGV[1]) ? "b" : "h"
        if (!($2 in ord)) { ord[$2] = ++np; name[np] = $2 }
        if ($3 ~ /^[0-9]+$/) it[$2 SUBSEP s] += $3
        if ($4 ~ /^[0-9]+$/) { pk[$2 SUBSEP s] += $4; haspk[$2] = 1 }
      }
      END {
        for (i = 1; i <= np; i++) {
          p = name[i]; ib = it[p SUBSEP "b"] + 0; ih = it[p SUBSEP "h"] + 0
          if (haspk[p]) { pb = pk[p SUBSEP "b"] + 0; ph = pk[p SUBSEP "h"] + 0; q = pb " | " ph " | " pct(pb, ph) } else q = "- | - | -"
          printf "| %s | %d | %d | %s | %s |\n", p, ib, ih, pct(ib, ih), q
        }
      }
    ' "$t/b.s" "$t/h.s" || return 1
    echo
  fi
}

self_test() {
  st=$(mktemp -d "${TMPDIR:-/tmp}/golden-compare-test.XXXXXX")
  trap 'rm -rf "$st"' EXIT
  me="$0"
  items="$(dirname "$0")/golden-items.sh"
  fail=0
  check() {
    if grep -qF -- "$2" "$st/out"; then :; else
      echo "golden-compare self-test: $1: missing: $2" >&2
      fail=1
    fi
  }

  # The IR text of two modules that differ by one body and by every id a change elsewhere shifts
  # (fn instances, types, strings, sites): only that fn's item and the site lines may differ.
  mkdir -p "$st/a" "$st/b"
  cat >"$st/a/ir.txt" <<'EOF'
stave.ir 4 "x86_64-linux-v2" debug checked
decl d5 struct std.vec.Vec
type t0 int u 8
type t1 int u size
type t2 adt d5
type t3 ref t2
shape t2 struct t1 t1
str s0 "hi"
site 0 "std/vec.stv" 10 4 std.vec.len
site 1 "std/vec.stv" 11 9 std.vec.len
site 2 "a.stv" 3 1 main.main
site 3 "a.stv" 4 5 main.main
main @1
fn @0 std.vec.len(t3) -> t1 site 0 {
b0(%0: t3):
  %1 = call t1 @0 %0 !1
  ret %1
}
fn @1 main.main() -> t1 site 2 {
b0():
  %0 = const.str t0 s0
  %1 = call t1 @0 %0 !3
  ret %1
}
EOF
  cat >"$st/b/ir.txt" <<'EOF'
stave.ir 4 "x86_64-linux-v2" debug checked
decl d5 struct std.vec.Vec
decl d6 struct std.vec.Extra
type t0 int u 8
type t1 int u 16
type t2 int u size
type t3 adt d5
type t4 adt d6
type t5 ref t3
shape t3 struct t2 t2
shape t4 struct t1
str s0 "a"
str s1 "hi"
site 0 "std/vec.stv" 5 4 std.vec.extra
site 1 "std/vec.stv" 12 4 std.vec.len
site 2 "std/vec.stv" 13 9 std.vec.len
site 3 "a.stv" 3 1 main.main
site 4 "a.stv" 4 5 main.main
main @2
fn @0 std.vec.extra() site 0 {
b0():
  ret
}
fn @1 std.vec.len(t5) -> t2 site 1 {
b0(%0: t5):
  %1 = call t2 @1 %0 !2
  ret %1
}
fn @2 main.main() -> t2 site 3 {
b0():
  %0 = const.str t0 s1
  %1 = call t2 @1 %0 !4
  %2 = add t2 %1 1
  ret %2
}
EOF
  sh "$items" "$st/a/ir.txt" >"$st/a/items" || fail=1
  sh "$items" "$st/b/ir.txt" >"$st/b/items" || fail=1
  sort "$st/a/items" >"$st/a/s"
  sort "$st/b/items" >"$st/b/s"
  join "$st/a/s" "$st/b/s" | awk '$2 != $4 { print $1 }' >"$st/out"
  join -v 2 "$st/a/s" "$st/b/s" | awk '{ print "+" $1 }' >>"$st/out"
  printf 'decls\nfn:main.main\nsites:std/vec.stv\nstrs\ntypes\n+fn:std.vec.extra\n+shape:adt_std.vec.Extra\n' | sort >"$st/want"
  sort "$st/out" >"$st/got"
  if ! cmp -s "$st/want" "$st/got"; then
    echo "golden-compare self-test: IR items differ: $(tr '\n' ' ' <"$st/got")" >&2
    fail=1
  fi

  # Code text: the site row a trap call takes as an immediate moves by an unrelated row.
  mkdir -p "$st/ca" "$st/cb"
  for d in ca cb; do
    {
      echo 'stave.ir 4 "x86_64-linux-v2" debug checked'
      echo 'type t0 int u 32'
      echo 'site 0 "runtime/panic.stv" 5 1 runtime.panic.trap'
      [ "$d" = ca ] || echo 'site 1 "runtime/panic.stv" 9 1 runtime.panic.trap'
      echo "site $([ "$d" = ca ] && echo 1 || echo 2) \"a.stv\" 3 1 main.f"
      echo "site $([ "$d" = ca ] && echo 2 || echo 3) \"a.stv\" 4 7 main.f"
      echo 'fn @0 runtime.panic.trap(t0, t0) site 0 {'
      echo 'b0(%0: t0, %1: t0):'
      echo '  ret'
      echo '}'
      echo "fn @1 main.f() site $([ "$d" = ca ] && echo 1 || echo 2) {"
      echo 'b0():'
      echo '  ret'
      echo '}'
    } >"$st/$d/ir.txt"
    r=$([ "$d" = ca ] && echo 02 || echo 03)
    printf 'fns 1\nfn 1 15\nhex bf00000000be%s000000e800000000\nreloc 11 x86_pc32 fn.0 -4\nend\n' "$r" >"$st/$d/ir.s1.fns"
    sh "$items" "$st/$d/ir.s1.fns" >"$st/$d/items" || fail=1
  done
  a=$(grep '^fn:main.f ' "$st/ca/items" | cut -d' ' -f2)
  b=$(grep '^fn:main.f ' "$st/cb/items" | cut -d' ' -f2)
  if [ -z "$a" ] || [ "$a" != "$b" ]; then
    echo "golden-compare self-test: fns: fn:main.f differs or is missing" >&2
    fail=1
  fi

  # Front-end dumps: a file of tokens moves by an unrelated earlier file; per-file items stay.
  mkdir -p "$st/fa" "$st/fb"
  printf '0 00000001 "main"\n1 00000002 "std"\n2 00000003 "vec"\n3 00000004 "len"\n' >"$st/fa/strings.txt"
  printf '0 00000001 "main"\n1 00000002 "std"\n2 00000003 "vec"\n3 00000004 "len"\n4 00000005 "io"\n' >"$st/fb/strings.txt"
  printf 'd0 module d0 - 0 - - 0 pub file 0 path[0]\nd1 module d1 - 2 - - 0 pub file 1 path[1 2]\nd2 fn d1 - 3 1 4 0 pub gen[] params[] ret - self -\n' >"$st/fa/sigs.txt"
  printf 'd0 module d0 - 0 - - 0 pub file 0 path[0]\nd1 module d1 - 4 - - 0 pub file 1 path[1 4]\nd2 module d2 - 2 - - 0 pub file 2 path[1 2]\nd3 fn d2 - 3 2 4 0 pub gen[] params[] ret - self -\n' >"$st/fb/sigs.txt"
  printf '0 0 0 10 ok\n1 1 0 20 ok\n' >"$st/fa/items.txt"
  printf '0 0 0 10 ok\n1 1 0 5 ok\n2 2 0 20 ok\n' >"$st/fb/items.txt"
  printf '0 0 fn\n1 0 fn\n1 3 Ident\n' >"$st/fa/tokens.txt"
  printf '0 0 fn\n1 0 import\n2 0 fn\n2 3 Ident\n' >"$st/fb/tokens.txt"
  printf '1 2 -> decl 2\n' >"$st/fa/names.txt"
  printf '2 2 -> decl 3\n' >"$st/fb/names.txt"
  for k in tokens names; do
    sh "$items" "$st/fa/$k.txt" >"$st/fa/$k.items" || fail=1
    sh "$items" "$st/fb/$k.txt" >"$st/fb/$k.items" || fail=1
    a=$(grep '^file:std.vec ' "$st/fa/$k.items" | cut -d' ' -f2)
    b=$(grep '^file:std.vec ' "$st/fb/$k.items" | cut -d' ' -f2)
    if [ -z "$a" ] || [ "$a" != "$b" ]; then
      echo "golden-compare self-test: $k: file:std.vec differs or is missing" >&2
      fail=1
    fi
  done

  # Manifests: one item changed the same way in three entries, one changed differently in two
  # (its items in the MANIFEST.items file golden-lib writes), one entry without items, one added,
  # a stats file.
  z=0000000000000000000000000000000000000000000000000000000000000000
  mkdir -p "$st/base/gate" "$st/head/gate"
  {
    for c in a b c; do
      echo "$c.stv:lir 1111${z#0000} 100"
      echo "$c.stv:lir#fn:std.vec.len 2222${z#0000} 40"
      echo "$c.stv:lir#fn:main.main 33$c${z#000} 60"
    done
    for c in e f; do
      echo "$c.stv:lir 99$c${z#000} 50"
      echo "$c.stv:lir#fn:runtime.sc0 98$c${z#000} 50" >>"$st/base/gate/dumps.sha.items"
    done
    echo "d.stv:tokens 4444${z#0000} 10"
  } >"$st/base/gate/dumps.sha"
  {
    for c in a b c; do
      echo "$c.stv:lir 5555${z#0000} 104"
      echo "$c.stv:lir#fn:std.vec.len 6666${z#0000} 44"
      echo "$c.stv:lir#fn:main.main 33$c${z#000} 60"
    done
    for c in e f; do
      echo "$c.stv:lir 97$c${z#000} 50"
      echo "$c.stv:lir#fn:runtime.sc0 96$c${z#000} 50" >>"$st/head/gate/dumps.sha.items"
    done
    echo "d.stv:tokens 7777${z#0000} 12"
    echo "e.stv:tokens 8888${z#0000} 12"
  } >"$st/head/gate/dumps.sha"
  printf '=== a\nread X 100 - - -\nparse X 50 - - 1000\n' >"$st/base/gate/stats.txt"
  printf '=== a\nread X 110 - - -\nparse X 50 - - 1100\n' >"$st/head/gate/stats.txt"
  sh "$me" "$st/base" "$st/head" >"$st/out" || fail=1
  check totals '| gate/dumps.sha | 6 | 7 | 1 | 0 | 6 |'
  check group '| 3 | `fn:std.vec.len` | gate/dumps.sha lir | 22220000 → 66660000 | +4 | `a.stv:lir` |'
  check variants '| 2 | `fn:runtime.sc0` | gate/dumps.sha lir | 2 variants |  | `e.stv:lir` |'
  check unexplained '| 1 | gate/dumps.sha | tokens | `d.stv:tokens` |'
  check added '- added `gate/dumps.sha` e.stv:tokens'
  check stats '| read | 100 | 110 | +10.00 | - | - | - |'
  check peak '| parse | 50 | 50 | +0.00 | 1000 | 1100 | +10.00 |'
  if grep -qF 'fn:main.main' "$st/out"; then
    echo "golden-compare self-test: an unchanged item is reported" >&2
    fail=1
  fi
  sh "$me" "$st/base/" "$st/head//" >"$st/out" || fail=1
  check slash '| gate/dumps.sha | 6 | 7 | 1 | 0 | 6 |'
  sh "$me" "$st/none" "$st/head" >"$st/out" || fail=1
  check baseline 'no baseline'
  # A base that cannot be read is an error, never `no baseline`.
  mkdir -p "$st/junk/gate"
  echo 'no manifest here' >"$st/junk/gate/dumps.sha"
  rc=0
  sh "$me" "$st/junk" "$st/head" >"$st/out" 2>/dev/null || rc=$?
  [ "$rc" = 1 ] || { echo "golden-compare self-test: unreadable base exit $rc, want 1" >&2; fail=1; }
  if grep -qF 'no baseline' "$st/out"; then
    echo "golden-compare self-test: an unreadable base is reported as no baseline" >&2
    fail=1
  fi
  rc=0
  sh "$me" "$st/base" >/dev/null 2>&1 || rc=$?
  [ "$rc" = 2 ] || { echo "golden-compare self-test: usage exit $rc, want 2" >&2; fail=1; }
  if [ "$fail" = 0 ]; then echo "golden-compare self-test: ok"; fi
  return "$fail"
}

if [ "$#" = 1 ] && [ "$1" = --self-test ]; then
  self_test
  exit $?
fi
[ "$#" = 2 ] || usage
# A trailing slash would cut a character off every gate name.
base=$1
head=$2
while :; do case "$base" in ?*/) base=${base%/} ;; *) break ;; esac; done
while :; do case "$head" in ?*/) head=${head%/} ;; *) break ;; esac; done
[ -d "$head" ] || usage
tmp=$(mktemp -d "${TMPDIR:-/tmp}/golden-compare.XXXXXX") || exit 1
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' INT TERM
if ! report "$base" "$head" "$tmp"; then
  echo "golden-compare: failed; the report above is partial" >&2
  exit 1
fi
exit 0
