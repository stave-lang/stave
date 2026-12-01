# The comparison of one text for the gate `x64fn` (be-gate/x64fn.sh):
#   awk -f x64fn.awk LANDED T.fns T.s1.fns
# LANDED: the landed tokens, one per line. Prints `sum COMPARED EQUAL WAITING`, one line
# `miss TOKEN N` per token that is not landed (N fns of the text need it), and per compared fn
# that differs `diff FILE fn ID: ...` with the first differing line of both sides.
FNR == 1 { part++ }
part == 1 { landed[$1] = 1; next }
part == 2 && $1 == "fn" { cur = $2; ids[n++] = cur; rec0[cur] = $0 "\n"; next }
part == 2 && $1 == "needs" { needs[cur] = $0; next }
part == 2 && ($1 == "fns" || $1 == "end") { next }
part == 2 { rec0[cur] = rec0[cur] $0 "\n"; next }
part == 3 && $1 == "fn" { cur = $2; rec1[cur] = $0 "\n"; next }
part == 3 && ($1 == "fns" || $1 == "end") { next }
part == 3 { rec1[cur] = rec1[cur] $0 "\n"; next }
END {
  for (k = 0; k < n; k++) {
    id = ids[k]
    m = split(needs[id], t, " ")
    wait = 0
    for (j = 2; j <= m; j++) {
      if (!(t[j] in landed)) { wait = 1; miss[t[j]]++ }
    }
    if (wait) { waiting++; continue }
    compared++
    if (rec0[id] == rec1[id]) { equal++; continue }
    a = split(rec0[id], x, "\n")
    b = split(rec1[id], y, "\n")
    for (j = 1; j <= a || j <= b; j++) {
      if (x[j] != y[j]) break
    }
    printf "diff %s fn %s: line %d: stage0 `%s` stage1 `%s`\n", FILENAME, id, j, substr(x[j], 1, 120), substr(y[j], 1, 120)
  }
  printf "sum %d %d %d\n", compared, equal, waiting
  for (tk in miss) printf "miss %s %d\n", tk, miss[tk]
}
