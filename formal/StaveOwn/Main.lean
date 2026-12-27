import StaveOwn.Print
import StaveOwn.Gen
import StaveOwn.Small
import StaveOwn.Shrink
import StaveOwn.Power

open StaveOwn

def fuel : Nat := 100000

structure Args where
  seed : Nat := 1
  first : Nat := 0
  n : Nat := 100
  out : String := "out"
  cfg : Gen.Cfg := {}

def parseArgs : List String → Args → Except String Args
  | [], a => .ok a
  | "--out" :: v :: r, a => parseArgs r { a with out := v }
  | "--cond-temps" :: r, a => parseArgs r { a with cfg := { a.cfg with condTemps := true } }
  | "--lost-proofs" :: r, a => parseArgs r { a with cfg := { a.cfg with lostProofs := true } }
  | k :: v :: r, a => match v.toNat? with
    | none => .error s!"bad {k} {v}"
    | some z => match k with
      | "--seed" => parseArgs r { a with seed := z }
      | "--first" => parseArgs r { a with first := z }
      | "--n" => parseArgs r { a with n := z }
      | "--risky" => parseArgs r { a with cfg := { a.cfg with risky := z } }
      | _ => .error s!"unknown argument {k}"
  | k :: _, _ => .error s!"unknown argument {k}"

def pad (i : Nat) : String :=
  let s := toString i
  String.ofList (List.replicate (5 - s.length) '0') ++ s

def atMostOnce (o : Outcome) : Bool :=
  (List.range o.made).all (fun u => o.dropped.count u ≤ 1) && o.dropped.all (· < o.made)

def fault (o : Outcome) : Option String :=
  match o.fin with
  | .exit _ => if o.once then none else some "a value is not dropped exactly once"
  | .panic _ _ => if atMostOnce o then none else some "a value is dropped twice"
  | e => some e.text

structure Made where
  text : String
  expect : String
  outcome : Outcome
  notes : Array String

def make (cfg : Gen.Cfg) (seed i : Nat) : Made :=
  let (P, notes) := Gen.program cfg seed i
  let (P, text) := P.emit
  let o := run fuel P
  ⟨text, o.text, o, notes⟩

abbrev Tally := List (String × Nat × Nat)

def Tally.add (t : Tally) (k : String) (n : Nat) : Tally :=
  match t with
  | [] => [(k, 1, n)]
  | (j, a, b) :: r => if j = k then (j, a + 1, b + n) :: r else (j, a, b) :: Tally.add r k n

def count (xs : Array String) : List (String × Nat) :=
  let step (t : List (String × Nat)) (x : String) : List (String × Nat) :=
    if t.any (·.1 = x) then t.map fun p => if p.1 = x then (p.1, p.2 + 1) else p else (x, 1) :: t
  xs.foldl step []

def addNotes (t : Tally) (xs : Array String) : Tally :=
  (count xs).foldl (fun t p => t.add p.1 p.2) t

def tallyText (t : Tally) : String :=
  let rows := t.toArray.qsort fun a b => a.2.1 < b.2.1 || (a.2.1 = b.2.1 && a.1 < b.1)
  "\n".intercalate (rows.toList.map fun (k, a, b) => s!"{a} programs, {b} times: {k}") ++ "\n"

def endName (o : Outcome) : String :=
  match o.fin with
  | .exit _ => "end: normal"
  | .panic k _ => s!"end: {trapText k}"
  | .stuck _ => "end: stuck"
  | .timeout => "end: timeout"

def ranges (o : Outcome) : List String :=
  let zs := o.lines.flatMap fun l => match l with
    | .print _ vs => vs.filterMap fun v => match v with
      | .int z => some z
      | _ => none
    | _ => []
  (if zs.any (· < 0) then ["output: a negative number"] else [])
    ++ (if zs.any (fun z => 2147483648 ≤ z && z < 4294967296) then ["output: a number from 2^31 to 2^32"] else [])
    ++ (if zs.any (4294967296 ≤ ·) then ["output: a number of 2^32 and more"] else [])

def counted (t : Tally) (m : Made) : Tally :=
  addNotes ((endName m.outcome :: ranges m.outcome).foldl (·.add · 1) t) m.notes

def gen (a : Args) : IO UInt32 := do
  IO.FS.createDirAll a.out
  let mut t : Tally := []
  let mut bad := 0
  let mut lines := 0
  for i in [a.first:a.first + a.n] do
    let m := make a.cfg a.seed i
    match fault m.outcome with
    | some e =>
      IO.eprintln s!"seed {a.seed} program {i}: {e}"
      IO.FS.writeFile s!"{a.out}/{pad i}.bad" m.text
      bad := bad + 1
    | none =>
      IO.FS.writeFile s!"{a.out}/{pad i}.stv" m.text
      IO.FS.writeFile s!"{a.out}/{pad i}.expect" m.expect
      t := counted t m
      lines := lines + m.outcome.lines.length
  IO.FS.writeFile s!"{a.out}/forms.txt" (tallyText t)
  IO.println s!"seed {a.seed}: {a.n - bad} programs, {bad} not usable, {lines} lines of output"
  return if bad = 0 then 0 else 1

def wanted : List String := [
  "let with drop glue", "let without drop glue", "let without a value", "x = v, first value",
  "first value on one branch", "first value on both branches", "move of a local",
  "move on one branch only", "x = v over a value", "x = v after a move",
  "x = v over a value on some paths", "x = f(x)", "x.a = v", "x[i] = v", "h.a = v", "*h = v",
  "x op= v", "mem.replace", "mem.swap", "mem.swap of two fields", "mem.drop", "block",
  "if with else", "if without else", "value if", "while", "loop condition with more", "loop",
  "for over a range", "for over the indices of a slice", "for over an array, pattern moves",
  "for over an array, pattern reads", "break", "continue", "return before the end",
  "match on a local", "match on a value", "match through &", "match through &mut",
  "match that reads a place", "match on a number", "match on a bool", "arm that moves",
  "arm that moves and ignores", "arm that reads", "arm through a reference",
  "arm that takes the whole", "nested pattern that can fail", "pattern into a part with impl Drop",
  "let pattern that moves", "let pattern that moves and ignores", "let pattern that reads",
  "let pattern that only reads a value", "let pattern through &", "let pattern through &mut",
  "let _ = value", "let _ = place", "call of a unit function", "field of a temporary",
  "& field of a temporary", "&mut field of a temporary", "& element of a temporary",
  "&mut element of a temporary", "pattern that reads a part of a temporary",
  "& place", "&mut place", "& temporary", "&mut temporary", "reference passed on", "local &",
  "local &mut", "local slice", "sub-slice of an array", "sub-slice of a slice",
  "sub-slice of a temporary", "sub-slice with open bounds", "index with open bounds",
  "dropped temporary in a statement", "dropped temporary in a branch of a value if",
  "dropped temporary in the right side of && or ||", "dropped temporary in an index",
  "dropped temporary in a return", "dropped temporary in the condition of an if",
  "dropped temporary in the condition of a loop", "dropped temporary in the header of a for",
  "dropped temporary in the header of a match", "len of an array", "len of a slice", "type without a field, with impl Drop", "opaque", "risky operation",
  "first element of a slice", "cast of a number of the upper half",
  "`>>`, `/` or `%` on a number of the upper half", "comparison with a number of the upper half",
  "call with & of a value with a drop in the condition of a value if",
  "output: a negative number", "output: a number from 2^31 to 2^32",
  "output: a number of 2^32 and more", "end: normal",
  "end: Overflow", "end: DivByZero", "end: Bounds"]

def lineFits (text : String) (o : Outcome) : Bool :=
  match o.fin with
  | .panic k l =>
    let line := (text.splitOn "\n").getD (l - 1) ""
    let has (ws : List String) : Bool := ws.any fun w => (line.splitOn w).length > 1
    match k with
    | .overflow => has [" + ", " - ", " * ", " << ", " >> ", " += ", " -= ", "(-"]
    | .divByZero => has [" / ", " % ", " /= ", " %= "]
    | .bounds => has ["["]
    | .contract => false
  | _ => true

def small : List (String × Prog × String) := [
  ("destructure", Small.destructure,
    "drop T0.0 2 p0 1 drop T0.0 4 p1 3 drop T0.0 3 drop T0.0 1 exit 0"),
  ("trapping", Small.trapping, "drop T0.0 4 drop T0.0 1 p0 5 6 panic Bounds 17")]

def twice : Outcome := ⟨1, [.drop 0 0 0 none, .drop 0 0 0 none], .panic .bounds 1⟩

def judge : List (String × Bool) := [
  ("a value dropped twice before a trap", (fault twice).isSome),
  ("a value never dropped", (fault ⟨1, [], .exit 0⟩).isSome),
  ("a value not yet dropped at a trap", (fault ⟨1, [], .panic .bounds 1⟩).isNone),
  ("a use after a move", (fault (run fuel (Small.main [
    .decl 0 false (.adt 0) (some (Small.d 1)),
    .expr (.drop (.move 0)), .expr (.drop (.move 0))]))).isSome)]

def selftest (n : Nat) : IO UInt32 := do
  let mut bad := 0
  for (name, ok) in judge do
    if !ok then
      IO.println s!"judged wrongly: {name}"
      bad := bad + 1
  for (name, P, want) in small do
    let got := " ".intercalate ((run fuel P.emit.1).text.splitOn "\n")
    if got != want ++ " " then
      IO.println s!"{name}: {got}"
      bad := bad + 1
  let mut t : Tally := []
  for i in [0:n] do
    let m := make {} 1 i
    if let some e := fault m.outcome then
      IO.println s!"program {i}: {e}"
      bad := bad + 1
    if !lineFits m.text m.outcome then
      IO.println s!"program {i}: line of {m.outcome.fin.text}"
      bad := bad + 1
    t := counted t m
  for w in wanted do
    let k := ((t.find? fun p => p.1 = w).map fun p => p.2.1).getD 0
    if 50 * k < n then
      IO.println s!"too rare: {w}, {k} of {n} programs"
      bad := bad + 1
  for (k, _, _) in t do
    if !wanted.contains k then
      IO.println s!"not in the list: {k}"
      bad := bad + 1
  IO.println s!"{n} programs, {wanted.length} forms, {bad} wrong"
  return if bad = 0 then 0 else 1

def shallow : Nat := 300

def power (n sites : Nat) : IO UInt32 := do
  let mut skipped := 0
  let mut rows : List (String × Nat × Nat × Nat) := Power.kinds.map fun k => (k.1, 0, 0, 0)
  for i in [0:n] do
    let P := (Gen.program {} 1 i).1
    let base := run shallow P
    if base.fin = .timeout then
      skipped := skipped + 1
      continue
    for (name, change) in Power.kinds do
      let total := Power.sites change P
      let step := max 1 (total / sites)
      let mut seen := 0
      for j in [0:min total sites] do
        let o := run shallow (Power.at change ((j * step + i) % total) P)
        if o.lines.map Line.text != base.lines.map Line.text || o.fin != base.fin then
          seen := seen + 1
      let (tried, k, any) := (min total sites, seen, if seen > 0 then 1 else 0)
      rows := rows.map fun r =>
        if r.1 = name then (r.1, r.2.1 + tried, r.2.2.1 + k, r.2.2.2 + any) else r
  for (name, tried, seen, any) in rows do
    IO.println
      s!"{name}: {tried} planted, {seen} seen ({100 * seen / max tried 1} %), in {any} programs"
  IO.println s!"{n} programs, {skipped} too deep and left out"
  return 0

def usage : String :=
  "usage: ownoracle gen --seed S --n N --out DIR [--first I] [--risky PCT] [--cond-temps] [--lost-proofs]\n" ++
  "       ownoracle shrink --seed S --index I --path C,..|- --from C --count N --out DIR [OPTIONS OF gen]\n" ++
  "       ownoracle selftest\n" ++
  "       ownoracle power"

def program (options : List String) : Except String (Nat → Nat → Prog) := do
  let a ← parseArgs options {}
  return fun seed i => (Gen.program a.cfg seed i).1

def main (args : List String) : IO UInt32 := do
  match args with
  | "gen" :: r => match parseArgs r {} with
    | .ok a => gen a
    | .error e => IO.eprintln e; return 2
  | "shrink" :: r => Shrink.command 5000 program r
  | ["selftest"] => selftest 400
  | ["power"] => power 100 8
  | _ => IO.eprintln usage; return 2
