import Oracle
import StaveCore.Print

/-!
`oracle gen --seed S --n N --out DIR [--fuel F] [--keep-trap PCT] [--keep-known]` writes
`DIR/NNNN.stv`, the program text (`progText`), and `DIR/NNNN.expect`, the model's result in
the form the compiled program shows it: `exit C`, or `panic Kind at LINE in FN` with the line
and fn the trap is raised in. `DIR/summary.txt` counts results and features. `--keep-known`
keeps the programs that meet the compiler divergences `GenCfg.avoidKnown` leaves out. Exit 1
when a program could not be generated or the tracer disagrees with `run`.

`oracle selftest` runs the checker on the corpus programs and on the ones the typing rejects.
-/

open StaveCore Oracle

def kindText : Trap → String
  | .overflow => "Overflow"
  | .divByZero => "DivByZero"
  | .bounds => "Bounds"
  | .contract => "Contract"

def obsText : Obs → String
  | .exit c => s!"exit {c}"
  | .panic k => s!"panic {kindText k}"
  | .stuck => "stuck"
  | .timeout => "timeout"

/-- A run-time `0`: the program is run without arguments, so the argument count is `1`. -/
def opaqueZero : String := "((env.count() as% u64) -% 1u64)"

def headerText : String := "import std.env;\n\n"

def headerLines : Nat := 2

/-- `render (printProg P)` under an import, with `main`'s call of the body fn given
`opaqueZero` for the literal `0u64` the model passes. Line numbers shift by `headerLines`. -/
def progText (P : Prog) (sh : Shape) : Except String String :=
  let f := Tok.text (.fname sh.body)
  let call := f ++ "(0u64)"
  let txt := render (printProg P)
  if (txt.splitOn call).length != 2 then .error s!"{call} is not unique"
  else .ok (headerText ++ txt.replace call (f ++ "(" ++ opaqueZero ++ ")"))

def expectText (P : Prog) (tr : Traced) : Except String String :=
  match tr.obs, tr.site with
  | .exit c, _ => .ok s!"exit {c}"
  | .panic k, some st =>
    match siteLine P st with
    | some l => .ok s!"panic {kindText k} at {l + headerLines} in {fnText P (siteFn st)}"
    | none => .error "trap site not found in the printed program"
  | .panic _, none => .error "trap without a site"
  | o, _ => .error s!"result {obsText o}"

def pad (w : Nat) (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (w - s.length) '0') ++ s

structure Args where
  seed : Nat := 1
  n : Nat := 100
  out : String := "out"
  fuel : Nat := 20000
  keepTrap : Nat := 15
  keepKnown : Bool := false

def parseArgs : List String → Args → Except String Args
  | [], a => .ok a
  | "--seed" :: v :: rest, a => match v.toNat? with
    | some k => parseArgs rest { a with seed := k }
    | none => .error s!"bad --seed {v}"
  | "--n" :: v :: rest, a => match v.toNat? with
    | some k => parseArgs rest { a with n := k }
    | none => .error s!"bad --n {v}"
  | "--fuel" :: v :: rest, a => match v.toNat? with
    | some k => parseArgs rest { a with fuel := k }
    | none => .error s!"bad --fuel {v}"
  | "--keep-trap" :: v :: rest, a => match v.toNat? with
    | some k => parseArgs rest { a with keepTrap := k }
    | none => .error s!"bad --keep-trap {v}"
  | "--out" :: v :: rest, a => parseArgs rest { a with out := v }
  | "--keep-known" :: rest, a => parseArgs rest { a with keepKnown := true }
  | x :: _, _ => .error s!"unknown argument {x}"

def gen (a : Args) : IO UInt32 := do
  IO.FS.createDirAll a.out
  let cfg : GenCfg := { fuel := a.fuel, keepTrap := a.keepTrap, avoidKnown := !a.keepKnown }
  let w := max 4 (toString (a.n - 1)).length
  let mut st : Stats := {}
  let mut failed := 0
  for i in [0:a.n] do
    let (res, attempts) := genAt cfg a.seed i
    let some (P, r) := res
      | IO.eprintln s!"program {i}: no valid program in {attempts} attempts"
        failed := failed + 1
        continue
    let tr := traceRun a.fuel P
    let files : Except String (String × String) := do
      if !acceptable cfg P r then throw "not acceptable"
      if tr.obs != r then throw s!"tracer gives {obsText tr.obs}, run gives {obsText r}"
      let some sh := shapeOf P | throw "not of the generated shape"
      return (← progText P sh, ← expectText P tr)
    match files with
    | .error e =>
      IO.eprintln s!"program {i}: {e}"
      failed := failed + 1
    | .ok (src, ex) =>
      let name := pad w i
      IO.FS.writeFile s!"{a.out}/{name}.stv" src
      IO.FS.writeFile s!"{a.out}/{name}.expect" (ex ++ "\n")
      st := st.addProg P (obsText r) attempts
      st := st.addTrace tr.obs r tr.counts
  IO.FS.writeFile s!"{a.out}/summary.txt" (st.render s!"seed {a.seed} n {a.n} fuel {a.fuel}")
  IO.println s!"wrote {a.n - failed} programs to {a.out}"
  return if failed = 0 then 0 else 1

def selftest : IO UInt32 := do
  let mut bad := 0
  for (name, P) in corpus do
    if !checkProg P then
      IO.println s!"checker rejects {name}"
      bad := bad + 1
  for (name, P) in rejected do
    if checkProg P then
      IO.println s!"checker accepts {name}, which the typing rejects"
      bad := bad + 1
  IO.println
    s!"checker: {corpus.length} corpus programs, {rejected.length} rejected ones, {bad} wrong"
  return if bad = 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | "gen" :: rest =>
    match parseArgs rest {} with
    | .ok a => gen a
    | .error e => IO.eprintln e; return 2
  | ["selftest"] => selftest
  | _ =>
    IO.eprintln
      "usage: oracle gen --seed S --n N --out DIR [--fuel F] [--keep-trap PCT] [--keep-known]"
    IO.eprintln "       oracle selftest"
    return 2
