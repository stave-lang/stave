import A64Run.Emit

set_option autoImplicit false

open A64 A64Run A64Run.Plan A64Run.Emit

def parseHex (s : String) : Nat :=
  s.foldl (fun n c =>
    n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def parseW : String → Option Width
  | "w" => some .w
  | "x" => some .x
  | "d" => some .x
  | _ => none

def placesOf (l : List String) : List Nat := Id.run do
  let mut x := 0
  let mut d := 64
  let mut out : List Nat := []
  for a in l do
    if a == "d" then
      out := out ++ [d]
      d := d + 1
    else
      out := out ++ [x]
      x := x + 1
  return if l.contains "d" then out else []

def parseSlot (s : String) : Slot :=
  if let some d := dataSlot? s then d
  else if s.startsWith "@" then .call ((s.drop 1).toString.toNat!) else .word (BitVec.ofNat 32 (parseHex s))

partial def readAll (h : IO.FS.Stream) (acc : Array String) : IO (Array String) := do
  let l ← h.getLine
  if l.isEmpty then return acc
  readAll h (acc.push l.trimAscii.toString)

def main (argv : List String) : IO UInt32 := do
  let out := argv.headD "."
  let lines ← readAll (← IO.getStdin) #[]
  let mut done : List (String × Done × String) := []
  let mut bad : List (String × String) := []
  for l in lines do
    let parts := (l.splitOn " ").filter (· ≠ "")
    match parts with
    | "fn" :: name :: ret :: argc :: rest =>
      let args := (rest.take argc.toNat!).filterMap parseW
      let locs := placesOf (rest.take argc.toNat!)
      let rest := rest.drop argc.toNat!
      let cc := (rest.headD "0").toNat!
      let callees := (rest.drop 1).take cc
      let raw := rest.drop (1 + cc)
      let slots := (raw.filter (!isMeta ·)).map parseSlot
      let odd := raw.filter (·.startsWith "!")
      let ds := callees.filterMap fun c => (done.find? fun p => p.1 == c).map (·.2.1)
      if !odd.isEmpty then
        bad := (name, oddsText odd) :: bad
        IO.println s!"{name} refused: {oddsText odd}"
      else if ds.length != cc then
        let why := "; ".intercalate ((bad.filter fun p => callees.contains p.1).map fun (g, w) => s!"callee {g} is refused: {w}")
        bad := (name, why) :: bad
        IO.println s!"{name} refused: {why}"
      else if (locs.any fun k => k = 8 ∨ k = 72) ∨ (locs = [] ∧ args.length > 8) then
        bad := (name, "arguments on the stack") :: bad
        IO.println s!"{name} refused: arguments on the stack"
      else
        match plan slots args ((parseW ret).getD .x) (ds.map fun d => ⟨d.lifted.u.sig, d.total⟩) (locs := locs) (fret := ret == "d") (data := dataOf raw) (blobs := blobsOf raw) (rmap := rmapOf raw) with
        | .error e =>
          bad := (name, e.text) :: bad
          IO.println s!"{name} refused: {e.text}"
        | .ok l =>
          let d : Done := ⟨name, l, isTotal l⟩
          done := (name, d, emitFn ds name l) :: done
          IO.println s!"{name} lifted {l.bodies.length} blocks, {if d.total then "total" else "partial"}, exact {l.u.sig.exact}"
    | ["write", file, names] =>
      let want := names.splitOn ","
      let parts := done.reverse.filter fun p => want.contains p.1
      if parts.length == want.length then
        IO.FS.writeFile (out ++ "/" ++ file) ("import A64Run\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\n\nopen A64 A64Run\n\n" ++ String.join (parts.map (·.2.2)))
    | _ => pure ()
  return 0
