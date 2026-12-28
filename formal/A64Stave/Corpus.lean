import A64Stave.FloatFind
import A64Stave.Loose
import A64Stave.Print
import A64Run.Emit
import IrCode.Write

open A64Run A64Run.Plan A64Run.Emit
open Ir (Module FnId)
open A64Stave (Cert)

namespace A64Stave.Corpus

structure Item where
  d : Done
  callees : List String
  code : Nat

def hexNat (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def placesOf (l : List String) : List Nat :=
  if l.contains "d" then
    (l.foldl (fun (o, x, d) a => if a == "d" then (o ++ [d], x, d + 1) else (o ++ [x], x + 1, d)) (([] : List Nat), 0, 64)).1
  else []

def widthIn (s : String) : A64.Width := if s == "w" then .w else .x

def slotOf (s : String) : A64Run.Slot :=
  if let some d := A64Run.dataSlot? s then d
  else if s.startsWith "@" then .call ((s.drop 1).toString.toNat!) else .word (BitVec.ofNat 32 (hexNat s))

def liftAll (lines : List String) : List (String × Except String Item) := Id.run do
  let mut done : List (String × Except String Item) := []
  for l in lines do
    match (l.splitOn " ").filter (· ≠ "") with
    | "fn" :: name :: ret :: argc :: rest =>
      let args := (rest.take argc.toNat!).map widthIn
      let locs := placesOf (rest.take argc.toNat!)
      let rest := rest.drop argc.toNat!
      let cc := (rest.headD "0").toNat!
      let callees := (rest.drop 1).take cc
      let data := dataOf (rest.drop (1 + cc))
      let raw := (rest.drop (1 + cc)).filter (!isDatum ·)
      let ds := callees.filterMap fun c => (done.find? fun p => p.1 == c).bind fun p => p.2.toOption.map (·.d)
      if raw.any (·.startsWith "!") || ds.length != cc then done := (name, .error "callee") :: done
      else match plan (raw.map slotOf) args (widthIn ret) (ds.map fun d => ⟨d.lifted.u.sig, d.total⟩) (locs := locs) (fret := ret == "d") (data := data) with
        | .error _ => done := (name, .error "lifter") :: done
        | .ok l => done := (name, .ok ⟨⟨name, l, isTotal l⟩, callees, raw.length⟩) :: done
    | _ => continue
  return done.reverse

def irName (n : String) : String := (Print.staveName n).toOption.getD n

def idOf (M : Module) (n : String) : Option FnId := (Ir.Extract.find M n).toOption

def hasIte : Prog → Bool
  | .ite _ _ _ => true
  | .bind _ _ k => hasIte k
  | .callT _ _ _ k => hasIte k
  | .callP _ _ _ k => hasIte k
  | .load _ _ k => hasIte k
  | .store _ _ _ _ k => hasIte k
  | _ => false

def kind (ps : List Prog) : String :=
  let ss := (ps.map fun p => (A64Run.jumps p).map (·.1)).toArray
  if (List.range ss.size).any fun h => (reachOf ss h).getD h false then "loop"
  else if ps.length > 1 || ps.any hasIte then "branch" else "straight"

abbrev Loosed := List (String × List Bool)

def isF (fs : Loosed) (i : Item) : Bool :=
  needsF i.d.lifted.u i.d.lifted.bodies || i.callees.any fun c => fs.any (·.1 == c)

def verdict (M : Module) (pre : String) (i : Item) (fs : Loosed := []) : Except Why Loosed := do
  let u := i.d.lifted.u
  let ps := i.d.lifted.bodies
  let some f := idOf M (pre ++ irName i.d.name) | throw .absent
  let gs ← i.callees.zipIdx.mapM fun (c, k) => match idOf M (pre ++ irName c) with
    | some g => .ok g
    | none => .error (Why.call k)
  if isF fs i then
    let (_, k) ← findF M f u ps gs (i.callees.map fun c => ((fs.find? (·.1 == c)).map (·.2)).getD [])
    return (i.d.name, k.loose) :: fs
  run M f u ps (← Cert.find false M f u ps gs)
  return fs

def early (i : Item) : Option String :=
  let u := i.d.lifted.u
  if u.sig.args.length > 8 then some s!"{u.sig.args.length} arguments, the lifter proves at most 8"
  else if !i.d.total && (u.heads.drop 1).any (·.params.isEmpty) then some "a loop head without variables, the lifter does not prove it"
  else if !u.check i.d.lifted.bodies then some "the check of the lifter fails"
  else none

def checkAll (pre irFile : String) (l : List (String × Except String Item)) : IO UInt32 := do
  match Ir.Read.numbered [← IO.FS.readBinFile irFile] with
  | .ok [(_, M)] =>
    let mut good := 0
    let mut bad := 0
    let mut out : List String := []
    let mut fs : Loosed := []
    for (n, r) in l do
      match r with
      | .error w => IO.println s!"{n} not lifted: {w}"
      | .ok i =>
        let shape := s!"{kind i.d.lifted.bodies} code {i.code} heads {i.d.lifted.u.heads.length} calls {i.callees.length}"
        let shape := if i.d.lifted.u.size == 0 then shape else
          s!"{shape} frame {i.d.lifted.u.size} {(Loose.of i.d.lifted.u i.d.lifted.bodies).text}"
        match verdict M pre i fs with
        | .ok q =>
          fs := q
          match i.callees.find? out.contains with
          | none => good := good + 1; IO.println s!"{n} {shape} ok"
          | some g => bad := bad + 1; out := n :: out; IO.println s!"{n} {shape} refused callee {g}"
        | .error w => bad := bad + 1; out := n :: out; IO.println s!"{n} {shape} refused {w.text (i.d.lifted.u.heads.map (·.pc))}"
    IO.println s!"accepted {good} refused {bad}"
    return if bad == 0 then 0 else 1
  | .ok _ => IO.eprintln "one module expected"; return 2
  | .error _ => IO.eprintln "the IR text was not read"; return 2

end A64Stave.Corpus

