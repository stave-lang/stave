import A64Run.Plan
import A64Run.Why
import A64Stave.Loose
import A64Stave.Print

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

open A64 (Width)
open A64Run

namespace A64Stave.PrintMain

structure Item where
  src : Print.Src
  total : Bool
  notes : List String
  loose : List Bool

def hexNat? (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.foldl (fun n c => n.bind fun n =>
    if c.isDigit then some (n * 16 + (c.toNat - 48))
    else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + (c.toNat - 87)) else none) (some 0)

def width? : String → Option Width
  | "w" => some .w
  | "x" => some .x
  | "d" => some .x
  | _ => none

def placesOf (l : List String) : List Nat :=
  if l.contains "d" then
    (l.foldl (fun (o, x, d) a => if a == "d" then (o ++ [d], x, d + 1) else (o ++ [x], x + 1, d)) (([] : List Nat), 0, 64)).1
  else []

def slot? (s : String) : Option A64Run.Slot :=
  if let some d := dataSlot? s then some d
  else if s.startsWith "@" then ((s.drop 1).toString.toNat?).map .call
  else ((hexNat? s).filter (· < 2 ^ 32)).map fun n => .word (BitVec.ofNat 32 n)

def cyclic (ps : List Prog) : Bool := Id.run do
  let next := ps.map fun p => (Plan.jumps p).map (·.1)
  let mut left := List.range ps.length
  for _ in ps do
    left := left.filter fun h => (next.getD h []).any left.contains
  return !left.isEmpty

def wideRet (B : List (Nat × Nat)) : Prog → Bool
  | .ret e => (span .x B e).2 ≥ 2 ^ 32
  | .bind w (.val e) k => wideRet (B ++ [span w B e]) k
  | .bind w (.sel _ a b) k => wideRet (B ++ [(min (span w B a).1 (span w B b).1, max (span w B a).2 (span w B b).2)]) k
  | .ite _ a b => wideRet B a || wideRet B b
  | .jump _ _ => false
  | .callT w _ _ k => wideRet (B ++ [(0, full w)]) k
  | .callP w _ _ k => wideRet (B ++ [(0, full w)]) k
  | .load w _ k => wideRet (B ++ [(0, full w)]) k
  | .store _ _ _ _ k => wideRet B k
  | .loadN _ _ k => wideRet (B ++ [(0, full .w)]) k
  | .storeN _ _ _ _ k => wideRet B k

def cuts (code : List A64Run.Slot) (args : List Width) (cs : List Callee) (locs : List Nat) (data : List (BitVec 64)) : Bool :=
  match Plan.plan code args .x cs (locs := locs) (data := data) with
  | .ok l => (l.bodies.zip (l.u.heads.map (·.params))).any fun (p, ws) => wideRet (ws.map fun w => (0, full w)) p
  | .error _ => false

def readFn (done : List Item) (bad : List (String × String)) : List String → Except String Item
  | name :: ret :: argc :: rest => do
    let text ← Print.staveName name
    if let some d := done.find? fun d => (Print.staveName d.src.name).toOption == some text then
      .error s!"name {text} is already the name of {d.src.name}"
    let some n := argc.toNat? | .error "bad request"
    let some args := (rest.take n).mapM width? | .error "bad argument type"
    let locs := placesOf (rest.take n)
    let fret := ret == "d"
    let some ret := width? ret | .error "bad result type"
    if (locs.any fun k => k = 8 ∨ k = 72) ∨ (locs = [] ∧ args.length > 8) then .error "arguments on the stack"
    let rest := rest.drop n
    let some cc := (rest.headD "").toNat? | .error "bad request"
    let callees := (rest.drop 1).take cc
    let raw := rest.drop (1 + cc)
    let ds ← callees.mapM fun g => match done.find? (·.src.name == g) with
      | some d => .ok d
      | none => .error (match bad.find? (·.1 == g) with
        | some (_, w) => s!"callee {g} is refused: {w}"
        | none => s!"callee {g} is refused")
    let some code := (raw.filter fun s => !isDatum s && !isEdge s).mapM slot? | .error (oddsText raw)
    let cs := ds.map fun d => ⟨d.src.u.sig, d.total⟩
    match Plan.plan code args ret cs (locs := locs) (fret := fret) (data := dataOf raw) with
    | .error e => .error e.text
    | .ok l =>
      let notes := (if ret == .w && cuts code args cs locs (dataOf raw) then ["result cut to 32 bits"] else []) ++
        (if l.bodies.any indexed then [s!"its local arrays share {l.u.size} bytes in the model and in the text: an index past the end of one that stays inside them is not refused, see --safety"] else [])
      return ⟨⟨name, callees, l.u, l.bodies, ds.map (·.loose)⟩, l.total && !cyclic l.bodies, notes, []⟩
  | _ => .error "bad request"

end A64Stave.PrintMain

open A64Stave.PrintMain in
def main (argv : List String) : IO UInt32 := do
  let keep := argv.contains "--keep-going"
  let abi : A64Stave.Print.Abi := if argv.contains "--extern-c" then .c else .stave
  let input ← (← IO.getStdin).readToEnd
  let err ← IO.getStderr
  let mut done : List Item := []
  let mut good : List A64Stave.Print.Src := []
  let mut bad := 0
  let mut whys : List (String × String) := []
  for l in input.splitOn "\n" do
    match (l.splitOn " ").filter (· ≠ "") with
    | "fn" :: rest =>
      let name := rest.headD "?"
      match (do let i ← readFn done whys rest; let t ← A64Stave.Print.functionWith i.src abi; return { i with loose := t.2 }) with
      | .ok i =>
        done := i :: done
        good := i.src :: good
        err.putStrLn s!"{name} printed heads {i.src.ps.length} calls {i.src.callees.length} frame {i.src.u.size} total {i.total} exact {i.src.u.sig.exact}"
        for t in i.notes do err.putStrLn s!"{name} note: {t}"
        let symbol := (A64Stave.Print.staveName name).toOption.getD name
        if symbol != name then err.putStrLn s!"{name} note: named {symbol}"
      | .error e =>
        bad := bad + 1
        whys := (name, e) :: whys
        err.putStrLn s!"{name} refused: {e}"
    | [] => pure ()
    | w :: _ =>
      bad := bad + 1
      err.putStrLn s!"{w} refused: unknown request"
  if bad != 0 && !keep then return 1
  match A64Stave.Print.package good.reverse abi with
  | .ok t => IO.print t; return if bad == 0 then 0 else 1
  | .error e => err.putStrLn s!"refused: {e}"; return 1
