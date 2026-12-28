import PtxLeaf
import IrText
import Ptx.Parse

set_option autoImplicit false

namespace PtxLeafMain

open PtxLeaf

def blockNo (l : String) : Option Nat :=
  if l.startsWith "b" then (((l.splitOn "(").headD "").drop 1).toNat? else none

def relabel (map : List (Nat × Nat)) : Bool → List Char → List Char
  | _, [] => []
  | word, c :: cs =>
    let ds := cs.takeWhile Char.isDigit
    let here := c = 'b' && !word && !ds.isEmpty && (cs.drop ds.length).head? = some '('
    match (if here then (String.ofList ds).toNat?.bind fun n => map.lookup n else none) with
    | some k => 'b' :: (toString k).toList ++ relabel map true (cs.drop ds.length)
    | none => c :: relabel map (c.isAlphanum || c = '.' || c = '_') cs
termination_by _ cs => cs.length

def numbered (t : String) : String :=
  let shut := fun (ls : List String) =>
    let map := (ls.filterMap blockNo).zipIdx
    ls.map fun l => String.ofList (relabel map false l.toList)
  let r := (t.splitOn "\n").foldl (init := (([] : List String), ([] : List String))) fun (out, fn) l =>
    if l = "}" then ("}" :: (shut fn.reverse).reverse ++ out, [])
    else if fn.isEmpty && !l.startsWith "b" then (l :: out, []) else (out, l :: fn)
  "\n".intercalate (r.1.reverse ++ shut r.2.reverse)

def readIr (t : String) : Except Ir.Why (List Ir.Module) :=
  match Ir.Read.texts [t.toUTF8] with
  | .ok ms => .ok ms
  | .error w => match Ir.Read.texts [(numbered t).toUTF8] with
    | .ok ms => .ok ms
    | .error _ => .error w

def said : Ir.Why → String
  | .text n m => s!"line {n}: {m}"
  | .unsupported m => s!"unsupported: {m}"
  | w => reprStr w

def hex (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def mangled (s : String) : String :=
  String.join (s.toUTF8.toList.map fun b =>
    let c := Char.ofNat b.toNat
    if c.isAlphanum || c == '_' then c.toString else s!"${hex (b.toNat / 16)}{hex (b.toNat % 16)}")

def pick (P : Ptx.Module) (M : Ir.Module) (f : Nat) : Option Ptx.Func := do
  let h ← M.head? f
  P.func? (h.symbol.getD (mangled h.path))

def short (s : String) : String := " ".intercalate ((s.split Char.isWhitespace).toList.map toString |>.filter (· ≠ ""))

def trapName : String := mangled "runtime.panic.trap"

def judge (M : Ir.Module) (f : Nat) (fn : Ptx.Func) : Option String :=
  if (if fn.head.kind = .func then checkFunc M f fn trapName else check M f fn) then none
  else match M.body? f with
    | none => some "no body"
    | some bs => match (if fn.head.kind = .func then some (Infer.guessFunc M f bs fn) else Infer.guess M bs fn) with
      | none => some "no error record parameters"
      | some g => some (((mkCx M bs fn g).reason g trapName).getD "form of the function")

def pair (all : Bool) (ir ptx : String) : IO (Nat × Nat) := do
  let a ← IO.FS.readFile ir
  let b ← IO.FS.readFile ptx
  match readIr a, Ptx.read b with
  | .error w, _ => IO.println s!"unread {ir}: {said w}"; return (0, 1)
  | _, .error w => IO.println s!"unread {ptx}: {w}"; return (0, 1)
  | .ok ms, .ok P =>
    let mut yes := 0
    let mut no := 0
    for M in ms do
      for w in wrongData M P do
        IO.println s!"refused data: {ptx}: {w}"; no := no + 1
      for f in List.range M.fns.size do
        let name := ((M.head? f).map (·.path)).getD "?"
        if (M.body? f).isSome then
          match pick P M f with
          | none => if all then IO.println s!"absent {name}: {ptx}"; no := no + 1
          | some fn => match judge M f fn with
            | none => IO.println s!"accepted {name}: {ptx}"; yes := yes + 1
            | some w => IO.println s!"refused {name}: {ptx}: {short w}"; no := no + 1
    return (yes, no)

def pairs (all : Bool) : List String → Nat → Nat → IO (Nat × Nat)
  | ir :: ptx :: rest, y, n => do
    let (a, b) ← pair all ir ptx
    pairs all rest (y + a) (n + b)
  | _, y, n => return (y, n)

end PtxLeafMain

def main (args : List String) : IO UInt32 := do
  let all := !args.contains "--present"
  let files := args.filter (· ≠ "--present")
  if files.isEmpty || files.length % 2 = 1 then
    IO.eprintln "usage: ptxleaf [--present] IR PTX [IR PTX]..."
    return 2
  let (y, n) ← PtxLeafMain.pairs all files 0 0
  IO.println s!"{y} accepted, {n} refused"
  return if n = 0 && y > 0 then 0 else 1
