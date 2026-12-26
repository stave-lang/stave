import IrGate.Planted
set_option autoImplicit false

namespace Ir.Gate

open Ir.Face

def turn (seed : Nat) : Nat := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def edges (signed : Bool) (bits : Nat) : List Int :=
  let top : Int := 2 ^ (if signed then bits - 1 else bits) - 1
  [0, 1, 2, 3, 4, 7, 8, 64, top, top - 1] ++ (if signed then [-1, -2, -top - 1] else [])

def pick (l : List Int) (seed : Nat) : Int := l.getD (seed / 65536 % max 1 l.length) 0

def filled (T : Types) : Nat → Ty → Nat → List UInt8
  | 0, t, _ => List.replicate (T.lay t).size 0
  | n + 1, t, seed => match T.key t with
    | .int s w => little (T.lay t).size (pick (edges s w.bits) seed)
    | .bool => [UInt8.ofNat (seed / 65536 % 2)]
    | .array u k => (List.range (min k 64)).flatMap fun i => filled T n u (turn (seed + i))
    | _ => List.replicate (T.lay t).size 0

def sample (T : Types) (g : Given) (t : Ty) (seed : Nat) : Option Given :=
  let base : Word := BitVec.ofNat 64 (heapBase + 65536 * (g.pieces.length + 1))
  match T.key t with
  | .int s w => some (g.add (.int (pick (edges s w.bits) seed)))
  | .bool => some (g.add (.bool (seed / 65536 % 2 == 1)))
  | .char => some (g.add (.int (seed / 65536 % 128)))
  | .float _ => some (g.add (.bits (bytes (T.lay t).size (pick [0, 1, 1065353216, 4607182418800017408, 2143289344] seed).toNat)))
  | .ref _ u | .ptr _ u =>
    match T.key u with
    | .slice e _ =>
      let n := seed / 65536 % 5
      let data := (List.range n).flatMap fun i => filled T 4 e (turn (seed + i))
      if data.length > 60000 then none else some (g.add (.fat base (BitVec.ofNat 64 n)) [⟨base, .heap, data⟩])
    | .str => some (g.add (.fat base 3) [⟨base, .heap, [97, 98, 99]⟩])
    | _ =>
      let data := filled T 4 u seed
      if data.length > 60000 || data.length != (T.lay u).size then none else some (g.add (.addr base) [⟨base, .heap, data⟩])
  | .adt _ _ => match T.shape t with
    | .struct us => if us.all fun u => match T.key u with | .int _ _ | .bool => true | _ => false then
        some (g.add (.agg (us.zipIdx.map fun u => (T.key u.1).val (match T.key u.1 with
          | .int s w => pick (edges s w.bits) (turn (seed + u.2))
          | _ => pick [0, 1] (turn (seed + u.2)))))) else none
    | .enum _ => none
  | _ => none

def samples (T : Types) : List Ty → Nat → Given → Option Given
  | [], _, g => some g
  | t :: ts, seed, g => (sample T g t (turn seed)).bind (samples T ts (turn seed))

def beside (A B : Module) (f : FnId) (g : Given) (steps : Nat) : Seen :=
  let b := runs B f g (2 * steps)
  compared (runs A f g (if b.ended == "no end" then steps else 4 * steps)) b

def probe (A right B : Module) (f : FnId) (n : Nat) : Nat × Option String :=
  match A.head? f with
  | none => (0, none)
  | some h => (List.range n).foldl (fun r k => match r.2 with
      | some _ => r
      | none => match samples A.tab.types h.params (turn (k + 7919 * f)) {} with
        | none => r
        | some g => match beside A B f g 3000 with
          | .same => (r.1 + 1, none)
          | .differs w => match beside right B f g 3000 with
            | .same => (r.1 + 1, none)
            | _ => (r.1 + 1, some w)
          | .unclear _ => r) (0, none)

def change (B N : Module) (f : FnId) : String :=
  let place := fun s => s!"!{s}"
  let xs := bodyFace B place f
  let ys := bodyFace N place f
  match (xs.zip ys).findIdx? (fun p => p.1 != p.2) with
  | some k => s!"line {k}, {xs.getD k ""} is now {ys.getD k ""}"
  | none => "the end"

structure Spoiled where
  planted : List (String × Nat) := []
  unwell : Nat := 0
  through : List (String × Nat) := []
  lines : List String := []
  bad : Nat := 0

def bump (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  if l.any (·.1 == k) then l.map fun p => if p.1 == k then (k, p.2 + 1) else p else l ++ [(k, 1)]

def spoilOne (s : Stage) (A B : Module) (step : Nat) (f : FnId) (r : Spoiled) : Spoiled :=
  match B.body? f with
  | none => r
  | some bs => (Spoil.muts B.tab.types bs).zipIdx.foldl (fun r x =>
      if (x.2 + f) % step != 0 then r else
      let m := x.1
      let N := Spoil.withBody B f m.bs
      let r := { r with planted := bump r.planted m.kind }
      if ((N.fn? f).bind (Fn.flaw N)).isSome then { r with unwell := r.unwell + 1 } else
      match s.check A N f with
      | .error _ => r
      | .ok _ => match wellCheck N with
        | .error _ => { r with unwell := r.unwell + 1 }
        | .ok _ =>
          let (n, seen) := probe A B N f 24
          let line := s!"{m.kind} at b{m.place} of {pathOf B f}, {change B N f}"
          let r := { r with through := bump r.through m.kind }
          match seen with
          | some w => { r with bad := r.bad + 1, lines := r.lines ++ [s!"ACCEPTED {line}: {w}"] }
          | none => { r with lines := r.lines ++ [s!"accepted {line}: the same in {n} runs"] }) r

def total (l : List (String × Nat)) : Nat := l.foldl (fun n p => n + p.2) 0

end Ir.Gate
