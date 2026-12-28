import Leaf.Lower

set_option autoImplicit false

namespace Leaf.Lower

open A64Leaf (isScalarTy)

def lowLocs (C : Cfg) (lh : A64Leaf.LocHint) : List A64Leaf.LocHint :=
  match lh.place with
  | .slotSp off n => (List.range ((n + 7) / 8)).map fun i =>
      { lh with val := C.name lh.val i, place := .slotSp (off + 8 * (i : Nat)) (min 8 (n - 8 * i)) }
  | .slotFp off n => (List.range ((n + 7) / 8)).map fun i =>
      { lh with val := C.name lh.val i, place := .slotFp (off + 8 * (i : Nat)) (min 8 (n - 8 * i)) }
  | .regX _ | .slotAddr _ => [{ lh with val := C.name lh.val 0 }]
  | _ => []

def lowHint (C : Cfg) (hint : A64Leaf.FnHint) : A64Leaf.FnHint := { hint with locs := hint.locs ++ hint.locs.flatMap (lowLocs C) }

def nextOf (blocks : Array Ir.Block) (b : Ir.Bid) : List Ir.Bid := ((blocks[b]?.map fun b => Leaf.Agg.targetsOf b.term).getD [])

structure Tour where
  mark : Array Nat
  ways : Array Nat
  heads : List Ir.Bid

def tour (blocks : Array Ir.Block) : Nat → List (Ir.Bid × List Ir.Bid) → Tour → Tour
  | 0, _, s => s
  | _, [], s => s
  | n + 1, (b, []) :: st, s =>
    let w := ((nextOf blocks b).map fun t => if s.mark[t]? == some 2 then s.ways[t]?.getD 1 else 1).sum
    tour blocks n st { s with mark := s.mark.setIfInBounds b 2, ways := s.ways.setIfInBounds b (min 1000000 (max 1 w)) }
  | n + 1, (b, t :: ts) :: st, s =>
    match s.mark[t]? with
    | some 0 => tour blocks n ((t, nextOf blocks t) :: (b, ts) :: st) { s with mark := s.mark.setIfInBounds t 1 }
    | some 1 => tour blocks n ((b, ts) :: st) { s with heads := t :: s.heads }
    | _ => tour blocks n ((b, ts) :: st) s

def tourOf (blocks : Array Ir.Block) : Tour :=
  tour blocks (blocks.toList.foldl (fun n b => n + (Leaf.Agg.targetsOf b.term).length + 1) 1) [(0, nextOf blocks 0)]
    ⟨(Array.replicate blocks.size 0).setIfInBounds 0 1, Array.replicate blocks.size 1, []⟩

def roundLimit : Nat := 128

def roundHints (blocks : Array Ir.Block) (hint : A64Leaf.FnHint) : List A64Leaf.FnHint :=
  let s := tourOf blocks
  if s.ways.any (roundLimit < ·) then []
  else
    [{ hint with
      facts := true
      blocks := hint.blocks.filter fun h => match h with
        | .atPc b _ => b == 0 || s.heads.contains b
        | .bypassed _ => false }]

def isStray (tenv : A64Leaf.TrapEnv) (a : BitVec 64) : Bool := tenv.siteAt a == some (.divByZero, none)

def noStray (tenv : A64Leaf.TrapEnv) (c : A64Leaf.Code) : Bool :=
  (List.range c.bytes.size).all fun i => !isStray tenv (c.base + BitVec.ofNat 64 i)

def regsOf (T : Ir.Types) (t : Ir.Ty) : Nat := if isScalarTy T t then 1 else wordsOf T t

def allRegs (T : Ir.Types) (n : Nat) (h : Ir.Head) : Bool := decide ((h.params.map (regsOf T)).sum ≤ n)

def solidArgs (T : Ir.Types) (r : Array Nat) (h : Ir.Head) : Bool := h.params.all (fits T r)

def ranksOf (T : Ir.Types) : Option (Array Nat) :=
  let r := Ir.Wf.ranks T
  if (Ir.Wf.typesBad T r).isNone then some r else none

def firstBad (T : Ir.Types) (C : Cfg) : Dict → List Ir.Inst → Except Ir.Inst Dict
  | D, [] => .ok D
  | D, i :: is =>
    match lowerInst T C D i with
    | none => .error i
    | some (_, D') => firstBad T C D' is

def blame (M : Ir.Module) (r : Array Nat) (f : Ir.FnId) (o : Bool × Bool) : String :=
  let T := M.tab.types
  match M.fn? f with
  | none => "no function"
  | some g =>
    let bs := ((g.body.getD #[]).toList)
    match cfgOf T r g.head 0 bs o with
    | none => "a type of a parameter, of the result or of a block parameter does not split into words"
    | some C =>
      ((bs.zipIdx).findSome? fun (b, k) =>
        match firstBad T C (dictOf T C b.params) b.insts.toList with
        | .error i => some s!"block {k}, value {i.res.getD 0}, {repr i.op}: does not split into words"
        | .ok D => if (lowerEnd T C D b.term).isNone then some s!"block {k}, its end: does not split into words" else none).getD
          "names of the words are not fresh"

end Leaf.Lower
