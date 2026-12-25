import Ir
import IrKit.Dom
set_option autoImplicit false

namespace Ir.Wf

abbrev Say := Except String Unit

def need (b : Bool) (what : String) : Say := if b then .ok () else .error what

def inner (T : Types) (t : Ty) : List Ty :=
  match T.key t with
  | .array u _ => [u]
  | .tuple us => us
  | .adt _ _ => match T.shape t with | .struct us => us | .enum vs => vs.flatten
  | _ => []

def bare (T : Types) (t : Ty) : Bool := match T.key t with | .str | .slice _ _ => true | _ => false

def laid (T : Types) (t : Ty) : Bool :=
  let l := T.lay t
  match T.key t with
  | .mask w k => l.size == k * (w / 8)
  | .tuple us => (l.offs.headD []).length == us.length
  | .adt _ _ => match T.shape t with
    | .struct us => (l.offs.headD []).length == us.length
    | .enum vs => decide (vs.length < 2 ^ 32) && all2 (fun os us => List.length os == List.length us) l.offs vs
  | _ => true

def disjoint : List Span → Bool
  | [] => true
  | s :: ss => ss.all (fun q => decide (s.hi ≤ q.lo) || decide (q.hi ≤ s.lo)) && disjoint ss

def apart (T : Types) (size : Nat) (os : List Nat) (us : List Ty) : Bool :=
  let ps := os.zip us
  ps.all (fun p => decide (p.1 + (T.lay p.2).size ≤ size) && decide (p.1 % (T.lay p.2).align = 0)) &&
    disjoint ((ps.map fun p => (⟨p.1, p.1 + (T.lay p.2).size⟩ : Span)).filter fun s => decide (s.lo < s.hi))

def power (n : Nat) : Bool := n != 0 && Nat.land n (n - 1) == 0

def even (T : Types) (t : Ty) : Bool :=
  let l := T.lay t
  power l.align && l.size % l.align == 0 &&
  match T.key t with
  | .int _ w => l.size == w.bits / 8
  | .bool => l.size == 1
  | .char => l.size == 4
  | .float w => l.size == w.bytes
  | .ref _ u | .ptr _ u => l.size == if T.wide u then 16 else 8
  | .fn _ _ _ => l.size == 16
  | .vec u n => l.size == n * (T.lay u).size
  | .array u n => l.size == n * (T.lay u).size
  | .tuple us => apart T l.size (l.offs.headD []) us
  | .adt _ _ => match T.shape t with
    | .struct us => apart T l.size (l.offs.headD []) us
    | .enum vs => decide (4 ≤ l.size) && (l.offs.zip vs).all fun p => p.1.all (4 ≤ ·) && apart T l.size p.1 p.2
  | _ => true

def rankAt (r : Array Nat) (t : Ty) : Nat := r.getD t 0

def solid (r : Array Nat) (t : Ty) : Bool := rankAt r t != 0

def typeOk (T : Types) (r : Array Nat) (t : Ty) : Say := do
  need (!solid r t || !bare T t && (inner T t).all fun u => solid r u && decide (rankAt r u < rankAt r t)) "a type with a wrong rank"
  need (laid T t) "a layout that does not fit the type"
  need (!solid r t || even T t) "a layout whose size, alignment or fields can not be"
  need (decide (rankAt r t ≤ T.keys.size)) "a type nested too deeply"

def rankNew (T : Types) (r : Array Nat) (t : Ty) : Nat :=
  if bare T t then 0
  else (inner T t).foldl (fun n u => if n = 0 || rankAt r u = 0 then 0 else max n (rankAt r u + 1)) 1

def rankRound (T : Types) (ts : List Ty) (r : Array Nat) : Array Nat × Bool :=
  ts.foldl (fun s t =>
    let n := rankNew T s.1 t
    if n = rankAt s.1 t then s else (s.1.setIfInBounds t n, true)) (r, false)

def rankLoop (T : Types) : Nat → List Ty → List Ty → Array Nat → Array Nat
  | 0, _, _, r => r
  | n + 1, ts, us, r => match rankRound T ts r with
    | (r, true) => rankLoop T n us ts r
    | (r, false) => r

def ranks (T : Types) : Array Nat :=
  let ts := List.range T.keys.size
  rankLoop T (T.keys.size + 2) ts ts.reverse (.replicate T.keys.size 0)

def firstBad {α : Type} (f : α → Say) : List α → Option (α × String)
  | [] => none
  | a :: as => match f a with
    | .ok _ => firstBad f as
    | .error e => some (a, e)

def typesBad (T : Types) (r : Array Nat) : Option (Ty × String) :=
  if r.size = T.keys.size then firstBad (typeOk T r) (List.range T.keys.size) else some (0, "ranks of another table")

structure Names where
  tys : Array (Option Ty)
  home : Array Nat
  place : Array Nat

namespace Names

def ty (N : Names) (v : Vid) : Option Ty := N.tys.getD v none
def at_ (N : Names) (v : Vid) : Nat := N.home.getD v 0
def pos (N : Names) (v : Vid) : Nat := N.place.getD v 0

def put (N : Names) (b p : Nat) (v : Vid) (t : Option Ty) : Names :=
  ⟨N.tys.setIfInBounds v t, N.home.setIfInBounds v b, N.place.setIfInBounds v p⟩

def putAll (N : Names) (b : Nat) : Nat → List (Vid × Ty) → Names
  | _, [] => N
  | p, (v, t) :: r => (N.put b p v (some t)).putAll b (p + 1) r

def putInsts (N : Names) (b : Nat) : Nat → List Inst → Names
  | _, [] => N
  | p, i :: r => match i.res with
    | some v => (N.put b p v i.ty).putInsts b (p + 1) r
    | none => N.putInsts b (p + 1) r

def putBlocks (N : Names) : Nat → List Block → Names
  | _, [] => N
  | b, k :: r => ((N.putAll b 0 k.params).putInsts b k.params.length k.insts.toList).putBlocks (b + 1) r

def top (bs : List Block) : Nat :=
  bs.foldl (fun n k => k.insts.foldl (fun n i => max n (i.res.elim 0 (· + 1))) (k.params.foldl (fun n p => max n (p.1 + 1)) n)) 0

def make (bs : Array Block) : Names :=
  let n := top bs.toList
  putBlocks ⟨.replicate n none, .replicate n 0, .replicate n 0⟩ 0 bs.toList

def is (N : Names) (b p : Nat) (v : Vid) (t : Option Ty) : Bool :=
  t.isSome && N.ty v == t && N.at_ v == b && N.pos v == p

def params (N : Names) (b : Nat) : Nat → List (Vid × Ty) → Bool
  | _, [] => true
  | p, (v, t) :: r => N.is b p v (some t) && N.params b (p + 1) r

def insts (N : Names) (b : Nat) : Nat → List Inst → Bool
  | _, [] => true
  | p, i :: r => (match i.res with | some v => N.is b p v i.ty | none => true) && N.insts b (p + 1) r

def block (N : Names) (b : Nat) (k : Block) : Bool :=
  N.params b 0 k.params && N.insts b k.params.length k.insts.toList

def sees (N : Names) (D : Dom) (b n : Nat) (v : Vid) : Bool :=
  (N.ty v).isSome && if N.at_ v == b then decide (N.pos v < n) else D.le (N.at_ v) b

end Names
end Ir.Wf
