import Ir.Syntax
set_option autoImplicit false

namespace Ir

inductive Val
  | int (z : Int) | bool (b : Bool) | addr (a : Word) | fat (a n : Word) | code (f env : Word)
  | bits (bs : List UInt8) | agg (vs : List Val) | enm (tag : Nat) (vs : List Val)
deriving Repr

structure IT where
  signed : Bool
  bits : Nat
deriving DecidableEq, Repr

def IntW.bits : IntW → Nat | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64 | .size => 64
def FltW.bytes : FltW → Nat | .f16 => 2 | .bf16 => 2 | .f32 => 4 | .f64 => 8

def Key.it : Key → IT
  | .int s w => ⟨s, w.bits⟩
  | .bool => ⟨false, 1⟩
  | .char => ⟨false, 32⟩
  | _ => ⟨false, 64⟩

def Key.isInt : Key → Bool | .int _ _ | .bool | .char => true | _ => false
def Key.isPtr : Key → Bool | .ref _ _ | .ptr _ _ => true | _ => false
def Key.opaque : Key → Bool | .float _ | .vec _ _ | .mask _ _ => true | _ => false

def IT.lo (t : IT) : Int := if t.signed then -(2 ^ (t.bits - 1)) else 0
def IT.hi (t : IT) : Int := if t.signed then 2 ^ (t.bits - 1) - 1 else 2 ^ t.bits - 1
def IT.fits (t : IT) (z : Int) : Bool := decide (t.lo ≤ z) && decide (z ≤ t.hi)
def IT.rep (t : IT) (z : Int) : Nat := (z % (2 ^ t.bits : Nat)).toNat
def IT.wrap (t : IT) (z : Int) : Int :=
  if t.signed ∧ 2 ^ (t.bits - 1) ≤ t.rep z then t.rep z - (2 ^ t.bits : Nat) else t.rep z
def IT.clamp (t : IT) (z : Int) : Int := max t.lo (min t.hi z)

def Val.toInt : Val → Int
  | .int z => z
  | .bool b => if b then 1 else 0
  | .addr a => a.toNat
  | .fat a _ => a.toNat
  | .code f _ => f.toNat
  | .enm t _ => t
  | _ => 0

def Val.word (v : Val) : Word := match v with
  | .addr a => a
  | .fat a _ => a
  | .code f _ => f
  | v => BitVec.ofInt 64 v.toInt

def Val.isTrue : Val → Bool | .bool b => b | v => v.toInt != 0

def Key.val (k : Key) (z : Int) : Val :=
  match k with
  | .bool => .bool (z != 0)
  | .ref _ _ | .ptr _ _ => .addr (BitVec.ofInt 64 z)
  | .fn _ _ _ => .code (BitVec.ofInt 64 z) 0
  | _ => .int z

def nat (bs : List UInt8) : Nat := bs.foldr (fun b n => b.toNat + 256 * n) 0
def bytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, z => UInt8.ofNat z :: bytes n (z / 256)

abbrev Raw := Nat → UInt8

def Raw.at (r : Raw) (o n : Nat) : List UInt8 := (List.range n).map fun i => r (o + i)
def Raw.nat (r : Raw) (o n : Nat) : Nat := Ir.nat (r.at o n)
def Raw.word (r : Raw) (o : Nat) : Word := BitVec.ofNat 64 (r.nat o 8)

def Types.wide (T : Types) (t : Ty) : Bool := match T.key t with | .slice _ _ | .str => true | _ => false

def maskLanes (w : Nat) (bs : List UInt8) (n : Nat) : List UInt8 :=
  (List.range n).flatMap fun i =>
    List.replicate w (if ((bs.drop (i * w)).take w).any (· != 0) then 0xff else 0)

def Types.decode (T : Types) : Nat → Ty → Raw → Nat → Val
  | 0, _, _, _ => .int 0
  | n + 1, t, r, o =>
    match T.key t with
    | .int s w => .int ((IT.mk s w.bits).wrap (r.nat o (w.bits / 8)))
    | .bool => .bool (r o != 0)
    | .char => .int (r.nat o 4)
    | .ref _ u | .ptr _ u => if T.wide u then .fat (r.word o) (r.word (o + 8)) else .addr (r.word o)
    | .fn _ _ _ => .code (r.word o) (r.word (o + 8))
    | .float w => .bits (r.at o w.bytes)
    | .vec _ _ => .bits (r.at o (T.lay t).size)
    | .mask w k => .bits (maskLanes (w / 8) (r.at o (T.lay t).size) k)
    | .array u k => .agg ((List.range k).map fun i => T.decode n u r (o + i * (T.lay u).size))
    | .tuple us => .agg ((us.zip ((T.lay t).offs.headD [])).map fun p => T.decode n p.1 r (o + p.2))
    | .adt _ _ => match T.shape t with
      | .struct us => .agg ((us.zip ((T.lay t).offs.headD [])).map fun p => T.decode n p.1 r (o + p.2))
      | .enum vs =>
        let k := r.nat o 4
        .enm k (((vs.getD k []).zip ((T.lay t).offs.getD k [])).map fun p => T.decode n p.1 r (o + p.2))
    | .str | .slice _ _ => .int 0

abbrev Cells := List (Option UInt8)

def cells (bs : List UInt8) : Cells := bs.map some
def fit (n : Nat) (c : Cells) : Cells := (c ++ List.replicate (n - c.length) none).take n

def fields (enc : Ty → Val → Cells) : Nat → List ((Ty × Nat) × Val) → Cells
  | _, [] => []
  | cur, ((t, o), v) :: r =>
    let c := enc t v
    List.replicate (o - cur) none ++ c ++ fields enc (o + c.length) r

def Types.encode (T : Types) : Nat → Ty → Val → Cells
  | 0, _, _ => []
  | n + 1, t, v =>
    let size := (T.lay t).size
    fit size <| match T.key t, v with
    | .ref _ u, v | .ptr _ u, v => if T.wide u then
        match v with
        | .fat a k => cells (bytes 8 a.toNat ++ bytes 8 k.toNat)
        | _ => []
      else cells (bytes 8 v.word.toNat)
    | .fn _ _ _, .code f e => cells (bytes 8 f.toNat ++ bytes 8 e.toNat)
    | .float _, .bits bs | .vec _ _, .bits bs | .mask _ _, .bits bs => cells bs
    | .array u _, .agg vs => vs.flatMap (T.encode n u)
    | .tuple us, .agg vs => fields (T.encode n) 0 ((us.zip ((T.lay t).offs.headD [])).zip vs)
    | .adt _ _, .agg vs => match T.shape t with
      | .struct us => fields (T.encode n) 0 ((us.zip ((T.lay t).offs.headD [])).zip vs)
      | .enum _ => []
    | .adt _ _, .enm k vs => match T.shape t with
      | .struct _ => []
      | .enum ts => cells (bytes 4 k) ++
          (fields (T.encode n) 4 (((ts.getD k []).zip ((T.lay t).offs.getD k [])).zip vs))
    | k, v => if k.isInt then cells (bytes size (k.it.rep v.toInt)) else []

def Types.depth (T : Types) : Nat := T.keys.size + 1
def Types.load (T : Types) (t : Ty) (r : Raw) : Val := T.decode T.depth t r 0
def Types.store (T : Types) (t : Ty) (v : Val) : Cells := T.encode T.depth t v

def all2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2 p as bs
  | _, _ => false

def Types.has (T : Types) : Nat → Ty → Val → Bool
  | 0, _, _ => false
  | n + 1, t, v =>
    match T.key t, v with
    | .int s w, .int z => (IT.mk s w.bits).fits z
    | .bool, .bool _ => true
    | .char, .int z => decide (0 ≤ z) && decide (z < 2 ^ 32)
    | .ref _ u, .fat _ _ | .ptr _ u, .fat _ _ => T.wide u
    | .ref _ u, .addr _ | .ptr _ u, .addr _ => !T.wide u
    | .fn _ _ _, .code _ _ => true
    | .float w, .bits bs => bs.length == w.bytes
    | .vec _ _, .bits bs => bs.length == (T.lay t).size
    | .mask w k, .bits bs => bs.length == (T.lay t).size && maskLanes (w / 8) bs k == bs
    | .array u k, .agg vs => vs.length == k && vs.all (T.has n u)
    | .tuple us, .agg vs => all2 (T.has n) us vs
    | .adt _ _, .agg vs => match T.shape t with
      | .struct us => all2 (T.has n) us vs
      | .enum _ => false
    | .adt _ _, .enm k vs => match T.shape t with
      | .struct _ => false
      | .enum ts => decide (k < 2 ^ 32) && all2 (T.has n) (ts.getD k []) vs
    | _, _ => false

def Types.ok (T : Types) (t : Ty) (v : Val) : Prop := T.has T.depth t v = true

def takes (T : Types) : List Ty → List Val → Bool
  | [], _ => true
  | t :: ts, v :: vs => T.has T.depth t v && takes T ts vs
  | _ :: _, [] => false

def Head.fits (h : Head) (T : Types) (as : List Val) (want : Option Ty) : Bool :=
  takes T h.params as && (want.isNone || h.ret == want)

end Ir
