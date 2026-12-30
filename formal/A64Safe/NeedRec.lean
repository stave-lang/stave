import A64Safe.NeedVc

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Need

open A64 A64Run A64Safe

inductive Rel1 where
  | eq
  | le
  deriving DecidableEq, Repr, Inhabited

inductive Tm where
  | lit (n : Nat)
  | arg (i : Nat)
  | sarg (i : Nat)
  | gap (i j : Nat)
  | cell (p off : Nat) (mw : MemWidth)
  | first (p : Nat)
  | add (a b : Tm)
  | sub (a b : Tm)
  | mul (a b : Tm)
  | min (a b : Tm)
  | max (a b : Tm)
  | div (a : Tm) (k : Nat)
  | up (a : Tm) (k : Nat)
  | ite (o : Rel1) (x y a b : Tm)
  deriving DecidableEq, Repr, Inhabited

inductive Cd where
  | tt
  | rel (o : Rel1) (x y : Tm)
  | mod (x : Tm) (k c : Nat)
  | not (c : Cd)
  | and (a b : Cd)
  | or (a b : Cd)
  deriving DecidableEq, Repr, Inhabited

inductive Base where
  | arg (i : Nat)
  | at (p off : Nat)
  | glob (k : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Part where
  base : Base
  rd : Tm := .lit 0
  wr : Tm := .lit 0
  off : Tm := .lit 0
  back : Tm := .lit 0
  zero : Option MemWidth := none
  deriving DecidableEq, Repr, Inhabited

inductive Ret where
  | any
  | num (lo hi : Tm)
  | signed (w : Width) (hi : Tm)
  | into (p : Nat) (lo hi : Tm) (null : Bool)
  deriving DecidableEq, Repr, Inhabited

inductive Basis where
  | guessed
  | assumed
  | proved (thm : String)
  deriving DecidableEq, Repr, Inhabited

structure Contract where
  name : String := ""
  args : List Width := []
  parts : List Part := []
  cond : Cd := .tt
  apart : List (Nat × Nat) := []
  ret : Ret := .any
  basis : Basis := .guessed
  deriving DecidableEq, Repr, Inhabited

structure Ctx where
  as : List Val
  ps : List (BitVec 64)
  zs : List Nat
  gs : List (BitVec 64)
  M : Mem

def natV : Val → Nat
  | .w v => v.toNat
  | .x v => v.toNat

def posV : Val → Nat
  | .w v => if v.toNat < 2 ^ 31 then v.toNat else 0
  | .x v => if v.toNat < 2 ^ 63 then v.toNat else 0

def wordV : Val → BitVec 64
  | .w v => v.setWidth 64
  | .x v => v

def nthV : List Val → Nat → Val
  | [], _ => .x 0#64
  | v :: _, 0 => v
  | _ :: t, i + 1 => nthV t i

def nthB : List (BitVec 64) → Nat → BitVec 64
  | [], _ => 0#64
  | v :: _, 0 => v
  | _ :: t, i + 1 => nthB t i

def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | v :: _, 0 => v
  | _ :: t, i + 1 => nthN t i

def at_ (p : BitVec 64) : Nat → BitVec 64
  | 0 => p
  | n + 1 => p + BitVec.ofNat 64 (n + 1)

def cellN (M : Mem) (mw : MemWidth) (a : BitVec 64) : Nat :=
  ((readMem { State.empty with mem := M } mw a).getD 0#64).toNat

def Rel1.P : Rel1 → Nat → Nat → Prop
  | .eq, a, b => a = b
  | .le, a, b => a ≤ b

instance (o : Rel1) (a b : Nat) : Decidable (o.P a b) :=
  match o with
  | .eq => inferInstanceAs (Decidable (a = b))
  | .le => inferInstanceAs (Decidable (a ≤ b))

def Tm.val (c : Ctx) : Tm → Nat
  | .lit n => n
  | .arg i => natV (nthV c.as i)
  | .sarg i => posV (nthV c.as i)
  | .gap i j => (wordV (nthV c.as i) - wordV (nthV c.as j)).toNat
  | .cell p off mw => cellN c.M mw (at_ (nthB c.ps p) off)
  | .first p => nthN c.zs p
  | .add a b => a.val c + b.val c
  | .sub a b => a.val c - b.val c
  | .mul a b => a.val c * b.val c
  | .min a b => Nat.min (a.val c) (b.val c)
  | .max a b => Nat.max (a.val c) (b.val c)
  | .div a k => a.val c / k
  | .up a k => (a.val c + (k - 1)) / k * k
  | .ite o x y a b => if o.P (x.val c) (y.val c) then a.val c else b.val c

def Cd.P (c : Ctx) : Cd → Prop
  | .tt => True
  | .rel .eq x y => x.val c = y.val c
  | .rel .le x y => x.val c ≤ y.val c
  | .mod x k d => x.val c % k = d
  | .not d => ¬ d.P c
  | .and a b => a.P c ∧ b.P c
  | .or a b => a.P c ∨ b.P c

def Part.start (c : Ctx) (p : Part) (b : BitVec 64) : BitVec 64 :=
  match p.off, p.back with
  | .lit 0, .lit 0 => b
  | o, .lit 0 => b + BitVec.ofNat 64 (o.val c)
  | .lit 0, d => b - BitVec.ofNat 64 (d.val c)
  | o, d => b - BitVec.ofNat 64 (d.val c) + BitVec.ofNat 64 (o.val c)

def Part.room (c : Ctx) (p : Part) (b : BitVec 64) : Prop :=
  (p.start c b).toNat + p.rd.val c < 2 ^ 64 ∧ (p.start c b).toNat + p.wr.val c < 2 ^ 64

def Part.mapped (c : Ctx) (p : Part) (b : BitVec 64) : Prop :=
  Covers [(p.start c b, p.rd.val c)] c.M ∧ Covers [(p.start c b, p.wr.val c)] c.M

def Part.ends (c : Ctx) (p : Part) (b : BitVec 64) (z : Nat) : Prop :=
  match p.zero with
  | none => True
  | some mw => mw.bytes * z + mw.bytes ≤ p.rd.val c → Cell c.M mw.bytes (b + BitVec.ofNat 64 (mw.bytes * z)) 0#64

def nthP : List Part → Nat → Part
  | [], _ => { base := .arg 0 }
  | v :: _, 0 => v
  | _ :: t, i + 1 => nthP t i

def Base.is (c : Ctx) (l : List Part) (b : BitVec 64) : Base → Prop
  | .arg i => b = wordV (nthV c.as i)
  | .glob k => b = nthB c.gs k
  | .at p off => off + 8 ≤ (nthP l p).rd.val c → Cell c.M 8 (at_ (nthB c.ps p) off) b

def partsHold (c : Ctx) (l : List Part) : List Part → List (BitVec 64) → List Nat → Prop
  | [], _, _ => True
  | p :: t, bs, zs => (p.base.is c l (nthB bs 0) ∧ p.room c (nthB bs 0) ∧ p.ends c (nthB bs 0) (nthN zs 0) ∧ p.mapped c (nthB bs 0)) ∧
      partsHold c l t bs.tail zs.tail

def apartHold (c : Ctx) (l : List Part) : List (Nat × Nat) → Prop
  | [] => True
  | (i, j) :: t =>
    (((nthP l i).start c (nthB c.ps i)).toNat + (nthP l i).wr.val c ≤ ((nthP l j).start c (nthB c.ps j)).toNat ∨
      ((nthP l j).start c (nthB c.ps j)).toNat + (nthP l j).rd.val c ≤ ((nthP l i).start c (nthB c.ps i)).toNat) ∧ apartHold c l t

def Part.real (c : Ctx) (p : Part) (b : BitVec 64) : Prop :=
  match p.base with
  | .glob _ => True
  | _ => 0 < p.rd.val c ∨ 0 < p.wr.val c → b ≠ 0#64

def realHold (c : Ctx) : List Part → List (BitVec 64) → Prop
  | [], _ => True
  | p :: t, bs => p.real c (nthB bs 0) ∧ realHold c t bs.tail

def lent : List (Nat × List Nat) → Mem
  | [], _ => none
  | (b, l) :: t, a =>
    match l[(a - BitVec.ofNat 64 b).toNat]? with
    | some v => some (BitVec.ofNat 8 v)
    | none => lent t a

def exB : Nat → (List (BitVec 64) → Prop) → Prop
  | 0, k => k []
  | n + 1, k => ∃ b : BitVec 64, exB n fun l => k (b :: l)

def exN : Nat → (List Nat → Prop) → Prop
  | 0, k => k []
  | n + 1, k => ∃ b : Nat, exN n fun l => k (b :: l)

def Contract.GivenAt (c : Contract) (x : Ctx) : Prop :=
  partsHold x c.parts c.parts x.ps x.zs ∧ apartHold x c.parts c.apart ∧ c.cond.P x

def Contract.HoldsAt (c : Contract) (x : Ctx) : Prop :=
  partsHold x c.parts c.parts x.ps x.zs ∧ apartHold x c.parts c.apart ∧ c.cond.P x ∧ realHold x c.parts x.ps

def Contract.Holds (c : Contract) (as : List Val) (gs : List (BitVec 64)) (M : Mem) : Prop :=
  exB c.parts.length fun ps => exN c.parts.length fun zs => c.HoldsAt ⟨as, ps, zs, gs, M⟩

def writes (c : Ctx) : List Part → List (BitVec 64) → Bufs
  | [], _ => []
  | p :: t, bs => (p.start c (nthB bs 0), p.wr.val c) :: writes c t bs.tail

def reads (c : Ctx) : List Part → List (BitVec 64) → Bufs
  | [], _ => []
  | p :: t, bs => (p.start c (nthB bs 0), p.rd.val c) :: reads c t bs.tail

def Ret.P (c : Ctx) (r : BitVec 64) : Ret → Prop
  | .any => True
  | .num lo hi => lo.val c ≤ r.toNat ∧ r.toNat ≤ hi.val c
  | .signed w hi => r.toNat ≤ hi.val c ∨ 2 ^ (w.bits - 1) ≤ r.toNat
  | .into p lo hi null => (null = true ∧ r = 0#64) ∨
      (lo.val c ≤ (r - nthB c.ps p).toNat ∧ (r - nthB c.ps p).toNat ≤ hi.val c)

def Contract.Gives (c : Contract) (x : Ctx) (r : BitVec 64) (M' : Mem) : Prop :=
  c.ret.P x r ∧ Keeps (writes x c.parts x.ps) x.M M'

end A64Safe.Need
