import Ir.Step
import Ptx.Eval
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg)

def highOf : Ir.Val → BitVec 64
  | .fat _ n => n
  | _ => 0#64

def wordOf : Ir.Val → BitVec 64
  | .bits bs => BitVec.ofNat 64 (Ir.nat bs)
  | v => v.word

def sext (n : Nat) (v : BitVec 64) : BitVec 64 := (v.setWidth n).signExtend 64

def amount (n : Nat) (c : BitVec 64) : Nat := min (c.setWidth 32).toNat n

inductive BinOp
  | add | sub | mul | hiU | hiS | and | or | xor | shl | shrU | shrS | divU | divS | remU | remS
  | popc | clz | brev | rotl | rotr | prmt
deriving DecidableEq, Repr, Hashable

inductive CmpOp | eq | ne | ltU | leU | ltS | leS deriving DecidableEq, Repr, Hashable

inductive E
  | v (x n : Nat)
  | hi (x : Nat)
  | par (i : Nat)
  | sr (s : SReg)
  | k (c : BitVec 64)
  | bin (o : BinOp) (n : Nat) (a b : E)
  | cmp (o : CmpOp) (n : Nat) (a b : E)
  | sx (m n : Nat) (a : E)
  | zx (m : Nat) (a : E)
  | sel (p a b : E)
deriving DecidableEq, Repr

structure Rho where
  env : Ir.Env
  par : Nat → BitVec 64
  sr : SReg → BitVec 64
  live : List Ir.Region := []

def permute (a c : BitVec 64) : BitVec 64 :=
  let v := Ptx.pair32 a a
  Ptx.pickByte v c ||| (Ptx.pickByte v (c >>> 4) <<< 8) ||| (Ptx.pickByte v (c >>> 8) <<< 16) ||| (Ptx.pickByte v (c >>> 12) <<< 24)

def BinOp.run (o : BinOp) (n : Nat) (a b : BitVec 64) : BitVec 64 :=
  keep n <| match o with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .hiU => BitVec.ofNat 64 ((keep n a).toNat * (keep n b).toNat / 2 ^ n)
  | .hiS => BitVec.ofInt 64 ((sext n a).toInt * (sext n b).toInt / 2 ^ n)
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shl => a <<< amount n b
  | .shrU => keep n a >>> amount n b
  | .shrS => (sext n a).sshiftRight (amount n b)
  | .divU => BitVec.ofNat 64 ((keep n a).toNat / (keep n b).toNat)
  | .remU => BitVec.ofNat 64 ((keep n a).toNat % (keep n b).toNat)
  | .divS => BitVec.ofInt 64 ((sext n a).toInt.tdiv (sext n b).toInt)
  | .remS => BitVec.ofInt 64 ((sext n a).toInt.tmod (sext n b).toInt)
  | .popc => BitVec.ofNat 64 (Ptx.popCount n (keep n a))
  | .clz => BitVec.ofNat 64 (Ptx.leadZeros n (keep n a))
  | .brev => Ptx.bitReverse n (keep n a)
  | .rotl => (Ptx.pair32 a a <<< (b.setWidth 5).toNat) >>> 32
  | .rotr => Ptx.pair32 a a >>> (b.setWidth 5).toNat
  | .prmt => permute a b

def CmpOp.run (o : CmpOp) (n : Nat) (a b : BitVec 64) : Bool :=
  match o with
  | .eq => keep n a == keep n b
  | .ne => keep n a != keep n b
  | .ltU => (keep n a).ult (keep n b)
  | .leU => !(keep n b).ult (keep n a)
  | .ltS => (sext n a).slt (sext n b)
  | .leS => !(sext n b).slt (sext n a)

def bit (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

def E.eval (ρ : Rho) : E → BitVec 64
  | .v x n => keep n (wordOf (ρ.env.val x))
  | .hi x => highOf (ρ.env.val x)
  | .par i => ρ.par i
  | .sr s => keep 32 (ρ.sr s)
  | .k c => c
  | .bin o n a b => o.run n (a.eval ρ) (b.eval ρ)
  | .cmp o n a b => bit (o.run n (a.eval ρ) (b.eval ρ))
  | .sx m n a => keep n (sext m (a.eval ρ))
  | .zx m a => keep m (a.eval ρ)
  | .sel p a b => if p.eval ρ = 0#64 then b.eval ρ else a.eval ρ

def E.fits (m : Nat) : E → Bool
  | .v _ n | .bin _ n _ _ | .sx _ n _ | .zx n _ => decide (n ≤ m)
  | .par _ | .hi _ => decide (64 ≤ m)
  | .sr _ => decide (32 ≤ m)
  | .k c => keep m c == c
  | .cmp _ _ _ _ => decide (1 ≤ m)
  | .sel _ a b => a.fits m && b.fits m

def E.has (q : E → Bool) : E → Bool
  | .bin o n a b => q (.bin o n a b) || a.has q || b.has q
  | .cmp o n a b => q (.cmp o n a b) || a.has q || b.has q
  | .sx m n a => q (.sx m n a) || a.has q
  | .zx m a => q (.zx m a) || a.has q
  | .sel p a b => q (.sel p a b) || p.has q || a.has q || b.has q
  | e => q e

def isV (x : Nat) : E → Bool | .v y _ | .hi y => y == x | _ => false
def isPar (i : Nat) : E → Bool | .par j => j == i | _ => false

def E.uses (x : Nat) (e : E) : Bool := e.has (isV x)
def E.usesPar (i : Nat) (e : E) : Bool := e.has (isPar i)

theorem keep_min (m n : Nat) (v : BitVec 64) : keep m (keep n v) = keep (min m n) v := by
  unfold keep
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  by_cases h1 : i < m <;> by_cases h2 : i < n <;> simp [h1, h2, hi] <;> omega

theorem keep_le {m n : Nat} (h : n ≤ m) (v : BitVec 64) : keep m (keep n v) = keep n v := by
  rw [keep_min, Nat.min_eq_right h]

theorem keep_ge {m n : Nat} (h : m ≤ n) (v : BitVec 64) : keep m (keep n v) = keep m v := by
  rw [keep_min, Nat.min_eq_left h]

theorem keep_self (n : Nat) (v : BitVec 64) : keep n (keep n v) = keep n v := keep_le (Nat.le_refl n) v

theorem keep_top {m : Nat} (h : 64 ≤ m) (v : BitVec 64) : keep m v = v := by
  unfold keep
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  have : i < m := by omega
  simp [this, hi, BitVec.getLsbD_eq_getElem]

theorem keep_bit {m : Nat} (h : 1 ≤ m) (b : Bool) : keep m (bit b) = bit b := Ptx.keep_bool m h b

theorem E.fits_ok {ρ : Rho} {m : Nat} : ∀ {e : E}, e.fits m = true → keep m (e.eval ρ) = e.eval ρ
  | .v _ n, h | .bin _ n _ _, h | .sx _ n _, h | .zx n _, h => by
    simp only [E.fits, decide_eq_true_eq] at h
    simp only [E.eval, BinOp.run, keep_le h]
  | .par _, h | .hi _, h => by simp only [E.fits, decide_eq_true_eq] at h; exact keep_top h _
  | .sr _, h => by simp only [E.fits, decide_eq_true_eq] at h; exact keep_le h _
  | .k c, h => by simp only [E.fits, beq_iff_eq] at h; exact h
  | .cmp _ _ _ _, h => by simp only [E.fits, decide_eq_true_eq] at h; exact keep_bit h _
  | .sel p a b, h => by
    simp only [E.fits, Bool.and_eq_true] at h
    simp only [E.eval]
    split
    · exact E.fits_ok h.2
    · exact E.fits_ok h.1

theorem E.eval_env {ρ : Rho} {x : Nat} {e' : Ir.Env} (hx : ∀ y, y ≠ x → e'.val y = ρ.env.val y) :
    ∀ {e : E}, e.uses x = false → e.eval { ρ with env := e' } = e.eval ρ
  | .v y n, h => by
    simp only [E.uses, E.has, isV, beq_eq_false_iff_ne, ne_eq] at h
    simp only [E.eval, hx y h]
  | .hi y, h => by
    simp only [E.uses, E.has, isV, beq_eq_false_iff_ne, ne_eq] at h
    simp only [E.eval, hx y h]
  | .par _, _ | .sr _, _ | .k _, _ => rfl
  | .bin o n a b, h => by
    simp only [E.uses, E.has, isV, Bool.false_or, Bool.or_eq_false_iff] at h
    simp only [E.eval, E.eval_env hx (e := a) h.1, E.eval_env hx (e := b) h.2]
  | .cmp o n a b, h => by
    simp only [E.uses, E.has, isV, Bool.false_or, Bool.or_eq_false_iff] at h
    simp only [E.eval, E.eval_env hx (e := a) h.1, E.eval_env hx (e := b) h.2]
  | .sx m n a, h => by
    simp only [E.uses, E.has, isV, Bool.false_or] at h
    simp only [E.eval, E.eval_env hx (e := a) h]
  | .zx m a, h => by
    simp only [E.uses, E.has, isV, Bool.false_or] at h
    simp only [E.eval, E.eval_env hx (e := a) h]
  | .sel p a b, h => by
    simp only [E.uses, E.has, isV, Bool.false_or, Bool.or_eq_false_iff] at h
    simp only [E.eval, E.eval_env hx (e := p) h.1.1, E.eval_env hx (e := a) h.1.2, E.eval_env hx (e := b) h.2]

theorem E.eval_only {ρ : Rho} {e' : Ir.Env} : ∀ {e : E}, (∀ y, e.uses y = true → e'.val y = ρ.env.val y) → e.eval { ρ with env := e' } = e.eval ρ
  | .v y n, h => by simp only [E.eval, h y (by simp [E.uses, E.has, isV])]
  | .hi y, h => by simp only [E.eval, h y (by simp [E.uses, E.has, isV])]
  | .par _, _ | .sr _, _ | .k _, _ => rfl
  | .bin o n a b, h => by
    simp only [E.eval, E.eval_only (e := a) fun y hy => h y (by simp only [E.uses, E.has, isV, Bool.false_or, Bool.or_eq_true] at hy ⊢; exact .inl hy),
      E.eval_only (e := b) fun y hy => h y (by simp only [E.uses, E.has, isV, Bool.false_or, Bool.or_eq_true] at hy ⊢; exact .inr hy)]
  | .cmp o n a b, h => by
    simp only [E.eval, E.eval_only (e := a) fun y hy => h y (by simp only [E.uses, E.has, isV, Bool.false_or, Bool.or_eq_true] at hy ⊢; exact .inl hy),
      E.eval_only (e := b) fun y hy => h y (by simp only [E.uses, E.has, isV, Bool.false_or, Bool.or_eq_true] at hy ⊢; exact .inr hy)]
  | .sx m n a, h => by
    simp only [E.eval, E.eval_only (e := a) fun y hy => h y (by simp only [E.uses, E.has, isV, Bool.false_or] at hy ⊢; exact hy)]
  | .zx m a, h => by
    simp only [E.eval, E.eval_only (e := a) fun y hy => h y (by simp only [E.uses, E.has, isV, Bool.false_or] at hy ⊢; exact hy)]
  | .sel p a b, h => by
    simp only [E.eval, E.eval_only (e := p) fun y hy => h y (by simp only [E.uses, E.has, isV, Bool.false_or, Bool.or_eq_true] at hy ⊢; exact .inl (.inl hy)),
      E.eval_only (e := a) fun y hy => h y (by simp only [E.uses, E.has, isV, Bool.false_or, Bool.or_eq_true] at hy ⊢; exact .inl (.inr hy)),
      E.eval_only (e := b) fun y hy => h y (by simp only [E.uses, E.has, isV, Bool.false_or, Bool.or_eq_true] at hy ⊢; exact .inr hy)]

theorem E.eval_par {ρ : Rho} {i : Nat} {p : Nat → BitVec 64} (hp : ∀ j, j ≠ i → p j = ρ.par j) :
    ∀ {e : E}, e.usesPar i = false → e.eval { ρ with par := p } = e.eval ρ
  | .par j, h => by
    simp only [E.usesPar, E.has, isPar, beq_eq_false_iff_ne, ne_eq] at h
    simp only [E.eval, hp j h]
  | .v _ _, _ | .hi _, _ | .sr _, _ | .k _, _ => rfl
  | .bin o n a b, h => by
    simp only [E.usesPar, E.has, isPar, Bool.false_or, Bool.or_eq_false_iff] at h
    simp only [E.eval, E.eval_par hp (e := a) h.1, E.eval_par hp (e := b) h.2]
  | .cmp o n a b, h => by
    simp only [E.usesPar, E.has, isPar, Bool.false_or, Bool.or_eq_false_iff] at h
    simp only [E.eval, E.eval_par hp (e := a) h.1, E.eval_par hp (e := b) h.2]
  | .sx m n a, h => by
    simp only [E.usesPar, E.has, isPar, Bool.false_or] at h
    simp only [E.eval, E.eval_par hp (e := a) h]
  | .zx m a, h => by
    simp only [E.usesPar, E.has, isPar, Bool.false_or] at h
    simp only [E.eval, E.eval_par hp (e := a) h]
  | .sel p a b, h => by
    simp only [E.usesPar, E.has, isPar, Bool.false_or, Bool.or_eq_false_iff] at h
    simp only [E.eval, E.eval_par hp (e := p) h.1.1, E.eval_par hp (e := a) h.1.2, E.eval_par hp (e := b) h.2]

def E.subst (f : Nat → Nat → Option E) : E → Option E
  | .v x n => f x n
  | .hi _ => none
  | .par i => some (.par i)
  | .sr s => some (.sr s)
  | .k c => some (.k c)
  | .bin o n a b => do return .bin o n (← a.subst f) (← b.subst f)
  | .cmp o n a b => do return .cmp o n (← a.subst f) (← b.subst f)
  | .sx m n a => do return .sx m n (← a.subst f)
  | .zx m a => do return .zx m (← a.subst f)
  | .sel p a b => do return .sel (← p.subst f) (← a.subst f) (← b.subst f)

theorem E.subst_ok {ρ : Rho} {e' : Ir.Env} {f : Nat → Nat → Option E}
    (hf : ∀ x n t, f x n = some t → t.eval ρ = keep n (wordOf (e'.val x))) :
    ∀ {e t : E}, e.subst f = some t → t.eval ρ = e.eval { ρ with env := e' }
  | .v x n, t, h => hf x n t h
  | .hi _, t, h => by cases h
  | .par _, t, h | .sr _, t, h | .k _, t, h => by cases h; rfl
  | .bin o n a b, t, h => by
    simp only [E.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, w, hw, rfl⟩ := h
    simp only [E.eval, E.subst_ok hf hu, E.subst_ok hf hw]
  | .cmp o n a b, t, h => by
    simp only [E.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, w, hw, rfl⟩ := h
    simp only [E.eval, E.subst_ok hf hu, E.subst_ok hf hw]
  | .sx m n a, t, h => by
    simp only [E.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, rfl⟩ := h
    simp only [E.eval, E.subst_ok hf hu]
  | .zx m a, t, h => by
    simp only [E.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, rfl⟩ := h
    simp only [E.eval, E.subst_ok hf hu]
  | .sel p a b, t, h => by
    simp only [E.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, w, hw, z, hz, rfl⟩ := h
    simp only [E.eval, E.subst_ok hf hu, E.subst_ok hf hw, E.subst_ok hf hz]

def mkZx (m : Nat) (a : E) : E := if a.fits m then a else .zx m a

theorem mkZx_ok (ρ : Rho) (m : Nat) (a : E) : (mkZx m a).eval ρ = keep m (a.eval ρ) := by
  unfold mkZx
  split
  · rename_i h; exact (E.fits_ok h).symm
  · rfl

def mkCmp (o : CmpOp) (n : Nat) (a b : E) : E :=
  match a, b with
  | .k x, .k y => .k (bit (o.run n x y))
  | a, b => .cmp o n a b

theorem mkCmp_ok (ρ : Rho) (o : CmpOp) (n : Nat) (a b : E) :
    (mkCmp o n a b).eval ρ = bit (o.run n (a.eval ρ) (b.eval ρ)) := by
  unfold mkCmp
  split <;> rfl

end PtxLeaf
