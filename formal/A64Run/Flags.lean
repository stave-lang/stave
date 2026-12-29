import A64Run.Expr
import A64Leaf.A64Sound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

inductive Fl where
  | junk
  | sub (w : Width) (a b : E)
  | add (w : Width) (a b : E)
  | log (w : Width) (e : E)
  | cc (c : Cnd) (f : Fl) (k : BitVec 4)
  | same (a b : E)
  | raw (e : E)
  deriving DecidableEq, Repr

def subFlags {n : Nat} (a b : BitVec n) : Nzcv :=
  { n := (a - b).msb, z := a == b, c := b.ule a, v := BitVec.ssubOverflow a b }

def addFlags {n : Nat} (a b : BitVec n) : Nzcv :=
  { n := (a + b).msb, z := a + b == 0#n, c := BitVec.uaddOverflow a b, v := BitVec.saddOverflow a b }

def logFlags {n : Nat} (a : BitVec n) : Nzcv :=
  { n := a.msb, z := a == 0#n, c := false, v := false }

def Fl.known : Fl → Bool
  | .junk => false
  | .same _ _ => false
  | .cc _ f _ => f.known
  | _ => true

def Fl.ev (ρ : Env) : Fl → Nzcv
  | .junk => Nzcv.zero
  | .same _ _ => Nzcv.zero
  | .sub w a b => subFlags (a.ev ρ w) (b.ev ρ w)
  | .add w a b => addFlags (a.ev ρ w) (b.ev ρ w)
  | .log w e => logFlags (e.ev ρ w)
  | .cc c f k => if c.ev ρ then f.ev ρ else Nzcv.ofBitVec k
  | .raw e => Nzcv.ofBitVec ((e.ev ρ .w).setWidth 4)

def Cnd.mkNot : Cnd → Cnd
  | .tt => .ff
  | .ff => .tt
  | .not c => c
  | .cmp .eq w a b => .cmp .ne w a b
  | .cmp .ne w a b => .cmp .eq w a b
  | .cmp .ult w a b => .cmp .ule w b a
  | .cmp .ule w a b => .cmp .ult w b a
  | .cmp .slt w a b => .cmp .sle w b a
  | .cmp .sle w a b => .cmp .slt w b a
  | c => .not c

def Cnd.mkAnd : Cnd → Cnd → Cnd
  | .ff, _ => .ff
  | _, .ff => .ff
  | .tt, b => b
  | a, .tt => a
  | a, b => .and a b

def Cnd.mkOr : Cnd → Cnd → Cnd
  | .tt, _ => .tt
  | _, .tt => .tt
  | .ff, b => b
  | a, .ff => a
  | a, b => .or a b

def condSub (w : Width) (a b : E) : Cond → Cnd
  | .eq => .cmp .eq w a b
  | .ne => .cmp .ne w a b
  | .hs => .cmp .ule w b a
  | .lo => .cmp .ult w a b
  | .mi => .bit w (.bin .sub a b) (w.bits - 1)
  | .pl => .not (.bit w (.bin .sub a b) (w.bits - 1))
  | .vs => .subOv w a b
  | .vc => .not (.subOv w a b)
  | .hi => .cmp .ult w b a
  | .ls => .cmp .ule w a b
  | .ge => .cmp .sle w b a
  | .lt => .cmp .slt w a b
  | .gt => .cmp .slt w b a
  | .le => .cmp .sle w a b
  | .al => .tt
  | .nv => .tt

def condRaw (n z c v : Cnd) : Cond → Cnd
  | .eq => z
  | .ne => z.mkNot
  | .hs => c
  | .lo => c.mkNot
  | .mi => n
  | .pl => n.mkNot
  | .vs => v
  | .vc => v.mkNot
  | .hi => c.mkAnd z.mkNot
  | .ls => c.mkNot.mkOr z
  | .ge => (n.mkAnd v).mkOr (n.mkNot.mkAnd v.mkNot)
  | .lt => (n.mkAnd v.mkNot).mkOr (n.mkNot.mkAnd v)
  | .gt => z.mkNot.mkAnd ((n.mkAnd v).mkOr (n.mkNot.mkAnd v.mkNot))
  | .le => z.mkOr ((n.mkAnd v.mkNot).mkOr (n.mkNot.mkAnd v))
  | .al => .tt
  | .nv => .tt

def Fl.cond : Fl → Cond → Cnd
  | .junk, _ => .ff
  | .same _ _, _ => .ff
  | .sub w a b, c => condSub w a b c
  | .add w a b, c =>
    condRaw (.bit w (.bin .add a b) (w.bits - 1)) (.cmp .eq w (.bin .add a b) (.lit 0)) (.carry w a b) (.addOv w a b) c
  | .log w e, c => condRaw (.bit w e (w.bits - 1)) (.cmp .eq w e (.lit 0)) .ff .ff c
  | .raw e, c => condRaw (.bit .w e 3) (.bit .w e 2) (.bit .w e 1) (.bit .w e 0) c
  | .cc g f k, c =>
    if Nzcv.condHolds c (Nzcv.ofBitVec k) then g.mkNot.mkOr (f.cond c) else g.mkAnd (f.cond c)

theorem ule_not_ult {n : Nat} (a b : BitVec n) : (!a.ult b) = b.ule a := by
  rw [Bool.eq_iff_iff]
  simp only [BitVec.ult, BitVec.ule, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem sle_not_slt {n : Nat} (a b : BitVec n) : (!a.slt b) = b.sle a := by
  rw [Bool.eq_iff_iff]
  simp only [BitVec.slt, BitVec.sle, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem ult_not_ule {n : Nat} (a b : BitVec n) : (!a.ule b) = b.ult a := by
  rw [← ule_not_ult, Bool.not_not]

theorem slt_not_sle {n : Nat} (a b : BitVec n) : (!a.sle b) = b.slt a := by
  rw [← sle_not_slt, Bool.not_not]

theorem Cnd.ev_mkNot (ρ : Env) (c : Cnd) : c.mkNot.ev ρ = !c.ev ρ := by
  unfold Cnd.mkNot
  split <;> simp [Cnd.ev, evCmp, ule_not_ult, sle_not_slt, ult_not_ule, slt_not_sle, bne]

theorem Cnd.ev_mkAnd (ρ : Env) (a b : Cnd) : (a.mkAnd b).ev ρ = (a.ev ρ && b.ev ρ) := by
  unfold Cnd.mkAnd
  split <;> simp [Cnd.ev]

theorem Cnd.ev_mkOr (ρ : Env) (a b : Cnd) : (a.mkOr b).ev ρ = (a.ev ρ || b.ev ρ) := by
  unfold Cnd.mkOr
  split <;> simp [Cnd.ev]

theorem ev_condRaw (ρ : Env) (n z c v : Cnd) (k : Cond) :
    (condRaw n z c v k).ev ρ = Nzcv.condHolds k { n := n.ev ρ, z := z.ev ρ, c := c.ev ρ, v := v.ev ρ } := by
  cases k <;> simp only [condRaw, Nzcv.condHolds, Cnd.ev_mkNot, Cnd.ev_mkAnd, Cnd.ev_mkOr, Cnd.ev] <;>
    cases n.ev ρ <;> cases z.ev ρ <;> cases c.ev ρ <;> cases v.ev ρ <;> rfl

theorem sub_nv_32 (a b : BitVec 32) : ((a - b).msb == BitVec.ssubOverflow a b) = b.sle a := by
  have ha := BitVec.toInt_lt (x := a)
  have ha' := BitVec.le_toInt (x := a)
  have hb := BitVec.toInt_lt (x := b)
  have hb' := BitVec.le_toInt (x := b)
  rw [Bool.eq_iff_iff, beq_iff_eq, Bool.eq_iff_iff]
  simp only [BitVec.msb_eq_toInt, BitVec.ssubOverflow, BitVec.sle, BitVec.toInt_sub, decide_eq_true_eq,
    Bool.or_eq_true, Int.bmod_def]
  simp only [ge_iff_le] at *
  split <;> omega

theorem sub_nv_64 (a b : BitVec 64) : ((a - b).msb == BitVec.ssubOverflow a b) = b.sle a := by
  have ha := BitVec.toInt_lt (x := a)
  have ha' := BitVec.le_toInt (x := a)
  have hb := BitVec.toInt_lt (x := b)
  have hb' := BitVec.le_toInt (x := b)
  rw [Bool.eq_iff_iff, beq_iff_eq, Bool.eq_iff_iff]
  simp only [BitVec.msb_eq_toInt, BitVec.ssubOverflow, BitVec.sle, BitVec.toInt_sub, decide_eq_true_eq,
    Bool.or_eq_true, Int.bmod_def]
  simp only [ge_iff_le] at *
  split <;> omega

theorem sub_nv (w : Width) (a b : BitVec w.bits) : ((a - b).msb == BitVec.ssubOverflow a b) = b.sle a := by
  cases w
  · exact sub_nv_32 a b
  · exact sub_nv_64 a b

theorem ult_and_ne {n : Nat} (a b : BitVec n) : (b.ule a && !(a == b)) = b.ult a := by
  rw [Bool.eq_iff_iff]
  simp only [BitVec.ult, BitVec.ule, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_eq_false_iff_ne, ne_eq, BitVec.toNat_eq]
  omega

theorem slt_and_ne {n : Nat} (a b : BitVec n) : (!(a == b) && b.sle a) = b.slt a := by
  rw [Bool.eq_iff_iff]
  simp only [BitVec.slt, BitVec.sle, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_eq_false_iff_ne, ne_eq, ← BitVec.toInt_inj]
  omega

theorem msb_getLsbD (w : Width) (a : BitVec w.bits) : a.getLsbD (w.bits - 1) = a.msb := by
  cases w <;> exact (BitVec.msb_eq_getLsbD_last a).symm

theorem ev_condSub (ρ : Env) (w : Width) (a b : E) (k : Cond) :
    (condSub w a b k).ev ρ = Nzcv.condHolds k (subFlags (a.ev ρ w) (b.ev ρ w)) := by
  have h1 := sub_nv w (a.ev ρ w) (b.ev ρ w)
  have h2 := ult_and_ne (a.ev ρ w) (b.ev ρ w)
  have h3 := slt_and_ne (a.ev ρ w) (b.ev ρ w)
  have h4 := sle_not_slt (a.ev ρ w) (b.ev ρ w)
  have h5 := slt_not_sle (a.ev ρ w) (b.ev ρ w)
  have h6 := ule_not_ult (a.ev ρ w) (b.ev ρ w)
  have h7 := ult_not_ule (a.ev ρ w) (b.ev ρ w)
  have h8 := sle_not_slt (b.ev ρ w) (a.ev ρ w)
  have h9 := ule_not_ult (b.ev ρ w) (a.ev ρ w)
  cases k <;> simp only [condSub, Cnd.ev, evCmp, subFlags, Nzcv.condHolds, E.ev, evBin, msb_getLsbD, bne]
  · rw [← h6, Bool.not_not]
  · exact h2.symm
  · rw [← h9, ← h2, Bool.not_and, Bool.not_not]
  · exact h1.symm
  · rw [h1, ← h4, Bool.not_not]
  · rw [h1]; exact h3.symm
  · rw [← h8, ← h3, h1, Bool.not_and, Bool.not_not]

theorem Fl.ev_cond (ρ : Env) (f : Fl) (hf : f.known = true) (k : Cond) :
    (f.cond k).ev ρ = Nzcv.condHolds k (f.ev ρ) := by
  induction f with
  | junk => cases hf
  | same a b => cases hf
  | sub w a b => exact ev_condSub ρ w a b k
  | add w a b =>
    simp only [Fl.cond, ev_condRaw, Fl.ev, addFlags, Cnd.ev, E.ev, evBin, evCmp, msb_getLsbD]
  | log w e =>
    simp only [Fl.cond, ev_condRaw, Fl.ev, logFlags, Cnd.ev, E.ev, evCmp, msb_getLsbD]
  | raw e =>
    simp only [Fl.cond, ev_condRaw, Fl.ev, Cnd.ev, Nzcv.ofBitVec, BitVec.getLsbD_setWidth]
    simp
  | cc c f n ih =>
    have ih := ih hf
    simp only [Fl.cond, Fl.ev]
    split
    · rename_i h
      simp only [Cnd.ev_mkOr, Cnd.ev_mkNot, ih]
      cases c.ev ρ <;> simp [h]
    · rename_i h
      simp only [Cnd.ev_mkAnd, ih]
      cases c.ev ρ <;> simp_all

end A64Run
