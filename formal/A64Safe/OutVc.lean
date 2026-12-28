import A64Run.OutSound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

abbrev Bufs := List (BitVec 64 × Nat)

def InBufs (k : Nat) (a : BitVec 64) : Bufs → Prop
  | [] => False
  | b :: t => (a - b.1).toNat + k ≤ b.2 ∨ InBufs k a t

def Covers (B : Bufs) (M : Mem) : Prop := ∀ b, b ∈ B → ∀ x : BitVec 64, (x - b.1).toNat < b.2 → (M x).isSome = true

def bias : Width → Nat
  | .w => 2 ^ 31
  | .x => 2 ^ 63

theorem slt32 (a b : BitVec 32) : (a.toNat + 2 ^ 31) % (2 * 2 ^ 31) < (b.toNat + 2 ^ 31) % (2 * 2 ^ 31) ↔ a.toInt < b.toInt := by
  have h1 := a.isLt
  have h2 := b.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> omega

theorem slt64 (a b : BitVec 64) : (a.toNat + 2 ^ 63) % (2 * 2 ^ 63) < (b.toNat + 2 ^ 63) % (2 * 2 ^ 63) ↔ a.toInt < b.toInt := by
  have h1 := a.isLt
  have h2 := b.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> omega

theorem slt_iff (w : Width) (a b : BitVec w.bits) :
    (a.toNat + bias w) % (2 * bias w) < (b.toNat + bias w) % (2 * bias w) ↔ a.toInt < b.toInt :=
  match w, a, b with
  | .w, a, b => slt32 a b
  | .x, a, b => slt64 a b

theorem sle_iff (w : Width) (a b : BitVec w.bits) :
    (a.toNat + bias w) % (2 * bias w) ≤ (b.toNat + bias w) % (2 * bias w) ↔ a.toInt ≤ b.toInt := by
  have := slt_iff w b a
  omega

def CndP (ρ : Env) : Cnd → Prop
  | .tt => True
  | .ff => False
  | .cmp .eq w a b => a.ev ρ w = b.ev ρ w
  | .cmp .ne w a b => ¬ a.ev ρ w = b.ev ρ w
  | .cmp .ult w a b => (a.ev ρ w).toNat < (b.ev ρ w).toNat
  | .cmp .ule w a b => (a.ev ρ w).toNat ≤ (b.ev ρ w).toNat
  | .cmp .slt w a b => ((a.ev ρ w).toNat + bias w) % (2 * bias w) < ((b.ev ρ w).toNat + bias w) % (2 * bias w)
  | .cmp .sle w a b => ((a.ev ρ w).toNat + bias w) % (2 * bias w) ≤ ((b.ev ρ w).toNat + bias w) % (2 * bias w)
  | .bit w a k => (a.ev ρ w).getLsbD k = true
  | .carry w a b => 2 ^ w.bits ≤ (a.ev ρ w).toNat + (b.ev ρ w).toNat
  | .addOv w a b => BitVec.saddOverflow (a.ev ρ w) (b.ev ρ w) = true
  | .subOv w a b => BitVec.ssubOverflow (a.ev ρ w) (b.ev ρ w) = true
  | .not c => ¬ CndP ρ c
  | .and a b => CndP ρ a ∧ CndP ρ b
  | .or a b => CndP ρ a ∨ CndP ρ b

theorem cnd_iff (ρ : Env) (c : Cnd) : CndP ρ c ↔ c.ev ρ = true := by
  induction c with
  | tt => simp [CndP, Cnd.ev]
  | ff => simp [CndP, Cnd.ev]
  | cmp o w a b =>
    cases o <;> simp [CndP, Cnd.ev, evCmp, BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, slt_iff, sle_iff]
  | bit w a k => rfl
  | carry w a b => simp [CndP, Cnd.ev, BitVec.uaddOverflow]
  | addOv w a b => rfl
  | subOv w a b => rfl
  | not c ih => simp [CndP, Cnd.ev, ih]
  | and a b iha ihb => simp [CndP, Cnd.ev, iha, ihb]
  | or a b iha ihb => simp [CndP, Cnd.ev, iha, ihb]

theorem cnd_not (ρ : Env) (c : Cnd) (h : c.ev ρ = false) : ¬ CndP ρ c := by
  rw [cnd_iff, h]
  exact Bool.false_ne_true

def RhsP (ρ : Env) (w : Width) (v : BitVec w.bits) (k : Prop) : Rhs → Prop
  | .val e => v = e.ev ρ w → k
  | .sel c a b => (CndP ρ c → v = a.ev ρ w) → (¬ CndP ρ c → v = b.ev ρ w) → k

theorem rhs_use {ρ : Env} {w : Width} {k : Prop} {r : Rhs} (h : RhsP ρ w (r.ev ρ w) k r) : k := by
  cases r with
  | val e => exact h rfl
  | sel c a b =>
    refine h (fun hc => ?_) (fun hc => ?_)
    · show (if c.ev ρ then _ else _) = _
      rw [ite_eq_left ((cnd_iff ρ c).1 hc)]
    · show (if c.ev ρ then _ else _) = _
      rw [ite_eq_right (fun h => hc ((cnd_iff ρ c).2 h))]

def topOf (l : Pull) : Nat := 2 ^ (8 * l.mw.bytes)

def FitsP (l : Pull) (v : Nat) (k : Prop) : Prop :=
  match l.sg with
  | true => k
  | false => v < topOf l → k

abbrev Fields := List (BitVec 64 × BitVec 64)

def FieldsHold (F : Fields) (M : Mem) : Prop :=
  ∀ p, p ∈ F → dwordAt M p.1 = some p.2

def Apart (mw : MemWidth) (a : BitVec 64) (p : BitVec 64) : Prop :=
  ∀ i, i < mw.bytes → ∀ j, j < 8 → a + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j

def ApartFields (mw : MemWidth) (a : BitVec 64) (F : Fields) : Prop :=
  ∀ p, p ∈ F → Apart mw a p.1

def FieldEq (F : Fields) (a : BitVec 64) (v : BitVec 64) : Prop :=
  ∀ p, p ∈ F → a = p.1 → v = p.2

def LoadFieldP (F : Fields) (l : Pull) (a : BitVec 64) {w : Width} (v : BitVec w.bits) (k : Prop) : Prop :=
  match F, l, w with
  | [], _, _ => k
  | _, ⟨.x, false, .x⟩, .x => FieldEq F a v → k
  | _, _, _ => k

def StoreFieldP (F : Fields) (mw : MemWidth) (a : BitVec 64) (k : Prop) : Prop :=
  match F with
  | [] => k
  | _ => ApartFields mw a F ∧ k

def MovesP (B : Bufs) (K : Nat → Env → Prop) (l : List Move) (n : Nat) (ρ : Env) (F : Fields := []) : Prop :=
  match l with
  | [] => K n ρ
  | .bind w r :: t => ∀ v : BitVec w.bits, RhsP ρ w v (MovesP B K t (n + 1) (ρ.set n (Val.mk w v)) F) r
  | .load _ l a :: t => InBufs l.mw.bytes (a.ev ρ .x) B ∧
      ∀ v : BitVec l.wd.bits, LoadFieldP F l (a.ev ρ .x) v (FitsP l v.toNat (MovesP B K t (n + 1) (ρ.set n (Val.mk l.wd v)) F))
  | .store _ mw a _ _ :: t => InBufs mw.bytes (a.ev ρ .x) B ∧ StoreFieldP F mw (a.ev ρ .x) (MovesP B K t n ρ F)
  | .ask _ _ :: t =>
    match F with
    | [] => ∀ v d : BitVec 64, MovesP B K t (n + 2) ((ρ.set n (.x v)).set (n + 1) (.x d)) []
    | _ => False
  | .fop w _ _ :: t => ∀ v : BitVec w.bits, MovesP B K t (n + 1) (ρ.set n (Val.mk w v)) F

def BodyP (B : Bufs) (I : Nat → List Val → Prop) (p : Prog) (n : Nat) (ρ : Env) (F : Fields := []) : Prop :=
  match p with
  | .ret _ => True
  | .bind w r k => ∀ v : BitVec w.bits, RhsP ρ w v (BodyP B I k (n + 1) (ρ.set n (Val.mk w v)) F) r
  | .ite c t f => (CndP ρ c → BodyP B I t n ρ F) ∧ (¬ CndP ρ c → BodyP B I f n ρ F)
  | .jump h as => I h (argVals ρ as)
  | .callT w _ _ k => ∀ v : BitVec w.bits, BodyP B I k (n + 1) (ρ.set n (Val.mk w v)) F
  | .callP w g as k =>
    match Nat.blt g outBase, as with
    | true, _ => ∀ v : BitVec w.bits, BodyP B I k (n + 1) (ρ.set n (Val.mk w v)) F
    | false, (.x, a) :: _ => InBufs (pullOf w (g - outBase)).mw.bytes (a.ev ρ .x) B ∧
        ∀ v : BitVec w.bits, LoadFieldP F (pullOf w (g - outBase)) (a.ev ρ .x) v
          (FitsP (pullOf w (g - outBase)) v.toNat (BodyP B I k (n + 1) (ρ.set n (Val.mk w v)) F))
    | false, _ => False
  | .load w _ k => ∀ v : BitVec w.bits, BodyP B I k (n + 1) (ρ.set n (Val.mk w v)) F
  | .store _ _ _ _ k => BodyP B I k n ρ F

def BlkP (B : Bufs) (I : Nat → List Val → Prop) (b : Blk) (as : List Val) (F : Fields := []) : Prop :=
  MovesP B (fun n ρ => BodyP B I b.body n ρ F) b.moves as.length (envOf as) F

end A64Safe
