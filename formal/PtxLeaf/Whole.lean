import PtxLeaf.Move
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)
open Ir.Soft (fmt)

def Fmt.Known (f : Ir.Soft.Fmt) : Prop := f = fmt .f32 ∨ f = fmt .f64

theorem trunc_num {f : Ir.Soft.Fmt} {b m : Nat} {neg : Bool} {e : Int} (h : f.read b = .fin neg m e) :
    f.trunc? b = if 0 ≤ e then some (Ir.Soft.signed neg (m * 2 ^ e.toNat), true)
      else some (Ir.Soft.signed neg (m / 2 ^ (-e).toNat), m % 2 ^ (-e).toNat == 0) := by
  unfold Ir.Soft.Fmt.trunc?; rw [h]

theorem read_top {f : Ir.Soft.Fmt} (hf : Fmt.Known f) {b m : Nat} {neg : Bool} {e : Int} (h : f.read b = .fin neg m e) : m < 2 ^ f.prec := by
  have hp : 2 ^ f.prec = 2 * 2 ^ f.mant := by rcases hf with rfl | rfl <;> rfl
  have hb := Nat.mod_lt b (Nat.two_pow_pos f.mant)
  rw [hp]
  unfold Ir.Soft.Fmt.read at h
  dsimp only at h
  by_cases h1 : b / 2 ^ f.mant % 2 ^ f.ebits = f.full
  · rw [ite_eq_left h1] at h
    by_cases h2 : b % 2 ^ f.mant = 0
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h; cases h
  · rw [ite_eq_right h1] at h
    by_cases h2 : b / 2 ^ f.mant % 2 ^ f.ebits = 0
    · rw [ite_eq_left h2] at h; cases h; omega
    · rw [ite_eq_right h2] at h; cases h; omega

theorem round_num {f : Ir.Soft.Fmt} (hf : Fmt.Known f) (neg : Bool) {d L : Nat} (h1 : 2 ^ L ≤ d) (h2 : d < 2 ^ (L + 1)) (hL : L < f.prec) :
    f.read (f.round neg d 0) = .fin neg (d * 2 ^ (f.prec - 1 - L)) ((L : Int) + 1 - f.prec) := by
  have hd : d ≠ 0 := by have := Nat.two_pow_pos L; omega
  have hlog : d.log2 = L := by
    have := (Nat.log2_eq_iff hd).mpr ⟨h1, h2⟩
    exact this
  unfold Ir.Soft.Fmt.round
  rw [ite_eq_right hd, hlog]
  have b1 : 2 ^ (f.prec - 1) ≤ d * 2 ^ (f.prec - 1 - L) := by
    have : 2 ^ (f.prec - 1) = 2 ^ L * 2 ^ (f.prec - 1 - L) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]; exact Nat.mul_le_mul_right _ h1
  have b2 : d * 2 ^ (f.prec - 1 - L) < 2 ^ f.prec := by
    have : 2 ^ f.prec = 2 ^ (L + 1) * 2 ^ (f.prec - 1 - L) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]; exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
  have q1 : max (0 + ((L + 1 : Nat) : Int) - f.prec) f.low = (L : Int) + 1 - f.prec := by
    rcases hf with rfl | rfl <;> simp only [fmt, Ir.Soft.Fmt.low, Ir.Soft.Fmt.mant] at hL ⊢ <;> omega
  have q2 : (0 - ((L : Int) + 1 - f.prec)).toNat = f.prec - 1 - L := by omega
  simp only [q1]
  rw [ite_eq_left (show (L : Int) + 1 - f.prec ≤ 0 by omega), q2]
  generalize d * 2 ^ (f.prec - 1 - L) = m at *
  rw [ite_eq_right (show ¬m = 2 ^ f.prec by omega)]
  dsimp only
  rw [ite_eq_right (show ¬m < 2 ^ f.mant from Nat.not_lt.mpr b1)]
  rw [ite_eq_right (show ¬f.full ≤ ((L : Int) + 1 - f.prec - f.low + 1).toNat by
    rcases hf with rfl | rfl <;> simp only [fmt, Ir.Soft.Fmt.low, Ir.Soft.Fmt.mant, Ir.Soft.Fmt.full, Nat.reduceSub, Nat.reducePow] at hL ⊢ <;> omega)]
  generalize hb : f.sign neg + ((L : Int) + 1 - f.prec - f.low + 1).toNat * 2 ^ f.mant + (m - 2 ^ f.mant) = b
  have facts : ∃ X : Nat, b / 2 ^ f.mant % 2 ^ f.ebits = X ∧ X ≠ f.full ∧ X ≠ 0 ∧ b % 2 ^ f.mant + 2 ^ f.mant = m ∧ f.neg? b = neg ∧
      f.low + (X : Int) - 1 = (L : Int) + 1 - f.prec := by
    unfold Ir.Soft.Fmt.neg?
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases hf with rfl | rfl
    · refine ⟨L + 127, ?_⟩
      cases neg <;> simp only [fmt, Ir.Soft.Fmt.low, Ir.Soft.Fmt.mant, Ir.Soft.Fmt.full, Ir.Soft.Fmt.sign, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd,
        Bool.false_eq_true, ite_false, ite_true] at * <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (exact decide_eq_false (by omega)) | (exact decide_eq_true (by omega))
    · refine ⟨L + 1023, ?_⟩
      cases neg <;> simp only [fmt, Ir.Soft.Fmt.low, Ir.Soft.Fmt.mant, Ir.Soft.Fmt.full, Ir.Soft.Fmt.sign, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd,
        Bool.false_eq_true, ite_false, ite_true] at * <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (exact decide_eq_false (by omega)) | (exact decide_eq_true (by omega))
  obtain ⟨X, x1, x2, x3, x4, x5, x6⟩ := facts
  unfold Ir.Soft.Fmt.read
  dsimp only
  rw [ite_eq_right (by rw [x1]; exact x2), ite_eq_right (by rw [x1]; exact x3), x1, x4, x5, x6]

theorem round_whole {f : Ir.Soft.Fmt} (hf : Fmt.Known f) (neg : Bool) {d : Nat} (hd : d < 2 ^ f.prec) :
    ∃ t, f.trunc? (f.round neg d 0) = some (Ir.Soft.signed neg d, t) := by
  by_cases h0 : d = 0
  · subst h0
    unfold Ir.Soft.Fmt.round
    rw [ite_eq_left rfl]
    have hr : f.read (f.sign neg) = .fin neg 0 f.low ∧ ¬(0 : Int) ≤ f.low := by
      rcases hf with rfl | rfl <;> cases neg <;> exact ⟨rfl, by decide⟩
    rw [trunc_num hr.1, ite_eq_right hr.2, Nat.zero_div]
    exact ⟨_, rfl⟩
  · have h1 := (Nat.log2_eq_iff h0).mp rfl
    have hL : d.log2 < f.prec := by
      rcases Nat.lt_or_ge d.log2 f.prec with h | h
      · exact h
      · exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) h1.1) hd) (Nat.lt_irrefl _)
    rw [trunc_num (round_num hf neg h1.1 h1.2 hL)]
    split
    · rename_i hp
      have e1 : f.prec - 1 - d.log2 = 0 := by omega
      have e2 : ((d.log2 : Int) + 1 - f.prec).toNat = 0 := by omega
      exact ⟨true, by rw [e1, e2, Nat.pow_zero, Nat.mul_one, Nat.mul_one]⟩
    · have e2 : (-((d.log2 : Int) + 1 - f.prec)).toNat = f.prec - 1 - d.log2 := by omega
      rw [e2, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      exact ⟨_, rfl⟩

def satZ (f : Ir.Soft.Fmt) (d : Ir.IT) (a : Nat) : Int :=
  match f.read a with
  | .nan => 0
  | .inf neg => if neg then d.lo else d.hi
  | .fin neg m e => d.clamp (if 0 ≤ e then Ir.Soft.signed neg (m * 2 ^ e.toNat) else Ir.Soft.signed neg (m / 2 ^ (-e).toNat))

theorem toInt_sat {f : Ir.Soft.Fmt} (hf : Fmt.Known f) (s : Bool) (n : Nat) (nan : Int) (a : Nat) :
    Ptx.Float.toInt f .trunc s n nan a = if f.isNan a then nan else satZ f (Ir.IT.mk s n) a := by
  unfold Ptx.Float.toInt satZ Ir.Soft.Fmt.isNan
  cases h : f.read a with
  | nan => rfl
  | inf neg => rfl
  | fin neg m e =>
    simp only [Bool.false_eq_true, ite_false]
    unfold Ir.Soft.Fmt.whole
    rw [h]
    simp only
    by_cases he : 0 ≤ e
    · rw [ite_eq_left he, trunc_num h, ite_eq_left he, ite_eq_left he]; rfl
    · rw [ite_eq_right he, ite_eq_right he]
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨t, ht⟩ := round_whole hf neg (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (read_top hf h) : m / 2 ^ (-e).toNat < _)
      rw [ht]; rfl

theorem convert_sat (w : Ir.FltW) (d : Ir.IT) (a : Nat) :
    Ir.Soft.convert .sat (.flt w) (.int d) a = some (d.rep (satZ (fmt w) d a)) := by
  unfold Ir.Soft.convert satZ
  cases h : (fmt w).read a with
  | nan => simp only [Ir.Soft.Fmt.trunc?, h]; simp [Ir.IT.rep]
  | inf neg => simp only [Ir.Soft.Fmt.trunc?, h]; cases neg <;> simp
  | fin neg m e =>
    simp only [Ir.Soft.Fmt.trunc?, h]
    by_cases he : 0 ≤ e <;> simp [he]

end PtxLeaf
