import Wasm.VecTerm

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp)
open Ir.Soft (El)

def laneTy (g : Bool) (s : Shape) : El := .int (tyOf g s.bits)

theorem laneTy_bytes (g : Bool) (s : Shape) : (laneTy g s).bytes = s.bytes := by
  cases s <;> simp [laneTy, El.bytes, tyOf, Shape.bits, Shape.bytes]

theorem flag_mask (g : Bool) (s : Shape) (p : Bool) : flag (laneTy g s) p = (Vec.mask s.bits p).toNat := by
  unfold flag
  rw [laneTy_bytes, octet_pow]
  cases p <;> simp [Vec.mask]

def top (s : Shape) : BitVec s.bits := BitVec.intMin s.bits

theorem xor_top {w : Nat} (hw : 0 < w) (a : BitVec w) : (a ^^^ BitVec.intMin w).toInt = (a.toNat : Int) - 2 ^ (w - 1) := by
  have hp : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
  have hq := Nat.two_pow_pos (w - 1)
  have ha := a.isLt
  have hm : (BitVec.intMin w).toNat = 2 ^ (w - 1) := by
    rw [BitVec.toNat_intMin]
    exact Nat.mod_eq_of_lt (by omega)
  have hx : (a ^^^ BitVec.intMin w).toNat = if a.toNat < 2 ^ (w - 1) then a.toNat + 2 ^ (w - 1) else a.toNat - 2 ^ (w - 1) := by
    rw [BitVec.toNat_xor, hm]
    split
    · rename_i h
      have e := Nat.two_pow_add_eq_or_of_lt h 1
      rw [Nat.mul_one] at e
      rw [Nat.add_comm, e]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hj : w - 1 = j
      · subst hj; simp [Nat.testBit_lt_two_pow h]
      · simp [hj]
    · rename_i h
      obtain ⟨r, hr⟩ : ∃ r, a.toNat = 2 ^ (w - 1) + r := ⟨a.toNat - 2 ^ (w - 1), by omega⟩
      have hl : r < 2 ^ (w - 1) := by omega
      have e := Nat.two_pow_add_eq_or_of_lt hl 1
      rw [Nat.mul_one] at e
      rw [hr, Nat.add_sub_cancel_left, e]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hj : w - 1 = j
      · subst hj; simp [Nat.testBit_lt_two_pow hl]
      · simp [hj]
  have hc : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by norm_cast
  rw [BitVec.toInt_eq_toNat_cond, hx, ← hc]
  split <;> split <;> omega

theorem flip_slt {w : Nat} (hw : 0 < w) (a b : BitVec w) : (a ^^^ BitVec.intMin w).slt (b ^^^ BitVec.intMin w) = a.ult b := by
  rw [BitVec.slt_eq_decide, BitVec.ult_eq_decide, xor_top hw, xor_top hw]
  exact decide_eq_decide.mpr (by omega)

theorem flip_sle {w : Nat} (hw : 0 < w) (a b : BitVec w) : (a ^^^ BitVec.intMin w).sle (b ^^^ BitVec.intMin w) = a.ule b := by
  rw [BitVec.sle_eq_decide, BitVec.ule_eq_decide, xor_top hw, xor_top hw]
  exact decide_eq_decide.mpr (by omega)

def flip (g : Bool) (a : Term) : Term := if g then a else .op2 .xor a (.const (splat .b64 (top .b64)))

theorem at_flip (g : Bool) (ρ : Nat → BitVec 128) (a : Term) {i : Nat} (hi : i < 2) :
    at_ .b64 ((flip g a).eval ρ) i = if g then at_ .b64 (a.eval ρ) i else at_ .b64 (a.eval ρ) i ^^^ BitVec.intMin Shape.b64.bits := by
  cases g
  · show at_ .b64 (a.eval ρ ^^^ splat .b64 (top .b64)) i = _
    rw [at_xor, at_splat .b64 _ hi]; rfl
  · rfl

theorem at_bin (s : Shape) (op : VecBin) (ρ : Nat → BitVec 128) (a b : Term) {i : Nat} (hi : i < s.count) :
    at_ s ((Term.op2 (.bin s op) a b).eval ρ) i = op.eval (at_ s (a.eval ρ) i) (at_ s (b.eval ρ) i) := at_of s _ hi

theorem at_rel (s : Shape) (r : IntRel) (ρ : Nat → BitVec 128) (a b : Term) {i : Nat} (hi : i < s.count) :
    at_ s ((Term.op2 (.rel s r) a b).eval ρ) i = Vec.mask _ (Vec.rel r (at_ s (a.eval ρ) i) (at_ s (b.eval ρ) i)) := at_of s _ hi

theorem at_pick (s : Shape) (ρ : Nat → BitVec 128) (a b c : Term) {i : Nat} (hi : i < s.count) {p : Bool}
    (h : at_ s (c.eval ρ) i = Vec.mask _ p) :
    at_ s ((Term.select a b c).eval ρ) i = if p then at_ s (a.eval ρ) i else at_ s (b.eval ρ) i :=
  at_select s _ _ _ hi h

def signed (r : IntRel) : IntRel :=
  match r with | .ltU => .ltS | .gtU => .gtS | .leU => .leS | .geU => .geS | r => r

def relTerm (g : Bool) (s : Shape) (r : IntRel) (a b : Term) : Term :=
  if s = .b64 ∧ g = false ∧ r ≠ .eq ∧ r ≠ .ne then .op2 (.rel .b64 (signed r)) (flip false a) (flip false b) else .op2 (.rel s r) a b

theorem relTerm_at (g : Bool) (s : Shape) {o : Ir.Total} {r : IntRel} (h : relOf g o = some r) (ρ : Nat → BitVec 128) (a b : Term)
    {i : Nat} (hi : i < s.count) :
    at_ s ((relTerm g s r a b).eval ρ) i = Vec.mask _ (Vec.rel r (at_ s (a.eval ρ) i) (at_ s (b.eval ρ) i)) := by
  unfold relTerm
  split
  · rename_i hc
    obtain ⟨rfl, rfl, h1, h2⟩ := hc
    rw [at_rel .b64 _ ρ _ _ hi, at_flip false ρ a hi, at_flip false ρ b hi]
    congr 1
    cases o <;> simp only [relOf] at h <;> first | contradiction | skip
    all_goals
      cases h
      first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact flip_slt (Shape.pos .b64) _ _
        | exact flip_sle (Shape.pos .b64) _ _
  · exact at_rel s _ ρ _ _ hi

def minMax (g : Bool) (s : Shape) (less : Bool) (a b : Term) : Term :=
  if s = .b64 then .select a b (.op2 (.rel .b64 (if less then .ltS else .gtS)) (flip g a) (flip g b))
  else .op2 (.bin s (if less then (if g then .minS else .minU) else if g then .maxS else .maxU)) a b

theorem minMax_at (g : Bool) (s : Shape) (less : Bool) (ρ : Nat → BitVec 128) (a b : Term) {i : Nat} (hi : i < s.count) :
    at_ s ((minMax g s less a b).eval ρ) i =
      (if less then (if g then VecBin.minS else .minU) else if g then .maxS else .maxU).eval (at_ s (a.eval ρ) i) (at_ s (b.eval ρ) i) := by
  unfold minMax
  split
  · rename_i hs
    subst hs
    rw [at_pick .b64 ρ a b _ hi (at_rel .b64 _ ρ _ _ hi), at_flip g ρ a hi, at_flip g ρ b hi]
    cases less <;> cases g <;> simp only [ite_true, ite_false, Bool.false_eq_true, Vec.rel, VecBin.eval]
    · rw [flip_slt (Shape.pos .b64)]
    · rw [flip_slt (Shape.pos .b64)]
  · exact at_bin s _ ρ _ _ hi

section

variable {T : Ir.Types} {kr k : Ir.Key} {g h : Bool} {s : Shape}

theorem int2 {o : LaneOp} {f : Nat → Nat → Nat} (hf : cell2 (laneTy g s) (laneTy h s) o = some f)
    (hr : Ir.Soft.shape T kr = ⟨laneTy h s, s.count⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) {a b v : BitVec 128}
    (e : ∀ i, i < s.count → f (at_ s a i).toNat (at_ s b i).toNat = (at_ s v i).toNat) :
    Ir.Soft.lane T o [kr, k, k] [.bits (bytesOf a), .bits (bytesOf b)] = .ok (bytesOf v) :=
  pair2 hf hr hk hk (laneTy_bytes h s) (laneTy_bytes g s) e

theorem int1 {o : LaneOp} {f : Nat → Nat} (hf : cell1 (laneTy g s) (laneTy h s) o = some f)
    (hr : Ir.Soft.shape T kr = ⟨laneTy h s, s.count⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) {a v : BitVec 128}
    (e : ∀ i, i < s.count → f (at_ s a i).toNat = (at_ s v i).toNat) :
    Ir.Soft.lane T o [kr, k] [.bits (bytesOf a)] = .ok (bytesOf v) :=
  pair1 hf hr hk (laneTy_bytes h s) (laneTy_bytes g s) e

def easy (g : Bool) (s : Shape) : LaneOp → Option Term
  | .vecAddWrap => some (.op2 (.bin s .add) (.arg 0) (.arg 1))
  | .vecSubWrap => some (.op2 (.bin s .sub) (.arg 0) (.arg 1))
  | .vecMulWrap => if s = .b8 then none else some (.op2 (.bin s .mul) (.arg 0) (.arg 1))
  | .vecAddSat => if s = .b8 ∨ s = .b16 then some (.op2 (.bin s (if g then .addSatS else .addSatU)) (.arg 0) (.arg 1)) else none
  | .vecSubSat => if s = .b8 ∨ s = .b16 then some (.op2 (.bin s (if g then .subSatS else .subSatU)) (.arg 0) (.arg 1)) else none
  | .vecAnd => some (.op2 .and (.arg 0) (.arg 1))
  | .vecOr => some (.op2 .or (.arg 0) (.arg 1))
  | .vecXor => some (.op2 .xor (.arg 0) (.arg 1))
  | .vecAndnot => some (.op2 .andnot (.arg 0) (.arg 1))
  | .vecMin => some (minMax g s true (.arg 0) (.arg 1))
  | .vecMax => some (minMax g s false (.arg 0) (.arg 1))
  | _ => none

def two (a b : BitVec 128) : Nat → BitVec 128 | 0 => a | _ => b

theorem easy_sound {o : LaneOp} {t : Term} (ho : easy g s o = some t) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩)
    (a b : BitVec 128) :
    Ir.Soft.lane T o [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)] = .ok (bytesOf (t.eval (two a b))) := by
  cases o <;> simp only [easy] at ho <;> first | contradiction | skip
  case vecAddWrap =>
    cases ho
    refine int2 rfl hk hk fun i hi => ?_
    rw [laneTy, total_add s.pos]
    rw [at_bin s _ _ _ _ hi]; rfl
  case vecSubWrap =>
    cases ho
    refine int2 rfl hk hk fun i hi => ?_
    rw [laneTy, total_sub s.pos]
    rw [at_bin s _ _ _ _ hi]; rfl
  case vecMulWrap =>
    split at ho
    · contradiction
    · cases ho
      refine int2 rfl hk hk fun i hi => ?_
      rw [laneTy, total_mul s.pos]
      rw [at_bin s _ _ _ _ hi]; rfl
  case vecAddSat =>
    split at ho
    · cases ho
      refine int2 rfl hk hk fun i hi => ?_
      rw [laneTy, total_addSat s.pos]
      rw [at_bin s _ _ _ _ hi]; rfl
    · contradiction
  case vecSubSat =>
    split at ho
    · cases ho
      refine int2 rfl hk hk fun i hi => ?_
      rw [laneTy, total_subSat s.pos]
      rw [at_bin s _ _ _ _ hi]; rfl
    · contradiction
  case vecAnd =>
    cases ho
    refine int2 rfl hk hk fun i hi => ?_
    rw [laneTy, total_and s.pos]
    exact congrArg _ (at_and s a b i).symm
  case vecOr =>
    cases ho
    refine int2 rfl hk hk fun i hi => ?_
    rw [laneTy, total_or s.pos]
    exact congrArg _ (at_or s a b i).symm
  case vecXor =>
    cases ho
    refine int2 rfl hk hk fun i hi => ?_
    rw [laneTy, total_xor s.pos]
    exact congrArg _ (at_xor s a b i).symm
  case vecAndnot =>
    cases ho
    refine int2 rfl hk hk fun i hi => ?_
    rw [laneTy, show (0 : Nat) = (0 : BitVec s.bits).toNat by simp, total_not s.pos, total_and s.pos, ← at_not s b hi, ← at_and]
    rfl
  case vecMin =>
    cases ho
    refine int2 rfl hk hk fun i hi => ?_
    rw [laneTy, least_of s.pos, minMax_at g s true _ _ _ hi]
    rfl
  case vecMax =>
    cases ho
    refine int2 rfl hk hk fun i hi => ?_
    rw [laneTy, most_of s.pos, minMax_at g s false _ _ _ hi]
    rfl

def cmpOf : LaneOp → Option Ir.Total
  | .vecEq => some .eq | .vecNe => some .ne | .vecLt => some .lt | .vecLe => some .le | .vecGt => some .gt | .vecGe => some .ge
  | _ => none

theorem cmp_sound {o : LaneOp} {c : Ir.Total} {r : IntRel} (ho : cmpOf o = some c) (hr : relOf g c = some r)
    (hm : Ir.Soft.shape T kr = ⟨laneTy false s, s.count⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a b : BitVec 128) :
    Ir.Soft.lane T o [kr, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((relTerm g s r (.arg 0) (.arg 1)).eval (two a b))) := by
  cases o <;> simp only [cmpOf] at ho <;> first | contradiction | skip
  all_goals
    cases ho
    refine int2 rfl hm hk fun i hi => ?_
    rw [relTerm_at g s hr _ _ _ hi, flag_mask, laneTy, total_rel s.pos g hr]
    rfl

end

end Wasm.VecIr
