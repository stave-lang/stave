import Wasm.VecCarry

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

def Mask (s : Shape) (m : BitVec 128) (p : Nat → Bool) : Prop := ∀ i, i < s.count → at_ s m i = Vec.mask _ (p i)

theorem mask_ne (s : Shape) (p : Bool) : ((Vec.mask s.bits p).toNat != 0) = p := by cases s <;> cases p <;> rfl

theorem mask_msb (s : Shape) (p : Bool) : (Vec.mask s.bits p).msb = p := by cases s <;> cases p <;> rfl

theorem Mask.rel {s : Shape} {r : IntRel} {ρ : Nat → BitVec 128} {a b : Term} :
    Mask s ((Term.op2 (.rel s r) a b).eval ρ) fun i => Vec.rel r (at_ s (a.eval ρ) i) (at_ s (b.eval ρ) i) := fun _ hi => at_rel s r ρ a b hi

theorem Mask.cmp {g : Bool} {s : Shape} {o : Ir.Total} {r : IntRel} (h : relOf g o = some r) {ρ : Nat → BitVec 128} {a b : Term} :
    Mask s ((relTerm g s r a b).eval ρ) fun i => Vec.rel r (at_ s (a.eval ρ) i) (at_ s (b.eval ρ) i) := fun _ hi => relTerm_at g s h ρ a b hi

theorem mask_and (w : Nat) (p q : Bool) : Vec.mask w p &&& Vec.mask w q = Vec.mask w (p && q) := by cases p <;> cases q <;> simp [Vec.mask]
theorem mask_or (w : Nat) (p q : Bool) : Vec.mask w p ||| Vec.mask w q = Vec.mask w (p || q) := by cases p <;> cases q <;> simp [Vec.mask]
theorem mask_xor (w : Nat) (p q : Bool) : Vec.mask w p ^^^ Vec.mask w q = Vec.mask w (p != q) := by cases p <;> cases q <;> simp [Vec.mask]
theorem mask_not (w : Nat) (p : Bool) : ~~~(Vec.mask w p) = Vec.mask w (!p) := by cases p <;> simp [Vec.mask]

section

variable {s : Shape} {a b m : BitVec 128} {p q : Nat → Bool}

theorem Mask.and (ha : Mask s a p) (hb : Mask s b q) : Mask s (a &&& b) fun i => p i && q i := fun i hi => by
  rw [at_and, ha i hi, hb i hi, mask_and]
theorem Mask.or (ha : Mask s a p) (hb : Mask s b q) : Mask s (a ||| b) fun i => p i || q i := fun i hi => by
  rw [at_or, ha i hi, hb i hi, mask_or]
theorem Mask.xor (ha : Mask s a p) (hb : Mask s b q) : Mask s (a ^^^ b) fun i => p i != q i := fun i hi => by
  rw [at_xor, ha i hi, hb i hi, mask_xor]
theorem Mask.not (ha : Mask s a p) : Mask s (~~~a) fun i => !p i := fun i hi => by rw [at_not s a hi, ha i hi, mask_not]
theorem Mask.all : Mask s (BitVec.allOnes 128) fun _ => true := fun i hi => by
  have h : at_ s (~~~(0 : BitVec 128)) i = ~~~(at_ s 0 i) := at_not s 0 hi
  have h0 : at_ s (0 : BitVec 128) i = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [at_bit]; simp
  rw [h0] at h
  simpa [Vec.mask] using h
theorem Mask.none : Mask s 0 fun _ => false := fun i hi => by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [at_bit]; simp [Vec.mask]

end

section

variable {T : Ir.Types} {kr k ka kb : Ir.Key} {g : Bool} {s : Shape} {a b m : BitVec 128} {p q : Nat → Bool}

theorem maskAnd_sound (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (ha : Mask s a p) (hb : Mask s b q) :
    Ir.Soft.lane T .maskAnd [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)] = .ok (bytesOf ((Term.op2 .and (.arg 0) (.arg 1)).eval (two a b))) := by
  refine int2 rfl hk hk fun i hi => ?_
  rw [flag_mask, ha i hi, hb i hi, mask_ne, mask_ne]
  exact congrArg _ (ha.and hb i hi).symm

theorem maskOr_sound (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (ha : Mask s a p) (hb : Mask s b q) :
    Ir.Soft.lane T .maskOr [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)] = .ok (bytesOf ((Term.op2 .or (.arg 0) (.arg 1)).eval (two a b))) := by
  refine int2 rfl hk hk fun i hi => ?_
  rw [flag_mask, ha i hi, hb i hi, mask_ne, mask_ne]
  exact congrArg _ (ha.or hb i hi).symm

theorem maskXor_sound (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (ha : Mask s a p) (hb : Mask s b q) :
    Ir.Soft.lane T .maskXor [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)] = .ok (bytesOf ((Term.op2 .xor (.arg 0) (.arg 1)).eval (two a b))) := by
  refine int2 rfl hk hk fun i hi => ?_
  rw [flag_mask, ha i hi, hb i hi, mask_ne, mask_ne]
  exact congrArg _ (ha.xor hb i hi).symm

theorem maskNot_sound (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (ha : Mask s a p) :
    Ir.Soft.lane T .maskNot [k, k] [.bits (bytesOf a)] = .ok (bytesOf ((Term.op1 .not (.arg 0)).eval (two a a))) := by
  refine int1 rfl hk hk fun i hi => ?_
  rw [flag_mask, ha i hi, mask_ne]
  exact congrArg _ (ha.not i hi).symm

theorem maskToVec_sound {h : Bool} {o : LaneOp} (ho : o = .maskToVec ∨ o = .maskRewiden) (hr : Ir.Soft.shape T kr = ⟨laneTy h s, s.count⟩)
    (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (ha : Mask s a p) :
    Ir.Soft.lane T o [kr, k] [.bits (bytesOf a)] = .ok (bytesOf a) := by
  rcases ho with rfl | rfl
  all_goals
    refine int1 rfl hr hk fun i hi => ?_
    rw [flag_mask, ha i hi, mask_ne]

theorem maskAll_sound (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) : Ir.Soft.lane T .maskAll [k] [] = .ok (bytesOf (BitVec.allOnes 128)) := by
  rw [lane_maskAll hk, laneTy_bytes]
  refine congrArg _ (row_of s fun i hi => ?_)
  rw [flag_mask, Mask.all i hi]

theorem maskNone_sound (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) : Ir.Soft.lane T .maskNone [k] [] = .ok (bytesOf 0) := by
  rw [lane_maskNone hk, laneTy_bytes]
  refine congrArg _ (row_of s fun i hi => ?_)
  rw [flag_mask, Mask.none i hi]

theorem select_sound {e : El} (he : e.bytes = s.bytes) (hr : Ir.Soft.shape T kr = ⟨e, s.count⟩) (hm : Ir.Soft.shape T ka = ⟨laneTy g s, s.count⟩)
    (hb : Ir.Soft.shape T kb = ⟨e, s.count⟩) (h : Mask s m p) :
    Ir.Soft.lane T .maskSelect [kr, ka, kb, kb] [.bits (bytesOf m), .bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((a &&& m) ||| (b &&& ~~~m))) := by
  rw [lane_select hr hm hb, laneTy_bytes, he]
  refine congrArg _ (row_of s fun i hi => ?_)
  rw [cell_of s m hi, cell_of s a hi, cell_of s b hi, h i hi, mask_ne, at_select s a b m hi (h i hi)]
  split <;> rfl

theorem select_flag (m : BitVec 128) : ((BitVec.allOnes 128 &&& m) ||| ((0 : BitVec 128) &&& ~~~m)) = m ∧
    (((0 : BitVec 128) &&& m) ||| (BitVec.allOnes 128 &&& ~~~m)) = ~~~m := by
  constructor
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.ofNat_eq_ofNat, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and,
      Bool.false_and, Bool.or_false, Bool.false_or]

theorem ofBits_lt (bs : List Bool) : Ir.ofBits bs < 2 ^ bs.length := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_ofBits, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; rfl

theorem bitmask_word (h : Mask s m p) : (VecOp.bitmask s).test m = some (BitVec.ofNat 32 (Ir.ofBits ((List.range s.count).map p))) := by
  show some _ = some _
  rw [map_range_congr fun i hi => by rw [h i hi, mask_msb]]

theorem toBits_sound {er : El} (hr : Ir.Soft.shape T kr = ⟨er, 1⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (h : Mask s m p) :
    ∃ r, (VecOp.bitmask s).test m = some r ∧ Ir.Soft.lane T .maskToBits [kr, k] [.bits (bytesOf m)] = .ok (Ir.bytes er.bytes r.toNat) := by
  refine ⟨_, bitmask_word h, ?_⟩
  rw [lane_toBits hr hk, laneTy_bytes, map_range_congr (g := p) fun i hi => by rw [cell_of s m hi, h i hi, mask_ne]]
  have hl := ofBits_lt ((List.range s.count).map p)
  rw [List.length_map, List.length_range] at hl
  have h2 : 2 ^ s.count ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by cases s <;> decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

def ramp (s : Shape) : BitVec 128 := of s fun i => BitVec.ofNat _ i

theorem count_fits (s : Shape) : s.count < 2 ^ s.bits := by cases s <;> decide

theorem firstN_sound (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (n : Nat) :
    Ir.Soft.lane T .maskFirstN [k, ka] [.int n] =
      .ok (bytesOf ((Term.op2 (.rel s .gtU) (.const (splat s (BitVec.ofNat _ (min n s.count)))) (.const (ramp s))).eval (two 0 0))) := by
  rw [lane_firstN hk, laneTy_bytes]
  refine congrArg _ (row_of s fun i hi => ?_)
  have h := count_fits s
  rw [flag_mask, at_rel s _ _ _ _ hi, at_constT s _ _ hi, show (Term.const (ramp s)).eval (two 0 0) = ramp s from rfl, ramp, at_of s _ hi]
  congr 2
  show decide _ = (BitVec.ult _ _)
  rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact decide_eq_decide.mpr (by omega)

end

end Wasm.VecIr
