import Wasm.VecLeast

set_option autoImplicit false

namespace Wasm.VecIr

open Ir (LaneOp)
open Ir.Soft (El Fmt)

def mag (f : Fmt) (a : Nat) : Nat := a % (2 ^ f.mant * 2 ^ f.ebits)
def heft (M u : Nat) : Nat := if u / M = 0 then u % M else (u % M + M) * 2 ^ (u / M - 1)
def key (f : Fmt) (a : Nat) : Int := if f.neg? a then -(mag f a : Int) else mag f a

theorem heft_lt {M u v : Nat} (hM : 0 < M) (h : u < v) : heft M u < heft M v := by
  have h1 := Nat.div_add_mod u M
  have h2 := Nat.div_add_mod v M
  have h3 := Nat.mod_lt u hM
  have h4 := Nat.mod_lt v hM
  have h5 : u / M ≤ v / M := Nat.div_le_div_right (Nat.le_of_lt h)
  unfold heft
  generalize u / M = x at *
  generalize v / M = y at *
  generalize u % M = r at *
  generalize v % M = s at *
  by_cases hxy : x = y
  · subst hxy
    have hr : r < s := by omega
    by_cases hx : x = 0
    · rw [ite_eq_left hx, ite_eq_left hx]; exact hr
    · rw [ite_eq_right hx, ite_eq_right hx]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · have hy : y ≠ 0 := by omega
    have h6 : M * 2 ^ (y - 1) ≤ (s + M) * 2 ^ (y - 1) := Nat.mul_le_mul_right _ (by omega)
    rw [ite_eq_right hy]
    refine Nat.lt_of_lt_of_le ?_ h6
    by_cases hx : x = 0
    · rw [ite_eq_left hx]
      exact Nat.lt_of_lt_of_le h3 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [ite_eq_right hx]
      have h7 : (r + M) * 2 ^ (x - 1) < (M * 2) * 2 ^ (x - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      refine Nat.lt_of_lt_of_le h7 ?_
      rw [Nat.mul_assoc, ← Nat.pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem heft_iff {M u v : Nat} (hM : 0 < M) : (heft M u < heft M v ↔ u < v) ∧ (heft M u = heft M v ↔ u = v) := by
  rcases Nat.lt_trichotomy u v with h | h | h
  · have := heft_lt hM h; constructor <;> constructor <;> intro <;> omega
  · subst h; simp
  · have := heft_lt hM h; constructor <;> constructor <;> intro <;> omega

theorem compare_same {x y p q : Int} (h1 : x < y ↔ p < q) (h2 : x = y ↔ p = q) : compare x y = compare p q := by
  show compareOfLessAndEq x y = compareOfLessAndEq p q
  unfold compareOfLessAndEq
  simp only [h1, h2]

theorem read_cases (f : Fmt) {a : Nat} (hn : f.isNan a = false) :
    (f.read a = .inf (f.neg? a) ∧ mag f a = 2 ^ f.mant * f.full) ∨
      ∃ m e, f.read a = .fin (f.neg? a) m e ∧ f.low ≤ e ∧ m * 2 ^ (e - f.low).toNat = heft (2 ^ f.mant) (mag f a) ∧ mag f a < 2 ^ f.mant * f.full := by
  have hM := Nat.two_pow_pos f.mant
  have h1 : a / 2 ^ f.mant % 2 ^ f.ebits = mag f a / 2 ^ f.mant := (Nat.mod_mul_right_div_self ..).symm
  have h2 : a % 2 ^ f.mant = mag f a % 2 ^ f.mant := (Nat.mod_mul_right_mod ..).symm
  have h3 : mag f a / 2 ^ f.mant ≤ f.full := by
    rw [← h1]
    have := Nat.mod_lt (a / 2 ^ f.mant) (Nat.two_pow_pos f.ebits)
    unfold Ir.Soft.Fmt.full; omega
  have h4 := Nat.div_add_mod (mag f a) (2 ^ f.mant)
  have h5 := Nat.mod_lt (mag f a) hM
  unfold Ir.Soft.Fmt.isNan at hn
  unfold Ir.Soft.Fmt.read at hn ⊢
  rw [h1, h2] at hn ⊢
  by_cases hf : mag f a / 2 ^ f.mant = f.full
  · simp only [hf, ite_true] at hn ⊢
    by_cases h0 : mag f a % 2 ^ f.mant = 0
    · left
      rw [ite_eq_left h0]
      refine ⟨rfl, ?_⟩
      rw [← h4, hf, h0, Nat.add_zero]
    · rw [ite_eq_right h0] at hn; cases hn
  · right
    have hlt : mag f a < 2 ^ f.mant * f.full := by
      have h6 : 2 ^ f.mant * (mag f a / 2 ^ f.mant + 1) ≤ 2 ^ f.mant * f.full := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at h6; omega
    simp only [hf, ite_false]
    by_cases h0 : mag f a / 2 ^ f.mant = 0
    · refine ⟨_, _, by rw [ite_eq_left h0], Int.le_refl _, ?_, hlt⟩
      rw [heft, ite_eq_left h0, Int.sub_self]; simp
    · refine ⟨_, _, by rw [ite_eq_right h0], by omega, ?_, hlt⟩
      rw [heft, ite_eq_right h0]
      congr 2; omega

theorem cmp_lt {x y : Int} (h : x < y) : compare x y = .lt := by
  show compareOfLessAndEq x y = _; unfold compareOfLessAndEq; rw [ite_eq_left h]
theorem cmp_eq {x y : Int} (h : x = y) : compare x y = .eq := by
  show compareOfLessAndEq x y = _; unfold compareOfLessAndEq; rw [ite_eq_right (by omega), ite_eq_left h]
theorem cmp_gt {x y : Int} (h : y < x) : compare x y = .gt := by
  show compareOfLessAndEq x y = _; unfold compareOfLessAndEq; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem order_key (f : Fmt) (hF : 0 < f.full) {a b : Nat} (ha : f.isNan a = false) (hb : f.isNan b = false) : f.order a b = some (compare (key f a) (key f b)) := by
  have hM := Nat.two_pow_pos f.mant
  have hP : 0 < 2 ^ f.mant * f.full := Nat.mul_pos hM hF
  unfold Ir.Soft.Fmt.order key
  rcases read_cases f ha with ⟨e1, h1⟩ | ⟨ma, ea, e1, l1, w1, h1⟩ <;> rcases read_cases f hb with ⟨e2, h2⟩ | ⟨mb, eb, e2, l2, w2, h2⟩
  · rw [e1, e2, h1, h2]
    generalize 2 ^ f.mant * f.full = F at *
    refine congrArg some ?_
    cases f.neg? a <;> cases f.neg? b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact (cmp_eq rfl).symm
    · exact (cmp_gt (by omega)).symm
    · exact (cmp_lt (by omega)).symm
    · exact (cmp_eq rfl).symm
  · rw [e1, e2, h1]
    generalize 2 ^ f.mant * f.full = F at *
    refine congrArg some ?_
    cases f.neg? a <;> cases f.neg? b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact (cmp_gt (by omega)).symm
    · exact (cmp_gt (by omega)).symm
    · exact (cmp_lt (by omega)).symm
    · exact (cmp_lt (by omega)).symm
  · rw [e1, e2, h2]
    generalize 2 ^ f.mant * f.full = F at *
    refine congrArg some ?_
    cases f.neg? a <;> cases f.neg? b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact (cmp_lt (by omega)).symm
    · exact (cmp_gt (by omega)).symm
    · exact (cmp_lt (by omega)).symm
    · exact (cmp_gt (by omega)).symm
  · rw [e1, e2]
    dsimp only
    have split_ : ∀ (x : Nat) (e e0 : Int), f.low ≤ e0 → e0 ≤ e → x * 2 ^ (e - e0).toNat * 2 ^ (e0 - f.low).toNat = x * 2 ^ (e - f.low).toNat := by
      intro x e e0 h3 h4
      rw [Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
    have s1 := split_ ma ea (min ea eb) (by omega) (by omega)
    have s2 := split_ mb eb (min ea eb) (by omega) (by omega)
    rw [w1] at s1
    rw [w2] at s2
    generalize ma * 2 ^ (ea - min ea eb).toNat = A at *
    generalize mb * 2 ^ (eb - min ea eb).toNat = B at *
    have hp := Nat.two_pow_pos (min ea eb - f.low).toNat
    generalize 2 ^ (min ea eb - f.low).toNat = p at *
    have g1 : A < B ↔ mag f a < mag f b := by rw [← (heft_iff (u := mag f a) (v := mag f b) hM).1, ← s1, ← s2]; exact (Nat.mul_lt_mul_right hp).symm
    have g2 : B < A ↔ mag f b < mag f a := by rw [← (heft_iff (u := mag f b) (v := mag f a) hM).1, ← s1, ← s2]; exact (Nat.mul_lt_mul_right hp).symm
    have h0 : heft (2 ^ f.mant) 0 = 0 := by unfold heft; simp
    have g3 : A = 0 ↔ mag f a = 0 := by
      rw [← (heft_iff (u := mag f a) (v := 0) hM).2, h0, ← s1]
      exact ⟨fun h => by rw [h, Nat.zero_mul], fun h => (Nat.mul_eq_zero.mp h).resolve_right (by omega)⟩
    have g4 : B = 0 ↔ mag f b = 0 := by
      rw [← (heft_iff (u := mag f b) (v := 0) hM).2, h0, ← s2]
      exact ⟨fun h => by rw [h, Nat.zero_mul], fun h => (Nat.mul_eq_zero.mp h).resolve_right (by omega)⟩
    generalize mag f a = u at *
    generalize mag f b = v at *
    clear w1 w2 s1 s2 split_ e1 e2
    refine congrArg some (compare_same ?_ ?_)
    all_goals
      unfold Ir.Soft.signed
      cases f.neg? a <;> cases f.neg? b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

def rank (f : Fmt) (a : Nat) : Int := if f.neg? a then -(2 * mag f a : Int) else 2 * mag f a + 1

theorem rank_key (f : Fmt) (a : Nat) : rank f a = 2 * key f a + (if f.neg? a then 0 else 1) := by
  unfold rank key; split <;> omega

theorem rank_inj (f : Fmt) {a b : Nat} (ha : a < 2 ^ (f.mant + f.ebits + 1)) (hb : b < 2 ^ (f.mant + f.ebits + 1)) (h : rank f a = rank f b) : a = b := by
  have full_ : ∀ x, x < 2 ^ (f.mant + f.ebits + 1) → x = mag f x + (if f.neg? x then 2 ^ (f.mant + f.ebits) else 0) := by
    intro x hx
    unfold mag Ir.Soft.Fmt.neg?
    rw [← Nat.pow_add, Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.pow_succ] at hx
    have h1 := Nat.div_add_mod x (2 ^ (f.mant + f.ebits))
    have h2 : x / 2 ^ (f.mant + f.ebits) < 2 := Nat.div_lt_of_lt_mul hx
    generalize x / 2 ^ (f.mant + f.ebits) = d at *
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp at h1 ⊢ <;> omega
  rw [full_ a ha, full_ b hb]
  unfold rank at h
  revert h
  cases f.neg? a <;> cases f.neg? b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> intro h <;> omega

theorem least_rank (f : Fmt) (hF : 0 < f.full) {a b : Nat} (ha : f.isNan a = false) (hb : f.isNan b = false) :
    (f.least a b = a ∨ f.least a b = b) ∧ rank f (f.least a b) ≤ rank f a ∧ rank f (f.least a b) ≤ rank f b := by
  unfold Ir.Soft.Fmt.least
  rw [order_key f hF ha hb]
  have ra := rank_key f a
  have rb := rank_key f b
  rcases Int.lt_trichotomy (key f a) (key f b) with h | h | h
  · rw [cmp_lt h]
    refine ⟨.inl rfl, Int.le_refl _, ?_⟩
    dsimp only; revert ra rb; cases f.neg? a <;> cases f.neg? b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> intros <;> omega
  · rw [cmp_eq h]
    dsimp only
    revert ra rb; cases f.neg? a <;> cases f.neg? b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> intros <;> refine ⟨by simp, ?_, ?_⟩ <;> omega
  · rw [cmp_gt h]
    refine ⟨.inr rfl, ?_, Int.le_refl _⟩
    dsimp only; revert ra rb; cases f.neg? a <;> cases f.neg? b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> intros <;> omega

theorem most_rank (f : Fmt) (hF : 0 < f.full) {a b : Nat} (ha : f.isNan a = false) (hb : f.isNan b = false) :
    (f.most a b = a ∨ f.most a b = b) ∧ rank f a ≤ rank f (f.most a b) ∧ rank f b ≤ rank f (f.most a b) := by
  unfold Ir.Soft.Fmt.most
  rw [order_key f hF ha hb]
  have ra := rank_key f a
  have rb := rank_key f b
  rcases Int.lt_trichotomy (key f a) (key f b) with h | h | h
  · rw [cmp_lt h]
    refine ⟨.inr rfl, ?_, Int.le_refl _⟩
    dsimp only; revert ra rb; cases f.neg? a <;> cases f.neg? b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> intros <;> omega
  · rw [cmp_eq h]
    dsimp only
    revert ra rb; cases f.neg? a <;> cases f.neg? b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> intros <;> refine ⟨by simp, ?_, ?_⟩ <;> omega
  · rw [cmp_gt h]
    refine ⟨.inl rfl, Int.le_refl _, ?_⟩
    dsimp only; revert ra rb; cases f.neg? a <;> cases f.neg? b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> intros <;> omega

theorem full_pos (t : FltTy) : 0 < t.fmt.full := by cases t <;> decide

theorem minmax_selects (t : FltTy) (less : Bool) : Selects t.fmt.isNan (fun a => if less then rank t.fmt a else -rank t.fmt a) (FltBin.eval (if less then .min else .max) t.fmt) := by
  have value : ∀ a b, t.fmt.isNan a = false → t.fmt.isNan b = false → FltBin.eval (if less then .min else .max) t.fmt a b = if less then t.fmt.least a b else t.fmt.most a b := by
    intro a b ha hb
    cases less <;> simp [FltBin.eval, Ir.Soft.Fmt.bin, ha, hb]
  refine ⟨fun a b => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_⟩
  · have J := minmax_joins t less
    have e : FltBin.eval (if less then .min else .max) t.fmt a b = t.fmt.bin (if less then .min else .max) a b := by cases less <;> rfl
    cases ha : t.fmt.isNan a
    · cases hb : t.fmt.isNan b
      · rw [value a b ha hb]
        cases less
        · rcases (most_rank t.fmt (full_pos t) ha hb).1 with h | h <;> simp [h, ha, hb]
        · rcases (least_rank t.fmt (full_pos t) ha hb).1 with h | h <;> simp [h, ha, hb]
      · rw [e]; exact J.right a b hb
    · rw [e]; exact J.left a b ha
  all_goals
    rw [value a b ha hb]
    have h1 := least_rank t.fmt (full_pos t) ha hb
    have h2 := most_rank t.fmt (full_pos t) ha hb
    cases less <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact h2.1
  · exact h1.1
  · omega
  · exact h1.2.1
  · omega
  · exact h1.2.2

section

variable {ls st : List Value} {m : Memory} {most : Nat} {t : FltTy} {pa : BitVec 32} {T : Ir.Types} {kr k : Ir.Key}

theorem reduceMinF_plain (less : Bool) {i c q a al : Nat} (hi : i ≤ 7) (hr : Ir.Soft.shape T kr = ⟨fltEl t, 1⟩) (hk : Ir.Soft.shape T k = ⟨fltEl t, 2 ^ i⟩) (hc : c < ls.length) (hq : q < ls.length)
    (hcq : c ≠ q) (hca : c ≠ a) (hqa : q ≠ a) (ha : ls[a]? = some (.i32 pa)) (hm : pa.toNat + 2 ^ i * t.shape.bytes ≤ m.size) :
    Meets most (chainCode t (if less then .min else .max) c q a al (2 ^ i - 1)) ⟨ls, st, m⟩ fun d => d.mem = m ∧ d.locals.length = ls.length ∧ ∃ y z, d.stack = t.value y :: st ∧ y < 2 ^ t.shape.bits ∧ Near t z y ∧
      Ir.Soft.lane T (if less then .vecReduceMin else .vecReduceMax) [kr, k] [.bits (m.slice pa.toNat (2 ^ i * t.shape.bytes))] = .ok (Ir.bytes t.shape.bytes z) := by
  have hp := Nat.two_pow_pos i
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ i = n + 1 := ⟨2 ^ i - 1, by omega⟩
  have hj : Joins t (FltBin.eval (if less then .min else .max) t.fmt) := by
    have h := minmax_joins t less
    cases less <;> exact h
  rw [hn] at hk hm ⊢
  rw [Nat.add_sub_cancel]
  refine (chain_meets (most := most) (st := st) (al := al) hj hc hq hcq hca hqa ha hm).imp ?_
  rintro d ⟨h1, h2, y, h3, h4, h5⟩
  let x := cell t.shape.bytes (m.slice pa.toNat ((n + 1) * t.shape.bytes))
  have hx := cell_flt t (m.slice pa.toNat ((n + 1) * t.shape.bytes))
  let f := FltBin.eval (if less then .min else .max) t.fmt
  have S := minmax_selects t less
  have hl : (List.range (n + 1)).map x = [x 0] ++ (List.range n).map fun j => x (j + 1) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  have c1 : Chosen t.fmt.isNan (fun a => if less then rank t.fmt a else -rank t.fmt a) ((List.range (n + 1)).map x) (((List.range n).map fun j => x (j + 1)).foldl f (x 0)) := by
    rw [hl]
    refine chosen_fold S _ [x 0] (x 0) ?_
    cases h : t.fmt.isNan (x 0)
    · exact .inr ⟨by simpa using h, by simp, by simp⟩
    · exact .inl ⟨⟨x 0, by simp, h⟩, h⟩
  have c2 := chosen_tree S i 7 ((List.range (n + 1)).map x) hi (by rw [List.length_map, List.length_range, hn])
  have same := chosen_same (fun u hu v hv h => by
    obtain ⟨i1, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨i2, _, rfl⟩ := List.mem_map.mp hv
    refine rank_inj t.fmt (by rw [flt_bits]; exact hx i1) (by rw [flt_bits]; exact hx i2) ?_
    cases less <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> omega) c2 c1
  refine ⟨h1, h2, y, Ir.Soft.tree f 7 ((List.range (n + 1)).map x), h3, h4, ?_, ?_⟩
  · rcases same with h | ⟨h6, h7⟩
    · rw [h]; exact h5
    · rcases h5 with h5 | ⟨_, h8⟩
      · refine .inr ⟨h6, ?_⟩
        rw [h5, nan_mod]; exact h7
      · exact .inr ⟨h6, h8⟩
  · rw [lane_reduce (f := f) (by cases less <;> rfl) hr hk, fltEl_bytes]

end

end Wasm.VecIr
