import Wasm.VecFloat

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

theorem nan_iff (f : Ir.Soft.Fmt) (b : Nat) :
    f.isNan b = (decide (b / 2 ^ f.mant % 2 ^ f.ebits = f.full) && !decide (b % 2 ^ f.mant = 0)) := by
  unfold Ir.Soft.Fmt.isNan Ir.Soft.Fmt.read
  by_cases h1 : b / 2 ^ f.mant % 2 ^ f.ebits = f.full
  · by_cases h2 : b % 2 ^ f.mant = 0 <;> simp [h1, h2]
  · simp only [h1, ite_false, decide_false, Bool.false_and]
    split <;> rename_i h <;> first | rfl | (split at h <;> cases h)

theorem nan_quiet (f : Ir.Soft.Fmt) (hm : 0 < f.mant) (b : Nat) (h : b / 2 ^ f.mant % 2 ^ f.ebits = f.full) : f.isNan (f.quiet b) = true := by
  have h1 : (b ||| 2 ^ (f.mant - 1)) / 2 ^ f.mant = b / 2 ^ f.mant := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_two_pow]
    simp [show ¬ f.mant - 1 = i + f.mant by omega]
  have h2 : (b ||| 2 ^ (f.mant - 1)) % 2 ^ f.mant ≠ 0 := by
    intro h0
    have h3 := congrArg (fun n => n.testBit (f.mant - 1)) h0
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true, Nat.zero_testBit,
      show f.mant - 1 < f.mant by omega, decide_true, Bool.and_self] at h3
    exact Bool.noConfusion h3
  rw [nan_iff, Ir.Soft.Fmt.quiet, h1, decide_eq_true h, decide_eq_false h2]; rfl

theorem nan_quiet_of (f : Ir.Soft.Fmt) (hm : 0 < f.mant) {b : Nat} (h : f.isNan b = true) : f.isNan (f.quiet b) = true := by
  rw [nan_iff, Bool.and_eq_true, decide_eq_true_eq] at h
  exact nan_quiet f hm b h.1

theorem mant_pos (t : FltTy) : 0 < t.fmt.mant := by cases t <;> decide

theorem nan_nan (t : FltTy) : t.fmt.isNan t.fmt.nan = true := by cases t <;> decide

theorem nan_pick (t : FltTy) (a b : Nat) : t.fmt.isNan (t.fmt.pick a b) = true := by
  unfold Ir.Soft.Fmt.pick
  split
  · exact nan_quiet_of _ (mant_pos t) (by assumption)
  · split
    · exact nan_quiet_of _ (mant_pos t) (by assumption)
    · exact nan_nan t

theorem nan_read (f : Ir.Soft.Fmt) (a : Nat) : f.isNan a = true ↔ f.read a = .nan := by
  unfold Ir.Soft.Fmt.isNan
  cases f.read a <;> simp

structure Joins (t : FltTy) (f : Nat → Nat → Nat) : Prop where
  low : ∀ x y, f (x % 2 ^ t.shape.bits) (y % 2 ^ t.shape.bits) % 2 ^ t.shape.bits = f x y % 2 ^ t.shape.bits
  left : ∀ x y, t.fmt.isNan x = true → t.fmt.isNan (f x y) = true
  right : ∀ x y, t.fmt.isNan y = true → t.fmt.isNan (f x y) = true

theorem quiet_mod (t : FltTy) (x : Nat) : t.fmt.quiet (x % 2 ^ t.shape.bits) % 2 ^ t.shape.bits = t.fmt.quiet x % 2 ^ t.shape.bits := by
  unfold Ir.Soft.Fmt.quiet
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or]
  cases decide (i < t.shape.bits) <;> simp

theorem pick_mod (t : FltTy) (x y : Nat) :
    t.fmt.pick (x % 2 ^ t.shape.bits) (y % 2 ^ t.shape.bits) % 2 ^ t.shape.bits = t.fmt.pick x y % 2 ^ t.shape.bits := by
  unfold Ir.Soft.Fmt.pick
  rw [nan_mod, nan_mod]
  split
  · exact quiet_mod t x
  · split
    · exact quiet_mod t y
    · rfl

theorem add_joins (t : FltTy) : Joins t t.fmt.add where
  low x y := by
    unfold Ir.Soft.Fmt.add
    rw [read_mod t.fmt (flt_bits t), read_mod t.fmt (flt_bits t)]
    split
    · exact pick_mod t x y
    · exact pick_mod t x y
    · split
      · exact Nat.mod_mod _ _
      · rfl
    · exact Nat.mod_mod _ _
    · exact Nat.mod_mod _ _
    · rfl
  left x y h := by
    unfold Ir.Soft.Fmt.add
    rw [(nan_read _ _).mp h]
    exact nan_pick t x y
  right x y h := by
    unfold Ir.Soft.Fmt.add
    rw [(nan_read _ _).mp h]
    cases t.fmt.read x <;> exact nan_pick t x y

theorem order_mod (t : FltTy) (x y : Nat) : t.fmt.order (x % 2 ^ t.shape.bits) (y % 2 ^ t.shape.bits) = t.fmt.order x y := by
  unfold Ir.Soft.Fmt.order
  rw [read_mod t.fmt (flt_bits t), read_mod t.fmt (flt_bits t)]

theorem neg_mod (t : FltTy) (x : Nat) : t.fmt.neg? (x % 2 ^ t.shape.bits) = t.fmt.neg? x := by
  unfold Ir.Soft.Fmt.neg?
  rw [Nat.testBit_mod_two_pow, decide_eq_true (by have := flt_bits t; omega), Bool.true_and]

theorem least_mod (t : FltTy) (x y : Nat) :
    t.fmt.least (x % 2 ^ t.shape.bits) (y % 2 ^ t.shape.bits) % 2 ^ t.shape.bits = t.fmt.least x y % 2 ^ t.shape.bits := by
  unfold Ir.Soft.Fmt.least
  rw [order_mod, neg_mod]
  split
  · exact Nat.mod_mod _ _
  · exact Nat.mod_mod _ _
  · split <;> exact Nat.mod_mod _ _

theorem most_mod (t : FltTy) (x y : Nat) :
    t.fmt.most (x % 2 ^ t.shape.bits) (y % 2 ^ t.shape.bits) % 2 ^ t.shape.bits = t.fmt.most x y % 2 ^ t.shape.bits := by
  unfold Ir.Soft.Fmt.most
  rw [order_mod, neg_mod]
  split
  · exact Nat.mod_mod _ _
  · exact Nat.mod_mod _ _
  · split <;> exact Nat.mod_mod _ _

theorem minmax_joins (t : FltTy) (less : Bool) : Joins t (t.fmt.bin (if less then .min else .max)) where
  low x y := by
    cases less <;> simp only [Bool.false_eq_true, ite_false, ite_true, Ir.Soft.Fmt.bin, nan_mod] <;> split
    · exact pick_mod t x y
    · exact most_mod t x y
    · exact pick_mod t x y
    · exact least_mod t x y
  left x y h := by
    cases less <;> simp only [Bool.false_eq_true, ite_false, ite_true, Ir.Soft.Fmt.bin, h, Bool.true_or] <;> exact nan_pick t x y
  right x y h := by
    cases less <;> simp only [Bool.false_eq_true, ite_false, ite_true, Ir.Soft.Fmt.bin, h, Bool.or_true] <;> exact nan_pick t x y

theorem near_nan {t : FltTy} {x y : Nat} (h : Near t x y) (hx : t.fmt.isNan x = true) : t.fmt.isNan y = true := by
  rcases h with h | h
  · rw [h, nan_mod]; exact hx
  · exact h.2

theorem Joins.near {t : FltTy} {f : Nat → Nat → Nat} (hf : Joins t f) {x x' y y' z : Nat} (hx : Near t x x') (hy : Near t y y')
    (hz : Near t (f x' y') z) : Near t (f x y) z := by
  rcases hx with hx | ⟨h1, h2⟩
  · rcases hy with hy | ⟨h1, h2⟩
    · subst hx; subst hy
      rcases hz with hz | ⟨h3, h4⟩
      · exact .inl (by rw [hz, hf.low])
      · refine .inr ⟨?_, h4⟩
        rw [← nan_mod, hf.low, nan_mod] at h3
        exact h3
    · exact .inr ⟨hf.right _ _ h1, near_nan hz (hf.right _ _ h2)⟩
  · exact .inr ⟨hf.left _ _ h1, near_nan hz (hf.left _ _ h2)⟩

theorem near_self (t : FltTy) {x : Nat} (hx : x < 2 ^ t.shape.bits) : Near t x x := .inl (Nat.mod_eq_of_lt hx).symm

inductive FoldF (t : FltTy) (f : Nat → Nat → Nat) : Nat → BitVec 128 → BitVec 128 → Prop
  | zero (v : BitVec 128) : FoldF t f 0 v v
  | succ {k : Nat} {v x r : BitVec 128}
    (h : ∀ i, i < t.shape.count →
      Near t (f (at_ t.shape v i).toNat (at_ t.shape (Vec.shuffled (octets t.shape (turned t.shape (2 ^ k))) v v) i).toNat) (at_ t.shape x i).toNat)
    (hr : FoldF t f k x r) : FoldF t f (k + 1) v r

theorem foldF_tree {t : FltTy} {f : Nat → Nat → Nat} (hf : Joins t f) {k : Nat} {v r : BitVec 128} (h : FoldF t f k v r) :
    ∀ (d : Nat) (x : Nat → Nat), 2 ^ k ≤ t.shape.count → (∀ i, i < 2 ^ k → Near t (x i) (at_ t.shape v i).toNat) →
      Near t (Ir.Soft.tree f (k + d) ((List.range (2 ^ k)).map x)) (at_ t.shape r 0).toNat := by
  induction h with
  | zero v =>
    intro d x _ hx
    rw [show ((List.range (2 ^ 0)).map x) = [x 0] from rfl, tree_one]
    exact hx 0 (by decide)
  | @succ k v y r h _ ih =>
    intro d x hk hx
    have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hp := Nat.two_pow_pos k
    rw [show k + 1 + d = (k + d) + 1 by omega, e, tree_step f _ _ hp]
    refine ih d _ (by omega) fun i hi => ?_
    have h1 := h i (by omega)
    rw [at_turned t.shape (2 ^ k) v (by omega) (by omega)] at h1
    exact hf.near (hx i (by omega)) (hx (2 ^ k + i) (by omega)) h1

section

variable {T : Ir.Types} {kr k : Ir.Key} {t : FltTy}

def fltJoin (t : FltTy) : LaneOp → Option (Nat → Nat → Nat)
  | .vecReduceAdd => some t.fmt.add
  | .vecReduceMin => some (t.fmt.bin .min)
  | .vecReduceMax => some (t.fmt.bin .max)
  | _ => none

theorem fltJoin_joins {o : LaneOp} {f : Nat → Nat → Nat} (ho : fltJoin t o = some f) : Joins t f := by
  cases o <;> simp only [fltJoin] at ho <;> first | contradiction | cases ho
  · exact add_joins t
  · exact minmax_joins t true
  · exact minmax_joins t false

theorem reduceF_sound {o : LaneOp} {f : Nat → Nat → Nat} (ho : fltJoin t o = some f) (hr : Ir.Soft.shape T kr = ⟨fltEl t, 1⟩)
    (hk : Ir.Soft.shape T k = ⟨fltEl t, t.shape.count⟩) {a r : BitVec 128} (h : FoldF t f (lanesLog t.shape) a r) :
    ∃ x, Ir.Soft.lane T o [kr, k] [.bits (bytesOf a)] = .ok (Ir.bytes t.shape.bytes x) ∧ Near t x (at_ t.shape r 0).toNat := by
  have hj := fltJoin_joins ho
  have hl := log_small t.shape
  refine ⟨_, ?_, foldF_tree hj h (7 - lanesLog t.shape) (fun i => (at_ t.shape a i).toNat) (by rw [lanes_log]; exact Nat.le_refl _)
    fun i _ => near_self t (at_ t.shape a i).isLt⟩
  have hf : reduceOf (fltEl t) o = some f := by cases o <;> simp only [fltJoin] at ho <;> first | contradiction | (cases ho; rfl)
  rw [lane_reduce hf hr hk, fltEl_bytes, show lanesLog t.shape + (7 - lanesLog t.shape) = 7 by omega, lanes_log,
    map_range_congr fun i hi => cell_of t.shape a hi]

theorem reduceF_two {o : LaneOp} {f : Nat → Nat → Nat} (ho : fltJoin .f64 o = some f) (hr : Ir.Soft.shape T kr = ⟨fltEl .f64, 1⟩)
    (hk : Ir.Soft.shape T k = ⟨fltEl .f64, 2⟩) (a : BitVec 128) :
    Ir.Soft.lane T o [kr, k] [.bits (bytesOf a)] = .ok (Ir.bytes 8 (f (at_ .b64 a 0).toNat (at_ .b64 a 1).toNat)) := by
  have hf : reduceOf (fltEl .f64) o = some f := by cases o <;> simp only [fltJoin] at ho <;> first | contradiction | (cases ho; rfl)
  exact reduce_two rfl hf hr hk a

def pickNum (t : FltTy) : Term :=
  .select (.select (.arg 2) (.arg 0) (.op2 (.relF t .eq) (.arg 1) (.arg 1))) (.select (.arg 1) (.arg 3) (.op2 (.relF t .eq) (.arg 1) (.arg 1)))
    (.op2 (.relF t .eq) (.arg 0) (.arg 0))

def four (a b c d : BitVec 128) : Nat → BitVec 128 | 0 => a | 1 => b | 2 => c | _ => d

theorem minNum_sound (less : Bool) (hk : Ir.Soft.shape T k = ⟨fltEl t, t.shape.count⟩) {a b x y : BitVec 128}
    (hx : ∀ i, i < t.shape.count →
      Near t (t.fmt.bin (if less then .min else .max) (at_ t.shape a i).toNat (at_ t.shape b i).toNat) (at_ t.shape x i).toNat)
    (hy : ∀ i, i < t.shape.count →
      Near t (t.fmt.bin (if less then .min else .max) (at_ t.shape b i).toNat (at_ t.shape b i).toNat) (at_ t.shape y i).toNat) :
    FltRow t (Ir.Soft.lane T (if less then .vecMinNum else .vecMaxNum) [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)])
      ((pickNum t).eval (four a b x y)) := by
  refine fltRow2 (f := t.fmt.bin (if less then .minNum else .maxNum)) (by cases less <;> rfl) hk fun i hi => ?_
  have hs : ∀ j, at_ t.shape ((Term.op2 (.relF t .eq) (.arg j) (.arg j)).eval (four a b x y)) i =
      Vec.mask _ (!t.fmt.isNan (at_ t.shape (four a b x y j) i).toNat) := by
    intro j
    refine (at_relF t .eq (four a b x y j) (four a b x y j) hi).trans ?_
    rw [← order_self]; rfl
  have e : at_ t.shape ((pickNum t).eval (four a b x y)) i =
      if !t.fmt.isNan (at_ t.shape a i).toNat then (if !t.fmt.isNan (at_ t.shape b i).toNat then at_ t.shape x i else at_ t.shape a i)
      else if !t.fmt.isNan (at_ t.shape b i).toNat then at_ t.shape b i else at_ t.shape y i := by
    rw [pickNum, at_pick t.shape _ _ _ _ hi (hs 0), at_pick t.shape _ _ _ _ hi (hs 1), at_pick t.shape _ _ _ _ hi (hs 1)]
    rfl
  rw [e]
  have h1 := hx i hi
  have h2 := hy i hi
  cases ha : t.fmt.isNan (at_ t.shape a i).toNat <;> cases hb : t.fmt.isNan (at_ t.shape b i).toNat
  · simp only [Bool.not_false, ite_true]
    cases less <;> simp only [Bool.false_eq_true, ite_false, ite_true, Ir.Soft.Fmt.bin, ha, hb, Bool.or_false, Bool.and_false] at h1 ⊢ <;> exact h1
  · simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    cases less <;> simp only [Bool.false_eq_true, ite_false, ite_true, Ir.Soft.Fmt.bin, ha, hb, Bool.and_true] <;>
      exact near_self t (at_ t.shape a i).isLt
  · simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    cases less <;> simp only [Bool.false_eq_true, ite_false, ite_true, Ir.Soft.Fmt.bin, ha, hb, Bool.and_false] <;>
      exact near_self t (at_ t.shape b i).isLt
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    refine .inr ⟨?_, near_nan h2 ?_⟩
    · cases less <;> simp only [Bool.false_eq_true, ite_false, ite_true, Ir.Soft.Fmt.bin, ha, hb, Bool.and_self] <;> exact nan_pick t _ _
    · exact (minmax_joins t less).left _ _ hb

end

end Wasm.VecIr
