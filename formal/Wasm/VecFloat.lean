import Wasm.VecSum

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

def fltEl (t : FltTy) : El := .flt t.width

theorem fltEl_bytes (t : FltTy) : (fltEl t).bytes = t.shape.bytes := by cases t <;> rfl

theorem flt_bits (t : FltTy) : t.fmt.mant + t.fmt.ebits + 1 = t.shape.bits := by cases t <;> rfl

def Gives (e : Eff) (st : List Value) (m : Memory) (P : BitVec 128 → Prop) : Prop :=
  match e with
  | .ok s n => ∃ r, s = .v128 r :: st ∧ n = m ∧ P r
  | .ask .number k => ∀ v s n, k v = some (s, n) → ∃ r, s = .v128 r :: st ∧ n = m ∧ P r
  | _ => False

theorem Gives.imp {e : Eff} {st : List Value} {m : Memory} {P Q : BitVec 128 → Prop} (h : Gives e st m P) (hq : ∀ r, P r → Q r) :
    Gives e st m Q := by
  unfold Gives at *
  split at h
  · obtain ⟨r, h1, h2, h3⟩ := h; exact ⟨r, h1, h2, hq r h3⟩
  · intro v s n hk
    obtain ⟨r, h1, h2, h3⟩ := h v s n hk
    exact ⟨r, h1, h2, hq r h3⟩
  · exact h

theorem picked_gives (t : FltTy) (g : Nat → Pick) (st : List Value) (m : Memory) :
    Gives (Lanes.picked t.shape t.fmt g st m) st m fun r => ∀ i, i < t.shape.count → (g i).allows t.fmt (at_ t.shape r i).toNat = true := by
  unfold Lanes.picked
  split
  · rename_i h
    refine ⟨_, rfl, rfl, fun i hi => ?_⟩
    have hs := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    rw [at_of t.shape _ hi]
    cases hg : g i with
    | exact n =>
      simp only [Pick.bits, Option.getD_some, Pick.allows, BitVec.toNat_ofNat, flt_bits, beq_self_eq_true]
    | canon => rw [hg] at hs; exact Bool.noConfusion hs
    | quiet => rw [hg] at hs; exact Bool.noConfusion hs
  · intro v s n hk
    cases v <;> simp only [reduceCtorEq] at hk
    rename_i r
    split at hk
    · rename_i h
      cases hk
      exact ⟨r, rfl, rfl, fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)⟩
    · exact absurd hk (by simp)

def Near (t : FltTy) (x y : Nat) : Prop := y = x % 2 ^ t.shape.bits ∨ (t.fmt.isNan x = true ∧ t.fmt.isNan y = true)

theorem near_of {t : FltTy} {ins : List Nat} {x y : Nat} (h : (Pick.of t.fmt ins x).allows t.fmt y = true) : Near t x y := by
  unfold Pick.of at h
  split at h
  · rename_i hn
    refine .inr ⟨hn, ?_⟩
    split at h
    · simp only [Pick.allows, canonNan, Bool.and_eq_true] at h; exact h.1
    · simp only [Pick.allows, quietNan, Bool.and_eq_true] at h; exact h.1
  · rw [Pick.allows, beq_iff_eq, flt_bits] at h
    exact .inl h

theorem near_exact {t : FltTy} {x y : Nat} (h : (Pick.exact x).allows t.fmt y = true) : Near t x y := by
  rw [Pick.allows, beq_iff_eq, flt_bits] at h
  exact .inl h

def FltRow (t : FltTy) (o : Except TrapKind (List UInt8)) (r : BitVec 128) : Prop :=
  ∃ f : Nat → Nat, o = .ok (row t.shape.count t.shape.bytes f) ∧ ∀ i, i < t.shape.count → Near t (f i) (at_ t.shape r i).toNat

theorem read_mod (f : Ir.Soft.Fmt) {w : Nat} (hw : f.mant + f.ebits + 1 = w) (x : Nat) : f.read (x % 2 ^ w) = f.read x := by
  subst hw
  have h1 : (x % 2 ^ (f.mant + f.ebits + 1)) / 2 ^ f.mant % 2 ^ f.ebits = x / 2 ^ f.mant % 2 ^ f.ebits := by
    rw [Nat.add_assoc, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
  have h2 : (x % 2 ^ (f.mant + f.ebits + 1)) % 2 ^ f.mant = x % 2 ^ f.mant := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have h3 : f.neg? (x % 2 ^ (f.mant + f.ebits + 1)) = f.neg? x := by
    unfold Ir.Soft.Fmt.neg?
    rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
  unfold Ir.Soft.Fmt.read
  simp only [h1, h2, h3]

theorem nan_mod (t : FltTy) (x : Nat) : t.fmt.isNan (x % 2 ^ t.shape.bits) = t.fmt.isNan x := by
  unfold Ir.Soft.Fmt.isNan
  rw [read_mod t.fmt (flt_bits t)]

theorem FltRow.exact {t : FltTy} {o : Except TrapKind (List UInt8)} {r : BitVec 128} (h : FltRow t o r)
    (hn : ∀ bs, o = .ok bs → ∀ i, i < t.shape.count → t.fmt.isNan (cell t.shape.bytes bs i) = false) : o = .ok (bytesOf r) := by
  obtain ⟨f, h1, h2⟩ := h
  rw [h1, ← row_of t.shape (f := fun i => f i % 2 ^ t.shape.bits) (v := r)]
  · congr 1
    rw [← octet_pow]
    unfold row
    rw [List.flatMap_def, List.flatMap_def, map_range_congr fun i _ => (bytes_mod t.shape.bytes (f i)).symm]
  · intro i hi
    rcases h2 i hi with h | ⟨h, _⟩
    · exact h.symm
    · have := hn _ h1 i hi
      rw [cell_row f hi, octet_pow, nan_mod, h] at this
      exact Bool.noConfusion this

section

variable {T : Ir.Types} {kr k : Ir.Key} {t : FltTy} {st : List Value} {m : Memory}

def fltUn : LaneOp → Option FltUn
  | .vecAbs => some .abs | .vecNeg => some .neg | .vecSqrt => some .sqrt | .vecCeil => some .ceil | .vecFloor => some .floor
  | .vecTrunc => some .trunc | .vecRound => some .nearest
  | _ => none

def fltBin : LaneOp → Option VecFlt
  | .vecAdd => some .add | .vecSub => some .sub | .vecMul => some .mul | .vecDiv => some .div | .vecMin => some .min | .vecMax => some .max
  | _ => none

theorem fltRow1 {o : LaneOp} {f : Nat → Nat} (hf : cell1 (fltEl t) (fltEl t) o = some f) (hk : Ir.Soft.shape T k = ⟨fltEl t, t.shape.count⟩)
    {a r : BitVec 128} (h : ∀ i, i < t.shape.count → Near t (f (at_ t.shape a i).toNat) (at_ t.shape r i).toNat) :
    FltRow t (Ir.Soft.lane T o [k, k] [.bits (bytesOf a)]) r := by
  refine ⟨fun i => f (cell t.shape.bytes (bytesOf a) i), ?_, fun i hi => ?_⟩
  · rw [lane_cell1 hf hk hk, fltEl_bytes]
  · dsimp only
    rw [cell_of t.shape a hi]; exact h i hi

theorem fltRow2 {o : LaneOp} {f : Nat → Nat → Nat} (hf : cell2 (fltEl t) (fltEl t) o = some f)
    (hk : Ir.Soft.shape T k = ⟨fltEl t, t.shape.count⟩) {a b r : BitVec 128}
    (h : ∀ i, i < t.shape.count → Near t (f (at_ t.shape a i).toNat (at_ t.shape b i).toNat) (at_ t.shape r i).toNat) :
    FltRow t (Ir.Soft.lane T o [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)]) r := by
  refine ⟨fun i => f (cell t.shape.bytes (bytesOf a) i) (cell t.shape.bytes (bytesOf b) i), ?_, fun i hi => ?_⟩
  · rw [lane_cell2 hf hk hk hk, fltEl_bytes]
  · dsimp only
    rw [cell_of t.shape a hi, cell_of t.shape b hi]; exact h i hi

theorem fltUn_sound {o : LaneOp} {op : FltUn} (ho : fltUn o = some op) (hk : Ir.Soft.shape T k = ⟨fltEl t, t.shape.count⟩) (a : BitVec 128) :
    Gives ((VecOp.unF t op).exec (.v128 a :: st) m) st m (FltRow t (Ir.Soft.lane T o [k, k] [.bits (bytesOf a)])) := by
  refine (picked_gives t (fun i => op.pick t.fmt (at_ t.shape a i).toNat) st m).imp fun r h => ?_
  cases o <;> simp only [fltUn] at ho <;> first | contradiction | skip
  all_goals
    cases ho
    refine fltRow1 rfl hk fun i hi => ?_
    first | exact near_exact (h i hi) | exact near_of (h i hi)

theorem fltBin_sound {o : LaneOp} {op : VecFlt} (ho : fltBin o = some op) (hk : Ir.Soft.shape T k = ⟨fltEl t, t.shape.count⟩) (a b : BitVec 128) :
    Gives ((VecOp.binF t op).exec (.v128 b :: .v128 a :: st) m) st m
      (FltRow t (Ir.Soft.lane T o [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)])) := by
  refine (picked_gives t (fun i => op.pick t.fmt (at_ t.shape a i).toNat (at_ t.shape b i).toNat) st m).imp fun r h => ?_
  cases o <;> simp only [fltBin] at ho <;> first | contradiction | skip
  all_goals
    cases ho
    refine fltRow2 rfl hk fun i hi => ?_
    exact near_of (h i hi)

theorem order_swap (f : Ir.Soft.Fmt) (a b : Nat) : (f.order b a = some .lt) ↔ (f.order a b = some .gt) := by
  unfold Ir.Soft.Fmt.order
  cases f.read a <;> cases f.read b <;> simp only [reduceCtorEq, Option.some.injEq]
  · rename_i x y; cases x <;> cases y <;> decide
  · rename_i x _ _ _; cases x <;> decide
  · rename_i _ _ _ x; cases x <;> decide
  · rename_i na ma ea nb mb eb
    rw [Int.min_comm eb ea, Int.compare_eq_lt, Int.compare_eq_gt]

theorem order_self (f : Ir.Soft.Fmt) (a : Nat) : (f.order a a == some .eq) = !f.isNan a := by
  unfold Ir.Soft.Fmt.order Ir.Soft.Fmt.isNan
  cases f.read a <;> simp

def fltRel : LaneOp → Option FltRel
  | .vecEq => some .eq | .vecNe => some .ne | .vecLt => some .lt | .vecLe => some .le | .vecGt => some .gt | .vecGe => some .ge
  | _ => none

theorem at_relF (t : FltTy) (r : FltRel) (a b : BitVec 128) {i : Nat} (hi : i < t.shape.count) :
    at_ t.shape (((VecOp.relF t r).ints2 a b).getD 0) i =
      Vec.mask _ (r.holds t.fmt (at_ t.shape a i).toNat (at_ t.shape b i).toNat) := at_of t.shape _ hi

theorem flag_ne (p : Bool) : ((if p then (1 : Nat) else 0) != 0) = p := by cases p <;> rfl

theorem fltRel_sound {o : LaneOp} {op : FltRel} (ho : fltRel o = some op) (hr : Ir.Soft.shape T kr = ⟨laneTy false t.shape, t.shape.count⟩)
    (hk : Ir.Soft.shape T k = ⟨fltEl t, t.shape.count⟩) (a b : BitVec 128) :
    Ir.Soft.lane T o [kr, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((Term.op2 (.relF t op) (.arg 0) (.arg 1)).eval (two a b))) := by
  cases o <;> simp only [fltRel] at ho <;> first | contradiction | skip
  all_goals
    cases ho
    refine pair2 rfl hr hk hk (laneTy_bytes false t.shape) (fltEl_bytes t) fun i hi => ?_
    rw [show ((Term.op2 (.relF t _) (.arg 0) (.arg 1)).eval (two a b)) = ((VecOp.relF t _).ints2 a b).getD 0 from rfl, at_relF t _ a b hi, flag_mask]
    congr 2
    simp only [Ir.Soft.total, fltEl, flag_ne]
    rfl

theorem pminmax_sound {o : LaneOp} {op : VecFlt} (ho : (o = .vecMinX86 ∧ op = .pmin) ∨ (o = .vecMaxX86 ∧ op = .pmax))
    (hk : Ir.Soft.shape T k = ⟨fltEl t, t.shape.count⟩) (a b : BitVec 128) :
    Gives ((VecOp.binF t op).exec (.v128 a :: .v128 b :: st) m) st m
      (FltRow t (Ir.Soft.lane T o [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)])) := by
  refine (picked_gives t (fun i => op.pick t.fmt (at_ t.shape b i).toNat (at_ t.shape a i).toNat) st m).imp fun r h => ?_
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine fltRow2 rfl hk fun i hi => ?_
    have e := near_exact (h i hi)
    simp only [Ir.Soft.total, fltEl, flag_ne]
    simp only [beq_iff_eq]
    exact e
  · refine fltRow2 rfl hk fun i hi => ?_
    have e := near_exact (h i hi)
    simp only [Ir.Soft.total, fltEl, flag_ne]
    simp only [beq_iff_eq]
    simp only [order_swap] at e
    exact e

def topBits (t : FltTy) : BitVec 128 := splat t.shape (BitVec.intMin _)

theorem sign_lane {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    ((y &&& BitVec.intMin w) ||| (x &&& ~~~(BitVec.intMin w))).toNat = x.toNat % 2 ^ (w - 1) + if y.toNat.testBit (w - 1) then 2 ^ (w - 1) else 0 := by
  have hx := Nat.mod_lt x.toNat (Nat.two_pow_pos (w - 1))
  apply Nat.eq_of_testBit_eq
  intro i
  have hr : (x.toNat % 2 ^ (w - 1) + if y.toNat.testBit (w - 1) then 2 ^ (w - 1) else 0).testBit i =
      if i < w - 1 then x.toNat.testBit i else (decide (i = w - 1) && y.toNat.testBit (w - 1)) := by
    cases hy : y.toNat.testBit (w - 1)
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Nat.testBit_mod_two_pow, Bool.and_false]
      by_cases h : i < w - 1 <;> simp [h]
    · simp only [ite_true, Bool.and_true]
      have e := Nat.two_pow_add_eq_or_of_lt hx 1
      rw [Nat.mul_one] at e
      rw [Nat.add_comm, e, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_mod_two_pow]
      by_cases h : i < w - 1
      · simp [h, show ¬ w - 1 = i by omega]
      · simp only [h, decide_false, Bool.false_and, Bool.or_false, ite_false]
        exact decide_eq_decide.mpr (by omega)
  rw [hr, ← BitVec.getLsbD, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_intMin]
  by_cases h : i < w - 1
  · simp only [h, ite_true, show ¬ i + 1 = w by omega, decide_false, Bool.and_false, Bool.false_or, show i < w by omega, decide_true,
      Bool.not_false, Bool.and_true]
    rfl
  · by_cases h2 : i = w - 1
    · subst h2
      simp only [Nat.lt_irrefl, ite_false, show w - 1 + 1 = w by omega, decide_true, Bool.and_true, Bool.true_and, Bool.not_true, Bool.and_false,
        Bool.or_false]
      rfl
    · simp only [h, h2, ite_false, decide_false, Bool.false_and, BitVec.getLsbD_of_ge x i (by omega), BitVec.getLsbD_of_ge y i (by omega), Bool.or_false]

theorem copysign_sound (hk : Ir.Soft.shape T k = ⟨fltEl t, t.shape.count⟩) (a b : BitVec 128) :
    Ir.Soft.lane T .vecCopysign [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((Term.select (.arg 1) (.arg 0) (.const (topBits t))).eval (two a b))) := by
  refine pair2 rfl hk hk hk (fltEl_bytes t) (fltEl_bytes t) fun i hi => ?_
  show _ = (at_ t.shape ((b &&& topBits t) ||| (a &&& ~~~(topBits t))) i).toNat
  rw [at_or, at_and, at_and, at_not t.shape _ hi, topBits, at_splat t.shape _ hi, sign_lane t.shape.pos]
  cases t <;> rfl

end

end Wasm.VecIr
