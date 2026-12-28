import WasmLeaf.Ints

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp Memory Value ValTy)
open Ir (IT)

theorem wrap_congr {it : IT} {x y : Int} (h : x % (2 ^ it.bits : Nat) = y % (2 ^ it.bits : Nat)) : it.wrap x = it.wrap y := by
  unfold IT.wrap IT.rep; rw [h]

theorem ext_wrap {s : Bool} {θ : Env} {a : Tm} {z : Int} (h : eval θ a = up (BitVec.ofInt 32 z)) :
    eval θ (ext s a) = BitVec.ofInt 64 (IT.wrap ⟨s, 32⟩ z) := by
  unfold ext
  cases s with
  | true => simp only [ite_true, mkSext_eval, h]; exact sext_ofInt (by omega) z
  | false =>
    simp only [Bool.false_eq_true, ite_false, mkLow_eval, h, lo_up]
    unfold IT.wrap IT.rep
    simp only [Bool.false_eq_true, false_and, ite_false]
    apply BitVec.eq_of_toNat_eq
    rw [up_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    omega

theorem toInt_ofInt32 {x : Int} (h : -2147483648 ≤ x ∧ x < 2147483648) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; simp only [Nat.reducePow]; split <;> omega
theorem toInt_ofInt64 {x : Int} (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; simp only [Nat.reducePow]; split <;> omega

theorem fits_range {s : Bool} {n : Nat} {x : Int} (hn : Size n) (h : (IT.mk s n).fits x = true) :
    (s = true → if n = 64 then -9223372036854775808 ≤ x ∧ x < 9223372036854775808 else -2147483648 ≤ x ∧ x < 2147483648) ∧
    (s = false → if n = 64 then 0 ≤ x ∧ x < 18446744073709551616 else 0 ≤ x ∧ x < 4294967296) := by
  rw [fits_iff] at h
  unfold IT.lo IT.hi at h
  rcases hn with rfl | rfl | rfl | rfl <;> cases s <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, Int.reducePow, Nat.reduceEqDiff, false_implies, true_implies,
      true_and, and_true, reduceCtorEq] at h ⊢ <;> omega

theorem slt0 (x : W64) : x.slt 0 = x.msb := BitVec.slt_zero_eq_msb

theorem mul_over {x y : Nat} (_ : x < 2 ^ 64) (h0 : 0 < y) : (x * y % 2 ^ 64) / y ≠ x ↔ ¬ x * y < 2 ^ 64 := by
  constructor
  · intro h k
    rw [Nat.mod_eq_of_lt k, Nat.mul_div_cancel _ h0] at h
    exact h rfl
  · intro h k
    have h1 : x * y ≤ x * y % 2 ^ 64 := by
      have := Nat.div_mul_le_self (x * y % 2 ^ 64) y
      rwa [k] at this
    have := Nat.mod_lt (x * y) (show 0 < 2 ^ 64 by decide)
    omega

theorem const_over {x c : Nat} (h0 : 0 < c) : (2 ^ 64 - 1) / c < x ↔ ¬ x * c < 2 ^ 64 := by
  rw [Nat.div_lt_iff_lt_mul h0]
  omega

theorem mulU_ok {θ : Env} {a b : Tm} {x y : Int} (ha : IsInt ⟨false, 64⟩ θ a x) (hb : IsInt ⟨false, 64⟩ θ b y) :
    Fine ⟨false, 64⟩ θ ((IT.mk false 64).keep (x * y)) (mulU a b) := by
  have hx := (fits_range (.inr (.inr (.inr rfl))) ha.fits).2 rfl
  have hy := (fits_range (.inr (.inr (.inr rfl))) hb.fits).2 rfl
  simp only [ite_true] at hx hy
  have ea : eval θ a = BitVec.ofInt 64 x := ha.ev
  have eb : eval θ b = BitVec.ofInt 64 y := hb.ev
  obtain ⟨X, rfl⟩ := Int.eq_ofNat_of_zero_le hx.1
  obtain ⟨Y, rfl⟩ := Int.eq_ofNat_of_zero_le hy.1
  have hX : X < 2 ^ 64 := by omega
  have hY : Y < 2 ^ 64 := by omega
  rw [BitVec.ofInt_natCast] at ea eb
  have ta : (eval θ a).toNat = X := by rw [ea, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX]
  have tb : (eval θ b).toNat = Y := by rw [eb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hY]
  have hr : eval θ (mkBin .i64 .mul a b) = canon 64 ((X : Int) * Y) := by
    rw [mkBin_eval, ea, eb, ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast]
    exact lin_canon (.inr (.inr rfl)) 64 X Y
  have hn : (eval θ (mkBin .i64 .mul a b)).toNat = X * Y % 2 ^ 64 := by
    rw [mkBin_eval]
    show (eval θ a * eval θ b).toNat = _
    rw [BitVec.toNat_mul, ta, tb]
  have hf : (IT.mk false 64).fits ((X : Int) * Y) = true ↔ X * Y < 2 ^ 64 := by
    rw [fits_iff]
    simp only [IT.lo, IT.hi, Bool.false_eq_true, ite_false, Int.reducePow]
    have e : (X : Int) * Y = ((X * Y : Nat) : Int) := by rw [Int.natCast_mul]
    rw [e]
    omega
  have fine : X * Y < 2 ^ 64 → Fine ⟨false, 64⟩ θ ((IT.mk false 64).keep ((X : Int) * Y)) (.val [⟨.i64, mkBin .i64 .mul a b⟩]) :=
    fun k => .val ⟨_, _, keep_ok (hf.mpr k), rfl, hf.mpr k, hr⟩
  have goes : ∀ {c : Tm}, (eval θ c ≠ 0 ↔ ¬ X * Y < 2 ^ 64) →
      Fine ⟨false, 64⟩ θ ((IT.mk false 64).keep ((X : Int) * Y)) (.ite c (.trap .overflow) (.val [⟨.i64, mkBin .i64 .mul a b⟩])) := by
    intro c hc
    exact .split (fun h => .trap (keep_no fun k => hc.mp h (hf.mp k))) fun h => fine (Decidable.byContradiction fun k => hc.mpr k h)
  have byC : ∀ {u : Tm} {c : W64} {U : Nat}, (eval θ u).toNat = U → X * Y = U * c.toNat → U < 2 ^ 64 →
      Fine ⟨false, 64⟩ θ ((IT.mk false 64).keep ((X : Int) * Y)) (if c = 0 ∨ c = 1 then Plan.val [⟨.i64, mkBin .i64 .mul a b⟩]
        else .ite (mkRel .i64 .gtU u (.const ((BitVec.allOnes 64).udiv c))) (.trap .overflow) (.val [⟨.i64, mkBin .i64 .mul a b⟩])) := by
    intro u c U hu he hU
    split
    · rename_i hc
      refine fine ?_
      rw [he]
      rcases hc with rfl | rfl
      · show U * 0 < _; omega
      · show U * 1 < _; omega
    · rename_i hc
      refine goes ?_
      have h0 : 0 < c.toNat := by
        rcases Nat.eq_zero_or_pos c.toNat with e | e
        · exact absurd (.inl (BitVec.eq_of_toNat_eq (e.trans rfl))) hc
        · exact e
      rw [mkRel_eval, relV_ne, he, ← const_over h0]
      show IntRel.gtU.eval _ (eval θ (.const ((BitVec.allOnes 64) / c))) = true ↔ _
      simp only [IntRel.eval, eval, BitVec.ult, decide_eq_true_eq, BitVec.toNat_udiv, BitVec.toNat_allOnes, hu]
  unfold mulU
  dsimp only
  split
  · rename_i a c
    exact byC ta (by rw [← tb]; rfl) hX
  · rename_i c b _
    exact byC tb (by rw [Nat.mul_comm, ← ta]; rfl) hY
  · refine .split (fun h => ?_) (fun h => ?_)
    · rw [mkRel_eval, relV_ne] at h
      simp only [IntRel.eval, bne_iff_ne, eval] at h
      have h0 : 0 < Y := by
        rcases Nat.eq_zero_or_pos Y with e | e
        · exact absurd (BitVec.eq_of_toNat_eq (by rw [tb, e]; rfl)) h
        · exact e
      refine goes ?_
      rw [mkRel_eval, relV_ne, mkBin_eval θ .i64 .divU, ← mul_over hX h0]
      simp only [IntRel.eval, bne_iff_ne]
      have e : binV .i64 .divU (eval θ (mkBin .i64 .mul a b)) (eval θ b) = eval θ (mkBin .i64 .mul a b) / eval θ b := by
        simp only [binV, tot, IntBin.eval]
        rw [ite_eq_right h]
        rfl
      rw [e]
      refine not_congr ⟨fun k => ?_, fun k => BitVec.eq_of_toNat_eq ?_⟩
      · have := congrArg BitVec.toNat k
        rwa [BitVec.toNat_udiv, hn, ta, tb] at this
      · rw [BitVec.toNat_udiv, hn, ta, tb]; exact k
    · rw [mkRel_eval] at h
      have h : eval θ b = 0 := Decidable.byContradiction fun k => (show ¬ relV .i64 .ne (eval θ b) 0 ≠ 0 from fun z => z h)
        ((relV_ne _ _ _ _).mpr (by simp only [IntRel.eval, bne_iff_ne]; exact k))
      have : Y = 0 := by rw [← tb, h]; rfl
      exact fine (by rw [this]; omega)

theorem and_v (p q : Bool) : binV .i32 .and (b2 p) (b2 q) = b2 (p && q) := by cases p <;> cases q <;> decide

theorem tdiv_abs (x y : Int) : (x.tdiv y).natAbs = x.natAbs / y.natAbs := Int.natAbs_tdiv x y

theorem div_gen {w : Nat} {x y : Int} (hx : (BitVec.ofInt w x).toInt = x) (hy : (BitVec.ofInt w y).toInt = y)
    (h0 : y ≠ 0) (hov : ¬ (BitVec.ofInt w x = BitVec.intMin w ∧ BitVec.ofInt w y = BitVec.allOnes w)) :
    tot IntBin.divS (BitVec.ofInt w x) (BitVec.ofInt w y) = BitVec.ofInt w (x.tdiv y) := by
  have hn : BitVec.ofInt w y ≠ 0 := fun e => h0 (by rw [← hy, e]; exact BitVec.toInt_zero)
  unfold tot IntBin.eval
  dsimp only
  rw [ite_eq_right hn, ite_eq_right hov]
  dsimp only
  rw [← BitVec.ofInt_toInt (x := (BitVec.ofInt w x).sdiv (BitVec.ofInt w y)), BitVec.toInt_sdiv_of_ne_or_ne, hx, hy]
  by_cases h : BitVec.ofInt w x = BitVec.intMin w
  · exact .inr fun e => hov ⟨h, by rw [e, BitVec.neg_one_eq_allOnes]⟩
  · exact .inl h

theorem over64 {x y : Int} (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) (hy : -9223372036854775808 ≤ y ∧ y < 9223372036854775808)
    (h0 : y ≠ 0) (hov : ¬ (y = -1 ∧ x = -9223372036854775808)) :
    tot IntBin.divS (BitVec.ofInt 64 (x * y)) (BitVec.ofInt 64 y) ≠ BitVec.ofInt 64 x ↔ ¬ (-9223372036854775808 ≤ x * y ∧ x * y < 9223372036854775808) := by
  generalize hP : (BitVec.ofInt 64 (x * y)).toInt = P
  have eP : BitVec.ofInt 64 (x * y) = BitVec.ofInt 64 P := by rw [← hP, BitVec.ofInt_toInt]
  have tP : (BitVec.ofInt 64 P).toInt = P := by rw [← eP, hP]
  have rP : -9223372036854775808 ≤ P ∧ P < 9223372036854775808 := by
    have h1 := BitVec.toInt_lt (x := BitVec.ofInt 64 (x * y))
    have h2 := BitVec.le_toInt (BitVec.ofInt 64 (x * y))
    rw [hP] at h1 h2
    simp only [Nat.reduceSub, Int.reducePow] at h1 h2
    omega
  have cP : ∃ n : Int, P = x * y + n * 18446744073709551616 := by
    rw [BitVec.toInt_ofInt, Int.bmod_def] at hP
    simp only [Nat.reducePow] at hP
    generalize x * y = z at hP
    split at hP
    · exact ⟨-(z / 18446744073709551616), by omega⟩
    · exact ⟨-(z / 18446744073709551616) - 1, by omega⟩
  obtain ⟨n, cP⟩ := cP
  have hno : ¬ (P = -9223372036854775808 ∧ y = -1) := by
    rintro ⟨e1, e2⟩
    refine hov ⟨e2, ?_⟩
    rw [e2] at cP
    omega
  have hw : ¬ (BitVec.ofInt 64 P = BitVec.intMin 64 ∧ BitVec.ofInt 64 y = BitVec.allOnes 64) := by
    rintro ⟨e1, e2⟩
    refine hno ⟨?_, ?_⟩
    · rw [← tP, e1]; decide
    · rw [← toInt_ofInt64 hy, e2]; decide
  rw [eP, div_gen tP (toInt_ofInt64 hy) h0 hw]
  have d1 := Int.mul_tdiv_add_tmod P y
  have d2 : (P.tmod y).natAbs < y.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
  have d3 : (P.tdiv y).natAbs ≤ P.natAbs := by rw [tdiv_abs]; exact Nat.div_le_self _ _
  refine not_congr ⟨fun e => ?_, fun e => ?_⟩
  · have e' := congrArg BitVec.toInt e
    rw [toInt_ofInt64 hx, BitVec.toInt_ofInt, Int.bmod_def] at e'
    simp only [Nat.reducePow] at e'
    generalize P.tdiv y = q at *
    generalize P.tmod y = t at *
    have hq : q = x ∨ q = 9223372036854775808 := by split at e' <;> omega
    rcases hq with rfl | rfl
    · rw [Int.mul_comm] at d1
      generalize q * y = z at *
      omega
    · omega
  · have : P = x * y := by omega
    rw [this, Int.mul_tdiv_cancel _ h0]

theorem mulS_ok {θ : Env} {a b : Tm} {x y : Int} (ha : IsInt ⟨true, 64⟩ θ a x) (hb : IsInt ⟨true, 64⟩ θ b y) :
    Fine ⟨true, 64⟩ θ ((IT.mk true 64).keep (x * y)) (mulS a b) := by
  have hx := (fits_range (.inr (.inr (.inr rfl))) ha.fits).1 rfl
  have hy := (fits_range (.inr (.inr (.inr rfl))) hb.fits).1 rfl
  simp only [ite_true] at hx hy
  have ea : eval θ a = BitVec.ofInt 64 x := ha.ev
  have eb : eval θ b = BitVec.ofInt 64 y := hb.ev
  have hr : eval θ (mkBin .i64 .mul a b) = BitVec.ofInt 64 (x * y) := by
    rw [mkBin_eval, ea, eb]; exact canon_mul 64 x y
  have hf : (IT.mk true 64).fits (x * y) = true ↔ -9223372036854775808 ≤ x * y ∧ x * y < 9223372036854775808 := by
    rw [fits_iff]
    simp only [IT.lo, IT.hi, ite_true, Nat.reduceSub, Int.reducePow]
    omega
  have fine : (IT.mk true 64).fits (x * y) = true → Fine ⟨true, 64⟩ θ ((IT.mk true 64).keep (x * y)) (.val [⟨.i64, mkBin .i64 .mul a b⟩]) :=
    fun h => .val ⟨_, _, keep_ok h, rfl, h, hr⟩
  unfold mulS
  dsimp only
  refine .split (fun h => ?_) (fun h => ?_)
  · rw [mkRel_eval, relV_ne, eb] at h
    simp only [IntRel.eval, bne_iff_ne, eval] at h
    have h0 : y ≠ 0 := fun e => h (by rw [e]; rfl)
    refine .split (fun h => .trap (keep_no ?_)) (fun h => ?_)
    · rw [mkBin_eval, mkRel_eval, mkRel_eval, relV_b2, relV_b2, and_v, b2_ne, Bool.and_eq_true] at h
      simp only [IntRel.eval, beq_iff_eq, eval] at h
      have e1 : y = -1 := by rw [← toInt_ofInt64 hy, ← eb, h.1]; decide
      have e2 : x = -9223372036854775808 := by rw [← toInt_ofInt64 hx, ← ea, h.2]; decide
      rw [hf, e1, e2]
      omega
    · have hov : ¬ (y = -1 ∧ x = -9223372036854775808) := by
        rintro ⟨e1, e2⟩
        refine (?_ : _ ≠ (0 : W64)) h
        rw [mkBin_eval, mkRel_eval, mkRel_eval, relV_b2, relV_b2, and_v, b2_ne, Bool.and_eq_true]
        simp only [IntRel.eval, beq_iff_eq, eval]
        rw [eb, ea, e1, e2]
        decide
      have key := over64 hx hy h0 hov
      have hc : eval θ (mkRel .i64 .ne (mkBin .i64 .divS (mkBin .i64 .mul a b) b) a) ≠ 0 ↔ ¬ (IT.mk true 64).fits (x * y) = true := by
        rw [mkRel_eval, relV_ne, mkBin_eval θ .i64 .divS, hr, eb, ea, hf, ← key]
        simp only [IntRel.eval, bne_iff_ne]
        exact Iff.rfl
      exact .split (fun h => .trap (keep_no (hc.mp h))) (fun h => fine (Decidable.byContradiction fun k => (hc.mpr k) h))
  · have h : ¬ eval θ (mkRel .i64 .ne b (.const 0)) ≠ 0 := fun k => k h
    rw [mkRel_eval, relV_ne, eb] at h
    simp only [IntRel.eval, bne_iff_ne, eval] at h
    have h : BitVec.ofInt 64 y = 0 := Decidable.byContradiction h
    have : y = 0 := by rw [← toInt_ofInt64 hy, h]; decide
    exact fine (by rw [hf, this]; omega)

theorem checked_ok {it : IT} {θ : Env} {op : IntBin} {a b : Tm} {x y : Int} {p : Plan} (hn : Size it.bits) (hop : Lin op)
    (ha : IsInt it θ a x) (hb : IsInt it θ b y) (h : checked it op a b = some p) : Fine it θ (it.keep (intOp op x y)) p := by
  obtain ⟨s, n⟩ := it
  have hx := (fits_iff _ _).mp ha.fits
  have hy := (fits_iff _ _).mp hb.fits
  have ea := ha.ev
  have eb := hb.ev
  dsimp only at hn ea eb
  unfold checked at h
  dsimp only at h
  have good : ∀ {c r : Tm}, (eval θ c ≠ 0 ↔ ¬ (IT.mk s n).fits (intOp op x y) = true) → eval θ r = canon n (intOp op x y) →
      Fine ⟨s, n⟩ θ ((IT.mk s n).keep (intOp op x y)) (.ite c (.trap .overflow) (.val [⟨vt n, r⟩])) := by
    intro c r hc hr
    refine .split (fun h => .trap (keep_no (hc.mp h))) (fun h => ?_)
    have hf : (IT.mk s n).fits (intOp op x y) = true := Decidable.byContradiction fun k => hc.mpr k h
    exact .val ⟨r, _, keep_ok hf, rfl, hf, hr⟩
  split at h
  · rename_i h64
    subst h64
    have hr : eval θ (mkBin .i64 op a b) = canon 64 (intOp op x y) := by
      rw [mkBin_eval, ea, eb]; exact lin_canon hop 64 x y
    have c64 : ∀ z, canon 64 z = BitVec.ofInt 64 z := fun _ => rfl
    unfold IT.lo IT.hi at hx hy
    rw [c64] at ea eb hr
    split at h <;> cases h
    · refine good ?_ hr
      simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx hy
      rw [mkRel_eval, hr, ea, relV_ne, fits_iff]
      simp only [ultN, BitVec.toNat_ofInt, IT.lo, IT.hi, intOp, Bool.false_eq_true, ite_false, Int.reducePow, Nat.reducePow]
      omega
    · refine good ?_ hr
      simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx hy
      rw [mkRel_eval, eb, ea, relV_ne, fits_iff]
      simp only [ultN, BitVec.toNat_ofInt, IT.lo, IT.hi, intOp, Bool.false_eq_true, ite_false, Int.reducePow, Nat.reducePow]
      omega
    · refine good ?_ hr
      simp only [ite_true, Nat.reduceSub, Int.reducePow] at hx hy
      rw [mkRel_eval, mkBin_eval θ .i64 .and, mkBin_eval θ .i64 .xor a, mkBin_eval θ .i64 .xor, hr, ea, eb, relV_ne]
      simp only [binV, tot, IntBin.eval, IntRel.eval, eval, slt0, BitVec.msb_and, BitVec.msb_xor, intOp, BitVec.ofInt_add]
      have h1 := BitVec.saddOverflow_eq (BitVec.ofInt 64 x) (BitVec.ofInt 64 y)
      unfold BitVec.saddOverflow at h1
      rw [toInt_ofInt64 (by omega), toInt_ofInt64 (by omega)] at h1
      rw [fits_iff]
      simp only [IT.lo, IT.hi, ite_true, Nat.reduceSub, Int.reducePow] at h1 ⊢
      have h2 : ((x + y ≥ 9223372036854775808) ∨ (x + y < -9223372036854775808)) ↔
          ((BitVec.ofInt 64 x).msb == (BitVec.ofInt 64 y).msb && !(BitVec.ofInt 64 x + BitVec.ofInt 64 y).msb == (BitVec.ofInt 64 x).msb) = true := by
        rw [← h1, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      revert h2
      cases (BitVec.ofInt 64 x).msb <;> cases (BitVec.ofInt 64 y).msb <;> cases (BitVec.ofInt 64 x + BitVec.ofInt 64 y).msb <;>
        simp <;> omega
    · refine good ?_ hr
      simp only [ite_true, Nat.reduceSub, Int.reducePow] at hx hy
      rw [mkRel_eval, mkBin_eval θ .i64 .and, mkBin_eval θ .i64 .xor a, mkBin_eval θ .i64 .xor, hr, ea, eb, relV_ne]
      simp only [binV, tot, IntBin.eval, IntRel.eval, eval, slt0, BitVec.msb_and, BitVec.msb_xor, intOp, ofInt_sub']
      have h1 := BitVec.ssubOverflow_eq (BitVec.ofInt 64 x) (BitVec.ofInt 64 y)
      unfold BitVec.ssubOverflow at h1
      rw [toInt_ofInt64 (by omega), toInt_ofInt64 (by omega)] at h1
      rw [fits_iff]
      simp only [IT.lo, IT.hi, ite_true, Nat.reduceSub, Int.reducePow] at h1 ⊢
      have h2 : ((x - y ≥ 9223372036854775808) ∨ (x - y < -9223372036854775808)) ↔
          (!(BitVec.ofInt 64 x).msb && (BitVec.ofInt 64 y).msb && (BitVec.ofInt 64 x - BitVec.ofInt 64 y).msb ||
            (BitVec.ofInt 64 x).msb && !(BitVec.ofInt 64 y).msb && !(BitVec.ofInt 64 x - BitVec.ofInt 64 y).msb) = true := by
        rw [← h1, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      revert h2
      cases (BitVec.ofInt 64 x).msb <;> cases (BitVec.ofInt 64 y).msb <;> cases (BitVec.ofInt 64 x - BitVec.ofInt 64 y).msb <;>
        simp <;> omega
    · exact mulU_ok ha hb
    · exact mulS_ok ha hb
  · rename_i h64
    split at h
    · rename_i h32
      cases h
      subst h32
      have hr : eval θ (mkBin .i64 op (ext s a) (ext s b)) = BitVec.ofInt 64 (intOp op x y) := by
        rw [mkBin_eval, ext_ok h64 hn ha, ext_ok h64 hn hb]; exact lin_canon hop 64 x y
      have hl : eval θ (mkLow (mkBin .i64 op (ext s a) (ext s b))) = canon 32 (intOp op x y) := by
        rw [mkLow_eval, hr, lo_ofInt]; rfl
      refine good ?_ hl
      rw [mkRel_eval, hr, ext_wrap (hl.trans (canon_ne (by decide) _)), relV_ne]
      have hw := wrap_fits (it := ⟨s, 32⟩) (.inr (.inr (.inl rfl))) (intOp op x y)
      have hi := fun h => wrap_id (it := ⟨s, 32⟩) (z := intOp op x y) (.inr (.inr (.inl rfl))) h
      have hs : (s = false → -8589934592 < intOp op x y ∧ intOp op x y < 18446744073709551616) ∧
          (s = true → -4611686018427387905 < intOp op x y ∧ intOp op x y < 4611686018427387905) := by
        have h1 := fits_range hn ha.fits
        have h2 := fits_range hn hb.fits
        cases s with
        | false =>
          have h1 := h1.2 rfl
          have h2 := h2.2 rfl
          simp only [Nat.reduceEqDiff, ite_false] at h1 h2
          have h3 := lin_small hop (x := x) (y := y) (by omega) (by omega)
          have h4 := Int.mul_nonneg h1.1 h2.1
          refine ⟨fun _ => ?_, fun h => nomatch h⟩
          rcases hop with rfl | rfl | rfl <;> simp only [intOp] at h3 ⊢ <;> omega
        | true =>
          have h1 := h1.1 rfl
          have h2 := h2.1 rfl
          simp only [Nat.reduceEqDiff, ite_false] at h1 h2
          have := lin_small_s hop (x := x) (y := y) (B := 2147483648) (by omega) (by omega) (by omega)
          exact ⟨fun h => (nomatch h), fun _ => by omega⟩
      generalize intOp op x y = z at *
      generalize IT.wrap ⟨s, 32⟩ z = w at *
      simp only [IntRel.eval, bne_iff_ne, ne_eq]
      constructor
      · intro k hz; exact k (by rw [hi hz])
      · intro k e
        have e1 := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofInt] at e1
        rw [fits_iff] at hw
        unfold IT.lo IT.hi at hw
        have : z = w := by
          cases s
          · simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hw hx hy
            have hs := hs.1 rfl
            omega
          · simp only [ite_true, Nat.reduceSub, Int.reducePow] at hw
            have hx' := (fits_range hn ha.fits).1 rfl
            have hy' := (fits_range hn hb.fits).1 rfl
            simp only [Nat.reduceEqDiff, ite_false] at hx' hy'
            have hs := hs.2 rfl
            omega
        rw [this] at k
        exact k ((fits_iff _ _).mpr (by unfold IT.lo IT.hi; exact hw))
    · rename_i h32
      cases h
      have hn' : n = 8 ∨ n = 16 := by unfold Size at hn; omega
      have hwd : wd n = .i32 := by unfold wd; rw [ite_eq_right h64]
      have hvt : vt n = .i32 := by unfold vt; rw [ite_eq_right h64]
      have hr : eval θ (mkBin .i32 op a b) = canon n (intOp op x y) := by
        rw [mkBin_eval, ea, eb, ← hwd]; exact lin_canon hop n x y
      have hg := good (c := mkRel .i32 .ne (mkBin .i32 op a b) (norm ⟨s, n⟩ (mkBin .i32 op a b))) (r := mkBin .i32 op a b) ?_ hr
      · rw [hvt] at hg; exact hg
      have hno := (norm_ok (it := ⟨s, n⟩) hn hr).ev
      rw [mkRel_eval, hno, hr, ne_v]
      dsimp only
      rw [canon_lo, canon_lo]
      have hw := wrap_fits (it := ⟨s, n⟩) hn (intOp op x y)
      have hi := fun h => wrap_id (it := ⟨s, n⟩) (z := intOp op x y) hn h
      have hb1 : (s = false → -65536 < intOp op x y ∧ intOp op x y < 4294836226) ∧
          (s = true → -1073741825 < intOp op x y ∧ intOp op x y < 1073741825) := by
        unfold IT.lo IT.hi at hx hy
        constructor <;> intro hs <;> subst hs
        · have hxa : 0 ≤ x ∧ 0 ≤ y ∧ x.natAbs ≤ 65535 ∧ y.natAbs ≤ 65535 := by
            rcases hn' with rfl | rfl <;> simp at hx hy <;> omega
          have hma := mul_abs hxa.2.2.1 hxa.2.2.2
          have hmn := Int.mul_nonneg hxa.1 hxa.2.1
          rcases hop with rfl | rfl | rfl <;> simp only [intOp] <;> omega
        · have hxa : x.natAbs ≤ 32768 ∧ y.natAbs ≤ 32768 := by
            rcases hn' with rfl | rfl <;> simp at hx hy <;> omega
          have := lin_small_s hop (by omega) hxa.1 hxa.2
          omega
      generalize intOp op x y = z at *
      generalize IT.wrap ⟨s, n⟩ z = w at *
      constructor
      · intro k hz; exact k (by rw [hi hz])
      · intro k e
        have e1 := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofInt] at e1
        rw [fits_iff] at hw
        unfold IT.lo IT.hi at hw
        have : z = w := by
          rcases hn' with rfl | rfl <;> cases s <;> simp at hw hb1 <;> omega
        rw [this] at k
        exact k ((fits_iff _ _).mpr (by unfold IT.lo IT.hi; exact hw))

def Any (it : IT) : Prop := it = ⟨false, 1⟩ ∨ Size it.bits
instance (it : IT) : Decidable (Any it) := inferInstanceAs (Decidable (_ ∨ _))

theorem canon_inj' {it : IT} (h : Any it) {x y : Int} (hx : it.fits x = true) (hy : it.fits y = true)
    (e : canon it.bits x = canon it.bits y) : x = y := by
  rcases h with rfl | h
  · rw [fits_iff] at hx hy
    unfold IT.lo IT.hi at hx hy
    have e2 := congrArg BitVec.toNat e
    simp only [canon, Nat.reduceEqDiff, ite_false, up_toNat, BitVec.toNat_ofInt, Bool.false_eq_true,
      Int.reducePow, Nat.reducePow] at hx hy e2
    omega
  · exact canon_inj h hx hy e

theorem rel_eq {it : IT} (h : Any it) {θ : Env} {a b : Tm} {x y : Int} (ha : IsInt it θ a x) (hb : IsInt it θ b y) :
    eval θ (mkRel (wd it.bits) .eq a b) = b2 (x == y) := by
  rw [mkRel_eval, ha.ev, hb.ev, relV_b2]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq]
  have hi := canon_inj' h ha.fits hb.fits
  by_cases hn : it.bits = 64
  · simp only [wd, hn, ite_true, IntRel.eval, beq_iff_eq]
    exact ⟨fun e => hi (by rw [hn]; exact e), fun e => by rw [e]⟩
  · simp only [wd, hn, ite_false, IntRel.eval, beq_iff_eq, canon_lo]
    exact ⟨fun e => hi (by rw [canon_ne hn, canon_ne hn, e]), fun e => by rw [e]⟩

def ltOp (it : IT) : IntRel := if it.signed then .ltS else .ltU

theorem rel_lt {it : IT} (h : Any it) {θ : Env} {a b : Tm} {x y : Int} (ha : IsInt it θ a x) (hb : IsInt it θ b y) :
    eval θ (mkRel (wd it.bits) (ltOp it) a b) = b2 (decide (x < y)) := by
  rw [mkRel_eval, ha.ev, hb.ev, relV_b2]
  congr 1
  obtain ⟨s, n⟩ := it
  have hx := ha.fits
  have hy := hb.fits
  rcases h with h | h
  · cases h
    rw [fits_iff] at hx hy
    unfold IT.lo IT.hi at hx hy
    simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx hy
    simp only [wd, Nat.reduceEqDiff, ite_false, ltOp, Bool.false_eq_true, IntRel.eval, BitVec.ult, canon_lo, BitVec.toNat_ofInt]
    rw [decide_eq_decide]; omega
  · have hx := fits_range h hx
    have hy := fits_range h hy
    by_cases hn : n = 64
    · subst hn
      cases s with
      | true =>
        have hx := hx.1 rfl
        have hy := hy.1 rfl
        simp only [ite_true] at hx hy
        simp only [wd, ite_true, ltOp, IntRel.eval, BitVec.slt, canon]
        rw [toInt_ofInt64 (by omega), toInt_ofInt64 (by omega)]
      | false =>
        have hx := hx.2 rfl
        have hy := hy.2 rfl
        simp only [ite_true] at hx hy
        simp only [wd, ite_true, ltOp, Bool.false_eq_true, ite_false, IntRel.eval, BitVec.ult, canon, BitVec.toNat_ofInt]
        rw [decide_eq_decide]; omega
    · cases s with
      | true =>
        have hx := hx.1 rfl
        have hy := hy.1 rfl
        simp only [hn, ite_false] at hx hy
        simp only [wd, hn, ite_false, ltOp, ite_true, IntRel.eval, BitVec.slt, canon_lo]
        rw [toInt_ofInt32 (by omega), toInt_ofInt32 (by omega)]
      | false =>
        have hx := hx.2 rfl
        have hy := hy.2 rfl
        simp only [hn, ite_false] at hx hy
        simp only [wd, hn, ite_false, ltOp, Bool.false_eq_true, IntRel.eval, BitVec.ult, canon_lo, BitVec.toNat_ofInt]
        rw [decide_eq_decide]; omega

def lit (it : IT) (z : Int) : Tm := .const (canon it.bits z)

theorem lit_ok {it : IT} {θ : Env} {z : Int} (h : it.fits z = true) : IsInt it θ (lit it z) z := ⟨h, rfl⟩

def cmp (it : IT) (o : Ir.Total) (a b : Tm) : Option Tm :=
  match o with
  | .eq => some (mkRel (wd it.bits) .eq a b)
  | .ne => some (mkNot (mkRel (wd it.bits) .eq a b))
  | .lt => some (mkRel (wd it.bits) (ltOp it) a b)
  | .gt => some (mkRel (wd it.bits) (ltOp it) b a)
  | .le => some (mkNot (mkRel (wd it.bits) (ltOp it) b a))
  | .ge => some (mkNot (mkRel (wd it.bits) (ltOp it) a b))
  | _ => none

def cmpV (o : Ir.Total) (x y : Int) : Bool :=
  match o with
  | .eq => x == y | .ne => !(x == y) | .lt => decide (x < y) | .gt => decide (y < x)
  | .le => decide (x ≤ y) | .ge => decide (y ≤ x) | _ => false

theorem cmp_ok {it : IT} (h : Any it) {θ : Env} {a b c : Tm} {x y : Int} {o : Ir.Total} (ha : IsInt it θ a x)
    (hb : IsInt it θ b y) (hc : cmp it o a b = some c) : eval θ c = b2 (cmpV o x y) := by
  unfold cmp at hc
  split at hc <;> cases hc
  · exact rel_eq h ha hb
  · rw [mkNot_eval, rel_eq h ha hb, not_v]; rfl
  · exact rel_lt h ha hb
  · exact rel_lt h hb ha
  · rw [mkNot_eval, rel_lt h hb ha, not_v]; congr 1; unfold cmpV; rw [Bool.eq_iff_iff]; simp
  · rw [mkNot_eval, rel_lt h ha hb, not_v]; congr 1; unfold cmpV; rw [Bool.eq_iff_iff]; simp

theorem bit_is {θ : Env} {c : Tm} {b : Bool} (h : eval θ c = b2 b) : IsInt ⟨false, 1⟩ θ c (if b then 1 else 0) := by
  refine ⟨by cases b <;> decide, ?_⟩
  rw [h]; cases b <;> decide

def minI (n : Nat) : Int := -(2 ^ (n - 1) : Nat)

def divOp (rem s : Bool) : IntBin := match rem, s with
  | false, true => .divS | false, false => .divU | true, true => .remS | true, false => .remU

def divRem (it : IT) (rem : Bool) (a b : Tm) : Plan :=
  let w := wd it.bits
  let op := divOp rem it.signed
  let v : Plan := .val [⟨vt it.bits, mkBin w op a b⟩]
  let ov := fun m => mkBin .i32 .and (mkRel w .eq b (lit it (-1))) (mkRel w .eq a (lit it m))
  .ite (mkRel w .eq b (.const 0)) (.trap .divByZero)
    (if it.signed then .ite (ov (minI it.bits)) (.trap .overflow)
      (if it.bits < 32 then .ite (ov (minI 32)) .none v else v)
    else v)

def divRes (it : IT) (rem : Bool) (x y : Int) : Ir.Res :=
  if y = 0 then .trap .divByZero
  else if rem then (if it.fits (x.tdiv y) then .ok (x.tmod y) else .trap .overflow) else it.keep (x.tdiv y)

theorem rem_gen {w : Nat} {x y : Int} (hx : (BitVec.ofInt w x).toInt = x) (hy : (BitVec.ofInt w y).toInt = y)
    (h0 : y ≠ 0) : tot IntBin.remS (BitVec.ofInt w x) (BitVec.ofInt w y) = BitVec.ofInt w (x.tmod y) := by
  have hn : BitVec.ofInt w y ≠ 0 := fun e => h0 (by rw [← hy, e]; exact BitVec.toInt_zero)
  unfold tot IntBin.eval
  dsimp only
  rw [ite_eq_right hn]
  dsimp only
  rw [← BitVec.ofInt_toInt (x := (BitVec.ofInt w x).srem (BitVec.ofInt w y)), BitVec.toInt_srem, hx, hy]

theorem divU_gen {w : Nat} {x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (h0 : y ≠ 0) :
    tot IntBin.divU (BitVec.ofInt w x) (BitVec.ofInt w y) = BitVec.ofInt w ((x / y : Nat) : Int) ∧
    tot IntBin.remU (BitVec.ofInt w x) (BitVec.ofInt w y) = BitVec.ofInt w ((x % y : Nat) : Int) := by
  simp only [BitVec.ofInt_natCast]
  have hn : BitVec.ofNat w y ≠ 0 := fun e => h0 (by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy] at this
    simpa using this)
  have hd : x / y < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  have hm : x % y < 2 ^ w := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
  constructor <;>
  · unfold tot IntBin.eval
    dsimp only
    rw [ite_eq_right hn]
    dsimp only
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.udiv_eq, BitVec.umod_eq, BitVec.toNat_udiv, BitVec.toNat_umod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hm]

theorem tdiv_fits {it : IT} (h : Size it.bits) {x y : Int} (hx : it.fits x = true) (hy : it.fits y = true) (h0 : y ≠ 0) :
    it.fits (x.tdiv y) = true ↔ ¬ (it.signed = true ∧ x = minI it.bits ∧ y = -1) := by
  obtain ⟨s, n⟩ := it
  have hx' := (fits_iff _ _).mp hx
  have hy' := (fits_iff _ _).mp hy
  rw [fits_iff]
  unfold IT.lo IT.hi at hx' hy' ⊢
  unfold minI
  have ha := tdiv_abs x y
  dsimp only at h ⊢
  cases s with
  | false =>
    simp only [Bool.false_eq_true, ite_false, false_and, not_false_iff, iff_true] at hx' hy' ⊢
    rw [Int.tdiv_eq_ediv_of_nonneg hx'.1]
    exact ⟨Int.ediv_nonneg hx'.1 hy'.1, Int.le_trans (Int.ediv_le_self _ hx'.1) hx'.2⟩
  | true =>
    simp only [ite_true, true_and] at hx' hy' ⊢
    by_cases h1 : y = 1
    · subst h1
      rw [Int.tdiv_one]
      exact ⟨fun _ k => absurd k.2 (by decide), fun _ => hx'⟩
    · by_cases h2 : y = -1
      · subst h2
        rw [Int.tdiv_neg, Int.tdiv_one]
        rcases h with rfl | rfl | rfl | rfl <;> simp at hx' ⊢ <;> omega
      · have h3 : 2 ≤ y.natAbs := by omega
        have h4 : x.natAbs / y.natAbs ≤ x.natAbs / 2 := Nat.div_le_div_left h3 (by decide)
        refine ⟨fun _ k => h2 k.2, fun _ => ?_⟩
        rcases h with rfl | rfl | rfl | rfl <;> simp at hx' ⊢ <;> omega

theorem tmod_fits {it : IT} (h : Size it.bits) {x y : Int} (hx : it.fits x = true) : it.fits (x.tmod y) = true := by
  obtain ⟨s, n⟩ := it
  have hx' := (fits_iff _ _).mp hx
  rw [fits_iff]
  unfold IT.lo IT.hi at hx' ⊢
  have h1 : (x.tmod y).natAbs ≤ x.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
  have h2 : 0 ≤ x → 0 ≤ x.tmod y := fun h => Int.tmod_nonneg _ h
  have h3 : x ≤ 0 → x.tmod y ≤ 0 := fun h => by
    have := Int.tmod_nonneg (a := -x) y (by omega)
    rw [Int.neg_tmod] at this
    omega
  dsimp only at h
  rcases h with rfl | rfl | rfl | rfl <;> cases s <;> simp at hx' ⊢ <;> omega

theorem canon_neg1 {n : Nat} (h : Size n) : (IT.mk true n).fits (-1) = true ∧ (IT.mk true n).fits (minI n) = true := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem divRem_ok {it : IT} {θ : Env} {rem : Bool} {a b : Tm} {x y : Int} (hn : Size it.bits)
    (ha : IsInt it θ a x) (hb : IsInt it θ b y) : Fine it θ (divRes it rem x y) (divRem it rem a b) := by
  have hz : it.fits 0 = true := by obtain ⟨s, n⟩ := it; dsimp only at hn; rcases hn with rfl | rfl | rfl | rfl <;> cases s <;> decide
  have hc0 : canon it.bits 0 = 0 := by unfold canon; split <;> rfl
  have e0 : eval θ (mkRel (wd it.bits) .eq b (.const 0)) = b2 (y == 0) := by
    rw [← rel_eq (.inr hn) hb (lit_ok (θ := θ) hz), mkRel_eval, mkRel_eval]; simp only [eval, lit, hc0]
  have hfd := tdiv_fits hn ha.fits hb.fits
  have hfm := tmod_fits hn (y := y) ha.fits
  unfold divRem divRes
  refine .split (fun h => ?_) (fun h => ?_)
  · rw [e0, b2_ne, beq_iff_eq] at h
    rw [ite_eq_left h]
    exact .trap rfl
  rw [e0, b2_zero, beq_eq_false_iff_ne] at h
  rw [ite_eq_right h]
  have hval : ∀ (z : Int), z = (if rem then x.tmod y else x.tdiv y) → ¬ (it.signed = true ∧ x = minI it.bits ∧ y = -1) →
      eval θ (mkBin (wd it.bits) (divOp rem it.signed) a b) = canon it.bits z := by
    intro z hz' hov
    obtain ⟨s, n⟩ := it
    have rx := fits_range hn ha.fits
    have ry := fits_range hn hb.fits
    rw [mkBin_eval, ha.ev, hb.ev]
    dsimp only at hn ⊢
    unfold divOp
    cases s with
    | true =>
      have rx := rx.1 rfl
      have ry := ry.1 rfl
      by_cases h64 : n = 64
      · subst h64
        simp only [ite_true] at rx ry
        have hx1 := toInt_ofInt64 (x := x) (by omega)
        have hy1 := toInt_ofInt64 (x := y) (by omega)
        cases rem
        · simp only [Bool.false_eq_true, ite_false] at hz'
          simp only [wd, ite_true, binV, canon]
          rw [div_gen hx1 hy1 h, hz']
          rintro ⟨e1, e2⟩
          have e1 := congrArg BitVec.toInt e1
          have e2 := congrArg BitVec.toInt e2
          rw [hx1] at e1
          rw [hy1] at e2
          exact hov ⟨rfl, e1, e2⟩
        · simp only [ite_true] at hz'
          simp only [wd, ite_true, binV, canon]
          rw [rem_gen hx1 hy1 h, hz']
      · simp only [h64, ite_false] at rx ry
        have hx1 := toInt_ofInt32 (x := x) (by omega)
        have hy1 := toInt_ofInt32 (x := y) (by omega)
        cases rem
        · simp only [Bool.false_eq_true, ite_false] at hz'
          simp only [wd, h64, ite_false, binV, lo_up, canon_ne h64]
          rw [div_gen hx1 hy1 h, hz']
          rintro ⟨e1, e2⟩
          have e1 := congrArg BitVec.toInt e1
          have e2 := congrArg BitVec.toInt e2
          rw [hx1] at e1
          rw [hy1] at e2
          have hx' := (fits_iff _ _).mp ha.fits
          unfold IT.lo IT.hi at hx'
          refine hov ⟨rfl, ?_, e2⟩
          have e3 : x = -2147483648 := e1
          unfold minI
          rcases hn with rfl | rfl | rfl | rfl <;> simp at hx' ⊢ <;> omega
        · simp only [ite_true] at hz'
          simp only [wd, h64, ite_false, binV, lo_up, canon_ne h64]
          rw [rem_gen hx1 hy1 h, hz']
    | false =>
      have rx := rx.2 rfl
      have ry := ry.2 rfl
      obtain ⟨x', rfl⟩ := Int.eq_ofNat_of_zero_le (a := x) (by split at rx <;> omega)
      obtain ⟨y', rfl⟩ := Int.eq_ofNat_of_zero_le (a := y) (by split at ry <;> omega)
      have hz2 : z = if rem then ((x' % y' : Nat) : Int) else ((x' / y' : Nat) : Int) := by
        rw [hz']; cases rem <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> rfl
      by_cases h64 : n = 64
      · subst h64
        simp only [ite_true] at rx ry
        have hg := divU_gen (w := 64) (x := x') (y := y') (by omega) (by omega) (by omega)
        cases rem
        · simp only [Bool.false_eq_true, ite_false] at hz2
          simp only [wd, ite_true, binV, canon]
          rw [hg.1, hz2]
        · simp only [ite_true] at hz2
          simp only [wd, ite_true, binV, canon]
          rw [hg.2, hz2]
      · simp only [h64, ite_false] at rx ry
        have hg := divU_gen (w := 32) (x := x') (y := y') (by omega) (by omega) (by omega)
        cases rem
        · simp only [Bool.false_eq_true, ite_false] at hz2
          simp only [wd, h64, ite_false, binV, lo_up, canon_ne h64]
          rw [hg.1, hz2]
        · simp only [ite_true] at hz2
          simp only [wd, h64, ite_false, binV, lo_up, canon_ne h64]
          rw [hg.2, hz2]
  have hres : ¬ (it.signed = true ∧ x = minI it.bits ∧ y = -1) → Fine it θ
      (if rem then (if it.fits (x.tdiv y) then .ok (x.tmod y) else .trap .overflow) else it.keep (x.tdiv y))
      (.val [⟨vt it.bits, mkBin (wd it.bits) (divOp rem it.signed) a b⟩]) := by
    intro hov
    have hf := (hfd h).mpr hov
    cases rem with
    | true =>
      simp only [ite_true, hf]
      exact .val ⟨_, _, rfl, rfl, hfm, hval _ rfl hov⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact .val ⟨_, _, keep_ok hf, rfl, hf, hval _ rfl hov⟩
  by_cases hs : it.signed = true
  · rw [ite_eq_left hs]
    have hsg : (IT.mk true it.bits) = it := by obtain ⟨s, n⟩ := it; dsimp only at hs ⊢; rw [hs]
    have hm := canon_neg1 hn
    rw [hsg] at hm
    have eov : ∀ m, it.fits m = true → eval θ (mkBin .i32 .and (mkRel (wd it.bits) .eq b (lit it (-1))) (mkRel (wd it.bits) .eq a (lit it m))) =
        b2 (y == -1 && x == m) := by
      intro m hmf
      rw [mkBin_eval, rel_eq (.inr hn) hb (lit_ok hm.1), rel_eq (.inr hn) ha (lit_ok hmf), and_v]
    refine .split (fun k => ?_) (fun k => ?_)
    · rw [eov _ hm.2, b2_ne, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at k
      have hf : ¬ it.fits (x.tdiv y) = true := fun hf => (hfd h).mp hf ⟨hs, k.2, k.1⟩
      cases rem with
      | true => simp only [ite_true, hf]; exact .trap rfl
      | false => simp only [Bool.false_eq_true, ite_false]; exact .trap (keep_no hf)
    · rw [eov _ hm.2, b2_zero] at k
      have hov : ¬ (it.signed = true ∧ x = minI it.bits ∧ y = -1) := by
        rintro ⟨_, e1, e2⟩
        rw [e1, e2] at k
        simp at k
      by_cases h32 : it.bits < 32
      · rw [ite_eq_left h32]
        refine .no ?_ (hres hov)
        rw [mkBin_eval, mkRel_eval θ _ _ a, ha.ev]
        have h64 : it.bits ≠ 64 := by omega
        have : relV (wd it.bits) .eq (canon it.bits x) (eval θ (lit it (minI 32))) = b2 false := by
          rw [relV_b2]
          congr 1
          simp only [wd, h64, ite_false, IntRel.eval, lit, eval, canon_lo, beq_eq_false_iff_ne, ne_eq]
          intro e
          have e1 := congrArg BitVec.toNat e
          have hx' := (fits_iff _ _).mp ha.fits
          unfold IT.lo IT.hi at hx'
          unfold minI at e1
          simp only [BitVec.toNat_ofInt] at e1
          obtain ⟨s, n⟩ := it
          dsimp only at *
          subst hs
          rcases hn with rfl | rfl | rfl | rfl <;> simp at hx' e1 h32 <;> omega
        rw [this, rel_eq (.inr hn) hb (lit_ok hm.1), and_v, Bool.and_false]
        rfl
      · rw [ite_eq_right h32]
        exact hres hov
  · rw [ite_eq_right hs]
    exact hres fun k => hs k.1

end WasmLeaf
