import WasmLeaf.Arith

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp Memory Value ValTy)
open Ir (IT)

def negP (it : IT) (a : Tm) : Option Plan :=
  if it.signed then
    some (.ite (mkRel (wd it.bits) .eq a (lit it (minI it.bits))) (.trap .overflow)
      (.val [⟨vt it.bits, norm it (mkBin (wd it.bits) .sub (.const 0) a)⟩]))
  else none

theorem canon_zero (n : Nat) : canon n 0 = 0 := by unfold canon; split <;> rfl

theorem negP_ok {it : IT} {θ : Env} {a : Tm} {x : Int} {p : Plan} (hn : Size it.bits) (ha : IsInt it θ a x)
    (h : negP it a = some p) : Fine it θ (it.keep (-x)) p := by
  unfold negP at h
  split at h
  · rename_i hs
    cases h
    have hsg : (IT.mk true it.bits) = it := by obtain ⟨s, n⟩ := it; dsimp only at hs ⊢; rw [hs]
    have hm := canon_neg1 hn
    rw [hsg] at hm
    have hc : it.fits (-x) = true ↔ ¬ x = minI it.bits := by
      have hx := (fits_iff _ _).mp ha.fits
      rw [fits_iff]
      unfold IT.lo IT.hi at hx ⊢
      unfold minI
      rw [hs] at hx ⊢
      rcases hn with e | e | e | e <;> rw [e] at hx ⊢ <;> simp at hx ⊢ <;> omega
    refine .split (fun k => ?_) (fun k => ?_)
    · rw [rel_eq (.inr hn) ha (lit_ok hm.2), b2_ne, beq_iff_eq] at k
      exact .trap (keep_no fun hf => hc.mp hf k)
    · rw [rel_eq (.inr hn) ha (lit_ok hm.2), b2_zero, beq_eq_false_iff_ne] at k
      have hf := hc.mpr k
      refine .val ⟨_, _, keep_ok hf, rfl, ?_⟩
      have h1 : eval θ (mkBin (wd it.bits) .sub (.const 0) a) = canon it.bits (-x) := by
        rw [mkBin_eval, ha.ev]
        have := canon_sub it.bits 0 x
        rw [canon_zero, Int.zero_sub] at this
        exact this
      have h2 := norm_ok hn h1
      rwa [wrap_id hn hf] at h2
  · cases h

def amtLit (m : Nat) (n : Nat) : Tm := .const (canon m n)

def conv (n m : Nat) (k : Tm) : Tm := if (n = 64) = (m = 64) then k else mkLow k

def shOp (shr s : Bool) : IntBin := if shr then (if s then .shrS else .shrU) else .shl

def shVal (it : IT) (shr : Bool) (a k : Tm) : Plan :=
  let v := mkBin (wd it.bits) (shOp shr it.signed) a k
  .val [⟨vt it.bits, if shr then v else norm it v⟩]

def shift (it : IT) (shr : Bool) (am : IT) (a k : Tm) : Plan :=
  .ite (mkRel (wd am.bits) .geU k (amtLit am.bits it.bits)) (.trap .overflow) (shVal it shr a (conv it.bits am.bits k))

def shiftWrap (it : IT) (shr : Bool) (am : IT) (a k : Tm) : Plan :=
  shVal it shr a (mkBin (wd it.bits) .and (conv it.bits am.bits k) (.const (BitVec.ofNat 64 (it.bits - 1))))

theorem shl_int {w : Nat} (x : Int) (k : Nat) : BitVec.ofInt w x <<< k = BitVec.ofInt w (x * 2 ^ k) := by
  rw [BitVec.ofInt_mul]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
  have : (BitVec.ofInt w (2 ^ k)).toNat = 2 ^ k % 2 ^ w := by
    have h : ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := by rw [Int.natCast_pow]; rfl
    rw [h, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  rw [this, Nat.mul_mod_mod]

theorem shrS_int {w : Nat} {x : Int} (hx : (BitVec.ofInt w x).toInt = x) (k : Nat) :
    (BitVec.ofInt w x).sshiftRight k = BitVec.ofInt w (x / 2 ^ k) := by
  rw [← BitVec.ofInt_toInt (x := (BitVec.ofInt w x).sshiftRight k), BitVec.toInt_sshiftRight, hx, Int.shiftRight_eq_div_pow]
  rfl

theorem shrU_int {w : Nat} {x : Nat} (hx : x < 2 ^ w) (k : Nat) :
    (BitVec.ofInt w x) >>> k = BitVec.ofInt w ((x : Int) / 2 ^ k) := by
  have h : ((x : Int) / 2 ^ k) = ((x / 2 ^ k : Nat) : Int) := by
    rw [Int.natCast_ediv, Int.natCast_pow]; rfl
  rw [h, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem div_pow_fits {it : IT} {x : Int} (h : it.fits x = true) (k : Nat) : it.fits (x / 2 ^ k) = true := by
  have hp : (1 : Int) ≤ 2 ^ k := by
    have : ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := by rw [Int.natCast_pow]; rfl
    rw [this]; have := Nat.two_pow_pos k; omega
  rw [fits_iff] at h ⊢
  have hl : it.lo ≤ 0 := by
    unfold IT.lo
    split
    · have : (0 : Int) ≤ 2 ^ (it.bits - 1) := Int.pow_nonneg (by decide)
      omega
    · exact Int.le_refl _
  have hh : -1 ≤ it.hi := by
    unfold IT.hi
    split
    · have : (0 : Int) ≤ 2 ^ (it.bits - 1) := Int.pow_nonneg (by decide)
      omega
    · have : (0 : Int) ≤ 2 ^ it.bits := Int.pow_nonneg (by decide)
      omega
  by_cases h0 : 0 ≤ x
  · have h1 : 0 ≤ x / 2 ^ k := Int.ediv_nonneg h0 (by omega)
    have h2 : x / 2 ^ k ≤ x := Int.ediv_le_self _ h0
    omega
  · have h1 : x / 2 ^ k < 0 := Int.ediv_neg_of_neg_of_pos (by omega) (by omega)
    have h2 : x ≤ x / 2 ^ k := by
      rw [Int.le_ediv_iff_mul_le (by omega)]
      have := Int.mul_le_mul_of_nonpos_left (a := x) (b := 2 ^ k) (c := 1) (by omega) hp
      omega
    omega

theorem shVal_ok {it : IT} {θ : Env} {shr : Bool} {a k : Tm} {x : Int} {j : Nat} (hn : Size it.bits) (ha : IsInt it θ a x)
    (hk : (eval θ k).toNat = j) (hj : j < it.bits) :
    Fine it θ (.ok (if shr then x / 2 ^ j else it.wrap (x * 2 ^ j))) (shVal it shr a k) := by
  refine .val ⟨_, _, rfl, rfl, ?_⟩
  have rx := fits_range hn ha.fits
  have hj64 : j < 64 := by rcases hn with e | e | e | e <;> omega
  cases shr with
  | false =>
    simp only [Bool.false_eq_true, ite_false, shOp]
    refine norm_ok hn ?_
    rw [mkBin_eval, ha.ev]
    by_cases h64 : it.bits = 64
    · simp only [wd, canon, h64, ite_true, binV, tot, IntBin.eval, hk]
      rw [Nat.mod_eq_of_lt hj64, shl_int]
    · have hj32 : j < 32 := by rcases hn with e | e | e | e <;> omega
      simp only [wd, h64, ite_false, binV, tot, IntBin.eval, canon_ne h64, lo_up, lo_toNat, hk]
      rw [Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega), Nat.mod_eq_of_lt hj32, shl_int]
  | true =>
    simp only [ite_true, shOp]
    refine ⟨div_pow_fits ha.fits j, ?_⟩
    rw [mkBin_eval, ha.ev]
    obtain ⟨s, n⟩ := it
    dsimp only at hn hj rx ⊢
    by_cases h64 : n = 64
    · simp only [wd, canon, h64, ite_true] at rx ⊢
      cases s with
      | true =>
        simp only [ite_true, binV, tot, IntBin.eval, hk]
        rw [Nat.mod_eq_of_lt hj64, shrS_int (toInt_ofInt64 (rx.1 rfl))]
      | false =>
        have rx := rx.2 rfl
        obtain ⟨x', rfl⟩ := Int.eq_ofNat_of_zero_le rx.1
        simp only [Bool.false_eq_true, ite_false, binV, tot, IntBin.eval, hk]
        rw [Nat.mod_eq_of_lt hj64, shrU_int (by omega)]
    · have hj32 : j < 32 := by rcases hn with e | e | e | e <;> omega
      simp only [wd, h64, ite_false, canon_ne h64] at rx ⊢
      cases s with
      | true =>
        simp only [ite_true, binV, tot, IntBin.eval, lo_up, lo_toNat, hk]
        rw [Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega), Nat.mod_eq_of_lt hj32, shrS_int (toInt_ofInt32 (rx.1 rfl))]
      | false =>
        have rx := rx.2 rfl
        obtain ⟨x', rfl⟩ := Int.eq_ofNat_of_zero_le rx.1
        simp only [Bool.false_eq_true, ite_false, binV, tot, IntBin.eval, lo_up, lo_toNat, hk]
        rw [Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega), Nat.mod_eq_of_lt hj32, shrU_int (by omega)]

theorem conv_nat {n : Nat} {am : IT} {θ : Env} {k : Tm} {z : Int} (_ : Size am.bits) (hk : IsInt am θ k z) (h0 : 0 ≤ z)
    (h1 : z < 4294967296) : (eval θ (conv n am.bits k)).toNat = z.toNat := by
  have e : (eval θ k).toNat = z.toNat := by
    rw [hk.ev]
    unfold canon
    split
    · rw [BitVec.toNat_ofInt]; omega
    · rw [up_toNat, BitVec.toNat_ofInt]; omega
  unfold conv
  split
  · exact e
  · rw [mkLow_eval, up_toNat, lo_toNat, e]; omega

theorem amt_nat {am : IT} {θ : Env} {k : Tm} {z : Int} (hm : Size am.bits) (hk : IsInt am θ k z) {n : Nat} (hn : n ≤ 64) :
    eval θ (mkRel (wd am.bits) .geU k (amtLit am.bits n)) ≠ 0 ↔ ¬ (0 ≤ z ∧ z < n) := by
  rw [mkRel_eval, hk.ev, relV_ne]
  have rx := fits_range hm hk.fits
  obtain ⟨s, m⟩ := am
  dsimp only at hm rx ⊢
  by_cases h64 : m = 64
  · simp only [wd, amtLit, h64, ite_true, eval, canon, IntRel.eval, BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofInt] at rx ⊢
    cases s
    · have rx := rx.2 rfl; omega
    · have rx := rx.1 rfl; omega
  · simp only [wd, amtLit, h64, ite_false, eval, canon_lo, IntRel.eval, BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofInt] at rx ⊢
    cases s
    · have rx := rx.2 rfl; omega
    · have rx := rx.1 rfl; omega

def shRes (it : IT) (shr : Bool) (x z : Int) : Ir.Res :=
  match it.amount z with
  | some k => .ok (if shr then x / 2 ^ k else it.wrap (x * 2 ^ k))
  | none => .trap .overflow

theorem shift_ok {it am : IT} {θ : Env} {shr : Bool} {a k : Tm} {x z : Int} (hn : Size it.bits) (hm : Size am.bits)
    (ha : IsInt it θ a x) (hk : IsInt am θ k z) : Fine it θ (shRes it shr x z) (shift it shr am a k) := by
  have hb : it.bits ≤ 64 := by rcases hn with e | e | e | e <;> omega
  refine .split (fun h => ?_) (fun h => ?_)
  · rw [amt_nat hm hk hb] at h
    refine .trap ?_
    unfold shRes IT.amount
    rw [ite_eq_right h]
  · have h : 0 ≤ z ∧ z < it.bits := Decidable.byContradiction fun e => (amt_nat hm hk hb).mpr e h
    unfold shRes IT.amount
    rw [ite_eq_left h]
    exact shVal_ok hn ha (conv_nat hm hk h.1 (by omega)) (by omega)

theorem shiftWrap_ok {it am : IT} {θ : Env} {shr : Bool} {a k : Tm} {x z : Int} (hn : Size it.bits) (_ : Size am.bits)
    (ha : IsInt it θ a x) (hk : IsInt am θ k z) :
    Fine it θ (.ok (if shr then x / 2 ^ (it.masked z) else it.wrap (x * 2 ^ (it.masked z)))) (shiftWrap it shr am a k) := by
  refine shVal_ok hn ha ?_ ?_
  · have hc : ∃ r : Nat, (eval θ (conv it.bits am.bits k)).toNat % 2 ^ 32 = r ∧ (z % 4294967296).toNat = r := by
      refine ⟨_, rfl, ?_⟩
      have e : (eval θ k).toNat % 2 ^ 32 = (z % 4294967296).toNat := by
        rw [hk.ev]
        unfold canon
        split
        · rw [BitVec.toNat_ofInt]; omega
        · rw [up_toNat, BitVec.toNat_ofInt]; omega
      unfold conv
      split
      · exact e.symm
      · rw [mkLow_eval, up_toNat, lo_toNat, e]; omega
    obtain ⟨r, h1, h2⟩ := hc
    rw [mkBin_eval]
    unfold IT.masked
    rcases hn with e | e | e | e <;> rw [e] at h1 ⊢ <;>
      simp only [wd, Nat.reduceEqDiff, ite_false, ite_true, binV, tot, IntBin.eval, up_toNat, BitVec.toNat_and, lo_toNat, h1, eval,
        BitVec.toNat_ofNat, Nat.reduceSub, Nat.reducePow, Nat.reduceMod]
    · rw [show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    · rw [show 15 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    · rw [show 31 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    · rw [show 63 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
  · unfold IT.masked
    rcases hn with e | e | e | e <;> rw [e] <;> omega

def castP (src dst : IT) (a : Tm) : Tm :=
  norm dst (if (src.bits = 64) = (dst.bits = 64) then a else if src.bits = 64 then mkLow a else ext src.signed a)

theorem ext_ok1 {θ : Env} {a : Tm} {z : Int} (h : IsInt ⟨false, 1⟩ θ a z) : eval θ (ext false a) = BitVec.ofInt 64 z := by
  have h2 := (fits_iff _ _).mp h.fits
  unfold IT.lo IT.hi at h2
  simp only [Bool.false_eq_true, ite_false, Int.reducePow] at h2
  unfold ext
  simp only [Bool.false_eq_true, ite_false, mkLow_eval, h.ev, canon_lo]
  apply BitVec.eq_of_toNat_eq
  rw [up_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega

theorem castP_ok {src dst : IT} {θ : Env} {a : Tm} {z : Int} (hs : Any src) (hd : Size dst.bits) (ha : IsInt src θ a z) :
    IsInt dst θ (castP src dst a) (dst.wrap z) := by
  unfold castP
  refine norm_ok hd ?_
  split
  · rename_i h
    rw [ha.ev]
    by_cases h64 : dst.bits = 64
    · have : src.bits = 64 := by rw [h]; exact h64
      rw [this, h64]
    · have : ¬ src.bits = 64 := by rw [h]; exact h64
      rw [canon_ne this, canon_ne h64]
  · rename_i h
    split
    · rename_i h64
      have : dst.bits ≠ 64 := fun e => h (by rw [h64, e])
      rw [mkLow_eval, ha.ev, canon_lo, canon_ne this]
    · rename_i h64
      have : dst.bits = 64 := Decidable.byContradiction fun e => h (by simp [h64, e])
      rw [this]
      rcases hs with rfl | hs
      · exact ext_ok1 ha
      · exact ext_ok h64 hs ha

end WasmLeaf
