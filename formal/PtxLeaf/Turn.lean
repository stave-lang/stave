import PtxLeaf.Count
import PtxLeaf.Shift
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep)

variable {ρ : Rho}

theorem ofBits_bit : ∀ (l : List Bool) (i : Nat), (Ir.ofBits l).testBit i = l.getD i false
  | [], i => by simp [Ir.ofBits]
  | b :: l, i => by
    have e : Ir.ofBits (b :: l) = (if b then 1 else 0) + 2 * Ir.ofBits l := rfl
    rw [e]
    cases i with
    | zero => cases b <;> simp [Nat.testBit_zero, Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ, show ((if b = true then 1 else 0) + 2 * Ir.ofBits l) / 2 = Ir.ofBits l by cases b <;> simp <;> omega,
        ofBits_bit l i]
      rfl

theorem bitsOf_get {n r i : Nat} (h : i < n) : (Ir.bitsOf n r).getD i false = r.testBit i := by
  unfold Ir.bitsOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem wrap_same {t : Ir.IT} {a b : Int} (h : t.rep a = t.rep b) : t.wrap a = t.wrap b := by unfold Ir.IT.wrap; rw [h]

theorem rep_nat (s : Bool) (n v : Nat) : (Ir.IT.mk s n).rep (v : Int) = v % 2 ^ n := by
  unfold Ir.IT.rep
  simp only
  rw [← Int.natCast_emod, Int.toNat_natCast]

theorem W_toNat {m : Nat} (v : BitVec 64) : W m (v.toNat : Int) = keep m v := by rw [W_nat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem turned {s : Bool} {n : Nat} {f : List Bool → List Bool} {x : Int} {v : BitVec 64}
    (hb : ∀ i, i < n → v.getLsbD i = (f (Ir.bitsOf n ((Ir.IT.mk s n).rep x))).getD i false) :
    (Ir.IT.mk s n).wrap (v.toNat : Int) = (Ir.IT.mk s n).map f x := by
  unfold Ir.IT.map
  refine wrap_same ?_
  rw [rep_nat, rep_nat]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, ofBits_bit]
  by_cases h : i < n
  · rw [← hb i h]; rfl
  · simp [h]

theorem turned_ok {s : Bool} {w : Ir.IntW} {f : List Bool → List Bool} {x : Int} {e : E} {v : BitVec 64}
    (he : e.eval ρ = keep (regW w.bits) v)
    (hb : ∀ i, i < w.bits → v.getLsbD i = (f (Ir.bitsOf w.bits ((Ir.IT.mk s w.bits).rep x))).getD i false) :
    (wrapE s w.bits e).eval ρ = W (regW w.bits) ((Ir.IT.mk s w.bits).map f x) := by
  rw [wrapE_ok (s := s) (z := (v.toNat : Int)) (by rw [he, W_toNat]), turned hb]

theorem wrapE_wide {s : Bool} {n : Nat} {e : E} (h : n ≠ 8) : wrapE s n e = e := by unfold wrapE; rw [ite_eq_right h]

theorem narrow_or {w : Ir.IntW} (h64 : ¬w.bits = 64) (h32 : ¬w.bits = 32) : w.bits = 8 ∨ w.bits = 16 := by
  cases w <;> simp [Ir.IntW.bits] at *

theorem narrow_reg {w : Ir.IntW} (h : w.bits = 8 ∨ w.bits = 16) : regW w.bits = 16 := by rcases h with h | h <;> rw [h] <;> rfl

theorem reverse_get {n r i : Nat} (h : i < n) : ((Ir.bitsOf n r).reverse).getD i false = r.testBit (n - 1 - i) := by
  rw [reverse_bits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem pair_bit (a : BitVec 64) {i : Nat} (h : i < 64) : (Ptx.pair32 a a).getLsbD i = a.getLsbD (i % 32) := by
  unfold Ptx.pair32
  rw [BitVec.getLsbD_or, getLsbD_keep, BitVec.getLsbD_shiftLeft]
  by_cases h1 : i < 32
  · rw [Nat.mod_eq_of_lt h1]; simp [h, h1]
  · have : i % 32 = i - 32 := by omega
    rw [this]; simp [h, h1]

theorem rotl_bit {a c : BitVec 64} {i : Nat} (h : i < 32) :
    (keep 32 (BinOp.rotl.run 32 a c)).getLsbD i = a.getLsbD ((i + 32 - c.toNat % 32) % 32) := by
  show (keep 32 (keep 32 ((Ptx.pair32 a a <<< (c.setWidth 5).toNat) >>> 32))).getLsbD i = _
  rw [keep_self, getLsbD_keep, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.toNat_setWidth]
  have h1 : c.toNat % 2 ^ 5 < 32 := Nat.mod_lt _ (by decide)
  have h2 : 32 + i < 64 := by omega
  have h3 : ¬32 + i < c.toNat % 2 ^ 5 := by omega
  have h4 : i < 64 := by omega
  rw [pair_bit _ (by omega), show 32 + i - c.toNat % 2 ^ 5 = i + 32 - c.toNat % 32 by omega]
  simp only [h, h2, h3, h4, decide_true, decide_false, Bool.not_false, Bool.true_and]

theorem rotr_bit {a c : BitVec 64} {i : Nat} (h : i < 32) :
    (keep 32 (BinOp.rotr.run 32 a c)).getLsbD i = a.getLsbD ((i + c.toNat % 32) % 32) := by
  show (keep 32 (keep 32 (Ptx.pair32 a a >>> (c.setWidth 5).toNat))).getLsbD i = _
  rw [keep_self, getLsbD_keep, BitVec.getLsbD_ushiftRight, BitVec.toNat_setWidth]
  have h1 : c.toNat % 2 ^ 5 < 32 := Nat.mod_lt _ (by decide)
  have h4 : i < 64 := by omega
  rw [pair_bit _ (by omega), show c.toNat % 2 ^ 5 + i = i + c.toNat % 32 by omega]
  simp only [h, h4, decide_true, Bool.true_and]

theorem rotl_get {n r k i : Nat} (hk : k < n) (h : i < n) :
    ((Ir.bitsOf n r).drop (n - k) ++ (Ir.bitsOf n r).take (n - k)).getD i false = r.testBit ((i + n - k) % n) := by
  have hl := bitsOf_length n r
  rw [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_drop, hl]
  split
  · rw [List.getElem?_drop, ← List.getD_eq_getElem?_getD, bitsOf_get (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; congr 1; omega
  · rw [List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD, bitsOf_get (by omega)]
    rw [show i + n - k = (i - k) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; congr 1; omega

theorem rotr_get {n r k i : Nat} (hk : k < n) (h : i < n) :
    ((Ir.bitsOf n r).drop k ++ (Ir.bitsOf n r).take k).getD i false = r.testBit ((i + k) % n) := by
  have hl := bitsOf_length n r
  rw [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_drop, hl]
  split
  · rw [List.getElem?_drop, ← List.getD_eq_getElem?_getD, bitsOf_get (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; congr 1; omega
  · rw [List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD, bitsOf_get (by omega)]
    rw [show i + k = (i - (n - k)) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem spread16 {a : BitVec 64} (h : a.toNat < 2 ^ 16) {i : Nat} (hi : i < 32) :
    (keep 32 (a * 0x00010001#64)).getLsbD i = a.getLsbD (i % 16) := by
  rw [getLsbD_keep]
  have h4 : i < 64 := by omega
  simp only [hi, h4, decide_true, Bool.true_and]
  show (a * 0x00010001#64).toNat.testBit i = a.toNat.testBit (i % 16)
  rw [BitVec.toNat_mul, show (0x00010001#64).toNat = 65537 from rfl, Nat.mod_eq_of_lt (by omega),
    show a.toNat * 65537 = 2 ^ 16 * a.toNat + a.toNat by omega, Nat.testBit_two_pow_mul_add _ h]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · congr 1; omega

theorem spread8 {a : BitVec 64} (h : a.toNat < 2 ^ 8) {i : Nat} (hi : i < 32) :
    (keep 32 (a * 0x01010101#64)).getLsbD i = a.getLsbD (i % 8) := by
  rw [getLsbD_keep]
  have h4 : i < 64 := by omega
  simp only [hi, h4, decide_true, Bool.true_and]
  show (a * 0x01010101#64).toNat.testBit i = a.toNat.testBit (i % 8)
  rw [BitVec.toNat_mul, show (0x01010101#64).toNat = 16843009 from rfl, Nat.mod_eq_of_lt (by omega),
    show a.toNat * 16843009 = 2 ^ 8 * (2 ^ 8 * (2 ^ 8 * a.toNat + a.toNat) + a.toNat) + a.toNat by omega, Nat.testBit_two_pow_mul_add _ h]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  rw [Nat.testBit_two_pow_mul_add _ h]
  split
  · congr 1; omega
  rw [Nat.testBit_two_pow_mul_add _ h]
  split
  · congr 1; omega
  · congr 1; omega

theorem lowPart_low {s : Bool} {w : Ir.IntW} {a : E} {x : Int} (ha : a.eval ρ = W (regW w.bits) x) (hw : w.bits = 8 ∨ w.bits = 16) :
    ((lowPart w.bits a).eval ρ).toNat < 2 ^ w.bits ∧
      ∀ i, i < w.bits → ((lowPart w.bits a).eval ρ).getLsbD i = ((Ir.IT.mk s w.bits).rep x).testBit i := by
  have hb := lowPart_bit (s := s) ha hw
  have hk : keep 32 ((lowPart w.bits a).eval ρ) = (lowPart w.bits a).eval ρ := by
    unfold lowPart
    split
    · simp only [E.eval, BinOp.run]; exact keep_self _ _
    · rw [mkZx_ok, keep_le (by decide)]
  rw [hk] at hb
  constructor
  · have : ((lowPart w.bits a).eval ρ) = keep w.bits ((lowPart w.bits a).eval ρ) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [getLsbD_keep]
      by_cases h1 : i < w.bits
      · simp only [h1, hi, decide_true, Bool.true_and]
      · by_cases h2 : i < 32
        · rw [hb i h2]; simp only [h1, decide_false, Bool.false_and, Bool.and_false]
        · rw [← hk, getLsbD_keep]; simp only [h1, h2, decide_false, Bool.false_and, Bool.and_false]
    rw [this, toNat_keep (by omega)]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro i hi
    rw [hb i (by omega)]; simp only [hi, decide_true, Bool.true_and]

theorem narrower {m n : Nat} (h : m ≤ n) (v : BitVec 64) : keep m (keep n v) = keep m v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_keep, getLsbD_keep, getLsbD_keep]
  by_cases h1 : i < m
  · have h2 : i < n := by omega
    simp only [h1, h2, hi, decide_true, Bool.true_and]
  · simp only [h1, decide_false, Bool.false_and]

theorem turnE_reverse {s : Bool} {w : Ir.IntW} {a v : E} {x : Int} (ha : a.eval ρ = W (regW w.bits) x)
    (h : turnE .reverseBits s w.bits a = some v) : v.eval ρ = W (regW w.bits) ((Ir.IT.mk s w.bits).map List.reverse x) := by
  have big : ∀ m, w.bits = m → regW w.bits = m → m ≤ 64 → m ≠ 8 →
      (E.bin .brev m a none64).eval ρ = W (regW w.bits) ((Ir.IT.mk s w.bits).map List.reverse x) := fun m h1 h2 h3 h4 => by
    have hm : (wrapE s w.bits (E.bin .brev m a none64)).eval ρ = _ :=
      turned_ok (f := List.reverse) (x := x) (v := Ptx.bitReverse m (keep m (a.eval ρ))) (by rw [h2]; rfl) (fun i hi => by
        rw [brev_bit h3 (by omega), getLsbD_keep, reverse_get hi, ha, W_bit_at (s := s) (by omega), h1]
        have h5 : m - 1 - i < 64 := by omega
        have h6 : m - 1 - i < m := by omega
        simp only [h5, h6, decide_true, Bool.true_and])
    rw [wrapE_wide (by omega)] at hm
    exact hm
  simp only [turnE] at h
  split at h
  · rename_i h64; cases h; exact big 64 h64 (by rw [h64]; rfl) (by decide) (by decide)
  split at h
  · rename_i h32; cases h; exact big 32 h32 (by rw [h32]; rfl) (by decide) (by decide)
  · rename_i h64 h32
    cases h
    have hw := narrow_or h64 h32
    refine turned_ok (f := List.reverse) (x := x)
      (v := keep 32 (Ptx.bitReverse 32 (keep 32 ((lowPart w.bits a).eval ρ))) >>> (32 - w.bits)) ?_ ?_
    · rw [narrow_reg hw]
      simp only [E.eval, BinOp.run]
      have hq : amount 32 (BitVec.ofNat 64 (32 - w.bits)) = 32 - w.bits := by rcases hw with h | h <;> rw [h] <;> rfl
      rw [narrower (by decide), keep_self, hq]
    · intro i hi
      have hb := lowPart_bit (s := s) ha hw (w.bits - 1 - i) (by omega)
      have h7 : w.bits - 1 - i < w.bits := by omega
      rw [reverse_get hi, BitVec.getLsbD_ushiftRight, brev_keep (by decide), brev_bit (by decide) (by omega),
        show 32 - 1 - (32 - w.bits + i) = w.bits - 1 - i by omega, hb]
      simp only [h7, decide_true, Bool.true_and]

theorem amount_of {m k : Nat} {z : Int} (h : Wide m) (hk : (2 : Int) ^ k ∣ 2 ^ m) : ((W m z).toNat % 2 ^ k : Int) = z % 2 ^ k := by
  rw [toNat_W h, Int.emod_emod_of_dvd _ hk]

theorem masked_of (s : Bool) (n : Nat) (z : Int) : ((Ir.IT.mk s n).masked z : Int) = z % (n : Int) ∨ n = 0 := by
  by_cases h : n = 0
  · exact .inr h
  · left
    unfold Ir.IT.masked
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp only; omega))

theorem rotE_ok {o : Ir.Total} {s : Bool} {w : Ir.IntW} {a b v : E} {x y : Int} (ha : a.eval ρ = W (regW w.bits) x)
    (hb : b.eval ρ = W (regW w.bits) y) (h : rotE o s w.bits a b = some v) :
    v.eval ρ = W (regW w.bits) (o.int ⟨s, w.bits⟩ x y) := by
  unfold rotE at h
  split at h
  rotate_left
  · cases h
  rename_i ho
  have hk := (masked_of s w.bits y).resolve_right (by cases w <;> decide)
  have hkn : (Ir.IT.mk s w.bits).masked y < w.bits := by
    have : y % (w.bits : Int) < w.bits := Int.emod_lt_of_pos _ (by cases w <;> decide)
    omega
  generalize hkk : (Ir.IT.mk s w.bits).masked y = k at hk hkn
  split at h
  · rename_i h64
    cases h
    have hr : regW w.bits = 64 := by rw [h64]; rfl
    rw [← wrapE_wide (s := s) (n := w.bits) (e := E.bin _ _ _ _) (by omega)]
    rw [h64] at hk hkn
    rw [hr] at ha hb
    have hy := toNat_W ⟨.inr (.inr rfl)⟩ y
    have k1 : (keep 32 (keep 32 (W 64 y) &&& 63#64)).toNat = k := by
      have e1 : (W 64 y).toNat % 2 ^ 32 &&& 63 = (W 64 y).toNat % 2 ^ 32 % 64 := Nat.and_two_pow_sub_one_eq_mod _ 6
      rw [toNat_keep (by decide), BitVec.toNat_and, toNat_keep (by decide), show (63#64).toNat = 63 from rfl, e1]
      omega
    have k2 : (keep 32 (64#64 - keep 32 (keep 32 (W 64 y) &&& 63#64))).toNat = 64 - k := by
      rw [toNat_keep (by decide), BitVec.toNat_sub, k1, show (64#64).toNat = 64 from rfl]
      omega
    have am : ∀ (c : BitVec 64) (j : Nat), c.toNat = j → j ≤ 64 → amount 64 c = j := fun c j h1 h2 => by
      unfold amount; rw [low32, h1]; omega
    have left : ∀ (p q : BitVec 64) (j : Nat), p.toNat = j → q.toNat = 64 - j → j < 64 → ∀ i, i < 64 →
        (BinOp.shl.run 64 (W 64 x) p ||| BinOp.shrU.run 64 (W 64 x) q).getLsbD i = (W 64 x).getLsbD ((i + 64 - j) % 64) := fun p q j h1 h2 h3 i hi => by
      have e1 : BinOp.shl.run 64 (W 64 x) p = keep 64 (W 64 x <<< amount 64 p) := rfl
      have e2 : BinOp.shrU.run 64 (W 64 x) q = keep 64 (keep 64 (W 64 x) >>> amount 64 q) := rfl
      rw [e1, e2, am p j h1 (by omega), am q _ h2 (by omega), Ptx.keep_64, Ptx.keep_64, Ptx.keep_64, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      by_cases hj : i < j
      · rw [Nat.mod_eq_of_lt (by omega), show 64 - j + i = i + 64 - j by omega]
        simp only [hj, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or]
      · rw [show i + 64 - j = (i - j) + 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          BitVec.getLsbD_of_ge _ (64 - j + i) (by omega)]
        simp only [hj, hi, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.or_false]
    have bit : ∀ i, i < 64 → (W 64 x).getLsbD i = ((Ir.IT.mk s w.bits).rep x).testBit i := fun i hi => by
      have := W_bit_at (s := s) (w := w) (x := x) (i := i) (by omega)
      rwa [hr] at this
    rcases ho with rfl | rfl
    · simp only [Ir.Total.int]
      refine turned_ok (v := BinOp.shl.run 64 (W 64 x) (keep 32 (keep 32 (W 64 y) &&& 63#64)) |||
        BinOp.shrU.run 64 (W 64 x) (keep 32 (64#64 - keep 32 (keep 32 (W 64 y) &&& 63#64)))) ?_ ?_
      · rw [hr]; simp only [ite_true, E.eval, mkZx_ok, ha, hb]; rfl
      · intro i hi
        rw [left _ _ k k1 k2 hkn i (by omega), bit _ (by omega), hkk, rotl_get (by omega) hi, h64]
    · simp only [Ir.Total.int]
      refine turned_ok (v := BinOp.shl.run 64 (W 64 x) (keep 32 (64#64 - keep 32 (keep 32 (W 64 y) &&& 63#64))) |||
        BinOp.shrU.run 64 (W 64 x) (keep 32 (keep 32 (W 64 y) &&& 63#64))) ?_ ?_
      · rw [hr]; simp only [reduceCtorEq, ite_false, E.eval, mkZx_ok, ha, hb]; rfl
      · intro i hi
        rw [hkk, rotr_get (by omega) hi, h64]
        by_cases h0 : k = 0
        · subst h0
          have e1 : BinOp.shl.run 64 (W 64 x) (keep 32 (64#64 - keep 32 (keep 32 (W 64 y) &&& 63#64))) = keep 64 (W 64 x <<< 64) := by
            show keep 64 (W 64 x <<< amount 64 _) = _
            rw [am _ 64 k2 (by omega)]
          have e2 : BinOp.shrU.run 64 (W 64 x) (keep 32 (keep 32 (W 64 y) &&& 63#64)) = keep 64 (keep 64 (W 64 x) >>> 0) := by
            show keep 64 (keep 64 (W 64 x) >>> amount 64 _) = _
            rw [am _ 0 k1 (by omega)]
          rw [e1, e2, Ptx.keep_64, Ptx.keep_64, Ptx.keep_64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
            Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt (by omega), bit i (by omega), h64]
          have h9 : i < 64 := by omega
          simp only [h9, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or]
        · rw [left _ _ (64 - k) k2 (by omega) (by omega) i (by omega), bit _ (by omega), show i + 64 - (64 - k) = i + k by omega, h64]
  split at h
  · rename_i h64 h32
    cases h
    have hr : regW w.bits = 32 := by rw [h32]; rfl
    rw [← wrapE_wide (s := s) (n := w.bits) (e := E.bin _ _ _ _) (by omega)]
    rw [h32] at hk hkn
    rw [hr] at ha hb
    have hy := toNat_W ⟨.inr (.inl rfl)⟩ y
    have k1 : (W 32 y).toNat % 32 = k := by omega
    have bit : ∀ i, i < 32 → (W 32 x).getLsbD i = ((Ir.IT.mk s w.bits).rep x).testBit i := fun i hi => by
      have := W_bit_at (s := s) (w := w) (x := x) (i := i) (by omega)
      rwa [hr] at this
    rcases ho with rfl | rfl
    · simp only [Ir.Total.int]
      refine turned_ok (v := keep 32 (BinOp.rotl.run 32 (W 32 x) (W 32 y))) ?_ ?_
      · rw [hr]; simp only [ite_true, E.eval, ha, hb]; rw [keep_self, run_keep]
      · intro i hi
        rw [rotl_bit (by omega), bit _ (by omega), hkk, rotl_get (by omega) hi, h32, k1]
    · simp only [Ir.Total.int]
      refine turned_ok (v := keep 32 (BinOp.rotr.run 32 (W 32 x) (W 32 y))) ?_ ?_
      · rw [hr]; simp only [reduceCtorEq, ite_false, E.eval, ha, hb]; rw [keep_self, run_keep]
      · intro i hi
        rw [rotr_bit (by omega), bit _ (by omega), hkk, rotr_get (by omega) hi, h32, k1]
  · rename_i h64 h32
    cases h
    have hw := narrow_or h64 h32
    have hr := narrow_reg hw
    have hp := lowPart_low (s := s) ha hw
    have hlt := hp.1
    have hbit := hp.2
    generalize hle : (lowPart w.bits a).eval ρ = l at hlt hbit
    rw [hr] at hb
    have hy := toNat_W ⟨.inl rfl⟩ y
    have k0 : (keep 16 (W 16 y)).toNat = (W 16 y).toNat := by unfold W; rw [keep_self]
    have k1 : (keep 16 (W 16 y)).toNat % 32 % w.bits = k := by rcases hw with h | h <;> rw [h] at hk ⊢ <;> omega
    have hsp : ∀ i, i < 32 → (keep 32 (l * (if w.bits = 8 then 0x01010101#64 else 0x00010001#64))).getLsbD i = l.getLsbD (i % w.bits) := by
      intro i hi
      rcases hw with h | h
      · rw [h] at hlt ⊢; exact spread8 hlt hi
      · rw [h] at hlt ⊢; exact spread16 hlt hi
    rcases ho with rfl | rfl
    · simp only [Ir.Total.int]
      refine turned_ok (v := keep 32 (BinOp.rotl.run 32 (keep 32 (l * (if w.bits = 8 then 0x01010101#64 else 0x00010001#64))) (keep 16 (W 16 y)))) ?_ ?_
      · rw [hr]; simp only [ite_true, E.eval, mkZx_ok, hle, hb]; rw [run_keep]; rfl
      · intro i hi
        rw [rotl_bit (by omega), hsp _ (Nat.mod_lt _ (by decide)), hbit _ (Nat.mod_lt _ (by omega)), hkk, rotl_get (by omega) hi]
        congr 1
        rcases hw with h | h <;> rw [h] at k1 hi ⊢ <;> omega
    · simp only [Ir.Total.int]
      refine turned_ok (v := keep 32 (BinOp.rotr.run 32 (keep 32 (l * (if w.bits = 8 then 0x01010101#64 else 0x00010001#64))) (keep 16 (W 16 y)))) ?_ ?_
      · rw [hr]; simp only [reduceCtorEq, ite_false, E.eval, mkZx_ok, hle, hb]; rw [run_keep]; rfl
      · intro i hi
        rw [rotr_bit (by omega), hsp _ (Nat.mod_lt _ (by decide)), hbit _ (Nat.mod_lt _ (by omega)), hkk, rotr_get (by omega) hi]
        congr 1
        rcases hw with h | h <;> rw [h] at k1 hi ⊢ <;> omega

theorem pick_bit {v c : BitVec 64} {q i : Nat} (h3 : c.getLsbD 3 = false) (hq : (c.setWidth 3).toNat = q) :
    (Ptx.pickByte v c).getLsbD i = (decide (i < 8) && v.getLsbD (8 * q + i)) := by
  unfold Ptx.pickByte
  simp only [h3, Bool.false_eq_true, ite_false, hq]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 8
  · have : i < 64 := by omega
    simp only [h, this, decide_true, Bool.true_and]
  · simp only [h, decide_false, Bool.false_and, Bool.and_false]

theorem pick_at {v c : BitVec 64} {q j i : Nat} (h3 : c.getLsbD 3 = false) (hq : (c.setWidth 3).toNat = q) (hi : i < 64) :
    (Ptx.pickByte v c <<< j).getLsbD i = (decide (j ≤ i) && decide (i < j + 8) && v.getLsbD (8 * q + (i - j))) := by
  rw [BitVec.getLsbD_shiftLeft, pick_bit h3 hq]
  by_cases h1 : i < j
  · have : ¬j ≤ i := by omega
    simp only [h1, this, decide_true, decide_false, Bool.not_true, Bool.and_false, Bool.false_and]
  · by_cases h2 : i < j + 8
    · have h4 : i - j < 8 := by omega
      have h5 : j ≤ i := by omega
      simp only [h1, h2, h4, h5, hi, decide_true, decide_false, Bool.not_false, Bool.true_and]
    · have h4 : ¬i - j < 8 := by omega
      simp only [h2, h4, decide_false, Bool.false_and, Bool.and_false]

theorem swap32_bit (a : BitVec 64) {i : Nat} (hi : i < 32) :
    (permute a 0x123#64).getLsbD i = a.getLsbD (24 - 8 * (i / 8) + i % 8) := by
  unfold permute
  simp only [BitVec.getLsbD_or]
  rw [pick_bit (q := 3) (by decide) (by decide), pick_at (q := 2) (by decide) (by decide) (by omega),
    pick_at (q := 1) (by decide) (by decide) (by omega), pick_at (q := 0) (by decide) (by decide) (by omega)]
  have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
  rcases this with h | h | h | h
  · have h1 : i < 8 := by omega
    have h2 : ¬8 ≤ i := by omega
    have h3 : ¬16 ≤ i := by omega
    have h4 : ¬24 ≤ i := by omega
    simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.or_false]
    rw [pair_bit _ (by omega)]; congr 1; omega
  · have h1 : ¬i < 8 := by omega
    have h2 : 8 ≤ i := by omega
    have h3 : ¬16 ≤ i := by omega
    have h4 : ¬24 ≤ i := by omega
    have h5 : i < 8 + 8 := by omega
    simp only [h1, h2, h3, h4, h5, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or]
    rw [pair_bit _ (by omega)]; congr 1; omega
  · have h1 : ¬i < 8 := by omega
    have h2 : ¬i < 8 + 8 := by omega
    have h3 : 16 ≤ i := by omega
    have h4 : ¬24 ≤ i := by omega
    have h5 : i < 16 + 8 := by omega
    simp only [h1, h2, h3, h4, h5, decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or]
    rw [pair_bit _ (by omega)]; congr 1; omega
  · have h1 : ¬i < 8 := by omega
    have h2 : ¬i < 8 + 8 := by omega
    have h3 : ¬i < 16 + 8 := by omega
    have h4 : 24 ≤ i := by omega
    have h5 : i < 24 + 8 := by omega
    simp only [h1, h2, h3, h4, h5, decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or]
    rw [pair_bit _ (by omega)]; congr 1; omega

theorem swap16_bit (a : BitVec 64) {i : Nat} (hi : i < 16) :
    (permute a 1#64).getLsbD i = a.getLsbD (8 - 8 * (i / 8) + i % 8) := by
  unfold permute
  simp only [BitVec.getLsbD_or]
  rw [pick_bit (q := 1) (by decide) (by decide), pick_at (q := 0) (by decide) (by decide) (by omega),
    pick_at (q := 0) (by decide) (by decide) (by omega), pick_at (q := 0) (by decide) (by decide) (by omega)]
  have h3 : ¬16 ≤ i := by omega
  have h4 : ¬24 ≤ i := by omega
  by_cases h1 : i < 8
  · have h2 : ¬8 ≤ i := by omega
    simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.or_false]
    rw [pair_bit _ (by omega)]; congr 1; omega
  · have h2 : 8 ≤ i := by omega
    have h5 : i < 8 + 8 := by omega
    simp only [h1, h2, h3, h4, h5, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or]
    rw [pair_bit _ (by omega)]; congr 1; omega

theorem chunk_get {k r i : Nat} (hi : i < 8 * k) :
    ((Ir.chunks (Ir.bitsOf (8 * k) r)).reverse.flatten).getD i false = r.testBit (8 * (k - 1) - 8 * (i / 8) + i % 8) := by
  have hl := bitsOf_length (8 * k) r
  have key : ∀ j, j ≤ k → ∀ i, i < 8 * j →
      ((((List.range k).map fun q => ((Ir.bitsOf (8 * k) r).drop (8 * q)).take 8).take j).reverse.flatten).getD i false =
        r.testBit (8 * (j - 1) - 8 * (i / 8) + i % 8) := by
    intro j
    induction j with
    | zero => intro _ i h; omega
    | succ j ih =>
      intro hj i h
      have hg : ((List.range k).map fun q => ((Ir.bitsOf (8 * k) r).drop (8 * q)).take 8)[j]? =
          some (((Ir.bitsOf (8 * k) r).drop (8 * j)).take 8) := by
        rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl
      rw [List.take_add_one, hg, List.reverse_append, List.flatten_append]
      have h8 : (((Ir.bitsOf (8 * k) r).drop (8 * j)).take 8).length = 8 := by
        rw [List.length_take, List.length_drop, hl]; omega
      have e : ([((Ir.bitsOf (8 * k) r).drop (8 * j)).take 8] : List (List Bool)).reverse.flatten = ((Ir.bitsOf (8 * k) r).drop (8 * j)).take 8 := by
        simp
      rw [Option.toList_some, e, List.getD_eq_getElem?_getD, List.getElem?_append, h8]
      split
      · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, ← List.getD_eq_getElem?_getD, bitsOf_get (by omega)]
        congr 1; omega
      · rw [← List.getD_eq_getElem?_getD, ih (by omega) (i - 8) (by omega)]
        congr 1; omega
  have h := key k (Nat.le_refl _) i hi
  unfold Ir.chunks
  rw [hl, show 8 * k / 8 = k by omega]
  rw [List.take_of_length_le (by simp)] at h
  exact h

theorem turnE_swap {s : Bool} {w : Ir.IntW} {a v : E} {x : Int} (hx : (Ir.IT.mk s w.bits).fits x = true) (ha : a.eval ρ = W (regW w.bits) x)
    (h : turnE .bswap s w.bits a = some v) :
    v.eval ρ = W (regW w.bits) ((Ir.IT.mk s w.bits).map (fun l => (Ir.chunks l).reverse.flatten) x) := by
  simp only [turnE] at h
  split at h
  · rename_i h8
    cases h
    rw [ha]
    congr 1
    have hw : (Ir.IT.mk s w.bits).wrap x = x := by
      rw [h8] at hx ⊢
      rw [wrap_mod (.inl rfl)]
      rw [fits_iff] at hx
      cases s <;> simp only [Bool.false_eq_true, false_and, true_and, ite_true, ite_false] at hx ⊢
      · omega
      · split <;> omega
    refine hw.symm.trans (wrap_same ?_)
    apply Nat.eq_of_testBit_eq
    intro i
    rw [rep_nat, Nat.testBit_mod_two_pow, ofBits_bit]
    by_cases hi : i < w.bits
    · have hc := chunk_get (k := 1) (r := (Ir.IT.mk s w.bits).rep x) (i := i) (by omega)
      rw [h8] at hc hi ⊢
      rw [hc]
      simp only [hi, decide_true, Bool.true_and]
      congr 1; omega
    · rw [rep_bit_high (by omega)]; simp only [hi, decide_false, Bool.false_and]
  split at h
  · rename_i h8 h16
    cases h
    have hr : regW w.bits = 16 := by rw [h16]; rfl
    rw [← wrapE_wide (s := s) (n := w.bits) (e := E.zx _ _) h8]
    refine turned_ok (v := permute (keep 16 (W 16 x)) 1#64) ?_ ?_
    · rw [hr]; simp only [E.eval, mkZx_ok, ha, hr]
      show keep 16 (keep 32 (permute _ _)) = _
      rw [narrower (by decide)]
    · intro i hi
      have hc := chunk_get (k := 2) (r := (Ir.IT.mk s w.bits).rep x) (i := i) (by omega)
      have hb := W_bit_at (s := s) (w := w) (x := x) (i := 8 - 8 * (i / 8) + i % 8) (by omega)
      rw [hr] at hb
      rw [h16] at hc hb hi ⊢
      rw [hc, swap16_bit _ (by omega), W, keep_self]
      exact hb
  split at h
  · rename_i h8 h16 h32
    cases h
    have hr : regW w.bits = 32 := by rw [h32]; rfl
    rw [← wrapE_wide (s := s) (n := w.bits) (e := E.bin _ _ _ _) h8]
    refine turned_ok (v := permute (W 32 x) 0x123#64) ?_ ?_
    · rw [hr]; simp only [E.eval, ha, hr]; rfl
    · intro i hi
      have hc := chunk_get (k := 4) (r := (Ir.IT.mk s w.bits).rep x) (i := i) (by omega)
      have hb := W_bit_at (s := s) (w := w) (x := x) (i := 24 - 8 * (i / 8) + i % 8) (by omega)
      rw [hr] at hb
      rw [h32] at hc hb hi ⊢
      rw [hc, swap32_bit _ (by omega)]
      exact hb
  split at h
  · rename_i h8 h16 h32 h64
    cases h
    have hr : regW w.bits = 64 := by rw [h64]; rfl
    rw [← wrapE_wide (s := s) (n := w.bits) (e := E.bin _ _ _ _) h8]
    refine turned_ok (v := keep 32 (permute (keep 32 (W 64 x >>> 32)) 0x123#64) ||| (keep 32 (permute (keep 32 (W 64 x)) 0x123#64) <<< 32)) ?_ ?_
    · rw [hr]; simp only [E.eval, mkZx_ok, ha, hr]
      show keep 64 (keep 32 (permute (keep 32 (keep 64 (keep 64 (W 64 x) >>> amount 64 32#64))) _) ||| keep 64 (keep 32 (permute _ _) <<< amount 64 32#64)) = _
      rw [Ptx.keep_64 (W 64 x), Ptx.keep_64 (_ >>> _), Ptx.keep_64 (_ <<< _)]; rfl
    · intro i hi
      have hc := chunk_get (k := 8) (r := (Ir.IT.mk s w.bits).rep x) (i := i) (by omega)
      have hb := W_bit_at (s := s) (w := w) (x := x) (i := 56 - 8 * (i / 8) + i % 8) (by omega)
      rw [hr] at hb
      rw [h64] at hc hb hi ⊢
      rw [hc, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, getLsbD_keep, getLsbD_keep]
      refine Eq.trans ?_ hb
      by_cases h : i < 32
      · rw [swap32_bit _ h, getLsbD_keep, BitVec.getLsbD_ushiftRight]
        have h1 : 24 - 8 * (i / 8) + i % 8 < 32 := by omega
        have h2 : 24 - 8 * (i / 8) + i % 8 < 64 := by omega
        simp only [h, hi, h1, h2, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_false]
        congr 1; omega
      · have h0 : i - 32 < 32 := by omega
        rw [swap32_bit _ h0, getLsbD_keep]
        have h1 : 24 - 8 * ((i - 32) / 8) + (i - 32) % 8 < 32 := by omega
        have h2 : 24 - 8 * ((i - 32) / 8) + (i - 32) % 8 < 64 := by omega
        have h3 : i - 32 < 64 := by omega
        simp only [h, h0, hi, h1, h2, h3, decide_true, decide_false, Bool.not_false, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or]
        congr 1; omega
  · cases h

theorem oneE_ok {o : Ir.Total} {s : Bool} {w : Ir.IntW} {a v : E} {x y : Int} (hx : (Ir.IT.mk s w.bits).fits x = true)
    (ha : a.eval ρ = W (regW w.bits) x) (h : oneE o s w.bits a = some v) :
    v.eval ρ = W (regW w.bits) (o.int ⟨s, w.bits⟩ x y) := by
  unfold oneE at h
  split at h
  · rename_i ho
    rcases ho with rfl | rfl
    · exact turnE_reverse ha h
    · exact turnE_swap hx ha h
  · exact countE_ok ha h

end PtxLeaf
