import PtxLeaf.LowSound
import Ir.Act
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep)

theorem takeWhile_same {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.takeWhile p = l.takeWhile q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.takeWhile_cons, List.takeWhile_cons, h a List.mem_cons_self, takeWhile_same fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem popc_eq {n m r : Nat} {v : BitVec 64} (hn : n ≤ m) (h : ∀ i, i < m → v.getLsbD i = (decide (i < n) && r.testBit i)) :
    Ptx.popCount m v = ((Ir.bitsOf n r).filter id).length := by
  unfold Ptx.popCount Ir.bitsOf
  rw [← List.countP_eq_length_filter, List.countP_map]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [List.range_add, List.countP_append, List.countP_map]
  have h0 : List.countP ((fun i => v.getLsbD i) ∘ (n + ·)) (List.range k) = 0 := by
    rw [List.countP_eq_zero]
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp, h (n + i) (by omega), Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro hh; omega
  rw [h0, Nat.add_zero]
  refine List.countP_congr fun i hi => ?_
  rw [List.mem_range] at hi
  simp [h i (by omega), hi]

theorem reverse_bits (n r : Nat) : (Ir.bitsOf n r).reverse = (List.range n).map fun i => r.testBit (n - 1 - i) := by
  unfold Ir.bitsOf
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem clz_eq {n k r : Nat} {v : BitVec 64} (h : ∀ i, i < k + n → v.getLsbD i = (decide (i < n) && r.testBit i)) :
    Ptx.leadZeros (k + n) v = k + ((Ir.bitsOf n r).reverse.takeWhile (!·)).length := by
  unfold Ptx.leadZeros
  rw [reverse_bits, List.range_add, List.takeWhile_append_of_pos, List.length_append, List.length_range]
  · congr 1
    rw [List.takeWhile_map, List.takeWhile_map, List.length_map, List.length_map]
    congr 1
    refine takeWhile_same fun i hi => ?_
    rw [List.mem_range] at hi
    have : k + n - 1 - (k + i) = n - 1 - i := by omega
    simp only [Function.comp, this]
    rw [h _ (by omega)]
    have : n - 1 - i < n := by omega
    simp [this]
  · intro i hi
    rw [List.mem_range] at hi
    rw [h _ (by omega)]
    have : ¬k + n - 1 - i < n := by omega
    simp [this]

theorem brev_bit {m j : Nat} (hm : m ≤ 64) (hj : j < m) (v : BitVec 64) : (Ptx.bitReverse m v).getLsbD j = v.getLsbD (m - 1 - j) := by
  unfold Ptx.bitReverse
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  have h1 : 64 - m + j < 64 := by omega
  have h2 : 64 - 1 - (64 - m + j) = m - 1 - j := by omega
  have h3 : m - 1 - j < m := by omega
  have h4 : m - 1 - j < 64 := by omega
  rw [h2]
  simp [keep, h1, h3, h4]

theorem brev_high {m j : Nat} (hm : m ≤ 64) (hj : m ≤ j) (v : BitVec 64) : (Ptx.bitReverse m v).getLsbD j = false := by
  unfold Ptx.bitReverse
  rw [BitVec.getLsbD_ushiftRight]
  exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem brev_keep {m : Nat} (hm : m ≤ 64) (v : BitVec 64) : keep m (Ptx.bitReverse m v) = Ptx.bitReverse m v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_keep]
  by_cases h : i < m
  · simp [h, hi]
  · rw [brev_high hm (by omega)]; simp

theorem ctz_eq {n m r : Nat} {v : BitVec 64} (hm : m ≤ 64) (hn : n ≤ m) (h : ∀ i, i < n → v.getLsbD i = r.testBit i)
    (top : n < m → v.getLsbD n = true) :
    Ptx.leadZeros m (Ptx.bitReverse m v) = ((Ir.bitsOf n r).takeWhile (!·)).length := by
  have e1 : Ptx.leadZeros m (Ptx.bitReverse m v) = ((List.range m).takeWhile fun i => !v.getLsbD i).length := by
    unfold Ptx.leadZeros
    congr 1
    refine takeWhile_same fun i hi => ?_
    rw [List.mem_range] at hi
    rw [brev_bit hm (by omega)]
    have : m - 1 - (m - 1 - i) = i := by omega
    rw [this]
  have e2 : ((Ir.bitsOf n r).takeWhile (!·)).length = ((List.range n).takeWhile fun i => !v.getLsbD i).length := by
    unfold Ir.bitsOf
    rw [List.takeWhile_map, List.length_map]
    congr 1
    refine takeWhile_same fun i hi => ?_
    rw [List.mem_range] at hi
    simp [h i hi]
  rw [e1, e2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  cases k with
  | zero => rfl
  | succ k =>
    have ht := top (by omega)
    rw [List.range_add, List.takeWhile_append]
    split
    · rw [List.range_succ_eq_map, List.map_cons, List.takeWhile_cons, Nat.add_zero, ht]
      simp
      rename_i hl
      rw [List.length_range] at hl
      exact hl.symm
    · rfl

variable {ρ : Rho}

theorem W_bit_at {s : Bool} {w : Ir.IntW} {x : Int} {i : Nat} (hi : i < w.bits) :
    (W (regW w.bits) x).getLsbD i = ((Ir.IT.mk s w.bits).rep x).testBit i := by
  have hle : w.bits ≤ 64 := by cases w <;> decide
  have h1 := rep_cast (s := s) x hle
  have h2 := congrArg (fun v => BitVec.getLsbD v i) h1
  simp only [BitVec.getLsbD_ofNat, getLsbD_keep] at h2
  have hr : w.bits ≤ regW w.bits := by cases w <;> decide
  have h3 : i < regW w.bits := by omega
  have h4 : i < 64 := by omega
  simp only [hi, h4, decide_true, Bool.true_and] at h2
  rw [h2]
  show (keep _ _).getLsbD i = _
  rw [getLsbD_keep]
  simp [h3, h4]

theorem W_nat (m z : Nat) : W m (z : Int) = keep m (BitVec.ofNat 64 z) := by
  show keep m (BitVec.ofInt 64 _) = _
  rw [ofInt_natCast]

theorem rep_bit_high {s : Bool} {n i : Nat} {x : Int} (h : n ≤ i) : ((Ir.IT.mk s n).rep x).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) h)
  unfold Ir.IT.rep
  simp only
  have h4 : x % ((2 ^ n : Nat) : Int) < ((2 ^ n : Nat) : Int) := Int.emod_lt_of_pos _ (by have := Nat.two_pow_pos n; omega)
  have h5 : 0 ≤ x % ((2 ^ n : Nat) : Int) := Int.emod_nonneg _ (by have := Nat.two_pow_pos n; omega)
  omega

theorem bitsOf_length (n r : Nat) : (Ir.bitsOf n r).length = n := by unfold Ir.bitsOf; simp

theorem lowPart_bit {s : Bool} {w : Ir.IntW} {a : E} {x : Int} (ha : a.eval ρ = W (regW w.bits) x) (hw : w.bits = 8 ∨ w.bits = 16) (i : Nat) (hi : i < 32) :
    (keep 32 ((lowPart w.bits a).eval ρ)).getLsbD i = (decide (i < w.bits) && ((Ir.IT.mk s w.bits).rep x).testBit i) := by
  have hm : regW w.bits = 16 := by rcases hw with h | h <;> rw [h] <;> rfl
  have key : ∀ j, j < w.bits → (W 16 x).getLsbD j = ((Ir.IT.mk s w.bits).rep x).testBit j := fun j hj => hm ▸ W_bit_at hj
  unfold lowPart
  by_cases h8 : w.bits = 8
  · rw [ite_eq_left h8]
    simp only [E.eval, BinOp.run, mkZx_ok, ha, hm, getLsbD_keep, BitVec.getLsbD_and]
    by_cases hj : i < 8
    · have : (255#64).getLsbD i = true := by
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega
      have h1 : i < 16 := by omega
      have h2 : i < 64 := by omega
      have h3 := key i (by omega)
      rw [h8] at h3
      simp only [this, h3, hi, h1, h2, h8, hj, decide_true, Bool.true_and, Bool.and_true]
    · have : (255#64).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat]
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp
      simp [this, h8, hj]
  · have h16 : w.bits = 16 := by omega
    rw [ite_eq_right h8]
    simp only [mkZx_ok, ha, hm, getLsbD_keep]
    by_cases hj : i < 16
    · have h2 : i < 64 := by omega
      have h3 := key i (by omega)
      simp [hi, h2, h16, hj] at h3 ⊢
      rw [h3]
    · simp [h16, hj]

theorem keep_small {m n z : Nat} (hz : z ≤ 64) (_hm : 16 ≤ m) (hn : 16 ≤ n) : keep m (keep n (BitVec.ofNat 64 z)) = keep m (BitVec.ofNat 64 z) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  unfold keep
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h1 : 2 ^ 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have h2 : z % 2 ^ 64 = z := Nat.mod_eq_of_lt (by omega)
  have h3 : z % 2 ^ n = z := Nat.mod_eq_of_lt (by omega)
  rw [h2, h3, h2]

theorem less_top {k z : Nat} (_hk : k ≤ 24) (hz : z ≤ 16) :
    keep 16 (keep 32 (keep 32 (BitVec.ofNat 64 (k + z)) - BitVec.ofNat 64 k)) = keep 16 (BitVec.ofNat 64 z) := by
  apply BitVec.eq_of_toNat_eq
  unfold keep
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem countE_ok {o : Ir.Total} {s : Bool} {w : Ir.IntW} {a v : E} {x y : Int} (ha : a.eval ρ = W (regW w.bits) x) (h : countE o w.bits a = some v) :
    v.eval ρ = W (regW w.bits) (o.int ⟨s, w.bits⟩ x y) := by
  have full : ∀ m, w.bits = m → regW w.bits = m → m ≤ 64 → ∀ i, i < m →
      (keep m (W m x)).getLsbD i = (decide (i < m) && ((Ir.IT.mk s m).rep x).testBit i) := fun m h1 h2 h3 i hi => by
    have := W_bit_at (s := s) (w := w) (x := x) (i := i) (by omega)
    rw [h2, h1] at this
    rw [getLsbD_keep, this]
    have : i < 64 := by omega
    simp [hi, this]
  have len : ∀ {p : Bool → Bool} {l : List Bool}, (l.takeWhile p).length ≤ l.length := fun {p l} => (List.takeWhile_prefix p).length_le
  cases o <;> simp only [countE, reduceCtorEq] at h
  · split at h
    · rename_i h64
      cases h
      have hm : regW w.bits = 64 := by rw [h64]; rfl
      have := popc_eq (n := 64) (m := 64) (Nat.le_refl _) (full 64 h64 hm (by decide))
      rw [hm] at ha
      simp only [E.eval, BinOp.run, ha, Ir.Total.int, h64]
      rw [this, show regW 64 = 64 from rfl, W_nat]
      have hz : ((Ir.bitsOf 64 ((Ir.IT.mk s 64).rep x)).filter id).length ≤ 64 :=
        Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (bitsOf_length _ _))
      rw [keep_small hz (by decide) (by decide), small_keep (n := 32) (by omega), small_keep (n := 64) (by omega)]
    split at h
    · rename_i h32
      cases h
      have hm : regW w.bits = 32 := by rw [h32]; rfl
      have := popc_eq (n := 32) (m := 32) (Nat.le_refl _) (full 32 h32 hm (by decide))
      rw [hm] at ha
      simp only [E.eval, BinOp.run, ha, Ir.Total.int, h32]
      rw [this, show regW 32 = 32 from rfl, W_nat]
    · rename_i h64 h32
      cases h
      have hw : w.bits = 8 ∨ w.bits = 16 := by cases w <;> simp [Ir.IntW.bits] at *
      have hm : regW w.bits = 16 := by rcases hw with h | h <;> rw [h] <;> rfl
      have := popc_eq (n := w.bits) (m := 32) (by omega) (lowPart_bit (s := s) ha hw)
      simp only [E.eval, BinOp.run, Ir.Total.int]
      rw [this, hm, W_nat]
      have hz : ((Ir.bitsOf w.bits ((Ir.IT.mk s w.bits).rep x)).filter id).length ≤ 64 :=
        Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (Nat.le_of_eq (bitsOf_length _ _)) (by omega))
      exact keep_small hz (by decide) (by decide)
  · split at h
    · rename_i h64
      cases h
      have hm : regW w.bits = 64 := by rw [h64]; rfl
      have := clz_eq (n := 64) (k := 0) (full 64 h64 hm (by decide))
      rw [hm] at ha
      simp only [E.eval, BinOp.run, ha, Ir.Total.int, h64]
      rw [Nat.zero_add] at this
      rw [this, show regW 64 = 64 from rfl, W_nat, Nat.zero_add]
      have hz : ((Ir.bitsOf 64 ((Ir.IT.mk s 64).rep x)).reverse.takeWhile (!·)).length ≤ 64 :=
        Nat.le_trans len (by rw [List.length_reverse, bitsOf_length]; exact Nat.le_refl _)
      rw [keep_small hz (by decide) (by decide), small_keep (n := 32) (by omega), small_keep (n := 64) (by omega)]
    split at h
    · rename_i h32
      cases h
      have hm : regW w.bits = 32 := by rw [h32]; rfl
      have := clz_eq (n := 32) (k := 0) (full 32 h32 hm (by decide))
      rw [hm] at ha
      simp only [E.eval, BinOp.run, ha, Ir.Total.int, h32]
      rw [Nat.zero_add] at this
      rw [this, show regW 32 = 32 from rfl, W_nat, Nat.zero_add]
    · rename_i h64 h32
      cases h
      have hw : w.bits = 8 ∨ w.bits = 16 := by cases w <;> simp [Ir.IntW.bits] at *
      have hm : regW w.bits = 16 := by rcases hw with h | h <;> rw [h] <;> rfl
      have := clz_eq (n := w.bits) (k := 32 - w.bits) (r := (Ir.IT.mk s w.bits).rep x) (v := keep 32 ((lowPart w.bits a).eval ρ))
        (fun i hi => lowPart_bit (s := s) ha hw i (by omega))
      rw [show 32 - w.bits + w.bits = 32 by omega] at this
      simp only [E.eval, BinOp.run, Ir.Total.int]
      rw [this, hm, W_nat]
      exact less_top (by omega) (Nat.le_trans len (by rw [List.length_reverse, bitsOf_length]; omega))
  · split at h
    · rename_i h64
      cases h
      have hm : regW w.bits = 64 := by rw [h64]; rfl
      have := ctz_eq (n := 64) (m := 64) (by decide) (Nat.le_refl _) (r := (Ir.IT.mk s 64).rep x) (v := keep 64 (W 64 x))
        (fun i hi => by rw [full 64 h64 hm (by decide) i hi]; simp [hi]) (fun h => absurd h (Nat.lt_irrefl _))
      rw [hm] at ha
      simp only [E.eval, BinOp.run, ha, Ir.Total.int, h64]
      rw [Ptx.keep_64 (Ptx.bitReverse 64 _), Ptx.keep_64 (Ptx.bitReverse 64 _), this, show regW 64 = 64 from rfl, W_nat]
      have hz : ((Ir.bitsOf 64 ((Ir.IT.mk s 64).rep x)).takeWhile (!·)).length ≤ 64 :=
        Nat.le_trans len (by rw [bitsOf_length]; exact Nat.le_refl _)
      rw [keep_small hz (by decide) (by decide), small_keep (n := 32) (by omega), small_keep (n := 64) (by omega)]
    split at h
    · rename_i h32
      cases h
      have hm : regW w.bits = 32 := by rw [h32]; rfl
      have := ctz_eq (n := 32) (m := 32) (by decide) (Nat.le_refl _) (r := (Ir.IT.mk s 32).rep x) (v := keep 32 (W 32 x))
        (fun i hi => by rw [full 32 h32 hm (by decide) i hi]; simp [hi]) (fun h => absurd h (Nat.lt_irrefl _))
      rw [hm] at ha
      simp only [E.eval, BinOp.run, ha, Ir.Total.int, h32]
      rw [keep_self, brev_keep (by decide), this, show regW 32 = 32 from rfl, W_nat]
    · rename_i h64 h32
      cases h
      have hw : w.bits = 8 ∨ w.bits = 16 := by cases w <;> simp [Ir.IntW.bits] at *
      have hm : regW w.bits = 16 := by rcases hw with h | h <;> rw [h] <;> rfl
      rw [hm] at ha
      have := ctz_eq (n := w.bits) (m := 32) (by decide) (by omega) (r := (Ir.IT.mk s w.bits).rep x)
        (v := keep 32 (keep 32 (keep 16 (W 16 x) ||| BitVec.ofNat 64 (2 ^ w.bits))))
        (fun i hi => by
          have h1 := W_bit_at (s := s) (w := w) (x := x) (i := i) hi
          rw [hm] at h1
          have h2 : i < 16 := by omega
          have h3 : i < 32 := by omega
          have h4 : i < 64 := by omega
          have h5 : (BitVec.ofNat 64 (2 ^ w.bits)).getLsbD i = false := by
            rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]; simp; omega
          simp only [getLsbD_keep, BitVec.getLsbD_or, h1, h2, h3, h4, h5, decide_true, Bool.true_and, Bool.or_false])
        (fun h => by
          have h5 : (BitVec.ofNat 64 (2 ^ w.bits)).getLsbD w.bits = true := by
            rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]; simp; omega
          have h4 : w.bits < 64 := by omega
          simp only [getLsbD_keep, BitVec.getLsbD_or, h, h4, h5, decide_true, Bool.true_and, Bool.or_true])
      simp only [E.eval, BinOp.run, mkZx_ok, ha, Ir.Total.int]
      rw [keep_self, brev_keep (by decide), this, hm, W_nat]
      exact keep_small (Nat.le_trans len (by rw [bitsOf_length]; omega)) (by decide) (by decide)

end PtxLeaf
