import WasmLeaf.Arith

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntBin)
open Ir (IT)

theorem ofBits_bit : ∀ (bs : List Bool) (i : Nat), (Ir.ofBits bs).testBit i = bs.getD i false := by
  intro bs
  induction bs with
  | nil => intro i; simp [Ir.ofBits]
  | cons b bs ih =>
    intro i
    have e : Ir.ofBits (b :: bs) = (if b then 1 else 0) + 2 * Ir.ofBits bs := rfl
    rw [e]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, List.getD_cons_zero]
      cases b <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_succ, show ((if b then 1 else 0) + 2 * Ir.ofBits bs) / 2 = Ir.ofBits bs by cases b <;> simp <;> omega, ih, List.getD_cons_succ]

theorem bitsOf_get (w x i : Nat) : (Ir.bitsOf w x).getD i false = (decide (i < w) && x.testBit i) := by
  unfold Ir.bitsOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < w
  · rw [List.getElem?_range h]; simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]; simp [h]

theorem bitsOf_len (w x : Nat) : (Ir.bitsOf w x).length = w := by simp [Ir.bitsOf]

theorem turn_get (w x n i : Nat) (hn : n ≤ w) (hi : i < w) :
    ((Ir.bitsOf w x).drop n ++ (Ir.bitsOf w x).take n).getD i false = if i < w - n then x.testBit (n + i) else x.testBit (i - (w - n)) := by
  have hd : ((Ir.bitsOf w x).drop n).length = w - n := by rw [List.length_drop, bitsOf_len]
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i h
    rw [List.getElem?_append_left (by omega), List.getElem?_drop, ← List.getD_eq_getElem?_getD, bitsOf_get]
    simp; omega
  · rename_i h
    rw [List.getElem?_append_right (by omega), hd, List.getElem?_take, ite_eq_left (by omega), ← List.getD_eq_getElem?_getD, bitsOf_get]
    simp; omega

theorem turn_bv {w : Nat} (X : BitVec w) (n : Nat) (hn : n ≤ w) (hw : 0 < w) :
    BitVec.ofNat w (Ir.ofBits ((Ir.bitsOf w X.toNat).drop n ++ (Ir.bitsOf w X.toNat).take n)) = X.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, ofBits_bit, turn_get _ _ _ _ hn hi, BitVec.getLsbD_rotateRight]
  rcases Nat.lt_or_eq_of_le hn with h | h
  · rw [Nat.mod_eq_of_lt h]
    by_cases h2 : i < w - n
    · simp [h2, hi, BitVec.getLsbD]
    · simp [h2, hi, BitVec.getLsbD]
  · subst h
    simp [hi, BitVec.getLsbD]

theorem turn_left {w : Nat} (X : BitVec w) (n : Nat) (hn : n < w) :
    BitVec.ofNat w (Ir.ofBits ((Ir.bitsOf w X.toNat).drop (w - n) ++ (Ir.bitsOf w X.toNat).take (w - n))) = X.rotateLeft n := by
  rw [turn_bv X (w - n) (by omega) (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hn]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [hi]
  · rw [Nat.mod_eq_of_lt (show w - n < w by omega), show w - (w - n) = n by omega]

def rotI (it : IT) (l : Bool) (x y : Tm) : Tm := norm it (mkBin (wd it.bits) (if l then .rotl else .rotr) x y)

theorem masked_eq {n : Nat} (h : n = 32 ∨ n = 64) (z : Int) : (z % (n : Int)).toNat = (z % (2 ^ n : Nat)).toNat % n := by
  rcases h with rfl | rfl <;> omega

theorem rot_ok {it : IT} (h : it.bits = 32 ∨ it.bits = 64) {θ : Env} {x y : Tm} {z k : Int} (l : Bool) (hx : IsInt it θ x z) (hy : IsInt it θ y k) :
    IsInt it θ (rotI it l x y) (Ir.Total.int it (if l then .rotl else .rotr) z k) := by
  have hs : Size it.bits := by rcases h with h | h <;> simp [Size, h]
  have key : ∀ {w : Nat}, w = 32 ∨ w = 64 → it.bits = w →
      tot (if l then IntBin.rotl else .rotr) (BitVec.ofInt w z) (BitVec.ofInt w k) =
        BitVec.ofNat w (Ir.ofBits ((fun b : List Bool => if l then b.drop (it.bits - it.masked k) ++ b.take (it.bits - it.masked k)
          else b.drop (it.masked k) ++ b.take (it.masked k)) (Ir.bitsOf it.bits (it.rep z)))) := by
    intro w hw e
    have hm : it.masked k = (BitVec.ofInt w k).toNat % w := by
      unfold IT.masked
      rw [e, masked_eq hw, BitVec.toNat_ofInt]
    have hr : it.rep z = (BitVec.ofInt w z).toNat := by
      unfold IT.rep
      rw [e, BitVec.toNat_ofInt]
    have hl : (BitVec.ofInt w k).toNat % w < w := Nat.mod_lt _ (by omega)
    rw [hm, hr, e]
    cases l
    · exact (turn_bv _ _ (Nat.le_of_lt hl) (by omega)).symm
    · exact (turn_left _ _ hl).symm
  have hi : Ir.Total.int it (if l then .rotl else .rotr) z k = it.wrap ((Ir.ofBits ((fun b : List Bool => if l then
      b.drop (it.bits - it.masked k) ++ b.take (it.bits - it.masked k) else b.drop (it.masked k) ++ b.take (it.masked k))
      (Ir.bitsOf it.bits (it.rep z))) : Nat) : Int) := by cases l <;> rfl
  rw [hi]
  refine norm_ok hs ?_
  rw [mkBin_eval, hx.ev, hy.ev]
  rcases h with h | h
  · have hk := key (.inl rfl) h
    generalize (fun b : List Bool => if l then b.drop (it.bits - it.masked k) ++ b.take (it.bits - it.masked k)
      else b.drop (it.masked k) ++ b.take (it.masked k)) (Ir.bitsOf it.bits (it.rep z)) = r at hk ⊢
    rw [h]
    show up (tot _ (lo (canon 32 z)) (lo (canon 32 k))) = up (BitVec.ofInt 32 _)
    rw [canon_lo, canon_lo, hk, BitVec.ofInt_natCast]
  · have hk := key (.inr rfl) h
    generalize (fun b : List Bool => if l then b.drop (it.bits - it.masked k) ++ b.take (it.bits - it.masked k)
      else b.drop (it.masked k) ++ b.take (it.masked k)) (Ir.bitsOf it.bits (it.rep z)) = r at hk ⊢
    rw [h]
    show tot _ (BitVec.ofInt 64 z) (BitVec.ofInt 64 k) = BitVec.ofInt 64 _
    rw [hk, BitVec.ofInt_natCast]

end WasmLeaf
