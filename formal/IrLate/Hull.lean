import IrLate.Rules
import IrWf.Number
set_option autoImplicit false

namespace Ir.Late

open Elide

abbrev Box := Int × Int
abbrev Hulls := Std.TreeMap Vid Box
abbrev Kinds := Std.TreeMap Vid Ty

def Box.Holds (b : Box) (z : Int) : Prop := b.1 ≤ z ∧ z ≤ b.2
def Box.within (a b : Box) : Bool := decide (b.1 ≤ a.1) && decide (a.2 ≤ b.2)

def side (T : Types) (H : Hulls) (K : Kinds) : Opnd → Option Box
  | .val v => match H[v]? with
    | some b => some b
    | none => match K[v]? with
      | some t => match T.key t with
        | .int g w => some ((IT.mk g w.bits).lo, (IT.mk g w.bits).hi)
        | .bool => some (0, 1)
        | _ => none
      | none => none
  | .int z (some t) => match T.key t with
    | .int _ _ => some (z, z)
    | _ => none
  | _ => none

def inside (t : IT) (r : Box) : Option Box := if t.fits r.1 && t.fits r.2 then some r else none
def cut (t : IT) (r : Box) : Box := (max t.lo r.1, min t.hi r.2)

def least (b : Box) : Nat := (max 0 b.1).toNat
def most (t : IT) (b : Box) : Nat := (min ((t.bits : Int) - 1) b.2).toNat
def fair (t : IT) (b : Box) : Prop := 0 ≤ b.1 ∧ b.2 < t.bits
instance (t : IT) (b : Box) : Decidable (fair t b) := inferInstanceAs (Decidable (_ ∧ _))

def full (a b : Box) : Int := 2 ^ ((max a.2 b.2).toNat.log2 + 1) - 1

def spread (t : IT) (op : Op) (a b : Box) : Option Box :=
  match op with
  | .arith .add => some (cut t (a.1 + b.1, a.2 + b.2))
  | .arith .sub => some (cut t (a.1 - b.2, a.2 - b.1))
  | .arith .mul => if 0 ≤ a.1 ∧ 0 ≤ b.1 then some (cut t (a.1 * b.1, a.2 * b.2)) else none
  | .arith .div => if 0 ≤ a.1 ∧ 0 ≤ b.1 then some (a.1 / max 1 b.2, a.2 / max 1 b.1) else none
  | .arith .rem => if 0 ≤ a.1 ∧ 0 ≤ b.1 then some (0, min a.2 (b.2 - 1)) else none
  | .arith .shr => if 0 ≤ a.1 then some (0, a.2 / 2 ^ least b) else none
  | .arith .shl => if 0 ≤ a.1 then inside t (a.1 * 2 ^ least b, a.2 * 2 ^ most t b) else none
  | .total .shrWrap => if 0 ≤ a.1 ∧ fair t b then some (0, a.2 / 2 ^ least b) else none
  | .total .shlWrap => if 0 ≤ a.1 ∧ fair t b then inside t (a.1 * 2 ^ least b, a.2 * 2 ^ most t b) else none
  | .total .popcount | .total .clz | .total .ctz => some (0, t.bits)
  | .total .addSat => some (t.clamp (a.1 + b.1), t.clamp (a.2 + b.2))
  | .total .subSat => some (t.clamp (a.1 - b.2), t.clamp (a.2 - b.1))
  | .total .addWrap => inside t (a.1 + b.1, a.2 + b.2)
  | .total .subWrap => inside t (a.1 - b.2, a.2 - b.1)
  | .total .mulWrap => if 0 ≤ a.1 ∧ 0 ≤ b.1 then inside t (a.1 * b.1, a.2 * b.2) else none
  | .total .and =>
    if 0 ≤ b.1 ∧ b.2 ≤ t.hi then some (0, b.2) else if 0 ≤ a.1 ∧ a.2 ≤ t.hi then some (0, a.2) else none
  | .total .or | .total .xor => if 0 ≤ a.1 ∧ 0 ≤ b.1 ∧ full a b ≤ t.hi then some (0, full a b) else none
  | _ => none

theorem inside_ok {t : IT} {r s : Box} {z : Int} (h : inside t r = some s) (k : r.Holds z) : s.Holds z ∧ t.fits z = true := by
  unfold inside at h
  split at h
  · rename_i e
    cases h
    simp only [Bool.and_eq_true, fits_iff] at e
    exact ⟨k, fits_iff.mpr ⟨Int.le_trans e.1.1 k.1, Int.le_trans k.2 e.2.2⟩⟩
  · cases h

theorem cut_ok {t : IT} {r : Box} {z : Int} (h : t.fits z = true) (k : r.Holds z) : (cut t r).Holds z := by
  have := fits_iff.mp h
  exact ⟨Int.max_le.mpr ⟨this.1, k.1⟩, Int.le_min.mpr ⟨this.2, k.2⟩⟩

theorem keep_ok {t : IT} {z y : Int} (h : t.keep z = .ok y) : y = z ∧ t.fits z = true := by
  unfold IT.keep at h; split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem pow_pos (k : Nat) : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)

theorem pow_mono {k n : Nat} (h : k ≤ n) : (2 : Int) ^ k ≤ 2 ^ n := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem shift_down {a : Box} {z : Int} {l k : Nat} (h0 : 0 ≤ a.1) (h : a.Holds z) (hl : l ≤ k) : Box.Holds (0, a.2 / 2 ^ l) (z / 2 ^ k) := by
  have hz : 0 ≤ z := Int.le_trans h0 h.1
  refine ⟨Int.ediv_nonneg hz (Int.le_of_lt (pow_pos k)), Int.le_trans ?_ (Int.ediv_le_ediv (pow_pos l) h.2)⟩
  refine Int.le_ediv_of_mul_le (pow_pos l) (Int.le_trans (Int.mul_le_mul_of_nonneg_left (pow_mono hl) (Int.ediv_nonneg hz (Int.le_of_lt (pow_pos k)))) ?_)
  exact Int.ediv_mul_le z (Int.ne_of_gt (pow_pos k))

theorem shift_up {a : Box} {z : Int} {l k n : Nat} (h0 : 0 ≤ a.1) (h : a.Holds z) (hl : l ≤ k) (hn : k ≤ n) :
    Box.Holds (a.1 * 2 ^ l, a.2 * 2 ^ n) (z * 2 ^ k) := by
  have hz : 0 ≤ z := Int.le_trans h0 h.1
  exact ⟨Int.mul_le_mul h.1 (pow_mono hl) (Int.le_of_lt (pow_pos l)) hz, Int.mul_le_mul h.2 (pow_mono hn) (Int.le_of_lt (pow_pos k)) (Int.le_trans hz h.2)⟩

theorem between {t : IT} {b : Box} {y : Int} (hb : b.Holds y) (h0 : 0 ≤ y) (h1 : y < t.bits) : least b ≤ y.toNat ∧ y.toNat ≤ most t b := by
  obtain ⟨b1, b2⟩ := hb
  unfold least most
  omega

theorem fair_masked {t : IT} {b : Box} {y : Int} (hb : b.Holds y) (h : fair t b) : t.masked y = y.toNat ∧ 0 ≤ y ∧ y < t.bits := by
  obtain ⟨b1, b2⟩ := hb
  obtain ⟨h1, h2⟩ := h
  have h3 : 0 ≤ y := Int.le_trans h1 b1
  have h4 : y < t.bits := Int.lt_of_le_of_lt b2 h2
  exact ⟨by unfold IT.masked; rw [Int.emod_eq_of_lt h3 h4], h3, h4⟩

theorem product {a b : Box} {x y : Int} (ha : a.Holds x) (hb : b.Holds y) (h : 0 ≤ a.1 ∧ 0 ≤ b.1) : Box.Holds (a.1 * b.1, a.2 * b.2) (x * y) :=
  ⟨Int.mul_le_mul ha.1 hb.1 h.2 (Int.le_trans h.1 ha.1), Int.mul_le_mul ha.2 hb.2 (Int.le_trans h.2 hb.1) (Int.le_trans (Int.le_trans h.1 ha.1) ha.2)⟩

theorem rep_id {g : Bool} {w : IntW} {z : Int} (h0 : 0 ≤ z) (h1 : z ≤ (IT.mk g w.bits).hi) : (IT.mk g w.bits).rep z = z.toNat := by
  unfold IT.rep
  have : z < ((2 ^ w.bits : Nat) : Int) := by
    unfold IT.hi at h1
    cases g <;> cases w <;> simp [IntW.bits] at h1 ⊢ <;> omega
  rw [Int.emod_eq_of_lt h0 this]

theorem and_ok {g : Bool} {w : IntW} {y : Int} {n : Nat} (h : (n : Int) ≤ y) (h1 : y ≤ (IT.mk g w.bits).hi) :
    Box.Holds (0, y) ((IT.mk g w.bits).wrap n) := by
  have bits : 0 < (IT.mk g w.bits).bits := by cases w <;> simp [IntW.bits]
  rw [wrap_fit (fits_iff.mpr ⟨Int.le_trans (Wf.IT.around bits).1 (Int.natCast_nonneg n), Int.le_trans h h1⟩)]
  exact ⟨Int.natCast_nonneg n, h⟩

theorem spread_arith {g : Bool} {w : IntW} {o : Arith} {a b r : Box} {x y z : Int} (h : spread ⟨g, w.bits⟩ (.arith o) a b = some r)
    (ha : a.Holds x) (hb : b.Holds y) (hz : o.run ⟨g, w.bits⟩ x y = .ok z) : r.Holds z := by
  cases o <;> simp only [spread, reduceCtorEq] at h
  · cases h; obtain ⟨rfl, f⟩ := keep_ok hz
    exact cut_ok f ⟨Int.add_le_add ha.1 hb.1, Int.add_le_add ha.2 hb.2⟩
  · cases h; obtain ⟨rfl, f⟩ := keep_ok hz
    exact cut_ok f ⟨Int.sub_le_sub ha.1 hb.2, Int.sub_le_sub ha.2 hb.1⟩
  · split at h
    · rename_i c; cases h; obtain ⟨rfl, f⟩ := keep_ok hz
      exact cut_ok f (product ha hb c)
    · cases h
  · split at h
    · rename_i c; cases h
      have ne : y ≠ 0 := by
        intro e; simp only [Arith.run, ite_eq_left e] at hz; cases hz
      have hy : 0 < y := by have := hb.1; have := c.2; omega
      have hx : 0 ≤ x := Int.le_trans c.1 ha.1
      simp only [Arith.run, ite_eq_right ne] at hz
      obtain ⟨rfl, _⟩ := keep_ok hz
      rw [Int.tdiv_eq_ediv_of_nonneg hx]
      have q : 0 ≤ x / y := Int.ediv_nonneg hx (Int.le_of_lt hy)
      have low : max 1 b.1 ≤ y := by have := hb.1; omega
      have top : y ≤ max 1 b.2 := by have := hb.2; omega
      have base : 0 ≤ a.1 / max 1 b.2 := Int.ediv_nonneg c.1 (by omega)
      refine ⟨Int.le_ediv_of_mul_le hy (Int.le_trans (Int.mul_le_mul_of_nonneg_left top base) (Int.le_trans (Int.ediv_mul_le a.1 (by omega)) ha.1)), Int.le_ediv_of_mul_le (by omega) (Int.le_trans (Int.mul_le_mul_of_nonneg_left low q) (Int.le_trans ?_ ha.2))⟩
      exact Int.ediv_mul_le x ne
    · cases h
  · split at h
    · rename_i c; cases h
      have ne : y ≠ 0 := by
        intro e; simp only [Arith.run, ite_eq_left e] at hz; cases hz
      have hy : 0 < y := by have := hb.1; have := c.2; omega
      have hx : 0 ≤ x := Int.le_trans c.1 ha.1
      simp only [Arith.run, ite_eq_right ne] at hz
      split at hz
      · cases hz
        rw [Int.tmod_eq_emod_of_nonneg hx]
        have k1 := Int.emod_nonneg x ne
        have k2 := Int.emod_lt_of_pos x hy
        have k3 : x % y ≤ x := by
          have := Int.mul_ediv_add_emod x y
          have q : 0 ≤ y * (x / y) := Int.mul_nonneg (Int.le_of_lt hy) (Int.ediv_nonneg hx (Int.le_of_lt hy))
          omega
        have h2 := ha.2
        have h3 := hb.2
        exact ⟨k1, Int.le_min.mpr ⟨by omega, by omega⟩⟩
      · cases hz
    · cases h
  · split at h
    · rename_i c
      simp only [Arith.run, IT.amount] at hz
      split at hz
      · rename_i k hk
        split at hk
        · rename_i e
          cases hk; cases hz
          obtain ⟨k1, k2⟩ := between (t := IT.mk g w.bits) hb e.1 e.2
          obtain ⟨h1, h2⟩ := inside_ok h (shift_up c ha k1 k2)
          rw [wrap_fit h2]; exact h1
        · cases hk
      · cases hz
    · cases h
  · split at h
    · rename_i c; cases h
      simp only [Arith.run, IT.amount] at hz
      split at hz
      · rename_i k hk
        split at hk
        · rename_i e
          cases hk; cases hz
          exact shift_down c ha (between (t := IT.mk g w.bits) hb e.1 e.2).1
        · cases hk
      · cases hz
    · cases h

theorem count_le (p : Bool → Bool) (l : List Bool) : (l.takeWhile p).length ≤ l.length := (List.takeWhile_sublist p).length_le

theorem bits_length (n x : Nat) : (bitsOf n x).length = n := by simp [bitsOf]

theorem clamp_mono {t : IT} {a b : Int} (h : a ≤ b) : t.clamp a ≤ t.clamp b := by
  unfold IT.clamp
  omega

theorem full_ok {a b : Box} {x y : Int} (ha : a.Holds x) (hb : b.Holds y) (h0 : 0 ≤ a.1) (h1 : 0 ≤ b.1) :
    x.toNat < 2 ^ ((max a.2 b.2).toNat.log2 + 1) ∧ y.toNat < 2 ^ ((max a.2 b.2).toNat.log2 + 1) := by
  have top : (max a.2 b.2).toNat < 2 ^ ((max a.2 b.2).toNat.log2 + 1) := Nat.lt_log2_self
  have := ha.2
  have := hb.2
  have := Int.le_max_left a.2 b.2
  have := Int.le_max_right a.2 b.2
  constructor <;> omega

theorem full_nat {a b : Box} {n : Nat} (h : n < 2 ^ ((max a.2 b.2).toNat.log2 + 1)) : (n : Int) ≤ full a b := by
  unfold full
  have : (n : Int) < ((2 ^ ((max a.2 b.2).toNat.log2 + 1) : Nat) : Int) := Int.ofNat_lt.mpr h
  rw [Int.natCast_pow] at this
  have two : ((2 : Nat) : Int) = 2 := rfl
  rw [two] at this
  omega

theorem spread_total {g : Bool} {w : IntW} {o : Total} {a b r : Box} {x y : Int} (h : spread ⟨g, w.bits⟩ (.total o) a b = some r)
    (ha : a.Holds x) (hb : b.Holds y) : r.Holds (o.int ⟨g, w.bits⟩ x y) := by
  cases o <;> simp only [spread, reduceCtorEq] at h
  · obtain ⟨h1, h2⟩ := inside_ok (z := x + y) h ⟨Int.add_le_add ha.1 hb.1, Int.add_le_add ha.2 hb.2⟩
    simp only [Total.int]; rw [wrap_fit h2]; exact h1
  · obtain ⟨h1, h2⟩ := inside_ok (z := x - y) h ⟨Int.sub_le_sub ha.1 hb.2, Int.sub_le_sub ha.2 hb.1⟩
    simp only [Total.int]; rw [wrap_fit h2]; exact h1
  · split at h
    · rename_i c
      obtain ⟨h1, h2⟩ := inside_ok h (product ha hb c)
      simp only [Total.int]; rw [wrap_fit h2]; exact h1
    · cases h
  · split at h
    · rename_i c
      obtain ⟨e, e1, e2⟩ := fair_masked hb c.2
      obtain ⟨k1, k2⟩ := between hb e1 e2
      obtain ⟨h1, h2⟩ := inside_ok h (shift_up c.1 ha k1 k2)
      simp only [Total.int, e]; rw [wrap_fit h2]; exact h1
    · cases h
  · split at h
    · rename_i c; cases h
      obtain ⟨e, e1, e2⟩ := fair_masked hb c.2
      simp only [Total.int, e]
      exact shift_down c.1 ha (between hb e1 e2).1
    · cases h
  · cases h
    exact ⟨clamp_mono (Int.add_le_add ha.1 hb.1), clamp_mono (Int.add_le_add ha.2 hb.2)⟩
  · cases h
    exact ⟨clamp_mono (Int.sub_le_sub ha.1 hb.2), clamp_mono (Int.sub_le_sub ha.2 hb.1)⟩
  · simp only [Total.int]
    split at h
    · rename_i c; cases h
      have hy : 0 ≤ y := Int.le_trans c.1 hb.1
      refine and_ok ?_ c.2
      rw [rep_id hy (Int.le_trans hb.2 c.2)]
      have : Nat.land ((IT.mk g w.bits).rep x) y.toNat ≤ y.toNat := Nat.and_le_right
      have := hb.2
      omega
    · split at h
      · rename_i c; cases h
        have hx : 0 ≤ x := Int.le_trans c.1 ha.1
        refine and_ok ?_ c.2
        rw [rep_id hx (Int.le_trans ha.2 c.2)]
        have : Nat.land x.toNat ((IT.mk g w.bits).rep y) ≤ x.toNat := Nat.and_le_left
        have := ha.2
        omega
      · cases h
  · simp only [Total.int]
    split at h
    · rename_i c; cases h
      have hx : 0 ≤ x := Int.le_trans c.1 ha.1
      have hy : 0 ≤ y := Int.le_trans c.2.1 hb.1
      obtain ⟨k1, k2⟩ := full_ok ha hb c.1 c.2.1
      have e1 : x ≤ full a b := by have := full_nat k1; omega
      have e2 : y ≤ full a b := by have := full_nat k2; omega
      refine and_ok ?_ c.2.2
      rw [rep_id hx (Int.le_trans e1 c.2.2), rep_id hy (Int.le_trans e2 c.2.2)]
      exact full_nat (Nat.or_lt_two_pow k1 k2)
    · cases h
  · simp only [Total.int]
    split at h
    · rename_i c; cases h
      have hx : 0 ≤ x := Int.le_trans c.1 ha.1
      have hy : 0 ≤ y := Int.le_trans c.2.1 hb.1
      obtain ⟨k1, k2⟩ := full_ok ha hb c.1 c.2.1
      have e1 : x ≤ full a b := by have := full_nat k1; omega
      have e2 : y ≤ full a b := by have := full_nat k2; omega
      refine and_ok ?_ c.2.2
      rw [rep_id hx (Int.le_trans e1 c.2.2), rep_id hy (Int.le_trans e2 c.2.2)]
      exact full_nat (Nat.xor_lt_two_pow k1 k2)
    · cases h
  · cases h
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have := List.length_filter_le id (bitsOf w.bits ((IT.mk g w.bits).rep x))
    rw [bits_length] at this
    exact Int.ofNat_le.mpr this
  · cases h
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have := count_le (!·) (bitsOf w.bits ((IT.mk g w.bits).rep x)).reverse
    rw [List.length_reverse, bits_length] at this
    exact Int.ofNat_le.mpr this
  · cases h
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have := count_le (!·) (bitsOf w.bits ((IT.mk g w.bits).rep x))
    rw [bits_length] at this
    exact Int.ofNat_le.mpr this

end Ir.Late
