import Wasm.VecMove

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {w : Nat}

theorem twice (hw : 0 < w) : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
  rw [← Int.pow_succ']; congr 1; omega

theorem half_pos (w : Nat) : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)

theorem num_range (hw : 0 < w) (g : Bool) (a : BitVec w) : (tyOf g w).lo ≤ num g a ∧ num g a ≤ (tyOf g w).hi := by
  have h := twice hw
  have hp := half_pos w
  have hn : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by norm_cast
  have ha := a.isLt
  cases g
  · simp only [Ir.IT.lo, Ir.IT.hi, tyOf, num, Bool.false_eq_true, ite_false]
    omega
  · simp only [Ir.IT.lo, Ir.IT.hi, tyOf, num, ite_true]
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega

theorem num_ofInt (hw : 0 < w) (g : Bool) {z : Int} (h1 : (tyOf g w).lo ≤ z) (h2 : z ≤ (tyOf g w).hi) : num g (BitVec.ofInt w z) = z := by
  have hr := num_range hw g (BitVec.ofInt w z)
  have he := congrArg BitVec.toNat (ofInt_num g (BitVec.ofInt w z))
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt] at he
  have h := twice hw
  have hp := half_pos w
  have hn : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by norm_cast
  rw [hn] at he
  generalize num g (BitVec.ofInt w z) = y at *
  have m1 := Int.emod_nonneg y (show (2 : Int) ^ w ≠ 0 by omega)
  have m2 := Int.emod_nonneg z (show (2 : Int) ^ w ≠ 0 by omega)
  have he2 : y % 2 ^ w = z % 2 ^ w := by omega
  have e1 := Int.emod_add_mul_ediv y (2 ^ w)
  have e2 := Int.emod_add_mul_ediv z (2 ^ w)
  have hd : y - z = 2 ^ w * (y / 2 ^ w - z / 2 ^ w) := by rw [Int.mul_sub]; omega
  have hlt : -(2 ^ w) < y - z ∧ y - z < 2 ^ w := by
    cases g <;> simp only [Ir.IT.lo, Ir.IT.hi, tyOf, Bool.false_eq_true, ite_false, ite_true] at h1 h2 hr <;> omega
  generalize y / 2 ^ w - z / 2 ^ w = q at hd
  generalize (2 : Int) ^ w = M at *
  have hq : q = 0 := by
    rcases Int.lt_trichotomy q 0 with hq | hq | hq
    · have : M * q ≤ M * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · exact hq
    · have : M * 1 ≤ M * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  subst hq
  omega

theorem min_ofInt (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    (if g then VecBin.minS else .minU).eval a b = BitVec.ofInt w (min (num g a) (num g b)) := by
  apply BitVec.eq_of_toNat_eq
  rw [← least_of hw, Ir.Soft.least]
  simp only [wrap_num hw]
  exact rep_eq g _

theorem max_ofInt (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    (if g then VecBin.maxS else .maxU).eval a b = BitVec.ofInt w (max (num g a) (num g b)) := by
  apply BitVec.eq_of_toNat_eq
  rw [← most_of hw, Ir.Soft.most]
  simp only [wrap_num hw]
  exact rep_eq g _

theorem clamp_in (hw : 0 < w) (g : Bool) (z : Int) : (tyOf g w).lo ≤ (tyOf g w).clamp z ∧ (tyOf g w).clamp z ≤ (tyOf g w).hi := by
  have h := twice hw
  have hp := half_pos w
  cases g <;> simp only [Ir.IT.clamp, Ir.IT.lo, Ir.IT.hi, tyOf, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem sat_int (hw : 0 < w) (g : Bool) (z : Int) : num g (BitVec.ofInt w ((tyOf g w).clamp z)) = (tyOf g w).clamp z :=
  num_ofInt hw g (clamp_in hw g z).1 (clamp_in hw g z).2

end

theorem lo_wide (s : Shape) (hs : s ≠ .b64) (g : Bool) : (tyOf g s.wide.bits).lo ≤ (tyOf g s.bits).lo := by
  cases s <;> first | exact absurd rfl hs | (cases g <;> decide)

theorem hi_wide (s : Shape) (hs : s ≠ .b64) (g : Bool) : (tyOf g s.bits).hi ≤ (tyOf g s.wide.bits).hi := by
  cases s <;> first | exact absurd rfl hs | (cases g <;> decide)

theorem lo_hi (s : Shape) (g : Bool) : (tyOf g s.bits).lo ≤ (tyOf g s.bits).hi := by cases s <;> cases g <;> decide

theorem box_nat {a b M : Int} (h1 : 0 ≤ a) (h2 : a ≤ M) (h3 : 0 ≤ b) (h4 : b ≤ M) : 0 ≤ a * b ∧ a * b ≤ M * M :=
  ⟨Int.mul_nonneg h1 h3, Int.mul_le_mul h2 h4 h3 (by omega)⟩

theorem box_int {a b H : Int} (h1 : -H ≤ a) (h2 : a ≤ H) (h3 : -H ≤ b) (h4 : b ≤ H) : -(H * H) ≤ a * b ∧ a * b ≤ H * H := by
  have h := Nat.mul_le_mul (show a.natAbs ≤ H.natAbs by omega) (show b.natAbs ≤ H.natAbs by omega)
  rw [← Int.natAbs_mul, ← Int.natAbs_mul] at h
  have hp : 0 ≤ H * H := Int.mul_nonneg (by omega) (by omega)
  generalize a * b = p at *
  generalize H * H = q at *
  omega

theorem num_mul (s : Shape) (hs : s ≠ .b64) (g : Bool) (x y : BitVec s.bits) :
    num g (BitVec.ofInt s.wide.bits (num g x * num g y)) = num g x * num g y := by
  have hx := num_range s.pos g x
  have hy := num_range s.pos g y
  have hw := wide_bits hs
  refine num_ofInt s.wide.pos g ?_ ?_
  all_goals
    generalize num g x = a at *
    generalize num g y = b at *
    cases s <;> first | exact absurd rfl hs | skip
    all_goals
      cases g <;> simp only [Ir.IT.lo, Ir.IT.hi, tyOf, Shape.bits, Shape.wide, Bool.false_eq_true, ite_false, ite_true] at *
  all_goals
    simp only [show ((2 : Int) ^ 8 - 1) = 255 by decide, show ((2 : Int) ^ (8 - 1) - 1) = 127 by decide, show (-(2 : Int) ^ (8 - 1)) = -128 by decide,
      show ((2 : Int) ^ 16 - 1) = 65535 by decide, show ((2 : Int) ^ (16 - 1) - 1) = 32767 by decide, show (-(2 : Int) ^ (16 - 1)) = -32768 by decide,
      show ((2 : Int) ^ 32 - 1) = 4294967295 by decide, show ((2 : Int) ^ (32 - 1) - 1) = 2147483647 by decide,
      show (-(2 : Int) ^ (32 - 1)) = -2147483648 by decide, show ((2 : Int) ^ 64 - 1) = 18446744073709551615 by decide,
      show ((2 : Int) ^ (64 - 1) - 1) = 9223372036854775807 by decide, show (-(2 : Int) ^ (64 - 1)) = -9223372036854775808 by decide] at *
  all_goals
    first
      | (have h := box_nat (M := 255) hx.1 hx.2 hy.1 hy.2; omega)
      | (have h := box_nat (M := 65535) hx.1 hx.2 hy.1 hy.2; omega)
      | (have h := box_nat (M := 4294967295) hx.1 hx.2 hy.1 hy.2; omega)
      | (have h := box_int (H := 128) (a := a) (b := b) (by omega) (by omega) (by omega) (by omega); omega)
      | (have h := box_int (H := 32768) (a := a) (b := b) (by omega) (by omega) (by omega) (by omega); omega)
      | (have h := box_int (H := 2147483648) (a := a) (b := b) (by omega) (by omega) (by omega) (by omega); omega)

theorem at_narrow (s : Shape) (hs : s = .b8 ∨ s = .b16) (g : Bool) (ρ : Nat → BitVec 128) (a b : Term) {i : Nat} (hi : i < s.count) :
    at_ s ((Term.op2 (.narrow s.wide g) a b).eval ρ) i =
      BitVec.ofInt _ ((tyOf g s.bits).clamp (if i < s.wide.count then at_ s.wide (a.eval ρ) i else at_ s.wide (b.eval ρ) (i - s.wide.count)).toInt) := by
  rcases hs with rfl | rfl <;> cases g <;> exact at_of _ _ hi

def ceilU (s : Shape) : BitVec s.wide.bits := BitVec.ofInt _ (tyOf false s.bits).hi

def narrowed (s : Shape) (g : Bool) (a b : Term) : Term :=
  if g then .op2 (.narrow s.wide true) a b
  else .op2 (.narrow s.wide false) (.op2 (.bin s.wide .minU) a (.const (splat s.wide (ceilU s)))) (.op2 (.bin s.wide .minU) b (.const (splat s.wide (ceilU s))))

theorem signed_small (s : Shape) (hs : s ≠ .b64) {z : Int} (h1 : 0 ≤ z) (h2 : z ≤ (tyOf false s.bits).hi) :
    (BitVec.ofInt s.wide.bits z).toInt = z := by
  refine num_ofInt s.wide.pos true ?_ ?_
  · refine Int.le_trans ?_ h1
    cases s <;> decide
  · refine Int.le_trans h2 ?_
    cases s <;> first | exact absurd rfl hs | decide

theorem narrowed_at (s : Shape) (hs : s = .b8 ∨ s = .b16) (g : Bool) (ρ : Nat → BitVec 128) (a b : Term) {i : Nat} (hi : i < s.count) :
    at_ s ((narrowed s g a b).eval ρ) i =
      BitVec.ofInt _ ((tyOf g s.bits).clamp
        (num g (if i < s.wide.count then at_ s.wide (a.eval ρ) i else at_ s.wide (b.eval ρ) (i - s.wide.count)))) := by
  have h6 : s ≠ .b64 := by rcases hs with rfl | rfl <;> decide
  have hc := wide_count h6
  cases g
  · simp only [narrowed, Bool.false_eq_true, ite_false]
    rw [at_narrow s hs false ρ _ _ hi]
    have key : ∀ (t : Term) (j : Nat), j < s.wide.count →
        (at_ s.wide ((Term.op2 (.bin s.wide .minU) t (.const (splat s.wide (ceilU s)))).eval ρ) j).toInt =
          min (num false (at_ s.wide (t.eval ρ) j)) (tyOf false s.bits).hi := by
      intro t j hj
      rw [at_bin s.wide .minU ρ _ _ hj]
      have hm := min_ofInt s.wide.pos false (at_ s.wide (t.eval ρ) j) (ceilU s)
      simp only [Bool.false_eq_true, ite_false] at hm
      rw [show (Term.const (splat s.wide (ceilU s))).eval ρ = splat s.wide (ceilU s) from rfl, at_splat s.wide _ hj, hm]
      have h0 : (0 : Int) ≤ num false (at_ s.wide (t.eval ρ) j) := Int.natCast_nonneg _
      have h1 : (0 : Int) ≤ (tyOf false s.bits).hi := by cases s <;> decide
      have h2 : num false (ceilU s) = (tyOf false s.bits).hi := by
        refine num_ofInt s.wide.pos false ?_ (hi_wide s h6 false)
        cases s <;> decide
      rw [h2]
      exact signed_small s h6 (by omega) (by omega)
    have h1 : (0 : Int) ≤ (tyOf false s.bits).hi := by cases s <;> decide
    split
    · rename_i h
      rw [key a i h]
      congr 1
      simp only [Ir.IT.clamp]; omega
    · rename_i h
      rw [key b _ (by omega)]
      congr 1
      simp only [Ir.IT.clamp]; omega
  · simp only [narrowed, ite_true]
    rw [at_narrow s hs true ρ _ _ hi]
    rfl

section

variable {T : Ir.Types} {kr k : Ir.Key} {g : Bool} {s : Shape}

theorem lane_narrow_of {o : LaneOp} (ho : o = .vecNarrowSat ∨ o = .vecNarrowWrap) (hs : s ≠ .b64) {e er : El} (h1 : er.bytes = s.bytes)
    (h2 : e.bytes = s.wide.bytes) (hr : Ir.Soft.shape T kr = ⟨er, s.count⟩) (hk : Ir.Soft.shape T k = ⟨e, s.wide.count⟩) {a b v : BitVec 128}
    (h : ∀ i, i < s.count →
      conv o e er (if i < s.wide.count then at_ s.wide a i else at_ s.wide b (i - s.wide.count)).toNat = (at_ s v i).toNat) :
    Ir.Soft.lane T o [kr, k, k] [.bits (bytesOf a), .bits (bytesOf b)] = .ok (bytesOf v) := by
  have hc := wide_count hs
  rw [lane_narrow ho (n := s.wide.count) (by rw [hr, ← hc]) hk, ← hc, h1, h2]
  refine congrArg _ (row_of s fun i hi => ?_)
  rw [← h i hi]
  split
  · rename_i hl; rw [cell_of s.wide a hl]
  · rename_i hl; rw [cell_of s.wide b (by omega)]

theorem narrowSat_sound (hs : s = .b8 ∨ s = .b16) (hr : Ir.Soft.shape T kr = ⟨laneTy g s, s.count⟩)
    (hk : Ir.Soft.shape T k = ⟨laneTy g s.wide, s.wide.count⟩) (a b : BitVec 128) :
    Ir.Soft.lane T .vecNarrowSat [kr, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((narrowed s g (.arg 0) (.arg 1)).eval (two a b))) := by
  refine lane_narrow_of (.inl rfl) (by rcases hs with rfl | rfl <;> decide) (laneTy_bytes g s) (laneTy_bytes g s.wide) hr hk fun i hi => ?_
  rw [narrowed_at s hs g _ _ _ hi]
  show (tyOf g s.bits).rep ((tyOf g s.bits).clamp ((tyOf g s.wide.bits).wrap _)) = _
  rw [wrap_num s.wide.pos, rep_eq]
  rfl

def lowMask (s : Shape) : BitVec s.wide.bits := BitVec.ofInt _ (tyOf false s.bits).hi

def narrowWrap (s : Shape) (a b : Term) : Term :=
  .op2 (.narrow s.wide false) (.op2 .and a (.const (splat s.wide (lowMask s)))) (.op2 .and b (.const (splat s.wide (lowMask s))))

theorem and_low (s : Shape) (hs : s ≠ .b64) (x : BitVec s.wide.bits) : x &&& lowMask s = BitVec.ofInt _ ((x.toNat % 2 ^ s.bits : Nat) : Int) := by
  have hm : lowMask s = BitVec.ofNat _ (2 ^ s.bits - 1) := by cases s <;> first | exact absurd rfl hs | rfl
  have h1 : 2 ^ s.bits ≤ 2 ^ s.wide.bits := Nat.pow_le_pow_right (by decide) (bits_le s)
  have h2 := Nat.two_pow_pos s.bits
  have h3 := Nat.mod_lt x.toNat h2
  apply BitVec.eq_of_toNat_eq
  rw [hm, ofInt_nat, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ s.bits - 1 < _ by omega),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h3 h1)]

theorem narrowWrap_sound {h : Bool} (hs : s = .b8 ∨ s = .b16) (hr : Ir.Soft.shape T kr = ⟨laneTy h s, s.count⟩)
    (hk : Ir.Soft.shape T k = ⟨laneTy g s.wide, s.wide.count⟩) (a b : BitVec 128) :
    Ir.Soft.lane T .vecNarrowWrap [kr, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((narrowWrap s (.arg 0) (.arg 1)).eval (two a b))) := by
  have h6 : s ≠ .b64 := by rcases hs with rfl | rfl <;> decide
  have hc := wide_count h6
  refine lane_narrow_of (.inr rfl) h6 (laneTy_bytes h s) (laneTy_bytes g s.wide) hr hk fun i hi => ?_
  show (tyOf h s.bits).rep ((tyOf g s.wide.bits).wrap _) = _
  rw [wrap_num s.wide.pos, rep_eq, narrowWrap, at_narrow s hs false _ _ _ hi]
  congr 1
  have key : ∀ (v : BitVec 128) (j : Nat), j < s.wide.count → (at_ s.wide (v &&& splat s.wide (lowMask s)) j).toInt =
      (((at_ s.wide v j).toNat % 2 ^ s.bits : Nat) : Int) := by
    intro v j hj
    have h2 := Nat.two_pow_pos s.bits
    have h3 := Nat.mod_lt (at_ s.wide v j).toNat h2
    rw [at_and, at_splat s.wide _ hj, and_low s h6]
    refine signed_small s h6 (Int.natCast_nonneg _) ?_
    show _ ≤ (2 : Int) ^ s.bits - 1
    have hn : ((2 ^ s.bits : Nat) : Int) = (2 : Int) ^ s.bits := by norm_cast
    omega
  have fin : ∀ x : BitVec s.wide.bits, BitVec.ofInt s.bits (num g x) =
      BitVec.ofInt s.bits ((tyOf false s.bits).clamp ((x.toNat % 2 ^ s.bits : Nat) : Int)) := by
    intro x
    have h2 := Nat.two_pow_pos s.bits
    have h3 := Nat.mod_lt x.toNat h2
    have hn : ((2 ^ s.bits : Nat) : Int) = (2 : Int) ^ s.bits := by norm_cast
    have hcl : (tyOf false s.bits).clamp ((x.toNat % 2 ^ s.bits : Nat) : Int) = ((x.toNat % 2 ^ s.bits : Nat) : Int) := by
      simp only [Ir.IT.clamp, Ir.IT.lo, Ir.IT.hi, tyOf, Bool.false_eq_true, ite_false]
      omega
    rw [hcl, ofInt_nat, ← low_ofInt (bits_le s) (num g x), ofInt_num]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod]
  show _ = BitVec.ofInt _ ((tyOf false s.bits).clamp (if i < s.wide.count then at_ s.wide (a &&& splat s.wide (lowMask s)) i
    else at_ s.wide (b &&& splat s.wide (lowMask s)) (i - s.wide.count)).toInt)
  split
  · rename_i hl; rw [key a i hl]; exact fin _
  · rename_i hl; rw [key b _ (by omega)]; exact fin _

theorem total_mulSat {w : Nat} (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.total (.int (tyOf g w)) .mulSat a.toNat b.toNat = (BitVec.ofInt w ((tyOf g w).clamp (num g a * num g b))).toNat := by
  rw [total_of hw g _ (by decide) (by decide)]; rfl

theorem mulSat_sound (hs : s = .b8 ∨ s = .b16) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a b : BitVec 128) :
    Ir.Soft.lane T .vecMulSat [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((narrowed s g (.op2 (.extmul s false g) (.arg 0) (.arg 1)) (.op2 (.extmul s true g) (.arg 0) (.arg 1))).eval (two a b))) := by
  have h6 : s ≠ .b64 := by rcases hs with rfl | rfl <;> decide
  have hc := wide_count h6
  refine int2 rfl hk hk fun i hi => ?_
  rw [laneTy, total_mulSat s.pos, narrowed_at s hs g _ _ _ hi]
  congr 3
  split
  · rename_i h
    rw [at_extmul s false g _ _ _ h, mul_ofInt, num_mul s h6]
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    rfl
  · rename_i h
    rw [at_extmul s true g _ _ _ (by omega), mul_ofInt, num_mul s h6]
    simp only [ite_true, Nat.sub_add_cancel (Nat.le_of_not_lt h)]
    rfl

end

end Wasm.VecIr
