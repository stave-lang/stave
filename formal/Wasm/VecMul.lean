import Wasm.VecWide

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp)
open Ir.Soft (El)

def half (p : Bool) (s : Shape) (x : BitVec s.wide.bits) : BitVec s.bits := if p then (x >>> s.bits).setWidth _ else x.setWidth _

def everyOther (p : Bool) (s : Shape) : List Nat := (List.range s.count).map fun i => 2 * i + if p then 1 else 0

def octets (s : Shape) (L : List Nat) : List Nat := (List.range 16).map fun j => L.getD (j / s.bytes) 0 * s.bytes + j % s.bytes

theorem at_pack {s : Shape} (hs : s ≠ .b64) (p : Bool) (lo hi : BitVec 128) {i : Nat} (hi' : i < s.count) :
    at_ s (Vec.shuffled (octets s (everyOther p s)) lo hi) i =
      half p s (if i < s.wide.count then at_ s.wide lo i else at_ s.wide hi (i - s.wide.count)) := by
  have hg : groups s (octets s (everyOther p s)) (everyOther p s) = true := by cases p <;> cases s <;> decide
  have hc := wide_count hs
  have hl : (everyOther p s).getD i 0 = 2 * i + if p then 1 else 0 := getD_range hi' _ _
  rw [at_shuffled hg _ _ hi', hl]
  by_cases h : i < s.wide.count
  · rw [ite_eq_left h, ite_eq_left (by split <;> omega)]
    cases p
    · exact at_even hs lo i
    · exact at_odd hs lo i
  · rw [ite_eq_right h, ite_eq_right (by split <;> omega)]
    cases p
    · rw [show 2 * i + (if false = true then 1 else 0) - s.count = 2 * (i - s.wide.count) by simp only [Bool.false_eq_true, ite_false]; omega]
      exact at_even hs hi _
    · rw [show 2 * i + (if true = true then 1 else 0) - s.count = 2 * (i - s.wide.count) + 1 by simp only [ite_true]; omega]
      exact at_odd hs hi _

theorem at_extmul (s : Shape) (h g : Bool) (ρ : Nat → BitVec 128) (a b : Term) {j : Nat} (hj : j < s.wide.count) :
    at_ s.wide ((Term.op2 (.extmul s h g) a b).eval ρ) j =
      Vec.ext g _ (at_ s (a.eval ρ) (j + if h then s.wide.count else 0)) * Vec.ext g _ (at_ s (b.eval ρ) (j + if h then s.wide.count else 0)) :=
  at_of s.wide _ hj

theorem at_extend (s : Shape) (h g : Bool) (ρ : Nat → BitVec 128) (a : Term) {j : Nat} (hj : j < s.wide.count) :
    at_ s.wide ((Term.op1 (.extend s h g) a).eval ρ) j = Vec.ext g _ (at_ s (a.eval ρ) (j + if h then s.wide.count else 0)) :=
  at_of s.wide _ hj

theorem at_pairs (s : Shape) (g : Bool) (ρ : Nat → BitVec 128) (a : Term) {j : Nat} (hj : j < s.wide.count) :
    at_ s.wide ((Term.op1 (.pairs s g) a).eval ρ) j =
      Vec.ext g _ (at_ s (a.eval ρ) (2 * j)) + Vec.ext g _ (at_ s (a.eval ρ) (2 * j + 1)) :=
  at_of s.wide _ hj

theorem at_dot (ρ : Nat → BitVec 128) (a b : Term) {j : Nat} (hj : j < 4) :
    at_ .b32 ((Term.op2 .dot a b).eval ρ) j =
      Vec.ext true Shape.b32.bits (at_ .b16 (a.eval ρ) (2 * j)) * Vec.ext true Shape.b32.bits (at_ .b16 (b.eval ρ) (2 * j)) +
        Vec.ext true Shape.b32.bits (at_ .b16 (a.eval ρ) (2 * j + 1)) * Vec.ext true Shape.b32.bits (at_ .b16 (b.eval ρ) (2 * j + 1)) :=
  at_of .b32 _ hj

theorem bits_le (s : Shape) : s.bits ≤ s.wide.bits := by cases s <;> decide

theorem mul_ofInt (s : Shape) (g : Bool) (x y : BitVec s.bits) :
    Vec.ext g s.wide.bits x * Vec.ext g s.wide.bits y = BitVec.ofInt _ (num g x * num g y) := by
  rw [ext_ofInt g _ x (.inr (bits_le s)), ext_ofInt g _ y (.inr (bits_le s)), BitVec.ofInt_mul]

theorem half_low (s : Shape) (z : Int) : half false s (BitVec.ofInt _ z) = BitVec.ofInt _ z := by
  simp only [half, Bool.false_eq_true, ite_false]
  exact low_ofInt (bits_le s) z

theorem half_high {s : Shape} (hs : s ≠ .b64) (z : Int) : half true s (BitVec.ofInt _ z) = BitVec.ofInt _ (z / 2 ^ s.bits) := by
  simp only [half, ite_true]
  cases s <;> first | exact absurd rfl hs | exact high_ofInt z

def products (s : Shape) (p g : Bool) (a b : Term) : Term :=
  .shuffle (octets s (everyOther p s)) (.op2 (.extmul s false g) a b) (.op2 (.extmul s true g) a b)

theorem at_products {s : Shape} (hs : s ≠ .b64) (p g : Bool) (ρ : Nat → BitVec 128) (a b : Term) {i : Nat} (hi : i < s.count) :
    at_ s ((products s p g a b).eval ρ) i = half p s (BitVec.ofInt _ (num g (at_ s (a.eval ρ) i) * num g (at_ s (b.eval ρ) i))) := by
  have hc := wide_count hs
  show at_ s (Vec.shuffled _ _ _) i = _
  rw [at_pack hs p _ _ hi]
  congr 1
  split
  · rename_i h
    rw [at_extmul s false g ρ a b h, mul_ofInt]
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
  · rename_i h
    rw [at_extmul s true g ρ a b (by omega), mul_ofInt]
    simp only [ite_true, Nat.sub_add_cancel (Nat.le_of_not_lt h)]

section

variable {T : Ir.Types} {kr k : Ir.Key} {g : Bool} {s : Shape}

theorem mulWrap8_sound (hk : Ir.Soft.shape T k = ⟨laneTy g .b8, 16⟩) (a b : BitVec 128) :
    Ir.Soft.lane T .vecMulWrap [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((products .b8 false false (.arg 0) (.arg 1)).eval (two a b))) := by
  refine int2 (s := .b8) rfl hk hk fun i hi => ?_
  rw [laneTy, total_mul (Shape.pos .b8), at_products (by decide) false false _ _ _ hi, half_low, BitVec.ofInt_mul, ofInt_num, ofInt_num]
  rfl

theorem mulHi_sound (hs : s ≠ .b64) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a b : BitVec 128) :
    Ir.Soft.lane T .vecMulHi [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((products s true g (.arg 0) (.arg 1)).eval (two a b))) := by
  refine int2 rfl hk hk fun i hi => ?_
  rw [at_products hs true g _ _ _ hi, half_high hs]
  show (tyOf g s.bits).rep _ = _
  rw [wrap_num s.pos, wrap_num s.pos, rep_eq]
  rfl

end

theorem half_cells {s : Shape} (hs : s ≠ .b64) (n : Nat) (hn : n = s.wide.count) : s.count = n + n := by rw [hn]; exact wide_count hs

section

variable {T : Ir.Types} {kr k : Ir.Key} {g h : Bool} {s : Shape}

theorem conv_ext (g h : Bool) (s : Shape) (x : BitVec s.bits) :
    conv .vecWidenLo (laneTy g s) (laneTy h s.wide) x.toNat = (Vec.ext g s.wide.bits x).toNat := by
  show (tyOf h s.wide.bits).rep ((tyOf g s.bits).wrap x.toNat) = _
  rw [wrap_num s.pos, rep_eq, ext_ofInt g _ x (.inr (bits_le s))]

theorem widenLo_sound (hs : s ≠ .b64) (hr : Ir.Soft.shape T kr = ⟨laneTy h s.wide, s.wide.count⟩)
    (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a : BitVec 128) :
    Ir.Soft.lane T .vecWidenLo [kr, k] [.bits (bytesOf a)] =
      .ok (bytesOf ((Term.op1 (.extend s false g) (.arg 0)).eval (two a a))) := by
  have hc := wide_count hs
  rw [lane_widenLo hr (by rw [hk, ← hc]), laneTy_bytes, laneTy_bytes]
  refine congrArg _ (row_of s.wide fun i hi => ?_)
  rw [cell_of s a (by omega), conv_ext, at_extend s false g _ _ hi]
  rfl

theorem widenHi_sound (hs : s ≠ .b64) (hr : Ir.Soft.shape T kr = ⟨laneTy h s.wide, s.wide.count⟩)
    (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a : BitVec 128) :
    Ir.Soft.lane T .vecWidenHi [kr, k] [.bits (bytesOf a)] =
      .ok (bytesOf ((Term.op1 (.extend s true g) (.arg 0)).eval (two a a))) := by
  have hc := wide_count hs
  rw [lane_widenHi hr (by rw [hk, ← hc]), laneTy_bytes, laneTy_bytes]
  refine congrArg _ (row_of s.wide fun i hi => ?_)
  rw [cell_of s a (by omega), Nat.add_comm]
  rw [at_extend s true g _ _ hi]
  exact conv_ext g h s _

theorem put_wide (h : Bool) (s : Shape) (z : Int) : put (laneTy h s) z = (BitVec.ofInt s.bits z).toNat := rep_eq h z

theorem wide_num (g : Bool) (s : Shape) (x : BitVec s.bits) : wide (laneTy g s) x.toNat = num g x := wrap_num s.pos g x

theorem mulWideLo_sound (hs : s ≠ .b64) (hr : Ir.Soft.shape T kr = ⟨laneTy h s.wide, s.wide.count⟩)
    (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a b : BitVec 128) :
    Ir.Soft.lane T .vecMulWideLo [kr, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((Term.op2 (.extmul s false g) (.arg 0) (.arg 1)).eval (two a b))) := by
  have hc := wide_count hs
  rw [lane_mulWideLo hr (by rw [hk, ← hc]), laneTy_bytes, laneTy_bytes]
  refine congrArg _ (row_of s.wide fun i hi => ?_)
  rw [cell_of s a (by omega), cell_of s b (by omega), wide_num, wide_num, put_wide h, at_extmul s false g _ _ _ hi, mul_ofInt]
  rfl

theorem mulWideHi_sound (hs : s ≠ .b64) (hr : Ir.Soft.shape T kr = ⟨laneTy h s.wide, s.wide.count⟩)
    (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a b : BitVec 128) :
    Ir.Soft.lane T .vecMulWideHi [kr, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((Term.op2 (.extmul s true g) (.arg 0) (.arg 1)).eval (two a b))) := by
  have hc := wide_count hs
  rw [lane_mulWideHi hr (by rw [hk, ← hc]), laneTy_bytes, laneTy_bytes]
  refine congrArg _ (row_of s.wide fun i hi => ?_)
  rw [cell_of s a (by omega), cell_of s b (by omega), wide_num, wide_num, put_wide h, at_extmul s true g _ _ _ hi, mul_ofInt,
    Nat.add_comm]
  rfl

theorem addPairs_sound (hs : s ≠ .b64) (hr : Ir.Soft.shape T kr = ⟨laneTy h s.wide, s.wide.count⟩)
    (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a : BitVec 128) :
    Ir.Soft.lane T .vecAddPairs [kr, k] [.bits (bytesOf a)] =
      .ok (bytesOf ((Term.op1 (.pairs s g) (.arg 0)).eval (two a a))) := by
  have hc := wide_count hs
  rw [lane_addPairs hr (by rw [hk, ← hc]), laneTy_bytes, laneTy_bytes]
  refine congrArg _ (row_of s.wide fun i hi => ?_)
  rw [cell_of s a (by omega), cell_of s a (by omega), wide_num, wide_num, put_wide h, BitVec.ofInt_add,
    ← ext_ofInt g _ _ (.inr (bits_le s)), ← ext_ofInt g _ _ (.inr (bits_le s)), at_pairs s g _ _ hi]
  rfl

theorem dot_sound (hr : Ir.Soft.shape T kr = ⟨laneTy h .b32, 4⟩) (hk : Ir.Soft.shape T k = ⟨laneTy true .b16, 8⟩) (a b : BitVec 128) :
    Ir.Soft.lane T .vecDotPairsWrap [kr, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((Term.op2 .dot (.arg 0) (.arg 1)).eval (two a b))) := by
  rw [lane_dot (n := 4) hr hk, laneTy_bytes, laneTy_bytes]
  refine congrArg _ (row_of .b32 fun i hi => ?_)
  have hi4 : i < 4 := hi
  rw [cell_of .b16 a (show 2 * i < 8 by omega), cell_of .b16 b (show 2 * i < 8 by omega), cell_of .b16 a (show 2 * i + 1 < 8 by omega),
    cell_of .b16 b (show 2 * i + 1 < 8 by omega), wide_num, wide_num, wide_num, wide_num, put_wide h, BitVec.ofInt_add, BitVec.ofInt_mul,
    BitVec.ofInt_mul, at_dot _ _ _ hi4]
  rfl

end

end Wasm.VecIr
