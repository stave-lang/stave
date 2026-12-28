import Wasm.VecSat

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {w : Nat}

theorem mask_all (p : Bool) (x : BitVec w) : (x ||| Vec.mask w p) = if p then BitVec.allOnes w else x := by
  cases p <;> simp [Vec.mask]

theorem mask_keep (p : Bool) (x : BitVec w) : (x &&& Vec.mask w p) = if p then x else 0 := by
  cases p <;> simp [Vec.mask]

theorem addU_sat (a b : BitVec w) :
    (if (a + b).ult a then BitVec.allOnes w else a + b) = BitVec.ofInt w ((tyOf false w).clamp (num false a + num false b)) := by
  have ha := a.isLt
  have hb := b.isLt
  have hn : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by norm_cast
  have hs : (a + b).toNat = if a.toNat + b.toNat < 2 ^ w then a.toNat + b.toNat else a.toNat + b.toNat - 2 ^ w := by
    rw [BitVec.toNat_add]
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have hc : (tyOf false w).clamp (num false a + num false b) = (min (a.toNat + b.toNat) (2 ^ w - 1) : Nat) := by
    simp only [Ir.IT.clamp, Ir.IT.lo, Ir.IT.hi, tyOf, num, Bool.false_eq_true, ite_false]
    omega
  rw [hc, ofInt_nat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.ult_eq_decide]
  by_cases h : a.toNat + b.toNat < 2 ^ w
  · rw [ite_eq_right (by rw [decide_eq_true_eq, hs, ite_eq_left h]; omega), hs, ite_eq_left h]; omega
  · rw [ite_eq_left (by rw [decide_eq_true_eq, hs, ite_eq_right h]; omega), BitVec.toNat_allOnes]; omega

theorem subU_sat (a b : BitVec w) :
    (if b.ule a then a - b else 0) = BitVec.ofInt w ((tyOf false w).clamp (num false a - num false b)) := by
  have ha := a.isLt
  have hb := b.isLt
  have hn : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by norm_cast
  have hc : (tyOf false w).clamp (num false a - num false b) = (a.toNat - b.toNat : Nat) := by
    simp only [Ir.IT.clamp, Ir.IT.lo, Ir.IT.hi, tyOf, num, Bool.false_eq_true, ite_false]
    omega
  rw [hc, ofInt_nat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.ule_eq_decide]
  by_cases h : b.toNat ≤ a.toNat
  · rw [ite_eq_left (by rw [decide_eq_true_eq]; exact h), BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]
  · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact h)]
    simp only [BitVec.toNat_zero, BitVec.ofNat_eq_ofNat]
    omega

theorem sign_fill (hw : 0 < w) (x : BitVec w) : x.sshiftRight (w - 1) = Vec.mask w x.msb := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  cases hm : x.msb
  · simp only [Vec.mask, Bool.false_eq_true, ite_false, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero]
    split
    · rename_i h
      have h0 : i = 0 := by omega
      subst h0
      rw [Nat.add_zero, ← BitVec.msb_eq_getLsbD_last, hm]
      simp
    · simp
  · simp only [Vec.mask, ite_true]
    rw [BitVec.getLsbD_allOnes, decide_eq_true hi]
    split
    · rename_i h
      have h0 : i = 0 := by omega
      subst h0
      rw [Nat.add_zero, ← BitVec.msb_eq_getLsbD_last, hm]
      simp; omega
    · simp [show ¬ w ≤ i by omega]

theorem msb_neg (x : BitVec w) : x.msb = decide (x.toInt < 0) := BitVec.msb_eq_toInt

def limit (w : Nat) (neg : Bool) : BitVec w := if neg then BitVec.ofInt w (tyOf true w).lo else BitVec.ofInt w (tyOf true w).hi

theorem limit_of (hw : 0 < w) (p : Bool) : Vec.mask w p ^^^ BitVec.ofInt w (tyOf true w).hi = limit w p := by
  cases p
  · simp [Vec.mask, limit]
  · simp only [Vec.mask, limit, ite_true]
    rw [BitVec.allOnes_xor]
    have h := twice hw
    have hp := half_pos w
    apply BitVec.eq_of_toInt_eq
    have h1 : (BitVec.ofInt w (tyOf true w).hi).toInt = (tyOf true w).hi := num_ofInt hw true (by
      simp only [Ir.IT.lo, Ir.IT.hi, tyOf, ite_true]; omega) (Int.le_refl _)
    have h2 : (BitVec.ofInt w (tyOf true w).lo).toInt = (tyOf true w).lo := num_ofInt hw true (Int.le_refl _) (by
      simp only [Ir.IT.lo, Ir.IT.hi, tyOf, ite_true]; omega)
    have h3 : ~~~(BitVec.ofInt w (tyOf true w).hi) = BitVec.ofInt w (tyOf true w).lo := by
      rw [BitVec.not_eq_neg_add, ← BitVec.ofInt_neg]
      have h4 : (1#w) = BitVec.ofInt w 1 := by rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, ofInt_nat]
      rw [h4, ← ofInt_sub]
      congr 1
      simp only [Ir.IT.lo, Ir.IT.hi, tyOf, ite_true]; omega
    rw [h3]

theorem wrap_int (hw : 0 < w) (z : Int) (h1 : -(2 ^ w) ≤ z) (h2 : z < 2 ^ w) :
    (BitVec.ofInt w z).toInt = if z < -(2 ^ (w - 1)) then z + 2 ^ w else if 2 ^ (w - 1) ≤ z then z - 2 ^ w else z := by
  have h := twice hw
  have hp := half_pos w
  have hn : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by norm_cast
  have key : ∀ y : Int, -(2 ^ (w - 1)) ≤ y → y < 2 ^ (w - 1) → (BitVec.ofInt w y).toInt = y := fun y h3 h4 =>
    num_ofInt hw true (by simp only [Ir.IT.lo, tyOf, ite_true]; exact h3) (by simp only [Ir.IT.hi, tyOf, ite_true]; omega)
  split
  · rw [← key (z + 2 ^ w) (by omega) (by omega)]
    congr 1
    apply ofInt_mod
    rw [hn, Int.add_emod_right]
  · split
    · rw [← key (z - 2 ^ w) (by omega) (by omega)]
      congr 1
      apply ofInt_mod
      rw [hn, Int.sub_emod_right]
    · exact key z (by omega) (by omega)

theorem addS_sat (hw : 0 < w) (a b : BitVec w) :
    (if ((a ^^^ (a + b)) &&& (b ^^^ (a + b))).msb then limit w a.msb else a + b) =
      BitVec.ofInt w ((tyOf true w).clamp (num true a + num true b)) := by
  have ha := num_range hw true a
  have hb := num_range hw true b
  have h := twice hw
  have hp := half_pos w
  have hr : a + b = BitVec.ofInt w (num true a + num true b) := by rw [BitVec.ofInt_add, ofInt_num, ofInt_num]
  simp only [Ir.IT.lo, Ir.IT.hi, tyOf, ite_true] at ha hb
  have hi := wrap_int hw (num true a + num true b) (by omega) (by omega)
  rw [← hr] at hi
  have hc : ((a ^^^ (a + b)) &&& (b ^^^ (a + b))).msb = decide (num true a + num true b < -(2 ^ (w - 1)) ∨ 2 ^ (w - 1) ≤ num true a + num true b) := by
    rw [BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
    simp only [msb_neg]
    rw [hi]
    simp only [num, ite_true] at *
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
    split <;> (try split) <;> omega
  rw [hc, msb_neg, hr]
  simp only [num, ite_true] at *
  generalize a.toInt = x at *
  generalize b.toInt = y at *
  simp only [decide_eq_true_eq, limit, Ir.IT.clamp, Ir.IT.lo, Ir.IT.hi, tyOf, ite_true]
  split
  · split <;> (congr 1; omega)
  · congr 1; omega

theorem subS_sat (hw : 0 < w) (a b : BitVec w) :
    (if ((a ^^^ b) &&& (a ^^^ (a - b))).msb then limit w a.msb else a - b) =
      BitVec.ofInt w ((tyOf true w).clamp (num true a - num true b)) := by
  have ha := num_range hw true a
  have hb := num_range hw true b
  have h := twice hw
  have hp := half_pos w
  have hr : a - b = BitVec.ofInt w (num true a - num true b) := by rw [ofInt_sub, ofInt_num, ofInt_num]
  simp only [Ir.IT.lo, Ir.IT.hi, tyOf, ite_true] at ha hb
  have hi := wrap_int hw (num true a - num true b) (by omega) (by omega)
  rw [← hr] at hi
  have hc : ((a ^^^ b) &&& (a ^^^ (a - b))).msb = decide (num true a - num true b < -(2 ^ (w - 1)) ∨ 2 ^ (w - 1) ≤ num true a - num true b) := by
    rw [BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
    simp only [msb_neg]
    rw [hi]
    simp only [num, ite_true] at *
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
    split <;> (try split) <;> omega
  rw [hc, msb_neg, hr]
  simp only [num, ite_true] at *
  generalize a.toInt = x at *
  generalize b.toInt = y at *
  simp only [decide_eq_true_eq, limit, Ir.IT.clamp, Ir.IT.lo, Ir.IT.hi, tyOf, ite_true]
  split
  · split <;> (congr 1; omega)
  · congr 1; omega

end

def carried (g add : Bool) (s : Shape) (a b : Term) : Term :=
  let rv := Term.op2 (.bin s (if add then .add else .sub)) a b
  if g then
    .select (.op2 .xor (.shift s .shrS a (s.bits - 1)) (.const (splat s (BitVec.ofInt _ (tyOf true s.bits).hi)))) rv
      (.shift s .shrS (if add then .op2 .and (.op2 .xor a rv) (.op2 .xor b rv) else .op2 .and (.op2 .xor a b) (.op2 .xor a rv)) (s.bits - 1))
  else if add then .op2 .or rv (relTerm false s .ltU rv a) else .op2 .and rv (relTerm false s .geU a b)

theorem at_xorT (s : Shape) (ρ : Nat → BitVec 128) (a b : Term) (i : Nat) :
    at_ s ((Term.op2 .xor a b).eval ρ) i = at_ s (a.eval ρ) i ^^^ at_ s (b.eval ρ) i := at_xor s _ _ i
theorem at_andT (s : Shape) (ρ : Nat → BitVec 128) (a b : Term) (i : Nat) :
    at_ s ((Term.op2 .and a b).eval ρ) i = at_ s (a.eval ρ) i &&& at_ s (b.eval ρ) i := at_and s _ _ i
theorem at_orT (s : Shape) (ρ : Nat → BitVec 128) (a b : Term) (i : Nat) :
    at_ s ((Term.op2 .or a b).eval ρ) i = at_ s (a.eval ρ) i ||| at_ s (b.eval ρ) i := at_or s _ _ i
theorem at_constT (s : Shape) (ρ : Nat → BitVec 128) (x : BitVec s.bits) {i : Nat} (hi : i < s.count) :
    at_ s ((Term.const (splat s x)).eval ρ) i = x := at_splat s x hi

theorem at_fill (s : Shape) (ρ : Nat → BitVec 128) (a : Term) {i : Nat} (hi : i < s.count) :
    at_ s ((Term.shift s .shrS a (s.bits - 1)).eval ρ) i = Vec.mask _ (at_ s (a.eval ρ) i).msb := by
  rw [at_shift s _ _ _ _ hi]
  simp only [VecShift.eval]
  rw [Nat.mod_eq_of_lt (by have := s.pos; omega), sign_fill s.pos]

theorem carried_at (g add : Bool) (s : Shape) (ρ : Nat → BitVec 128) (a b : Term) {i : Nat} (hi : i < s.count) :
    at_ s ((carried g add s a b).eval ρ) i =
      BitVec.ofInt _ ((tyOf g s.bits).clamp (if add then num g (at_ s (a.eval ρ) i) + num g (at_ s (b.eval ρ) i)
        else num g (at_ s (a.eval ρ) i) - num g (at_ s (b.eval ρ) i))) := by
  cases g <;> cases add <;> simp only [carried, Bool.false_eq_true, ite_false, ite_true]
  · rw [at_andT, relTerm_at false s (o := .ge) (r := .geU) rfl ρ _ _ hi, at_bin s _ _ _ _ hi, mask_keep]
    exact subU_sat _ _
  · rw [at_orT, relTerm_at false s (o := .lt) (r := .ltU) rfl ρ _ _ hi, at_bin s _ _ _ _ hi, mask_all]
    exact addU_sat _ _
  · rw [at_pick s ρ _ _ _ hi (at_fill s ρ _ hi), at_xorT, at_constT s _ _ hi, at_fill s ρ _ hi, limit_of s.pos, at_andT, at_xorT, at_xorT,
      at_bin s _ _ _ _ hi]
    exact subS_sat s.pos _ _
  · rw [at_pick s ρ _ _ _ hi (at_fill s ρ _ hi), at_xorT, at_constT s _ _ hi, at_fill s ρ _ hi, limit_of s.pos, at_andT, at_xorT, at_xorT,
      at_bin s _ _ _ _ hi]
    exact addS_sat s.pos _ _

def clamp64 (g : Bool) (p : Term) : Term :=
  if g then minMax true .b64 true (minMax true .b64 false p (.const (splat .b64 (BitVec.ofInt _ (tyOf true 32).lo))))
    (.const (splat .b64 (BitVec.ofInt _ (tyOf true 32).hi)))
  else minMax false .b64 true p (.const (splat .b64 (BitVec.ofInt _ (tyOf false 32).hi)))

theorem clamp64_at (g : Bool) (ρ : Nat → BitVec 128) (p : Term) {i : Nat} (hi : i < 2) :
    at_ .b64 ((clamp64 g p).eval ρ) i = BitVec.ofInt _ ((tyOf g 32).clamp (num g (at_ .b64 (p.eval ρ) i))) := by
  have hi2 : i < Shape.b64.count := hi
  have hr := num_range (Shape.pos .b64) g (at_ .b64 (p.eval ρ) i)
  cases g
  · simp only [clamp64, Bool.false_eq_true, ite_false]
    rw [minMax_at false .b64 true ρ _ _ hi2, at_constT .b64 _ _ hi2]
    simp only [ite_true]
    rw [min_ofInt (Shape.pos .b64) false, num_ofInt (Shape.pos .b64) false (by decide) (by decide)]
    congr 1
    have h0 : (0 : Int) ≤ num false (at_ .b64 (p.eval ρ) i) := Int.natCast_nonneg _
    have h1 : (tyOf false 32).lo = 0 := by decide
    have h2 : (tyOf false 32).hi = 4294967295 := by decide
    simp only [Ir.IT.clamp, h1, h2]; omega
  · simp only [clamp64, ite_true]
    rw [minMax_at true .b64 true ρ _ _ hi2, minMax_at true .b64 false ρ _ _ hi2, at_constT .b64 _ _ hi2, at_constT .b64 _ _ hi2]
    simp only [ite_true, ite_false, Bool.false_eq_true]
    have h1 : (tyOf true 32).lo = -2147483648 := by decide
    have h2 : (tyOf true 32).hi = 2147483647 := by decide
    have h3 : (tyOf true Shape.b64.bits).lo = -9223372036854775808 := by decide
    have h4 : (tyOf true Shape.b64.bits).hi = 9223372036854775807 := by decide
    have m1 := min_ofInt (Shape.pos .b64) true
    have m2 := max_ofInt (Shape.pos .b64) true
    simp only [ite_true] at m1 m2
    rw [h3, h4] at hr
    rw [m1, m2, num_ofInt (Shape.pos .b64) true (z := (tyOf true 32).lo) (by decide) (by decide),
      num_ofInt (Shape.pos .b64) true (z := (tyOf true 32).hi) (by decide) (by decide),
      num_ofInt (Shape.pos .b64) true (by rw [h1, h3]; omega) (by rw [h1, h4]; omega)]
    congr 1
    simp only [Ir.IT.clamp, h1, h2]; omega

section

variable {T : Ir.Types} {k : Ir.Key} {g : Bool} {s : Shape}

theorem carried_sound (add : Bool) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a b : BitVec 128) :
    Ir.Soft.lane T (if add then .vecAddSat else .vecSubSat) [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((carried g add s (.arg 0) (.arg 1)).eval (two a b))) := by
  refine int2 (f := Ir.Soft.total (laneTy g s) (if add then .addSat else .subSat)) (by cases add <;> rfl) hk hk fun i hi => ?_
  rw [carried_at g add s _ _ _ hi, laneTy, total_of s.pos g _ (by cases add <;> decide) (by cases add <;> decide)]
  cases add <;> rfl

theorem mulSat32_sound (hk : Ir.Soft.shape T k = ⟨laneTy g .b32, 4⟩) (a b : BitVec 128) :
    Ir.Soft.lane T .vecMulSat [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((Term.shuffle (octets .b32 (everyOther false .b32)) (clamp64 g (.op2 (.extmul .b32 false g) (.arg 0) (.arg 1)))
        (clamp64 g (.op2 (.extmul .b32 true g) (.arg 0) (.arg 1)))).eval (two a b))) := by
  refine int2 (s := .b32) rfl hk hk fun i hi => ?_
  have hi4 : i < 4 := hi
  rw [laneTy, total_mulSat (Shape.pos .b32)]
  congr 1
  show _ = at_ .b32 (Vec.shuffled _ _ _) i
  rw [at_pack (by decide) false _ _ hi]
  have key : ∀ (h : Bool) (j : Nat), j < 2 → half false .b32 (at_ .b64 ((clamp64 g (.op2 (.extmul .b32 h g) (.arg 0) (.arg 1))).eval (two a b)) j) =
      BitVec.ofInt _ ((tyOf g 32).clamp (num g (at_ .b32 a (j + if h then 2 else 0)) * num g (at_ .b32 b (j + if h then 2 else 0)))) := by
    intro h j hj
    rw [clamp64_at g _ _ hj]
    refine (half_low .b32 _).trans ?_
    congr 2
    refine (congrArg (num g) ((at_extmul .b32 h g (two a b) (.arg 0) (.arg 1) hj).trans (mul_ofInt .b32 g _ _))).trans ?_
    exact num_mul .b32 (by decide) g _ _
  by_cases h : i < Shape.b32.wide.count
  · rw [ite_eq_left h]
    exact (key false i h).symm
  · rw [ite_eq_right h]
    have h2 : ¬ i < 2 := h
    have hj : i - 2 < 2 := by omega
    have e := key true (i - 2) hj
    simp only [ite_true, show i - 2 + 2 = i by omega] at e
    exact e.symm

end

end Wasm.VecIr
