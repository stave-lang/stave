import Wasm.VecShift

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

theorem testBit_ofBits (bs : List Bool) (i : Nat) : (Ir.ofBits bs).testBit i = bs.getD i false := by
  induction bs generalizing i with
  | nil => simp [Ir.ofBits]
  | cons b bs ih =>
    show ((if b then 1 else 0) + 2 * Ir.ofBits bs).testBit i = _
    cases i with
    | zero => cases b <;> simp [Nat.testBit_zero]
    | succ k =>
      have h : ((if b then 1 else 0) + 2 * Ir.ofBits bs) / 2 = Ir.ofBits bs := by
        cases b
        · simp only [Bool.false_eq_true, ite_false]; omega
        · simp only [ite_true]; omega
      rw [Nat.testBit_succ, h, ih k]; rfl

theorem bits_len (n x : Nat) : (Ir.bitsOf n x).length = n := by simp [Ir.bitsOf]

theorem bits_get (n x i : Nat) : (Ir.bitsOf n x).getD i false = (decide (i < n) && x.testBit i) := by
  unfold Ir.bitsOf
  by_cases hi : i < n <;> simp [List.getD_eq_getElem?_getD, hi]

theorem getD_app {α : Type} (l r : List α) (i : Nat) (d : α) :
    (l ++ r).getD i d = if i < l.length then l.getD i d else r.getD (i - l.length) d := by
  by_cases h : i < l.length
  · rw [ite_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]
  · rw [ite_eq_right h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]

section

variable {w : Nat}

theorem map_bits (g : Bool) (f : List Bool → List Bool) (a : BitVec w) (i : Nat) (hi : i < w) :
    (BitVec.ofInt w ((tyOf g w).map f (num g a))).getLsbD i = (f (Ir.bitsOf w a.toNat)).getD i false := by
  unfold Ir.IT.map
  rw [ofInt_wrap, rep_num]
  show (BitVec.ofInt w ((Ir.ofBits (f (Ir.bitsOf w a.toNat)) : Nat) : Int)).getLsbD i = _
  rw [ofInt_nat, BitVec.getLsbD_ofNat, testBit_ofBits, decide_eq_true hi, Bool.true_and]

theorem turn_bits (a : BitVec w) {m i : Nat} (hm : m ≤ w) (hi : i < w) :
    ((Ir.bitsOf w a.toNat).drop m ++ (Ir.bitsOf w a.toNat).take m).getD i false =
      if i < w - m then a.getLsbD (m + i) else a.getLsbD (i - (w - m)) := by
  rw [getD_app, List.length_drop, bits_len]
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, bits_get, decide_eq_true (by omega), Bool.true_and]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD, bits_get, decide_eq_true (by omega),
      Bool.true_and]
    rfl

theorem total_rot (hw : 0 < w) (g left : Bool) (a b : BitVec w) {k : Nat} (hk : k = (num g b % (w : Int)).toNat) :
    Ir.Soft.total (.int (tyOf g w)) (if left then .rotl else .rotr) a.toNat b.toNat =
      (if left then a <<< k ||| a >>> (w - k) else a >>> k ||| a <<< (w - k)).toNat := by
  have hl : k < w := by
    have h1 := Int.emod_nonneg (num g b) (show (w : Int) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (num g b) (show (0 : Int) < w by omega)
    omega
  have hm : (tyOf g w).masked (num g b) = k := hk.symm
  rw [total_of hw g _ (by cases left <;> decide) (by cases left <;> decide)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases left
  · simp only [Bool.false_eq_true, ite_false, Ir.Total.int]
    rw [map_bits g _ a i hi, hm, turn_bits a (by omega) hi]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    split
    · rename_i h; simp [h]
    · rename_i h
      rw [BitVec.getLsbD_of_ge a (k + i) (by omega)]
      simp [h]
  · simp only [ite_true, Ir.Total.int]
    rw [map_bits g _ a i hi, hm, show (tyOf g w).bits = w from rfl, turn_bits a (by omega) hi, show w - (w - k) = k by omega]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    split
    · rename_i h; simp [h]
    · rename_i h
      rw [BitVec.getLsbD_of_ge a (w - k + i) (by omega)]
      simp [h]

def pop (n x : Nat) : Nat := ((Ir.bitsOf n x).filter id).length

theorem pop_le (n x : Nat) : pop n x ≤ n := by
  unfold pop
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [bits_len]; exact Nat.le_refl _)

theorem pop_congr {n x y : Nat} (h : ∀ i, i < n → x.testBit i = y.testBit i) : pop n x = pop n y := by
  unfold pop Ir.bitsOf
  rw [map_range_congr h]

theorem pop_add (n k x : Nat) : pop (n + k) x = pop n x + pop k (x >>> n) := by
  unfold pop Ir.bitsOf
  rw [List.range_add, List.map_append, List.filter_append, List.length_append, List.map_map]
  congr 3
  apply List.map_congr_left
  intro i _
  simp [Nat.testBit_shiftRight]

end

theorem pop_split {m n k : Nat} (h : m = n + k) (x : Nat) : pop m x = pop n x + pop k (x >>> n) := by subst h; exact pop_add _ _ _

theorem pop_halves {s : Shape} (hs : s ≠ .b64) (v : BitVec 128) (i : Nat) :
    pop s.wide.bits (at_ s.wide v i).toNat = pop s.bits (at_ s v (2 * i)).toNat + pop s.bits (at_ s v (2 * i + 1)).toNat := by
  rw [pop_split (wide_bits hs), at_even hs, at_odd hs]
  congr 1
  · apply pop_congr
    intro j hj
    rw [BitVec.toNat_setWidth, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  · apply pop_congr
    intro j hj
    rw [BitVec.toNat_setWidth, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, BitVec.toNat_ushiftRight]

def Counts (s : Shape) (x v : BitVec 128) : Prop := ∀ i, i < s.count → at_ s x i = BitVec.ofNat _ (pop s.bits (at_ s v i).toNat)

theorem pop_fits (s : Shape) (x : Nat) : pop s.bits x < 2 ^ s.bits := Nat.lt_of_le_of_lt (pop_le _ _) Nat.lt_two_pow_self

theorem Counts.up {s : Shape} (hs : s ≠ .b64) {ρ : Nat → BitVec 128} {t : Term} {v : BitVec 128} (h : Counts s (t.eval ρ) v) :
    Counts s.wide ((Term.op1 (.pairs s false) t).eval ρ) v := by
  intro i hi
  have hc := wide_count hs
  rw [at_pairs s false ρ t hi, h _ (by omega), h _ (by omega), pop_halves hs]
  apply BitVec.eq_of_toNat_eq
  have h1 := pop_fits s (at_ s v (2 * i)).toNat
  have h2 := pop_fits s (at_ s v (2 * i + 1)).toNat
  have h3 : 2 ^ s.bits ≤ 2 ^ s.wide.bits := Nat.pow_le_pow_right (by decide) (bits_le s)
  simp only [Vec.ext, Bool.false_eq_true, ite_false, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h3), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h2 h3)]

theorem fold_word (x : BitVec 64) {p q : Nat} (hp : p ≤ 32) (hq : q ≤ 32) (h1 : x.setWidth 32 = BitVec.ofNat 32 p)
    (h2 : (x >>> 32).setWidth 32 = BitVec.ofNat 32 q) : ((x >>> 32) + x) &&& 0x7f#64 = BitVec.ofNat 64 (p + q) := by
  have e1 := congrArg BitVec.toNat h1
  have e2 := congrArg BitVec.toNat h2
  have hx := x.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at e1 e2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x7f#64).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  generalize x.toNat = n at *
  rw [Nat.mod_eq_of_lt (show p < 2 ^ 32 by omega)] at e1
  rw [Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)] at e2
  have e3 : n = 2 ^ 32 * q + p := by omega
  rw [e2, e3, Nat.mod_eq_of_lt (show q + (2 ^ 32 * q + p) < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show p + q < 2 ^ 64 by omega)]
  omega

def low7 : BitVec Shape.b64.bits := 0x7f#64

def popTerm (s : Shape) (a : Term) : Term :=
  let t8 := Term.op1 (.un .b8 .popcnt) a
  let t16 := Term.op1 (.pairs .b8 false) t8
  let t32 := Term.op1 (.pairs .b16 false) t16
  match s with
  | .b8 => t8 | .b16 => t16 | .b32 => t32
  | .b64 => .op2 .and (.op2 (.bin .b64 .add) (.shift .b64 .shrU t32 32) t32) (.const (splat .b64 low7))

theorem popTerm_at (s : Shape) (ρ : Nat → BitVec 128) (a : Term) : Counts s ((popTerm s a).eval ρ) (a.eval ρ) := by
  have h8 : Counts .b8 ((Term.op1 (.un .b8 .popcnt) a).eval ρ) (a.eval ρ) := fun i hi => at_of .b8 _ hi
  have h16 : Counts .b16 ((Term.op1 (.pairs .b8 false) (Term.op1 (.un .b8 .popcnt) a)).eval ρ) (a.eval ρ) := h8.up (by decide)
  have h32 : Counts .b32 ((Term.op1 (.pairs .b16 false) (Term.op1 (.pairs .b8 false) (Term.op1 (.un .b8 .popcnt) a))).eval ρ) (a.eval ρ) :=
    h16.up (by decide)
  cases s
  · exact h8
  · exact h16
  · exact h32
  · intro i hi
    show at_ .b64 (_ &&& splat .b64 low7) i = _
    rw [at_and, at_splat .b64 _ hi, at_bin .b64 .add ρ _ _ hi, at_shift .b64 .shrU ρ _ _ hi]
    refine Eq.trans ?_ (congrArg (BitVec.ofNat 64) (pop_halves (s := .b32) (by decide) (a.eval ρ) i).symm)
    have hi2 : i < 2 := hi
    have l := h32 (2 * i) (show 2 * i < 4 by omega)
    have r := h32 (2 * i + 1) (show 2 * i + 1 < 4 by omega)
    rw [at_even (s := .b32) (by decide)] at l
    rw [at_odd (s := .b32) (by decide)] at r
    exact fold_word _ (pop_le _ _) (pop_le _ _) l r

section

variable {T : Ir.Types} {kr k kb : Ir.Key} {g : Bool} {s : Shape}

theorem popcount_sound (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a : BitVec 128) :
    Ir.Soft.lane T .vecPopcount [k, k] [.bits (bytesOf a)] = .ok (bytesOf ((popTerm s (.arg 0)).eval (two a a))) := by
  refine int1 rfl hk hk fun i hi => ?_
  rw [popTerm_at s _ _ i hi, laneTy, show (0 : Nat) = (0 : BitVec s.bits).toNat by simp, total_popcount s.pos]
  rfl

theorem not_sound (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a : BitVec 128) :
    Ir.Soft.lane T .vecNot [k, k] [.bits (bytesOf a)] = .ok (bytesOf ((Term.op1 .not (.arg 0)).eval (two a a))) := by
  refine int1 rfl hk hk fun i hi => ?_
  rw [laneTy, show (0 : Nat) = (0 : BitVec s.bits).toNat by simp, total_not s.pos]
  exact congrArg _ (at_not s a hi).symm

theorem abs_sound (hk : Ir.Soft.shape T k = ⟨laneTy true s, s.count⟩) (a : BitVec 128) :
    Ir.Soft.lane T .vecAbsWrap [k, k] [.bits (bytesOf a)] = .ok (bytesOf ((Term.op1 (.un s .abs) (.arg 0)).eval (two a a))) := by
  refine int1 rfl hk hk fun i hi => ?_
  refine (abs_of s.pos _).trans (congrArg BitVec.toNat ?_)
  exact (at_of s (fun i => VecUn.abs.eval (at_ s a i)) hi).symm

theorem absU_sound (hk : Ir.Soft.shape T k = ⟨laneTy false s, s.count⟩) (a : BitVec 128) :
    Ir.Soft.lane T .vecAbsWrap [k, k] [.bits (bytesOf a)] = .ok (bytesOf a) := by
  refine int1 rfl hk hk fun i hi => ?_
  show (tyOf false s.bits).rep (((tyOf false s.bits).wrap (at_ s a i).toNat).natAbs : Int) = _
  rw [wrap_num s.pos, rep_eq]
  simp [num]

def turn (s : Shape) (left : Bool) (a : Term) (k : Nat) : Term :=
  if k = 0 then a else .op2 .or (.shift s (if left then .shl else .shrU) a k) (.shift s (if left then .shrU else .shl) a (s.bits - k))

theorem rot_sound (left : Bool) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a b : BitVec 128) {n : Nat}
    (hb : ∀ i, i < s.count → (num g (at_ s b i) % (s.bits : Int)).toNat = n) :
    Ir.Soft.lane T (if left then .vecRotl else .vecRotr) [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((turn s left (.arg 0) n).eval (two a b))) := by
  refine int2 (f := Ir.Soft.total (laneTy g s) (if left then .rotl else .rotr)) (by cases left <;> rfl) hk hk fun i hi => ?_
  have hp := s.pos
  have hn : n < s.bits := by
    rw [← hb i hi]
    have h1 := Int.emod_nonneg (num g (at_ s b i)) (show (s.bits : Int) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (num g (at_ s b i)) (show (0 : Int) < s.bits by omega)
    omega
  rw [laneTy, total_rot s.pos g left _ _ (hb i hi).symm]
  congr 1
  by_cases h0 : n = 0
  · rw [turn, ite_eq_left h0]
    subst h0
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    cases left <;> simp [Term.eval, two]
  · rw [turn, ite_eq_right h0]
    show _ = at_ s ((Term.shift s _ (.arg 0) n).eval _ ||| (Term.shift s _ (.arg 0) (s.bits - n)).eval _) i
    rw [at_or, at_shift s _ _ _ _ hi, at_shift s _ _ _ _ hi]
    have h1 : n % s.bits = n := Nat.mod_eq_of_lt hn
    have h2 : (s.bits - n) % s.bits = s.bits - n := Nat.mod_eq_of_lt (by omega)
    cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true, VecShift.eval, h1, h2] <;> rfl

end

end Wasm.VecIr
