/-!
# 128-bit witness weights

`W128` is wcheck's `W128 { hi, lo }`: a two's-complement 128-bit integer in two `u64` words.
The operations repeat wcheck's carry formulas bit for bit (`w_add_raw` .. `w_mul_u32`,
`int_range`, `w_fits`); the lemmas say what they compute over `Int`.
-/

namespace Checked

structure W128 where
  hi : UInt64
  lo : UInt64
deriving DecidableEq, Repr

namespace W128

def ONES : UInt64 := 0xffffffffffffffff
def TOP : UInt64 := 0x8000000000000000
def zero : W128 := ⟨0, 0⟩
def one : W128 := ⟨0, 1⟩
def neg1 : W128 := ⟨ONES, ONES⟩

/-- `hi:lo` read as an unsigned 128-bit number. -/
def toNat (a : W128) : Nat := a.hi.toNat * 2 ^ 64 + a.lo.toNat

/-- `hi:lo` read as a two's-complement 128-bit number. -/
def toInt (a : W128) : Int := if a.toNat < 2 ^ 127 then a.toNat else (a.toNat : Int) - 2 ^ 128

-- w_neg_bit
def negBit (a : W128) : Bool := (a.hi >>> 63) == 1
-- w_add_raw
def addRaw (a b : W128) : W128 :=
  let lo := a.lo + b.lo
  ⟨a.hi + b.hi + (if lo < a.lo then 1 else 0), lo⟩
-- w_neg_raw
def negRaw (a : W128) : W128 := addRaw ⟨~~~a.hi, ~~~a.lo⟩ one
-- w_sub_raw
def subRaw (a b : W128) : W128 := addRaw a (negRaw b)
/-- `x as% i64`. -/
def sgn64 (x : UInt64) : Int := if x.toNat < 2 ^ 63 then x.toNat else (x.toNat : Int) - 2 ^ 64
-- w_lt
def lt (a b : W128) : Bool := if a.hi != b.hi then decide (sgn64 a.hi < sgn64 b.hi) else decide (a.lo < b.lo)
-- w_add_sub
def addSub (a b : W128) (sub : Bool) (why : Nat) : Except Nat W128 :=
  let s := if sub then subRaw a b else addRaw a b
  if (negBit a != negBit b) == sub && negBit s != negBit a then .error why else .ok s
/-- `x.mul_wide(y)`: the high and low words of the 128-bit product. -/
def mulWide (x y : UInt64) : UInt64 × UInt64 :=
  (UInt64.ofNat (x.toNat * y.toNat / 2 ^ 64), UInt64.ofNat (x.toNat * y.toNat % 2 ^ 64))
/-- The tail of `w_mul_u32`: `ua` is the magnitude of the weight, `neg` its sign. -/
def mulMag (ua : W128) (neg : Bool) (mul : Nat) (why : Nat) : Except Nat W128 :=
  let p1 := mulWide ua.lo (UInt64.ofNat mul)
  let p2 := mulWide ua.hi (UInt64.ofNat mul)
  let hi := p2.2 + p1.1
  if p2.1 != 0 || hi < p2.2 || !(if neg then hi < TOP || (hi == TOP && p1.2 == 0) else hi < TOP) then .error why
  else if neg then .ok (negRaw ⟨hi, p1.2⟩) else .ok ⟨hi, p1.2⟩
-- w_mul_u32
def mulU32 (a : W128) (mul : Nat) (why : Nat) : Except Nat W128 :=
  if mul == 0 || (a.hi == 0 && a.lo == 0) then .ok zero
  else mulMag (if negBit a then negRaw a else a) (negBit a) mul why

-- int_width: W_8, W_16, W_32 are 8, 16, 32 bits; everything else (W_64, W_SIZE) is 64.
def intWidth (code : Nat) : Nat := if code = 0 then 8 else if code = 1 then 16 else if code = 2 then 32 else 64

-- int_range
def intRange (signed : Bool) (bits : Nat) : W128 × W128 :=
  if !signed then (zero, ⟨0, if bits ≥ 64 then ONES else ((1 : UInt64) <<< UInt64.ofNat bits) - 1⟩)
  else
    let m := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
    (negRaw ⟨0, m⟩, ⟨0, m - 1⟩)

-- w_fits
def fits (signed : Bool) (bits : Nat) (c : W128) : Bool :=
  let r := intRange signed bits
  !lt c r.1 && !lt r.2 c

/-! ## What the operations compute -/

/-- The value range of an int type, over `Int`. -/
def loZ (signed : Bool) (bits : Nat) : Int := if signed then -(2 ^ (bits - 1) : Int) else 0
def hiZ (signed : Bool) (bits : Nat) : Int := if signed then (2 ^ (bits - 1) : Int) - 1 else (2 ^ bits : Int) - 1

theorem toNat_lt (a : W128) : a.toNat < 2 ^ 128 := by
  have h1 := UInt64.toNat_lt a.hi; have h2 := UInt64.toNat_lt a.lo
  unfold toNat; omega

theorem toInt_lo (a : W128) : -(2 ^ 127 : Int) ≤ a.toInt := by
  have := toNat_lt a; unfold toInt; split <;> omega

theorem toInt_hi (a : W128) : a.toInt < 2 ^ 127 := by
  have := toNat_lt a; unfold toInt; split <;> omega

theorem toInt_hilo (a : W128) : a.toInt = sgn64 a.hi * 2 ^ 64 + a.lo.toNat := by
  have h1 := UInt64.toNat_lt a.hi; have h2 := UInt64.toNat_lt a.lo
  unfold toInt sgn64 toNat; split <;> split <;> omega

theorem negBit_iff (a : W128) : a.negBit = true ↔ a.toInt < 0 := by
  have h1 := UInt64.toNat_lt a.hi; have h2 := UInt64.toNat_lt a.lo
  unfold negBit toInt toNat
  simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  simp
  split <;> omega

theorem negBit_false_iff (a : W128) : a.negBit = false ↔ 0 ≤ a.toInt := by
  have := negBit_iff a
  cases h : a.negBit <;> simp_all <;> omega

theorem addRaw_toNat (a b : W128) : (addRaw a b).toNat = (a.toNat + b.toNat) % 2 ^ 128 := by
  have h1 := UInt64.toNat_lt a.hi; have h2 := UInt64.toNat_lt a.lo
  have h3 := UInt64.toNat_lt b.hi; have h4 := UInt64.toNat_lt b.lo
  have hc : (if a.lo + b.lo < a.lo then (1 : UInt64) else 0).toNat =
      if 2 ^ 64 ≤ a.lo.toNat + b.lo.toNat then 1 else 0 := by
    by_cases h : a.lo + b.lo < a.lo
    · rw [ite_eq_left h]
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h
      rw [ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right h]
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h
      rw [ite_eq_right (by omega)]; rfl
  unfold addRaw toNat
  simp only [UInt64.toNat_add, hc]
  generalize a.hi.toNat = x1 at *
  generalize a.lo.toNat = x2 at *
  generalize b.hi.toNat = x3 at *
  generalize b.lo.toNat = x4 at *
  split <;> omega

theorem toInt_of_toNat (a : W128) (z : Int) (h : (a.toNat : Int) = z % 2 ^ 128)
    (hz : -(2 ^ 127 : Int) ≤ z ∧ z < 2 ^ 127) : a.toInt = z := by
  unfold toInt; split <;> omega

theorem toInt_toNat_mod (a : W128) : (a.toNat : Int) = a.toInt % 2 ^ 128 := by
  have := toNat_lt a; unfold toInt; split <;> omega

theorem addRaw_exact (a b : W128) (h : -(2 ^ 127 : Int) ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < 2 ^ 127) :
    (addRaw a b).toInt = a.toInt + b.toInt := by
  apply toInt_of_toNat _ _ _ h
  rw [addRaw_toNat]
  have ha := toInt_toNat_mod a; have hb := toInt_toNat_mod b
  omega

theorem negRaw_toNat (a : W128) : (negRaw a).toNat = (2 ^ 128 - a.toNat) % 2 ^ 128 := by
  have h1 := UInt64.toNat_lt a.hi; have h2 := UInt64.toNat_lt a.lo
  unfold negRaw
  rw [addRaw_toNat]
  unfold toNat one
  simp only [UInt64.toNat_not]
  have : (1 : UInt64).toNat = 1 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rw [this, h0]
  unfold UInt64.size
  omega

theorem negRaw_exact (a : W128) (h : a.toInt ≠ -(2 ^ 127 : Int)) : (negRaw a).toInt = -a.toInt := by
  have l := toInt_lo a; have u := toInt_hi a
  apply toInt_of_toNat _ _ _ (by omega)
  rw [negRaw_toNat]
  have ha := toInt_toNat_mod a; have := toNat_lt a
  omega

theorem subRaw_exact (a b : W128) (hb : b.toInt ≠ -(2 ^ 127 : Int))
    (h : -(2 ^ 127 : Int) ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < 2 ^ 127) :
    (subRaw a b).toInt = a.toInt - b.toInt := by
  unfold subRaw
  rw [addRaw_exact _ _ (by rw [negRaw_exact _ hb]; omega), negRaw_exact _ hb]
  omega

theorem sgn64_bounds (x : UInt64) : -(2 ^ 63 : Int) ≤ sgn64 x ∧ sgn64 x < 2 ^ 63 := by
  have := UInt64.toNat_lt x; unfold sgn64; split <;> omega

theorem sgn64_inj {x y : UInt64} (h : sgn64 x = sgn64 y) : x = y := by
  have h1 := UInt64.toNat_lt x; have h2 := UInt64.toNat_lt y
  apply UInt64.toNat_inj.mp
  unfold sgn64 at h; split at h <;> split at h <;> omega

theorem lt_iff (a b : W128) : lt a b = true ↔ a.toInt < b.toInt := by
  rw [toInt_hilo a, toInt_hilo b]
  have h2 := UInt64.toNat_lt a.lo; have h4 := UInt64.toNat_lt b.lo
  unfold lt
  split
  · rename_i hne
    have : sgn64 a.hi ≠ sgn64 b.hi := fun e => by simp [sgn64_inj e] at hne
    simp only [decide_eq_true_eq]
    constructor <;> intro h <;> omega
  · rename_i heq
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
    rw [heq]
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
    omega

theorem lt_false_iff (a b : W128) : lt a b = false ↔ b.toInt ≤ a.toInt := by
  have := lt_iff a b
  cases h : lt a b <;> simp_all <;> omega

theorem eq_of_toInt {a b : W128} (h : a.toInt = b.toInt) : a = b := by
  have ha := toInt_toNat_mod a; have hb := toInt_toNat_mod b
  have : a.toNat = b.toNat := by omega
  have h1 := UInt64.toNat_lt a.lo; have h2 := UInt64.toNat_lt b.lo
  have h3 := UInt64.toNat_lt a.hi; have h4 := UInt64.toNat_lt b.hi
  unfold toNat at this
  have e1 : a.hi.toNat = b.hi.toNat := by omega
  have e2 : a.lo.toNat = b.lo.toNat := by omega
  cases a; cases b
  simp only [UInt64.toNat_inj] at e1 e2
  simp [e1, e2]

theorem negBit_spec (a : W128) : (a.negBit = true ∧ a.toInt < 0) ∨ (a.negBit = false ∧ 0 ≤ a.toInt) := by
  cases h : a.negBit
  · exact Or.inr ⟨rfl, (negBit_false_iff a).mp h⟩
  · exact Or.inl ⟨rfl, (negBit_iff a).mp h⟩

theorem addRaw_mod (a b : W128) : ((addRaw a b).toInt - (a.toInt + b.toInt)) % 2 ^ 128 = 0 := by
  have h1 := toInt_toNat_mod a; have h2 := toInt_toNat_mod b; have h3 := toInt_toNat_mod (addRaw a b)
  have := addRaw_toNat a b
  generalize a.toInt = A at *; generalize b.toInt = B at *; generalize (addRaw a b).toInt = R at *
  generalize (addRaw a b).toNat = r at *; generalize a.toNat = x at *; generalize b.toNat = y at *
  omega

theorem negRaw_mod (a : W128) : ((negRaw a).toInt + a.toInt) % 2 ^ 128 = 0 := by
  have h1 := toInt_toNat_mod a; have h3 := toInt_toNat_mod (negRaw a)
  have := negRaw_toNat a; have := toNat_lt a
  generalize a.toInt = A at *; generalize (negRaw a).toInt = R at *
  generalize (negRaw a).toNat = r at *; generalize a.toNat = x at *
  omega

theorem negBit_eq_iff (a b : W128) : a.negBit = b.negBit ↔ (a.toInt < 0 ↔ b.toInt < 0) := by
  rw [← negBit_iff a, ← negBit_iff b]
  cases a.negBit <;> cases b.negBit <;> simp

/-- The sign test of : the raw sum or difference is exact unless it overflows. -/
theorem addSub_exact (A B R : Int) (sub : Bool) (hm : (R - (if sub then A - B else A + B)) % 2 ^ 128 = 0)
    (la : -(2 ^ 127 : Int) ≤ A) (ua : A < 2 ^ 127) (lb : -(2 ^ 127 : Int) ≤ B) (ub : B < 2 ^ 127)
    (lr : -(2 ^ 127 : Int) ≤ R) (ur : R < 2 ^ 127)
    (hc : ¬ (((A < 0 ↔ B < 0) ↔ sub = false) ∧ ¬ (R < 0 ↔ A < 0))) :
    R = (if sub then A - B else A + B) := by
  cases sub <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, iff_false, iff_true] at hm hc ⊢ <;>
    by_cases ha : A < 0 <;> by_cases hb : B < 0 <;> by_cases hr : R < 0 <;> simp [ha, hb, hr] at hc <;> omega

theorem addSub_eq (a b : W128) (sub : Bool) (why : Nat) : addSub a b sub why =
    if ((negBit a != negBit b) == sub && negBit (if sub then subRaw a b else addRaw a b) != negBit a) = true
    then .error why else .ok (if sub then subRaw a b else addRaw a b) := rfl

theorem addSub_ok {a b s : W128} {sub : Bool} {why : Nat} (h : addSub a b sub why = .ok s) :
    s.toInt = (if sub then a.toInt - b.toInt else a.toInt + b.toInt) := by
  rw [addSub_eq] at h
  by_cases hc : ((negBit a != negBit b) == sub && negBit (if sub then subRaw a b else addRaw a b) != negBit a) = true
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h
    injection h with h; subst h
    have hm : ((if sub then subRaw a b else addRaw a b).toInt - (if sub then a.toInt - b.toInt else a.toInt + b.toInt)) % 2 ^ 128 = 0 := by
      cases sub
      · simpa using addRaw_mod a b
      · simp only [↓reduceIte]
        unfold subRaw
        have h1 := addRaw_mod a (negRaw b); have h2 := negRaw_mod b
        generalize (addRaw a (negRaw b)).toInt = R at *; generalize (negRaw b).toInt = N at *
        omega
    apply addSub_exact _ _ _ sub hm (toInt_lo a) (toInt_hi a) (toInt_lo b) (toInt_hi b) (toInt_lo _) (toInt_hi _)
    rw [← negBit_eq_iff, ← negBit_eq_iff]
    intro ⟨h1, h2⟩
    apply hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    refine ⟨?_, fun e => h2 (by rw [e])⟩
    cases sub <;> cases e1 : a.negBit <;> cases e2 : b.negBit <;> simp_all

theorem toNat_zero_iff (a : W128) : (a.hi == 0 && a.lo == 0) = true ↔ a.toNat = 0 := by
  have h1 := UInt64.toNat_lt a.hi; have h2 := UInt64.toNat_lt a.lo
  unfold toNat
  simp only [Bool.and_eq_true, beq_iff_eq, ← UInt64.toNat_inj]
  have : (0 : UInt64).toNat = 0 := rfl
  rw [this]; omega

theorem mulWide_fst (x y : UInt64) : (mulWide x y).1.toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have := UInt64.toNat_lt x; have := UInt64.toNat_lt y
  have : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
  unfold mulWide; simp only [UInt64.toNat_ofNat']; omega

theorem mulWide_snd (x y : UInt64) : (mulWide x y).2.toNat = x.toNat * y.toNat % 2 ^ 64 := by
  unfold mulWide; simp only [UInt64.toNat_ofNat']; omega

/-- The word arithmetic of `w_mul_u32` on a magnitude: no high word and no carry means the
two words are the exact product. -/
theorem mul_words (x : W128) (m : UInt64)
    (h1 : (mulWide x.hi m).1 = 0) (h2 : ¬ ((mulWide x.hi m).2 + (mulWide x.lo m).1 < (mulWide x.hi m).2)) :
    (⟨(mulWide x.hi m).2 + (mulWide x.lo m).1, (mulWide x.lo m).2⟩ : W128).toNat = x.toNat * m.toNat := by
  have e1 := mulWide_fst x.hi m; have e2 := mulWide_snd x.hi m
  have e3 := mulWide_fst x.lo m; have e4 := mulWide_snd x.lo m
  rw [h1] at e1
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [z] at e1
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h2
  have key : x.toNat * m.toNat = x.hi.toNat * m.toNat * 2 ^ 64 + x.lo.toNat * m.toNat := by
    unfold toNat; rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ 64) m.toNat, ← Nat.mul_assoc]
  show ((mulWide x.hi m).2 + (mulWide x.lo m).1).toNat * 2 ^ 64 + (mulWide x.lo m).2.toNat = x.toNat * m.toNat
  rw [UInt64.toNat_add]
  rw [key]
  have := UInt64.toNat_lt (mulWide x.lo m).1
  generalize x.lo.toNat * m.toNat = P1 at *
  generalize x.hi.toNat * m.toNat = P2 at *
  omega

/-- The rejection test of . -/
def mulBad (ua : W128) (neg : Bool) (mul : Nat) : Bool :=
  let p1 := mulWide ua.lo (UInt64.ofNat mul)
  let p2 := mulWide ua.hi (UInt64.ofNat mul)
  let hi := p2.2 + p1.1
  p2.1 != 0 || hi < p2.2 || !(if neg then hi < TOP || (hi == TOP && p1.2 == 0) else hi < TOP)

theorem mulMag_eq (ua : W128) (neg : Bool) (mul why : Nat) : mulMag ua neg mul why =
    if mulBad ua neg mul then .error why
    else if neg then .ok (negRaw ⟨(mulWide ua.hi (UInt64.ofNat mul)).2 + (mulWide ua.lo (UInt64.ofNat mul)).1, (mulWide ua.lo (UInt64.ofNat mul)).2⟩)
    else .ok ⟨(mulWide ua.hi (UInt64.ofNat mul)).2 + (mulWide ua.lo (UInt64.ofNat mul)).1, (mulWide ua.lo (UInt64.ofNat mul)).2⟩ := rfl

theorem mulMag_ok {ua r : W128} {neg : Bool} {mul why : Nat} (hm : mul < 2 ^ 64)
    (h : mulMag ua neg mul why = .ok r) :
    ∃ w : W128, w.toNat = ua.toNat * mul ∧ (neg = false → ua.toNat * mul < 2 ^ 127 ∧ r = w) ∧
      (neg = true → ua.toNat * mul ≤ 2 ^ 127 ∧ r = negRaw w) := by
  have hmul : (UInt64.ofNat mul).toNat = mul := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hm
  have hTOP : TOP.toNat = 2 ^ 63 := rfl
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [mulMag_eq] at h
  cases hc : mulBad ua neg mul
  · rw [hc] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    unfold mulBad at hc
    generalize hp1 : mulWide ua.lo (UInt64.ofNat mul) = p1 at h hc
    generalize hp2 : mulWide ua.hi (UInt64.ofNat mul) = p2 at h hc
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, Bool.not_eq_false'] at hc
    have hw := mul_words ua (UInt64.ofNat mul) (by rw [hp2]; exact hc.1.1) (by rw [hp1, hp2]; exact hc.1.2)
    rw [hp1, hp2, hmul] at hw
    refine ⟨⟨p2.2 + p1.1, p1.2⟩, hw, ?_, ?_⟩
    · intro hn; subst hn
      simp only [Bool.false_eq_true, ↓reduceIte] at h hc
      injection h with h
      refine ⟨?_, h.symm⟩
      have hb := hc.2
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hTOP] at hb
      have hrl := UInt64.toNat_lt p1.2
      have : (⟨p2.2 + p1.1, p1.2⟩ : W128).toNat = (p2.2 + p1.1).toNat * 2 ^ 64 + p1.2.toNat := rfl
      omega
    · intro hn; subst hn
      simp only [↓reduceIte] at h hc
      injection h with h
      refine ⟨?_, h.symm⟩
      have hb := hc.2
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, UInt64.lt_iff_toNat_lt, hTOP] at hb
      have hrl := UInt64.toNat_lt p1.2
      have : (⟨p2.2 + p1.1, p1.2⟩ : W128).toNat = (p2.2 + p1.1).toNat * 2 ^ 64 + p1.2.toNat := rfl
      rcases hb with hb | ⟨hb1, hb2⟩
      · omega
      · rw [← UInt64.toNat_inj] at hb1 hb2; rw [hTOP] at hb1; rw [z] at hb2; omega
  · rw [hc] at h; simp at h

theorem zero_toInt : zero.toInt = 0 := by simp [zero, toInt, toNat]

theorem mulU32_ok {a r : W128} {mul why : Nat} (hm : mul < 2 ^ 64) (h : mulU32 a mul why = .ok r) :
    r.toInt = a.toInt * mul := by
  unfold mulU32 at h
  by_cases hz : (mul == 0 || (a.hi == 0 && a.lo == 0)) = true
  · rw [ite_eq_left hz] at h
    cases h
    rw [zero_toInt]
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with hz | hz
    · simp [hz]
    · have := (toNat_zero_iff a).mp hz
      have : a.toInt = 0 := by unfold toInt; simp [this]
      simp [this]
  · rw [ite_eq_right hz] at h
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
    have hm0 : mul ≠ 0 := hz.1
    have ha0 : a.toNat ≠ 0 := fun e => hz.2 ((toNat_zero_iff a).mpr e)
    have tn := toNat_lt a
    obtain ⟨w, hw, hf, ht⟩ := mulMag_ok hm h
    cases hn : a.negBit
    · simp only [hn, Bool.false_eq_true, ↓reduceIte, forall_const] at hw hf ht
      obtain ⟨hb, hr⟩ := hf; subst hr
      have hlt : a.toNat < 2 ^ 127 := by
        have := (negBit_false_iff a).mp hn; unfold toInt at this; split at this <;> omega
      have hti : a.toInt = a.toNat := by unfold toInt; simp [hlt]
      have hmc : ((a.toNat * mul : Nat) : Int) = (a.toNat : Int) * (mul : Int) := Int.natCast_mul _ _
      rw [hti, ← hmc]
      apply toInt_of_toNat _ _ _ (by omega)
      generalize a.toNat * mul = P at *
      omega
    · simp only [hn, ↓reduceIte, forall_const] at hw hf ht
      obtain ⟨hb, hr⟩ := ht; subst hr
      have hge : 2 ^ 127 ≤ a.toNat := by
        have := (negBit_iff a).mp hn; unfold toInt at this; split at this <;> omega
      have hU : (negRaw a).toNat = 2 ^ 128 - a.toNat := by rw [negRaw_toNat]; omega
      have hti : a.toInt = -(((2 ^ 128 - a.toNat : Nat) : Int)) := by
        unfold toInt; rw [ite_eq_right (by omega), Int.natCast_sub (by omega)]; omega
      rw [hU] at hw hb
      have hmc : (((2 ^ 128 - a.toNat) * mul : Nat) : Int) = ((2 ^ 128 - a.toNat : Nat) : Int) * (mul : Int) := Int.natCast_mul _ _
      have hp : 0 < (2 ^ 128 - a.toNat) * mul := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hm0)
      rw [hti, Int.neg_mul, ← hmc]
      apply toInt_of_toNat _ _ _ (by omega)
      rw [negRaw_toNat, hw]
      generalize (2 ^ 128 - a.toNat) * mul = P at *
      omega

/-! ## Ranges and constants -/

theorem intWidth_cases (c : Nat) : intWidth c = 8 ∨ intWidth c = 16 ∨ intWidth c = 32 ∨ intWidth c = 64 := by
  unfold intWidth; split <;> (try split) <;> (try split) <;> simp

theorem intRange_toInt (signed : Bool) (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) :
    (intRange signed bits).1.toInt = loZ signed bits ∧ (intRange signed bits).2.toInt = hiZ signed bits := by
  rcases hb with h | h | h | h <;> subst h <;> cases signed <;> decide

theorem fits_iff (signed : Bool) (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (c : W128) :
    fits signed bits c = true ↔ loZ signed bits ≤ c.toInt ∧ c.toInt ≤ hiZ signed bits := by
  have ⟨h1, h2⟩ := intRange_toInt signed bits hb
  unfold fits
  simp only [Bool.and_eq_true, Bool.not_eq_true', lt_false_iff, h1, h2]

theorem loZ_le_zero (signed : Bool) (bits : Nat) : loZ signed bits ≤ 0 := by
  unfold loZ; split
  · have : (0 : Int) ≤ 2 ^ (bits - 1) := Int.pow_nonneg (by decide)
    omega
  · omega

theorem zero_le_hiZ (signed : Bool) (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) :
    0 ≤ hiZ signed bits := by
  rcases hb with h | h | h | h <;> subst h <;> cases signed <;> decide

end W128
end Checked
