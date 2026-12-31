import A64Run.Expr

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Recip

open A64Run

theorem over {n x m s d : Nat} (hx : x < 2 ^ n) (h : n ≤ s ∧ 1 ≤ d ∧ 2 ^ s ≤ m * d ∧ m * d ≤ 2 ^ s + 2 ^ (s - n)) : x * m / 2 ^ s = x / d := by
  obtain ⟨h1, h2, h4, h5⟩ := h
  have e := Nat.div_add_mod x d
  have hr := Nat.mod_lt x h2
  generalize x / d = q at *
  generalize x % d = r at *
  refine Nat.div_eq_of_lt_le ?_ ?_
  · calc q * 2 ^ s ≤ q * (m * d) := Nat.mul_le_mul_left _ h4
      _ = d * q * m := by rw [Nat.mul_comm m d, ← Nat.mul_assoc, Nat.mul_comm q d]
      _ ≤ x * m := Nat.mul_le_mul_right _ (by omega)
  · refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
    have p : 2 ^ n * 2 ^ (s - n) = 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
    have a1 : x * 2 ^ (s - n) < 2 ^ s := by rw [← p]; exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    have a2 : x * m * d ≤ x * 2 ^ s + x * 2 ^ (s - n) := by
      rw [Nat.mul_assoc, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ h5
    have a3 : x + 1 ≤ (q + 1) * d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q d]; omega
    have a4 := Nat.mul_le_mul_right (2 ^ s) a3
    rw [Nat.add_mul, Nat.one_mul] at a4
    calc x * m * d < x * 2 ^ s + 2 ^ s := by omega
      _ ≤ (q + 1) * d * 2 ^ s := a4
      _ = (q + 1) * 2 ^ s * d := by rw [Nat.mul_assoc, Nat.mul_comm d, ← Nat.mul_assoc]

theorem part_le {x m p : Nat} (h : m ≤ p) : x * m / p ≤ x := by
  refine Nat.div_le_of_le_mul ?_
  rw [Nat.mul_comm p x]
  exact Nat.mul_le_mul_left _ h

theorem refold {w x m : Nat} (h : m ≤ 2 ^ w) : (x - x * m / 2 ^ w) / 2 + x * m / 2 ^ w = x * (2 ^ w + m) / 2 ^ (w + 1) := by
  have h1 := part_le (x := x) h
  have h2 : x * (2 ^ w + m) / 2 ^ (w + 1) = (x * m / 2 ^ w + x) / 2 := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_add, Nat.add_comm (x * 2 ^ w) (x * m), Nat.add_mul_div_right _ _ (Nat.two_pow_pos w)]
  rw [h2]
  generalize x * m / 2 ^ w = t at *
  omega

section

variable {w : Nat} {X m s : Nat}

theorem of_def {v e : BitVec w} {k : Nat} (h : v = e) (p : e.toNat = k) : v.toNat = k := (congrArg BitVec.toNat h).trans p

theorem of_mul (x : BitVec 32) (y : BitVec 64) (m : Nat) (h : y.toNat = m) (hm : m ≤ 2 ^ 32) : (x.setWidth 64 * y).toNat = x.toNat * m / 2 ^ 0 := by
  have hx := x.isLt
  have h1 : (x.setWidth 64).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 := Nat.mul_le_mul_left x.toNat hm
  rw [BitVec.toNat_mul, h1, h, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt (by omega)

theorem of_mul' (x : BitVec 32) (y : BitVec 64) (m : Nat) (h : y.toNat = m) (hm : m ≤ 2 ^ 32) : (y * x.setWidth 64).toNat = x.toNat * m / 2 ^ 0 := by
  rw [BitVec.mul_comm]
  exact of_mul x y m h hm

theorem of_high (x y : BitVec 64) (m : Nat) (h : y.toNat = m) : (umulh x y).toNat = x.toNat * m / 2 ^ 64 := by
  unfold umulh
  rw [BitVec.toNat_ofNat, h]
  refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (part_le ?_) x.isLt)
  rw [← h]
  exact Nat.le_of_lt y.isLt

theorem of_high' (x y : BitVec 64) (m : Nat) (h : y.toNat = m) : (umulh y x).toNat = x.toNat * m / 2 ^ 64 := by
  rw [show umulh y x = umulh x y by unfold umulh; rw [Nat.mul_comm]]
  exact of_high x y m h

theorem of_shr (e : BitVec w) (k t : Nat) (h : e.toNat = X * m / 2 ^ s) (ht : t = s + k) : (e >>> k).toNat = X * m / 2 ^ t := by
  subst ht
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h, Nat.div_div_eq_div_mul, Nat.pow_add]

theorem of_cast {n : Nat} (v : Nat) (x : BitVec n) (e : BitVec w) (h : e.toNat = x.toNat * m / 2 ^ s) (hc : n ≤ v ∧ m ≤ 2 ^ s) :
    (e.setWidth v).toNat = x.toNat * m / 2 ^ s := by
  rw [BitVec.toNat_setWidth, h]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (part_le hc.2) (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hc.1)))

theorem of_fix (x e a b : BitVec w) (m' t : Nat) (h : e.toNat = x.toNat * m / 2 ^ w) (ha : a = x - e) (hb : b = a >>> 1)
    (hc : m ≤ 2 ^ w ∧ m' = 2 ^ w + m ∧ t = w + 1) : (b + e).toNat = x.toNat * m' / 2 ^ t := by
  obtain ⟨h1, rfl, rfl⟩ := hc
  subst ha
  subst hb
  have h2 := part_le (x := x.toNat) h1
  have hx := x.isLt
  have h3 : (x - e).toNat = x.toNat - x.toNat * m / 2 ^ w := by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h]; exact h2), h]
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h3, h, Nat.pow_one, ← refold h1]
  refine Nat.mod_eq_of_lt ?_
  generalize x.toNat * m / 2 ^ w = t at *
  omega

theorem of_fix' (x e a b : BitVec w) (m' t : Nat) (h : e.toNat = x.toNat * m / 2 ^ w) (ha : a = x - e) (hb : b = a >>> 1)
    (hc : m ≤ 2 ^ w ∧ m' = 2 ^ w + m ∧ t = w + 1) : (e + b).toNat = x.toNat * m' / 2 ^ t := by
  rw [BitVec.add_comm]
  exact of_fix x e a b m' t h ha hb hc

theorem quot {n : Nat} (x : BitVec n) (e : BitVec w) (d : Nat) (h : e.toNat = x.toNat * m / 2 ^ s)
    (hc : n ≤ s ∧ 1 ≤ d ∧ 2 ^ s ≤ m * d ∧ m * d ≤ 2 ^ s + 2 ^ (s - n)) : e.toNat = x.toNat / d := h.trans (over x.isLt hc)

theorem quot_shr (x : BitVec w) (k d : Nat) (h : d = 2 ^ k) : (x >>> k).toNat = x.toNat / d := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h]

theorem quot_div (x y : BitVec w) (d : Nat) (h : y.toNat = d) : (x / y).toNat = x.toNat / d := by
  rw [BitVec.toNat_udiv, h]

theorem quot_nest {n : Nat} (z x : BitVec n) (e : BitVec w) (k d d' : Nat) (hx : x = z >>> k) (h : e.toNat = x.toNat / d) (hc : d' = 2 ^ k * d) : e.toNat = z.toNat / d' := by
  rw [h, hx, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, hc]

theorem quot_wide {n : Nat} (v : Nat) (x : BitVec n) (e : BitVec w) (d : Nat) (h : e.toNat = x.toNat / d) (hc : n ≤ v) : (e.setWidth v).toNat = x.toNat / d := by
  rw [BitVec.toNat_setWidth, h]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hc)))

end

section

variable {w : Nat} {X Q : Nat}

theorem lin_x (X Q : Nat) {e : BitVec w} (h : e.toNat = X) : e = BitVec.ofNat w (1 * X + 0 * Q) := by
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero, ← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lin_q (X Q : Nat) {e : BitVec w} (h : e.toNat = Q) : e = BitVec.ofNat w (0 * X + 1 * Q) := by
  rw [Nat.one_mul, Nat.zero_mul, Nat.zero_add, ← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lin_zero (X Q : Nat) {e : BitVec w} (h : e.toNat = 0) : e = BitVec.ofNat w (0 * X + 0 * Q) := by
  rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, ← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lin_add {e f : BitVec w} {a b a' b' : Nat} (h : e = BitVec.ofNat w (a * X + b * Q)) (h' : f = BitVec.ofNat w (a' * X + b' * Q)) :
    e + f = BitVec.ofNat w ((a + a') * X + (b + b') * Q) := by
  rw [h, h', ← BitVec.ofNat_add, Nat.add_mul, Nat.add_mul, Nat.add_add_add_comm]

theorem less (A B : Nat) : BitVec.ofNat w A - BitVec.ofNat w B = BitVec.ofNat w (A + (2 ^ w - 1) * B) := by
  symm
  rw [BitVec.eq_sub_iff_add_eq, ← BitVec.ofNat_add, Nat.add_assoc, ← Nat.succ_mul, show Nat.succ ((2 : Nat) ^ w - 1) = 2 ^ w by have := Nat.two_pow_pos w; omega]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mul_mod_self_left]

theorem lin_sub {e f : BitVec w} {a b a' b' : Nat} (h : e = BitVec.ofNat w (a * X + b * Q)) (h' : f = BitVec.ofNat w (a' * X + b' * Q)) :
    e - f = BitVec.ofNat w ((a + (2 ^ w - 1) * a') * X + (b + (2 ^ w - 1) * b') * Q) := by
  rw [h, h', less]
  congr 1
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.add_add_add_comm]

theorem lin_mul {e y : BitVec w} {a b k : Nat} (h : e = BitVec.ofNat w (a * X + b * Q)) (hy : y.toNat = k) :
    e * y = BitVec.ofNat w (a * k * X + b * k * Q) := by
  have hy : y = BitVec.ofNat w k := by rw [← hy, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [h, hy, ← BitVec.ofNat_mul, Nat.add_mul, Nat.mul_right_comm a X k, Nat.mul_right_comm b Q k]

theorem lin_mul' {e y : BitVec w} {a b k : Nat} (h : e = BitVec.ofNat w (a * X + b * Q)) (hy : y.toNat = k) :
    y * e = BitVec.ofNat w (a * k * X + b * k * Q) := by
  rw [BitVec.mul_comm]
  exact lin_mul h hy

theorem lin_shl {e : BitVec w} {a b : Nat} (k : Nat) (h : e = BitVec.ofNat w (a * X + b * Q)) :
    e <<< k = BitVec.ofNat w (a * 2 ^ k * X + b * 2 ^ k * Q) := by
  rw [h, Nat.mul_right_comm a _ X, Nat.mul_right_comm b _ Q, ← Nat.add_mul]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod]

theorem lin_def {v e : BitVec w} {k : BitVec w} (h : v = e) (p : e = k) : v = k := h.trans p

theorem fits {n : Nat} (x : BitVec n) (w : Nat) (h : n ≤ w) : x.toNat < 2 ^ w := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h)

theorem rest {r : BitVec w} {X d a b : Nat} (h : r = BitVec.ofNat w (a * X + b * (X / d))) (i j : Nat) (hX : X < 2 ^ w)
    (hc : 1 ≤ d ∧ a = 2 ^ w * i + 1 ∧ b + d = 2 ^ w * j) : r.toNat = X % d := by
  obtain ⟨hd, ha, hb⟩ := hc
  have hq := Nat.div_add_mod X d
  have hr := Nat.mod_le X d
  generalize X / d = q at *
  generalize X % d = r' at *
  have h1 : a * X = 2 ^ w * (i * X) + X := by rw [ha, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  have h2 : b * q + d * q = 2 ^ w * (j * q) := by rw [← Nat.add_mul, hb, Nat.mul_assoc]
  have h3 : a * X + b * q = 2 ^ w * (i * X + j * q) + r' := by
    rw [Nat.mul_add]
    omega
  rw [h, BitVec.toNat_ofNat, h3, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

end

theorem below {y m d s n : Nat} (hy : 1 ≤ y ∧ y ≤ 2 ^ (n - 1)) (h : 1 ≤ n ∧ n ≤ s ∧ 1 ≤ d ∧ 2 ^ s < m * d ∧ m * d ≤ 2 ^ s + 2 ^ (s - (n - 1))) :
    y / d * 2 ^ s < y * m ∧ y * m ≤ (y / d + 1) * 2 ^ s := by
  obtain ⟨h0, h1, h2, h4, h5⟩ := h
  have e := Nat.div_add_mod y d
  have hr := Nat.mod_lt y h2
  generalize y / d = q at *
  generalize y % d = r at *
  constructor
  · refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
    calc q * 2 ^ s * d = d * q * 2 ^ s := by rw [Nat.mul_right_comm, Nat.mul_comm q d]
      _ ≤ y * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
      _ < y * (m * d) := Nat.mul_lt_mul_of_pos_left h4 hy.1
      _ = y * m * d := by rw [Nat.mul_assoc]
  · refine Nat.le_of_mul_le_mul_right (c := d) ?_ h2
    have p : 2 ^ (n - 1) * 2 ^ (s - (n - 1)) = 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
    have a1 : y * 2 ^ (s - (n - 1)) ≤ 2 ^ s := by rw [← p]; exact Nat.mul_le_mul_right _ hy.2
    have a2 : y * m * d ≤ y * 2 ^ s + y * 2 ^ (s - (n - 1)) := by
      rw [Nat.mul_assoc, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ h5
    have a3 : y + 1 ≤ (q + 1) * d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q d]; omega
    have a4 := Nat.mul_le_mul_right (2 ^ s) a3
    rw [Nat.add_mul, Nat.one_mul] at a4
    calc y * m * d ≤ y * 2 ^ s + 2 ^ s := by omega
      _ ≤ (q + 1) * d * 2 ^ s := a4
      _ = (q + 1) * 2 ^ s * d := by rw [Nat.mul_right_comm]

theorem toward {X : Int} {m d s n : Nat} (hX : -((2 ^ (n - 1) : Nat) : Int) ≤ X ∧ X < ((2 ^ (n - 1) : Nat) : Int))
    (h : 1 ≤ n ∧ n ≤ s ∧ 1 ≤ d ∧ 2 ^ s < m * d ∧ m * d ≤ 2 ^ s + 2 ^ (s - (n - 1))) :
    X * (m : Int) / ((2 ^ s : Nat) : Int) = if X < 0 then X.tdiv d - 1 else X.tdiv d := by
  have hp : (0 : Int) < ((2 ^ s : Nat) : Int) := Int.natCast_pos.2 (Nat.two_pow_pos s)
  split
  · rename_i hn
    obtain ⟨y, hy⟩ : ∃ y : Nat, X = -(y : Int) := ⟨X.natAbs, by omega⟩
    subst hy
    have hb := below (y := y) (n := n) (by omega) h
    rw [Int.neg_tdiv, ← Int.ofNat_tdiv, Int.ediv_eq_iff_of_pos hp]
    generalize y / d = q at *
    generalize 2 ^ s = P at *
    have h1 : ((q * P : Nat) : Int) < ((y * m : Nat) : Int) := Int.ofNat_lt.2 hb.1
    have h2 : ((y * m : Nat) : Int) ≤ (((q + 1) * P : Nat) : Int) := Int.ofNat_le.2 hb.2
    rw [Nat.add_mul, Nat.one_mul] at h2
    rw [Int.sub_mul, Int.one_mul, Int.neg_mul, Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_mul]
    constructor <;> omega
  · rename_i hn
    obtain ⟨y, hy⟩ : ∃ y : Nat, X = (y : Int) := ⟨X.natAbs, by omega⟩
    subst hy
    rw [← Int.ofNat_tdiv, ← Int.natCast_mul, ← Int.natCast_ediv, over (n := n - 1) (by omega) ⟨by omega, h.2.2.1, Nat.le_of_lt h.2.2.2.1, h.2.2.2.2⟩]

section

variable {x : BitVec 32} {c : Int} {s : Nat}

theorem room (x : BitVec 32) : -2147483648 ≤ x.toInt ∧ x.toInt < 2147483648 := by
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  exact ⟨h1, h2⟩

theorem prod_abs (x : BitVec 32) {c : Int} {k : Nat} (h : c.natAbs ≤ k) : (x.toInt * c).natAbs ≤ 2147483648 * k := by
  have h1 := room x
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (by omega) h

theorem sof_mul (x : BitVec 32) (y : BitVec 64) (c : Int) (h : y.toInt = c) (hc : c.natAbs ≤ 4294967295) :
    (x.signExtend 64 * y).toInt = x.toInt * c / ((2 ^ 0 : Nat) : Int) := by
  have h1 := prod_abs x hc
  rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide), h, Nat.pow_zero, Int.natCast_one, Int.ediv_one]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem sof_mul' (x : BitVec 32) (y : BitVec 64) (c : Int) (h : y.toInt = c) (hc : c.natAbs ≤ 4294967295) :
    (y * x.signExtend 64).toInt = x.toInt * c / ((2 ^ 0 : Nat) : Int) := by
  rw [BitVec.mul_comm]
  exact sof_mul x y c h hc

theorem sof_def {w : Nat} {v e : BitVec w} {k : Int} (h : v = e) (p : e.toInt = k) : v.toInt = k := (congrArg BitVec.toInt h).trans p

theorem sof_shr {w : Nat} (e : BitVec w) (k t : Nat) (h : e.toInt = x.toInt * c / ((2 ^ s : Nat) : Int)) (ht : t = s + k) :
    (e.sshiftRight k).toInt = x.toInt * c / ((2 ^ t : Nat) : Int) := by
  subst ht
  rw [BitVec.toInt_sshiftRight, h, Int.shiftRight_eq_div_pow, Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_mul, ← Nat.pow_add]

theorem low_same (e : BitVec 64) (k : Nat) (h : k ≤ 32) : (e >>> k).setWidth 32 = (e.sshiftRight k).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight, decide_eq_true hi, decide_eq_false (by omega : ¬ 64 ≤ i),
    ite_eq_left (by omega : k + i < 64)]
  rfl

theorem low_int (e : BitVec 64) (h : -2147483648 ≤ e.toInt ∧ e.toInt < 2147483648) : (e.setWidth 32).toInt = e.toInt := by
  have h1 := e.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split at h <;> split <;> omega

theorem inside (x : BitVec 32) (hc : c.natAbs < 2 ^ s) : -2147483648 ≤ x.toInt * c / ((2 ^ s : Nat) : Int) ∧ x.toInt * c / ((2 ^ s : Nat) : Int) < 2147483648 := by
  have hp : (0 : Int) < ((2 ^ s : Nat) : Int) := Int.natCast_pos.2 (Nat.two_pow_pos s)
  have h1 := prod_abs x (Nat.le_refl c.natAbs)
  rw [Int.le_ediv_iff_mul_le hp, Int.ediv_lt_iff_lt_mul hp]
  generalize x.toInt * c = p at *
  generalize 2 ^ s = P at *
  generalize c.natAbs = a at *
  constructor <;> omega

theorem sof_low (e : BitVec 64) (h : e.toInt = x.toInt * c / ((2 ^ s : Nat) : Int)) (hc : c.natAbs < 2 ^ s) :
    (e.setWidth 32).toInt = x.toInt * c / ((2 ^ s : Nat) : Int) := by
  have h1 := inside x hc
  rw [← h] at h1
  rw [low_int e h1, h]

theorem sof_cut (e b : BitVec 64) (k t : Nat) (h : e.toInt = x.toInt * c / ((2 ^ s : Nat) : Int)) (hb : b = e >>> k) (hc : c.natAbs < 2 ^ t ∧ k ≤ 32 ∧ t = s + k) :
    (b.setWidth 32).toInt = x.toInt * c / ((2 ^ t : Nat) : Int) := by
  rw [hb, low_same e k hc.2.1]
  exact sof_low _ (sof_shr e k t h hc.2.2) hc.1

theorem sof_fix (e : BitVec 32) (c' : Int) (h : e.toInt = x.toInt * c / ((2 ^ 32 : Nat) : Int)) (hc : -4294967296 < c ∧ c < 0 ∧ c' = c + 4294967296) :
    (e + x).toInt = x.toInt * c' / ((2 ^ 32 : Nat) : Int) := by
  obtain ⟨h1, h2, rfl⟩ := hc
  have h3 : x.toInt * (c + 4294967296) / ((2 ^ 32 : Nat) : Int) = x.toInt * c / ((2 ^ 32 : Nat) : Int) + x.toInt := by
    rw [Int.mul_add]
    exact Int.add_mul_ediv_right _ _ (by decide)
  have h4 := inside (c := c + 4294967296) (s := 32) x (by omega)
  rw [h3] at h4 ⊢
  rw [BitVec.toInt_add, h]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem sof_fix' (e : BitVec 32) (c' : Int) (h : e.toInt = x.toInt * c / ((2 ^ 32 : Nat) : Int)) (hc : -4294967296 < c ∧ c < 0 ∧ c' = c + 4294967296) :
    (x + e).toInt = x.toInt * c' / ((2 ^ 32 : Nat) : Int) := by
  rw [BitVec.add_comm]
  exact sof_fix e c' h hc

def Neg (x : BitVec 32) (y : BitVec 32) : Prop := y.toInt = if x.toInt < 0 then 1 else 0

theorem neg_def {x v e : BitVec 32} (h : v = e) (p : Neg x e) : Neg x v := by
  rw [h]
  exact p

theorem top_bit {w : Nat} (hw : 1 < w) (e : BitVec w) : (e >>> (w - 1)).toNat = if e.toInt < 0 then 1 else 0 := by
  have h := e.isLt
  have h1 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hp := Nat.two_pow_pos (w - 1)
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond]
  generalize 2 ^ (w - 1) = P at *
  rw [h1] at h ⊢
  split
  · rw [ite_eq_right (by omega)]
    exact Nat.div_eq_of_lt (by omega)
  · rw [ite_eq_left (by omega)]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem sign_part (x : BitVec 32) (hc : 0 < c) : x.toInt * c / ((2 ^ s : Nat) : Int) < 0 ↔ x.toInt < 0 := by
  have hp : (0 : Int) < ((2 ^ s : Nat) : Int) := Int.natCast_pos.2 (Nat.two_pow_pos s)
  rw [Int.ediv_lt_iff_lt_mul hp, Int.zero_mul]
  constructor
  · intro h
    refine Int.not_le.1 fun h1 => ?_
    have := Int.mul_nonneg h1 (Int.le_of_lt hc)
    omega
  · exact fun h => Int.mul_neg_of_neg_of_pos h hc

theorem neg_one {b : BitVec 32} {P : Prop} [Decidable P] (h : b.toNat = if P then 1 else 0) : b.toInt = if P then 1 else 0 := by
  rw [BitVec.toInt_eq_toNat_cond, h]
  split <;> rfl

theorem neg_x (x : BitVec 32) : Neg x (x >>> 31) := neg_one (top_bit (by decide) x)

theorem neg_w (x e : BitVec 32) (h : e.toInt = x.toInt * c / ((2 ^ s : Nat) : Int)) (hc : 0 < c) : Neg x (e >>> 31) := by
  have h1 := neg_one (top_bit (by decide) e)
  simp only [h, sign_part x hc] at h1
  exact h1

theorem neg_low (x : BitVec 32) (e b : BitVec 64) (h : e.toInt = x.toInt * c / ((2 ^ s : Nat) : Int)) (hb : b = e >>> 63) (hc : 0 < c) : Neg x (b.setWidth 32) := by
  subst hb
  have h1 := top_bit (by decide) e
  simp only [h, sign_part x hc] at h1
  refine neg_one ?_
  rw [BitVec.toNat_setWidth, show e >>> 63 = e >>> (64 - 1) from rfl, h1]
  split <;> rfl

def All (x : BitVec 32) (y : BitVec 32) : Prop := y.toInt = if x.toInt < 0 then -1 else 0

theorem all_def {x v e : BitVec 32} (h : v = e) (p : All x e) : All x v := by
  rw [h]
  exact p

theorem all_x (x : BitVec 32) : All x (x.sshiftRight 31) := by
  have h := room x
  unfold All
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  split <;> omega

theorem all_w (x e : BitVec 32) (h : e.toInt = x.toInt * c / ((2 ^ s : Nat) : Int)) (hc : 0 < c) : All x (e.sshiftRight 31) := by
  have h1 := all_x e
  unfold All at h1 ⊢
  simp only [h, sign_part x hc] at h1
  exact h1

theorem tdiv_room (x : BitVec 32) (d : Nat) : (x.toInt.tdiv d).natAbs ≤ x.toInt.natAbs := by
  rw [Int.natAbs_tdiv]
  exact Nat.div_le_self _ _

theorem toward_w (x : BitVec 32) {m d : Nat} (h : 1 ≤ 32 ∧ 32 ≤ s ∧ 1 ≤ d ∧ 2 ^ s < m * d ∧ m * d ≤ 2 ^ s + 2 ^ (s - (32 - 1))) :
    x.toInt * (m : Int) / ((2 ^ s : Nat) : Int) = if x.toInt < 0 then x.toInt.tdiv d - 1 else x.toInt.tdiv d :=
  toward (n := 32) (room x) h

theorem tdiv_pos (x : BitVec 32) {d : Nat} (hd : 2 ≤ d) : -1073741824 ≤ x.toInt.tdiv d ∧ x.toInt.tdiv d ≤ 1073741824 := by
  have h := room x
  have h1 : (x.toInt.tdiv d).natAbs ≤ 1073741824 := by
    rw [Int.natAbs_tdiv, Int.natAbs_natCast]
    refine Nat.le_trans (Nat.div_le_div_left hd (by decide)) ?_
    omega
  omega

theorem squot_up (x e y : BitVec 32) (m d : Nat) (h : e.toInt = x.toInt * (m : Int) / ((2 ^ s : Nat) : Int)) (hy : Neg x y)
    (hc : 2 ≤ d ∧ 1 ≤ 32 ∧ 32 ≤ s ∧ 1 ≤ d ∧ 2 ^ s < m * d ∧ m * d ≤ 2 ^ s + 2 ^ (s - (32 - 1))) : (e + y).toInt = x.toInt.tdiv d := by
  have h1 := tdiv_pos x hc.1
  unfold Neg at hy
  rw [BitVec.toInt_add, h, toward_w x hc.2, hy]
  split
  · rw [Int.sub_add_cancel]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  · rw [Int.add_zero]
    exact Int.bmod_eq_of_le (by omega) (by omega)

theorem squot_up' (x e y : BitVec 32) (m d : Nat) (h : e.toInt = x.toInt * (m : Int) / ((2 ^ s : Nat) : Int)) (hy : Neg x y)
    (hc : 2 ≤ d ∧ 1 ≤ 32 ∧ 32 ≤ s ∧ 1 ≤ d ∧ 2 ^ s < m * d ∧ m * d ≤ 2 ^ s + 2 ^ (s - (32 - 1))) : (y + e).toInt = x.toInt.tdiv d := by
  rw [BitVec.add_comm]
  exact squot_up x e y m d h hy hc

theorem squot_less (x e y : BitVec 32) (m d : Nat) (h : e.toInt = x.toInt * (m : Int) / ((2 ^ s : Nat) : Int)) (hy : All x y)
    (hc : 2 ≤ d ∧ 1 ≤ 32 ∧ 32 ≤ s ∧ 1 ≤ d ∧ 2 ^ s < m * d ∧ m * d ≤ 2 ^ s + 2 ^ (s - (32 - 1))) : (e - y).toInt = x.toInt.tdiv d := by
  have h1 := tdiv_pos x hc.1
  unfold All at hy
  rw [BitVec.toInt_sub, h, toward_w x hc.2, hy]
  split
  · rw [show x.toInt.tdiv d - 1 - -1 = x.toInt.tdiv d by omega]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  · rw [Int.sub_zero]
    exact Int.bmod_eq_of_le (by omega) (by omega)

end

section

variable {w : Nat}

theorem sdiv_int (x y : BitVec w) (d : Nat) (h : y.toInt = d) (hc : 2 ≤ d ∧ 1 < w) : (sdiv x y).toInt = x.toInt.tdiv d := by
  obtain ⟨hd, hw⟩ := hc
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  have h4 : (2 : Int) ^ (w - 1) = ((2 ^ (w - 1) : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have h5 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hp := Nat.two_pow_pos (w - 1)
  have h3 : (x.toInt.tdiv d).natAbs ≤ x.toInt.natAbs / 2 := by
    rw [Int.natAbs_tdiv, Int.natAbs_natCast]
    exact Nat.div_le_div_left hd (by decide)
  unfold sdiv
  rw [ite_eq_right (by rw [h, beq_iff_eq]; omega), BitVec.toInt_ofInt, h]
  rw [h4] at h1 h2
  generalize 2 ^ (w - 1) = P at *
  rw [h5]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem signed (x q : BitVec w) (d H F : Nat) (h : q.toInt = x.toInt.tdiv d) (hc : 1 < w ∧ H = 2 ^ (w - 1) ∧ F = 2 * H) :
    (x.toNat < H ∧ q.toNat = x.toNat / d) ∨ (H ≤ x.toNat ∧ q.toNat = (F - (F - x.toNat) / d) % F) := by
  obtain ⟨hw, rfl, rfl⟩ := hc
  have h5 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hx := x.isLt
  have hq := q.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, h5] at h
  rw [h5] at hx hq
  generalize 2 ^ (w - 1) = P at *
  rcases Nat.lt_or_ge x.toNat P with h1 | h1
  · refine .inl ⟨h1, ?_⟩
    rw [ite_eq_left (by omega : 2 * x.toNat < 2 * P), ← Int.ofNat_tdiv] at h
    have h2 := Nat.div_le_self x.toNat d
    generalize x.toNat / d = k at *
    split at h <;> omega
  · refine .inr ⟨h1, ?_⟩
    rw [ite_eq_right (by omega : ¬ 2 * x.toNat < 2 * P), show (x.toNat : Int) - ((2 * P : Nat) : Int) = -((2 * P - x.toNat : Nat) : Int) by omega, Int.neg_tdiv, ← Int.ofNat_tdiv] at h
    have h2 := Nat.div_le_self (2 * P - x.toNat) d
    generalize (2 * P - x.toNat) / d = k at *
    rcases Nat.eq_zero_or_pos k with rfl | h3
    · rw [Nat.sub_zero, Nat.mod_self]
      split at h <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      split at h <;> omega

end

end A64Safe.Recip
