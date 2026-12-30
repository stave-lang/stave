import Lean
import A64Safe.Lead
import A64Safe.Band
import A64Safe.Recip

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Arith

open A64 A64Run

theorem nat_or_and (a : Nat) : ∀ b : Nat, (a ||| b) + (a &&& b) = a + b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp
    · have h1 := ih (a / 2) (by omega) (b / 2)
      rw [← Nat.or_div_two, ← Nat.and_div_two] at h1
      have h2 : (a ||| b) % 2 + (a &&& b) % 2 = a % 2 + b % 2 := by
        rw [Nat.or_mod_two, Nat.and_mod_two_pow (n := 1)]
        rcases Nat.mod_two_eq_zero_or_one a with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one b with h4 | h4 <;> simp [h3, h4]
      omega

theorem nat_xor_and (a : Nat) : ∀ b : Nat, (a ^^^ b) + 2 * (a &&& b) = a + b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp
    · have h1 := ih (a / 2) (by omega) (b / 2)
      rw [← Nat.xor_div_two, ← Nat.and_div_two] at h1
      have h2 : (a ^^^ b) % 2 + 2 * ((a &&& b) % 2) = a % 2 + b % 2 := by
        rw [Nat.xor_mod_two_pow (n := 1), Nat.and_mod_two_pow (n := 1)]
        rcases Nat.mod_two_eq_zero_or_one a with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one b with h4 | h4 <;> simp [h3, h4]
      omega

section

variable {w : Nat}

theorem and_le (x y : BitVec w) : (x &&& y).toNat ≤ x.toNat ∧ (x &&& y).toNat ≤ y.toNat := by
  rw [BitVec.toNat_and]
  exact ⟨Nat.and_le_left, Nat.and_le_right⟩

theorem and_num (x y : BitVec w) (t k p q : Nat) (h : y.toNat = 2 ^ t * (2 ^ k - 1) ∧ p = 2 ^ t ∧ q = 2 ^ k) :
    (x &&& y).toNat = p * (x.toNat / p % q) := by
  obtain ⟨h, rfl, rfl⟩ := h
  rw [BitVec.toNat_and, h, nat_band]

theorem and_num' (x y : BitVec w) (t k p q : Nat) (h : y.toNat = 2 ^ t * (2 ^ k - 1) ∧ p = 2 ^ t ∧ q = 2 ^ k) :
    (y &&& x).toNat = p * (x.toNat / p % q) := by
  rw [BitVec.and_comm]
  exact and_num x y t k p q h

theorem or_sum (x y : BitVec w) : (x ||| y).toNat + (x &&& y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_and]
  exact nat_or_and _ _

theorem xor_sum (x y : BitVec w) : (x ^^^ y).toNat + 2 * (x &&& y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_xor, BitVec.toNat_and]
  exact nat_xor_and _ _

theorem halves (h : 0 < w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  rw [← Nat.pow_succ']
  congr 1
  omega

theorem sign_or (x : BitVec w) (s H : Nat) (h : s + 1 = w ∧ H = 2 ^ (w - 1)) :
    (x.toNat < H ∧ x.sshiftRight s = 0#w) ∨ (H ≤ x.toNat ∧ x.sshiftRight s = BitVec.allOnes w) := by
  obtain ⟨hs, rfl⟩ := h
  have h0 := x.isLt
  have h1 := halves (w := w) (by omega)
  have hs2 : 2 ^ s = 2 ^ (w - 1) := by congr 1; omega
  rcases Nat.lt_or_ge x.toNat (2 ^ (w - 1)) with h | h
  · refine .inl ⟨h, ?_⟩
    have e : x.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.sshiftRight_eq_of_msb_false e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs2, Nat.div_eq_of_lt h]
    rfl
  · refine .inr ⟨h, ?_⟩
    have e : x.msb = true := by rw [BitVec.msb_eq_true_iff_two_mul_ge]; omega
    rw [BitVec.sshiftRight_eq_of_msb_true e]
    have e2 : ~~~x >>> s = 0#w := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs2, BitVec.toNat_not, Nat.div_eq_of_lt (by omega)]
      rfl
    rw [e2, BitVec.not_zero]

theorem and_sign (y z : BitVec w) (s H : Nat) (h : s + 1 = w ∧ H = 2 ^ (w - 1)) :
    (z.toNat < H ∧ (y &&& z.sshiftRight s).toNat = 0) ∨ (H ≤ z.toNat ∧ (y &&& z.sshiftRight s).toNat = y.toNat) := by
  rcases sign_or z s H h with ⟨h1, e⟩ | ⟨h1, e⟩
  · exact .inl ⟨h1, by rw [e, BitVec.and_zero]; rfl⟩
  · exact .inr ⟨h1, by rw [e, BitVec.and_allOnes]⟩

theorem and_sign' (y z : BitVec w) (s H : Nat) (h : s + 1 = w ∧ H = 2 ^ (w - 1)) :
    (z.toNat < H ∧ (z.sshiftRight s &&& y).toNat = 0) ∨ (H ≤ z.toNat ∧ (z.sshiftRight s &&& y).toNat = y.toNat) := by
  rw [BitVec.and_comm]
  exact and_sign y z s H h

theorem and_not_sign (y z : BitVec w) (s H : Nat) (h : s + 1 = w ∧ H = 2 ^ (w - 1)) :
    (z.toNat < H ∧ (y &&& ~~~(z.sshiftRight s)).toNat = y.toNat) ∨ (H ≤ z.toNat ∧ (y &&& ~~~(z.sshiftRight s)).toNat = 0) := by
  rcases sign_or z s H h with ⟨h1, e⟩ | ⟨h1, e⟩
  · exact .inl ⟨h1, by rw [e, BitVec.not_zero, BitVec.and_allOnes]⟩
  · exact .inr ⟨h1, by rw [e, BitVec.not_allOnes, BitVec.and_zero]; rfl⟩

theorem and_not_sign' (y z : BitVec w) (s H : Nat) (h : s + 1 = w ∧ H = 2 ^ (w - 1)) :
    (z.toNat < H ∧ (~~~(z.sshiftRight s) &&& y).toNat = y.toNat) ∨ (H ≤ z.toNat ∧ (~~~(z.sshiftRight s) &&& y).toNat = 0) := by
  rw [BitVec.and_comm]
  exact and_not_sign y z s H h

theorem xor_sign (y z : BitVec w) (s H : Nat) (h : s + 1 = w ∧ H = 2 ^ (w - 1)) :
    (z.toNat < H ∧ (y ^^^ z.sshiftRight s).toNat = y.toNat) ∨ (H ≤ z.toNat ∧ (y ^^^ z.sshiftRight s).toNat + y.toNat + 1 = 2 * H) := by
  have h2 := halves (w := w) (by omega)
  have hy := y.isLt
  rcases sign_or z s H h with ⟨h1, e⟩ | ⟨h1, e⟩
  · exact .inl ⟨h1, by rw [e, BitVec.xor_zero]⟩
  · refine .inr ⟨h1, ?_⟩
    rw [e, BitVec.xor_allOnes, BitVec.toNat_not, h.2]
    omega

theorem xor_sign' (y z : BitVec w) (s H : Nat) (h : s + 1 = w ∧ H = 2 ^ (w - 1)) :
    (z.toNat < H ∧ (z.sshiftRight s ^^^ y).toNat = y.toNat) ∨ (H ≤ z.toNat ∧ (z.sshiftRight s ^^^ y).toNat + y.toNat + 1 = 2 * H) := by
  rw [BitVec.xor_comm]
  exact xor_sign y z s H h

theorem sar (x : BitVec w) (s p q H : Nat) (h : s < w ∧ p = 2 ^ s ∧ q + 2 ^ (w - s) = 2 ^ w ∧ H = 2 ^ (w - 1)) :
    (x.toNat < H ∧ (x.sshiftRight s).toNat = x.toNat / p) ∨ (H ≤ x.toNat ∧ (x.sshiftRight s).toNat = x.toNat / p + q) := by
  obtain ⟨hs, rfl, hq, rfl⟩ := h
  have h0 := x.isLt
  have h1 := halves (w := w) (by omega)
  rcases Nat.lt_or_ge x.toNat (2 ^ (w - 1)) with h | h
  · refine .inl ⟨h, ?_⟩
    have e : x.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
    rw [BitVec.sshiftRight_eq_of_msb_false e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  · refine .inr ⟨h, ?_⟩
    have e : x.msb = true := by rw [BitVec.msb_eq_true_iff_two_mul_ge]; omega
    rw [BitVec.sshiftRight_eq_of_msb_true e, BitVec.toNat_not, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_not]
    have h2 : 2 ^ w = 2 ^ s * 2 ^ (w - s) := by rw [← Nat.pow_add]; congr 1; omega
    have h3 := Nat.div_add_mod x.toNat (2 ^ s)
    have h4 := Nat.mod_lt x.toNat (Nat.two_pow_pos s)
    have h5 : x.toNat / 2 ^ s < 2 ^ (w - s) := Nat.div_lt_of_lt_mul (by rw [← h2]; exact h0)
    have h6 : (2 ^ w - 1 - x.toNat) / 2 ^ s = 2 ^ (w - s) - 1 - x.toNat / 2 ^ s := by
      generalize x.toNat / 2 ^ s = a at *
      obtain ⟨b, hb⟩ : ∃ b, 2 ^ (w - s) = a + 1 + b := ⟨2 ^ (w - s) - (a + 1), by omega⟩
      have h7 : 2 ^ s * 2 ^ (w - s) = 2 ^ s * a + 2 ^ s + 2 ^ s * b := by rw [hb, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have h8 : 2 ^ w - 1 - x.toNat = (2 ^ s - 1 - x.toNat % 2 ^ s) + 2 ^ s * b := by omega
      rw [h8, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt (by have := Nat.two_pow_pos s; omega)]
      omega
    rw [h6]
    generalize x.toNat / 2 ^ s = a at *
    generalize 2 ^ (w - s) = b at *
    clear h3 h2 h6
    omega

theorem sext (x : BitVec w) (v d H : Nat) (h : w ≤ v ∧ 1 ≤ w ∧ d + 2 ^ w = 2 ^ v ∧ H = 2 ^ (w - 1)) :
    (x.toNat < H ∧ (x.signExtend v).toNat = x.toNat) ∨ (H ≤ x.toNat ∧ (x.signExtend v).toNat = x.toNat + d) := by
  obtain ⟨hv, hw, hd, rfl⟩ := h
  have h0 := x.isLt
  have h1 := halves (w := w) (by omega)
  have h2 : (x.setWidth v).toNat = x.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h0 (by omega))
  rcases Nat.lt_or_ge x.toNat (2 ^ (w - 1)) with h | h
  · refine .inl ⟨h, ?_⟩
    have e : x.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
    rw [BitVec.toNat_signExtend, h2, e]
    rfl
  · refine .inr ⟨h, ?_⟩
    have e : x.msb = true := by rw [BitVec.msb_eq_true_iff_two_mul_ge]; omega
    rw [BitVec.toNat_signExtend, h2, e, ite_eq_left rfl]
    omega

theorem shr_le (x : BitVec w) (s : Nat) : (x >>> s).toNat ≤ x.toNat := by
  rw [BitVec.toNat_ushiftRight]
  exact Nat.shiftRight_le _ _

theorem div_le (x y : BitVec w) : (x / y).toNat ≤ x.toNat := by
  rw [BitVec.toNat_udiv]
  exact Nat.div_le_self _ _

theorem rem_lt (x y : BitVec w) : (0 < y.toNat → (x - x / y * y).toNat < y.toNat) ∧ (x - x / y * y).toNat ≤ x.toNat := by
  have h : x - x / y * y = x % y := by
    have h1 : (x / y * y).toNat = x.toNat / y.toNat * y.toNat := by
      rw [BitVec.toNat_mul, BitVec.toNat_udiv]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; exact Nat.div_mul_le_self _ _), h1, BitVec.toNat_umod]
    have := Nat.div_add_mod x.toNat y.toNat
    rw [Nat.mul_comm] at this
    omega
  rw [h, BitVec.toNat_umod]
  exact ⟨fun h => Nat.mod_lt _ h, Nat.mod_le _ _⟩

theorem rem_lt' (x y : BitVec w) : (0 < y.toNat → (x - y * (x / y)).toNat < y.toNat) ∧ (x - y * (x / y)).toNat ≤ x.toNat := by
  rw [BitVec.mul_comm]
  exact rem_lt x y

theorem bit_iff (x : BitVec w) (k : Nat) : (x.getLsbD k = true) = (x.toNat / 2 ^ k % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

theorem bit_no (x : BitVec w) (k : Nat) : (x.getLsbD k = false) = (x.toNat / 2 ^ k % 2 = 0) := by
  rw [← Bool.not_eq_true, bit_iff]
  exact propext (by omega)

end

theorem high_mul (x y : BitVec 64) : (umulh x y).toNat = x.toNat * y.toNat / 18446744073709551616 := by
  unfold umulh
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' x.isLt y.isLt))

theorem lead_w (x : BitVec 32) : (evBit .clz .w x : BitVec 32).toNat ≤ 32 ∧ (0 < x.toNat → (evBit .clz .w x : BitVec 32).toNat ≤ 31) := clz_bound .w x

theorem lead_x (x : BitVec 64) : (evBit .clz .x x : BitVec 64).toNat ≤ 64 ∧ (0 < x.toNat → (evBit .clz .x x : BitVec 64).toNat ≤ 63) := clz_bound .x x

theorem turn_w (x : BitVec 32) : 0 < x.toNat → 0 < (evBit .rbit .w x : BitVec 32).toNat := rbit_pos .w x

theorem turn_x (x : BitVec 64) : 0 < x.toNat → 0 < (evBit .rbit .x x : BitVec 64).toNat := rbit_pos .x x

theorem lead_low_w (x : BitVec 32) (k p l : Nat) (h : k ≤ 32 ∧ p = 2 ^ k ∧ l = 32 - k) : x.toNat < p → l ≤ (evBit .clz .w x : BitVec 32).toNat := by
  obtain ⟨h1, rfl, rfl⟩ := h
  exact fun h => clz_low .w x k h h1

theorem lead_low_x (x : BitVec 64) (k p l : Nat) (h : k ≤ 64 ∧ p = 2 ^ k ∧ l = 64 - k) : x.toNat < p → l ≤ (evBit .clz .x x : BitVec 64).toNat := by
  obtain ⟨h1, rfl, rfl⟩ := h
  exact fun h => clz_low .x x k h h1

theorem cut_of (x : BitVec 64) : (x.setWidth 32).toNat = x.toNat % 4294967296 := BitVec.toNat_setWidth 32 x

theorem over_add_w (x y : BitVec 32) : (x.saddOverflow y = true) = ((x.toNat < 2147483648 ∧ y.toNat < 2147483648 ∧ 2147483648 ≤ x.toNat + y.toNat) ∨
    (2147483648 ≤ x.toNat ∧ 2147483648 ≤ y.toNat ∧ x.toNat + y.toNat < 6442450944)) := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
  refine propext ?_
  split <;> split <;> omega

theorem over_add_x (x y : BitVec 64) : (x.saddOverflow y = true) = ((x.toNat < 9223372036854775808 ∧ y.toNat < 9223372036854775808 ∧ 9223372036854775808 ≤ x.toNat + y.toNat) ∨
    (9223372036854775808 ≤ x.toNat ∧ 9223372036854775808 ≤ y.toNat ∧ x.toNat + y.toNat < 27670116110564327424)) := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
  refine propext ?_
  split <;> split <;> omega

theorem over_sub_w (x y : BitVec 32) : (x.ssubOverflow y = true) = ((x.toNat < 2147483648 ∧ 2147483648 ≤ y.toNat ∧ y.toNat ≤ x.toNat + 2147483648) ∨
    (2147483648 ≤ x.toNat ∧ y.toNat < 2147483648 ∧ x.toNat < y.toNat + 2147483648)) := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
  refine propext ?_
  split <;> split <;> omega

theorem over_sub_x (x y : BitVec 64) : (x.ssubOverflow y = true) = ((x.toNat < 9223372036854775808 ∧ 9223372036854775808 ≤ y.toNat ∧ y.toNat ≤ x.toNat + 9223372036854775808) ∨
    (9223372036854775808 ≤ x.toNat ∧ y.toNat < 9223372036854775808 ∧ x.toNat < y.toNat + 9223372036854775808)) := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
  refine propext ?_
  split <;> split <;> omega

theorem over_add_no {w : Nat} (x y : BitVec w) : (x.saddOverflow y = false) = ¬ x.saddOverflow y = true := by
  cases x.saddOverflow y <;> simp

theorem over_sub_no {w : Nat} (x y : BitVec w) : (x.ssubOverflow y = false) = ¬ x.ssubOverflow y = true := by
  cases x.ssubOverflow y <;> simp

theorem same_w (x : BitVec Width.w.bits) : @BitVec.toNat 32 x = @BitVec.toNat Width.w.bits x := rfl

theorem same_x (x : BitVec Width.x.bits) : @BitVec.toNat 64 x = @BitVec.toNat Width.x.bits x := rfl

theorem wide_of (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

theorem wide_w (x : BitVec Width.w.bits) : (@BitVec.setWidth 32 64 x).toNat = @BitVec.toNat Width.w.bits x := wide_of x

theorem narrow {w : Nat} (x y : BitVec w) (n p : Nat) (h : p = 2 ^ n) :
    x.toNat < p ∧ y.toNat < p → (x ||| y).toNat < p ∧ (x ^^^ y).toNat < p := by
  subst h
  rw [BitVec.toNat_or, BitVec.toNat_xor]
  exact fun ⟨h1, h2⟩ => ⟨Nat.or_lt_two_pow h1 h2, Nat.xor_lt_two_pow h1 h2⟩

open Lean Meta Elab Tactic

def decided (f : Expr) : MetaM Expr := do
  match ← instantiateMVars (← inferType f) with
  | .forallE _ p _ _ => return .app f (← mkDecideProof p)
  | _ => throwError "no side condition"

def bandLit (y : Expr) : MetaM (Option (Nat × Nat)) := do
  match ← getBitVecValue? y with
  | some ⟨_, v⟩ => return if isBand v.toNat then some (lowOf v.toNat, runOf v.toNat) else none
  | none => return none

def signOf (z : Expr) (w : Nat) : Option (Expr × Nat) :=
  match z.getAppFnArgs with
  | (``BitVec.sshiftRight, #[_, x, s]) => match s.nat? with
    | some s => if s + 1 == w then some (x, s) else none
    | none => none
  | _ => none

def flip (e : Expr) : Option Expr :=
  match e.getAppFnArgs with
  | (``Complement.complement, #[_, _, x]) => some x
  | _ => none

def andFacts (x y : Expr) (w : Nat) : MetaM (Array Expr) := do
  let half := mkNatLit (2 ^ (w - 1))
  let sign (n : Name) (y z : Expr) (s : Nat) : MetaM (Array Expr) := return #[← decided (← mkAppM n #[y, z, mkNatLit s, half])]
  if let some (t, k) ← bandLit y then
    return #[← decided (← mkAppM ``and_num #[x, y, mkNatLit t, mkNatLit k, mkNatLit (2 ^ t), mkNatLit (2 ^ k)])]
  if let some (t, k) ← bandLit x then
    return #[← decided (← mkAppM ``and_num' #[y, x, mkNatLit t, mkNatLit k, mkNatLit (2 ^ t), mkNatLit (2 ^ k)])]
  if let some (z, s) := signOf y w then return ← sign ``and_sign x z s
  if let some (z, s) := signOf x w then return ← sign ``and_sign' y z s
  if let some (z, s) := (flip y).bind (signOf · w) then return ← sign ``and_not_sign x z s
  if let some (z, s) := (flip x).bind (signOf · w) then return ← sign ``and_not_sign' y z s
  return #[← mkAppM ``and_le #[x, y]]

def narrows (x y : Expr) (w : Nat) : MetaM (Array Expr) :=
  ([1, 8, 16, 32, 63].filter (· < w)).toArray.mapM fun n => do decided (← mkAppM ``narrow #[x, y, mkNatLit n, mkNatLit (2 ^ n)])

def capOn (x t : Expr) : Option Nat := do
  let (a, b, more) ← match t.getAppFnArgs with
    | (``LT.lt, #[_, _, a, b]) => some (a, b, 0)
    | (``LE.le, #[_, _, a, b]) => some (a, b, 1)
    | _ => none
  if !(a.isAppOfArity ``BitVec.toNat 2 && a.appArg! == x) then none else
  return (← b.nat?) + more - 1

def topOf : Nat → Expr → MetaM Nat
  | 0, _ => return 64
  | f + 1, e => do
    if let some ⟨_, v⟩ ← getBitVecValue? e then return v.toNat.log2 + 1
    match e.getAppFnArgs with
    | (``BitVec.setWidth, #[w, v, x]) => match w.nat?, v.nat? with
      | some w, some v => return min (min w v) (← topOf f x)
      | _, _ => return 64
    | (``HShiftRight.hShiftRight, #[_, _, _, _, x, k]) => match k.nat? with
      | some k => return max 1 ((← topOf f x) - k)
      | none => topOf f x
    | (``HAnd.hAnd, #[_, _, _, _, x, y]) => return min (← topOf f x) (← topOf f y)
    | (``HOr.hOr, #[_, _, _, _, x, y]) | (``HXor.hXor, #[_, _, _, _, x, y]) => return max (← topOf f x) (← topOf f y)
    | _ =>
      let t ← instantiateMVars (← inferType e)
      match t.getAppFnArgs with
      | (``BitVec, #[w]) =>
        let top := (w.nat?).getD 64
        if !e.isFVar then return top else
        let mut low := top
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let t ← instantiateMVars d.type
          if let some c := capOn e t then low := min low (c.log2 + 1)
          else if let some (_, a, b) := t.eq? then
            if a == e && !b.isFVar then low := min low (← topOf f b)
        return low
      | _ => return 64

def leadLow (short : Bool) (x : Expr) : MetaM (Array Expr) := do
  let w := if short then 32 else 64
  let k ← topOf 6 x
  if k ≥ w then return #[] else
  return #[← decided (← mkAppM (if short then ``lead_low_w else ``lead_low_x) #[x, mkNatLit k, mkNatLit (2 ^ k), mkNatLit (w - k)])]

def factsOf (e : Expr) : MetaM (Array Expr) := do
  match e.getAppFnArgs with
  | (``HAnd.hAnd, #[t, _, _, _, x, y]) => match t.getAppFnArgs with
    | (``BitVec, #[w]) => match w.nat? with
      | some w => andFacts x y w
      | none => return #[]
    | _ => return #[]
  | (``HOr.hOr, #[t, _, _, _, x, y]) => match t.getAppFnArgs with
    | (``BitVec, #[w]) => match w.nat? with
      | some w => return (← andFacts x y w) ++ #[← mkAppM ``or_sum #[x, y], ← mkAppM ``and_le #[x, y]] ++ (← narrows x y w)
      | none => return #[]
    | _ => return #[]
  | (``HXor.hXor, #[t, _, _, _, x, y]) => match t.getAppFnArgs with
    | (``BitVec, #[w]) => match w.nat? with
      | some w =>
        let half := mkNatLit (2 ^ (w - 1))
        if let some (z, s) := signOf y w then return #[← decided (← mkAppM ``xor_sign #[x, z, mkNatLit s, half])]
        if let some (z, s) := signOf x w then return #[← decided (← mkAppM ``xor_sign' #[y, z, mkNatLit s, half])]
        return (← andFacts x y w) ++ #[← mkAppM ``xor_sum #[x, y], ← mkAppM ``and_le #[x, y]] ++ (← narrows x y w)
      | none => return #[]
    | _ => return #[]
  | (``BitVec.sshiftRight, #[w, x, s]) => match w.nat?, s.nat? with
    | some w, some s =>
      if s < w then return #[← decided (← mkAppM ``sar #[x, mkNatLit s, mkNatLit (2 ^ s), mkNatLit (2 ^ w - 2 ^ (w - s)), mkNatLit (2 ^ (w - 1))])] else return #[]
    | _, _ => return #[]
  | (``BitVec.signExtend, #[w, v, x]) => match w.nat?, v.nat? with
    | some w, some v => if 1 ≤ w && w ≤ v then return #[← decided (← mkAppM ``sext #[x, mkNatLit v, mkNatLit (2 ^ v - 2 ^ w), mkNatLit (2 ^ (w - 1))])] else return #[]
    | _, _ => return #[]
  | (``HShiftRight.hShiftRight, #[t, u, _, _, x, s]) =>
    if t.isAppOf ``BitVec && u.isConstOf ``Nat && s.nat?.isNone then return #[← mkAppM ``shr_le #[x, s]] else return #[]
  | (``HDiv.hDiv, #[t, _, _, _, x, y]) =>
    if t.isAppOf ``BitVec && (← getBitVecValue? y).isNone then return #[← mkAppM ``div_le #[x, y]] else return #[]
  | (``HSub.hSub, #[t, _, _, _, x, m]) =>
    if !t.isAppOf ``BitVec then return #[] else
    match m.getAppFnArgs with
    | (``HMul.hMul, #[_, _, _, _, a, b]) => match a.getAppFnArgs, b.getAppFnArgs with
      | (``HDiv.hDiv, #[_, _, _, _, x', y]), _ => if x' == x && y == b then return #[← mkAppM ``rem_lt #[x, y]] else return #[]
      | _, (``HDiv.hDiv, #[_, _, _, _, x', y]) => if x' == x && y == a then return #[← mkAppM ``rem_lt' #[x, y]] else return #[]
      | _, _ => return #[]
    | _ => return #[]
  | (``A64Run.evBit, #[o, w, x]) =>
    let short := w.isConstOf ``Width.w
    let same := .app (.const (if short then ``same_w else ``same_x) []) e
    if o.isConstOf ``BitOp.clz then return #[same, .app (.const (if short then ``lead_w else ``lead_x) []) x] ++ (← leadLow short x)
    if o.isConstOf ``BitOp.rbit then return #[same, .app (.const (if short then ``turn_w else ``turn_x) []) x]
    return #[same]
  | (``BitVec.setWidth, #[_, v, x]) =>
    if x.isAppOfArity ``A64Run.evBit 3 && (x.getArg! 1).isConstOf ``Width.x && v.nat? == some 32 then return #[.app (.const ``cut_of []) x] else
    if !(x.isAppOfArity ``A64Run.evBit 3 && (x.getArg! 1).isConstOf ``Width.w && v.nat? == some 64) then return #[] else
    let t ← mkEq (← mkAppOptM ``BitVec.toNat #[some (mkNatLit 64), some e]) (← mkAppM ``BitVec.toNat #[x])
    return #[← mkExpectedTypeHint (.app (.const ``wide_w []) x) t]
  | (``A64Run.umulh, #[x, y]) => return #[← mkAppM ``high_mul #[x, y]]
  | _ => return #[]

def limit : Nat := 60

def isBit (e : Expr) : Bool := e.isAppOfArity ``BitVec.getLsbD 3 || e.isAppOfArity ``BitVec.saddOverflow 3 || e.isAppOfArity ``BitVec.ssubOverflow 3

elab "out_bits" : tactic => withMainContext do
  let mut es := #[← instantiateMVars (← getMainTarget)]
  let mut ps := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if ← isProp t then
      es := es.push t
      if let some (u, a, b) := t.eq? then
        if a.isAppOfArity ``A64Run.evBit 3 || b.isAppOfArity ``A64Run.evBit 3 then
          let f := .app (.const ``BitVec.toNat []) (u.getArg! 0)
          ps := ps.push (← mkExpectedTypeHint (← mkCongrArg f d.toExpr) (← mkEq (.app f a) (.app f b)))
  let r ← IO.mkRef (#[] : Array Expr)
  for e in es do
    e.forEach fun x => do
      if x.isApp && !x.hasLooseBVars && !x.hasExprMVar then
        if !(← r.get).contains x then
          if isBit x || !(← factsOf x).isEmpty then r.modify (·.push x)
  let ts ← r.get
  if ts.isEmpty then throwError "omega could not prove the goal, and it holds no operation on bits"
  ps := ps ++ (← ts.flatMapM fun x => factsOf x)
  if ps.size > limit then throwError "omega could not prove the goal, and it holds too many operations on bits"
  for p in ps do
    let t ← instantiateMVars (← inferType p)
    liftMetaTactic fun g => do
      let (_, g) ← (← g.assert `bits t p).intro1P
      return [g]

structure Defs where
  all : Array (Expr × Expr × Expr)

def defsOf : MetaM Defs := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if let some (u, a, b) := t.eq? then
      if u.isAppOf ``BitVec && a.isFVar && !b.isFVar then out := out.push (a, b, d.toExpr)
  return ⟨out⟩

def Defs.at_ (D : Defs) (v : Expr) : Option (Expr × Expr) := if v.isFVar then (D.all.find? (·.1 == v)).map (·.2) else none

def peel (D : Defs) : Nat → Expr → MetaM (Expr × Expr)
  | 0, e => return (e, ← mkEqRefl e)
  | f + 1, e => match D.at_ e with
    | some (r, h) => do
      let (r', h') ← peel D f r
      return (r', ← mkEqTrans h h')
    | none => return (e, ← mkEqRefl e)

def constOf (D : Defs) : Nat → Expr → MetaM (Option ((w : Nat) × BitVec w × Expr))
  | 0, _ => return none
  | f + 1, e => do
    if let some ⟨w, v⟩ ← getBitVecValue? e then return some ⟨w, v, ← mkEqRefl e⟩
    if let some (r, h) := D.at_ e then
      let some ⟨w, v, h'⟩ ← constOf D f r | return none
      return some ⟨w, v, ← mkEqTrans h h'⟩
    let ext (n : Name) (v x : Expr) (op : (w : Nat) → BitVec w → (k : Nat) → BitVec k) : MetaM (Option ((w : Nat) × BitVec w × Expr)) := do
      let some k := v.nat? | return none
      let some ⟨w, c, h⟩ ← constOf D f x | return none
      let r := op w c k
      let g ← mkCongrArg (← mkAppOptM n #[some (mkNatLit w), some v]) h
      return some ⟨k, r, ← mkExpectedTypeHint g (← mkEq e (toExpr r))⟩
    match e.getAppFnArgs with
    | (``BitVec.setWidth, #[_, v, x]) => ext ``BitVec.setWidth v x fun _ c k => c.setWidth k
    | (``BitVec.signExtend, #[_, v, x]) => ext ``BitVec.signExtend v x fun _ c k => c.signExtend k
    | _ => return none

def natOf (D : Defs) (e : Expr) : MetaM (Option (Nat × Expr)) := do
  let some ⟨w, v, h⟩ ← constOf D 4 e | return none
  let g ← mkCongrArg (← mkAppOptM ``BitVec.toNat #[some (mkNatLit w)]) h
  return some (v.toNat, ← mkExpectedTypeHint g (← mkEq (← mkAppM ``BitVec.toNat #[e]) (mkNatLit v.toNat)))

def intE (c : Int) : MetaM Expr := do
  let k ← mkAppOptM ``Nat.cast #[some (.const ``Int []), none, some (mkNatLit c.natAbs)]
  if c < 0 then mkAppM ``Neg.neg #[k] else return k

def intOf (D : Defs) (e : Expr) : MetaM (Option (Int × Expr)) := do
  let some ⟨w, v, h⟩ ← constOf D 4 e | return none
  let g ← mkCongrArg (← mkAppOptM ``BitVec.toInt #[some (mkNatLit w)]) h
  return some (v.toInt, ← mkExpectedTypeHint g (← mkEq (← mkAppM ``BitVec.toInt #[e]) (← intE v.toInt)))

def widthOf (e : Expr) : MetaM (Option Nat) := do
  match (← instantiateMVars (← inferType e)).getAppFnArgs with
  | (``BitVec, #[w]) => return w.nat?
  | _ => return none

structure Part where
  n : Nat
  x : Expr
  m : Nat
  s : Nat
  pf : Expr

def grown (x : Expr) : Option Expr :=
  match x.getAppFnArgs with
  | (``BitVec.setWidth, #[w, v, y]) => if w.nat? == some 32 && v.nat? == some 64 then some y else none
  | _ => none

def signed? (x : Expr) : Option Expr :=
  match x.getAppFnArgs with
  | (``BitVec.signExtend, #[w, v, y]) => if w.nat? == some 32 && v.nat? == some 64 then some y else none
  | _ => none

def part (D : Defs) : Nat → Expr → MetaM (Option Part)
  | 0, _ => return none
  | f + 1, e => do
    if let some (r, h) := D.at_ e then
      let some t ← part D f r | return none
      return some { t with pf := ← mkAppM ``Recip.of_def #[h, t.pf] }
    match e.getAppFnArgs with
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      for (x, y, lem) in [(a, b, ``Recip.of_mul), (b, a, ``Recip.of_mul')] do
        if let some z := grown x then
          if let some (m, h) ← natOf D y then
            if 0 < m && m ≤ 2 ^ 32 then return some ⟨32, z, m, 0, ← decided (← mkAppM lem #[z, y, mkNatLit m, h])⟩
      return none
    | (``A64Run.umulh, #[a, b]) =>
      for (x, y, lem) in [(a, b, ``Recip.of_high), (b, a, ``Recip.of_high')] do
        if let some (m, h) ← natOf D y then
          if 0 < m then return some ⟨64, x, m, 64, ← mkAppM lem #[x, y, mkNatLit m, h]⟩
      return none
    | (``HShiftRight.hShiftRight, #[_, _, _, _, a, k]) =>
      let some k' := k.nat? | return none
      let some t ← part D f a | return none
      return some { t with s := t.s + k', pf := ← decided (← mkAppM ``Recip.of_shr #[a, k, mkNatLit (t.s + k'), t.pf]) }
    | (``BitVec.setWidth, #[_, v, a]) =>
      let some v' := v.nat? | return none
      let some t ← part D f a | return none
      if !(t.n ≤ v' && t.m ≤ 2 ^ t.s) then return none
      return some { t with pf := ← decided (← mkAppM ``Recip.of_cast #[v, t.x, a, t.pf]) }
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      for (g, h, lem) in [(a, b, ``Recip.of_fix), (b, a, ``Recip.of_fix')] do
        let (g', hg) ← peel D 4 g
        let (``HShiftRight.hShiftRight, #[_, _, _, _, u, k]) := g'.getAppFnArgs | continue
        if k.nat? != some 1 then continue
        let (u', hu) ← peel D 4 u
        let (``HSub.hSub, #[_, _, _, _, x, t']) := u'.getAppFnArgs | continue
        if t' != h then continue
        let some t ← part D f h | continue
        if t.x != x || t.s != t.n || (← widthOf e) != some t.n || t.m > 2 ^ t.n then continue
        return some { t with m := 2 ^ t.n + t.m, s := t.n + 1, pf := ← decided (← mkAppM lem #[x, h, u, g, mkNatLit (2 ^ t.n + t.m), mkNatLit (t.n + 1), t.pf, hu, hg]) }
      return none
    | _ => return none

structure Share where
  n : Nat
  x : Expr
  d : Nat
  pf : Expr

def nested (D : Defs) (e : Expr) (q : Share) : MetaM Share := do
  let (x, h) ← peel D 4 q.x
  let (``HShiftRight.hShiftRight, #[_, _, _, _, z, k]) := x.getAppFnArgs | return q
  let some k' := k.nat? | return q
  return { q with x := z, d := 2 ^ k' * q.d, pf := ← decided (← mkAppM ``Recip.quot_nest #[z, q.x, e, k, mkNatLit q.d, mkNatLit (2 ^ k' * q.d), h, q.pf]) }

def quotOf (D : Defs) : Nat → Expr → MetaM (Option Share)
  | 0, _ => return none
  | f + 1, e => do
    if let some t ← part D 12 e then
      let d := (2 ^ t.s + t.m - 1) / t.m
      if t.n ≤ t.s && 1 < d && 2 ^ t.s ≤ t.m * d && t.m * d ≤ 2 ^ t.s + 2 ^ (t.s - t.n) then
        return some (← nested D e ⟨t.n, t.x, d, ← decided (← mkAppM ``Recip.quot #[t.x, e, mkNatLit d, t.pf])⟩)
      return none
    if let some (r, h) := D.at_ e then
      let some q ← quotOf D f r | return none
      return some { q with pf := ← mkAppM ``Recip.of_def #[h, q.pf] }
    match e.getAppFnArgs with
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      let some w ← widthOf e | return none
      let some (d, h) ← natOf D b | return none
      if d ≤ 1 then return none
      return some ⟨w, a, d, ← mkAppM ``Recip.quot_div #[a, b, mkNatLit d, h]⟩
    | (``BitVec.setWidth, #[_, v, a]) =>
      let some v' := v.nat? | return none
      let some q ← quotOf D f a | return none
      if q.n > v' then return none
      return some { q with pf := ← decided (← mkAppM ``Recip.quot_wide #[v, q.x, a, mkNatLit q.d, q.pf]) }
    | _ => return none

def line (D : Defs) (q : Share) (X Q : Expr) : Nat → Expr → MetaM (Option (Nat × Nat × Expr))
  | 0, _ => return none
  | f + 1, e => do
    if e == q.x then return some (1, 0, ← mkAppM ``Recip.lin_x #[X, Q, ← mkEqRefl X])
    if grown e == some q.x then return some (1, 0, ← mkAppM ``Recip.lin_x #[X, Q, ← mkAppM ``wide_of #[q.x]])
    if let some t ← quotOf D 6 e then
      if t.x == q.x && t.d == q.d then return some (0, 1, ← mkAppM ``Recip.lin_q #[X, Q, t.pf])
    if let some (r, h) := D.at_ e then
      let some (a, b, p) ← line D q X Q f r | return none
      return some (a, b, ← mkAppM ``Recip.lin_def #[h, p])
    let some w ← widthOf e | return none
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, x, y]) =>
      let some (a, b, p) ← line D q X Q f x | return none
      let some (a', b', p') ← line D q X Q f y | return none
      return some (a + a', b + b', ← mkAppM ``Recip.lin_add #[p, p'])
    | (``HSub.hSub, #[_, _, _, _, x, y]) =>
      let some (a, b, p) ← line D q X Q f x | return none
      let some (a', b', p') ← line D q X Q f y | return none
      return some (a + (2 ^ w - 1) * a', b + (2 ^ w - 1) * b', ← mkAppM ``Recip.lin_sub #[p, p'])
    | (``HMul.hMul, #[_, _, _, _, x, y]) =>
      for (u, c, lem) in [(x, y, ``Recip.lin_mul), (y, x, ``Recip.lin_mul')] do
        if let some (k, h) ← natOf D c then
          let some (a, b, p) ← line D q X Q f u | return none
          return some (a * k, b * k, ← mkAppM lem #[p, h])
      return none
    | (``HShiftLeft.hShiftLeft, #[_, _, _, _, x, k]) =>
      let some k' := k.nat? | return none
      let some (a, b, p) ← line D q X Q f x | return none
      return some (a * 2 ^ k', b * 2 ^ k', ← mkAppM ``Recip.lin_shl #[k, p])
    | _ =>
      if let some (0, h) ← natOf D e then return some (0, 0, ← mkAppM ``Recip.lin_zero #[X, Q, h])
      return none

def restOf (D : Defs) (q : Share) (e : Expr) : MetaM (Option Expr) := do
  let some w ← widthOf e | return none
  if q.n > w then return none
  let X ← mkAppM ``BitVec.toNat #[q.x]
  let Q ← mkAppM ``HDiv.hDiv #[X, mkNatLit q.d]
  let some (a, b, p) ← line D q X Q 10 e | return none
  let N := 2 ^ w
  if a % N != 1 || (b + q.d) % N != 0 then return none
  return some (← decided (← mkAppM ``Recip.rest #[p, mkNatLit (a / N), mkNatLit ((b + q.d) / N), ← decided (← mkAppM ``Recip.fits #[q.x, mkNatLit w])]))

structure Turn where
  x : Expr
  c : Int
  s : Nat
  pf : Expr

def turn (D : Defs) : Nat → Expr → MetaM (Option Turn)
  | 0, _ => return none
  | f + 1, e => do
    if let some (r, h) := D.at_ e then
      let some t ← turn D f r | return none
      return some { t with pf := ← mkAppM ``Recip.sof_def #[h, t.pf] }
    match e.getAppFnArgs with
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      for (x, y, lem) in [(a, b, ``Recip.sof_mul), (b, a, ``Recip.sof_mul')] do
        if let some z := signed? x then
          if let some (c, h) ← intOf D y then
            if c != 0 && c.natAbs < 2 ^ 32 then return some ⟨z, c, 0, ← decided (← mkAppM lem #[z, y, ← intE c, h])⟩
      return none
    | (``BitVec.sshiftRight, #[_, a, k]) =>
      let some k' := k.nat? | return none
      let some t ← turn D f a | return none
      return some { t with s := t.s + k', pf := ← decided (← mkAppM ``Recip.sof_shr #[a, k, mkNatLit (t.s + k'), t.pf]) }
    | (``BitVec.setWidth, #[w, v, a]) =>
      if w.nat? != some 64 || v.nat? != some 32 then return none
      let (a', ha) ← peel D 4 a
      if let (``HShiftRight.hShiftRight, #[_, _, _, _, p, k]) := a'.getAppFnArgs then
        let some k' := k.nat? | return none
        let some t ← turn D f p | return none
        if !(k' ≤ 32 && t.c.natAbs < 2 ^ (t.s + k')) then return none
        return some { t with s := t.s + k', pf := ← decided (← mkAppM ``Recip.sof_cut #[p, a, k, mkNatLit (t.s + k'), t.pf, ha]) }
      let some t ← turn D f a | return none
      if t.c.natAbs ≥ 2 ^ t.s then return none
      return some { t with pf := ← decided (← mkAppM ``Recip.sof_low #[a, t.pf]) }
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      for (x, y, lem) in [(b, a, ``Recip.sof_fix), (a, b, ``Recip.sof_fix')] do
        if let some t ← turn D f y then
          if t.x == x && t.s == 32 && t.c < 0 && -4294967296 < t.c then
            return some { t with c := t.c + 4294967296, pf := ← decided (← mkAppM lem #[y, ← intE (t.c + 4294967296), t.pf]) }
      return none
    | _ => return none

def lowSign (D : Defs) (x : Expr) : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | f + 1, e => do
    if let some (r, h) := D.at_ e then
      let some p ← lowSign D x f r | return none
      return some (← mkAppM ``Recip.neg_def #[h, p])
    match e.getAppFnArgs with
    | (``HShiftRight.hShiftRight, #[_, _, _, _, a, k]) =>
      if k.nat? != some 31 then return none
      if a == x then return some (← mkAppM ``Recip.neg_x #[x])
      let some t ← turn D 8 a | return none
      if t.x != x || t.c ≤ 0 then return none
      return some (← decided (← mkAppM ``Recip.neg_w #[x, a, t.pf]))
    | (``BitVec.setWidth, #[_, _, a]) =>
      let (a', ha) ← peel D 4 a
      let (``HShiftRight.hShiftRight, #[_, _, _, _, p, k]) := a'.getAppFnArgs | return none
      if k.nat? != some 63 then return none
      let some t ← turn D 8 p | return none
      if t.x != x || t.c ≤ 0 then return none
      return some (← decided (← mkAppM ``Recip.neg_low #[x, p, a, t.pf, ha]))
    | _ => return none

def fullSign (D : Defs) (x : Expr) : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | f + 1, e => do
    if let some (r, h) := D.at_ e then
      let some p ← fullSign D x f r | return none
      return some (← mkAppM ``Recip.all_def #[h, p])
    match e.getAppFnArgs with
    | (``BitVec.sshiftRight, #[_, a, k]) =>
      if k.nat? != some 31 then return none
      if a == x then return some (← mkAppM ``Recip.all_x #[x])
      let some t ← turn D 8 a | return none
      if t.x != x || t.c ≤ 0 then return none
      return some (← decided (← mkAppM ``Recip.all_w #[x, a, t.pf]))
    | _ => return none

def signedQuot (D : Defs) : Nat → Expr → MetaM (Option (Nat × Expr × Nat × Expr))
  | 0, _ => return none
  | f + 1, e => do
    if let some (r, h) := D.at_ e then
      let some (w, x, d, p) ← signedQuot D f r | return none
      return some (w, x, d, ← mkAppM ``Recip.sof_def #[h, p])
    let some w ← widthOf e | return none
    let close (t : Turn) (y : Expr) (z : Expr) (h : Expr) (lem : Name) : MetaM (Option (Nat × Expr × Nat × Expr)) := do
      if t.c ≤ 0 then return none
      let m := t.c.natAbs
      let d := 2 ^ t.s / m + 1
      if !(2 ≤ d && 32 ≤ t.s && 2 ^ t.s < m * d && m * d ≤ 2 ^ t.s + 2 ^ (t.s - 31)) then return none
      return some (32, t.x, d, ← decided (← mkAppM lem #[t.x, y, z, mkNatLit m, mkNatLit d, t.pf, h]))
    match e.getAppFnArgs with
    | (``A64Run.sdiv, #[_, a, b]) =>
      let some (d, h) ← intOf D b | return none
      if d < 2 then return none
      return some (w, a, d.toNat, ← decided (← mkAppM ``Recip.sdiv_int #[a, b, mkNatLit d.toNat, h]))
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      if w != 32 then return none
      for (y, z, lem) in [(a, b, ``Recip.squot_up), (b, a, ``Recip.squot_up')] do
        if let some t ← turn D 12 y then
          if let some h ← lowSign D t.x 6 z then return ← close t y z h lem
      return none
    | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      if w != 32 then return none
      let some t ← turn D 12 a | return none
      let some h ← fullSign D t.x 6 b | return none
      close t a b h ``Recip.squot_less
    | _ => return none

def signedFact (D : Defs) (e : Expr) : MetaM (Option Expr) := do
  let some (w, x, d, p) ← signedQuot D 8 e | return none
  return some (← decided (← mkAppM ``Recip.signed #[x, e, mkNatLit d, mkNatLit (2 ^ (w - 1)), mkNatLit (2 ^ w), p]))

def wide? (e : Expr) : Bool :=
  (e.find? fun t => t.isAppOfArity ``HMul.hMul 6 || t.isAppOfArity ``A64Run.umulh 2 || t.isAppOfArity ``A64Run.sdiv 3 || t.isAppOfArity ``HDiv.hDiv 6).isSome

def tried {α : Type} (x : MetaM (Option α)) : MetaM (Option α) := do
  let s ← saveState
  try x catch _ =>
    s.restore
    return none

elab "out_recip" : tactic => withMainContext do
  let D ← defsOf
  let mut es := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if ← isProp t then es := es.push t
  if !es.any wide? then throwError "no division by a constant"
  let known := D.all.map (·.2.1)
  let r ← IO.mkRef (D.all.map (·.1))
  for e in es do
    e.forEach fun x => do
      if x.isApp && !x.hasLooseBVars && !x.hasExprMVar && !known.contains x then
        if [``HAdd.hAdd, ``HSub.hSub, ``HShiftRight.hShiftRight, ``A64Run.sdiv].any (x.isAppOf ·) then
          if !(← r.get).contains x then
            if (← instantiateMVars (← inferType x)).isAppOf ``BitVec then r.modify (·.push x)
  let ts ← r.get
  let mut ps : Array Expr := #[]
  let mut qs : Array Share := #[]
  let mut gone : Array FVarId := #[]
  for x in ts do
    let mut hit := false
    if let some q ← tried (quotOf D 8 x) then
      ps := ps.push q.pf
      hit := true
      if !qs.any (fun q' => q'.x == q.x && q'.d == q.d) then qs := qs.push q
    else if let some p ← tried (signedFact D x) then
      ps := ps.push p
      hit := true
    else if x.isFVar then
      hit := (← tried (part D 12 x)).isSome || (← tried (turn D 12 x)).isSome
    if hit then
      if let some (_, h) := D.at_ x then gone := gone.push h.fvarId!
  for x in ts do
    for q in qs do
      if let some p ← tried (restOf D q x) then
        ps := ps.push p
        if let some (_, h) := D.at_ x then gone := gone.push h.fvarId!
  if ps.isEmpty then throwError "no division by a constant"
  if ps.size > limit then throwError "too many divisions by a constant"
  for p in ps do
    let t ← instantiateMVars (← inferType p)
    liftMetaTactic fun g => do
      let (_, g) ← (← g.assert `part t p).intro1P
      return [g]
  liftMetaTactic fun g => do return [← g.tryClearMany gone]

macro "out_bits_omega" : tactic => `(tactic| (out_bits; (try simp only [A64Safe.Arith.bit_iff, A64Safe.Arith.bit_no, A64Safe.Arith.over_add_no, A64Safe.Arith.over_sub_no,
  A64Safe.Arith.over_add_w, A64Safe.Arith.over_add_x, A64Safe.Arith.over_sub_w, A64Safe.Arith.over_sub_x] at *) <;> bv_omega))

macro "out_arith" : tactic => `(tactic| first
  | (out_recip; first | bv_omega | out_bits_omega)
  | out_bits_omega)

end A64Safe.Arith
