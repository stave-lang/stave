import Lean
import A64Safe.Lead
import A64Safe.Band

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
    if o.isConstOf ``BitOp.clz then return #[same, .app (.const (if short then ``lead_w else ``lead_x) []) x]
    if o.isConstOf ``BitOp.rbit then return #[same, .app (.const (if short then ``turn_w else ``turn_x) []) x]
    return #[same]
  | (``BitVec.setWidth, #[_, v, x]) =>
    if !(x.isAppOfArity ``A64Run.evBit 3 && (x.getArg! 1).isConstOf ``Width.w && v.nat? == some 64) then return #[] else
    let t ← mkEq (← mkAppOptM ``BitVec.toNat #[some (mkNatLit 64), some e]) (← mkAppM ``BitVec.toNat #[x])
    return #[← mkExpectedTypeHint (.app (.const ``wide_w []) x) t]
  | (``A64Run.umulh, #[x, y]) => return #[← mkAppM ``high_mul #[x, y]]
  | _ => return #[]

def limit : Nat := 60

def isBit (e : Expr) : Bool := e.isAppOfArity ``BitVec.getLsbD 3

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

macro "out_arith" : tactic => `(tactic| (out_bits; (try simp only [A64Safe.Arith.bit_iff, A64Safe.Arith.bit_no] at *); bv_omega))

end A64Safe.Arith
