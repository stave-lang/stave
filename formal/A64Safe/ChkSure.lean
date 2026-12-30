import A64Safe.ChkTidy

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Chk

open A64 A64Run

def shrD (D : Defs) : Nat → E → Option (Nat × Nat × Nat)
  | 0, _ => none
  | f + 1, e => match e with
    | .var .x j => match defAt D j with
      | some (.x, .val e) => shrD D f e
      | _ => none
    | .shi .lsr a k => (shrD D f a).map fun t => (t.1, t.2.1, t.2.2 + k)
    | .bin .mul (.var .w x) (.lit m) => if m < 2 ^ 32 then some (x, m, 0) else none
    | _ => none

def tall (t : Nat × Nat × Nat) : Bool := decide (32 ≤ t.2.2 ∧ t.2.1 < 2 ^ 32)

def shrW (D : Defs) : Nat → E → Option (Nat × Nat × Nat)
  | 0, _ => none
  | f + 1, e => match e with
    | .var .w j => match defAt D j with
      | some (.w, .val e) => shrW D f e
      | some (.x, .val _) => (shrD D f (.var .x j)).filter tall
      | _ => none
    | .var .x j => (shrD D f (.var .x j)).filter tall
    | .shi .lsr a k => (shrW D f a).map fun t => (t.1, t.2.1, t.2.2 + k)
    | _ => none

def coef (D : Defs) (q : Nat) : Nat → E → Option Nat
  | 0, _ => none
  | f + 1, e => match e with
    | .var .w j => if j = q then some 1 else match defAt D j with
      | some (.w, .val e) => coef D q f e
      | _ => none
    | .shi .lsl a k => (coef D q f a).map (· * 2 ^ k)
    | .bin .add a b => match coef D q f a, coef D q f b with
      | some x, some y => some (x + y)
      | _, _ => none
    | .bin .mul a (.lit c) => (coef D q f a).map (· * c)
    | _ => none

def leaf (D : Defs) : Nat → E → Option Nat
  | 0, _ => none
  | f + 1, e => match e with
    | .var .w j => match defAt D j with
      | some (.x, .val _) => some j
      | some (.w, .val e) => (leaf D f e).or (some j)
      | _ => none
    | .shi .lsl a _ | .bin .add a _ | .bin .mul a _ => leaf D f a
    | _ => none

def recipOk (m s d : Nat) : Bool := decide (32 ≤ s ∧ 1 ≤ d ∧ d < 2 ^ 32 ∧ 2 ^ s ≤ m * d ∧ m * d ≤ 2 ^ s + 2 ^ (s - 32))

def remC (D : Defs) (n x : Nat) (b : E) : Cnd := match leaf D 8 b with
  | none => .tt
  | some q => match shrW D 8 (.var .w q), coef D q 8 b with
    | some (x', m, s), some d => if x' = x ∧ recipOk m s d = true then .cmp .ule .w (.var .w n) (.lit (d - 1)) else .tt
    | _, _ => .tt

def sure (D : Defs) (n : Nat) (w : Width) : Rhs → Cnd
  | .val (.bin .sub (.var .w x) b) => if w = .w then remC D n x b else .tt
  | .val (.bin .and _ (.lit m)) =>
    let k := (m ^^^ (m - 1)).log2
    if 2 ^ k * (m / 2 ^ k) = m ∧ 0 < k ∧ k < w.bits then .cmp .eq w (.shi .lsl (.var w n) (w.bits - k)) (.lit 0) else .tt
  | _ => .tt

theorem recip {x m s d : Nat} (hx : x < 2 ^ 32) (h : recipOk m s d = true) : x * m / 2 ^ s = x / d := by
  obtain ⟨h1, h2, _, h4, h5⟩ := of_decide_eq_true h
  have e := Nat.div_add_mod x d
  have hr := Nat.mod_lt x h2
  generalize x / d = q at *
  generalize x % d = r at *
  refine Nat.div_eq_of_lt_le ?_ ?_
  · calc q * 2 ^ s ≤ q * (m * d) := Nat.mul_le_mul_left _ h4
      _ = d * q * m := by rw [Nat.mul_comm m d, ← Nat.mul_assoc, Nat.mul_comm q d]
      _ ≤ x * m := Nat.mul_le_mul_right _ (by omega)
  · refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
    have p : 2 ^ 32 * 2 ^ (s - 32) = 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
    have a1 : x * 2 ^ (s - 32) < 2 ^ s := by rw [← p]; exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    have a2 : x * m * d ≤ x * 2 ^ s + x * 2 ^ (s - 32) := by
      rw [Nat.mul_assoc, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ h5
    have a3 : x + 1 ≤ (q + 1) * d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q d]; omega
    have a4 := Nat.mul_le_mul_right (2 ^ s) a3
    rw [Nat.add_mul, Nat.one_mul] at a4
    calc x * m * d < x * 2 ^ s + 2 ^ s := by omega
      _ ≤ (q + 1) * d * 2 ^ s := a4
      _ = (q + 1) * 2 ^ s * d := by rw [Nat.mul_assoc, Nat.mul_comm d, ← Nat.mul_assoc]

theorem wide_w (i : Nat) (ρ : Env) : ((E.var .w i).ev ρ .x).toNat = ((E.var .w i).ev ρ .w).toNat := by
  show ((ρ i).at32.setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (ρ i).at32.isLt (by decide))]
  rfl

theorem shrD_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (f : Nat) : ∀ {e : E} {x m s : Nat}, shrD D f e = some (x, m, s) →
    (e.ev ρ .x).toNat = ((E.var .w x).ev ρ .w).toNat * m / 2 ^ s := by
  induction f with
  | zero => intro e x m s h1; cases h1
  | succ f ih =>
    intro e x m s h1
    unfold shrD at h1
    split at h1
    · split at h1
      · rename_i j e hd
        rw [var_def h hd]
        exact ih h1
      · cases h1
    · rename_i a k
      rw [Option.map_eq_some_iff] at h1
      obtain ⟨⟨x', m', s'⟩, h2, h3⟩ := h1
      cases h3
      show ((a.ev ρ .x) >>> k).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ih h2, Nat.div_div_eq_div_mul, Nat.pow_add]
    · rename_i x' m'
      split at h1
      · rename_i hm
        cases h1
        show (BitVec.mul ((E.var .w x).ev ρ .x) (BitVec.ofNat 64 m)).toNat = _
        have h2 := wide_w x ρ
        have h3 := ((E.var .w x).ev ρ .w).isLt
        have h4 : ((E.var .w x).ev ρ .w).toNat * m < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' h3 hm
        show (((E.var .w x).ev ρ .x).toNat * (BitVec.ofNat 64 m).toNat) % 2 ^ 64 = _
        rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := m) (by omega), Nat.mod_eq_of_lt (by omega), Nat.pow_zero, Nat.div_one]
      · cases h1
    · cases h1

theorem low_w (i : Nat) (ρ : Env) : ((E.var .w i).ev ρ .w).toNat = ((E.var .x i).ev ρ .x).toNat % 2 ^ 32 := by
  show ((ρ i).at32.setWidth 32).toNat = ((ρ i).at64.setWidth 64).toNat % 2 ^ 32
  cases ρ i with
  | w v => simp [Val.at32, Val.at64]; omega
  | x v => simp [Val.at32, Val.at64]

theorem tall_ok {x x' m s : Nat} (hx : x < 2 ^ 32) (h : tall (x', m, s) = true) : x * m / 2 ^ s < 2 ^ 32 := by
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  have h3 : x * m < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx h2
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  exact Nat.lt_of_lt_of_le h3 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h1))

theorem shrW_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (f : Nat) : ∀ {e : E} {x m s : Nat}, shrW D f e = some (x, m, s) →
    (e.ev ρ .w).toNat = ((E.var .w x).ev ρ .w).toNat * m / 2 ^ s := by
  have low (f j x m s : Nat) (h1 : (shrD D f (.var .x j)).filter tall = some (x, m, s)) :
      ((E.var .w j).ev ρ .w).toNat = ((E.var .w x).ev ρ .w).toNat * m / 2 ^ s := by
    rw [Option.filter_eq_some_iff] at h1
    have hx : ((E.var .w x).ev ρ .w).toNat < 2 ^ 32 := ((E.var .w x).ev ρ .w).isLt
    rw [low_w, shrD_ok h _ h1.1, Nat.mod_eq_of_lt (tall_ok hx h1.2)]
  induction f with
  | zero => intro e x m s h1; cases h1
  | succ f ih =>
    intro e x m s h1
    unfold shrW at h1
    split at h1
    · split at h1
      · rename_i j _ e hd
        rw [var_def h hd]
        exact ih h1
      · exact low _ _ _ _ _ h1
      · cases h1
    · rename_i j
      have := low _ _ _ _ _ h1
      rw [← this, low_w]
      show ((ρ j).at64.setWidth 32).toNat = ((ρ j).at64.setWidth 64).toNat % 2 ^ 32
      simp
    · rename_i a k
      rw [Option.map_eq_some_iff] at h1
      obtain ⟨⟨x', m', s'⟩, h2, h3⟩ := h1
      cases h3
      show ((a.ev ρ .w) >>> k).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ih h2, Nat.div_div_eq_div_mul, Nat.pow_add]
    · cases h1

theorem coef_ok {D : Defs} {ρ : Env} {n q : Nat} (h : DOn D ρ n) (f : Nat) : ∀ {e : E} {c : Nat}, coef D q f e = some c →
    (e.ev ρ .w).toNat = c * ((E.var .w q).ev ρ .w).toNat % 2 ^ 32 := by
  induction f with
  | zero => intro e c h1; cases h1
  | succ f ih =>
    intro e c h1
    unfold coef at h1
    split at h1
    · split at h1
      · rename_i j hj
        cases h1
        subst hj
        rw [Nat.one_mul, Nat.mod_eq_of_lt (show ((E.var .w j).ev ρ .w).toNat < 2 ^ 32 from ((E.var .w j).ev ρ .w).isLt)]
      · split at h1
        · rename_i j _ e hd
          rw [var_def h hd]
          exact ih h1
        · cases h1
    · rename_i a k
      rw [Option.map_eq_some_iff] at h1
      obtain ⟨c', h2, rfl⟩ := h1
      show ((a.ev ρ .w) <<< k).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ih h2, Nat.mul_right_comm]
      exact Nat.mod_mul_mod _ _ _
    · rename_i a b
      split at h1
      · rename_i x y h2 h3
        cases h1
        show (BitVec.add (a.ev ρ .w) (b.ev ρ .w)).toNat = _
        show ((a.ev ρ .w).toNat + (b.ev ρ .w).toNat) % 2 ^ 32 = _
        rw [ih h2, ih h3, ← Nat.add_mod, Nat.add_mul]
      · cases h1
    · rename_i a c'
      rw [Option.map_eq_some_iff] at h1
      obtain ⟨c'', h2, rfl⟩ := h1
      show ((a.ev ρ .w).toNat * (BitVec.ofNat 32 c').toNat) % 2 ^ 32 = _
      rw [ih h2, BitVec.toNat_ofNat, ← Nat.mul_mod, Nat.mul_right_comm]
    · cases h1

theorem remC_ok {D : Defs} {ρ : Env} {n x : Nat} {b : E} (h : DOn D ρ n) :
    (remC D n x b).ev (ρ.set n (Val.mk .w ((E.bin .sub (.var .w x) b).ev ρ .w))) = true := by
  unfold remC
  split
  · rfl
  · rename_i q _
    split
    · rename_i x' m s d h1 h2
      split
      · rename_i hc
        obtain ⟨rfl, hr⟩ := hc
        have e1 := shrW_ok h _ h1
        have e2 := coef_ok h _ h2
        have hx : ((E.var .w x').ev ρ .w).toNat < 2 ^ 32 := ((E.var .w x').ev ρ .w).isLt
        rw [recip hx hr] at e1
        have g1 : ((E.var .w x').ev ρ .w).toNat / d ≤ ((E.var .w x').ev ρ .w).toNat := Nat.div_le_self _ _
        have g2 := Nat.div_add_mod ((E.var .w x').ev ρ .w).toNat d
        obtain ⟨_, k1, k2, _, _⟩ := of_decide_eq_true hr
        have g3 := Nat.mod_lt ((E.var .w x').ev ρ .w).toNat k1
        rw [e1, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_div_le _ _) hx)] at e2
        show decide (((E.var .w n).ev (ρ.set n _) .w).toNat ≤ (BitVec.ofNat 32 (d - 1)).toNat) = true
        rw [mk_of_get, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine decide_eq_true ?_
        show ((E.var .w x').ev ρ .w - b.ev ρ .w).toNat ≤ d - 1
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e2]; exact Nat.mul_div_le _ _), e2]
        omega
      · rfl
    · rfl

theorem high_low {n k c : Nat} (hk : k < n) (a : BitVec n) : (a &&& BitVec.ofNat n (2 ^ k * c)) <<< (n - k) = 0#n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
  by_cases h : i < n - k
  · simp [h]
  · rw [Nat.testBit_two_pow_mul]
    simp [show ¬ i - (n - k) ≥ k by omega]

theorem sure_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (w : Width) (r : Rhs) : (sure D n w r).ev (ρ.set n (Val.mk w (r.ev ρ w))) = true := by
  unfold sure
  split
  · split
    · rename_i hw
      subst hw
      exact remC_ok h
    · rfl
  · rename_i a m
    dsimp only
    split
    · rename_i hc
      obtain ⟨h1, _, h3⟩ := hc
      generalize (m ^^^ (m - 1)).log2 = k at *
      show ((E.var w n).ev (ρ.set n _) w <<< (w.bits - k) == BitVec.ofNat w.bits 0) = true
      rw [mk_of_get, beq_iff_eq, ← h1]
      exact high_low h3 _
    · rfl
  · rfl

def highR (D : Defs) (w : Width) : Rhs → Rhs
  | .val (.bin .sub a (.var v i)) => match valOf D w (.var v i) with
    | .bin .and a' (.lit m) => match maskOf w m with
      | some k => if a' = a ∧ m + 1 = 2 ^ k ∧ k < w.bits then .val (.bin .and a (.lit (2 ^ w.bits - 2 ^ k))) else .val (.bin .sub a (.var v i))
      | none => .val (.bin .sub a (.var v i))
    | _ => .val (.bin .sub a (.var v i))
  | r => r

theorem high_part {n k : Nat} (hk : k < n) (a : BitVec n) : a &&& BitVec.ofNat n (2 ^ n - 2 ^ k) = a - (a &&& BitVec.ofNat n (2 ^ k - 1)) := by
  have h1 : a &&& BitVec.ofNat n (2 ^ n - 2 ^ k) = (a >>> k) <<< k := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h2 : 2 ^ n - 2 ^ k = 2 ^ k * (2 ^ (n - k) - 1) := by
      rw [Nat.mul_sub, ← Nat.pow_add, Nat.mul_one]
      congr 2; omega
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, h2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
    by_cases h : i < k
    · simp [h]; omega
    · have h3 : k + (i - k) = i := by omega
      have h4 : i - k < n - k := by omega
      simp [h, h3, h4, hi, Nat.le_of_not_lt h]
  have h5 : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by decide) hk
  have h6 := Nat.two_pow_pos k
  have h7 := a.isLt
  have h8 : (a &&& BitVec.ofNat n (2 ^ k - 1)).toNat = a.toNat % 2 ^ k := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ k - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod]
  have h9 := Nat.div_add_mod a.toNat (2 ^ k)
  have h10 := Nat.div_mul_le_self a.toNat (2 ^ k)
  rw [Nat.mul_comm] at h9
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h8]; exact Nat.mod_le _ _), h8, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem highR_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (w : Width) (r : Rhs) : (highR D w r).ev ρ w = r.ev ρ w := by
  unfold highR
  split
  · rename_i a v i
    split
    · rename_i a' m h1
      split
      · rename_i k _
        split
        · rename_i hc
          obtain ⟨rfl, h2, h3⟩ := hc
          have e1 := valOf_ok h w (.var v i)
          rw [h1] at e1
          show a'.ev ρ w &&& BitVec.ofNat w.bits (2 ^ w.bits - 2 ^ k) = a'.ev ρ w - (E.var v i).ev ρ w
          rw [← e1, high_part h3]
          show _ = a'.ev ρ w - (a'.ev ρ w &&& BitVec.ofNat w.bits m)
          rw [show m = 2 ^ k - 1 by omega]
        · rfl
      · rfl
    · rfl
  · rfl

def again (c d : Cnd) : Cnd × Cnd := if c = d then (.tt, .tt) else match c with
  | .cmp .ne _ (.var _ _) (.lit 0) => (c, .tt)
  | .cmp .eq _ (.var _ _) (.lit 0) => (.tt, .not c)
  | _ => (.tt, .tt)

theorem again_ok (ρ : Env) (c d : Cnd) : (c.ev ρ = true → (again c d).1.ev ρ = true) ∧ (c.ev ρ = false → (again c d).2.ev ρ = true) := by
  unfold again
  split
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · split
    · exact ⟨id, fun _ => rfl⟩
    · exact ⟨fun _ => rfl, fun h => by simp only [Cnd.ev] at h ⊢; rw [h]; rfl⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩

def expand (D : Defs) : Nat → Q → Q
  | _, .ret e => .ret e
  | n, .bind w r k => let r := highR D w (remR D w (sawR D (tidyR w r))); .bind w (maskR w r) (holdQ (sure D n w r) (expand (put D n w r) (n + 1) k))
  | n, .ite c t f => let c := tidyC c; let d := flush D (saw D (prod D c)); let e := again c d; branch d (holdQ e.1 (expand D n t)) (holdQ e.2 (expand D n f))
  | _, .jump h as => .jump h (maskA (tidyA as))
  | n, .callT w g as k => .callT w g (tidyA as) (expand D (n + 1) k)
  | n, .callP pc w g as k => .callP pc w g (tidyA as) (expand D (n + 1) k)
  | n, .load pc w z o k => .load pc w z (tidyE .x o) (expand D (n + 1) k)
  | n, .store pc w z o v k => .store pc w z (tidyE .x o) (tidyE w v) (expand D n k)
  | n, .loadN pc h z o k => .loadN pc h z (tidyE .x o) (expand D (n + 1) k)
  | n, .storeN pc h z o v k => .storeN pc h z (tidyE .x o) (tidyE .w v) (expand D n k)
  | n, .note pc c k => .note pc c (expand D n k)

variable {rw : Width} {sk : Nat → Bool} {C : Calls} {F : Nat → List Val → Mem → Out rw}

theorem expand_run (q : Q) : ∀ (D : Defs) (n : Nat) (ρ : Env) (m : Mem), DOn D ρ n → (expand D n q).run sk C F n ρ m = q.run sk C F n ρ m := by
  induction q with
  | ret e => exact fun D n ρ m h => rfl
  | bind w r k ih =>
    intro D n ρ m h
    have h1 : (highR D w (remR D w (sawR D (tidyR w r)))).ev ρ w = r.ev ρ w := by rw [highR_ok h, remR_ok h, sawR_ok h, tidyR_ev]
    simp only [expand, Q.run]
    rw [maskR_ok, holdQ_run (sure_ok h w _), ih _ _ _ _ (h.put w _), h1]
  | ite c t f iht ihf =>
    intro D n ρ m h
    simp only [expand, branch_run, flush_ok h, saw_ok h, prod_ok h, tidyC_ev, Q.run]
    have h1 := again_ok ρ (tidyC c) (flush D (saw D (prod D (tidyC c))))
    rw [tidyC_ev] at h1
    split
    · rename_i hc
      rw [holdQ_run (h1.1 hc), iht D n ρ m h]
    · rename_i hc
      rw [holdQ_run (h1.2 (Bool.eq_false_iff.2 hc)), ihf D n ρ m h]
  | jump h as => exact fun D n ρ m h => by simp only [expand, Q.run, maskA_ok, tidyA_ev]
  | callT w g as k ih => exact fun D n ρ m h => by simp only [expand, Q.run, tidyA_ev, ih _ _ _ _ (h.step _)]
  | callP pc w g as k ih =>
    intro D n ρ m h
    simp only [expand, Q.run, tidyA_ev]
    split
    · exact ih _ _ _ _ (h.step _)
    · rfl
  | load pc w z o k ih =>
    intro D n ρ m h
    simp only [expand, Q.run, tidyE_ev]
    split
    · exact ih _ _ _ _ (h.step _)
    · rfl
  | store pc w z o v k ih =>
    intro D n ρ m h
    simp only [expand, Q.run, tidyE_ev]
    split
    · exact ih _ _ _ _ h
    · rfl
  | loadN pc hf z o k ih =>
    intro D n ρ m h
    simp only [expand, Q.run, tidyE_ev]
    split
    · exact ih _ _ _ _ (h.step _)
    · rfl
  | storeN pc hf z o v k ih =>
    intro D n ρ m h
    simp only [expand, Q.run, tidyE_ev]
    split
    · exact ih _ _ _ _ h
    · rfl
  | note pc c k ih => exact fun D n ρ m h => by simp only [expand, Q.run, ih _ _ _ _ h]

end A64Safe.Chk
