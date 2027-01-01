import A64Safe.Span
import A64Safe.Mask

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

def ebelow (n : Nat) : E → Bool
  | .lit _ => true
  | .var _ i => decide (i < n)
  | .bin _ a b => ebelow n a && ebelow n b
  | .shi _ a _ => ebelow n a
  | .not a => ebelow n a
  | .low a => ebelow n a
  | .sx a => ebelow n a
  | .mulh _ a b => ebelow n a && ebelow n b
  | .bit _ a => ebelow n a

theorem ev_agree {n : Nat} {ρ ρ' : Env} (h : Agree n ρ' ρ) (e : E) : ebelow n e = true → ∀ w, e.ev ρ' w = e.ev ρ w := by
  induction e with
  | lit k => exact fun _ _ => rfl
  | var k i =>
    intro hb w
    simp only [ebelow, decide_eq_true_eq] at hb
    cases k <;> simp only [E.ev, h i hb]
  | bin o a b iha ihb =>
    intro hb w
    simp only [ebelow, Bool.and_eq_true] at hb
    simp only [E.ev, iha hb.1, ihb hb.2]
  | shi o a k ih => intro hb w; simp only [E.ev, ih hb]
  | not a ih => intro hb w; simp only [E.ev, ih hb]
  | low a ih => intro hb w; simp only [E.ev, ih hb]
  | sx a ih => intro hb w; simp only [E.ev, ih hb]
  | mulh s a b iha ihb =>
    intro hb w
    simp only [ebelow, Bool.and_eq_true] at hb
    cases s <;> simp only [E.ev, iha hb.1, ihb hb.2]
  | bit op a ih => intro hb w; simp only [E.ev, ih hb]

def cbelow (n : Nat) : Cnd → Bool
  | .tt => true
  | .ff => true
  | .cmp _ _ a b => ebelow n a && ebelow n b
  | .bit _ a _ => ebelow n a
  | .carry _ a b => ebelow n a && ebelow n b
  | .addOv _ a b => ebelow n a && ebelow n b
  | .subOv _ a b => ebelow n a && ebelow n b
  | .not c => cbelow n c
  | .and a b => cbelow n a && cbelow n b
  | .or a b => cbelow n a && cbelow n b

theorem cev_agree {n : Nat} {ρ ρ' : Env} (h : Agree n ρ' ρ) (c : Cnd) : cbelow n c = true → c.ev ρ' = c.ev ρ := by
  induction c with
  | tt => exact fun _ => rfl
  | ff => exact fun _ => rfl
  | bit w a k => intro hb; simp only [Cnd.ev, ev_agree h a hb]
  | not c ih => intro hb; simp only [Cnd.ev, ih hb]
  | and a b iha ihb =>
    intro hb; simp only [cbelow, Bool.and_eq_true] at hb; simp only [Cnd.ev, iha hb.1, ihb hb.2]
  | or a b iha ihb =>
    intro hb; simp only [cbelow, Bool.and_eq_true] at hb; simp only [Cnd.ev, iha hb.1, ihb hb.2]
  | _ w a b => intro hb; simp only [cbelow, Bool.and_eq_true] at hb; simp only [Cnd.ev, ev_agree h _ hb.1, ev_agree h _ hb.2]

def rbelow (n : Nat) : Rhs → Bool
  | .val e => ebelow n e
  | .sel c a b => cbelow n c && ebelow n a && ebelow n b

theorem rev_agree {n : Nat} {ρ ρ' : Env} (h : Agree n ρ' ρ) (r : Rhs) (hb : rbelow n r = true) (w : Width) : r.ev ρ' w = r.ev ρ w := by
  cases r with
  | val e => exact ev_agree h e hb w
  | sel c a b =>
    simp only [rbelow, Bool.and_eq_true] at hb
    simp only [Rhs.ev, cev_agree h c hb.1.1, ev_agree h a hb.1.2, ev_agree h b hb.2]

def absurd_ : Fact := ⟨.w, .num 0, 1, 0⟩

def mk (w : Width) (l : Option Lin) (lo hi : Nat) : List Fact :=
  if hi < lo then [absurd_] else match l with
    | some L => [⟨w, L.norm w, lo, hi⟩]
    | none => []

def dif (a b : AE) : Option Lin :=
  match a.l, b.l with
  | some x, some y => some (x.sub y)
  | _, _ => none

def AllOn (σ : Sub) (l : List Fact) : Prop := ∀ f ∈ l, f.on σ

theorem AllOn.app {σ : Sub} {a b : List Fact} (h1 : AllOn σ a) (h2 : AllOn σ b) : AllOn σ (a ++ b) := by
  intro f hf
  rcases List.mem_append.1 hf with h | h
  · exact h1 f h
  · exact h2 f h

theorem mk_on {w : Width} {l : Option Lin} {lo hi n : Nat} {σ : Sub} (hl : ∀ L, l = some L → n = nat w (L.val σ))
    (h1 : lo ≤ n) (h2 : n ≤ hi) : AllOn σ (mk w l lo hi) := by
  unfold mk
  rw [ite_eq_right (by omega)]
  intro f hf
  split at hf
  · rename_i L
    simp only [List.mem_singleton] at hf
    subst hf
    show _ ≤ nat w ((L.norm w).val σ) ∧ nat w ((L.norm w).val σ) ≤ _
    rw [nat_norm, ← hl L rfl]
    exact ⟨h1, h2⟩
  · cases hf

def order (w : Width) (s : Nat) (a b : AE) : List Fact :=
  mk w a.l a.r.1 (min a.r.2 (b.r.2 - s)) ++ (mk w b.l (max b.r.1 (a.r.1 + s)) b.r.2 ++
    mk w (dif b a) (max s (b.r.1 - a.r.2)) (b.r.2 - a.r.1))

variable {w : Width} {ρ : Env} {a b : AE} {x y : BitVec w.bits}

theorem lin_nat (h : a.on ρ w x) : ∀ L, a.l = some L → x.toNat = nat w (L.val (sig ρ)) := fun L e => congrArg _ (h.1 L e)

theorem dif_nat (ha : a.on ρ w x) (hb : b.on ρ w y) : ∀ L, dif a b = some L → (x - y).toNat = nat w (L.val (sig ρ)) := by
  intro L e
  unfold dif at e
  split at e
  · rename_i p q h1 h2
    cases e
    rw [Lin.val_sub, ha.1 _ h1, hb.1 _ h2]
    unfold nat
    rw [of64_sub]
  · cases e

theorem order_on (s : Nat) (ha : a.on ρ w x) (hb : b.on ρ w y) (h : x.toNat + s ≤ y.toNat) : AllOn (sig ρ) (order w s a b) := by
  have h1 := ha.2.1
  have h2 := ha.2.2
  have h3 := hb.2.1
  have h4 := hb.2.2
  have h5 : (y - x).toNat = y.toNat - x.toNat := BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
  exact .app (mk_on (lin_nat ha) h1 (by omega)) (.app (mk_on (lin_nat hb) (by omega) h4) (mk_on (dif_nat hb ha) (by omega) (by omega)))

def eqF (w : Width) (a b : AE) : List Fact :=
  let r := meet a.r b.r
  mk w a.l r.1 r.2 ++ (mk w b.l r.1 r.2 ++ mk w (dif a b) 0 0)

theorem eqF_on (ha : a.on ρ w x) (hb : b.on ρ w y) (h : x = y) : AllOn (sig ρ) (eqF w a b) := by
  subst h
  have h1 := meet_has ha.2 hb.2
  refine .app (mk_on (lin_nat ha) h1.1 h1.2) (.app (mk_on (lin_nat hb) h1.1 h1.2) (mk_on (dif_nat ha hb) ?_ ?_))
  · exact Nat.zero_le _
  · rw [BitVec.sub_self]; simp

def trim (w : Width) (a b : AE) : List Fact :=
  match isNum b with
  | some n => if a.r.1 = n then mk w a.l (n + 1) a.r.2 else if a.r.2 = n then mk w a.l a.r.1 (n - 1) else []
  | none => []

theorem trim_on (ha : a.on ρ w x) (hb : b.on ρ w y) (h : x ≠ y) : AllOn (sig ρ) (trim w a b) := by
  unfold trim
  split
  · rename_i n hn
    have h1 := num_eq hn hb
    have h2 : y.toNat = n := by
      unfold isNum at hn
      split at hn
      · cases hn; have := hb.2.1; have := hb.2.2; omega
      · cases hn
    have h3 : x.toNat ≠ n := fun e => h (BitVec.eq_of_toNat_eq (e.trans h2.symm))
    have h4 := ha.2.1
    have h5 := ha.2.2
    split
    · exact mk_on (lin_nat ha) (by omega) h5
    · split
      · exact mk_on (lin_nat ha) h4 (by omega)
      · intro f hf; cases hf
  · intro f hf; cases hf

def neF (w : Width) (a b : AE) : List Fact :=
  mk w (dif a b) 1 (2 ^ w.bits - 1) ++ (trim w a b ++ trim w b a)

theorem neF_on (ha : a.on ρ w x) (hb : b.on ρ w y) (h : x ≠ y) : AllOn (sig ρ) (neF w a b) := by
  refine .app (mk_on (dif_nat ha hb) ?_ (by have := (x - y).isLt; omega)) (.app (trim_on ha hb h) (trim_on hb ha fun e => h e.symm))
  rcases Nat.eq_zero_or_pos (x - y).toNat with h1 | h1
  · exfalso
    apply h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub] at h1
    have h2 := x.isLt
    have h3 := y.isLt
    rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h1 h2 h3 <;> omega
  · exact h1

def sgn (w : Width) (s : Nat) (a b : AE) : List Fact :=
  if a.r.2 < half w then order w s a ⟨b.l, (b.r.1, min b.r.2 (half w - 1))⟩
  else if half w ≤ a.r.1 ∧ half w ≤ b.r.1 then order w s a b
  else if b.r.2 = 0 ∧ s = 1 then mk w a.l (max a.r.1 (half w)) a.r.2
  else if b.r.1 = 2 ^ w.bits - 1 ∧ b.r.2 = 2 ^ w.bits - 1 then mk w a.l (max a.r.1 (half w)) (min a.r.2 (2 ^ w.bits - 1 - s))
  else if a.r.1 = 2 ^ w.bits - 1 ∧ a.r.2 = 2 ^ w.bits - 1 ∧ s = 1 then mk w b.l b.r.1 (min b.r.2 (half w - 1))
  else if a.r.1 = half w ∧ a.r.2 = half w ∧ s = 1 then trim w b a
  else if b.r.1 = half w ∧ b.r.2 = half w ∧ s = 1 then [absurd_]
  else []

theorem half_cases (w : Width) : (w.bits = 32 ∧ 2 ^ w.bits = 4294967296 ∧ half w = 2147483648) ∨
    (w.bits = 64 ∧ 2 ^ w.bits = 18446744073709551616 ∧ half w = 9223372036854775808) := by
  cases w
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr ⟨rfl, rfl, rfl⟩

theorem toInt_half (x : BitVec w.bits) : (x.toNat < half w ∧ x.toInt = x.toNat) ∨ (half w ≤ x.toNat ∧ x.toInt = x.toNat - (2 ^ w.bits : Nat)) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  rcases half_cases w with ⟨_, e, f⟩ | ⟨_, e, f⟩ <;> rw [e] at * <;> rw [f] <;> split <;> omega

theorem sgn_on (s : Nat) (ha : a.on ρ w x) (hb : b.on ρ w y) (h : x.toInt + s ≤ y.toInt) : AllOn (sig ρ) (sgn w s a b) := by
  unfold sgn
  have h1 := toInt_half x
  have h2 := toInt_half y
  have ha1 := ha.2.1
  have hb1 := hb.2.1
  have h3 := ha.2.2
  have h4 := hb.2.2
  have h5 := y.isLt
  have h6 := x.isLt
  have hh : half w * 2 = 2 ^ w.bits := by
    rcases half_cases w with ⟨_, e, f⟩ | ⟨_, e, f⟩ <;> rw [e, f]
  have hpos : 0 < half w := by cases w <;> decide
  split
  · rename_i hc
    refine order_on s ha (b := ⟨b.l, (b.r.1, min b.r.2 (half w - 1))⟩) (y := y) ⟨hb.1, hb1, ?_⟩ (by omega)
    show _ ≤ min _ _
    omega
  · split
    · exact order_on s ha hb (by omega)
    · split
      · exact mk_on (lin_nat ha) (by omega) h3
      · split
        · exact mk_on (lin_nat ha) (by omega) (by omega)
        · split
          · exact mk_on (lin_nat hb) hb1 (by omega)
          · split
            · exact trim_on hb ha (by intro e; subst e; omega)
            · split
              · exfalso; omega
              · intro f hf; cases hf

variable (M : List Nat) (A : Abs)

def parity (w : Width) (l : Option Lin) (t : Bool) : List Fact := match l with
  | none => []
  | some L => let v := if t then half w else 0; [⟨w, (L.scale (half w)).norm w, v, v⟩]

theorem parity_on {σ : Sub} {l : Option Lin} {t : Bool} {x : BitVec w.bits} (h : ∀ L, l = some L → x.toNat = nat w (L.val σ)) (e : x.getLsbD 0 = t) :
    AllOn σ (parity w l t) := by
  unfold parity
  split
  · intro f hf; cases hf
  · rename_i L
    intro f hf
    rw [List.mem_singleton] at hf
    subst hf
    have h1 := h L rfl
    have h2 : nat w (((L.scale (half w)).norm w).val σ) = half w * x.toNat % 2 ^ w.bits := by
      rw [nat_norm, Lin.val_scale, nat_mul, nat_ofNat, ← h1, Nat.mod_mul_mod]
    have h3 : x.toNat % 2 = if t then 1 else 0 := by
      have h4 : x.toNat.testBit 0 = t := e
      rw [Nat.testBit_zero] at h4
      subst h4
      by_cases h5 : x.toNat % 2 = 1
      · simp [h5]
      · simp [h5]; omega
    have h4 : nat w (((L.scale (half w)).norm w).val σ) = if t then half w else 0 := by
      rw [h2]
      cases t <;> rcases half_cases w with ⟨_, e1, f1⟩ | ⟨_, e1, f1⟩ <;> rw [e1, f1] <;> simp at h3 ⊢ <;> omega
    exact ⟨Nat.le_of_eq h4.symm, Nat.le_of_eq h4⟩

def learn : Cnd → Bool → List Fact
  | .tt, b => if b then [] else [absurd_]
  | .ff, b => if b then [absurd_] else []
  | .cmp o w a b, t =>
    let x := ae M A a w
    let y := ae M A b w
    match o, t with
    | .eq, true => eqF w x y
    | .eq, false => neF w x y
    | .ne, true => neF w x y
    | .ne, false => eqF w x y
    | .ult, true => order w 1 x y
    | .ult, false => order w 0 y x
    | .ule, true => order w 0 x y
    | .ule, false => order w 1 y x
    | .slt, true => sgn w 1 x y
    | .slt, false => sgn w 0 y x
    | .sle, true => sgn w 0 x y
    | .sle, false => sgn w 1 y x
  | .bit w a k, t =>
    let x := ae M A a w
    (if k = 0 then parity w x.l t else []) ++
    if t then (if k < w.bits then mk w x.l (max x.r.1 (2 ^ k)) x.r.2 else [absurd_])
    else if k + 1 = w.bits then mk w x.l x.r.1 (min x.r.2 (half w - 1)) else []
  | .not c, t => learn c (!t)
  | .and a b, true => learn a true ++ learn b true
  | .or a b, false => learn a false ++ learn b false
  | _, _ => []

variable {M A}

theorem learn_on {m : Mem} (h : A.on ρ m) (c : Cnd) : ∀ t, c.ev ρ = t → AllOn (sig ρ) (learn M A c t) := by
  have none_ : AllOn (sig ρ) [] := by intro f hf; cases hf
  induction c with
  | tt => intro t e; subst e; exact none_
  | ff => intro t e; subst e; exact none_
  | not c ih => intro t e; exact ih _ (by rw [← e]; simp [Cnd.ev])
  | and a b iha ihb =>
    intro t e
    cases t
    · exact none_
    · simp only [Cnd.ev, Bool.and_eq_true] at e
      exact .app (iha _ e.1) (ihb _ e.2)
  | or a b iha ihb =>
    intro t e
    cases t
    · simp only [Cnd.ev, Bool.or_eq_false_iff] at e
      exact .app (iha _ e.1) (ihb _ e.2)
    · exact none_
  | bit w a k =>
    intro t e
    have h1 := ae_on M h a w
    simp only [learn]
    refine .app ?_ ?_
    · split
      · rename_i hk
        subst hk
        exact parity_on (lin_nat h1) e
      · exact none_
    cases t
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i hk
        refine mk_on (lin_nat h1) h1.2.1 (Nat.le_min.2 ⟨h1.2.2, ?_⟩)
        have h2 : (a.ev ρ w).msb = false := by
          rw [BitVec.msb_eq_getLsbD_last, show w.bits - 1 = k by omega]
          exact e
        rw [BitVec.msb_eq_false_iff_two_mul_lt] at h2
        rcases half_cases w with ⟨_, e, f⟩ | ⟨_, e, f⟩ <;> rw [e] at h2 <;> rw [f] <;> omega
      · exact none_
    · simp only [ite_true]
      have hk : k < w.bits := BitVec.lt_of_getLsbD e
      rw [ite_eq_left hk]
      refine mk_on (lin_nat h1) (Nat.max_le.2 ⟨h1.2.1, ?_⟩) h1.2.2
      have h3 : (a.ev ρ w).toNat.testBit k = true := e
      exact Nat.ge_two_pow_of_testBit h3
  | cmp o w a b =>
    intro t e
    have h1 := ae_on M h a w
    have h2 := ae_on M h b w
    simp only [learn]
    simp only [Cnd.ev] at e
    cases o <;> cases t <;> simp only [evCmp] at e ⊢
    · exact neF_on h1 h2 (by simpa using e)
    · exact eqF_on h1 h2 (by simpa using e)
    · exact eqF_on h1 h2 (by simpa using e)
    · exact neF_on h1 h2 (by simpa using e)
    · exact order_on 0 h2 h1 (by simpa [BitVec.ult] using e)
    · exact order_on 1 h1 h2 (Nat.succ_le_of_lt (by simpa [BitVec.ult] using e))
    · exact order_on 1 h2 h1 (Nat.succ_le_of_lt (by simpa [BitVec.ule] using e))
    · exact order_on 0 h1 h2 (by simpa [BitVec.ule] using e)
    · exact sgn_on 0 h2 h1 (by simpa [BitVec.slt] using e)
    · exact sgn_on 1 h1 h2 (Int.add_one_le_of_lt (by simpa [BitVec.slt] using e))
    · exact sgn_on 1 h2 h1 (Int.add_one_le_of_lt (by simpa [BitVec.sle] using e))
    · exact sgn_on 0 h1 h2 (by simpa [BitVec.sle] using e)
  | carry w a b => intro t e; cases t <;> exact none_
  | addOv w a b => intro t e; cases t <;> exact none_
  | subOv w a b => intro t e; cases t <;> exact none_

def orders (M : List Nat) (A : Abs) : Cnd → Bool → List (Bool × Width × Lin × Lin)
  | .cmp o w a b, t =>
    let put (s : Bool) (a b : E) : List (Bool × Width × Lin × Lin) := match (ae M A a w).l, (ae M A b w).l with
      | some p, some q => [(s, w, p.norm w, q.norm w)]
      | _, _ => []
    match o, t with
    | .ult, true => put true a b
    | .ult, false => put false b a
    | .ule, true => put false a b
    | .ule, false => put true b a
    | .slt, true => if (ae M A a w).r.2 < half w ∨ (half w ≤ (ae M A a w).r.1 ∧ half w ≤ (ae M A b w).r.1) then put true a b else []
    | .slt, false => if (ae M A b w).r.2 < half w ∨ (half w ≤ (ae M A b w).r.1 ∧ half w ≤ (ae M A a w).r.1) then put false b a else []
    | .sle, true => if (ae M A a w).r.2 < half w ∨ (half w ≤ (ae M A a w).r.1 ∧ half w ≤ (ae M A b w).r.1) then put false a b else []
    | .sle, false => if (ae M A b w).r.2 < half w ∨ (half w ≤ (ae M A b w).r.1 ∧ half w ≤ (ae M A a w).r.1) then put true b a else []
    | .eq, true | .ne, false => put false a b ++ put false b a
    | _, _ => []
  | .not c, t => orders M A c (!t)
  | .and a b, true => orders M A a true ++ orders M A b true
  | .or a b, false => orders M A a false ++ orders M A b false
  | _, _ => []

def Holds (σ : Sub) (p : Bool × Width × Lin × Lin) : Prop :=
  nat p.2.1 (p.2.2.1.val σ) ≤ nat p.2.1 (p.2.2.2.val σ) ∧ (p.1 = true → nat p.2.1 (p.2.2.1.val σ) < nat p.2.1 (p.2.2.2.val σ))

theorem signed_up {x y : BitVec w.bits} (h : x.toNat < half w) : (x.slt y = true → x.toNat < y.toNat) ∧ (x.sle y = true → x.toNat ≤ y.toNat) := by
  have h1 := toInt_half x
  have h2 := toInt_half y
  have h3 := y.isLt
  simp only [BitVec.slt, BitVec.sle, decide_eq_true_eq]
  omega

theorem signed_neg {x y : BitVec w.bits} (hx : half w ≤ x.toNat) (hy : half w ≤ y.toNat) : (x.slt y = true → x.toNat < y.toNat) ∧ (x.sle y = true → x.toNat ≤ y.toNat) := by
  have h1 := toInt_half x
  have h2 := toInt_half y
  simp only [BitVec.slt, BitVec.sle, decide_eq_true_eq]
  omega

theorem orders_on {m : Mem} (h : A.on ρ m) (c : Cnd) : ∀ t, c.ev ρ = t → ∀ p ∈ orders M A c t, Holds (sig ρ) p := by
  have put (s : Bool) (w : Width) (a b : E) (h1 : (a.ev ρ w).toNat ≤ (b.ev ρ w).toNat) (h2 : s = true → (a.ev ρ w).toNat < (b.ev ρ w).toNat) :
      ∀ p ∈ (match (ae M A a w).l, (ae M A b w).l with
        | some p, some q => [(s, w, p.norm w, q.norm w)]
        | _, _ => [] : List (Bool × Width × Lin × Lin)), Holds (sig ρ) p := by
    intro p hp
    split at hp
    · rename_i P Q hP hQ
      rw [List.mem_singleton] at hp
      subst hp
      have h3 := lin_nat (ae_on M h a w) P hP
      have h4 := lin_nat (ae_on M h b w) Q hQ
      refine ⟨?_, fun hs => ?_⟩
      · simp only [nat_norm]; omega
      · have := h2 hs; simp only [nat_norm]; omega
    · cases hp
  induction c with
  | cmp o w a b =>
    intro t ht p hp
    by_cases ho : o = .slt ∨ o = .sle
    · have not_lt {x y : BitVec w.bits} (h : x.slt y = false) : y.sle x = true := by
        simp only [BitVec.slt, BitVec.sle, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega
      have not_le {x y : BitVec w.bits} (h : x.sle y = false) : y.slt x = true := by
        simp only [BitVec.slt, BitVec.sle, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega
      have ha := (ae_on M h a w).2
      have hb := (ae_on M h b w).2
      have sup {x y : BitVec w.bits} (h1 : x.toNat < half w ∨ (half w ≤ x.toNat ∧ half w ≤ y.toNat)) :
          (x.slt y = true → x.toNat < y.toNat) ∧ (x.sle y = true → x.toNat ≤ y.toNat) :=
        h1.elim signed_up fun h2 => signed_neg h2.1 h2.2
      rcases ho with rfl | rfl <;> cases t <;> simp only [orders] at hp <;> simp only [Cnd.ev, evCmp] at ht <;> split at hp <;>
        first
          | (cases hp; done)
          | rename_i hc
      · have := (sup (hc.imp (Nat.lt_of_le_of_lt hb.2) fun ⟨h1, h2⟩ => ⟨Nat.le_trans h1 hb.1, Nat.le_trans h2 ha.1⟩)).2 (not_lt ht)
        exact put _ w _ _ this (fun hs => by cases hs) p hp
      · have := (sup (hc.imp (Nat.lt_of_le_of_lt ha.2) fun ⟨h1, h2⟩ => ⟨Nat.le_trans h1 ha.1, Nat.le_trans h2 hb.1⟩)).1 ht
        exact put _ w _ _ (Nat.le_of_lt this) (fun _ => this) p hp
      · have := (sup (hc.imp (Nat.lt_of_le_of_lt hb.2) fun ⟨h1, h2⟩ => ⟨Nat.le_trans h1 hb.1, Nat.le_trans h2 ha.1⟩)).1 (not_le ht)
        exact put _ w _ _ (Nat.le_of_lt this) (fun _ => this) p hp
      · have := (sup (hc.imp (Nat.lt_of_le_of_lt ha.2) fun ⟨h1, h2⟩ => ⟨Nat.le_trans h1 ha.1, Nat.le_trans h2 hb.1⟩)).2 ht
        exact put _ w _ _ this (fun hs => by cases hs) p hp
    by_cases he : (o = .eq ∧ t = true) ∨ (o = .ne ∧ t = false)
    · have e : a.ev ρ w = b.ev ρ w := by
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [Cnd.ev, evCmp] using ht
      have e2 := congrArg BitVec.toNat e
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [orders] at hp <;> rcases List.mem_append.1 hp with hp | hp
      · exact put _ w _ _ (Nat.le_of_eq e2) (fun hs => by cases hs) p hp
      · exact put _ w _ _ (Nat.le_of_eq e2.symm) (fun hs => by cases hs) p hp
      · exact put _ w _ _ (Nat.le_of_eq e2) (fun hs => by cases hs) p hp
      · exact put _ w _ _ (Nat.le_of_eq e2.symm) (fun hs => by cases hs) p hp
    cases o <;> cases t <;> simp only [orders] at hp
    all_goals first
      | (exact absurd (.inl ⟨rfl, rfl⟩) he; done)
      | (exact absurd (.inr ⟨rfl, rfl⟩) he; done)
      | (cases hp; done)
      | (exact absurd (.inl rfl) ho; done)
      | (exact absurd (.inr rfl) ho; done)
      | skip
    all_goals
      simp only [Cnd.ev, evCmp, BitVec.ult, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not] at ht
      refine put _ w _ _ ?_ ?_ p hp
      · omega
      · intro hs; first | (cases hs; done) | omega
  | not c ih =>
    intro t ht p hp
    refine ih (!t) ?_ p hp
    simp only [Cnd.ev] at ht
    rw [← ht, Bool.not_not]
  | and a b iha ihb =>
    intro t ht p hp
    cases t with
    | false => cases hp
    | true =>
      simp only [Cnd.ev, Bool.and_eq_true] at ht
      exact (List.mem_append.1 hp).elim (iha true ht.1 p) (ihb true ht.2 p)
  | or a b iha ihb =>
    intro t ht p hp
    cases t with
    | true => cases hp
    | false =>
      simp only [Cnd.ev, Bool.or_eq_false_iff] at ht
      exact (List.mem_append.1 hp).elim (iha false ht.1 p) (ihb false ht.2 p)
  | _ => intro t ht p hp; cases t <;> cases hp

def clash (M : List Nat) (A : Abs) (p : Bool × Width × Lin × Lin) : Bool :=
  let back := (p.2.1, p.2.2.2, p.2.2.1)
  if p.1 then A.le.contains back || A.lt.contains back
  else A.lt.contains back && decide (1 ≤ (uses M p.2.1 p.2.2.1 A.fs (full p.2.1)).1)

theorem clash_no {m : Mem} (h : A.on ρ m) {p : Bool × Width × Lin × Lin} (hp : Holds (sig ρ) p) : clash M A p = false := by
  obtain ⟨s, w, P, Q⟩ := p
  obtain ⟨h1, h2⟩ := hp
  dsimp only at h1 h2
  rw [Bool.eq_false_iff]
  intro hc
  unfold clash at hc
  dsimp only at hc
  cases s with
  | true =>
    have h3 := h2 rfl
    rw [ite_eq_left rfl, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · have := h.le _ (List.contains_iff_mem.1 hc)
      dsimp only at this
      omega
    · have := h.lt _ (List.contains_iff_mem.1 hc)
      dsimp only at this
      omega
  | false =>
    rw [ite_eq_right Bool.false_ne_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    have h3 := h.lt _ (List.contains_iff_mem.1 hc.1)
    have h4 : Rng.has (uses M w P A.fs (full w)) (nat w (P.val (sig ρ))) := uses_has h.fs (full_lt (nat_lt w _))
    have h5 := h4.1
    have h6 := hc.2
    dsimp only at h3 h6
    omega

def tight (M : List Nat) (A : Abs) (f : Fact) : Fact :=
  let r := uses M f.w f.l A.fs (meet (f.lo, f.hi) (uses M f.w f.l A.fs (wide M A f.w f.l)))
  ⟨f.w, f.l, r.1, r.2⟩

theorem tight_on {m : Mem} (h : A.on ρ m) {f : Fact} (hf : f.on (sig ρ)) : (tight M A f).on (sig ρ) :=
  uses_has h.fs (meet_has hf (uses_has h.fs (wide_has h f.l)))

def gap (A : Abs) (s : Bool) (w : Width) (P Q : Lin) : Fact := ⟨w, (Q.sub P).norm w, if s then 1 else 0, (wide [] A w Q).2⟩

def chain (A : Abs) (p : Bool × Width × Lin × Lin) : List Fact :=
  A.le.filterMap fun q =>
    if q.1 = p.2.1 ∧ q.2.1 = p.2.2.2 then some (gap A p.1 p.2.1 p.2.2.1 q.2.2)
    else if q.1 = p.2.1 ∧ q.2.2 = p.2.2.1 then some (gap A p.1 p.2.1 q.2.1 p.2.2.2)
    else none

theorem gap_on {m : Mem} (h : A.on ρ m) {s : Bool} {w : Width} {P Q : Lin} (h1 : nat w (P.val (sig ρ)) ≤ nat w (Q.val (sig ρ)))
    (h2 : s = true → nat w (P.val (sig ρ)) < nat w (Q.val (sig ρ))) : (gap A s w P Q).on (sig ρ) := by
  have h3 := (wide_has (M := []) (w := w) h Q).2
  have h4 : nat w (Q.val (sig ρ)) = (nat w ((Q.sub P).val (sig ρ)) + nat w (P.val (sig ρ))) % 2 ^ w.bits := by
    rw [← nat_add, Lin.val_sub, BitVec.sub_add_cancel]
  have h5 := nat_lt w ((Q.sub P).val (sig ρ))
  have h6 := nat_lt w (Q.val (sig ρ))
  have h7 : nat w ((Q.sub P).val (sig ρ)) = nat w (Q.val (sig ρ)) - nat w (P.val (sig ρ)) := by
    rcases Nat.lt_or_ge (nat w ((Q.sub P).val (sig ρ)) + nat w (P.val (sig ρ))) (2 ^ w.bits) with h8 | h8
    · rw [Nat.mod_eq_of_lt h8] at h4; omega
    · rw [Nat.mod_eq_sub_mod h8, Nat.mod_eq_of_lt (by omega)] at h4; omega
  unfold gap Fact.on
  dsimp only
  rw [nat_norm, h7]
  refine ⟨?_, by omega⟩
  split
  · rename_i hs; have := h2 hs; omega
  · exact Nat.zero_le _

theorem chain_on {m : Mem} (h : A.on ρ m) {p : Bool × Width × Lin × Lin} (hp : Holds (sig ρ) p) : AllOn (sig ρ) (chain A p) := by
  intro f hf
  unfold chain at hf
  rw [List.mem_filterMap] at hf
  obtain ⟨q, hq, hf⟩ := hf
  have h1 := h.le q hq
  obtain ⟨s, w, P, Q⟩ := p
  obtain ⟨w', Q', R⟩ := q
  obtain ⟨p1, p2⟩ := hp
  dsimp only at h1 hf p1 p2
  split at hf
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hf
    exact gap_on h (Nat.le_trans p1 h1) (fun hs => Nat.lt_of_lt_of_le (p2 hs) h1)
  · split at hf
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases hf
      exact gap_on h (Nat.le_trans h1 p1) (fun hs => Nat.lt_of_le_of_lt h1 (p2 hs))
    · cases hf

def fresh (A : Abs) (fs : List Fact) : List Fact := fs.filter fun f => !A.fs.contains f

def newer (A : Abs) (os : List (Bool × Width × Lin × Lin)) : List (Bool × Width × Lin × Lin) :=
  os.filter fun p => !(if p.1 then A.lt.contains p.2 else A.le.contains p.2)

def light (A : Abs) (f : Fact) : Bool :=
  decide (f.hi < f.lo) || (let r := wide [] A f.w f.l; decide (f.hi < r.1) || decide (r.2 < f.lo)) || (decide (f.l.l.length = 2) && A.fs.any (against f))

def wrong (M : List Nat) (A : Abs) (f : Fact) : Bool := if M.contains 0 then light A f else off A f

theorem wrong_no {m : Mem} (h : A.on ρ m) {f : Fact} (hf : f.on (sig ρ)) : wrong M A f = false := by
  have h1 := off_no h hf
  unfold wrong
  split
  · unfold off at h1
    rw [Bool.or_eq_false_iff] at h1
    exact h1.1
  · exact h1

def suppose (M : List Nat) (A : Abs) (c : Cnd) (t : Bool) : Option Abs :=
  let fs := fresh A ((learn M A c t).map (tight M A))
  if fs.any (wrong M A) then none else
  let B := { A with fs := fs ++ A.fs }
  let os := newer A (orders M A c t)
  if os.any (fun p => clash M B p || (chain B p).any (wrong M B)) then none else
  some { B with lt := (os.filter (·.1)).map (·.2) ++ B.lt, le := os.map (·.2) ++ B.le }

theorem suppose_on {m : Mem} (h : A.on ρ m) {c : Cnd} {t : Bool} (e : c.ev ρ = t) : ∃ A', suppose M A c t = some A' ∧ A'.on ρ m := by
  have h1 : AllOn (sig ρ) (fresh A ((learn M A c t).map (tight M A))) := fun f hf => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hf).1
    exact tight_on h (learn_on (M := M) h c t e g hg)
  have h0 : ∀ p ∈ newer A (orders M A c t), Holds (sig ρ) p := fun p hp => orders_on (M := M) h c t e p (List.mem_filter.1 hp).1
  have hB : ({ A with fs := fresh A ((learn M A c t).map (tight M A)) ++ A.fs } : Abs).on ρ m := ⟨h.vs, AllOn.app h1 h.fs, h.z, h.ds, h.up, h.lt, h.le, h.bit⟩
  unfold suppose
  dsimp only
  rw [ite_eq_right, ite_eq_right]
  · refine ⟨_, rfl, hB.vs, hB.fs, hB.z, hB.ds, hB.up, fun p hp => ?_, fun p hp => ?_, hB.bit⟩
    · rcases List.mem_append.1 hp with hp | hp
      · rw [List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        rw [List.mem_filter] at hq
        exact .inr ((h0 q hq.1).2 hq.2)
      · exact hB.lt p hp
    · rcases List.mem_append.1 hp with hp | hp
      · rw [List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        exact (h0 q hq).1
      · exact hB.le p hp
  · intro h2
    rw [List.any_eq_true] at h2
    obtain ⟨p, h3, h4⟩ := h2
    rw [clash_no hB (h0 p h3), Bool.false_or, List.any_eq_true] at h4
    obtain ⟨f, h5, h6⟩ := h4
    rw [wrong_no hB (chain_on hB (h0 p h3) f h5)] at h6
    cases h6
  · intro h2
    rw [List.any_eq_true] at h2
    obtain ⟨f, h3, h4⟩ := h2
    rw [wrong_no h (h1 f h3)] at h4
    cases h4

def dead (M : List Nat) (A : Abs) : Cnd → Bool → Bool
  | .not c, t => dead M A c (!t)
  | .or a b, true => dead M A a true && dead M A b true
  | .and a b, false => dead M A a false && dead M A b false
  | .or a b, false => dead M A a false || dead M A b false || (suppose M A (.or a b) false).isNone
  | .and a b, true => dead M A a true || dead M A b true || (suppose M A (.and a b) true).isNone
  | c, t => (suppose M A c t).isNone

def pick (M : List Nat) (A : Abs) : Cnd → Bool → Cnd × Bool
  | .not c, t => pick M A c (!t)
  | .or a b, true => if dead M A a true then pick M A b true else if dead M A b true then pick M A a true else (.or a b, true)
  | .and a b, false => if dead M A a false then pick M A b false else if dead M A b false then pick M A a false else (.and a b, false)
  | c, t => (c, t)

def mixed : Cnd → Bool
  | .not c => mixed c
  | .or _ _ | .and _ _ => true
  | _ => false

def assume (M : List Nat) (A : Abs) (c : Cnd) (t : Bool) : Option Abs := if mixed c && dead M A c t then none else let p := pick M A c t; suppose M A p.1 p.2

theorem suppose_live {m : Mem} (h : A.on ρ m) {c : Cnd} {t : Bool} (e : c.ev ρ = t) : (suppose M A c t).isNone = false := by
  obtain ⟨A', h1, _⟩ := suppose_on (M := M) h e
  rw [h1]
  rfl

theorem dead_no {m : Mem} (h : A.on ρ m) (c : Cnd) : ∀ t, dead M A c t = true → c.ev ρ ≠ t := by
  induction c with
  | not c ih =>
    intro t ht e
    simp only [dead] at ht
    refine ih _ ht ?_
    simp only [Cnd.ev] at e
    rw [← e, Bool.not_not]
  | or a b iha ihb =>
    intro t ht e
    cases t with
    | true =>
      simp only [dead, Bool.and_eq_true] at ht
      simp only [Cnd.ev, Bool.or_eq_true] at e
      rcases e with e | e
      · exact iha _ ht.1 e
      · exact ihb _ ht.2 e
    | false =>
      simp only [dead] at ht
      rw [suppose_live h e, Bool.or_false, Bool.or_eq_true] at ht
      simp only [Cnd.ev, Bool.or_eq_false_iff] at e
      rcases ht with ht | ht
      · exact iha _ ht e.1
      · exact ihb _ ht e.2
  | and a b iha ihb =>
    intro t ht e
    cases t with
    | false =>
      simp only [dead, Bool.and_eq_true] at ht
      simp only [Cnd.ev, Bool.and_eq_false_iff] at e
      rcases e with e | e
      · exact iha _ ht.1 e
      · exact ihb _ ht.2 e
    | true =>
      simp only [dead] at ht
      rw [suppose_live h e, Bool.or_false, Bool.or_eq_true] at ht
      simp only [Cnd.ev, Bool.and_eq_true] at e
      rcases ht with ht | ht
      · exact iha _ ht e.1
      · exact ihb _ ht e.2
  | _ =>
    intro t ht e
    simp only [dead] at ht
    rw [suppose_live h e] at ht
    cases ht

theorem pick_ok {m : Mem} (h : A.on ρ m) (c : Cnd) : ∀ t, c.ev ρ = t → (pick M A c t).1.ev ρ = (pick M A c t).2 := by
  induction c with
  | not c ih =>
    intro t e
    simp only [pick]
    refine ih _ ?_
    simp only [Cnd.ev] at e
    rw [← e, Bool.not_not]
  | or a b iha ihb =>
    intro t e
    cases t with
    | true =>
      simp only [pick]
      simp only [Cnd.ev, Bool.or_eq_true] at e
      split
      · rename_i h1
        exact ihb _ (e.resolve_left (dead_no h a _ h1))
      · split
        · rename_i h1
          exact iha _ (e.resolve_right (dead_no h b _ h1))
        · simp only [Cnd.ev, Bool.or_eq_true]; exact e
    | false => simp only [pick]; exact e
  | and a b iha ihb =>
    intro t e
    cases t with
    | false =>
      simp only [pick]
      simp only [Cnd.ev, Bool.and_eq_false_iff] at e
      split
      · rename_i h1
        exact ihb _ (e.resolve_left (dead_no h a _ h1))
      · split
        · rename_i h1
          exact iha _ (e.resolve_right (dead_no h b _ h1))
        · simp only [Cnd.ev, Bool.and_eq_false_iff]; exact e
    | true => simp only [pick]; exact e
  | _ => intro t e; simp only [pick]; exact e

theorem assume_on {m : Mem} (h : A.on ρ m) {c : Cnd} {t : Bool} (e : c.ev ρ = t) : ∃ A', assume M A c t = some A' ∧ A'.on ρ m := by
  unfold assume
  rw [ite_eq_right]
  · exact suppose_on h (pick_ok h c t e)
  · rw [Bool.and_eq_true]
    exact fun hc => dead_no h c t hc.2 e

def defOf (A : Abs) (i : Nat) : Option (Width × E) := A.ds.lookup i

theorem mk_at64 (w : Width) (v : BitVec w.bits) : (Val.mk w v).at64 = zx w v := by cases w <;> rfl

theorem defOf_mem {A : Abs} {i : Nat} {d : Width × E} (h : defOf A i = some d) : (i, d) ∈ A.ds := by
  unfold defOf at h
  revert h
  generalize A.ds = l
  induction l with
  | nil => intro h; cases h
  | cons p t ih =>
    obtain ⟨j, e⟩ := p
    intro h
    rw [List.lookup_cons] at h
    split at h
    · rename_i hj
      rw [beq_iff_eq] at hj
      cases h
      subst hj
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

def lows (w : Width) (p q : Nat × Nat) (op : Nat → Nat → Nat) : Nat × Nat :=
  let x := (p.1 ^^^ p.2) ||| (q.1 ^^^ q.2)
  let t := if x = 0 then w.bits else min w.bits (Nat.log2 (x ^^^ (x - 1)))
  if p.1 % 2 ^ t = p.2 % 2 ^ t ∧ q.1 % 2 ^ t = q.2 % 2 ^ t then
    let l := op p.1 q.1 % 2 ^ t
    (l, l ||| ((2 ^ (w.bits - t) - 1) <<< t))
  else (0, 2 ^ w.bits - 1)

def kb (A : Abs) : Nat → E → Width → Nat × Nat
  | _, .lit n, w => (n % 2 ^ w.bits, n % 2 ^ w.bits)
  | _ + 1, .var k i, w => match A.bit.lookup i with
    | some p => let c := if k = .x ∧ w = .x then 64 else 32; (p.1 % 2 ^ c, p.2 % 2 ^ c)
    | none => (0, 2 ^ w.bits - 1)
  | f + 1, .bin .add a b, w => lows w (kb A f a w) (kb A f b w) (· + ·)
  | f + 1, .bin .mul a b, w => lows w (kb A f a w) (kb A f b w) (· * ·)
  | f + 1, .bin .and a b, w => let p := kb A f a w; let q := kb A f b w; (p.1 &&& q.1, p.2 &&& q.2)
  | f + 1, .bin .or a b, w => let p := kb A f a w; let q := kb A f b w; (p.1 ||| q.1, p.2 ||| q.2)
  | f + 1, .bin .xor a b, w =>
    let p := kb A f a w
    let q := kb A f b w
    ((p.1 ^^^ (p.1 &&& q.2)) ||| (q.1 ^^^ (q.1 &&& p.2)), (p.2 ||| q.2) ^^^ (p.1 &&& q.1))
  | f + 1, .shi .lsl a k, w => let p := kb A f a w; (p.1 <<< k % 2 ^ w.bits, p.2 <<< k % 2 ^ w.bits)
  | f + 1, .shi .lsr a k, w => let p := kb A f a w; (p.1 >>> k, p.2 >>> k)
  | f + 1, .low a, .x => let p := kb A f a .w; (p.1 % 2 ^ 32, p.2 % 2 ^ 32)
  | _, _, w => (0, 2 ^ w.bits - 1)

theorem kb_any {w : Width} (v : BitVec w.bits) : Bits (0, 2 ^ w.bits - 1) v.toNat := by
  intro j
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Nat.zero_testBit] at h; cases h
  · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact BitVec.lt_of_getLsbD h

theorem low_bits {v t B : Nat} (hv : v < 2 ^ B) : Bits (v % 2 ^ t, v % 2 ^ t ||| ((2 ^ (B - t) - 1) <<< t)) v := by
  intro j
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at h1; exact h1.2
  · have hj : j < B := by
      rcases Nat.lt_or_ge j B with h | h
      · exact h
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) h))] at h1; cases h1
    rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, h1]
    rcases Nat.lt_or_ge j t with h | h
    · rw [decide_eq_true h]; rfl
    · rw [decide_eq_true h, decide_eq_true (show j - t < B - t by omega), Bool.and_self, Bool.or_true]

theorem mod_of_bits {p : Nat × Nat} {v t : Nat} (h : Bits p v) (e : p.1 % 2 ^ t = p.2 % 2 ^ t) : v % 2 ^ t = p.1 % 2 ^ t := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h1 := h j
  have h2 := congrArg (Nat.testBit · j) e
  simp only [Nat.testBit_mod_two_pow] at h2 ⊢
  cases hj : decide (j < t) with
  | false => rfl
  | true =>
    rw [hj] at h2
    simp only [Bool.true_and] at h2 ⊢
    cases hv : v.testBit j with
    | true => rw [h2, h1.2 hv]
    | false =>
      cases hp : p.1.testBit j with
      | false => rfl
      | true => rw [h1.1 hp] at hv; cases hv

theorem lows_on {w : Width} {p q : Nat × Nat} {a b v : Nat} {op : Nat → Nat → Nat} (ha : Bits p a) (hb : Bits q b) (hv : v < 2 ^ w.bits)
    (hd : ∀ t, t ≤ w.bits → v % 2 ^ t = op (a % 2 ^ t) (b % 2 ^ t) % 2 ^ t) (ho : ∀ t x y, op (x % 2 ^ t) (y % 2 ^ t) % 2 ^ t = op x y % 2 ^ t) : Bits (lows w p q op) v := by
  unfold lows
  dsimp only
  have ht : (if (p.1 ^^^ p.2) ||| (q.1 ^^^ q.2) = 0 then w.bits else min w.bits (Nat.log2 (((p.1 ^^^ p.2) ||| (q.1 ^^^ q.2)) ^^^ (((p.1 ^^^ p.2) ||| (q.1 ^^^ q.2)) - 1)))) ≤ w.bits := by
    split
    · exact Nat.le_refl _
    · exact Nat.min_le_left _ _
  generalize (if (p.1 ^^^ p.2) ||| (q.1 ^^^ q.2) = 0 then w.bits else min w.bits (Nat.log2 (((p.1 ^^^ p.2) ||| (q.1 ^^^ q.2)) ^^^ (((p.1 ^^^ p.2) ||| (q.1 ^^^ q.2)) - 1)))) = t at ht ⊢
  split
  · rename_i h
    have h1 := hd t ht
    rw [mod_of_bits ha h.1, mod_of_bits hb h.2, ho] at h1
    rw [← h1]
    exact low_bits hv
  · intro j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [Nat.zero_testBit] at h; cases h
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      rcases Nat.lt_or_ge j w.bits with h1 | h1
      · exact h1
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) h1))] at h; cases h

theorem mod_mod_pow (v : Nat) {t B : Nat} (h : t ≤ B) : v % 2 ^ B % 2 ^ t = v % 2 ^ t := Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow 2 h)

theorem lookup_mem {α : Type} {i : Nat} {p : α} : ∀ {l : List (Nat × α)}, l.lookup i = some p → (i, p) ∈ l
  | (j, q) :: t, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [beq_iff_eq] at e; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem kb_on {m : Mem} (h : A.on ρ m) : ∀ (f : Nat) (e : E) (w : Width), Bits (kb A f e w) (e.ev ρ w).toNat := by
  have lit : ∀ (n : Nat) (w : Width), Bits (n % 2 ^ w.bits, n % 2 ^ w.bits) ((E.lit n).ev ρ w).toNat := by
    intro n w j
    show (_ → (BitVec.ofNat w.bits n).toNat.testBit j = true) ∧ ((BitVec.ofNat w.bits n).toNat.testBit j = true → _)
    rw [BitVec.toNat_ofNat]
    exact ⟨id, id⟩
  intro f
  induction f with
  | zero =>
    intro e w
    cases e with
    | lit n => exact lit n w
    | bin o a b => cases o <;> exact kb_any _
    | shi o a k => cases o <;> exact kb_any _
    | low a => cases w <;> exact kb_any _
    | _ => exact kb_any _
  | succ f ih =>
    intro e w
    cases e with
    | lit n => exact lit n w
    | var k i =>
      simp only [kb]
      split
      · rename_i p hd
        have h4 : ((E.var k i).ev ρ w).toNat = (sig ρ i).toNat % 2 ^ (if k = .x ∧ w = .x then 64 else 32) := by
          have hx : (sig ρ i).toNat < 2 ^ 64 := (sig ρ i).isLt
          cases w with
          | w => rw [ev_var_w, ite_eq_right (by simp)]; exact BitVec.toNat_setWidth _ _
          | x =>
            cases k with
            | x => rw [ev_var_x, ite_eq_left (by simp)]; exact (Nat.mod_eq_of_lt hx).symm
            | w =>
              rw [ev_var_wx, ite_eq_right (by simp)]
              refine (BitVec.toNat_setWidth _ _).trans ?_
              rw [BitVec.toNat_setWidth]
              exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 32)) (by decide))
        intro j
        have h5 := h.bit _ (lookup_mem hd) j
        rw [h4]
        simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun h => ⟨h.1, h5.1 h.2⟩, fun h => ⟨h.1, h5.2 h.2⟩⟩
      · exact kb_any _
    | bin o a b =>
      have h1 := ih a w
      have h2 := ih b w
      cases o with
      | and =>
        intro j
        have h1 := h1 j
        have h2 := h2 j
        rw [show ((E.bin .and a b).ev ρ w).toNat = (a.ev ρ w).toNat &&& (b.ev ρ w).toNat from BitVec.toNat_and _ _]
        simp only [kb, Nat.testBit_and, Bool.and_eq_true]
        exact ⟨fun h => ⟨h1.1 h.1, h2.1 h.2⟩, fun h => ⟨h1.2 h.1, h2.2 h.2⟩⟩
      | or =>
        intro j
        have h1 := h1 j
        have h2 := h2 j
        rw [show ((E.bin .or a b).ev ρ w).toNat = (a.ev ρ w).toNat ||| (b.ev ρ w).toNat from BitVec.toNat_or _ _]
        simp only [kb, Nat.testBit_or, Bool.or_eq_true]
        exact ⟨fun h => h.imp h1.1 h2.1, fun h => h.imp h1.2 h2.2⟩
      | xor =>
        intro j
        have h1 := h1 j
        have h2 := h2 j
        rw [show ((E.bin .xor a b).ev ρ w).toNat = (a.ev ρ w).toNat ^^^ (b.ev ρ w).toNat from BitVec.toNat_xor _ _]
        simp only [kb, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
        revert h1 h2
        cases (kb A f a w).1.testBit j <;> cases (kb A f a w).2.testBit j <;> cases (kb A f b w).1.testBit j <;> cases (kb A f b w).2.testBit j <;>
          cases (a.ev ρ w).toNat.testBit j <;> cases (b.ev ρ w).toNat.testBit j <;> simp
      | add =>
        refine lows_on h1 h2 (BitVec.isLt _) (fun t ht => ?_) fun t x y => (Nat.add_mod x y (2 ^ t)).symm
        rw [show ((E.bin .add a b).ev ρ w).toNat = ((a.ev ρ w).toNat + (b.ev ρ w).toNat) % 2 ^ w.bits from BitVec.toNat_add _ _, mod_mod_pow _ ht]
        exact Nat.add_mod _ _ _
      | mul =>
        refine lows_on h1 h2 (BitVec.isLt _) (fun t ht => ?_) fun t x y => (Nat.mul_mod x y (2 ^ t)).symm
        rw [show ((E.bin .mul a b).ev ρ w).toNat = ((a.ev ρ w).toNat * (b.ev ρ w).toNat) % 2 ^ w.bits from BitVec.toNat_mul _ _, mod_mod_pow _ ht]
        exact Nat.mul_mod _ _ _
      | _ => exact kb_any _
    | shi o a k =>
      have h1 := ih a w
      cases o with
      | lsl =>
        intro j
        have h2 := h1 (j - k)
        rw [show ((E.shi .lsl a k).ev ρ w).toNat = (a.ev ρ w).toNat <<< k % 2 ^ w.bits from BitVec.toNat_shiftLeft]
        simp only [kb, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun h => ⟨h.1, h.2.1, h2.1 h.2.2⟩, fun h => ⟨h.1, h.2.1, h2.2 h.2.2⟩⟩
      | lsr =>
        intro j
        have h2 := h1 (k + j)
        rw [show ((E.shi .lsr a k).ev ρ w).toNat = (a.ev ρ w).toNat >>> k from BitVec.toNat_ushiftRight _ _]
        simp only [kb, Nat.testBit_shiftRight]
        exact h2
      | _ => exact kb_any _
    | low a =>
      cases w with
      | w => exact kb_any _
      | x =>
        intro j
        have h2 := ih a .w j
        rw [show ((E.low a).ev ρ .x).toNat = (a.ev ρ .w).toNat % 2 ^ 32 from ?_]
        · simp only [kb, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun h => ⟨h.1, h2.1 h.2⟩, fun h => ⟨h.1, h2.2 h.2⟩⟩
        · have h3 : (a.ev ρ .w).toNat < 2 ^ 32 := (a.ev ρ .w).isLt
          rw [Nat.mod_eq_of_lt h3]
          exact zx_toNat .w _
    | _ => exact kb_any _

theorem sub_le {a b : Nat} (h : ∀ j, a.testBit j = true → b.testBit j = true) : a ≤ b := by
  have : a &&& b = a := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    have := h j
    cases ha : a.testBit j
    · rfl
    · rw [this ha]; rfl
  rw [← this]
  exact Nat.and_le_right

theorem kb_rng {m : Mem} (h : A.on ρ m) (f : Nat) (e : E) (w : Width) : Rng.has (kb A f e w) (e.ev ρ w).toNat :=
  ⟨sub_le fun j => (kb_on h f e w j).1, sub_le fun j => (kb_on h f e w j).2⟩

def aV (M : List Nat) (A : Abs) (w : Width) (e : E) : AE := let a := ae M A e w; ⟨a.l, meet a.r (kb A 5 e w)⟩

theorem aV_on {m : Mem} (h : A.on ρ m) (e : E) (w : Width) : (aV M A w e).on ρ w (e.ev ρ w) :=
  ⟨(ae_on M h e w).1, meet_has (ae_on M h e w).2 (kb_rng h 5 e w)⟩

def hull : Option AE → Option AE → Width → AE
  | some a, some b, _ => ⟨none, (min a.r.1 b.r.1, max a.r.2 b.r.2)⟩
  | some a, none, _ => a
  | none, some b, _ => b
  | none, none, w => ⟨none, full w⟩

def aR (M : List Nat) (A : Abs) (w : Width) : Rhs → AE
  | .val e => aV M A w e
  | .sel c a b => hull ((assume M A c true).map fun A => ae M A a w) ((assume M A c false).map fun A => ae M A b w) w

theorem aR_on {m : Mem} (h : A.on ρ m) (r : Rhs) (w : Width) : (aR M A w r).on ρ w (r.ev ρ w) := by
  cases r with
  | val e => exact aV_on h e w
  | sel c a b =>
    simp only [aR, Rhs.ev]
    cases hc : c.ev ρ with
    | true =>
      obtain ⟨A', h1, h2⟩ := assume_on (M := M) h hc
      rw [h1, ite_eq_left rfl]
      have h3 := ae_on M h2 a w
      cases assume M A c false with
      | none => exact h3
      | some B =>
        refine ⟨fun L e => (by cases e), ?_, ?_⟩
        · exact Nat.le_trans (Nat.min_le_left _ _) h3.2.1
        · exact Nat.le_trans h3.2.2 (Nat.le_max_left _ _)
    | false =>
      obtain ⟨A', h1, h2⟩ := assume_on (M := M) h hc
      rw [h1, ite_eq_right Bool.false_ne_true]
      have h3 := ae_on M h2 b w
      cases assume M A c true with
      | none => exact h3
      | some B =>
        refine ⟨fun L e => (by cases e), ?_, ?_⟩
        · exact Nat.le_trans (Nat.min_le_right _ _) h3.2.1
        · exact Nat.le_trans h3.2.2 (Nat.le_max_right _ _)

def Abs.push (A : Abs) (n : Nat) (w : Width) (a : AE) : Abs := { A with vs := (n, ⟨w, a.l.getD (.atom n), a.r⟩) :: A.vs }

theorem push_on {m : Mem} {n : Nat} {v : BitVec w.bits} (h : A.on ρ m) (ha : a.on ρ w v) (e : ρ n = Val.mk w v) : (A.push n w a).on ρ m := by
  have h1 : sig ρ n = zx w v := by unfold sig; rw [e, mk_at64]
  refine ⟨fun p hp => ?_, h.fs, h.z, h.ds, h.up, h.lt, h.le, h.bit⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · refine ⟨?_, ?_⟩
    · show sig ρ n = zx w (of64 w ((a.l.getD (.atom n)).val (sig ρ)))
      cases hl : a.l with
      | none => rw [Option.getD_none, Lin.val_atom, h1, of64_zx]
      | some L => rw [Option.getD_some, ← ha.1 L hl, h1]
    · show Rng.has a.r (sig ρ n).toNat
      rw [h1, zx_toNat]
      exact ha.2
  · exact h.vs p hp

def Good (n : Nat) (A : Abs) (ρ : Env) (m : Mem) : Prop := ∀ ρ', Agree n ρ' ρ → A.on ρ' m

theorem Good.here {n : Nat} {m : Mem} (h : Good n A ρ m) : A.on ρ m := h ρ (Agree.refl _ _)

def leftover (w : Width) (n : Nat) (a : AE) (C : Nat) : List Fact :=
  match a.l with
  | some L => let R := (L.sub ((Lin.atom n).scale C)).norm w
    ⟨w, R, 0, C - 1⟩ :: (if w = .x ∧ C ≤ 2 ^ 32 then [⟨.w, R.norm .w, 0, C - 1⟩] else [])
  | none => []

def extra (M : List Nat) (A : Abs) (n : Nat) (w : Width) : Rhs → List Fact
  | .val (.bin .udiv x (.lit C)) => if 1 ≤ C ∧ C < 2 ^ w.bits then leftover w n (ae M A x w) C else []
  | .val (.bin .udiv x (.var k j)) => match defOf A j with
    | some (w', .bin .or p q) => if w' = w ∧ k = w ∧ (p = x ∨ q = x) then [⟨w, .atom n, 0, 1⟩] else []
    | _ => []
  | .val (.shi .lsl _ k) => if k ≤ w.bits then ⟨w, (Lin.atom n).scale (2 ^ (w.bits - k)), 0, 0⟩ :: (if w = .w then [⟨.x, (Lin.atom n).scale (2 ^ (64 - k)), 0, 0⟩] else []) else []
  | .val (.shi .lsr (.var .x p) s) => if w = .x then match defOf A p with
      | some (.x, .bin .mul x (.lit K)) =>
        let a := ae M A x .x
        let C := (2 ^ s + K - 1) / K
        if s < 64 ∧ 1 ≤ K ∧ K < 2 ^ 64 ∧ 1 ≤ C ∧ 2 ^ s ≤ C * K ∧ a.r.2 * K < 2 ^ 64 ∧ a.r.2 * (C * K - 2 ^ s) < 2 ^ s then leftover .x n a C else []
      | _ => []
    else []
  | .val (.shi .lsr (.shi .lsl a s) k) => match (ae M A (.shi .lsl a s) w).l with
    | some L => let r := wide M A w L; [⟨w, .atom n, r.1 / 2 ^ k, r.2 / 2 ^ k⟩]
    | none => []
  | .val (.bin .sub a (.bin .mul (.var k i) b)) => match defOf A i with
    | some (w', .bin .udiv a' b') =>
      let y := ae M A b w
      if w' = w ∧ k = w ∧ a' = a ∧ b' = b ∧ 1 ≤ y.r.1 then
        let me : AE := ⟨some (.atom n), full w⟩
        order w 1 me y
      else []
    | _ => []
  | _ => []

theorem leftover_on {n C : Nat} {x : BitVec w.bits} (ha : a.on ρ w x) (h1 : C * (sig ρ n).toNat ≤ x.toNat)
    (h2 : x.toNat < C * (sig ρ n).toNat + C) : AllOn (sig ρ) (leftover w n a C) := by
  unfold leftover
  split
  · rename_i L hL
    have hx := x.isLt
    have e : nat w (((L.sub ((Lin.atom n).scale C)).norm w).val (sig ρ)) = x.toNat - C * (sig ρ n).toNat := by
      rw [nat_norm, Lin.val_sub, Lin.val_scale, Lin.val_atom, nat_sub, ← lin_nat ha L hL, nat_mul, nat_ofNat, nat_eq w (sig ρ n), ← Nat.mul_mod]
      generalize C * (sig ρ n).toNat = z at *
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 hx), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨Nat.zero_le _, by show nat w _ ≤ C - 1; rw [e]; omega⟩
    · split at hf
      · rename_i hw
        obtain ⟨hw, hC⟩ := hw
        subst hw
        rw [List.mem_singleton] at hf
        subst hf
        refine ⟨Nat.zero_le _, ?_⟩
        show nat .w _ ≤ C - 1
        rw [nat_norm]
        have e' : (((L.sub ((Lin.atom n).scale C)).norm .x).val (sig ρ)).toNat = x.toNat - C * (sig ρ n).toNat := e
        rw [nat_w, e', Nat.mod_eq_of_lt (by omega)]
        omega
      · cases hf
  · intro f hf; cases hf

theorem magic {a K C T H : Nat} (hT : 0 < T) (hC : T ≤ C * K) (ha : a ≤ H) (he : H * (C * K - T) < T) :
    C * (a * K / T) ≤ a ∧ a < C * (a * K / T) + C := by
  have h1 : a * K / T * T ≤ a * K := Nat.div_mul_le_self _ _
  have h2 : a * K < (a * K / T + 1) * T := by
    have := Nat.lt_div_mul_add (a := a * K) hT
    rw [Nat.add_mul, Nat.one_mul]; exact this
  generalize a * K / T = q at *
  have h3 : a * (C * K - T) < T := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ha) he
  have h4 : a * (C * K) = a * (C * K - T) + a * T := by rw [← Nat.mul_add, Nat.sub_add_cancel hC]
  constructor
  · have h5 := Nat.mul_le_mul_left C h1
    have h6 : C * (a * K) = a * (C * K) := by ac_rfl
    rw [h6, h4] at h5
    have h7 : (C * q) * T < (a + 1) * T := by rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h7)
  · rcases Nat.eq_zero_or_pos C with h0 | h0
    · subst h0; omega
    · have h5 := Nat.mul_lt_mul_of_pos_left h2 h0
      have h6 : C * (a * K) = a * (C * K) := by ac_rfl
      rw [h6, h4] at h5
      have h7 : a * T < (C * q + C) * T := by
        have : (C * q + C) * T = C * ((q + 1) * T) := by rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc]
        rw [this]; omega
      exact Nat.lt_of_mul_lt_mul_right h7

theorem mul_lit (a : BitVec 64) {K : Nat} (h : K < 2 ^ 64) (h2 : a.toNat * K < 2 ^ 64) : (a * BitVec.ofNat 64 K).toNat = a.toNat * K := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h2]

theorem extra_on {m : Mem} {n : Nat} (h : A.on ρ m) (r : Rhs) (e : ρ n = Val.mk w (r.ev ρ w)) : AllOn (sig ρ) (extra M A n w r) := by
  have none_ : AllOn (sig ρ) [] := by intro f hf; cases hf
  have hn : sig ρ n = zx w (r.ev ρ w) := by unfold sig; rw [e, mk_at64]
  unfold extra
  split
  · rename_i x C
    split
    · rename_i hC
      have h1 := ae_on M h x w
      have h2 : (sig ρ n).toNat = (x.ev ρ w).toNat / C := by
        rw [hn, zx_toNat]
        show ((x.ev ρ w) / BitVec.ofNat w.bits C).toNat = _
        rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC.2]
      refine leftover_on h1 ?_ ?_
      · rw [h2]; exact Nat.mul_div_le _ _
      · rw [h2]; exact Nat.lt_mul_div_succ _ hC.1
    · exact none_
  · rename_i x k j
    split
    · rename_i w' p q hd
      split
      · rename_i hc
        obtain ⟨c1, c2, c3⟩ := hc
        subst c1 c2
        have h3 : ρ j = Val.mk k (E.ev ρ (.bin .or p q) k) := h.ds _ (defOf_mem hd)
        have h4 : (E.var k j).ev ρ k = p.ev ρ k ||| q.ev ρ k := by
          cases k <;> simp only [E.ev, h3] <;> rfl
        have h5 : (x.ev ρ k).toNat ≤ ((E.var k j).ev ρ k).toNat := by
          rw [h4, BitVec.toNat_or]
          rcases c3 with rfl | rfl
          · exact Nat.left_le_or
          · exact Nat.right_le_or
        intro f hf
        rw [List.mem_singleton] at hf
        subst hf
        refine ⟨Nat.zero_le _, ?_⟩
        show nat k ((Lin.atom n).val (sig ρ)) ≤ 1
        rw [Lin.val_atom, hn]
        unfold nat
        rw [of64_zx]
        show ((x.ev ρ k) / ((E.var k j).ev ρ k)).toNat ≤ 1
        rw [BitVec.toNat_udiv]
        exact Nat.div_le_of_le_mul (by rw [Nat.mul_one]; exact h5)
      · exact none_
    · exact none_
  · rename_i q s
    split
    · rename_i hs
      have h3 : nat w (((Lin.atom n).scale (2 ^ (w.bits - s))).val (sig ρ)) = 0 := by
        rw [Lin.val_scale, Lin.val_atom, hn, nat_mul, nat_ofNat]
        have h4 : nat w (zx w (Rhs.ev ρ (.val (.shi .lsl q s)) w)) = (q.ev ρ w).toNat * 2 ^ s % 2 ^ w.bits := by
          unfold nat
          rw [of64_zx]
          show ((q.ev ρ w) <<< s).toNat = _
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        rw [h4]
        have h5 : 2 ^ (w.bits - s) * ((q.ev ρ w).toNat * 2 ^ s) = 2 ^ w.bits * (q.ev ρ w).toNat := by
          rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.sub_add_cancel hs, Nat.mul_comm]
        rw [← Nat.mul_mod, h5, Nat.mul_mod_right]
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact ⟨Nat.zero_le _, Nat.le_of_eq h3⟩
      · by_cases hw : w = .w
        · subst hw
          rw [ite_eq_left rfl, List.mem_singleton] at hf
          subst hf
          refine ⟨Nat.zero_le _, Nat.le_of_eq ?_⟩
          have h6 : (sig ρ n).toNat = (q.ev ρ .w).toNat * 2 ^ s % 2 ^ 32 := by
            rw [hn, zx_toNat]
            show ((q.ev ρ .w) <<< s).toNat = _
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
            rfl
          have hs' : s ≤ 32 := hs
          show nat .x (((Lin.atom n).scale (2 ^ (64 - s))).val (sig ρ)) = 0
          rw [Lin.val_scale, Lin.val_atom, nat_mul, nat_ofNat]
          have h7 : nat .x (sig ρ n) = (sig ρ n).toNat := rfl
          rw [h7, h6]
          show (2 ^ (64 - s) % 2 ^ 64 * _) % 2 ^ 64 = 0
          have h8 : (2 : Nat) ^ 32 = 2 ^ (32 - s) * 2 ^ s := by rw [← Nat.pow_add, Nat.sub_add_cancel hs']
          have h9 : (2 : Nat) ^ (64 - s) * 2 ^ s = 2 ^ 64 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          rw [Nat.mod_mul_mod, h8, Nat.mul_mod_mul_right, ← Nat.mul_assoc, Nat.mul_right_comm, h9, Nat.mul_mod_right]
        · rw [ite_eq_right hw] at hf
          cases hf
    · exact none_
  · rename_i p s
    split
    · rename_i hw
      subst hw
      split
      · rename_i x K hd
        dsimp only
        split
        · rename_i hc
          obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc
          have h1 := ae_on M h x .x
          have h3 : ρ p = Val.mk .x (E.ev ρ (.bin .mul x (.lit K)) .x) := h.ds _ (defOf_mem hd)
          have h4 : (sig ρ p).toNat = (x.ev ρ .x).toNat * K := by
            unfold sig
            rw [h3, mk_at64]
            exact mul_lit _ c3 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h1.2.2) c6)
          have h2 : (sig ρ n).toNat = (x.ev ρ .x).toNat * K / 2 ^ s := by
            rw [hn, zx_toNat, ← h4]
            show ((sig ρ p) >>> s).toNat = _
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          have h5 := magic (Nat.two_pow_pos s) c5 h1.2.2 c7
          rw [← h2] at h5
          exact leftover_on h1 h5.1 h5.2
        · exact none_
      · exact none_
    · exact none_
  · rename_i a s k
    split
    · rename_i L hL
      have h1 := lin_nat (ae_on M h (.shi .lsl a s) w) L hL
      have h2 := wide_has (M := M) (w := w) h L
      rw [← h1] at h2
      intro f hf
      rw [List.mem_singleton] at hf
      subst hf
      have h3 : nat w ((Lin.atom n).val (sig ρ)) = ((E.shi .lsl a s).ev ρ w).toNat / 2 ^ k := by
        rw [Lin.val_atom, hn]
        unfold nat
        rw [of64_zx]
        show (((E.shi .lsl a s).ev ρ w) >>> k).toNat = _
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      show _ ≤ nat w _ ∧ nat w _ ≤ _
      rw [h3]
      exact ⟨Nat.div_le_div_right h2.1, Nat.div_le_div_right h2.2⟩
    · exact none_
  · rename_i a k i b
    split
    · rename_i w' a' b' hd
      dsimp only
      split
      · rename_i hc
        obtain ⟨c1, c2, c3, c4, hb⟩ := hc
        subst c1 c2 c3 c4
        have h1 := ae_on M h b' k
        have h3 : ρ i = Val.mk k (E.ev ρ (.bin .udiv a' b') k) := h.ds _ (defOf_mem hd)
        have h4 : (E.var k i).ev ρ k = (a'.ev ρ k) / (b'.ev ρ k) := by
          cases k <;> simp only [E.ev, h3] <;> rfl
        have h5 : (E.ev ρ (.bin .sub a' (.bin .mul (.var k i) b')) k).toNat = (a'.ev ρ k).toNat % (b'.ev ρ k).toNat := by
          show ((a'.ev ρ k) - (E.var k i).ev ρ k * (b'.ev ρ k)).toNat = _
          rw [h4]
          have l1 := (a'.ev ρ k).isLt
          have l2 := Nat.div_mul_le_self (a'.ev ρ k).toNat (b'.ev ρ k).toNat
          have l3 := Nat.div_add_mod (a'.ev ρ k).toNat (b'.ev ρ k).toNat
          rw [Nat.mul_comm] at l3
          have l4 : ((a'.ev ρ k) / (b'.ev ρ k) * (b'.ev ρ k)).toNat = (a'.ev ρ k).toNat / (b'.ev ρ k).toNat * (b'.ev ρ k).toNat := by
            rw [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt l2 l1)]
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, l4]; exact l2), l4]
          omega
        refine order_on 1 (x := E.ev ρ (.bin .sub a' (.bin .mul (.var k i) b')) k) ⟨fun L e => ?_, full_lt (BitVec.isLt _)⟩ h1 ?_
        · cases e
          rw [Lin.val_atom, hn, of64_zx]; rfl
        · rw [h5]
          exact Nat.mod_lt _ (Nat.lt_of_lt_of_le hb h1.2.1)
      · exact none_
    · exact none_
  · exact none_

theorem quot_ok {m : Mem} {n p s : Nat} {x : E} {K : Nat} (h : A.on ρ m) (e : ρ n = Val.mk .x (E.ev ρ (.shi .lsr (.var .x p) s) .x))
    (hd : defOf A p = some (.x, .bin .mul x (.lit K))) (c3 : K < 2 ^ 64) (c6 : (ae M A x .x).r.2 * K < 2 ^ 64) :
    (sig ρ n).toNat = (x.ev ρ .x).toNat * K / 2 ^ s := by
  have hn : sig ρ n = zx .x (E.ev ρ (.shi .lsr (.var .x p) s) .x) := by unfold sig; rw [e, mk_at64]
  have h1 := ae_on M h x .x
  have h3 : ρ p = Val.mk .x (E.ev ρ (.bin .mul x (.lit K)) .x) := h.ds _ (defOf_mem hd)
  have h4 : (sig ρ p).toNat = (x.ev ρ .x).toNat * K := by
    unfold sig
    rw [h3, mk_at64]
    exact mul_lit _ c3 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h1.2.2) c6)
  have h2 : (sig ρ n).toNat = (x.ev ρ .x).toNat * K / 2 ^ s := by
    rw [hn, zx_toNat, ← h4]
    show ((sig ρ p) >>> s).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact h2

theorem rem_ok {m : Mem} {i : Nat} {k : Width} {a' b' : E} (h : A.on ρ m) (hd : defOf A i = some (k, .bin .udiv a' b'))
    (hb : 1 ≤ (ae M A b' k).r.1) : (E.ev ρ (.bin .sub a' (.bin .mul (.var k i) b')) k).toNat < (b'.ev ρ k).toNat := by
  have h1 := ae_on M h b' k
  have h3 : ρ i = Val.mk k (E.ev ρ (.bin .udiv a' b') k) := h.ds _ (defOf_mem hd)
  have h4 : (E.var k i).ev ρ k = (a'.ev ρ k) / (b'.ev ρ k) := by
    cases k <;> simp only [E.ev, h3] <;> rfl
  have h5 : (E.ev ρ (.bin .sub a' (.bin .mul (.var k i) b')) k).toNat = (a'.ev ρ k).toNat % (b'.ev ρ k).toNat := by
    show ((a'.ev ρ k) - (E.var k i).ev ρ k * (b'.ev ρ k)).toNat = _
    rw [h4]
    have l1 := (a'.ev ρ k).isLt
    have l2 := Nat.div_mul_le_self (a'.ev ρ k).toNat (b'.ev ρ k).toNat
    have l3 := Nat.div_add_mod (a'.ev ρ k).toNat (b'.ev ρ k).toNat
    rw [Nat.mul_comm] at l3
    have l4 : ((a'.ev ρ k) / (b'.ev ρ k) * (b'.ev ρ k)).toNat = (a'.ev ρ k).toNat / (b'.ev ρ k).toNat * (b'.ev ρ k).toNat := by
      rw [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt l2 l1)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, l4]; exact l2), l4]
    omega
  rw [h5]
  exact Nat.mod_lt _ (Nat.lt_of_lt_of_le hb h1.2.1)

def tie (n : Nat) (w : Width) (a : AE) : List (Width × Lin × Lin) :=
  match a.l with
  | some L => (w, (Lin.atom n).norm w, L.norm w) :: (if w = .x ∧ a.r.2 < 2 ^ 32 then [(.w, (Lin.atom n).norm .w, L.norm .w)] else [])
  | none => []

theorem tie_on {n : Nat} {x v : BitVec w.bits} (ha : a.on ρ w x) (hn : sig ρ n = zx w v) (h : v.toNat = 0 ∨ v.toNat < x.toNat) :
    ∀ p ∈ tie n w a, nat p.1 (p.2.1.val (sig ρ)) = 0 ∨ nat p.1 (p.2.1.val (sig ρ)) < nat p.1 (p.2.2.val (sig ρ)) := by
  intro p hp
  unfold tie at hp
  split at hp
  · rename_i L hL
    have h1 := lin_nat ha L hL
    have h2 : nat w ((Lin.atom n).val (sig ρ)) = v.toNat := by rw [Lin.val_atom, hn]; unfold nat; rw [of64_zx]
    rcases List.mem_cons.1 hp with rfl | hq
    · simp only [nat_norm]; omega
    · split at hq
      · rename_i hw
        obtain ⟨rfl, h3⟩ := hw
        rw [List.mem_singleton] at hq
        subst hq
        have h4 := ha.2.2
        have h5 : ((Lin.atom n).val (sig ρ)).toNat = v.toNat := h2
        have h6 : x.toNat = (L.val (sig ρ)).toNat := h1
        simp only [nat_norm, nat_w]
        rw [Nat.mod_eq_of_lt (a := (L.val (sig ρ)).toNat) (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · cases hq
  · cases hp

def share (M : List Nat) (A : Abs) (n : Nat) (x : E) (s : Nat) : List (Width × Lin × Lin) := match x with
  | .var .x p => match defOf A p with
    | some (.x, .bin .mul y (.lit K)) =>
      let a := ae M A y .x
      let C := (2 ^ s + K - 1) / K
      if K < 2 ^ 64 ∧ 2 ≤ C ∧ 2 ^ s ≤ C * K ∧ a.r.2 * K < 2 ^ 64 ∧ a.r.2 * (C * K - 2 ^ s) < 2 ^ s then tie n .x a else []
    | _ => []
  | _ => []

theorem share_on {m : Mem} {n s : Nat} {x : E} (h : A.on ρ m) (e : ρ n = Val.mk .x (E.ev ρ (.shi .lsr x s) .x)) :
    ∀ p ∈ share M A n x s, nat p.1 (p.2.1.val (sig ρ)) = 0 ∨ nat p.1 (p.2.1.val (sig ρ)) < nat p.1 (p.2.2.val (sig ρ)) := by
  have none_ : ∀ p ∈ ([] : List (Width × Lin × Lin)), nat p.1 (p.2.1.val (sig ρ)) = 0 ∨ nat p.1 (p.2.1.val (sig ρ)) < nat p.1 (p.2.2.val (sig ρ)) := by
    intro f hf; cases hf
  have hn : sig ρ n = zx .x (E.ev ρ (.shi .lsr x s) .x) := by unfold sig; rw [e, mk_at64]
  unfold share
  split
  · split
    · rename_i y K hd
      dsimp only
      split
      · rename_i hc
        obtain ⟨c1, c2, c3, c4, c5⟩ := hc
        have h2 := ae_on M h y .x
        have h3 := quot_ok h e hd c1 c4
        have h4 := magic (Nat.two_pow_pos s) c3 h2.2.2 c5
        rw [← h3, hn, zx_toNat] at h4
        refine tie_on h2 hn ?_
        have h6 := Nat.le_trans (Nat.mul_le_mul_right _ c2) h4.1
        omega
      · exact none_
    · exact none_
  · exact none_

def under (A : Abs) (n : Nat) (w : Width) (a : AE) : List (Width × Lin × Lin) :=
  match a.l with
  | some L => A.lt.filterMap fun p => if p.1 = w ∧ p.2.1 = L.norm w then some (w, (Lin.atom n).norm w, p.2.2) else none
  | none => []

theorem under_on {n : Nat} {x v : BitVec w.bits} {m : Mem} (h : A.on ρ m) (ha : a.on ρ w x) (hn : sig ρ n = zx w v) (hv : v.toNat ≤ x.toNat) :
    ∀ p ∈ under A n w a, nat p.1 (p.2.1.val (sig ρ)) = 0 ∨ nat p.1 (p.2.1.val (sig ρ)) < nat p.1 (p.2.2.val (sig ρ)) := by
  intro p hp
  unfold under at hp
  split at hp
  · rename_i L hL
    rw [List.mem_filterMap] at hp
    obtain ⟨⟨k, l, r⟩, hq, he⟩ := hp
    have h1 := h.lt _ hq
    dsimp only at he h1
    split at he
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases he
      have h2 := lin_nat ha L hL
      have h3 : nat k ((Lin.atom n).val (sig ρ)) = v.toNat := by rw [Lin.val_atom, hn]; unfold nat; rw [of64_zx]
      simp only [nat_norm] at h1 ⊢
      omega
    · cases he
  · cases hp

def apiece (n : Nat) (w : Width) (a b : AE) : List (Width × Lin × Lin) :=
  match a.l, b.l with
  | some L, some K => [(w, ((Lin.atom n).sub L).norm w, K.norm w)]
  | _, _ => []

theorem apiece_on {n : Nat} {x y v : BitVec w.bits} (ha : a.on ρ w x) (hb : b.on ρ w y) (hn : sig ρ n = zx w v) (hv : (v - x).toNat = 0 ∨ (v - x).toNat < y.toNat) :
    ∀ p ∈ apiece n w a b, nat p.1 (p.2.1.val (sig ρ)) = 0 ∨ nat p.1 (p.2.1.val (sig ρ)) < nat p.1 (p.2.2.val (sig ρ)) := by
  intro p hp
  unfold apiece at hp
  split at hp
  · rename_i L K hL hK
    rw [List.mem_singleton] at hp
    subst hp
    have h1 := lin_nat hb K hK
    have h2 : nat w (((Lin.atom n).sub L).val (sig ρ)) = (v - x).toNat := by
      have h3 : of64 w (((Lin.atom n).sub L).val (sig ρ)) = v - x := by
        rw [Lin.val_sub, of64_sub, Lin.val_atom, hn, of64_zx, ← ha.1 L hL]
      exact congrArg _ h3
    simp only [nat_norm]
    omega
  · cases hp

def less (M : List Nat) (A : Abs) (n : Nat) (w : Width) : Rhs → List (Width × Lin × Lin)
  | .val (.bin .udiv x y) =>
    let b := ae M A y w
    if 2 ≤ b.r.1 then tie n w (ae M A x w) else []
  | .val (.bin .sdiv x y) =>
    let a := ae M A x w
    let b := ae M A y w
    if a.r.2 < half w ∧ 2 ≤ b.r.1 ∧ b.r.2 < half w then tie n w a else []
  | .val (.bin .shr x y) =>
    let b := ae M A y w
    if 1 ≤ b.r.1 ∧ b.r.2 < w.bits then tie n w (ae M A x w) else []
  | .val (.bin .and x y) =>
    let a := ae M A x w
    let b := ae M A y w
    if (dif a b).map (fun L => L.norm w) = some (.num 1) then tie n w a
    else if (dif b a).map (fun L => L.norm w) = some (.num 1) then tie n w b else []
  | .val (.bin .add x (.shi .lsr y s)) => if 1 ≤ s then apiece n w (ae M A x w) (ae M A y w) else []
  | .val (.mulh false x (.lit _)) => if w = .x then tie n w (ae M A x w) else []
  | .val (.shi .lsr x s) =>
    if 1 ≤ s then tie n w (ae M A x w) ++ (if w = .x then share M A n x s else []) ++ under A n w (ae M A x w) else []
  | .val (.shi .asr x s) =>
    let a := ae M A x w
    if 1 ≤ s ∧ a.r.2 < half w then tie n w a else []
  | .val (.bin .sub a (.bin .mul (.var k i) b)) => match defOf A i with
    | some (w', .bin .udiv a' b') =>
      let y := ae M A b w
      if w' = w ∧ k = w ∧ a' = a ∧ b' = b ∧ 1 ≤ y.r.1 then tie n w y else []
    | _ => []
  | _ => []

theorem one_less {x y : BitVec w.bits} (ha : a.on ρ w x) (hb : b.on ρ w y)
    (h : (dif a b).map (fun L => L.norm w) = some (.num 1)) : x.toNat = 0 ∨ y.toNat < x.toNat := by
  rw [Option.map_eq_some_iff] at h
  obtain ⟨L, h1, h2⟩ := h
  have h3 := dif_nat ha hb L h1
  rw [← nat_norm, h2, Lin.val_num, nat_ofNat] at h3
  have h5 := x.isLt
  have h6 := y.isLt
  rw [BitVec.toNat_sub] at h3
  rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h3 h5 h6 <;> omega

theorem less_on {m : Mem} {n : Nat} (h : A.on ρ m) (r : Rhs) (e : ρ n = Val.mk w (r.ev ρ w)) :
    ∀ p ∈ less M A n w r, nat p.1 (p.2.1.val (sig ρ)) = 0 ∨ nat p.1 (p.2.1.val (sig ρ)) < nat p.1 (p.2.2.val (sig ρ)) := by
  have none_ : ∀ p ∈ ([] : List (Width × Lin × Lin)), nat p.1 (p.2.1.val (sig ρ)) = 0 ∨ nat p.1 (p.2.1.val (sig ρ)) < nat p.1 (p.2.2.val (sig ρ)) := by
    intro f hf; cases hf
  have hn : sig ρ n = zx w (r.ev ρ w) := by unfold sig; rw [e, mk_at64]
  have down : ∀ {x y : Nat}, y ≤ x → (x = 0 ∨ y < x) → (y = 0 ∨ y < x) := by omega
  unfold less
  split
  · rename_i x y
    dsimp only
    split
    · rename_i hc
      have h1 := ae_on M h x w
      have h2 := ae_on M h y w
      refine tie_on h1 hn ?_
      show ((x.ev ρ w) / (y.ev ρ w)).toNat = 0 ∨ ((x.ev ρ w) / (y.ev ρ w)).toNat < _
      rw [BitVec.toNat_udiv]
      have hy : 1 < (y.ev ρ w).toNat := Nat.lt_of_lt_of_le (by decide) (Nat.le_trans hc h2.2.1)
      rcases Nat.eq_zero_or_pos (x.ev ρ w).toNat with h3 | h3
      · exact .inl (by rw [h3, Nat.zero_div])
      · exact .inr (Nat.div_lt_self h3 hy)
    · exact none_
  · rename_i x y
    dsimp only
    split
    · rename_i hc
      have h1 := ae_on M h x w
      have h2 := ae_on M h y w
      refine tie_on h1 hn ?_
      have hx : (x.ev ρ w).toNat < half w := Nat.lt_of_le_of_lt h1.2.2 hc.1
      have hy : 1 < (y.ev ρ w).toNat := Nat.lt_of_lt_of_le (by decide) (Nat.le_trans hc.2.1 h2.2.1)
      have hy' : (y.ev ρ w).toNat < half w := Nat.lt_of_le_of_lt h2.2.2 hc.2.2
      have ex : (x.ev ρ w).toInt = (x.ev ρ w).toNat := by
        rcases toInt_half (x.ev ρ w) with ⟨_, e⟩ | ⟨h3, _⟩
        · exact e
        · omega
      have ey : (y.ev ρ w).toInt = (y.ev ρ w).toNat := by
        rcases toInt_half (y.ev ρ w) with ⟨_, e⟩ | ⟨h3, _⟩
        · exact e
        · omega
      have hdiv : (A64Run.sdiv (x.ev ρ w) (y.ev ρ w)).toNat = (x.ev ρ w).toNat / (y.ev ρ w).toNat := by
        unfold A64Run.sdiv
        rw [ex, ey]
        split
        · rename_i hy0
          rw [beq_iff_eq] at hy0
          omega
        · rw [← Int.ofNat_tdiv, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (x.ev ρ w).isLt)
      show (A64Run.sdiv (x.ev ρ w) (y.ev ρ w)).toNat = 0 ∨ (A64Run.sdiv (x.ev ρ w) (y.ev ρ w)).toNat < (x.ev ρ w).toNat
      rw [hdiv]
      rcases Nat.eq_zero_or_pos (x.ev ρ w).toNat with h3 | h3
      · exact .inl (by rw [h3, Nat.zero_div])
      · exact .inr (Nat.div_lt_self h3 hy)
    · exact none_
  · rename_i x y
    dsimp only
    split
    · rename_i hc
      have h1 := ae_on M h x w
      have h2 := ae_on M h y w
      refine tie_on h1 hn ?_
      show ((x.ev ρ w) >>> ((y.ev ρ w).toNat % w.bits)).toNat = 0 ∨ ((x.ev ρ w) >>> ((y.ev ρ w).toNat % w.bits)).toNat < (x.ev ρ w).toNat
      have hy1 : 1 ≤ (y.ev ρ w).toNat := Nat.le_trans hc.1 h2.2.1
      have hy2 : (y.ev ρ w).toNat < w.bits := Nat.lt_of_le_of_lt h2.2.2 hc.2
      rw [Nat.mod_eq_of_lt hy2, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rcases Nat.eq_zero_or_pos (x.ev ρ w).toNat with h3 | h3
      · exact .inl (by rw [h3, Nat.zero_div])
      · exact .inr (Nat.div_lt_self h3 (Nat.one_lt_two_pow (by omega)))
    · exact none_
  · rename_i x y
    have h1 := ae_on M h x w
    have h2 := ae_on M h y w
    have h3 : (Rhs.ev ρ (.val (.bin .and x y)) w).toNat = (x.ev ρ w).toNat &&& (y.ev ρ w).toNat := BitVec.toNat_and _ _
    have l1 : (x.ev ρ w).toNat &&& (y.ev ρ w).toNat ≤ (x.ev ρ w).toNat := Nat.and_le_left
    have l2 : (x.ev ρ w).toNat &&& (y.ev ρ w).toNat ≤ (y.ev ρ w).toNat := Nat.and_le_right
    dsimp only
    split
    · rename_i hc
      refine tie_on h1 hn ?_
      have h4 := one_less h1 h2 hc
      rw [h3]
      omega
    · split
      · rename_i hc
        refine tie_on h2 hn ?_
        have h4 := one_less h2 h1 hc
        rw [h3]
        omega
      · exact none_
  · rename_i x y s
    split
    · rename_i hs
      refine apiece_on (ae_on M h x w) (ae_on M h y w) hn ?_
      have h3 : (Rhs.ev ρ (.val (.bin .add x (.shi .lsr y s))) w) - x.ev ρ w = (y.ev ρ w) >>> s := by
        show (x.ev ρ w + (y.ev ρ w) >>> s) - x.ev ρ w = _
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [h3, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rcases Nat.eq_zero_or_pos (y.ev ρ w).toNat with h2 | h2
      · exact .inl (by rw [h2, Nat.zero_div])
      · exact .inr (Nat.div_lt_self h2 (Nat.one_lt_two_pow (by omega)))
    · exact none_
  · rename_i x K
    split
    · rename_i hw
      subst hw
      refine tie_on (ae_on M h x .x) hn ?_
      have h3 : (Rhs.ev ρ (.val (.mulh false x (.lit K))) .x).toNat = (x.ev ρ .x).toNat * (BitVec.ofNat 64 K).toNat / 2 ^ 64 := by
        show (of64 .x (umulh (x.ev ρ .x) (BitVec.ofNat 64 K))).toNat = _
        unfold umulh
        have h4 : (x.ev ρ .x).toNat * (BitVec.ofNat 64 K).toNat / 2 ^ 64 < 2 ^ 64 :=
          Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_le (x.ev ρ .x).isLt (Nat.le_of_lt (BitVec.isLt _)) (by decide))
        exact (Nat.mod_eq_of_lt h4)
      rw [h3]
      have hK := (BitVec.ofNat 64 K).isLt
      rcases Nat.eq_zero_or_pos (x.ev ρ .x).toNat with h2 | h2
      · exact .inl (by rw [h2, Nat.zero_mul, Nat.zero_div])
      · exact .inr (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ 64)]; exact Nat.mul_lt_mul_of_pos_left hK h2))
    · exact none_
  · rename_i x s
    split
    · rename_i hs
      have h1 := ae_on M h x w
      intro p hp
      rcases List.mem_append.1 hp with hp | hq
      rcases List.mem_append.1 hp with hq | hq
      · refine tie_on h1 hn ?_ p hq
        show ((x.ev ρ w) >>> s).toNat = 0 ∨ ((x.ev ρ w) >>> s).toNat < _
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        rcases Nat.eq_zero_or_pos (x.ev ρ w).toNat with h2 | h2
        · exact .inl (by rw [h2, Nat.zero_div])
        · exact .inr (Nat.div_lt_self h2 (Nat.one_lt_two_pow (by omega)))
      · by_cases hw : w = .x
        · subst hw
          rw [ite_eq_left rfl] at hq
          exact share_on h e p hq
        · rw [ite_eq_right hw] at hq
          cases hq
      · refine under_on h h1 hn ?_ p hq
        show ((x.ev ρ w) >>> s).toNat ≤ _
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.div_le_self _ _
    · exact none_
  · rename_i x s
    dsimp only
    split
    · rename_i hc
      have h1 := ae_on M h x w
      refine tie_on h1 hn ?_
      have e : (x.ev ρ w).msb = false := by
        rw [BitVec.msb_eq_false_iff_two_mul_lt]
        have h2 := h1.2.2
        have h3 := hc.2
        rcases half_cases w with ⟨_, e1, f1⟩ | ⟨_, e1, f1⟩ <;> rw [e1] <;> rw [f1] at h3 <;> omega
      show ((x.ev ρ w).sshiftRight s).toNat = 0 ∨ ((x.ev ρ w).sshiftRight s).toNat < (x.ev ρ w).toNat
      rw [BitVec.sshiftRight_eq_of_msb_false e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rcases Nat.eq_zero_or_pos (x.ev ρ w).toNat with h2 | h2
      · exact .inl (by rw [h2, Nat.zero_div])
      · exact .inr (Nat.div_lt_self h2 (Nat.one_lt_two_pow (by omega)))
    · exact none_
  · rename_i a k i b
    split
    · rename_i w' a' b' hd
      dsimp only
      split
      · rename_i hc
        obtain ⟨c1, c2, c3, c4, hb⟩ := hc
        subst c1 c2 c3 c4
        exact tie_on (ae_on M h _ _) hn (.inr (rem_ok h hd hb))
      · exact none_
    · exact none_
  · exact none_

def swap (A : Abs) (x y : E) : E := match y with
  | .var k i => match defOf A i with
    | some (_, .bin .udiv _ _) => .bin .mul (.var k i) x
    | _ => .bin .mul x (.var k i)
  | y => .bin .mul x y

def deepE (M : List Nat) (A : Abs) (w : Width) : E → E
  | .bin .sdiv a b => if (ae M A a w).r.2 < half w ∧ (ae M A b w).r.2 < half w then .bin .udiv a b else .bin .sdiv a b
  | .bin .sub a (.bin .mul x y) => .bin .sub a (swap A x y)
  | .bin .sub a (.var k i) => match defOf A i with
    | some (w', .bin .mul x y) => if w' = w ∧ k = w then .bin .sub a (swap A x y) else .bin .sub a (.var k i)
    | _ => .bin .sub a (.var k i)
  | e => e

def known (M : List Nat) (A : Abs) (w : Width) (e : E) : E := match e with
  | .var k i => let r := (ae M A (.var k i) w).r; if r.1 = r.2 ∧ r.1 < 2 ^ 63 then .lit r.1 else .var k i
  | e => e

def knownE (M : List Nat) (A : Abs) (w : Width) : E → E
  | .bin o a b => .bin o (known M A w a) (known M A w b)
  | e => e

def deep (M : List Nat) (A : Abs) (w : Width) : Rhs → Rhs
  | .val e => .val (deepE M A w (knownE M A w e))
  | r => r

theorem known_ev {m : Mem} (h : A.on ρ m) (w : Width) (e : E) : (known M A w e).ev ρ w = e.ev ρ w := by
  unfold known
  split
  · rename_i k i
    dsimp only
    split
    · rename_i hc
      have hr := (ae_on M h (.var k i) w).2
      apply BitVec.eq_of_toNat_eq
      show (BitVec.ofNat w.bits _).toNat = _
      rw [BitVec.toNat_ofNat]
      have h1 : ((E.var k i).ev ρ w).toNat = (ae M A (.var k i) w).r.1 := by
        have h2 := hr.1; have h3 := hr.2; omega
      rw [← h1, Nat.mod_eq_of_lt (BitVec.isLt _)]
    · rfl
  · rfl

theorem knownE_ev {m : Mem} (h : A.on ρ m) (w : Width) (e : E) : (knownE M A w e).ev ρ w = e.ev ρ w := by
  unfold knownE
  split
  · simp only [E.ev, known_ev h]
  · rfl

theorem swap_ev (A : Abs) (x y : E) (w : Width) : (swap A x y).ev ρ w = (E.bin .mul x y).ev ρ w := by
  unfold swap
  split
  · split
    · exact BitVec.mul_comm _ _
    · rfl
  · rfl

theorem sdiv_small {n : Nat} {x y : BitVec n} (hx : x.msb = false) (hy : y.msb = false) : A64Run.sdiv x y = x / y := by
  have ex : x.toInt = (x.toNat : Int) := BitVec.toInt_eq_toNat_of_msb hx
  have ey : y.toInt = (y.toNat : Int) := BitVec.toInt_eq_toNat_of_msb hy
  apply BitVec.eq_of_toNat_eq
  unfold A64Run.sdiv
  rw [ex, ey, BitVec.toNat_udiv]
  split
  · rename_i h
    rw [beq_iff_eq] at h
    have : y.toNat = 0 := by omega
    rw [this, Nat.div_zero, BitVec.toNat_ofNat, Nat.zero_mod]
  · rw [← Int.ofNat_tdiv, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)

theorem half_msb {w : Width} {x : BitVec w.bits} (h : x.toNat < half w) : x.msb = false := by
  rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]
  exact Nat.not_le.2 h

theorem deep_ev {m : Mem} (h : A.on ρ m) (w : Width) (r : Rhs) : (deep M A w r).ev ρ w = r.ev ρ w := by
  cases r with
  | sel c a b => rfl
  | val e =>
    show (deepE M A w (knownE M A w e)).ev ρ w = e.ev ρ w
    rw [← knownE_ev h w e]
    generalize knownE M A w e = e
    unfold deepE
    split
    · rename_i a b
      split
      · rename_i hc
        exact (sdiv_small (half_msb (Nat.lt_of_le_of_lt (ae_on M h a w).2.2 hc.1)) (half_msb (Nat.lt_of_le_of_lt (ae_on M h b w).2.2 hc.2))).symm
      · rfl
    · rename_i a x y
      show a.ev ρ w - (swap A x y).ev ρ w = a.ev ρ w - (E.bin .mul x y).ev ρ w
      rw [swap_ev]
    · rename_i a k i
      split
      · rename_i w' x y hd
        split
        · rename_i hc
          obtain ⟨rfl, rfl⟩ := hc
          have h1 : ρ i = Val.mk k (E.ev ρ (.bin .mul x y) k) := h.ds _ (defOf_mem hd)
          show a.ev ρ k - (swap A x y).ev ρ k = a.ev ρ k - (E.var k i).ev ρ k
          rw [swap_ev]
          cases k <;> simp only [E.ev, h1] <;> rfl
        · rfl
      · rfl
    · rfl

def noteDef (n : Nat) (w : Width) : Rhs → List (Nat × Width × E)
  | .val (.bin .mul a b) => [(n, w, .bin .mul a b)]
  | .val (.bin .udiv a b) => [(n, w, .bin .udiv a b)]
  | .val (.bin .or a b) => [(n, w, .bin .or a b)]
  | .val (.bin .xor a b) => [(n, w, .bin .xor a b)]
  | .val (.bin .and a b) => [(n, w, .bin .and a b)]
  | .val (.shi .lsl a k) => [(n, w, .shi .lsl a k)]
  | .val (.shi .lsr a k) => [(n, w, .shi .lsr a k)]
  | _ => []

def kbE (A : Abs) (w : Width) : Rhs → Nat × Nat
  | .val e => kb A 5 e w
  | .sel _ a b => let p := kb A 5 a w; let q := kb A 5 b w; (p.1 &&& q.1, p.2 ||| q.2)

theorem kbE_on {m : Mem} (h : A.on ρ m) (w : Width) (r : Rhs) : Bits (kbE A w r) (r.ev ρ w).toNat := by
  cases r with
  | val e => exact kb_on h 5 e w
  | sel c a b =>
    intro j
    have h2 := kb_on h 5 a w j
    have h3 := kb_on h 5 b w j
    simp only [kbE, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true, Rhs.ev]
    split
    · exact ⟨fun h => h2.1 h.1, fun h => .inl (h2.2 h)⟩
    · exact ⟨fun h => h3.1 h.2, fun h => .inr (h3.2 h)⟩

def kbR (A : Abs) (n : Nat) (w : Width) (r : Rhs) : List (Nat × Nat × Nat) :=
  let p := kbE A w r
  if p.1 = 0 ∧ p.2 = 2 ^ w.bits - 1 then [] else [(n, p)]

theorem kbR_on {m : Mem} {n : Nat} {w : Width} (h : A.on ρ m) (r : Rhs) (e : ρ n = Val.mk w (r.ev ρ w)) : ∀ p ∈ kbR A n w r, Bits p.2 (sig ρ p.1).toNat := by
  have h1 : (sig ρ n).toNat = (r.ev ρ w).toNat := by unfold sig; rw [e, mk_at64, zx_toNat]
  intro p hp
  unfold kbR at hp
  dsimp only at hp
  split at hp
  · cases hp
  · rw [List.mem_singleton] at hp
    subst hp
    dsimp only
    rw [h1]
    exact kbE_on h w r

def Abs.bind (M : List Nat) (A : Abs) (n : Nat) (w : Width) (r : Rhs) : Abs :=
  let r := deep M A w r
  let B := A.push n w (aR M A w r)
  { B with fs := maskR M A n w r ++ extra M A n w r ++ B.fs, ds := noteDef n w r ++ B.ds, lt := less M A n w r ++ B.lt, bit := kbR A n w r ++ B.bit }

theorem Good.bind {n : Nat} {m : Mem} (h : Good n A ρ m) {r : Rhs} (hb : rbelow n r = true) (w : Width) :
    Good (n + 1) (A.bind M n w r) (ρ.set n (Val.mk w (r.ev ρ w))) m := by
  intro ρ' hρ
  obtain ⟨h1, h2⟩ := Agree.set hρ
  rw [← rev_agree h1 r hb w, ← deep_ev (M := M) (h ρ' h1) w r] at h2
  show (let r := deep M A w r; { A.push n w (aR M A w r) with fs := maskR M A n w r ++ extra M A n w r ++ (A.push n w (aR M A w r)).fs, ds := noteDef n w r ++ (A.push n w (aR M A w r)).ds, lt := less M A n w r ++ (A.push n w (aR M A w r)).lt, bit := kbR A n w r ++ (A.push n w (aR M A w r)).bit } : Abs).on ρ' m
  generalize deep M A w r = r at h2 ⊢
  have h3 := aR_on (M := M) (h ρ' h1) r w
  have h4 := push_on (h ρ' h1) h3 h2
  refine ⟨h4.vs, AllOn.app (AllOn.app (maskR_on (h ρ' h1) r h2) (extra_on (h ρ' h1) r h2)) h4.fs, h4.z, fun p hp => ?_, h4.up, fun p hp => (List.mem_append.1 hp).elim (less_on (h ρ' h1) r h2 p) (h4.lt p), h4.le,
    fun p hp => (List.mem_append.1 hp).elim (kbR_on (h ρ' h1) r h2 p) (h4.bit p)⟩
  rcases List.mem_append.1 hp with hp | hp
  · unfold noteDef at hp
    split at hp
    all_goals first
      | (rw [List.mem_singleton] at hp; subst hp; exact h2)
      | cases hp
  · exact h4.ds p hp

theorem Good.any {n : Nat} {m : Mem} (h : Good n A ρ m) (w : Width) (v : BitVec w.bits) :
    Good (n + 1) (A.push n w ⟨none, full w⟩) (ρ.set n (Val.mk w v)) m := by
  intro ρ' hρ
  obtain ⟨h1, h2⟩ := Agree.set hρ
  exact push_on (h ρ' h1) ⟨fun L e => (by cases e), full_lt v.isLt⟩ h2

theorem Good.when {n : Nat} {m : Mem} (h : Good n A ρ m) {c : Cnd} {t : Bool} (hb : cbelow n c = true) (e : c.ev ρ = t) :
    ∃ A', assume M A c t = some A' ∧ Good n A' ρ m := by
  obtain ⟨A', h1, _⟩ := assume_on (M := M) h.here e
  refine ⟨A', h1, fun ρ' hρ => ?_⟩
  obtain ⟨A'', h2, h3⟩ := assume_on (M := M) (h ρ' hρ) ((cev_agree hρ c hb).trans e)
  rw [h1] at h2
  cases h2
  exact h3

end A64Safe
