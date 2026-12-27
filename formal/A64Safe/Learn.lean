import A64Safe.Dom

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

def half (w : Width) : Nat := 2 ^ (w.bits - 1)

def sgn (w : Width) (s : Nat) (a b : AE) : List Fact :=
  if a.r.2 < half w then order w s a ⟨b.l, (b.r.1, min b.r.2 (half w - 1))⟩
  else if b.r.2 = 0 ∧ s = 1 then mk w a.l (max a.r.1 (half w)) a.r.2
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
  have h3 := ha.2.2
  have h4 := hb.2.2
  have h5 := y.isLt
  have h6 := x.isLt
  split
  · rename_i hc
    refine order_on s ha (b := ⟨b.l, (b.r.1, min b.r.2 (half w - 1))⟩) (y := y) ⟨hb.1, hb.2.1, ?_⟩ (by omega)
    show _ ≤ min _ _
    omega
  · split
    · rename_i hc
      exact mk_on (lin_nat ha) (by have := ha.2.1; omega) h3
    · intro f hf; cases hf

variable (M : List Nat) (A : Abs)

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

def assume (M : List Nat) (A : Abs) (c : Cnd) (t : Bool) : Option Abs :=
  let fs := learn M A c t
  if fs.any (fun f => decide (f.hi < f.lo)) then none else some { A with fs := fs ++ A.fs }

theorem assume_on {m : Mem} (h : A.on ρ m) {c : Cnd} {t : Bool} (e : c.ev ρ = t) : ∃ A', assume M A c t = some A' ∧ A'.on ρ m := by
  have h1 := learn_on (M := M) h c t e
  unfold assume
  dsimp only
  rw [ite_eq_right]
  · exact ⟨_, rfl, h.vs, AllOn.app h1 h.fs, h.z, h.ds, h.up, h.lt⟩
  · intro h2
    rw [List.any_eq_true] at h2
    obtain ⟨f, h3, h4⟩ := h2
    rw [decide_eq_true_eq] at h4
    have := h1 f h3
    exact absurd (Nat.le_trans this.1 this.2) (by omega)

def hull : Option AE → Option AE → Width → AE
  | some a, some b, _ => ⟨none, (min a.r.1 b.r.1, max a.r.2 b.r.2)⟩
  | some a, none, _ => a
  | none, some b, _ => b
  | none, none, w => ⟨none, full w⟩

def aR (M : List Nat) (A : Abs) (w : Width) : Rhs → AE
  | .val e => ae M A e w
  | .sel c a b => hull ((assume M A c true).map fun A => ae M A a w) ((assume M A c false).map fun A => ae M A b w) w

theorem aR_on {m : Mem} (h : A.on ρ m) (r : Rhs) (w : Width) : (aR M A w r).on ρ w (r.ev ρ w) := by
  cases r with
  | val e => exact ae_on M h e w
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

theorem mk_at64 (w : Width) (v : BitVec w.bits) : (Val.mk w v).at64 = zx w v := by cases w <;> rfl

theorem push_on {m : Mem} {n : Nat} {v : BitVec w.bits} (h : A.on ρ m) (ha : a.on ρ w v) (e : ρ n = Val.mk w v) : (A.push n w a).on ρ m := by
  have h1 : sig ρ n = zx w v := by unfold sig; rw [e, mk_at64]
  refine ⟨fun p hp => ?_, h.fs, h.z, h.ds, h.up, h.lt⟩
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

def defOf (A : Abs) (i : Nat) : Option (Width × E) := A.ds.lookup i

def leftover (w : Width) (n : Nat) (a : AE) (C : Nat) : List Fact :=
  match a.l with
  | some L => let R := (L.sub ((Lin.atom n).scale C)).norm w
    ⟨w, R, 0, C - 1⟩ :: (if w = .x ∧ C ≤ 2 ^ 32 then [⟨.w, R.norm .w, 0, C - 1⟩] else [])
  | none => []

def extra (M : List Nat) (A : Abs) (n : Nat) (w : Width) : Rhs → List Fact
  | .val (.bin .udiv x (.lit C)) => if 1 ≤ C ∧ C < 2 ^ w.bits then leftover w n (ae M A x w) C else []
  | .val (.shi .lsr (.var .x p) s) => if w = .x then match defOf A p with
      | some (.x, .bin .mul x (.lit K)) =>
        let a := ae M A x .x
        let C := (2 ^ s + K - 1) / K
        if s < 64 ∧ 1 ≤ K ∧ K < 2 ^ 64 ∧ 1 ≤ C ∧ 2 ^ s ≤ C * K ∧ a.r.2 * K < 2 ^ 64 ∧ a.r.2 * (C * K - 2 ^ s) < 2 ^ s then leftover .x n a C else []
      | _ => []
    else []
  | .val (.bin .sub a (.bin .mul (.var k i) b)) => match defOf A i with
    | some (w', .bin .udiv a' b') =>
      let y := ae M A b w
      if w' = w ∧ k = w ∧ a' = a ∧ b' = b ∧ 1 ≤ y.r.1 then
        let me : AE := ⟨some (.atom n), full w⟩
        order w 1 me y
      else []
    | _ => []
  | _ => []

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

theorem tie_on {n : Nat} {x v : BitVec w.bits} (ha : a.on ρ w x) (hn : sig ρ n = zx w v) (h : v.toNat < x.toNat) :
    ∀ p ∈ tie n w a, nat p.1 (p.2.1.val (sig ρ)) < nat p.1 (p.2.2.val (sig ρ)) := by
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
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · cases hq
  · cases hp

def less (M : List Nat) (A : Abs) (n : Nat) (w : Width) : Rhs → List (Width × Lin × Lin)
  | .val (.bin .udiv x (.lit C)) => let a := ae M A x w; if 2 ≤ C ∧ C < 2 ^ w.bits ∧ 1 ≤ a.r.1 then tie n w a else []
  | .val (.bin .and x y) =>
    let a := ae M A x w
    let b := ae M A y w
    if 1 ≤ a.r.1 ∧ (dif a b).map (fun L => L.norm w) = some (.num 1) then tie n w a
    else if 1 ≤ b.r.1 ∧ (dif b a).map (fun L => L.norm w) = some (.num 1) then tie n w b else []
  | .val (.shi .lsr x s) =>
    let a := ae M A x w
    if 1 ≤ s ∧ 1 ≤ a.r.1 then tie n w a else match x with
      | .var .x p => if w = .x then match defOf A p with
        | some (.x, .bin .mul y (.lit K)) =>
          let a := ae M A y .x
          let C := (2 ^ s + K - 1) / K
          if K < 2 ^ 64 ∧ 2 ≤ C ∧ 2 ^ s ≤ C * K ∧ a.r.2 * K < 2 ^ 64 ∧ a.r.2 * (C * K - 2 ^ s) < 2 ^ s ∧ 1 ≤ a.r.1 then tie n .x a else []
        | _ => []
        else []
      | _ => []
  | .val (.bin .sub a (.bin .mul (.var k i) b)) => match defOf A i with
    | some (w', .bin .udiv a' b') =>
      let y := ae M A b w
      if w' = w ∧ k = w ∧ a' = a ∧ b' = b ∧ 1 ≤ y.r.1 then tie n w y else []
    | _ => []
  | _ => []

theorem one_less {x y : BitVec w.bits} (ha : a.on ρ w x) (hb : b.on ρ w y) (h0 : 1 ≤ a.r.1)
    (h : (dif a b).map (fun L => L.norm w) = some (.num 1)) : y.toNat < x.toNat := by
  rw [Option.map_eq_some_iff] at h
  obtain ⟨L, h1, h2⟩ := h
  have h3 := dif_nat ha hb L h1
  rw [← nat_norm, h2, Lin.val_num, nat_ofNat] at h3
  have h4 := Nat.le_trans h0 ha.2.1
  have h5 := x.isLt
  have h6 := y.isLt
  rw [BitVec.toNat_sub] at h3
  rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h3 h5 h6 <;> omega

theorem less_on {m : Mem} {n : Nat} (h : A.on ρ m) (r : Rhs) (e : ρ n = Val.mk w (r.ev ρ w)) :
    ∀ p ∈ less M A n w r, nat p.1 (p.2.1.val (sig ρ)) < nat p.1 (p.2.2.val (sig ρ)) := by
  have none_ : ∀ p ∈ ([] : List (Width × Lin × Lin)), nat p.1 (p.2.1.val (sig ρ)) < nat p.1 (p.2.2.val (sig ρ)) := by intro f hf; cases hf
  have hn : sig ρ n = zx w (r.ev ρ w) := by unfold sig; rw [e, mk_at64]
  unfold less
  split
  · rename_i x C
    dsimp only
    split
    · rename_i hc
      have h1 := ae_on M h x w
      refine tie_on h1 hn ?_
      show ((x.ev ρ w) / BitVec.ofNat w.bits C).toNat < _
      rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.2.1]
      exact Nat.div_lt_self (Nat.lt_of_lt_of_le hc.2.2 h1.2.1) hc.1
    · exact none_
  · rename_i x y
    have h1 := ae_on M h x w
    have h2 := ae_on M h y w
    have h3 : (Rhs.ev ρ (.val (.bin .and x y)) w).toNat = (x.ev ρ w).toNat &&& (y.ev ρ w).toNat := BitVec.toNat_and _ _
    dsimp only
    split
    · rename_i hc
      refine tie_on h1 hn ?_
      rw [h3]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (one_less h1 h2 hc.1 hc.2)
    · split
      · rename_i hc
        refine tie_on h2 hn ?_
        rw [h3]
        exact Nat.lt_of_le_of_lt Nat.and_le_left (one_less h2 h1 hc.1 hc.2)
      · exact none_
  · rename_i x s
    have h1 := ae_on M h x w
    dsimp only
    split
    · rename_i hc
      refine tie_on h1 hn ?_
      show ((x.ev ρ w) >>> s).toNat < _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_self (Nat.lt_of_lt_of_le hc.2 h1.2.1) (Nat.one_lt_two_pow (by omega))
    · split
      · rename_i p
        split
        · rename_i hw
          subst hw
          split
          · rename_i y K hd
            split
            · rename_i hc
              obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
              have h2 := ae_on M h y .x
              have h3 := quot_ok h e hd c1 c4
              have h4 := magic (Nat.two_pow_pos s) c3 h2.2.2 c5
              rw [← h3, hn, zx_toNat] at h4
              refine tie_on h2 hn ?_
              have h5 := Nat.le_trans c6 h2.2.1
              have h6 := Nat.le_trans (Nat.mul_le_mul_right _ c2) h4.1
              omega
            · exact none_
          · exact none_
        · exact none_
      · exact none_
  · rename_i a k i b
    split
    · rename_i w' a' b' hd
      dsimp only
      split
      · rename_i hc
        obtain ⟨c1, c2, c3, c4, hb⟩ := hc
        subst c1 c2 c3 c4
        exact tie_on (ae_on M h _ _) hn (rem_ok h hd hb)
      · exact none_
    · exact none_
  · exact none_

def noteDef (n : Nat) (w : Width) : Rhs → List (Nat × Width × E)
  | .val (.bin .mul a (.lit k)) => [(n, w, .bin .mul a (.lit k))]
  | .val (.bin .udiv a b) => [(n, w, .bin .udiv a b)]
  | _ => []

def Abs.bind (M : List Nat) (A : Abs) (n : Nat) (w : Width) (r : Rhs) : Abs :=
  let B := A.push n w (aR M A w r)
  { B with fs := extra M A n w r ++ B.fs, ds := noteDef n w r ++ B.ds, lt := less M A n w r ++ B.lt }

theorem Good.bind {n : Nat} {m : Mem} (h : Good n A ρ m) {r : Rhs} (hb : rbelow n r = true) (w : Width) :
    Good (n + 1) (A.bind M n w r) (ρ.set n (Val.mk w (r.ev ρ w))) m := by
  intro ρ' hρ
  obtain ⟨h1, h2⟩ := Agree.set hρ
  have h3 := aR_on (M := M) (h ρ' h1) r w
  rw [← rev_agree h1 r hb w] at h2
  have h4 := push_on (h ρ' h1) h3 h2
  refine ⟨h4.vs, AllOn.app (extra_on (h ρ' h1) r h2) h4.fs, h4.z, fun p hp => ?_, h4.up, fun p hp => (List.mem_append.1 hp).elim (less_on (h ρ' h1) r h2 p) (h4.lt p)⟩
  rcases List.mem_append.1 hp with hp | hp
  · unfold noteDef at hp
    split at hp
    · rw [List.mem_singleton] at hp; subst hp; exact h2
    · rw [List.mem_singleton] at hp; subst hp; exact h2
    · cases hp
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
