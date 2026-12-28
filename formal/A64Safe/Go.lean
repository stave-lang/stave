import A64Safe.Learn

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

section
variable (M : List Nat) (A : Abs) (w : Width)

def spanV (i : Nat) : Rng := match getV A.vs i with
  | some v => v.rng M A.fs i
  | none => (0, 2 ^ 64 - 1)

def parts : List (Nat × Nat) → Rng × Rng
  | [] => ((0, 0), (0, 0))
  | (i, k) :: t =>
    let (p, n) := parts t
    let r := spanV M A i
    if k < half w then ((p.1 + k * r.1, p.2 + k * r.2), n)
    else if k ≤ 2 ^ w.bits then (p, (n.1 + (2 ^ w.bits - k) * r.1, n.2 + (2 ^ w.bits - k) * r.2))
    else ((p.1 + k * r.1, p.2 + k * r.2), n)

def flat (P N : Rng) : Rng :=
  if N.2 ≤ P.1 ∧ P.2 < 2 ^ w.bits + N.1 then (P.1 - N.2, P.2 - N.1)
  else if P.2 < N.1 ∧ N.2 ≤ P.1 + 2 ^ w.bits then (P.1 + 2 ^ w.bits - N.2, P.2 + 2 ^ w.bits - N.1)
  else full w

def wide (L : Lin) : Rng :=
  let (P, N) := parts M A w L.l
  let c := L.c % 2 ^ w.bits
  meet (flat w (P.1 + c, P.2 + c) N) (flat w P (N.1 + (2 ^ w.bits - c), N.2 + (2 ^ w.bits - c)))

def near (L : Lin) (f : Fact) (r : Rng) : Rng :=
  if f.w = w ∧ r.2 + f.hi < 2 ^ w.bits then
    let k := wide M A w ((f.l.add L).norm w)
    meet r (k.1 - f.hi, k.2 - f.lo)
  else r

def bnd (L : Lin) : Rng := A.fs.foldl (fun r f => near M A w L f r) (uses M w L A.fs (uses M w L A.fs (wide M A w L)))

end

variable {M : List Nat} {A : Abs} {w : Width} {ρ : Env} {m : Mem}

theorem spanV_has (h : A.on ρ m) (i : Nat) : Rng.has (spanV M A i) (sig ρ i).toNat := by
  unfold spanV
  split
  · rename_i v hv; exact AV.rng_has h.fs (h.vs _ (getV_mem hv))
  · have := (sig ρ i).isLt; exact ⟨Nat.zero_le _, by show _ ≤ 2 ^ 64 - 1; omega⟩

theorem parts_has (h : A.on ρ m) (l : List (Nat × Nat)) : ∃ p q, Rng.has (parts M A w l).1 p ∧ Rng.has (parts M A w l).2 q ∧
    (nat w (vals (sig ρ) l) + q) % 2 ^ w.bits = p % 2 ^ w.bits := by
  induction l with
  | nil =>
    refine ⟨0, 0, ⟨Nat.le_refl _, Nat.le_refl _⟩, ⟨Nat.le_refl _, Nat.le_refl _⟩, ?_⟩
    show (nat w (BitVec.ofNat 64 0) + 0) % _ = _
    rw [nat_ofNat]; simp
  | cons e t ih =>
    obtain ⟨i, k⟩ := e
    obtain ⟨p, q, h1, h2, h3⟩ := ih
    have hs := spanV_has (M := M) h i
    have e1 : nat w (vals (sig ρ) ((i, k) :: t)) = (k * (sig ρ i).toNat + nat w (vals (sig ρ) t)) % 2 ^ w.bits := by
      simp only [vals, nat_add, nat_mul, nat_ofNat, nat_eq w (sig ρ i)]
      rw [← Nat.mul_mod, Nat.mod_add_mod]
    have l1 := Nat.mul_le_mul_left k hs.1
    have l2 := Nat.mul_le_mul_left k hs.2
    unfold parts
    dsimp only
    split
    · refine ⟨p + k * (sig ρ i).toNat, q, ⟨Nat.add_le_add h1.1 l1, Nat.add_le_add h1.2 l2⟩, h2, ?_⟩
      rw [e1]
      generalize k * (sig ρ i).toNat = z at *
      rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h3 ⊢ <;> omega
    · split
      · rename_i hk
        have l1 := Nat.mul_le_mul_left (2 ^ w.bits - k) hs.1
        have l2 := Nat.mul_le_mul_left (2 ^ w.bits - k) hs.2
        refine ⟨p, q + (2 ^ w.bits - k) * (sig ρ i).toNat, h1, ⟨Nat.add_le_add h2.1 l1, Nat.add_le_add h2.2 l2⟩, ?_⟩
        rw [e1]
        have e2 : (2 ^ w.bits - k) * (sig ρ i).toNat + k * (sig ρ i).toNat = 2 ^ w.bits * (sig ρ i).toNat := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hk]
        generalize (2 ^ w.bits - k) * (sig ρ i).toNat = y at *
        generalize k * (sig ρ i).toNat = z at *
        rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h3 e2 ⊢ <;> omega
      · refine ⟨p + k * (sig ρ i).toNat, q, ⟨Nat.add_le_add h1.1 l1, Nat.add_le_add h1.2 l2⟩, h2, ?_⟩
        rw [e1]
        generalize k * (sig ρ i).toNat = z at *
        rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h3 ⊢ <;> omega

theorem flat_has {P N : Rng} {p q v : Nat} (h1 : Rng.has P p) (h2 : Rng.has N q) (hv : v < 2 ^ w.bits)
    (h : (v + q) % 2 ^ w.bits = p % 2 ^ w.bits) : Rng.has (flat w P N) v := by
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  unfold flat
  split
  · rename_i hc
    have : v = p - q := by rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at hv h hc <;> omega
    exact ⟨by show P.1 - N.2 ≤ v; omega, by show v ≤ P.2 - N.1; omega⟩
  · split
    · rename_i hc
      have : v + q = p + 2 ^ w.bits := by rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at hv h hc ⊢ <;> omega
      exact ⟨by show P.1 + _ - N.2 ≤ v; omega, by show v ≤ P.2 + _ - N.1; omega⟩
    · exact full_lt hv

theorem wide_has (h : A.on ρ m) (L : Lin) : Rng.has (wide M A w L) (nat w (L.val (sig ρ))) := by
  obtain ⟨p, q, h1, h2, h3⟩ := parts_has (M := M) (w := w) h L.l
  have hv := nat_lt w (L.val (sig ρ))
  have e : nat w (L.val (sig ρ)) = (L.c + nat w (vals (sig ρ) L.l)) % 2 ^ w.bits := by
    simp only [Lin.val, nat_add, nat_ofNat]; rw [Nat.mod_add_mod]
  unfold wide
  dsimp only
  have hc := Nat.mod_lt L.c (Nat.two_pow_pos w.bits)
  refine meet_has (flat_has (p := p + L.c % 2 ^ w.bits) (q := q) ⟨Nat.add_le_add_right h1.1 _, Nat.add_le_add_right h1.2 _⟩ h2 hv ?_)
    (flat_has (p := p) (q := q + (2 ^ w.bits - L.c % 2 ^ w.bits)) h1 ⟨Nat.add_le_add_right h2.1 _, Nat.add_le_add_right h2.2 _⟩ hv ?_)
  · rw [e]
    rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h3 ⊢ <;> omega
  · rw [e]
    rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h3 ⊢ <;> omega

theorem near_has (h : A.on ρ m) (L : Lin) {f : Fact} (hf : f.on (sig ρ)) {r : Rng} (hr : Rng.has r (nat w (L.val (sig ρ)))) :
    Rng.has (near M A w L f r) (nat w (L.val (sig ρ))) := by
  unfold near
  split
  · rename_i hc
    obtain ⟨hw, hc⟩ := hc
    subst hw
    refine meet_has hr ?_
    have h1 := wide_has (M := M) (w := f.w) h ((f.l.add L).norm f.w)
    rw [nat_norm, Lin.val_add, nat_add] at h1
    obtain ⟨f1, f2⟩ := hf
    have r2 := hr.2
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    obtain ⟨k1, k2⟩ := h1
    exact ⟨by show _ - _ ≤ _; omega, by show _ ≤ _ - _; omega⟩
  · exact hr

theorem fold_near (h : A.on ρ m) (L : Lin) : ∀ (fs : List Fact) (r : Rng), (∀ f ∈ fs, f.on (sig ρ)) → Rng.has r (nat w (L.val (sig ρ))) →
    Rng.has (fs.foldl (fun r f => near M A w L f r) r) (nat w (L.val (sig ρ)))
  | [], _, _, hr => hr
  | f :: t, _, hf, hr => fold_near h L t _ (fun g hg => hf g (List.mem_cons_of_mem _ hg)) (near_has h L (hf f List.mem_cons_self) hr)

theorem bnd_has (h : A.on ρ m) (L : Lin) : Rng.has (bnd M A w L) (nat w (L.val (sig ρ))) :=
  fold_near h L _ _ h.fs (uses_has h.fs (uses_has h.fs (wide_has h L)))

def ar (M : List Nat) (A : Abs) (e : E) (w : Width) (ok : Rng → Bool) : Rng :=
  let a := ae M A e w
  if ok a.r then a.r else match a.l with
    | some L => meet a.r (bnd M A w L)
    | none => a.r

theorem ar_has (h : A.on ρ m) (e : E) (w : Width) (ok : Rng → Bool) : Rng.has (ar M A e w ok) (e.ev ρ w).toNat := by
  have h5 := ae_on M h e w
  unfold ar
  dsimp only
  split
  · exact h5.2
  · split
    · rename_i L hL
      refine meet_has h5.2 ?_
      have h7 := bnd_has (M := M) (w := w) h L
      rwa [← lin_nat h5 L hL] at h7
    · exact h5.2

structure Arg where
  w : Width
  e : AE
  z : Option Lin
  deriving Repr

def small (M : List Nat) (A : Abs) (L : Lin) : Bool :=
  let r := parts M A .x L.l
  decide (r.2.2 = 0) && decide (r.1.2 + L.c < 2 ^ 32)

theorem small_ok (h : A.on ρ m) {L : Lin} (e : small M A L = true) : (L.val (sig ρ)).toNat < 2 ^ 32 := by
  unfold small at e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨p, q, h1, h2, h3⟩ := parts_has (M := M) (w := .x) h L.l
  have h4 := h1.2
  have h5 := h2.2
  have h6 : nat .x (vals (sig ρ) L.l) = (vals (sig ρ) L.l).toNat := rfl
  have h7 := (vals (sig ρ) L.l).isLt
  rw [h6] at h3
  simp only [Width.bits] at h3
  have h8 : L.val (sig ρ) = BitVec.ofNat 64 L.c + vals (sig ρ) L.l := rfl
  rw [h8, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def zl (M : List Nat) (A : Abs) (w : Width) (e : E) : Option Lin :=
  if w = .x then (ae M A e .x).l else match e with
    | .lit n => some (.num (n % 2 ^ 32))
    | e => match (ae M A e .w).l with
      | some L => if small M A (L.norm .w) then some (L.norm .w) else (ae M A (.low e) .x).l
      | none => (ae M A (.low e) .x).l

def argOf (M : List Nat) (A : Abs) (p : Width × E) : Arg := ⟨p.1, ae M A p.2 p.1, zl M A p.1 p.2⟩

theorem zl_ok (h : A.on ρ m) (w : Width) (e : E) {L : Lin} (hl : zl M A w e = some L) : zx w (e.ev ρ w) = L.val (sig ρ) := by
  unfold zl at hl
  split at hl
  · rename_i hw; subst hw; exact (ae_on M h e .x).1 L hl
  · rename_i hw
    have hw : w = .w := by cases w; rfl; exact absurd rfl hw
    subst hw
    split at hl
    · cases hl
      rw [Lin.val_num]
      apply BitVec.eq_of_toNat_eq
      rw [zx_toNat]
      simp only [E.ev, BitVec.toNat_ofNat, Width.bits]
      omega
    · have low := (ae_on M h (.low e) .x).1 L
      split at hl
      · rename_i N hN
        split at hl
        · rename_i hs
          cases hl
          have h1 := small_ok h hs
          have h2 : (e.ev ρ .w).toNat = nat .w (N.val (sig ρ)) := congrArg _ ((ae_on M h e .w).1 N hN)
          rw [← nat_norm, nat_w] at h2
          apply BitVec.eq_of_toNat_eq
          rw [zx_toNat, h2, Nat.mod_eq_of_lt h1]
        · exact low hl
      · exact low hl

def subL (w : Width) (av : List Arg) : List (Nat × Nat) → Option Lin
  | [] => some (.num 0)
  | (j, k) :: t => match av[j]?, subL w av t with
    | some a, some y => (if w = .w then a.e.l else a.z).map fun x => (x.scale k).add y
    | _, _ => none

def Lin.sub? (w : Width) (av : List Arg) (L : Lin) : Option Lin := (subL w av L.l).map fun x => ((Lin.num L.c).add x).norm w

theorem arg_at {ρ' : Env} {as : List (Width × E)} (hρ : Agree as.length ρ' (envOf (argVals ρ as))) {j : Nat} {a : Arg}
    (h : (as.map (argOf M A))[j]? = some a) : ∃ p, as[j]? = some p ∧ a = argOf M A p ∧ sig ρ' j = zx p.1 (p.2.ev ρ p.1) := by
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨p, h1, h2⟩ := h
  refine ⟨p, h1, h2.symm, ?_⟩
  have hj : j < as.length := by
    rcases Nat.lt_or_ge j as.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at h1; cases h1
  unfold sig
  rw [hρ j hj]
  simp only [envOf, argVals, List.getD_eq_getElem?_getD, List.getElem?_map, h1, Option.map_some, Option.getD_some, mk_at64]

theorem subL_ok (h : A.on ρ m) {ρ' : Env} {as : List (Width × E)} (hρ : Agree as.length ρ' (envOf (argVals ρ as))) (w : Width) :
    ∀ (l : List (Nat × Nat)) (L : Lin), subL w (as.map (argOf M A)) l = some L → of64 w (vals (sig ρ') l) = of64 w (L.val (sig ρ))
  | [], L, e => by cases e; rw [Lin.val_num]; rfl
  | (j, k) :: t, L, e => by
    unfold subL at e
    split at e
    · rename_i a y h1 h2
      have ih := subL_ok h hρ w t y h2
      obtain ⟨p, h3, rfl, h4⟩ := arg_at hρ h1
      rw [Option.map_eq_some_iff] at e
      obtain ⟨x, h5, rfl⟩ := e
      have h6 : of64 w (sig ρ' j) = of64 w (x.val (sig ρ)) := by
        rw [h4]
        cases w with
        | w =>
          rw [ite_eq_left rfl] at h5
          have h7 := (ae_on M h p.2 p.1).1 x h5
          rw [h7]
          cases p.1
          · exact of64_zx .w _
          · rfl
        | x =>
          rw [ite_eq_right (by simp)] at h5
          exact congrArg _ (zl_ok h p.1 p.2 h5)
      simp only [vals, Lin.val_add, Lin.val_scale, of64_add, of64_mul, ih, h6]
    · cases e

theorem sub_ok (h : A.on ρ m) {ρ' : Env} {as : List (Width × E)} (hρ : Agree as.length ρ' (envOf (argVals ρ as))) {w : Width}
    {L L' : Lin} (e : L.sub? w (as.map (argOf M A)) = some L') : nat w (L.val (sig ρ')) = nat w (L'.val (sig ρ)) := by
  unfold Lin.sub? at e
  rw [Option.map_eq_some_iff] at e
  obtain ⟨x, h1, rfl⟩ := e
  have := subL_ok h hρ w _ _ h1
  unfold nat
  rw [Lin.val_norm, Lin.val_add, Lin.val_num, Lin.val, of64_add, of64_add, this]

abbrev Rank := List (Width × Lin)

def rk (ρ : Env) (r : Rank) : List Nat := r.map fun p => nat p.1 (p.2.val (sig ρ))

def lexlt : List Nat → List Nat → Prop
  | b :: bs, a :: as => b < a ∨ (b ≤ a ∧ lexlt bs as)
  | _, _ => False

def rel (M : List Nat) (A : Abs) (w : Width) (s D : Lin) : Option Bool :=
  let a := bnd M A w s
  let c := (s.c + (2 ^ w.bits - D.c % 2 ^ w.bits)) % 2 ^ w.bits
  if A.lt.any (fun p => decide (p.1 = w ∧ p.2.1 = D.norm w ∧ p.2.2 = s.norm w)) then some (decide (1 ≤ a.1))
  else if 1 ≤ a.1 ∧ A.lt.any (fun p => decide (p.1 = w ∧ p.2.2 = s.norm w ∧ ((s.sub p.2.1).add (.num (2 ^ w.bits - 1))).norm w = D.norm w)) then some true
  else if D.l = s.l ∧ c = 0 then some false
  else if D.l = s.l ∧ c ≤ a.1 then some true
  else
    let b := bnd M A w D
    if b.2 < a.1 then some true else if b.2 ≤ a.1 then some false else none

def lexDec (M : List Nat) (A : Abs) (av : List Arg) : Rank → Rank → Bool
  | (w, s) :: ss, (w', d) :: ds =>
    if w = w' then match d.sub? w av with
      | none => false
      | some D => match rel M A w (s.norm w) D with
        | some true => true
        | some false => lexDec M A av ss ds
        | none => false
    else false
  | _, _ => false

theorem rel_ok (h : A.on ρ m) {s D : Lin} {t : Bool} (e : rel M A w s D = some t) :
    nat w (D.val (sig ρ)) ≤ nat w (s.val (sig ρ)) ∧ (t = true → nat w (D.val (sig ρ)) < nat w (s.val (sig ρ))) := by
  have h1 := bnd_has (M := M) (w := w) h s
  have h2 := bnd_has (M := M) (w := w) h D
  have hc := Nat.mod_lt D.c (Nat.two_pow_pos w.bits)
  have key : D.l = s.l → nat w (s.val (sig ρ)) = (nat w (D.val (sig ρ)) + (s.c + (2 ^ w.bits - D.c % 2 ^ w.bits)) % 2 ^ w.bits) % 2 ^ w.bits := by
    intro hl
    simp only [Lin.val, hl, nat_add, nat_ofNat]
    rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at hc ⊢ <;> omega
  unfold rel at e
  dsimp only at e
  have hd := nat_lt w (D.val (sig ρ))
  split at e
  · rename_i hh
    cases e
    rw [List.any_eq_true] at hh
    obtain ⟨⟨k, a, b⟩, hp, hq⟩ := hh
    simp only [decide_eq_true_eq] at hq
    obtain ⟨rfl, rfl, rfl⟩ := hq
    have := h.lt _ hp
    simp only [nat_norm] at this
    have h5 := h1.1
    refine ⟨by omega, fun ht => ?_⟩
    rw [decide_eq_true_eq] at ht
    omega
  split at e
  · rename_i hh
    cases e
    obtain ⟨hs, hh⟩ := hh
    rw [List.any_eq_true] at hh
    obtain ⟨⟨k, a, b⟩, hp, hq⟩ := hh
    simp only [decide_eq_true_eq] at hq
    obtain ⟨rfl, rfl, hq⟩ := hq
    have h3 := h.lt _ hp
    simp only [nat_norm] at h3
    have h4 := congrArg (fun L => nat k (L.val (sig ρ))) hq
    simp only [nat_norm, Lin.val_add, Lin.val_sub, Lin.val_num, nat_add, nat_sub, nat_ofNat] at h4
    have h5 := Nat.le_trans hs h1.1
    have h6 := nat_lt k (s.val (sig ρ))
    have h7 := nat_lt k (a.val (sig ρ))
    have : nat k (D.val (sig ρ)) < nat k (s.val (sig ρ)) := by
      rcases bits_cases k with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h4 h6 h7 <;> omega
    exact ⟨Nat.le_of_lt this, fun _ => this⟩
  split at e
  · rename_i hh
    cases e
    have := key hh.1
    rw [hh.2, Nat.add_zero, Nat.mod_eq_of_lt hd] at this
    exact ⟨by omega, fun h => by cases h⟩
  · split at e
    · rename_i h3 h4
      cases e
      have h5 := key h4.1
      have h6 : (s.c + (2 ^ w.bits - D.c % 2 ^ w.bits)) % 2 ^ w.bits ≠ 0 := fun h => h3 ⟨h4.1, h⟩
      have h7 := Nat.le_trans h4.2 h1.1
      generalize (s.c + (2 ^ w.bits - D.c % 2 ^ w.bits)) % 2 ^ w.bits = c at *
      have : nat w (D.val (sig ρ)) < nat w (s.val (sig ρ)) := by
        rw [h5] at h7 ⊢
        by_cases hh : nat w (D.val (sig ρ)) + c < 2 ^ w.bits
        · rw [Nat.mod_eq_of_lt hh]; omega
        · rw [Nat.mod_eq_sub_mod (by omega)] at h7
          have := Nat.mod_le (nat w (D.val (sig ρ)) + c - 2 ^ w.bits) (2 ^ w.bits)
          omega
      exact ⟨by omega, fun _ => this⟩
    · split at e
      · cases e
        have := h1.1; have := h2.2
        exact ⟨by omega, fun _ => by omega⟩
      · split at e
        · cases e
          have := h1.1; have := h2.2
          exact ⟨by omega, fun h => by cases h⟩
        · cases e

theorem lexDec_ok (h : A.on ρ m) {ρ' : Env} {as : List (Width × E)} (hρ : Agree as.length ρ' (envOf (argVals ρ as))) :
    ∀ (s d : Rank), lexDec M A (as.map (argOf M A)) s d = true → lexlt (rk ρ' d) (rk ρ s)
  | (w, s) :: ss, (w', d) :: ds, e => by
    unfold lexDec at e
    split at e
    · rename_i hw
      subst hw
      split at e
      · cases e
      · rename_i D hD
        have h1 := sub_ok h hρ hD
        show nat w (d.val (sig ρ')) < nat w (s.val (sig ρ)) ∨ _
        rw [h1]
        split at e
        · rename_i hr
          have := (rel_ok h hr).2 rfl
          rw [nat_norm] at this
          exact .inl this
        · rename_i hr
          have := (rel_ok h hr).1
          rw [nat_norm] at this
          refine .inr ⟨?_, lexDec_ok h hρ ss ds e⟩
          show nat w (d.val (sig ρ')) ≤ nat w (s.val (sig ρ))
          rw [h1]
          exact this
        · cases e
    · cases e
  | [], _, e => by cases e
  | _ :: _, [], e => by cases e

def enc : List Nat → Nat
  | [] => 0
  | a :: t => a * (2 ^ 64) ^ t.length + enc t

theorem enc_lt : ∀ {l : List Nat}, (∀ a ∈ l, a < 2 ^ 64) → enc l < (2 ^ 64) ^ l.length
  | [], _ => by simp [enc]
  | a :: t, h => by
    have h1 := enc_lt (l := t) fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h2 := h a List.mem_cons_self
    have h3 := Nat.mul_le_mul_right ((2 ^ 64) ^ t.length) (Nat.succ_le_of_lt h2)
    have h4 : (2 ^ 64) ^ (t.length + 1) = 2 ^ 64 * (2 ^ 64) ^ t.length := Nat.pow_succ'
    rw [Nat.succ_mul, ← h4] at h3
    show a * (2 ^ 64) ^ t.length + enc t < (2 ^ 64) ^ (t.length + 1)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 _) h3

theorem enc_mono : ∀ {b a : List Nat}, (∀ x ∈ b, x < 2 ^ 64) → b.length = a.length → lexlt b a → enc b < enc a
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | b :: bs, a :: as, hb, hl, h => by
    have hl : bs.length = as.length := Nat.succ.inj hl
    have hb' : ∀ x ∈ bs, x < 2 ^ 64 := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    show b * (2 ^ 64) ^ bs.length + enc bs < a * (2 ^ 64) ^ as.length + enc as
    rw [← hl]
    rcases h with h | ⟨h, h2⟩
    · have h1 := enc_lt hb'
      have h3 := Nat.mul_le_mul_right ((2 ^ 64) ^ bs.length) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at h3
      omega
    · have h1 := enc_mono hb' hl h2
      have h3 := Nat.mul_le_mul_right ((2 ^ 64) ^ bs.length) h
      omega

theorem rk_lt (ρ : Env) (r : Rank) : ∀ a ∈ rk ρ r, a < 2 ^ 64 := by
  intro a ha
  simp only [rk, List.mem_map] at ha
  obtain ⟨p, _, rfl⟩ := ha
  have := nat_lt p.1 (p.2.val (sig ρ))
  rcases bits_cases p.1 with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at this <;> omega

end A64Safe
