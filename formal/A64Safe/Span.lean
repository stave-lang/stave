import A64Safe.Dom

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

def half (w : Width) : Nat := 2 ^ (w.bits - 1)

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

def wide0 (L : Lin) : Rng :=
  let (P, N) := parts M A w L.l
  let c := L.c % 2 ^ w.bits
  meet (flat w (P.1 + c, P.2 + c) N) (flat w P (N.1 + (2 ^ w.bits - c), N.2 + (2 ^ w.bits - c)))

def twin (L : Lin) (f : Fact) : Bool := match L.l, f.l.l with
  | [p], [q, r] => p == q || p == r
  | _, _ => false

def paired (L : Lin) (f : Fact) (r : Rng) : Rng :=
  if f.w = w ∧ twin L f = true then
    let k := wide0 M A w ((f.l.sub L).norm w)
    let r := if r.2 + k.2 < 2 ^ w.bits then meet r (f.lo - k.2, f.hi - k.1) else r
    let k := wide0 M A w ((L.sub f.l).norm w)
    if k.2 + f.hi < 2 ^ w.bits then meet r (k.1 + f.lo, k.2 + f.hi) else r
  else r

def still (fs : List Fact) (p : Nat × Nat) : Bool :=
  decide (p.2 % 2 ^ 16 = 0) && fs.any fun f => decide (f.hi = 0 ∧ f.l.c = 0) && match f.l.l with
    | [q] => decide (q.1 = p.1 ∧ 2 ^ (64 - w.bits) * p.2 % (2 ^ (64 - f.w.bits) * q.2) = 0)
    | _ => false

def dropped (L : Lin) : Lin := ⟨L.c, L.l.filter fun p => !still w A.fs p⟩

def brief (L : Lin) : Rng := wide0 M A w (dropped A w L)

def wide (L : Lin) : Rng := match L.l with
  | [_] => A.fs.foldl (fun r f => paired M A w L f r) (wide0 M A w (dropped A w L))
  | _ => wide0 M A w (dropped A w L)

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

theorem wide0_has (h : A.on ρ m) (L : Lin) : Rng.has (wide0 M A w L) (nat w (L.val (sig ρ))) := by
  obtain ⟨p, q, h1, h2, h3⟩ := parts_has (M := M) (w := w) h L.l
  have hv := nat_lt w (L.val (sig ρ))
  have e : nat w (L.val (sig ρ)) = (L.c + nat w (vals (sig ρ) L.l)) % 2 ^ w.bits := by
    simp only [Lin.val, nat_add, nat_ofNat]; rw [Nat.mod_add_mod]
  unfold wide0
  dsimp only
  have hc := Nat.mod_lt L.c (Nat.two_pow_pos w.bits)
  refine meet_has (flat_has (p := p + L.c % 2 ^ w.bits) (q := q) ⟨Nat.add_le_add_right h1.1 _, Nat.add_le_add_right h1.2 _⟩ h2 hv ?_)
    (flat_has (p := p) (q := q + (2 ^ w.bits - L.c % 2 ^ w.bits)) h1 ⟨Nat.add_le_add_right h2.1 _, Nat.add_le_add_right h2.2 _⟩ hv ?_)
  · rw [e]
    rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h3 ⊢ <;> omega
  · rw [e]
    rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h3 ⊢ <;> omega

theorem paired_has (h : A.on ρ m) (L : Lin) {f : Fact} (hf : f.on (sig ρ)) {r : Rng} (hr : Rng.has r (nat w (L.val (sig ρ)))) :
    Rng.has (paired M A w L f r) (nat w (L.val (sig ρ))) := by
  unfold paired
  split
  · rename_i hc
    obtain ⟨hw, _⟩ := hc
    subst hw
    dsimp only
    obtain ⟨f1, f2⟩ := hf
    have first : Rng.has (if r.2 + (wide0 M A f.w ((f.l.sub L).norm f.w)).2 < 2 ^ f.w.bits then
        meet r (f.lo - (wide0 M A f.w ((f.l.sub L).norm f.w)).2, f.hi - (wide0 M A f.w ((f.l.sub L).norm f.w)).1) else r) (nat f.w (L.val (sig ρ))) := by
      split
      · rename_i hc
        refine meet_has hr ?_
        have h1 := wide0_has (M := M) (w := f.w) h ((f.l.sub L).norm f.w)
        have h2 : nat f.w (f.l.val (sig ρ)) = (nat f.w ((f.l.sub L).val (sig ρ)) + nat f.w (L.val (sig ρ))) % 2 ^ f.w.bits := by
          rw [← nat_add, Lin.val_sub, BitVec.sub_add_cancel]
        rw [nat_norm] at h1
        obtain ⟨k1, k2⟩ := h1
        have r2 := hr.2
        rw [Nat.mod_eq_of_lt (by omega)] at h2
        exact ⟨by show _ - _ ≤ _; omega, by show _ ≤ _ - _; omega⟩
      · exact hr
    split
    · rename_i hc
      refine meet_has first ?_
      have h1 := wide0_has (M := M) (w := f.w) h ((L.sub f.l).norm f.w)
      have h2 : nat f.w (L.val (sig ρ)) = (nat f.w ((L.sub f.l).val (sig ρ)) + nat f.w (f.l.val (sig ρ))) % 2 ^ f.w.bits := by
        rw [← nat_add, Lin.val_sub, BitVec.sub_add_cancel]
      rw [nat_norm] at h1
      obtain ⟨k1, k2⟩ := h1
      rw [Nat.mod_eq_of_lt (by omega)] at h2
      rw [h2]
      exact ⟨Nat.add_le_add k1 f1, Nat.add_le_add k2 f2⟩
    · exact first
  · exact hr

theorem nat_scale (w : Width) (k : Nat) (v : BitVec 64) : nat w (BitVec.ofNat 64 k * v) = k * v.toNat % 2 ^ w.bits := by
  rw [nat_mul, nat_ofNat, nat_eq, ← Nat.mul_mod]

theorem pow_gap (w : Width) : 2 ^ (64 - w.bits) * 2 ^ w.bits = 2 ^ 64 := by cases w <;> decide

theorem still_on {fs : List Fact} (h : ∀ f ∈ fs, f.on (sig ρ)) {p : Nat × Nat} (hp : still w fs p = true) :
    nat w (BitVec.ofNat 64 p.2 * sig ρ p.1) = 0 := by
  unfold still at hp
  rw [Bool.and_eq_true, List.any_eq_true] at hp
  obtain ⟨_, f, hf, hp⟩ := hp
  rw [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hi, hc⟩, hp⟩ := hp
  split at hp
  · rename_i q hq
    rw [decide_eq_true_eq] at hp
    have h1 := (h f hf).2
    rw [hi] at h1
    have h2 : nat f.w (BitVec.ofNat 64 q.2 * sig ρ q.1) = 0 := by
      have : f.l.val (sig ρ) = BitVec.ofNat 64 q.2 * sig ρ q.1 := by
        unfold Lin.val
        rw [hc, hq]
        simp [vals]
      rw [← this]; omega
    rw [nat_scale] at h2 ⊢
    have h3 := Nat.mul_dvd_mul_left (2 ^ (64 - f.w.bits)) (Nat.dvd_of_mod_eq_zero h2)
    rw [pow_gap, ← Nat.mul_assoc] at h3
    have h4 : 2 ^ 64 ∣ 2 ^ (64 - w.bits) * p.2 * (sig ρ q.1).toNat :=
      Nat.dvd_trans h3 (Nat.mul_dvd_mul_right (Nat.dvd_of_mod_eq_zero hp.2) _)
    rw [← pow_gap w, Nat.mul_assoc, hp.1] at h4
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) h4)
  · cases hp

theorem dropped_nat (h : ∀ f ∈ A.fs, f.on (sig ρ)) (L : Lin) : nat w ((dropped A w L).val (sig ρ)) = nat w (L.val (sig ρ)) := by
  have key : ∀ l : List (Nat × Nat), nat w (vals (sig ρ) (l.filter fun p => !still w A.fs p)) = nat w (vals (sig ρ) l) := by
    intro l
    induction l with
    | nil => rfl
    | cons p t ih =>
      rw [List.filter_cons]
      cases hp : still w A.fs p with
      | true =>
        rw [Bool.not_true, ite_eq_right Bool.false_ne_true, ih]
        show _ = nat w (BitVec.ofNat 64 p.2 * sig ρ p.1 + vals (sig ρ) t)
        rw [nat_add, still_on h hp, Nat.zero_add, Nat.mod_eq_of_lt (nat_lt w _)]
      | false =>
        rw [Bool.not_false, ite_eq_left rfl]
        show nat w (BitVec.ofNat 64 p.2 * sig ρ p.1 + _) = nat w (BitVec.ofNat 64 p.2 * sig ρ p.1 + vals (sig ρ) t)
        rw [nat_add, ih, ← nat_add]
  have h2 := key L.l
  show nat w (BitVec.ofNat 64 L.c + vals (sig ρ) (L.l.filter fun p => !still w A.fs p)) = nat w (BitVec.ofNat 64 L.c + vals (sig ρ) L.l)
  rw [nat_add, h2, ← nat_add]

theorem brief_has (h : A.on ρ m) (L : Lin) : Rng.has (brief M A w L) (nat w (L.val (sig ρ))) := by
  unfold brief
  rw [← dropped_nat h.fs L]
  exact wide0_has h _

theorem fold_paired (h : A.on ρ m) (L : Lin) : ∀ (fs : List Fact) (r : Rng), (∀ f ∈ fs, f.on (sig ρ)) → Rng.has r (nat w (L.val (sig ρ))) →
    Rng.has (fs.foldl (fun r f => paired M A w L f r) r) (nat w (L.val (sig ρ)))
  | [], _, _, hr => hr
  | f :: t, _, hf, hr => fold_paired h L t _ (fun g hg => hf g (List.mem_cons_of_mem _ hg)) (paired_has h L (hf f List.mem_cons_self) hr)

theorem wide_has (h : A.on ρ m) (L : Lin) : Rng.has (wide M A w L) (nat w (L.val (sig ρ))) := by
  unfold wide
  split
  · refine fold_paired h L _ _ h.fs ?_
    rw [← dropped_nat h.fs L]
    exact wide0_has h _
  · rw [← dropped_nat h.fs L]
    exact wide0_has h _

def against (f g : Fact) : Bool :=
  if f.w = g.w then
    let s := (f.l.add g.l).norm f.w
    s.l.isEmpty && decide (s.c < f.lo + g.lo ∧ f.hi + g.hi < s.c + 2 ^ f.w.bits)
  else false

def touches (c f : Lin) : Bool := match f.l with
  | [p] => c.l.any (·.1 == p.1)
  | [p, q] => c.l.any fun x => x.1 == p.1 || x.1 == q.1
  | _ => false

def trade (w : Width) (cs : List Lin) (f : Fact) : List Lin :=
  if f.lo ≠ f.hi then cs else if !(cs.any (touches · f.l)) then cs else
  if f.w = w ∧ f.lo = f.hi ∧ cs.length ≤ 6 then
    cs ++ (cs.flatMap fun c => [((c.sub f.l).add (.num f.lo)).norm w, ((c.add f.l).sub (.num f.lo)).norm w].filter fun d => decide (d.l.length ≤ 2 ∧ d.l.length ≤ c.l.length))
  else cs

def trades (w : Width) (fs : List Fact) (L : Lin) : List Lin := fs.foldl (trade w) [L]

def joined (A : Abs) (w : Width) (L : Lin) (f : Fact) (r : Rng) : Rng :=
  if !(touches L f.l) then r else
  let d := (L.sub f.l).norm w
  if f.w = w ∧ d.l.length ≤ 1 then
    let k := wide0 [] A w d
    if k.2 + f.hi < 2 ^ w.bits then meet r (k.1 + f.lo, k.2 + f.hi)
    else if 2 ^ w.bits ≤ k.1 + f.lo ∧ k.2 + f.hi < 2 ^ w.bits + 2 ^ w.bits then meet r (k.1 + f.lo - 2 ^ w.bits, k.2 + f.hi - 2 ^ w.bits) else r
  else r

def outOf (A : Abs) (w : Width) (L : Lin) (lo hi : Nat) : Bool :=
  (trades w A.fs L).any fun c =>
    let r := A.fs.foldl (fun r f => joined A w c f r) (wide0 [] A w c)
    decide (hi < r.1) || decide (r.2 < lo)

def times (k : Nat) (g : Fact) : Fact := if k * g.hi < 2 ^ g.w.bits then ⟨g.w, (g.l.scale k).norm g.w, k * g.lo, k * g.hi⟩ else g

def ratio (w : Width) (L : Lin) : Nat := match L.l with
  | (_, a) :: _ => min a (2 ^ w.bits - a)
  | [] => 1

def matched (A : Abs) (f : Fact) : Bool :=
  (trades f.w A.fs f.l).any fun c => let k := ratio f.w c; decide (k ≤ 4096) && A.fs.any fun g => decide (g.l.l.length = 2) && touches c g.l && against ⟨f.w, c, f.lo, f.hi⟩ (times k g)

def lost (A : Abs) (f : Fact) : Bool :=
  decide (2 ≤ f.l.l.length ∧ f.l.l.length ≤ 3) && (matched A f || outOf A f.w f.l f.lo f.hi ||
    (decide (1 ≤ f.lo ∧ f.hi < 2 ^ f.w.bits) && outOf A f.w ((f.l.scale minus1).norm f.w) (2 ^ f.w.bits - f.hi) (2 ^ f.w.bits - f.lo)))

def off (A : Abs) (f : Fact) : Bool :=
  decide (f.hi < f.lo) || (let r := wide [] A f.w f.l; decide (f.hi < r.1) || decide (r.2 < f.lo)) || (decide (f.l.l.length = 2) && A.fs.any (against f)) || lost A f

theorem against_no {σ : Sub} {f g : Fact} (hf : f.on σ) (hg : g.on σ) : against f g = false := by
  cases h : against f g with
  | false => rfl
  | true =>
    unfold against at h
    split at h
    · rename_i h1
      dsimp only at h
      rw [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨h4, h2, h3⟩ := h
      have h5 := nat_norm σ f.w (f.l.add g.l)
      have h6 : nat f.w (((f.l.add g.l).norm f.w).val σ) = ((f.l.add g.l).norm f.w).c := by
        unfold Lin.val
        rw [h4]
        show nat f.w (BitVec.ofNat 64 _ + 0#64) = _
        rw [BitVec.add_zero, nat_ofNat]
        show _ % _ % _ = _ % _
        rw [Nat.mod_mod]
      have h7 : ((f.l.add g.l).norm f.w).c < 2 ^ f.w.bits := Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [h6, Lin.val_add, nat_add] at h5
      generalize ((f.l.add g.l).norm f.w).c = c at *
      obtain ⟨a1, a2⟩ := hf
      obtain ⟨b1, b2⟩ := hg
      rw [← h1] at b1 b2
      generalize nat f.w (f.l.val σ) = x at *
      generalize nat f.w (g.l.val σ) = y at *
      by_cases hs : x + y < 2 ^ f.w.bits
      · rw [Nat.mod_eq_of_lt hs] at h5; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h5; omega
    · cases h

theorem trades_on {σ : Sub} (L : Lin) : ∀ (fs : List Fact) (cs : List Lin), (∀ f ∈ fs, f.on σ) → (∀ c ∈ cs, nat w (c.val σ) = nat w (L.val σ)) →
    ∀ c ∈ fs.foldl (trade w) cs, nat w (c.val σ) = nat w (L.val σ)
  | [], _, _, h => h
  | f :: t, cs, hf, h => by
    refine trades_on L t _ (fun g hg => hf g (List.mem_cons_of_mem _ hg)) ?_
    unfold trade
    split
    · exact h
    split
    · exact h
    by_cases hc : f.w = w ∧ f.lo = f.hi ∧ cs.length ≤ 6
    · rw [ite_eq_left hc]
      obtain ⟨hw, he, _⟩ := hc
      obtain ⟨f1, f2⟩ := hf f List.mem_cons_self
      rw [hw] at f1 f2
      have h0 : nat w (f.l.val σ) = f.lo := by omega
      have h9 : of64 w (f.l.val σ) = of64 w (BitVec.ofNat 64 f.lo) := by
        apply BitVec.eq_of_toNat_eq
        show nat w _ = nat w _
        rw [nat_ofNat, h0, Nat.mod_eq_of_lt]
        rw [← h0]; exact nat_lt _ _
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact h c hc
      · rw [List.mem_flatMap] at hc
        obtain ⟨d, hd, hc⟩ := hc
        rw [List.mem_filter] at hc
        rw [← h d hd]
        rcases List.mem_cons.1 hc.1 with rfl | hc
        · rw [nat_norm, Lin.val_add, Lin.val_sub, Lin.val_num]
          unfold nat
          rw [of64_add, of64_sub, h9, BitVec.sub_add_cancel]
        · rw [List.mem_singleton] at hc
          subst hc
          rw [nat_norm, Lin.val_sub, Lin.val_add, Lin.val_num]
          unfold nat
          rw [of64_sub, of64_add, h9, BitVec.add_sub_cancel]
    · rw [ite_eq_right hc]
      exact h

theorem joined_has (h : A.on ρ m) (L : Lin) {f : Fact} (hf : f.on (sig ρ)) {r : Rng} (hr : Rng.has r (nat w (L.val (sig ρ)))) :
    Rng.has (joined A w L f r) (nat w (L.val (sig ρ))) := by
  unfold joined
  dsimp only
  split
  · exact hr
  split
  · rename_i hc
    obtain ⟨hw, _⟩ := hc
    subst hw
    have h1 := wide0_has (M := []) (w := f.w) h ((L.sub f.l).norm f.w)
    have h2 : nat f.w (L.val (sig ρ)) = (nat f.w ((L.sub f.l).val (sig ρ)) + nat f.w (f.l.val (sig ρ))) % 2 ^ f.w.bits := by
      rw [← nat_add, Lin.val_sub, BitVec.sub_add_cancel]
    rw [nat_norm] at h1
    obtain ⟨k1, k2⟩ := h1
    obtain ⟨f1, f2⟩ := hf
    split
    · refine meet_has hr ?_
      rw [Nat.mod_eq_of_lt (by omega)] at h2
      rw [h2]
      exact ⟨Nat.add_le_add k1 f1, Nat.add_le_add k2 f2⟩
    · split
      · refine meet_has hr ?_
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2
        rw [h2]
        exact ⟨by show _ - _ ≤ _; omega, by show _ ≤ _ - _; omega⟩
      · exact hr
  · exact hr

theorem fold_joined (h : A.on ρ m) (L : Lin) : ∀ (fs : List Fact) (r : Rng), (∀ f ∈ fs, f.on (sig ρ)) → Rng.has r (nat w (L.val (sig ρ))) →
    Rng.has (fs.foldl (fun r f => joined A w L f r) r) (nat w (L.val (sig ρ)))
  | [], _, _, hr => hr
  | f :: t, _, hf, hr => fold_joined h L t _ (fun g hg => hf g (List.mem_cons_of_mem _ hg)) (joined_has h L (hf f List.mem_cons_self) hr)

theorem outOf_no (h : A.on ρ m) {L : Lin} {lo hi : Nat} (h1 : lo ≤ nat w (L.val (sig ρ))) (h2 : nat w (L.val (sig ρ)) ≤ hi) : outOf A w L lo hi = false := by
  unfold outOf
  rw [List.any_eq_false]
  intro c hc
  have e := trades_on (w := w) (σ := sig ρ) L A.fs [L] h.fs (fun d hd => by rw [List.mem_singleton.1 hd]) c hc
  have h3 := fold_joined h c A.fs _ h.fs (wide0_has (M := []) (w := w) h c)
  rw [e] at h3
  obtain ⟨a, b⟩ := h3
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
  omega

theorem times_on {σ : Sub} {g : Fact} (h : g.on σ) (k : Nat) : (times k g).on σ := by
  unfold times
  split
  · rename_i hk
    obtain ⟨h1, h2⟩ := h
    have h3 : nat g.w (((g.l.scale k).norm g.w).val σ) = k * nat g.w (g.l.val σ) := by
      rw [nat_norm, Lin.val_scale, nat_mul, nat_ofNat, Nat.mod_mul_mod, Nat.mod_eq_of_lt]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k h2) hk
    show _ ≤ nat g.w _ ∧ nat g.w _ ≤ _
    rw [h3]
    exact ⟨Nat.mul_le_mul_left k h1, Nat.mul_le_mul_left k h2⟩
  · exact h

theorem matched_no (h : A.on ρ m) {f : Fact} (hf : f.on (sig ρ)) : matched A f = false := by
  unfold matched
  rw [List.any_eq_false]
  intro c hc
  dsimp only
  rw [Bool.and_eq_true, List.any_eq_true]
  rintro ⟨_, g, hg, hx⟩
  have e := trades_on (w := f.w) (σ := sig ρ) f.l A.fs [f.l] h.fs (fun d hd => by rw [List.mem_singleton.1 hd]) c hc
  have h1 : (⟨f.w, c, f.lo, f.hi⟩ : Fact).on (sig ρ) := by
    show _ ≤ nat f.w _ ∧ nat f.w _ ≤ _
    rw [e]; exact hf
  rw [against_no h1 (times_on (h.fs g hg) _), Bool.and_false] at hx
  cases hx

theorem lost_no (h : A.on ρ m) {f : Fact} (hf : f.on (sig ρ)) : lost A f = false := by
  have h0 := matched_no h hf
  obtain ⟨f1, f2⟩ := hf
  unfold lost
  rw [h0, outOf_no h f1 f2, Bool.false_or, Bool.false_or, Bool.and_eq_false_iff]
  right
  cases hd : decide (1 ≤ f.lo ∧ f.hi < 2 ^ f.w.bits) with
  | false => rfl
  | true =>
    rw [decide_eq_true_eq] at hd
    rw [Bool.true_and]
    have h3 := nat_norm (sig ρ) f.w (f.l.scale minus1)
    rw [Lin.val_scale, minus1_mul] at h3
    have h4 : nat f.w (-(f.l.val (sig ρ))) = 2 ^ f.w.bits - nat f.w (f.l.val (sig ρ)) := by
      have h5 := nat_lt f.w (f.l.val (sig ρ))
      rw [← BitVec.zero_sub]
      unfold nat at h5 f1 ⊢
      rw [of64_sub, BitVec.toNat_sub, show (of64 f.w 0#64).toNat = 0 by cases f.w <;> rfl, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    exact outOf_no h (by rw [h3, h4]; omega) (by rw [h3, h4]; omega)

theorem off_no (h : A.on ρ m) {f : Fact} (hf : f.on (sig ρ)) : off A f = false := by
  have h1 := wide_has (M := []) (w := f.w) h f.l
  obtain ⟨a1, a2⟩ := id hf
  obtain ⟨b1, b2⟩ := h1
  unfold off
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨⟨⟨by omega, by omega, by omega⟩, .inr ?_⟩, lost_no h hf⟩
  rw [List.any_eq_false]
  intro g hg
  rw [against_no hf (h.fs g hg)]
  exact Bool.false_ne_true

end A64Safe
