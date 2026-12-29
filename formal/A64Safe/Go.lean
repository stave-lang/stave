import A64Safe.Learn

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

section

variable (M : List Nat) (A : Abs) (w : Width)

def near (L : Lin) (f : Fact) (r : Rng) : Rng :=
  if f.w = w ∧ r.2 + f.hi < 2 ^ w.bits then
    let k := brief M A w ((f.l.add L).norm w)
    meet r (k.1 - f.hi, k.2 - f.lo)
  else r

def mults (w : Width) (a b : List (Nat × Nat)) : List (Nat × Bool × Nat) :=
  let h := 2 ^ (w.bits - 1)
  let t := 2 ^ w.bits
  (a.filterMap fun p => match b.lookup p.1 with
    | none => none
    | some q =>
      let x := if p.2 < h then p.2 else t - p.2
      let y := if q < h then q else t - q
      let g := Nat.gcd x y
      if x = 0 ∨ y = 0 ∨ 2 ^ 20 ≤ y / g ∨ 2 ^ 12 ≤ x / g then none else some (x / g, decide (p.2 < h) != decide (q < h), y / g)).eraseDups

def step (L : Lin) (f : Fact) (r : Rng) : Bool × Nat → Rng
  | (true, k) =>
    if k * f.hi < 2 ^ w.bits then
      let z := wide M A w ((L.add (f.l.scale k)).norm w)
      if r.2 + k * f.hi < 2 ^ w.bits ∨ k * f.hi ≤ z.1 then meet r (z.1 - k * f.hi, z.2 - k * f.lo) else r
    else r
  | (false, k) =>
    if k * f.hi < 2 ^ w.bits then
      let z := wide M A w ((L.sub (f.l.scale k)).norm w)
      let r := if z.2 + k * f.hi < 2 ^ w.bits then meet r (z.1 + k * f.lo, z.2 + k * f.hi) else r
      let z := wide M A w (((f.l.scale k).sub L).norm w)
      if r.2 + z.2 < 2 ^ w.bits ∨ z.2 ≤ k * f.lo then meet r (k * f.lo - z.2, k * f.hi - z.1) else r
    else r

def stepBy (L : Lin) (f : Fact) (r : Rng) (c : Nat × Bool × Nat) : Rng :=
  if c.1 = 1 then step M A w L f r c.2
  else if 0 < c.1 ∧ c.1 * r.2 < 2 ^ w.bits then
    let q := step M A w (L.scale c.1) f (c.1 * r.1, c.1 * r.2) c.2
    meet r ((q.1 + (c.1 - 1)) / c.1, q.2 / c.1)
  else r

def above (L : Lin) (f : Fact) (r : Rng) : Rng :=
  if f.w = w then (mults w f.l.l L.l).foldl (stepBy M A w L f) r else r

def bnd0 (L : Lin) : Rng := A.fs.foldl (fun r f => above M A w L f (near M A w L f r)) (uses M w L A.fs (uses M w L A.fs (wide M A w L)))

def swapped (L : Lin) (f : Fact) : List Lin :=
  if f.w = w ∧ f.lo = f.hi then (mults w f.l.l L.l).filterMap fun c =>
    let N := (if c.2.1 then (L.add (f.l.scale c.2.2)).sub (.num (c.2.2 * f.lo)) else (L.sub (f.l.scale c.2.2)).add (.num (c.2.2 * f.lo))).norm w
    if c.1 = 1 ∧ N.l.length ≤ max 2 L.l.length then some N else none
  else []

def bnd (L : Lin) : Rng := ((A.fs.flatMap (swapped w L)).eraseDups).foldl (fun r N => meet r (bnd0 M A w N)) (bnd0 M A w L)

end

variable {M : List Nat} {A : Abs} {w : Width} {ρ : Env} {m : Mem}

theorem near_has (h : A.on ρ m) (L : Lin) {f : Fact} (hf : f.on (sig ρ)) {r : Rng} (hr : Rng.has r (nat w (L.val (sig ρ)))) :
    Rng.has (near M A w L f r) (nat w (L.val (sig ρ))) := by
  unfold near
  split
  · rename_i hc
    obtain ⟨hw, hc⟩ := hc
    subst hw
    refine meet_has hr ?_
    have h1 := brief_has (M := M) (w := f.w) h ((f.l.add L).norm f.w)
    rw [nat_norm, Lin.val_add, nat_add] at h1
    obtain ⟨f1, f2⟩ := hf
    have r2 := hr.2
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    obtain ⟨k1, k2⟩ := h1
    exact ⟨by show _ - _ ≤ _; omega, by show _ ≤ _ - _; omega⟩
  · exact hr

theorem scaled_nat {f : Fact} (hf : f.on (sig ρ)) (k : Nat) (hk : k * f.hi < 2 ^ f.w.bits) :
    nat f.w ((f.l.scale k).val (sig ρ)) = k * nat f.w (f.l.val (sig ρ)) := by
  have h := Nat.le_trans (Nat.mul_le_mul_left k hf.2) (Nat.le_refl _)
  rw [Lin.val_scale, nat_mul, nat_ofNat, Nat.mod_mul_mod, Nat.mod_eq_of_lt (by omega)]

theorem step_has (h : A.on ρ m) (L : Lin) {f : Fact} (hf : f.on (sig ρ)) (c : Bool × Nat) {r : Rng} (hr : Rng.has r (nat f.w (L.val (sig ρ)))) :
    Rng.has (step M A f.w L f r c) (nat f.w (L.val (sig ρ))) := by
  obtain ⟨b, k⟩ := c
  have l1 := Nat.mul_le_mul_left k hf.1
  have l2 := Nat.mul_le_mul_left k hf.2
  cases b with
  | true =>
    unfold step
    dsimp only
    split
    · rename_i hk
      split
      · rename_i hc
        refine meet_has hr ?_
        have h1 := wide_has (M := M) (w := f.w) h ((L.add (f.l.scale k)).norm f.w)
        have hr2 := hr.2
        have hn := nat_lt f.w (L.val (sig ρ))
        rw [nat_norm, Lin.val_add, nat_add, scaled_nat hf k hk] at h1
        have h2 : (nat f.w (L.val (sig ρ)) + k * nat f.w (f.l.val (sig ρ))) % 2 ^ f.w.bits = nat f.w (L.val (sig ρ)) + k * nat f.w (f.l.val (sig ρ)) := by
          obtain ⟨k1, _⟩ := h1
          rcases bits_cases f.w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at hc hk hn k1 ⊢ <;> omega
        rw [h2] at h1
        obtain ⟨k1, k2⟩ := h1
        exact ⟨by show _ - _ ≤ _; omega, by show _ ≤ _ - _; omega⟩
      · exact hr
    · exact hr
  | false =>
    unfold step
    dsimp only
    split
    · rename_i hk
      have hs := scaled_nat hf k hk
      have one : Rng.has (if (wide M A f.w ((L.sub (f.l.scale k)).norm f.w)).2 + k * f.hi < 2 ^ f.w.bits then
          meet r ((wide M A f.w ((L.sub (f.l.scale k)).norm f.w)).1 + k * f.lo, (wide M A f.w ((L.sub (f.l.scale k)).norm f.w)).2 + k * f.hi) else r)
          (nat f.w (L.val (sig ρ))) := by
        split
        · refine meet_has hr ?_
          have h1 := wide_has (M := M) (w := f.w) h ((L.sub (f.l.scale k)).norm f.w)
          have h2 : nat f.w (L.val (sig ρ)) = (nat f.w ((L.sub (f.l.scale k)).val (sig ρ)) + nat f.w ((f.l.scale k).val (sig ρ))) % 2 ^ f.w.bits := by
            rw [← nat_add, Lin.val_sub, BitVec.sub_add_cancel]
          rw [nat_norm] at h1
          rw [hs] at h2
          obtain ⟨k1, k2⟩ := h1
          rw [h2, Nat.mod_eq_of_lt (by omega)]
          exact ⟨by show _ + _ ≤ _; omega, by show _ ≤ _ + _; omega⟩
        · exact hr
      revert one
      generalize (if (wide M A f.w ((L.sub (f.l.scale k)).norm f.w)).2 + k * f.hi < 2 ^ f.w.bits then
          meet r ((wide M A f.w ((L.sub (f.l.scale k)).norm f.w)).1 + k * f.lo, (wide M A f.w ((L.sub (f.l.scale k)).norm f.w)).2 + k * f.hi) else r) = r'
      intro one
      split
      · rename_i hc
        refine meet_has one ?_
        have h1 := wide_has (M := M) (w := f.w) h (((f.l.scale k).sub L).norm f.w)
        have h2 : nat f.w ((f.l.scale k).val (sig ρ)) = (nat f.w (((f.l.scale k).sub L).val (sig ρ)) + nat f.w (L.val (sig ρ))) % 2 ^ f.w.bits := by
          rw [← nat_add, Lin.val_sub, BitVec.sub_add_cancel]
        rw [nat_norm] at h1
        have hr2 := one.2
        obtain ⟨k1, k2⟩ := h1
        have hn := nat_lt f.w (L.val (sig ρ))
        have hm := nat_lt f.w (((f.l.scale k).sub L).val (sig ρ))
        rw [hs] at h2
        have h2 : k * nat f.w (f.l.val (sig ρ)) = nat f.w (((f.l.scale k).sub L).val (sig ρ)) + nat f.w (L.val (sig ρ)) := by
          rcases bits_cases f.w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at hc hk hn hm h2 <;> omega
        exact ⟨by show _ - _ ≤ _; omega, by show _ ≤ _ - _; omega⟩
      · exact one
    · exact hr

theorem stepBy_has (h : A.on ρ m) (L : Lin) {f : Fact} (hf : f.on (sig ρ)) (c : Nat × Bool × Nat) {r : Rng} (hr : Rng.has r (nat f.w (L.val (sig ρ)))) :
    Rng.has (stepBy M A f.w L f r c) (nat f.w (L.val (sig ρ))) := by
  obtain ⟨s, c⟩ := c
  unfold stepBy
  dsimp only
  split
  · exact step_has h L hf c hr
  · split
    · rename_i hc
      obtain ⟨h0, hc⟩ := hc
      have l1 := Nat.mul_le_mul_left s hr.1
      have l2 := Nat.mul_le_mul_left s hr.2
      have e : nat f.w ((L.scale s).val (sig ρ)) = s * nat f.w (L.val (sig ρ)) := by
        rw [Lin.val_scale, nat_mul, nat_ofNat, Nat.mod_mul_mod, Nat.mod_eq_of_lt (by omega)]
      have h1 := step_has (M := M) h (L.scale s) hf c (r := (s * r.1, s * r.2)) (by rw [e]; exact ⟨l1, l2⟩)
      rw [e] at h1
      refine meet_has hr ⟨?_, ?_⟩
      · show (_ + (s - 1)) / s ≤ _
        rw [Nat.div_le_iff_le_mul_add_pred h0]
        have := h1.1
        omega
      · exact (Nat.le_div_iff_mul_le h0).2 (by rw [Nat.mul_comm]; exact h1.2)
    · exact hr

theorem above_has (h : A.on ρ m) (L : Lin) {f : Fact} (hf : f.on (sig ρ)) {r : Rng} (hr : Rng.has r (nat w (L.val (sig ρ)))) :
    Rng.has (above M A w L f r) (nat w (L.val (sig ρ))) := by
  unfold above
  split
  · rename_i hw
    subst hw
    generalize mults f.w f.l.l L.l = cs
    induction cs generalizing r with
    | nil => exact hr
    | cons c t ih => exact ih (stepBy_has h L hf c hr)
  · exact hr

theorem fold_near (h : A.on ρ m) (L : Lin) : ∀ (fs : List Fact) (r : Rng), (∀ f ∈ fs, f.on (sig ρ)) → Rng.has r (nat w (L.val (sig ρ))) →
    Rng.has (fs.foldl (fun r f => above M A w L f (near M A w L f r)) r) (nat w (L.val (sig ρ)))
  | [], _, _, hr => hr
  | f :: t, _, hf, hr => fold_near h L t _ (fun g hg => hf g (List.mem_cons_of_mem _ hg)) (above_has h L (hf f List.mem_cons_self) (near_has h L (hf f List.mem_cons_self) hr))

theorem bnd0_has (h : A.on ρ m) (L : Lin) : Rng.has (bnd0 M A w L) (nat w (L.val (sig ρ))) :=
  fold_near h L _ _ h.fs (uses_has h.fs (uses_has h.fs (wide_has h L)))

theorem swapped_nat {L N : Lin} {f : Fact} (hf : f.on (sig ρ)) (hN : N ∈ swapped w L f) : nat w (N.val (sig ρ)) = nat w (L.val (sig ρ)) := by
  unfold swapped at hN
  split at hN
  · rename_i hc
    obtain ⟨hw, he⟩ := hc
    subst hw
    rw [List.mem_filterMap] at hN
    obtain ⟨c, _, e⟩ := hN
    have hv : nat f.w (f.l.val (sig ρ)) = f.lo := by have h1 := hf.1; have h2 := hf.2; omega
    have hl := nat_lt f.w (f.l.val (sig ρ))
    have hk : of64 f.w (f.l.val (sig ρ)) = of64 f.w (BitVec.ofNat 64 f.lo) := by
      apply BitVec.eq_of_toNat_eq
      show nat f.w _ = nat f.w _
      rw [hv, nat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hs : of64 f.w ((f.l.scale c.2.2).val (sig ρ)) = of64 f.w (BitVec.ofNat 64 (c.2.2 * f.lo)) := by
      rw [Lin.val_scale, BitVec.ofNat_mul, of64_mul, of64_mul, hk]
    dsimp only at e
    split at e <;> split at e
    · cases e
      unfold nat
      rw [Lin.val_norm, Lin.val_sub, Lin.val_add, Lin.val_num, of64_sub, of64_add, hs, BitVec.add_sub_cancel]
    · cases e
    · cases e
      unfold nat
      rw [Lin.val_norm, Lin.val_add, Lin.val_sub, Lin.val_num, of64_add, of64_sub, hs, BitVec.sub_add_cancel]
    · cases e
  · cases hN

theorem bnd_has (h : A.on ρ m) (L : Lin) : Rng.has (bnd M A w L) (nat w (L.val (sig ρ))) := by
  unfold bnd
  have key : ∀ (l : List Lin) (r : Rng), (∀ N ∈ l, nat w (N.val (sig ρ)) = nat w (L.val (sig ρ))) → Rng.has r (nat w (L.val (sig ρ))) →
      Rng.has (l.foldl (fun r N => meet r (bnd0 M A w N)) r) (nat w (L.val (sig ρ))) := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons N t ih =>
      intro r hl hr
      refine ih _ (fun N hN => hl N (List.mem_cons_of_mem _ hN)) (meet_has hr ?_)
      rw [← hl N List.mem_cons_self]
      exact bnd0_has h N
  refine key _ _ (fun N hN => ?_) (bnd0_has h L)
  rw [List.mem_eraseDups, List.mem_flatMap] at hN
  obtain ⟨f, hf, hN⟩ := hN
  exact swapped_nat (h.fs f hf) hN

def peak (f : Fact) : Nat := f.l.l.foldl (fun t p => max t p.1) 0

def holdsAtom (L : Lin) (i : Nat) : Bool := L.l.any fun p => p.1 == i

def plainOne (w : Width) (L : Lin) (f : Fact) : Lin :=
  if f.lo = f.hi && holdsAtom L (peak f) then ((swapped w L f).find? fun N => !holdsAtom N (peak f)).getD L else L

def plainL (A : Abs) (w : Width) (L : Lin) : Lin := A.fs.foldl (plainOne w) L

theorem plainOne_nat {L : Lin} {f : Fact} (hf : f.on (sig ρ)) : nat w ((plainOne w L f).val (sig ρ)) = nat w (L.val (sig ρ)) := by
  unfold plainOne
  split
  · cases h : (swapped w L f).find? fun N => !holdsAtom N (peak f) with
    | none => rfl
    | some N => exact swapped_nat hf (List.mem_of_find?_eq_some h)
  · rfl

theorem plainL_nat (h : A.on ρ m) (L : Lin) : nat w ((plainL A w L).val (sig ρ)) = nat w (L.val (sig ρ)) := by
  unfold plainL
  have key : ∀ (l : List Fact) (L : Lin), (∀ f ∈ l, f.on (sig ρ)) → nat w ((l.foldl (plainOne w) L).val (sig ρ)) = nat w (L.val (sig ρ)) := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons f t ih =>
      intro L hl
      exact (ih _ fun g hg => hl g (List.mem_cons_of_mem _ hg)).trans (plainOne_nat (hl f List.mem_cons_self))
  exact key _ _ h.fs

def seen (M : List Nat) (A : Abs) (w : Width) (L : Lin) : Rng :=
  let N := plainL A w L
  if N = L then bnd M A w L else meet (bnd M A w L) (bnd M A w N)

theorem seen_has (h : A.on ρ m) (L : Lin) : Rng.has (seen M A w L) (nat w (L.val (sig ρ))) := by
  unfold seen
  dsimp only
  split
  · exact bnd_has h L
  · refine meet_has (bnd_has h L) ?_
    rw [← plainL_nat h L]
    exact bnd_has h _

def plainF (A : Abs) (fs : List Fact) : List Fact :=
  fs.filterMap fun f => let N := plainL A f.w f.l; if N = f.l || f.lo = f.hi then none else some ⟨f.w, N, f.lo, f.hi⟩

theorem plainF_on (h : A.on ρ m) {fs : List Fact} (hf : AllOn (sig ρ) fs) : AllOn (sig ρ) (plainF A fs) := by
  intro g hg
  unfold plainF at hg
  rw [List.mem_filterMap] at hg
  obtain ⟨f, h1, h2⟩ := hg
  dsimp only at h2
  split at h2
  · cases h2
  · cases h2
    have := hf f h1
    show f.lo ≤ nat f.w ((plainL A f.w f.l).val (sig ρ)) ∧ nat f.w ((plainL A f.w f.l).val (sig ρ)) ≤ f.hi
    rw [plainL_nat h]
    exact this

def shut (M : List Nat) (A : Abs) (f : Fact) : Bool :=
  let r := seen M A f.w f.l
  decide (min r.2 f.hi < max r.1 f.lo) || (decide (1 ≤ f.lo) &&
    let b := seen M A f.w (((Lin.num 0).sub f.l).norm f.w)
    decide (min b.2 (2 ^ f.w.bits - f.lo) < max b.1 (2 ^ f.w.bits - f.hi)))

theorem shut_no (h : A.on ρ m) {f : Fact} (hf : f.on (sig ρ)) : shut M A f = false := by
  have h1 := seen_has (M := M) (w := f.w) h f.l
  have h2 := seen_has (M := M) (w := f.w) h (((Lin.num 0).sub f.l).norm f.w)
  have h3 : f.lo ≤ nat f.w (f.l.val (sig ρ)) ∧ nat f.w (f.l.val (sig ρ)) ≤ f.hi := hf
  have h4 : nat f.w (f.l.val (sig ρ)) < 2 ^ f.w.bits := BitVec.isLt _
  have h5 := h1.1
  have h6 := h1.2
  unfold shut
  dsimp only
  rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff]
  refine ⟨by omega, ?_⟩
  by_cases hc : 1 ≤ f.lo
  · right
    rw [nat_norm, Lin.val_sub, nat_sub, Lin.val_num] at h2
    have h7 : nat f.w (BitVec.ofNat 64 0) = 0 := by cases f.w <;> rfl
    rw [h7, Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at h2
    have h8 := h2.1
    have h9 := h2.2
    rw [decide_eq_false_iff_not]
    omega
  · left
    exact decide_eq_false hc

def far : Cnd → Cnd
  | .cmp o .w a b => match o with
    | .slt | .sle => .cmp o .x (.sx a) (.sx b)
    | _ => .cmp o .x (.low a) (.low b)
  | .not c => .not (far c)
  | .and a b => .and (far a) (far b)
  | .or a b => .or (far a) (far b)
  | c => c

def narrow : Cnd → Bool
  | .cmp _ .w _ _ => true
  | .not c => narrow c
  | .and a b => narrow a || narrow b
  | .or a b => narrow a || narrow b
  | _ => false

theorem far_ev (ρ : Env) (c : Cnd) : (far c).ev ρ = c.ev ρ := by
  induction c with
  | cmp o w a b =>
    cases w with
    | x => rfl
    | w =>
      have key (x y : BitVec 32) : evCmp o (match o with | .slt | .sle => x.signExtend 64 | _ => x.setWidth 64) (match o with | .slt | .sle => y.signExtend 64 | _ => y.setWidth 64) = evCmp o x y := by
        have e1 : (x.setWidth 64).toNat = x.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))
        have e2 : (y.setWidth 64).toNat = y.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans y.isLt (by decide))
        have e3 : (x.setWidth 64 == y.setWidth 64) = (x == y) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
          exact ⟨fun h => BitVec.eq_of_toNat_eq (by rw [← e1, ← e2, h]), fun h => by rw [h]⟩
        cases o with
        | eq => exact e3
        | ne => exact congrArg (!·) e3
        | ult => simp only [evCmp, BitVec.ult, e1, e2]
        | ule => simp only [evCmp, BitVec.ule, e1, e2]
        | slt => simp only [evCmp, BitVec.slt, BitVec.toInt_signExtend_of_le (show 32 ≤ 64 by decide)]
        | sle => simp only [evCmp, BitVec.sle, BitVec.toInt_signExtend_of_le (show 32 ≤ 64 by decide)]
      have := key (a.ev ρ .w) (b.ev ρ .w)
      cases o <;> exact this
  | not c ih => simp only [far, Cnd.ev, ih]
  | and a b iha ihb => simp only [far, Cnd.ev, iha, ihb]
  | or a b iha ihb => simp only [far, Cnd.ev, iha, ihb]
  | _ => rfl

theorem far_below (n : Nat) (c : Cnd) : cbelow n (far c) = cbelow n c := by
  induction c with
  | cmp o w a b => cases w <;> cases o <;> rfl
  | not c ih => exact ih
  | and a b iha ihb => simp only [far, cbelow, iha, ihb]
  | or a b iha ihb => simp only [far, cbelow, iha, ihb]
  | _ => rfl

def twice (M : List Nat) (A : Abs) (c : Cnd) (t : Bool) : Option Abs :=
  match assume M A c t with
  | none => none
  | some B => if narrow c then assume M B (far c) t else some B

theorem Good.twice {n : Nat} {m : Mem} (h : Good n A ρ m) {c : Cnd} {t : Bool} (hb : cbelow n c = true) (e : c.ev ρ = t) :
    ∃ A', A64Safe.twice M A c t = some A' ∧ Good n A' ρ m := by
  obtain ⟨A', h1, hg⟩ := h.when (M := M) hb e
  unfold A64Safe.twice
  rw [h1]
  dsimp only
  split
  · exact hg.when (M := M) ((far_below n c).trans hb) ((far_ev ρ c).trans e)
  · exact ⟨A', rfl, hg⟩

def sharp (M : List Nat) (A : Abs) (w : Width) (a : AE) : AE :=
  match a.l with
  | some L => ⟨some L, meet a.r (seen M A w L)⟩
  | none => a

theorem sharp_on (h : A.on ρ m) {a : AE} {v : BitVec w.bits} (hv : a.on ρ w v) : (sharp M A w a).on ρ w v := by
  unfold sharp
  split
  · rename_i L hL
    refine ⟨fun N hN => by cases hN; exact hv.1 L hL, meet_has hv.2 ?_⟩
    rw [hv.1 L hL]
    exact seen_has h L
  · exact hv

def keen (M : List Nat) (A : Abs) : Cnd → Bool → List Fact
  | .cmp o w a b, t =>
    let x := sharp M A w (ae M A a w)
    let y := sharp M A w (ae M A b w)
    match o, t with
    | .ult, true => order w 1 x y
    | .ult, false => order w 0 y x
    | .ule, true => order w 0 x y
    | .ule, false => order w 1 y x
    | _, _ => []
  | .not c, t => keen M A c (!t)
  | _, _ => []

theorem keen_on (h : A.on ρ m) (c : Cnd) : ∀ t, c.ev ρ = t → AllOn (sig ρ) (keen M A c t) := by
  have none_ : AllOn (sig ρ) [] := by intro f hf; cases hf
  induction c with
  | not c ih => intro t e; exact ih _ (by rw [← e]; simp [Cnd.ev])
  | cmp o w a b =>
    intro t e
    have hx := sharp_on (M := M) h (ae_on M h a w)
    have hy := sharp_on (M := M) h (ae_on M h b w)
    simp only [Cnd.ev] at e
    unfold keen
    cases o <;> cases t <;> first | exact none_ | skip
    · exact order_on 0 hy hx (by simpa [evCmp, BitVec.ult] using e)
    · exact order_on 1 hx hy (Nat.succ_le_of_lt (by simpa [evCmp, BitVec.ult] using e))
    · exact order_on 1 hy hx (Nat.succ_le_of_lt (by simpa [evCmp, BitVec.ule] using e))
    · exact order_on 0 hx hy (by simpa [evCmp, BitVec.ule] using e)
  | _ => intro t _; exact none_

def grasp (M : List Nat) (A : Abs) (c : Cnd) (t : Bool) : Option Abs :=
  match twice M A c t with
  | none => none
  | some B =>
    let new := keen M A (far c) t ++ B.fs.take (B.fs.length - A.fs.length)
    if new.any (shut M A) then none else some { B with fs := plainF A new ++ B.fs }

theorem Good.grasp {n : Nat} {m : Mem} (h : Good n A ρ m) {c : Cnd} {t : Bool} (hb : cbelow n c = true) (e : c.ev ρ = t) :
    ∃ A', A64Safe.grasp M A c t = some A' ∧ Good n A' ρ m := by
  obtain ⟨A', h1, hg⟩ := h.twice (M := M) hb e
  have new (ρ' : Env) (hA : A.on ρ' m) (h2 : A'.on ρ' m) (e : c.ev ρ' = t) : AllOn (sig ρ') (keen M A (far c) t ++ A'.fs.take (A'.fs.length - A.fs.length)) :=
    AllOn.app (keen_on hA (far c) t ((far_ev ρ' c).trans e)) fun f hf => h2.fs f (List.mem_of_mem_take hf)
  unfold A64Safe.grasp
  rw [h1]
  dsimp only
  rw [ite_eq_right]
  · refine ⟨_, rfl, fun ρ' hρ => ?_⟩
    have h2 := hg ρ' hρ
    have h3 := plainF_on (h ρ' hρ) (new ρ' (h ρ' hρ) h2 ((cev_agree hρ c hb).trans e))
    exact ⟨h2.vs, AllOn.app h3 h2.fs, h2.z, h2.ds, h2.up, h2.lt, h2.le, h2.bit⟩
  intro h2
  rw [List.any_eq_true] at h2
  obtain ⟨f, h3, h4⟩ := h2
  rw [shut_no h.here (new ρ h.here hg.here e f h3)] at h4
  cases h4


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
