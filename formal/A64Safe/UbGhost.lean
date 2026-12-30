import A64Safe.UbLive

set_option autoImplicit false

namespace A64Safe.Ub

open A64 A64Run

def Moves (c : Cfg) (W : World) (t u : State) : Prop :=
  ∃ i sl, t.pc = pcOf W.base i ∧ c.code[i]? = some sl ∧ Fair c W i t u ∧
    ((isCall sl = false ∧ isExit sl = false ∧ next1 t = some u) ∨ (isCall sl = true ∧ i ∉ c.gone ∧ Back c W i t u))

inductive GoesG (c : Cfg) (W : World) {G : Type} (g0 : G) (next : State → State → G → G) : State → G → Prop
  | start : GoesG c W g0 next W.s0 g0
  | move {t u : State} {g : G} : GoesG c W g0 next t g → Moves c W t u → GoesG c W g0 next u (next t u g)

theorem moves_goes {c : Cfg} {W : World} {t u : State} (h : Goes c W t) (hm : Moves c W t u) : Goes c W u := by
  obtain ⟨i, sl, h1, h2, h3, h4 | h4⟩ := hm
  · exact .step h h1 h2 h4.1 h4.2.1 h4.2.2 h3
  · exact .call h h1 h2 h4.1 h4.2.1 h4.2.2 h3

theorem ghost_goes {c : Cfg} {W : World} {G : Type} {g0 : G} {next : State → State → G → G} {t : State} {g : G} (h : GoesG c W g0 next t g) : Goes c W t := by
  induction h with
  | start => exact .start
  | move _ hm ih => exact moves_goes ih hm

theorem goes_ghost {c : Cfg} {W : World} {G : Type} (g0 : G) (next : State → State → G → G) {t : State} (h : Goes c W t) : ∃ g, GoesG c W g0 next t g := by
  induction h with
  | start => exact ⟨g0, .start⟩
  | step _ h1 h2 h3 h4 h5 h6 ih => obtain ⟨g, hg⟩ := ih; exact ⟨_, .move hg ⟨_, _, h1, h2, h6, Or.inl ⟨h3, h4, h5⟩⟩⟩
  | call _ h1 h2 h3 h4 h5 h6 ih => obtain ⟨g, hg⟩ := ih; exact ⟨_, .move hg ⟨_, _, h1, h2, h6, Or.inr ⟨h3, h4, h5⟩⟩⟩

theorem call_not_exit {sl : Slot} (hc : isCall sl = true) : isExit sl = false := by
  cases sl with
  | word w =>
    unfold isCall at hc
    unfold isExit
    simp only [] at hc ⊢
    cases hd : decode w with
    | none => rfl
    | some j => rw [hd] at hc; cases j <;> first | rfl | cases hc
  | tail k => cases hc
  | _ => rfl

theorem move_ok {c : Cfg} {W : World} (hlen : c.code.length < 4294967296) (hD : (c.D : Int) ≤ big) (h : Starts c W) {t u : State} (hgo : Goes c W t) {i : Nat} {A : St} {l : List (Nat × St)}
    (k1 : t.pc = pcOf W.base i) (k2 : Good c.D W.R A t) (k4 : c.next i A = some l) (hm : Moves c W t u) : ∃ p, p ∈ l ∧ u.pc = pcOf W.base p.1 ∧ Good c.D W.R p.2 u := by
  have hR := h.ok
  obtain ⟨j, sl, hpc, hsl, hf, hm⟩ := hm
  have hij := pcOf_inj (List.getElem?_eq_some_iff.mp hsl).1 (next_len k4) hlen (hpc.symm.trans k1)
  subst hij
  have hld : ∀ i' r m, (i', r, m) ∈ c.loads.filter (·.1 == j) → m ∣ (gpr u r).toNat := fun i' r m hm => by
    obtain ⟨a1, a2⟩ := List.mem_filter.mp hm
    have : i' = j := by simpa using a2
    subst this
    exact hf.loads r m a1
  rcases hm with ⟨hnc, hne, hn⟩ | ⟨hc, hng, hb⟩
  · unfold Cfg.next at k4
    simp only [hsl, hne, hnc, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at k4
    obtain ⟨l0, m1, rfl⟩ := k4
    have ha : t.pc.toNat % 4 = 0 := by rw [k1]; exact pc_aligned h.align _
    have g := slotStep_ok hD hR k2 k1 ha (h.placed _ _ hsl) (goes_img h hgo) m1 hn (fun e => hf.far (List.contains_iff_mem.mp e))
    exact tidy_ok hR.num (f := c.loads.filter (·.1 == j)) g hld
  · have hne := call_not_exit hc
    have hng' : c.gone.contains j = false := by
      cases hq : c.gone.contains j with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hq) hng
    unfold Cfg.next at k4
    simp only [hsl, hne, hc, hng', Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at k4
    subst k4
    have g := callNext_ok hR.num (i := j) (A := afterCall c j A) (u := u) k1 hb.pc (afterCall_ok hR.num k2 hb) (hf.news (by rw [hsl]; exact hc))
    exact tidy_ok hR.num (f := c.loads.filter (·.1 == j)) g hld

structure Sim (c : Cfg) (W : World) {G Γ : Type} (g0 : G) (next : State → State → G → G) (a0 : Γ) (nextA : Nat → St → Nat × St → Γ → Γ) (leA : Γ → Γ → Bool) (chk : Nat → St → Γ → Bool) (Rel : Γ → G → Prop) : Prop where
  rel0 : Rel a0 g0
  le : ∀ a b g, leA a b = true → Rel a g → Rel b g
  step : ∀ {t u i A l p a g}, GoesG c W g0 next t g → t.pc = pcOf W.base i → Good c.D W.R A t → c.next i A = some l → p ∈ l → u.pc = pcOf W.base p.1 → Moves c W t u → Good c.D W.R p.2 u → chk i A a = true → Rel a g → Rel (nextA i A p a) (next t u g)

def goG {Γ : Type} (c : Cfg) (inv : List (Nat × St × Γ)) (chk : Nat → St → Γ → Bool) (nextA : Nat → St → Nat × St → Γ → Γ) (leA : Γ → Γ → Bool) : Nat → Bool → Nat → St → Γ → Bool
  | 0, _, _, _, _ => false
  | f + 1, first, i, A, a =>
    match (if first then none else inv.find? (·.1 == i)) with
    | some (_, B, b) => A.le c.al B && leA a b
    | none => chk i A a && (match c.next i A with
      | none => false
      | some l => l.all fun p => goG c inv chk nextA leA f false p.1 p.2 (nextA i A p a))

def checkG {Γ : Type} (c : Cfg) (a0 : Γ) (inv : List (Nat × St × Γ)) (chk : Nat → St → Γ → Bool) (nextA : Nat → St → Nat × St → Γ → Γ) (leA : Γ → Γ → Bool) (fuel : Nat) : Bool :=
  decide (c.code.length < 4294967296 ∧ (c.D : Int) ≤ big) && goG c inv chk nextA leA fuel false 0 (entrySt c) a0 && inv.all fun p => goG c inv chk nextA leA fuel true p.1 p.2.1 p.2.2

def InvG {Γ : Type} (c : Cfg) (W : World) (inv : List (Nat × St × Γ)) (chk : Nat → St → Γ → Bool) (nextA : Nat → St → Nat × St → Γ → Γ) (leA : Γ → Γ → Bool) (R : Γ → Prop) (t : State) : Prop :=
  ∃ i A a f l, t.pc = pcOf W.base i ∧ Good c.D W.R A t ∧ R a ∧ chk i A a = true ∧ c.next i A = some l ∧ ∀ p, p ∈ l → goG c inv chk nextA leA f false p.1 p.2 (nextA i A p a) = true

theorem openG {Γ : Type} {c : Cfg} {W : World} {inv : List (Nat × St × Γ)} {chk : Nat → St → Γ → Bool} {nextA : Nat → St → Nat × St → Γ → Γ} {leA : Γ → Γ → Bool} {R : Γ → Prop}
    {f i : Nat} {A : St} {a : Γ} {t : State} (hp : t.pc = pcOf W.base i) (h : Good c.D W.R A t) (hr : R a)
    (hg : (chk i A a && (match c.next i A with
      | none => false
      | some l => l.all fun p => goG c inv chk nextA leA f false p.1 p.2 (nextA i A p a))) = true) : InvG c W inv chk nextA leA R t := by
  rw [Bool.and_eq_true] at hg
  obtain ⟨h1, h2⟩ := hg
  cases hn : c.next i A with
  | none => rw [hn] at h2; cases h2
  | some l =>
    rw [hn] at h2
    exact ⟨i, A, a, f, l, hp, h, hr, h1, hn, fun p hp => List.all_eq_true.mp h2 p hp⟩

theorem enterG {Γ : Type} {c : Cfg} {W : World} (hR : ROk c.al W.R) {inv : List (Nat × St × Γ)} {chk : Nat → St → Γ → Bool} {nextA : Nat → St → Nat × St → Γ → Γ} {leA : Γ → Γ → Bool} {R : Γ → Prop}
    (hle : ∀ a b, leA a b = true → R a → R b) {fuel : Nat} (hinv : ∀ p, p ∈ inv → goG c inv chk nextA leA fuel true p.1 p.2.1 p.2.2 = true)
    {f i : Nat} {A : St} {a : Γ} {t : State} (hp : t.pc = pcOf W.base i) (h : Good c.D W.R A t) (hr : R a) (hg : goG c inv chk nextA leA f false i A a = true) : InvG c W inv chk nextA leA R t := by
  cases f with
  | zero => cases hg
  | succ f =>
    unfold goG at hg
    split at hg
    · next j B b hB =>
      have h1 : (j, B, b) ∈ inv ∧ j = i := by
        simp only [Bool.false_eq_true, ite_false] at hB
        exact ⟨List.mem_of_find?_eq_some hB, by simpa using List.find?_some hB⟩
      obtain ⟨h1, rfl⟩ := h1
      have h2 := hinv _ h1
      rw [Bool.and_eq_true] at hg
      cases fuel with
      | zero => cases h2
      | succ fuel =>
        unfold goG at h2
        exact openG hp (leSt_ok hR hg.1 h) (hle _ _ hg.2 hr) h2
    · exact openG hp h hr hg

theorem track {G Γ : Type} {c : Cfg} {W : World} {g0 : G} {next : State → State → G → G} {a0 : Γ} {nextA : Nat → St → Nat × St → Γ → Γ} {leA : Γ → Γ → Bool} {Rel : Γ → G → Prop}
    {inv : List (Nat × St × Γ)} {chk : Nat → St → Γ → Bool} {fuel : Nat} (S : Sim c W g0 next a0 nextA leA chk Rel) (hc : checkG c a0 inv chk nextA leA fuel = true) (h : Starts c W)
    {t : State} {g : G} (hg : GoesG c W g0 next t g) : InvG c W inv chk nextA leA (fun a => Rel a g) t := by
  unfold checkG at hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hc
  obtain ⟨hlen, hD⟩ := of_decide_eq_true h0
  have h2 := fun p hp => List.all_eq_true.mp h2 p hp
  have hR := h.ok
  induction hg with
  | start =>
    refine enterG hR (leA := leA) (fun a b => S.le a b _) h2 (i := 0) ?_ (entry_ok hR h.small) S.rel0 h1
    rw [h.pc]
    unfold pcOf
    simp
  | @move t u g hgo hm ih =>
    obtain ⟨j, A, a, f, l, k1, k2, k3, k0, k4, k5⟩ := ih
    have ht := ghost_goes hgo
    obtain ⟨p, q1, q2, q3⟩ := move_ok hlen hD h ht k1 k2 k4 hm
    exact enterG hR (leA := leA) (fun a b => S.le a b _) h2 q2 q3 (S.step hgo k1 k2 k4 q1 q2 hm q3 k0 k3) (k5 p q1)

end A64Safe.Ub
