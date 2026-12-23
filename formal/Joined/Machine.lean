import Calls

open Checked Model Calls

namespace Joined

inductive Out (S : Type) where
  | done (a : Answer) (s : S)
  | broken

abbrev Host (S : Type) := Nat → List Val → S → Out S → Prop

inductive Joint (S : Type) where
  | live (c : Conf) (s : S)
  | broken

def anyAnswer : Foreign := fun _ _ _ => True

def Asks (M : Module) (c : Conf) (g : Nat) (ys : List Val) : Prop :=
  ∃ P f fs, c = .run f fs ∧ progAt M f.fn = some P ∧ SentAt P f g ys ∧ progAt M g = none

inductive JStep {S : Type} (n : Nat) (M : Module) (H : Host S) : Joint S → Option Event → Joint S → Prop
  | quiet {c c' s} : GStep n M anyAnswer c none c' → JStep n M H (.live c s) none (.live c' s)
  | host {c c' s s' g ys a} : GStep n M anyAnswer c (some ⟨g, ys, a⟩) c' → H g ys s (.done a s') →
      JStep n M H (.live c s) (some ⟨g, ys, a⟩) (.live c' s')
  | breaks {c s g ys} : Asks M c g ys → H g ys s .broken → JStep n M H (.live c s) none .broken

inductive JRuns {S : Type} (n : Nat) (M : Module) (H : Host S) (j₀ : Joint S) : List Event → Joint S → Prop
  | init : JRuns n M H j₀ [] j₀
  | step {tr j e j'} : JRuns n M H j₀ tr j → JStep n M H j e j' → JRuns n M H j₀ (tr ++ e.toList) j'

def JSame {S : Type} (n : Nat) : Joint S → Joint S → Prop
  | .live c s, .live c' s' => SameConf n c c' ∧ s = s'
  | .broken, .broken => True
  | _, _ => False

def JLockstep {S : Type} (n : Nat) (A B : Joint S → Option Event → Joint S → Prop) (j j' : Joint S) : Prop :=
  ∃ R : Joint S → Joint S → Prop, R j j' ∧ ∀ a a', R a a' → JSame n a a' ∧
    (∀ e d, A a e d → ∃ d', B a' e d' ∧ R d d') ∧ (∀ e d', B a' e d' → ∃ d, A a e d ∧ R d d')

def Outer (M : Module) (g : Nat) : Prop := g < M.fns.length ∧ progAt M g = none

structure Proved {S : Type} (M : Module) (T X : Nat → Pact) (H : Host S) (Inv : S → Prop) : Prop where
  safe : ∀ g ys s, Outer M g → Inv s → (T g).pre (ys.map seen) → ¬ H g ys s .broken
  kept : ∀ g ys s v s', Outer M g → Inv s → (T g).pre (ys.map seen) → H g ys s (.done (.ret v) s') → Inv s'
  told : ∀ g ys s v s', Outer M g → Inv s → (T g).pre (ys.map seen) → H g ys s (.done (.ret v) s') →
    (X g).post (ys.map seen) (v.map seen) ∧ (T g).post (ys.map seen) (v.map seen)

def Allowed (T X : Nat → Pact) : Foreign := fun g ys a =>
  ∀ v, a = .ret v → (X g).post (ys.map seen) (v.map seen) ∧ (T g).post (ys.map seen) (v.map seen)

theorem allowed_left {M : Module} {T X : Nat → Pact} : ForeignKeeps M X (Allowed T X) := fun _ _ _ _ h => (h _ rfl).1

theorem allowed_right {M : Module} {T X : Nat → Pact} : ForeignKeeps M T (Allowed T X) := fun _ _ _ _ h => (h _ rfl).2

def trapsOnly : Foreign := fun _ _ a => ∃ k, a = .trap k

theorem trapsOnly_keeps {M : Module} {X : Nat → Pact} : ForeignKeeps M X trapsOnly := fun _ _ _ _ h => by
  obtain ⟨k, e⟩ := h; cases e

section
variable {M : Module} {F G : Foreign} {c d : Conf} {e : Option Event}

theorem move_swap (h : Move M F c e d) (hg : ∀ g ys a, e = some ⟨g, ys, a⟩ → G g ys a) : Move M G c e d := by
  cases h with
  | inner h1 h2 h3 => exact .inner h1 h2 h3
  | enter h1 h2 h3 => exact .enter h1 h2 h3
  | foreign h1 h2 h3 _ h5 => exact .foreign h1 h2 h3 (hg _ _ _ rfl) h5
  | foreignTrap h1 h2 h3 _ => exact .foreignTrap h1 h2 h3 (hg _ _ _ rfl)
  | back h1 h2 => exact .back h1 h2

theorem go_swap (h : Go M F c e d) (hg : ∀ g ys a, e = some ⟨g, ys, a⟩ → G g ys a) : Go M G c e d := by
  cases h with
  | plain h1 h2 => exact .plain h1 (move_swap h2 hg)
  | enter h1 h2 h3 => exact .enter h1 h2 h3
  | foreign h1 h2 h3 _ h5 => exact .foreign h1 h2 h3 (hg _ _ _ rfl) h5
  | foreignTrap h1 h2 h3 _ => exact .foreignTrap h1 h2 h3 (hg _ _ _ rfl)

theorem gstep_swap {n : Nat} (h : GStep n M F c e d) (hg : ∀ g ys a, e = some ⟨g, ys, a⟩ → G g ys a) :
    GStep n M G c e d := ⟨go_swap h.1 hg, h.2⟩

theorem go_asks {g : Nat} {ys : List Val} {a : Answer} (h : Go M F c (some ⟨g, ys, a⟩) d) : Asks M c g ys := by
  cases h with
  | plain _ hm =>
    cases hm with
    | foreign h1 h2 h3 _ _ => exact ⟨_, _, _, rfl, h1, .inl h2, h3⟩
    | foreignTrap h1 h2 h3 _ => exact ⟨_, _, _, rfl, h1, .inl h2, h3⟩
  | foreign h1 h2 h3 _ _ => exact ⟨_, _, _, rfl, h1, .inr h2, h3⟩
  | foreignTrap h1 h2 h3 _ => exact ⟨_, _, _, rfl, h1, .inr h2, h3⟩

theorem asks_go {g : Nat} {ys : List Val} (h : Asks M c g ys) (k : StaveCore.Trap) :
    Go M trapsOnly c (some ⟨g, ys, .trap k⟩) (.trap k) := by
  obtain ⟨P, f, fs, rfl, hP, hs, hn⟩ := h
  rcases hs with hs | hs
  · refine .plain (fun f' fs' Q g' ys' e hQ hv => ?_) (.foreignTrap hP hs hn ⟨k, rfl⟩)
    cases e
    rw [hP] at hQ; cases hQ
    exact callAt_not_value hs hv
  · exact .foreignTrap hP hs hn ⟨k, rfl⟩

end

section
variable {M : Module} {X : Nat → Pact} {pl : Plan} {g₀ : Nat} {ys₀ : List Val} {c c' : Conf}

theorem asks_same (hc : Closed M) (hp : PlanOk M X pl) (h : Rel M X g₀ ys₀ c c') (hn : NamedConf M.fns.length c)
    {g : Nat} {ys : List Val} (ha : Asks (apply M pl) c' g ys) : Asks M c g ys := by
  obtain ⟨_, hd, _⟩ := (rel_go hc hp trapsOnly_keeps h hn).2 _ _ (asks_go ha .bounds)
  exact go_asks hd

theorem asked_need {T : Nat → Pact} {n : Nat} (hT : Vetted n M T) (hk : Keeping M T c) (hn : NamedConf n c) {g : Nat}
    {ys : List Val} (ha : Asks M c g ys) : (T g).pre (ys.map seen) := by
  obtain ⟨P, f, fs, rfl, hP, hs, _⟩ := ha
  obtain ⟨args, hf, _⟩ := hk
  exact hf.asks hT hP hn hs

theorem asked_outer (hc : Closed M) (hn : NamedConf M.fns.length c) {g : Nat} {ys : List Val} (ha : Asks M c g ys) :
    Outer M g := by
  obtain ⟨P, f, fs, rfl, hP, hs, hnone⟩ := ha
  refine ⟨?_, hnone⟩
  rcases hs with ⟨B, I, xs, _, _, _, hsem⟩ | hv
  · obtain ⟨_, _, gf, hg, _⟩ := instSem_call_inv hsem
    have hM : P.M = M := by obtain ⟨_, _, _, _, rfl⟩ := progAt_some hP; rfl
    rw [hM] at hg
    exact (List.getElem?_eq_some_iff.mp hg).1
  · exact value_names hn (fun B I k rest hB hI _ ha => hc _ _ _ _ _ _ _ hP hB hI ha) hv

end

section
variable {S : Type} {M : Module} {X T : Nat → Pact} {pl : Plan} {H : Host S} {Inv : S → Prop}

structure Tied (M : Module) (X T : Nat → Pact) (Inv : S → Prop) (g₀ : Nat) (ys₀ : List Val) (c c' : Conf) (s : S) : Prop where
  rel : Rel M X g₀ ys₀ c c'
  named : NamedConf M.fns.length c
  keeps : Keeping M T c
  good : Inv s ∨ ∃ k, c = .trap k

variable {g₀ : Nat} {ys₀ : List Val} {c c' : Conf} {s : S}

theorem trap_stays {n : Nat} {N : Module} {F : Foreign} {k : StaveCore.Trap} {e : Option Event} {d : Conf} :
    ¬ GStep n N F (.trap k) e d := by
  rintro ⟨h, _⟩
  cases h with
  | plain _ hm => cases hm

theorem next_good {n : Nat} {N : Module} {g : Nat} {ys : List Val} {a : Answer} {d : Conf} {s' : S}
    (hs : GStep n N anyAnswer c (some ⟨g, ys, a⟩) d) (hk : ∀ v, a = .ret v → Inv s') : Inv s' ∨ ∃ k, d = .trap k := by
  cases a with
  | ret v => exact .inl (hk v rfl)
  | trap k =>
    refine .inr ⟨k, ?_⟩
    cases hs.1 with
    | plain _ hm => cases hm; rfl
    | foreignTrap => rfl

theorem tied_step (hc : Closed M) (hp : PlanOk M X pl) (hT : Vetted M.fns.length M T) (hH : Proved M T X H Inv)
    (h : Tied M X T Inv g₀ ys₀ c c' s) :
    (∀ e j, JStep M.fns.length M H (.live c s) e j → ∃ d d' s', j = .live d s' ∧
      JStep M.fns.length (apply M pl) H (.live c' s) e (.live d' s') ∧ Tied M X T Inv g₀ ys₀ d d' s') ∧
    (∀ e j, JStep M.fns.length (apply M pl) H (.live c' s) e j → ∃ d d' s', j = .live d' s' ∧
      JStep M.fns.length M H (.live c s) e (.live d s') ∧ Tied M X T Inv g₀ ys₀ d d' s') := by
  have hinv : ∀ {F : Foreign} {N : Module} {e : Option Event} {d : Conf}, GStep M.fns.length N F c e d → Inv s := by
    intro F N e d hs
    rcases h.good with g | ⟨k, rfl⟩
    · exact g
    · exact absurd hs trap_stays
  have ⟨h1, h2⟩ := rel_gstep hc hp (F := Allowed T X) allowed_left h.rel h.named
  have hneed : ∀ {g ys}, Asks M c g ys → (T g).pre (ys.map seen) := fun ha => asked_need hT h.keeps h.named ha
  have hout : ∀ {g ys}, Asks M c g ys → Outer M g := fun ha => asked_outer hc h.named ha
  have hlive : ∀ {g ys}, Asks M c g ys → Inv s := by
    intro g ys ⟨_, _, _, e, _⟩
    rcases h.good with g | ⟨k, rfl⟩
    · exact g
    · cases e
  have hstay : ∀ {e d}, GStep M.fns.length M (Allowed T X) c e d → Keeping M T d := fun hs =>
    keeping_go hT allowed_right h.keeps h.named hs.1
  constructor
  · intro e j hj
    cases hj with
    | @quiet _ d _ hs =>
      have hs' := gstep_swap (G := Allowed T X) hs (fun _ _ _ e => by cases e)
      obtain ⟨d', hd, hr⟩ := h1 _ _ hs'
      exact ⟨d, d', s, rfl, .quiet (gstep_swap hd (fun _ _ _ _ => trivial)), hr, hs.2, hstay hs', .inl (hinv hs)⟩
    | @host _ d _ s' g ys a hs ha =>
      have hask := go_asks hs.1
      have hal : Allowed T X g ys a := fun v e => by subst e; exact hH.told _ _ _ _ _ (hout hask) (hinv hs) (hneed hask) ha
      have hs' := gstep_swap (G := Allowed T X) hs (fun _ _ _ e => by cases e; exact hal)
      obtain ⟨d', hd, hr⟩ := h1 _ _ hs'
      exact ⟨d, d', s', rfl, .host (gstep_swap hd (fun _ _ _ _ => trivial)) ha, hr, hs.2, hstay hs',
        next_good hs (fun v e => by subst e; exact hH.kept _ _ _ _ _ (hout hask) (hinv hs) (hneed hask) ha)⟩
    | @breaks _ _ g ys ha hb =>
      exact absurd hb (hH.safe _ _ _ (hout ha) (hlive ha) (hneed ha))
  · intro e j hj
    cases hj with
    | @quiet _ d' _ hs =>
      obtain ⟨d, hd, hr⟩ := h2 _ _ (gstep_swap (G := Allowed T X) hs (fun _ _ _ e => by cases e))
      exact ⟨d, d', s, rfl, .quiet (gstep_swap hd (fun _ _ _ _ => trivial)), hr, hd.2, hstay hd, .inl (hinv hd)⟩
    | @host _ d' _ s' g ys a hs ha =>
      have hask := asks_same hc hp h.rel h.named (go_asks hs.1)
      have hal : Allowed T X g ys a := fun v e => by subst e; exact hH.told _ _ _ _ _ (hout hask) (hlive hask) (hneed hask) ha
      obtain ⟨d, hd, hr⟩ := h2 _ _ (gstep_swap (G := Allowed T X) hs (fun _ _ _ e => by cases e; exact hal))
      have hd' := gstep_swap (G := anyAnswer) hd (fun _ _ _ _ => trivial)
      exact ⟨d, d', s', rfl, .host hd' ha, hr, hd.2, hstay hd,
        next_good hd' (fun v e => by subst e; exact hH.kept _ _ _ _ _ (hout hask) (hlive hask) (hneed hask) ha)⟩
    | @breaks _ _ g ys ha hb =>
      have hask := asks_same hc hp h.rel h.named ha
      exact absurd hb (hH.safe _ _ _ (hout hask) (hlive hask) (hneed hask))

theorem tied_start {f₀ : Frame} (h₀ : Enter M g₀ ys₀ f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    (hpre : (T g₀).pre (ys₀.map seen)) (hi : Inv s) : Tied M X T Inv g₀ ys₀ (.run f₀ []) (.run f₀ []) s :=
  ⟨rel_start h₀, hn, keeping_start h₀ hpre, .inl hi⟩

theorem joint_lockstep (hc : Closed M) (hp : PlanOk M X pl) (hT : Vetted M.fns.length M T) (hH : Proved M T X H Inv)
    {f₀ : Frame} (h₀ : Enter M g₀ ys₀ f₀) (hn : NamedConf M.fns.length (.run f₀ [])) (hpre : (T g₀).pre (ys₀.map seen))
    (hi : Inv s) : JLockstep M.fns.length (JStep M.fns.length M H) (JStep M.fns.length (apply M pl) H)
      (.live (.run f₀ []) s) (.live (.run f₀ []) s) := by
  refine ⟨fun j j' => ∃ c c' s, j = .live c s ∧ j' = .live c' s ∧ Tied M X T Inv g₀ ys₀ c c' s,
    ⟨_, _, _, rfl, rfl, tied_start h₀ hn hpre hi⟩, ?_⟩
  rintro _ _ ⟨c, c', s, rfl, rfl, h⟩
  have ⟨h1, h2⟩ := tied_step hc hp hT hH h
  refine ⟨⟨h.rel.same, rfl⟩, fun e j hj => ?_, fun e j hj => ?_⟩
  · obtain ⟨d, d', s', rfl, hd, ht⟩ := h1 e j hj; exact ⟨_, hd, d, d', s', rfl, rfl, ht⟩
  · obtain ⟨d, d', s', rfl, hd, ht⟩ := h2 e j hj; exact ⟨_, hd, d, d', s', rfl, rfl, ht⟩

theorem joint_runs (hc : Closed M) (hp : PlanOk M X pl) (hT : Vetted M.fns.length M T) (hH : Proved M T X H Inv)
    {f₀ : Frame} (h₀ : Enter M g₀ ys₀ f₀) (hn : NamedConf M.fns.length (.run f₀ [])) (hpre : (T g₀).pre (ys₀.map seen))
    {s₀ : S} (hi : Inv s₀) {tr : List Event} {j : Joint S}
    (hr : JRuns M.fns.length (apply M pl) H (.live (.run f₀ []) s₀) tr j) :
    ∃ c c' s, j = .live c' s ∧ JRuns M.fns.length M H (.live (.run f₀ []) s₀) tr (.live c s) ∧ Tied M X T Inv g₀ ys₀ c c' s := by
  induction hr with
  | init => exact ⟨_, _, _, rfl, .init, tied_start h₀ hn hpre hi⟩
  | step _ hs ih =>
    obtain ⟨c, c', s, rfl, hr', h⟩ := ih
    obtain ⟨d, d', s', rfl, hd, ht⟩ := (tied_step hc hp hT hH h).2 _ _ hs
    exact ⟨d, d', s', rfl, .step hr' hd, ht⟩

theorem joint_runs_never_break (hc : Closed M) (hp : PlanOk M X pl) (hT : Vetted M.fns.length M T)
    (hH : Proved M T X H Inv) {f₀ : Frame} (h₀ : Enter M g₀ ys₀ f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    (hpre : (T g₀).pre (ys₀.map seen)) {s₀ : S} (hi : Inv s₀) {tr : List Event} {j : Joint S}
    (hr : JRuns M.fns.length (apply M pl) H (.live (.run f₀ []) s₀) tr j) :
    ∃ c s, j = .live c s ∧ (Inv s ∨ ∃ k, c = .trap k) := by
  obtain ⟨c, c', s, rfl, _, h⟩ := joint_runs hc hp hT hH h₀ hn hpre hi hr
  exact ⟨c', s, rfl, h.good.imp id (fun ⟨k, e⟩ => ⟨k, (same_trap h.rel.same).mp e⟩)⟩

theorem joint_needs (hc : Closed M) (hp : PlanOk M X pl) (hT : Vetted M.fns.length M T)
    (hH : Proved M T X H Inv) {f₀ : Frame} (h₀ : Enter M g₀ ys₀ f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    (hpre : (T g₀).pre (ys₀.map seen)) {s₀ : S} (hi : Inv s₀) {tr : List Event} {c : Conf} {s : S}
    (hr : JRuns M.fns.length (apply M pl) H (.live (.run f₀ []) s₀) tr (.live c s)) {g : Nat} {ys : List Val}
    (ha : Asks (apply M pl) c g ys) : (T g).pre (ys.map seen) := by
  obtain ⟨c₀, _, _, e, _, h⟩ := joint_runs hc hp hT hH h₀ hn hpre hi hr
  cases e
  exact asked_need hT h.keeps h.named (asks_same hc hp h.rel h.named ha)

theorem joint_projects {n : Nat} {N : Module} {c₀ : Conf} {s₀ : S} {tr : List Event} {c : Conf} {s : S}
    (hr : JRuns n N H (.live c₀ s₀) tr (.live c s)) : Runs (GStep n N anyAnswer) c₀ tr c := by
  generalize hj : (Joint.live c s) = j at hr
  induction hr generalizing c s with
  | init => cases hj; exact .init
  | step _ hs ih =>
    cases hs with
    | quiet hs => cases hj; exact .step (ih rfl) hs
    | host hs _ => cases hj; exact .step (ih rfl) hs
    | breaks => cases hj

end

end Joined
