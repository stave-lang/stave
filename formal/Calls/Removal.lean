import Calls.Lockstep
import Calls.SideBySide

open Checked Model

namespace Calls

section Simulation

variable {M : Module} {X : Nat → Pact} {pl : Plan} {F : Foreign} {g₀ : Nat} {ys₀ : List Val}

theorem spot_of (hc : Closed M) (hp : PlanOk M X pl) {g g' b i : Nat} {σ σ₀ : Env} {fn : Fn} {bs : List Block}
    {args : List Val} (hf : M.fns[g]? = some fn) (hb : fn.body = some bs) (h₀ : Init ⟨M, fn, bs⟩ args σ₀)
    (hr : XReach ⟨M, fn, bs⟩ (Keeps X) σ₀ (.run b i σ)) (hs : g' = g ∨ g' = M.fns.length + g)
    (hpre : g' = M.fns.length + g → (X g).pre (args.map seen)) (hn : ∀ v x, σ v = some x → Named M.fns.length x) :
    Spot M X fn bs (table M pl) (siteLists (pl g) g g').1 (siteLists (pl g) g g').2.1 (siteLists (pl g) g g').2.2
      σ₀ b i σ := by
  refine ⟨table_ok, fit_new hp hf hb h₀ ?_, hr, hn, ?_⟩
  · rcases hs with h | h
    · exact .inl h
    · exact .inr ⟨h, hpre h⟩
  · intro b B I h rest hB hI ha
    exact hc g ⟨M, fn, bs⟩ b B I h rest (progAt_of hf hb) hB hI ha

theorem enter_new {g g' : Nat} {ys : List Val} {f : Frame} (h : Enter M g ys f) (hs : Sends M X g g' ys) :
    Enter (apply M pl) g' ys { f with fn := g' } := by
  obtain ⟨P, args, hP, ha, hi, _, hb, hx⟩ := h
  obtain ⟨fn, bs, hf, hbd, rfl⟩ := progAt_some hP
  have hs' : g' = g ∨ g' = M.fns.length + g := hs.either
  exact ⟨_, args, progAt_new hf hbd hs', ha, init_new.mp hi, rfl, hb, hx⟩

theorem enter_old {g g' : Nat} {ys : List Val} {f' : Frame} (h : Enter (apply M pl) g' ys f') (hs : Sends M X g g' ys) :
    ∃ f, Enter M g ys f ∧ f' = { f with fn := g' } := by
  obtain ⟨P', args, hP', ha, hi, hfn, hb, hx⟩ := h
  have hs' : g' = g ∨ g' = M.fns.length + g := hs.either
  cases hP : progAt M g with
  | none => rw [(progAt_new_none hs.1 hs').mpr hP] at hP'; cases hP'
  | some P =>
    obtain ⟨fn, bs, hf, hbd, rfl⟩ := progAt_some hP
    rw [progAt_new hf hbd hs'] at hP'; cases hP'
    refine ⟨{ f' with fn := g }, ⟨_, args, hP, ha, init_new.mpr hi, rfl, hb, hx⟩, ?_⟩
    rw [← hfn]

theorem good_enter {g g' : Nat} {ys : List Val} {f : Frame} (h : Enter M g ys f) (hs : Sends M X g g' ys) :
    ∃ args, args.map seen = ys.map seen ∧ f.fn = g ∧ Good M X f { f with fn := g' } args := by
  obtain ⟨P, args, hP, ha, hi, hfn, hb, hx⟩ := h
  subst hfn
  refine ⟨args, ha, rfl, P, f.env, hP, hi, ?_, ⟨hs.1, ?_, rfl, rfl, rfl⟩, ?_⟩
  · rw [hb, hx]; exact .init
  · exact hs.either
  · intro e
    have hlt := hs.1
    rcases hs.2 with h | ⟨_, _, h⟩
    · exfalso; have : g' = M.fns.length + f.fn := e; omega
    · rw [ha]; exact h

theorem rel_put (hp : PlanOk M X pl) {g g' : Nat} {P : Prog} {σ₀ : Env} {args : List Val} {s : St} {fs fs' : List Frame}
    (hP : progAt M g = some P) (h₀ : Init P args σ₀) (hr : XReach P (Keeps X) σ₀ s) (hs : g' = g ∨ g' = M.fns.length + g)
    (hpre : g' = M.fns.length + g → (X g).pre (args.map seen)) (hl : Linked M X g₀ ys₀ g args fs fs') :
    Rel M X g₀ ys₀ (put g fs s) (put g' fs' s) := by
  cases s with
  | run b i σ => exact ⟨args, ⟨P, σ₀, hP, h₀, hr, ⟨progAt_lt hP, hs, rfl, rfl, rfl⟩, hpre⟩, hl⟩
  | ret v => exact ⟨rfl, g, args, (hp g P hP).post args σ₀ v h₀ hr, hl⟩
  | trap k => exact rfl

theorem rel_move (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F) {c c' : Conf}
    (h : Rel M X g₀ ys₀ c c') (hn : NamedConf M.fns.length c) :
    (∀ e d, Move M F c e d → ∃ d', Move (apply M pl) F c' e d' ∧ Rel M X g₀ ys₀ d d') ∧
    (∀ e d', Move (apply M pl) F c' e d' → ∃ d, Move M F c e d ∧ Rel M X g₀ ys₀ d d') := by
  cases c with
  | trap k =>
    cases c' <;> first | exact h.elim | skip
    constructor <;> intro e d hm <;> cases hm
  | ret v fs =>
    cases c' <;> first | exact h.elim | skip
    rename_i v' fs'
    obtain ⟨rfl, g, ys, hpost, hl⟩ := h
    match fs, fs', hl with
    | [], [], _ => constructor <;> intro e d hm <;> cases hm
    | f :: fs, f' :: fs', ⟨P, args, zs, hP, hcall, hz, ⟨P₁, σ₀, hP₁, h₀, hr, ⟨hlt, hs, hb, hi, he⟩, hpre⟩, hl⟩ =>
      rw [hP] at hP₁; cases hP₁
      obtain ⟨fn, bs, hf, hbd, rfl⟩ := progAt_some hP
      have hP' := progAt_new (pl := pl) hf hbd hs
      have hres := resume_iff (M := M) (fn := fn) (bs := bs) (fs := table M pl) (body := some (newBody M pl fn bs f.fn f'.fn))
        (cs := (siteLists (pl f.fn) f.fn f'.fn).1) (js := (siteLists (pl f.fn) f.fn f'.fn).2.1)
        (qs := (siteLists (pl f.fn) f.fn f'.fn).2.2) (v := v') hb hi he rfl
      have hrel : ∀ f₂, Resume ⟨M, fn, bs⟩ f v' f₂ → Rel M X g₀ ys₀ (.run f₂ fs) (.run { f₂ with fn := f'.fn } fs') := by
        intro f₂ h₂
        have ⟨hr₂, e₂⟩ := back_step hr hcall (by rw [hz]; exact hpost) h₂
        obtain ⟨a₂, b₂, c₂, d₂⟩ := f₂
        simp only at e₂; subst e₂
        exact ⟨args, ⟨_, σ₀, hP, h₀, hr₂, ⟨hlt, hs, rfl, rfl, rfl⟩, hpre⟩, hl⟩
      constructor
      · intro e d hm
        cases hm with
        | back hP₂ h₂ =>
          rw [hP] at hP₂; cases hP₂
          exact ⟨_, .back hP' (hres.1 _ h₂), hrel _ h₂⟩
      · intro e d hm
        cases hm with
        | back hP₂ h₂ =>
          rw [hP'] at hP₂; cases hP₂
          obtain ⟨f₂, h₃, rfl⟩ := hres.2 _ h₂
          exact ⟨_, .back hP h₃, hrel _ h₃⟩
  | run f fs =>
    cases c' <;> first | exact h.elim | skip
    rename_i f' fs'
    obtain ⟨args, ⟨P, σ₀, hP, h₀, hr, ⟨hlt, hs, hb, hi, he⟩, hpre⟩, hl⟩ := h
    obtain ⟨fn, bs, hf, hbd, rfl⟩ := progAt_some hP
    obtain ⟨g, b, i, σ⟩ := f
    obtain ⟨g', b', i', σ'⟩ := f'
    simp only at hb hi he hs hpre hP hf hr hl hlt
    subst hb hi he
    have hP' := progAt_new (pl := pl) hf hbd hs
    have S := spot_of (pl := pl) hc hp hf hbd h₀ hr hs hpre hn
    have hnc : (∀ g₁ ys, ¬ CallAt ⟨M, fn, bs⟩ ⟨g, b', i', σ'⟩ g₁ ys) →
        ∀ g₁ ys, ¬ CallAt (newProg M pl fn bs g g') ⟨g', b', i', σ'⟩ g₁ ys := by
      intro h g₁ ys h₁
      obtain ⟨g₂, h₂, _⟩ := callAt_old (k := g) S h₁
      exact h g₂ ys h₂
    have hnc' : (∀ g₁ ys, ¬ CallAt (newProg M pl fn bs g g') ⟨g', b', i', σ'⟩ g₁ ys) →
        ∀ g₁ ys, ¬ CallAt ⟨M, fn, bs⟩ ⟨g, b', i', σ'⟩ g₁ ys := by
      intro h g₁ ys h₁
      obtain ⟨g₂, h₂, _⟩ := callAt_new (body := some (newBody M pl fn bs g g')) (k' := g') S h₁
      exact h g₂ ys h₂
    have hres := fun v => resume_iff (M := M) (fn := fn) (bs := bs) (fs := table M pl) (body := some (newBody M pl fn bs g g'))
      (cs := (siteLists (pl g) g g').1) (js := (siteLists (pl g) g g').2.1) (qs := (siteLists (pl g) g g').2.2)
      (f := ⟨g, b', i', σ'⟩) (f' := ⟨g', b', i', σ'⟩) (v := v) rfl rfl rfl rfl
    have hrel : ∀ v f₂ g₁ ys, CallAt ⟨M, fn, bs⟩ ⟨g, b', i', σ'⟩ g₁ ys → progAt M g₁ = none → F g₁ ys (.ret v) →
        Resume ⟨M, fn, bs⟩ ⟨g, b', i', σ'⟩ v f₂ → Rel M X g₀ ys₀ (.run f₂ fs) (.run { f₂ with fn := g' } fs') := by
      intro v f₂ g₁ ys hcall hnone hans h₂
      have ⟨hr₂, e₂⟩ := back_step hr (.inl hcall) (hF g₁ ys v hnone hans) h₂
      obtain ⟨a₂, b₂, c₂, d₂⟩ := f₂
      simp only at e₂; subst e₂
      exact ⟨args, ⟨_, σ₀, hP, h₀, hr₂, ⟨hlt, hs, rfl, rfl, rfl⟩, hpre⟩, hl⟩
    have hent : ∀ g₁ g₁' ys f₁, CallAt ⟨M, fn, bs⟩ ⟨g, b', i', σ'⟩ g₁ ys → Sends M X g₁ g₁' ys → Enter M g₁ ys f₁ →
        Rel M X g₀ ys₀ (.run f₁ (⟨g, b', i', σ'⟩ :: fs)) (.run { f₁ with fn := g₁' } (⟨g', b', i', σ'⟩ :: fs')) := by
      intro g₁ g₁' ys f₁ hcall hsend h₁
      obtain ⟨args₁, ha, hfn, hgood⟩ := good_enter h₁ hsend
      refine ⟨args₁, hgood, _, args, ys, hP, ?_, ha.symm, ⟨_, σ₀, hP, h₀, hr, ⟨hlt, hs, rfl, rfl, rfl⟩, hpre⟩, hl⟩
      rw [hfn]; exact .inl hcall
    have hforeign : ∀ g₁ g₁' ys, Sends M X g₁ g₁' ys → progAt M g₁ = none → g₁' = g₁ := by
      intro g₁ g₁' ys hsend hnone
      rcases hsend.2 with h | ⟨_, h, _⟩
      · exact h
      · rw [hnone] at h; cases h
    constructor
    · intro e d hm
      cases hm with
      | inner hP₂ hn₂ hx =>
        rw [hP] at hP₂; cases hP₂
        exact ⟨_, .inner hP' (hnc hn₂) ((xstep_iff S (fun _ => hn₂)).mp hx),
          rel_put hp hP h₀ (.step hr (xstep_of_noCall hx)) hs hpre hl⟩
      | enter hP₂ hcall h₁ =>
        rw [hP] at hP₂; cases hP₂
        obtain ⟨g₂, h₂, hsend⟩ := callAt_new (body := some (newBody M pl fn bs g g')) (k' := g') S hcall
        exact ⟨_, .enter hP' h₂ (enter_new h₁ hsend), hent _ _ _ _ hcall hsend h₁⟩
      | foreign hP₂ hcall hnone hans h₂ =>
        rw [hP] at hP₂; cases hP₂
        obtain ⟨g₂, h₃, hsend⟩ := callAt_new (body := some (newBody M pl fn bs g g')) (k' := g') S hcall
        have e := hforeign _ _ _ hsend hnone
        subst e
        exact ⟨_, .foreign hP' h₃ ((progAt_new_none hsend.1 (.inl rfl)).mpr hnone) hans ((hres _).1 _ h₂),
          hrel _ _ _ _ hcall hnone hans h₂⟩
      | foreignTrap hP₂ hcall hnone hans =>
        rw [hP] at hP₂; cases hP₂
        obtain ⟨g₂, h₃, hsend⟩ := callAt_new (body := some (newBody M pl fn bs g g')) (k' := g') S hcall
        have e := hforeign _ _ _ hsend hnone
        subst e
        exact ⟨_, .foreignTrap hP' h₃ ((progAt_new_none hsend.1 (.inl rfl)).mpr hnone) hans, rfl⟩
    · intro e d hm
      cases hm with
      | inner hP₂ hn₂ hx =>
        rw [hP'] at hP₂; cases hP₂
        have hx' := (xstep_iff S (fun _ => hnc' hn₂)).mpr hx
        exact ⟨_, .inner hP (hnc' hn₂) hx', rel_put hp hP h₀ (.step hr (xstep_of_noCall hx')) hs hpre hl⟩
      | enter hP₂ hcall h₁ =>
        rw [hP'] at hP₂; cases hP₂
        obtain ⟨g₂, h₂, hsend⟩ := callAt_old (k := g) S hcall
        obtain ⟨f₂, h₃, rfl⟩ := enter_old h₁ hsend
        exact ⟨_, .enter hP h₂ h₃, hent _ _ _ _ h₂ hsend h₃⟩
      | foreign hP₂ hcall hnone hans h₂ =>
        rw [hP'] at hP₂; cases hP₂
        obtain ⟨g₂, h₃, hsend⟩ := callAt_old (k := g) S hcall
        have hs₂ : _ = g₂ ∨ _ = M.fns.length + g₂ := hsend.either
        have hnone' := (progAt_new_none hsend.1 hs₂).mp hnone
        have e := hforeign _ _ _ hsend hnone'
        subst e
        obtain ⟨f₂, h₄, rfl⟩ := (hres _).2 _ h₂
        exact ⟨_, .foreign hP h₃ hnone' hans h₄, hrel _ _ _ _ h₃ hnone' hans h₄⟩
      | foreignTrap hP₂ hcall hnone hans =>
        rw [hP'] at hP₂; cases hP₂
        obtain ⟨g₂, h₃, hsend⟩ := callAt_old (k := g) S hcall
        have hs₂ : _ = g₂ ∨ _ = M.fns.length + g₂ := hsend.either
        have hnone' := (progAt_new_none hsend.1 hs₂).mp hnone
        have e := hforeign _ _ _ hsend hnone'
        subst e
        exact ⟨_, .foreignTrap hP h₃ hnone' hans, rfl⟩

theorem rel_step (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F) {c c' : Conf}
    (h : Rel M X g₀ ys₀ c c') (hn : NamedConf M.fns.length c) :
    (∀ e d, MStep M.fns.length M F c e d → ∃ d', MStep M.fns.length (apply M pl) F c' e d' ∧ Rel M X g₀ ys₀ d d') ∧
    (∀ e d', MStep M.fns.length (apply M pl) F c' e d' → ∃ d, MStep M.fns.length M F c e d ∧ Rel M X g₀ ys₀ d d') := by
  have ⟨h₁, h₂⟩ := rel_move hc hp hF h hn
  constructor
  · intro e d ⟨hm, hd⟩
    obtain ⟨d', hm', hr⟩ := h₁ e d hm
    exact ⟨d', ⟨hm', (sameConf_named hr.same).mp hd⟩, hr⟩
  · intro e d' ⟨hm, hd⟩
    obtain ⟨d, hm', hr⟩ := h₂ e d' hm
    exact ⟨d, ⟨hm', (sameConf_named hr.same).mpr hd⟩, hr⟩

theorem rel_start {f₀ : Frame} (h₀ : Enter M g₀ ys₀ f₀) : Rel M X g₀ ys₀ (.run f₀ []) (.run f₀ []) := by
  obtain ⟨P, args, hP, ha, hi, hfn, hb, hx⟩ := h₀
  subst hfn
  refine ⟨args, ⟨P, f₀.env, hP, hi, ?_, ⟨progAt_lt hP, .inl rfl, rfl, rfl, rfl⟩, ?_⟩, rfl, ha⟩
  · rw [hb, hx]; exact .init
  · intro e; have := progAt_lt hP; omega

theorem rel_runs (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F) {f₀ : Frame} (h₀ : Enter M g₀ ys₀ f₀)
    (hn : NamedConf M.fns.length (.run f₀ [])) (tr : List Event) :
    (∀ c, MReach M.fns.length M F (.run f₀ []) tr c →
      ∃ c', MReach M.fns.length (apply M pl) F (.run f₀ []) tr c' ∧ Rel M X g₀ ys₀ c c') ∧
    (∀ c', MReach M.fns.length (apply M pl) F (.run f₀ []) tr c' →
      ∃ c, MReach M.fns.length M F (.run f₀ []) tr c ∧ Rel M X g₀ ys₀ c c') := by
  constructor
  · intro c h
    induction h with
    | init => exact ⟨_, .init, rel_start h₀⟩
    | step hr hs ih =>
      obtain ⟨c', hr', hrel⟩ := ih
      obtain ⟨d', hs', hrel'⟩ := (rel_step hc hp hF hrel (named_init hn hr)).1 _ _ hs
      exact ⟨d', .step hr' hs', hrel'⟩
  · intro c h
    induction h with
    | init => exact ⟨_, .init, rel_start h₀⟩
    | step hr hs ih =>
      obtain ⟨c', hr', hrel⟩ := ih
      obtain ⟨d', hs', hrel'⟩ := (rel_step hc hp hF hrel (named_init hn hr')).2 _ _ hs
      exact ⟨d', .step hr' hs', hrel'⟩

end Simulation

section Lockstep

variable {M : Module} {X : Nat → Pact} {pl : Plan} {F : Foreign}

theorem removal_step (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    {tr : List Event} {c c' : Conf} (hr : MReach M.fns.length M F (.run f₀ []) tr c)
    (hr' : MReach M.fns.length (apply M pl) F (.run f₀ []) tr c')
    (hs : SameConf M.fns.length c c') :
    (∀ e d, MStep M.fns.length M F c e d →
      ∃ d', MStep M.fns.length (apply M pl) F c' e d' ∧ SameConf M.fns.length d d') ∧
    (∀ e d', MStep M.fns.length (apply M pl) F c' e d' →
      ∃ d, MStep M.fns.length M F c e d ∧ SameConf M.fns.length d d') := by
  obtain ⟨c₂, _, hrel⟩ := (rel_runs hc hp hF h₀ hn tr).2 c' hr'
  have e := sameConf_inj hs hrel.same
  subst e
  have ⟨h₁, h₂⟩ := rel_step hc hp hF hrel (named_init hn hr)
  constructor
  · intro e d hd
    obtain ⟨d', hd', hrel'⟩ := h₁ e d hd
    exact ⟨d', hd', hrel'.same⟩
  · intro e d' hd
    obtain ⟨d, hd', hrel'⟩ := h₂ e d' hd
    exact ⟨d, hd', hrel'.same⟩

theorem removal_same_runs (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    (tr : List Event) :
    (∀ c, MReach M.fns.length M F (.run f₀ []) tr c →
      ∃ c', MReach M.fns.length (apply M pl) F (.run f₀ []) tr c' ∧ SameConf M.fns.length c c') ∧
    (∀ c', MReach M.fns.length (apply M pl) F (.run f₀ []) tr c' →
      ∃ c, MReach M.fns.length M F (.run f₀ []) tr c ∧ SameConf M.fns.length c c') := by
  have ⟨h₁, h₂⟩ := rel_runs hc hp hF h₀ hn tr
  constructor
  · intro c h
    obtain ⟨c', h', hr⟩ := h₁ c h
    exact ⟨c', h', hr.same⟩
  · intro c' h
    obtain ⟨c, h', hr⟩ := h₂ c' h
    exact ⟨c, h', hr.same⟩

theorem removal_same_results (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    (tr : List Event) :
    (∀ v, MReach M.fns.length M F (.run f₀ []) tr (.ret v []) ↔
      MReach M.fns.length (apply M pl) F (.run f₀ []) tr (.ret v [])) ∧
    (∀ k, MReach M.fns.length M F (.run f₀ []) tr (.trap k) ↔
      MReach M.fns.length (apply M pl) F (.run f₀ []) tr (.trap k)) := by
  have ⟨h₁, h₂⟩ := removal_same_runs hc hp hF h₀ hn tr
  refine ⟨fun v => ⟨fun h => ?_, fun h => ?_⟩, fun k => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨c', h', hs⟩ := h₁ _ h; rw [(same_ret hs).mp rfl] at h'; exact h'
  · obtain ⟨c, h', hs⟩ := h₂ _ h; rw [(same_ret hs).mpr rfl] at h'; exact h'
  · obtain ⟨c', h', hs⟩ := h₁ _ h; rw [(same_trap hs).mp rfl] at h'; exact h'
  · obtain ⟨c, h', hs⟩ := h₂ _ h; rw [(same_trap hs).mpr rfl] at h'; exact h'

theorem removal_same_forever (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) :
    Forever M.fns.length M F (.run f₀ []) ↔ Forever M.fns.length (apply M pl) F (.run f₀ []) := by
  constructor
  · intro ⟨s, e, hs⟩
    refine follow (R := fun c c' => Rel M X g ys c c' ∧ NamedConf M.fns.length c)
      (sa := fun c d => ∃ e, MStep M.fns.length M F c e d)
      (sb := fun c d => ∃ e, MStep M.fns.length (apply M pl) F c e d) ?_ hs (by rw [e]; exact ⟨rel_start h₀, hn⟩)
    intro a b a' ⟨hr, hna⟩ ⟨ev, hst⟩
    obtain ⟨b', hb, hr'⟩ := (rel_step hc hp hF hr hna).1 ev a' hst
    exact ⟨b', ⟨ev, hb⟩, hr', hst.2⟩
  · intro ⟨s, e, hs⟩
    refine follow (R := fun c' c => Rel M X g ys c c' ∧ NamedConf M.fns.length c)
      (sa := fun c d => ∃ e, MStep M.fns.length (apply M pl) F c e d)
      (sb := fun c d => ∃ e, MStep M.fns.length M F c e d) ?_ hs (by rw [e]; exact ⟨rel_start h₀, hn⟩)
    intro a b a' ⟨hr, hna⟩ ⟨ev, hst⟩
    obtain ⟨b', hb, hr'⟩ := (rel_step hc hp hF hr hna).2 ev a' hst
    exact ⟨b', ⟨ev, hb⟩, hr', hb.2⟩

theorem facts_of_callees_hold (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    {tr : List Event} {v : Option Val} (hr : MReach M.fns.length M F (.run f₀ []) tr (.ret v [])) :
    (X g).post (ys.map seen) (v.map seen) := by
  obtain ⟨c', hr', hrel⟩ := (rel_runs hc hp hF h₀ hn tr).1 _ hr
  clear hr'
  cases c' <;> first | exact hrel.elim | skip
  rename_i v' fs'
  obtain ⟨_, g₁, ys₁, hpost, hl⟩ := hrel
  cases fs' with
  | cons => exact hl.elim
  | nil =>
    obtain ⟨rfl, e⟩ := hl
    rw [← e]; exact hpost

def below : Conf → List Frame
  | .run _ fs => fs
  | .ret _ fs => fs
  | .trap _ => []

theorem below_put (g : Nat) (fs : List Frame) (s : St) : below (put g fs s) = fs ∨ below (put g fs s) = [] := by
  cases s <;> first | exact .inl rfl | exact .inr rfl

theorem waiting_at_direct_calls {n : Nat} {c₀ c : Conf} {tr : List Event} (h₀ : below c₀ = [])
    (hr : MReach n M F c₀ tr c) : ∀ f ∈ below c, ∃ P g ys, progAt M f.fn = some P ∧ CallAt P f g ys := by
  induction hr with
  | init => rw [h₀]; intro f hf; cases hf
  | step _ hs ih =>
    obtain ⟨hm, _⟩ := hs
    cases hm with
    | @inner _ f fs s _ _ _ =>
      rcases below_put f.fn fs s with e | e
      · rw [e]; exact ih
      · rw [e]; intro f hf; cases hf
    | enter hP hc _ =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨_, _, _, hP, hc⟩
      · exact ih f hf
    | foreign => exact ih
    | foreignTrap => intro f hf; cases hf
    | back => exact fun f hf => ih f (List.mem_cons_of_mem _ hf)

theorem facts_of_nested_callees_hold (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    {tr : List Event} {v : Option Val} {f : Frame} {fs : List Frame}
    (hr : MReach M.fns.length M F (.run f₀ []) tr (.ret v (f :: fs))) :
    ∃ P h zs, progAt M f.fn = some P ∧ CallAt P f h zs ∧ (X h).post (zs.map seen) (v.map seen) := by
  obtain ⟨c', hr', hrel⟩ := (rel_runs hc hp hF h₀ hn tr).1 _ hr
  clear hr'
  cases c' <;> first | exact hrel.elim | skip
  rename_i v' fs'
  obtain ⟨_, g₁, ys₁, hpost, hl⟩ := hrel
  cases fs' with
  | nil => exact hl.elim
  | cons f' fs' =>
    obtain ⟨P, _, zs, hP, hsent, hz, _⟩ := hl
    refine ⟨P, g₁, zs, hP, ?_, by rw [hz]; exact hpost⟩
    rcases hsent with hcall | hvalue
    · exact hcall
    · obtain ⟨P', _, _, hP', hcall⟩ := waiting_at_direct_calls rfl hr f (List.mem_cons_self ..)
      rw [hP] at hP'; cases hP'
      exact absurd hvalue (callAt_not_value hcall)

theorem unchecked_entry_only_when_proved (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    {tr : List Event} {f' : Frame} {fs' : List Frame} {h : Nat}
    (hr : MReach M.fns.length (apply M pl) F (.run f₀ []) tr (.run f' fs')) (hu : f'.fn = M.fns.length + h) :
    ∃ P args σ₀, progAt M h = some P ∧ Init P args σ₀ ∧ (X h).pre (args.map seen) ∧
      XReach P (Keeps X) σ₀ (.run f'.blk f'.ix f'.env) := by
  obtain ⟨c, hr', hrel⟩ := (rel_runs hc hp hF h₀ hn tr).2 _ hr
  clear hr'
  cases c <;> first | exact hrel.elim | skip
  rename_i f fs
  obtain ⟨args, ⟨P, σ₀, hP, hi, hx, ⟨hlt, hs, hb, hj, he⟩, hpre⟩, _⟩ := hrel
  have e : f.fn = h := by omega
  subst e
  exact ⟨P, args, σ₀, hP, hi, hpre hu, by rw [hb, hj, he]; exact hx⟩

def depth : Conf → Nat
  | .run _ fs => fs.length + 1
  | .ret _ fs => fs.length
  | .trap _ => 0

theorem sameStack_length {n : Nat} : ∀ {fs fs' : List Frame}, SameStack n fs fs' → fs.length = fs'.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [List.length_cons, List.length_cons, sameStack_length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem same_depth {n : Nat} {c c' : Conf} (h : SameConf n c c') : depth c = depth c' := by
  cases c <;> cases c' <;> first
    | exact h.elim
    | (simp only [depth]; rw [sameStack_length h.2])
    | rfl

theorem removal_no_deeper (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) (k : Nat) :
    (∀ tr c, MReach M.fns.length M F (.run f₀ []) tr c → depth c ≤ k) ↔
    (∀ tr c', MReach M.fns.length (apply M pl) F (.run f₀ []) tr c' → depth c' ≤ k) := by
  constructor
  · intro h tr c' hr
    obtain ⟨c, hr', hs⟩ := (removal_same_runs hc hp hF h₀ hn tr).2 c' hr
    rw [← same_depth hs]; exact h tr c hr'
  · intro h tr c hr
    obtain ⟨c', hr', hs⟩ := (removal_same_runs hc hp hF h₀ hn tr).1 c hr
    rw [same_depth hs]; exact h tr c' hr'

end Lockstep

end Calls
