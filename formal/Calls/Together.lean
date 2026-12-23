import Calls.Removal

open Checked Model
open StaveCore (Trap)

namespace Calls

section
variable {M : Module} {X : Nat → Pact} {pl : Plan} {F : Foreign}

theorem valueCall_new {fn : Fn} {bs : List Block} {fs : List Fn} {body : Option (List Block)} {cs js qs : List Nat}
    {σ₀ σ : Env} {b j : Nat} (S : Spot M X fn bs fs cs js qs σ₀ b j σ) {k k' g : Nat} {ys : List Val} :
    ValueCallAt ⟨M, fn, bs⟩ ⟨k, b, j, σ⟩ g ys ↔ ValueCallAt (New M fs fn body bs cs js qs) ⟨k', b, j, σ⟩ g ys := by
  constructor
  · intro ⟨B, I, zs, hB, hI, hop, hx, hys⟩
    have e := swap_other S.fit S.reach hB hI hx (.inl hop)
    have hI' := new_inst (M := M) (bs := bs) (cs := cs) (js := js) (qs := qs) (b := b) hI
    rw [e] at hI'
    exact ⟨_, I, zs, new_get hB, hI', hop, hx, hys⟩
  · intro ⟨B', I', zs, hB', hI', hop, hx, hys⟩
    obtain ⟨B, hB, rfl⟩ := new_back hB'
    obtain ⟨I, hI, rfl⟩ := new_inst_back hI'
    obtain ⟨xs, hxs⟩ := args_back S.fit S.reach hB hI hx
    have e := swap_other S.fit S.reach hB hI hxs (.inr hop)
    rw [e] at hop hx
    exact ⟨B, I, zs, hB, hI, hop, hx, hys⟩

theorem valueCall_named {fn : Fn} {bs : List Block} {fs : List Fn} {cs js qs : List Nat}
    {σ₀ σ : Env} {b j : Nat} (S : Spot M X fn bs fs cs js qs σ₀ b j σ) {k g : Nat} {ys : List Val}
    (h : ValueCallAt ⟨M, fn, bs⟩ ⟨k, b, j, σ⟩ g ys) : g < M.fns.length := by
  obtain ⟨B, I, zs, hB, hI, _, hx, _⟩ := h
  exact head_named (fn := fn) S.named (S.closedAt hB hI) hx

theorem rel_go (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F) {g₀ : Nat} {ys₀ : List Val} {c c' : Conf}
    (h : Rel M X g₀ ys₀ c c') (hn : NamedConf M.fns.length c) :
    (∀ e d, Go M F c e d → ∃ d', Go (apply M pl) F c' e d' ∧ Rel M X g₀ ys₀ d d') ∧
    (∀ e d', Go (apply M pl) F c' e d' → ∃ d, Go M F c e d ∧ Rel M X g₀ ys₀ d d') := by
  have ⟨h₁, h₂⟩ := rel_move hc hp hF h hn
  cases c with
  | trap k =>
    cases c' <;> first | exact h.elim | skip
    constructor <;> intro e d hm <;> cases hm <;> (rename_i hm; cases hm)
  | ret v fs =>
    cases c' <;> first | exact h.elim | skip
    constructor
    · intro e d hm
      cases hm with
      | plain _ hm => obtain ⟨d', hd, hr⟩ := h₁ e d hm; exact ⟨d', .plain (fun _ _ _ _ _ e => by cases e) hd, hr⟩
    · intro e d hm
      cases hm with
      | plain _ hm => obtain ⟨d', hd, hr⟩ := h₂ e d hm; exact ⟨d', .plain (fun _ _ _ _ _ e => by cases e) hd, hr⟩
  | run f fs =>
    cases c' <;> first | exact h.elim | skip
    rename_i f' fs'
    have hrel := h
    obtain ⟨args, ⟨P, σ₀, hP, h₀, hr, ⟨hlt, hs, hb, hi, he⟩, hpre⟩, hl⟩ := h
    obtain ⟨fn, bs, hf, hbd, rfl⟩ := progAt_some hP
    obtain ⟨g, b, i, σ⟩ := f
    obtain ⟨g', b', i', σ'⟩ := f'
    simp only at hb hi he hs hpre hP hf hr hl hlt
    subst hb hi he
    have hP' := progAt_new (pl := pl) hf hbd hs
    have S := spot_of (pl := pl) hc hp hf hbd h₀ hr hs hpre hn
    have hiff := fun h ys => valueCall_new (body := some (newBody M pl fn bs g g')) (k := g) (k' := g') (g := h) (ys := ys) S
    have hsend : ∀ h ys, ValueCallAt ⟨M, fn, bs⟩ ⟨g, b', i', σ'⟩ h ys → Sends M X h h ys :=
      fun h ys hv => ⟨valueCall_named S hv, .inl rfl⟩
    have hres := fun v => resume_iff (M := M) (fn := fn) (bs := bs) (fs := table M pl) (body := some (newBody M pl fn bs g g'))
      (cs := (siteLists (pl g) g g').1) (js := (siteLists (pl g) g g').2.1) (qs := (siteLists (pl g) g g').2.2)
      (f := ⟨g, b', i', σ'⟩) (f' := ⟨g', b', i', σ'⟩) (v := v) rfl rfl rfl rfl
    have hgood : Good M X ⟨g, b', i', σ'⟩ ⟨g', b', i', σ'⟩ args :=
      ⟨_, σ₀, hP, h₀, hr, ⟨hlt, hs, rfl, rfl, rfl⟩, hpre⟩
    have henter : ∀ h ys f₁, ValueCallAt ⟨M, fn, bs⟩ ⟨g, b', i', σ'⟩ h ys → Enter M h ys f₁ →
        Rel M X g₀ ys₀ (.run f₁ (⟨g, b', i', σ'⟩ :: fs)) (.run { f₁ with fn := h } (⟨g', b', i', σ'⟩ :: fs')) := by
      intro h ys f₁ hv h₁
      obtain ⟨args₁, ha, hfn, hgood₁⟩ := good_enter h₁ (hsend h ys hv)
      refine ⟨args₁, hgood₁, _, args, ys, hP, ?_, ha.symm, hgood, hl⟩
      rw [hfn]; exact .inr hv
    have hback : ∀ v f₂ h ys, ValueCallAt ⟨M, fn, bs⟩ ⟨g, b', i', σ'⟩ h ys → progAt M h = none → F h ys (.ret v) →
        Resume ⟨M, fn, bs⟩ ⟨g, b', i', σ'⟩ v f₂ → Rel M X g₀ ys₀ (.run f₂ fs) (.run { f₂ with fn := g' } fs') := by
      intro v f₂ h ys hv hnone hans h₂
      have ⟨hr₂, e₂⟩ := back_step hr (.inr hv) (hF h ys v hnone hans) h₂
      obtain ⟨a₂, b₂, c₂, d₂⟩ := f₂
      simp only at e₂; subst e₂
      exact ⟨args, ⟨_, σ₀, hP, h₀, hr₂, ⟨hlt, hs, rfl, rfl, rfl⟩, hpre⟩, hl⟩
    have hnone_iff : ∀ h ys, ValueCallAt ⟨M, fn, bs⟩ ⟨g, b', i', σ'⟩ h ys →
        (progAt (apply M pl) h = none ↔ progAt M h = none) :=
      fun h ys hv => progAt_new_none (hsend h ys hv).1 (.inl rfl)
    constructor
    · intro e d hm
      cases hm with
      | plain hv hm =>
        obtain ⟨d', hd, hr'⟩ := h₁ e d hm
        refine ⟨d', .plain ?_ hd, hr'⟩
        intro f₁ fs₁ P₁ h ys e₁ hP₁ hv'
        cases e₁
        rw [hP'] at hP₁; cases hP₁
        exact hv _ _ _ h ys rfl hP ((hiff h ys).mpr hv')
      | enter hP₂ hv h₁ =>
        rw [hP] at hP₂; cases hP₂
        exact ⟨_, .enter hP' ((hiff _ _).mp hv) (enter_new h₁ (hsend _ _ hv)), henter _ _ _ hv h₁⟩
      | foreign hP₂ hv hnone hans h₂ =>
        rw [hP] at hP₂; cases hP₂
        exact ⟨_, .foreign hP' ((hiff _ _).mp hv) ((hnone_iff _ _ hv).mpr hnone) hans ((hres _).1 _ h₂),
          hback _ _ _ _ hv hnone hans h₂⟩
      | foreignTrap hP₂ hv hnone hans =>
        rw [hP] at hP₂; cases hP₂
        exact ⟨_, .foreignTrap hP' ((hiff _ _).mp hv) ((hnone_iff _ _ hv).mpr hnone) hans, rfl⟩
    · intro e d hm
      cases hm with
      | plain hv hm =>
        obtain ⟨d', hd, hr'⟩ := h₂ e d hm
        refine ⟨d', .plain ?_ hd, hr'⟩
        intro f₁ fs₁ P₁ h ys e₁ hP₁ hv'
        cases e₁
        rw [hP] at hP₁; cases hP₁
        exact hv _ _ _ h ys rfl hP' ((hiff h ys).mp hv')
      | enter hP₂ hv h₁ =>
        rw [hP'] at hP₂; cases hP₂
        have hv' := (hiff _ _).mpr hv
        obtain ⟨f₂, h₃, rfl⟩ := enter_old h₁ (hsend _ _ hv')
        exact ⟨_, .enter hP hv' h₃, henter _ _ _ hv' h₃⟩
      | foreign hP₂ hv hnone hans h₂ =>
        rw [hP'] at hP₂; cases hP₂
        have hv' := (hiff _ _).mpr hv
        have hnone' := (hnone_iff _ _ hv').mp hnone
        obtain ⟨f₂, h₄, rfl⟩ := (hres _).2 _ h₂
        exact ⟨_, .foreign hP hv' hnone' hans h₄, hback _ _ _ _ hv' hnone' hans h₄⟩
      | foreignTrap hP₂ hv hnone hans =>
        rw [hP'] at hP₂; cases hP₂
        have hv' := (hiff _ _).mpr hv
        exact ⟨_, .foreignTrap hP hv' ((hnone_iff _ _ hv').mp hnone) hans, rfl⟩

theorem rel_gstep (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F) {g₀ : Nat} {ys₀ : List Val} {c c' : Conf}
    (h : Rel M X g₀ ys₀ c c') (hn : NamedConf M.fns.length c) :
    (∀ e d, GStep M.fns.length M F c e d → ∃ d', GStep M.fns.length (apply M pl) F c' e d' ∧ Rel M X g₀ ys₀ d d') ∧
    (∀ e d', GStep M.fns.length (apply M pl) F c' e d' → ∃ d, GStep M.fns.length M F c e d ∧ Rel M X g₀ ys₀ d d') := by
  have ⟨h₁, h₂⟩ := rel_go hc hp hF h hn
  constructor
  · intro e d ⟨hm, hd⟩
    obtain ⟨d', hm', hr⟩ := h₁ e d hm
    exact ⟨d', ⟨hm', (sameConf_named hr.same).mp hd⟩, hr⟩
  · intro e d' ⟨hm, hd⟩
    obtain ⟨d, hm', hr⟩ := h₂ e d' hm
    exact ⟨d, ⟨hm', (sameConf_named hr.same).mpr hd⟩, hr⟩

theorem removal_lockstep (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F) {g : Nat} {ys : List Val}
    {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) :
    Lockstep M.fns.length (GStep M.fns.length M F) (GStep M.fns.length (apply M pl) F) (.run f₀ []) (.run f₀ []) := by
  refine ⟨fun c c' => Rel M X g ys c c' ∧ NamedConf M.fns.length c, ⟨rel_start h₀, hn⟩, ?_⟩
  intro c c' ⟨hr, hna⟩
  have ⟨h₁, h₂⟩ := rel_gstep hc hp hF hr hna
  refine ⟨hr.same, ?_, ?_⟩
  · intro e d hd
    obtain ⟨d', hd', hr'⟩ := h₁ e d hd
    exact ⟨d', hd', hr', hd.2⟩
  · intro e d' hd
    obtain ⟨d, hd', hr'⟩ := h₂ e d' hd
    exact ⟨d, hd', hr', hd'.2⟩

theorem same_self {n : Nat} {f : Frame} (h : f.fn < n) : SameFrame n f f := ⟨h, .inl rfl, rfl, rfl, rfl⟩

theorem resume_fn {P : Prog} {f f₂ : Frame} {v : Option Val} (h : Resume P f v f₂) : f₂.fn = f.fn := by
  obtain ⟨_, I, _, _, hm⟩ := h
  cases hr : I.res with
  | none => rw [hr] at hm; simp only at hm; rw [hm]
  | some r => rw [hr] at hm; simp only at hm; obtain ⟨_, _, _, e⟩ := hm; rw [e]

theorem move_same {c d : Conf} {e : Option Event} (h : SameConf M.fns.length c c) (hm : Move M F c e d) :
    SameConf M.fns.length d d := by
  cases hm with
  | @inner _ f fs s =>
    cases s with
    | run b i σ => exact ⟨same_self h.1.1, h.2⟩
    | ret v => exact ⟨rfl, h.2⟩
    | trap k => exact rfl
  | enter hP _ h₁ =>
    obtain ⟨_, _, hP₁, _, _, hfn, _⟩ := h₁
    exact ⟨same_self (by rw [hfn]; exact progAt_lt hP₁), h.1, h.2⟩
  | foreign _ _ _ _ h₂ => exact ⟨same_self (by rw [resume_fn h₂]; exact h.1.1), h.2⟩
  | foreignTrap => exact rfl
  | back _ h₂ => exact ⟨same_self (by rw [resume_fn h₂]; exact h.2.1.1), h.2.2⟩

theorem go_same {c d : Conf} {e : Option Event} (h : SameConf M.fns.length c c) (hm : Go M F c e d) :
    SameConf M.fns.length d d := by
  cases hm with
  | plain _ hm => exact move_same h hm
  | enter hP _ h₁ =>
    obtain ⟨_, _, hP₁, _, _, hfn, _⟩ := h₁
    exact ⟨same_self (by rw [hfn]; exact progAt_lt hP₁), h.1, h.2⟩
  | foreign _ _ _ _ h₂ => exact ⟨same_self (by rw [resume_fn h₂]; exact h.1.1), h.2⟩
  | foreignTrap => exact rfl

theorem lockstep_with_itself {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) :
    Lockstep M.fns.length (GStep M.fns.length M F) (GStep M.fns.length M F) (.run f₀ []) (.run f₀ []) := by
  refine ⟨fun c c' => c = c' ∧ SameConf M.fns.length c c, ⟨rfl, ?_, trivial⟩, ?_⟩
  · obtain ⟨_, _, hP₁, _, _, hfn, _⟩ := h₀
    exact same_self (by rw [hfn]; exact progAt_lt hP₁)
  · rintro c _ ⟨rfl, hs⟩
    exact ⟨hs, fun e d hd => ⟨d, hd, rfl, go_same hs hd.1⟩, fun e d hd => ⟨d, hd, rfl, go_same hs hd.1⟩⟩

theorem rel_gruns (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F) {g : Nat} {ys : List Val} {f₀ : Frame}
    (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) {tr : List Event} {c' : Conf}
    (hr : Runs (GStep M.fns.length (apply M pl) F) (.run f₀ []) tr c') :
    ∃ c, Runs (GStep M.fns.length M F) (.run f₀ []) tr c ∧ Rel M X g ys c c' ∧ NamedConf M.fns.length c := by
  induction hr with
  | init => exact ⟨_, .init, rel_start h₀, hn⟩
  | step _ hs ih =>
    obtain ⟨c, hr', hrel, hna⟩ := ih
    obtain ⟨d, hd, hrel'⟩ := (rel_gstep hc hp hF hrel hna).2 _ _ hs
    exact ⟨d, .step hr' hd, hrel', hd.2⟩

theorem every_unchecked_entry_is_proved (hc : Closed M) (hp : PlanOk M X pl) (hF : ForeignKeeps M X F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    {tr : List Event} {f' : Frame} {fs' : List Frame} {h : Nat}
    (hr : Runs (GStep M.fns.length (apply M pl) F) (.run f₀ []) tr (.run f' fs')) (hu : f'.fn = M.fns.length + h) :
    ∃ P args σ₀, progAt M h = some P ∧ Init P args σ₀ ∧ (X h).pre (args.map seen) ∧
      XReach P (Keeps X) σ₀ (.run f'.blk f'.ix f'.env) := by
  obtain ⟨c, hr₀, hrel, hn₀⟩ := rel_gruns hc hp hF h₀ hn hr
  clear hr₀ hn₀
  cases c <;> first | exact hrel.elim | skip
  rename_i f fs
  obtain ⟨args, ⟨P, σ₀, hP, hi, hx, ⟨hlt, hs, hb, hj, he⟩, hpre⟩, _⟩ := hrel
  have e : f.fn = h := by omega
  subst e
  exact ⟨P, args, σ₀, hP, hi, hpre hu, by rw [hb, hj, he]; exact hx⟩

end

theorem no_failing_check_is_lost {n : Nat} {M N : Module} {F : Foreign} {c₀ c₀' : Conf} {tr : List Event} {c : Conf} {k : Trap}
    (h : Lockstep n (GStep n M F) (GStep n N F) c₀ c₀') (hr : Runs (GStep n M F) c₀ tr c) (hk : FailsAt M c k) :
    ∃ c', Runs (GStep n N F) c₀' tr c' ∧ SameConf n c c' ∧ MustTrap (GStep n N F) c' k := by
  obtain ⟨c', hr', hl⟩ := (h.runs tr).1 c hr
  exact ⟨c', hr', hl.same, hl.mustTrap.mp (fails_must_trap hk)⟩

end Calls
