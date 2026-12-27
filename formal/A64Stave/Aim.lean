import A64Stave.Step

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open Ir (Val Inst Term Module Block Vid Bid FnId World Frame Dest State Ty Mem Runs)
open Ir.Code (Names Must Back Spec Post wpInsts wpTerm At Agree)

section
variable {W : World} {M : Module}

def Keeps (W : World) (M : Module) : Nat → State → Prop
  | 0, _ => True
  | k + 1, s => (∃ c s', Ir.step W.toFixed M c s = .next s') ∧ (∀ c, (Ir.step W.toFixed M c s).Calm) ∧
      ∀ c s', Ir.step W.toFixed M c s = .next s' → Keeps W M k s'

theorem Keeps.pred : ∀ {k : Nat} {s : State}, Keeps W M (k + 1) s → Keeps W M k s
  | 0, _, _ => trivial
  | _ + 1, _, h => ⟨h.1, h.2.1, fun c s' e => (h.2.2 c s' e).pred⟩

structure Endless (W : World) (M : Module) (f : FnId) (as : List Val) (m : Mem) : Prop where
  enters : ∃ c, ∀ d, ∃ fr n, Ir.enter M c f as d m = .go fr n
  good : ∀ c d, Ir.enter M c f as d m ≠ .bad
  runs : ∀ c d fr n rest, Ir.enter M c f as d m = .go fr n → ∀ tr s, Runs W M ⟨fr :: rest, n⟩ tr s →
    tr = [] ∧ (∃ c' s', Ir.step W.toFixed M c' s = .next s') ∧ ∀ c', (Ir.step W.toFixed M c' s).Calm

theorem runs_of_keeps {s s' : State} {tr : List Ir.Event} (r : Runs W M s tr s') (h : ∀ k, Keeps W M k s) : tr = [] ∧ ∀ k, Keeps W M k s' := by
  induction r with
  | here => exact ⟨rfl, h⟩
  | more st _ ih =>
    cases st with
    | silent e =>
      obtain ⟨rfl, h'⟩ := ih fun k => (h (k + 1)).2.2 _ _ e
      exact ⟨rfl, h'⟩
    | @outside c _ _ _ _ _ _ _ e _ => rcases (h 1).2.1 c with h | ⟨m, h⟩ | ⟨s, h⟩ <;> rw [h] at e <;> cases e

theorem keeps_of_runs : ∀ (k : Nat) {s : State}, (∀ tr s', Runs W M s tr s' →
    tr = [] ∧ (∃ c t, Ir.step W.toFixed M c s' = .next t) ∧ ∀ c, (Ir.step W.toFixed M c s').Calm) → Keeps W M k s
  | 0, _, _ => trivial
  | k + 1, s, h => ⟨(h _ _ (.here s)).2.1, (h _ _ (.here s)).2.2, fun _ _ e => keeps_of_runs k fun _ _ r => h _ _ (.more (.silent e) r)⟩

theorem Endless.start {f : FnId} {as : List Val} {m : Mem} (h : Endless W M f as m) :
    (∃ c t, Ir.start M c f as m = some t) ∧ ∀ c t, Ir.start M c f as m = some t → ∀ k, Keeps W M k t := by
  refine ⟨?_, fun c t ht k => ?_⟩
  · obtain ⟨c, h⟩ := h.enters
    obtain ⟨fr, n, h⟩ := h .none
    exact ⟨c, ⟨[fr], n⟩, by unfold Ir.start; rw [h]⟩
  · unfold Ir.start at ht
    split at ht
    · rename_i fr n he
      cases ht
      exact keeps_of_runs k (h.runs c .none fr n [] he)
    · cases ht

theorem Endless.no_end {f : FnId} {as : List Val} {m : Mem} (h : Endless W M f as m) {c : Ir.Choice} {t : State} (ht : Ir.start M c f as m = some t)
    {tr : List Ir.Event} {e : Ir.End} (he : Ir.Ends W M t tr e) : ∃ n, e = .trap .stackOverflow none n := by
  obtain ⟨s', c', r, he⟩ := he
  rcases ((runs_of_keeps r (h.start.2 c t ht)).2 1).2.1 c' with h | ⟨m, h⟩ | ⟨s, h⟩ <;> rw [h] at he <;> cases he
  exact ⟨m, rfl⟩

theorem Endless.forever {f : FnId} {as : List Val} {m : Mem} (h : Endless W M f as m) : ∃ c t, Ir.start M c f as m = some t ∧ Ir.Forever W M t := by
  obtain ⟨⟨c, t, ht⟩, hk⟩ := h.start
  have on : ∀ s : { s // ∀ k, Keeps W M k s }, ∃ s' : { s // ∀ k, Keeps W M k s }, Ir.Step W M s.1 [] s'.1 := fun ⟨s, hs⟩ => by
    obtain ⟨c, s', e⟩ := (hs 1).1
    exact ⟨⟨s', fun k => (hs (k + 1)).2.2 _ _ e⟩, .silent e⟩
  refine ⟨c, t, ht, fun i => (Nat.rec ⟨t, hk c t ht⟩ (fun _ s => Classical.choose (on s)) i : { s // ∀ k, Keeps W M k s }).1, rfl, fun i => ?_⟩
  exact Classical.choose_spec (on _)

theorem Endless.not_spec {f : FnId} {as : List Val} {m : Mem} {Q : Post} (h : Endless W M f as m) : ¬ Spec W M f as m Q := by
  intro k
  obtain ⟨c, t, v, n, h1, h2, _⟩ := k.gives.some_run
  obtain ⟨_, h3⟩ := h.no_end h1 h2
  cases h3

structure Aim (W : World) (M : Module) (d : Dest) (rest : List Frame) where
  Q : Post
  now : State → Prop
  next : State → Prop
  Lost : FnId → List Val → Mem → Prop
  back : ∀ {s}, Back W M rest d Q s → now s
  more : ∀ {s}, (∃ c s', Ir.step W.toFixed M c s = .next s') → (∀ c, (Ir.step W.toFixed M c s).Calm) →
    (∀ c s', Ir.step W.toFixed M c s = .next s' → next s') → now s
  weak : ∀ {s}, now s → next s
  lost : ∀ {g as m}, Lost g as m → (∃ c, ∀ d, ∃ fr n, Ir.enter M c g as d m = .go fr n) ∧ (∀ c d, Ir.enter M c g as d m ≠ .bad) ∧
    ∀ c d fr n rest, Ir.enter M c g as d m = .go fr n → now ⟨fr :: rest, n⟩

def Aim.must (W : World) (M : Module) (d : Dest) (rest : List Frame) (Q : Post) : Aim W M d rest where
  Q := Q
  now := Must W M (Back W M rest d Q)
  next := Must W M (Back W M rest d Q)
  Lost := fun _ _ _ => False
  back := .here
  more := .more
  weak := id
  lost := False.elim

def Aim.keeps (W : World) (M : Module) (d : Dest) (rest : List Frame) (k : Nat) : Aim W M d rest where
  Q := fun _ _ => False
  now := Keeps W M (k + 1)
  next := Keeps W M k
  Lost := Endless W M
  back := by
    rintro _ ⟨_, _, _, _, _, _, _, _, h⟩
    cases h
  more := fun a b c => ⟨a, b, c⟩
  weak := Keeps.pred
  lost := fun h => ⟨h.enters, h.good, fun c d fr n rest e => keeps_of_runs _ (h.runs c d fr n rest e)⟩

variable {d : Dest} {rest : List Frame} (A : Aim W M d rest)

theorem Aim.then {P : State → Prop} {s : State} (h : Must W M P s) (k : ∀ s, P s → A.now s) : A.now s := by
  induction h with
  | here h => exact k _ h
  | more a b _ ih => exact A.more a b fun c s' e => A.weak (ih c s' e)

theorem Aim.one {s s' : State} (h : ∀ c, Ir.step W.toFixed M c s = .next s') (k : A.next s') : A.now s :=
  A.more ⟨⟨false, [], fun _ => 0⟩, s', h _⟩ (fun c => .inr (.inr ⟨s', h c⟩)) fun c s'' e => by
    rw [h c] at e; cases e; exact k

def Aim.Call (ty : Option Ty) (g : FnId) (as : List Val) (m : Mem) (K : Post) : Prop :=
  (∃ x bs, M.fn? g = some x ∧ x.body = some bs ∧ x.head.fits M.tab.types as ty = true) ∧ (Spec W M g as m K ∨ A.Lost g as m)

variable {f : FnId} {b : Bid} {x : Block}

theorem Aim.insts (hx : M.block? f b = some x) {K : Names → Mem → Prop}
    (last : ∀ fr e m, At f b d x.insts.size e fr → K e m → A.now ⟨fr :: rest, m⟩) :
    ∀ (is : List Inst) (p : Nat) (fr : Frame) (e : Names) (m : Mem), x.insts.toList.drop p = is → p ≤ x.insts.size →
      At f b d p e fr → wpInsts W.toFixed M.tab A.Call K is e m → A.now ⟨fr :: rest, m⟩
  | [], p, fr, e, m, hd, hp, ha, h => by
    have : p = x.insts.size := by
      have := congrArg List.length hd
      simp only [List.length_drop, Array.length_toList, List.length_nil] at this
      omega
    exact last fr e m (this ▸ ha) h
  | i :: is, p, fr, e, m, hd, hp, ha, h => by
    have hi : x.insts[p]? = some i := by
      have := congrArg (·[0]?) hd
      simpa using this
    have lt : p < x.insts.size := (Array.getElem?_eq_some_iff.mp hi).1
    have hd' : x.insts.toList.drop (p + 1) = is := by
      rw [← List.drop_drop, hd]; rfl
    obtain ⟨hs, h⟩ := h
    have run : ∀ c, Ir.step W.toFixed M c ⟨fr :: rest, m⟩ = Ir.stepAct M c fr rest m i
        (Ir.act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (e.opnd W.toFixed M.tab))) := by
      intro c
      unfold Ir.step
      dsimp only
      rw [ha.fn, ha.blk, hx]
      dsimp only
      rw [ha.pos, hi]
      dsimp only
      unfold Ir.stepInst
      rw [ite_eq_right hs, ha.env.opnds]
    have next := fun fr e m => Aim.insts hx last is (p + 1) fr e m hd' lt
    have one : ∀ c, (Ir.step W.toFixed M c ⟨fr :: rest, m⟩).Calm ∧
        ∀ s', Ir.step W.toFixed M c ⟨fr :: rest, m⟩ = .next s' → A.next s' := by
      intro c
      have h := h c.fill
      rw [run]
      generalize Ir.act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (e.opnd W.toFixed M.tab)) = a at h
      cases a with
      | val v n =>
        refine ⟨.inr (.inr ⟨_, rfl⟩), fun s' e' => ?_⟩
        cases e'
        exact A.weak (next _ _ _ ⟨ha.fn, ha.blk, by simp only [Ir.Frame.after, ha.pos], ha.dest, ha.slots, ha.env.set _ _⟩ h)
      | call g as st =>
        cases st with
        | true => cases h
        | false =>
          obtain ⟨⟨g', bs, h1, h2, h3⟩, h4⟩ := h
          unfold Ir.stepAct
          dsimp only
          by_cases ho : c.overflow = true
          · rw [ite_eq_left ho]
            exact ⟨.inr (.inl ⟨_, rfl⟩), fun _ e' => by cases e'⟩
          · rw [ite_eq_right ho, h1]
            dsimp only
            rw [h2]
            dsimp only
            rw [ite_eq_left (by simpa [Ir.wants] using h3)]
            have good : Ir.enter M c g as (Ir.dest i.res false) m ≠ .bad := by
              rcases h4 with h4 | h4
              · exact h4.good _ _
              · exact (A.lost h4).2.1 _ _
            cases he : Ir.enter M c g as (Ir.dest i.res false) m with
            | bad => exact absurd he good
            | noRoom => exact ⟨.inl rfl, fun _ e' => by cases e'⟩
            | go fr' n =>
              refine ⟨.inr (.inr ⟨_, rfl⟩), fun s' e' => A.weak ?_⟩
              cases e'
              rcases h4 with h4 | h4
              · refine A.then (h4.runs c _ fr' n (fr.after none none :: rest) he) ?_
                rintro ⟨_, mem⟩ ⟨fr'', b', o, rfl, hdest, hb, hi', ht, hK⟩
                refine A.one (s' := ⟨{ fr.after none none with env := Ir.give (fr.after none none).env fr''.dest (o.map (Ir.opnd W.toFixed M.tab fr''.env)) } :: rest, mem.close fr''.slots⟩) ?_ (A.weak ?_)
                · intro c
                  unfold Ir.step
                  dsimp only
                  rw [hb]
                  dsimp only
                  rw [hi', ht]
                  rfl
                · refine next _ _ _ ⟨ha.fn, ha.blk, by simp only [Ir.Frame.after, ha.pos], ha.dest, ha.slots, ?_⟩ hK
                  rw [hdest]
                  exact ha.env.give _ _
              · exact (A.lost h4).2.2 _ _ _ _ _ he
      | trap k => cases h
      | wrong w => cases h
      | ask o as => cases h
    by_cases hn : ∃ c s', Ir.step W.toFixed M c ⟨fr :: rest, m⟩ = .next s'
    · exact A.more hn (fun c => (one c).1) fun c => (one c).2
    · exfalso
      have h := h fun _ => 0
      cases hact : Ir.act W.toFixed M.tab m (fun _ => 0) i.op i.ty i.tys (i.args.map (e.opnd W.toFixed M.tab)) with
      | val v n => exact hn ⟨⟨false, [], fun _ => 0⟩, _, by rw [run, hact]; rfl⟩
      | trap k => rw [hact] at h; cases h
      | wrong w => rw [hact] at h; cases h
      | ask o as => rw [hact] at h; cases h
      | call g as st =>
        rw [hact] at h
        cases st with
        | true => cases h
        | false =>
          obtain ⟨⟨g', bs, h1, h2, h3⟩, h4⟩ := h
          have enters : ∃ c, ∀ d, ∃ fr n, Ir.enter M c g as d m = .go fr n := by
            rcases h4 with h4 | h4
            · exact h4.enters
            · exact (A.lost h4).1
          obtain ⟨c, hc⟩ := enters
          obtain ⟨fr', n, hc⟩ := hc (Ir.dest i.res false)
          refine hn ⟨⟨false, c.slots, fun _ => 0⟩, ⟨fr' :: fr.after none none :: rest, n⟩, ?_⟩
          rw [run, hact]
          unfold Ir.stepAct
          dsimp only
          rw [ite_eq_right Bool.false_ne_true, h1]
          dsimp only
          rw [h2]
          dsimp only
          rw [ite_eq_left (by simpa [Ir.wants] using h3)]
          have : Ir.enter M ⟨false, c.slots, fun _ => 0⟩ g as (Ir.dest i.res false) m = .go fr' n := hc
          rw [this]

def Aim.Go (f : FnId) (b : Bid) (as : List Val) (e : Names) (m : Mem) : Prop :=
  ∃ x, M.block? f b = some x ∧ ∀ fr, At f b d 0 (Names.bind x.params as e) fr → A.next ⟨fr :: rest, m⟩

def Aim.Safe (f : FnId) (is : List Inst) (t : Term) (e : Names) (m : Mem) : Prop :=
  wpInsts W.toFixed M.tab A.Call (wpTerm W.toFixed M.tab (A.Go f) A.Q t) is e m

theorem Aim.block (hx : M.block? f b = some x) {fr : Frame} {e : Names} {m : Mem} (ha : At f b d 0 e fr)
    (h : A.Safe f x.insts.toList x.term e m) : A.now ⟨fr :: rest, m⟩ := by
  refine A.insts hx ?_ x.insts.toList 0 fr _ m rfl (Nat.zero_le _) ha h
  intro fr e m ha h
  have run : ∀ c, Ir.step W.toFixed M c ⟨fr :: rest, m⟩ = Ir.stepTerm W.toFixed M fr rest m x.term := by
    intro c
    unfold Ir.step
    dsimp only
    rw [ha.fn, ha.blk, hx]
    dsimp only
    rw [ha.pos, Array.getElem?_eq_none (Nat.le_refl _)]
  have go : ∀ t : Ir.Target, A.Go f t.blk (t.args.map (e.opnd W.toFixed M.tab)) e m →
      ∃ s', Ir.jump W.toFixed M fr rest m t = .next s' ∧ A.next s' := by
    rintro t ⟨y, hy, h⟩
    unfold Ir.jump
    rw [ha.fn, hy]
    refine ⟨_, rfl, h _ ⟨rfl, rfl, rfl, ha.dest, ha.slots, ?_⟩⟩
    rw [ha.env.opnds]
    exact ha.env.bind
  cases ht : x.term with
  | br t =>
    rw [ht] at h run
    obtain ⟨s', h1, h2⟩ := go t h
    exact A.one (fun c => (run c).trans h1) h2
  | cbr c t u =>
    rw [ht] at h run
    obtain ⟨h1, h2⟩ := h
    have cond : ∀ c', Ir.step W.toFixed M c' ⟨fr :: rest, m⟩ =
        Ir.jump W.toFixed M fr rest m (if (e.opnd W.toFixed M.tab c).isTrue then t else u) := by
      intro c'
      rw [run]
      unfold Ir.stepTerm
      dsimp only
      rw [ha.env.opnd]
    cases hc : (e.opnd W.toFixed M.tab c).isTrue with
    | true =>
      rw [hc] at cond
      obtain ⟨s', h3, h4⟩ := go t (h1 hc)
      exact A.one (fun c => (cond c).trans h3) h4
    | false =>
      rw [hc] at cond
      obtain ⟨s', h3, h4⟩ := go u (h2 hc)
      exact A.one (fun c => (cond c).trans h3) h4
  | switch c cs d => rw [ht] at h; cases h
  | unreachable => rw [ht] at h; cases h
  | ret o =>
    rw [ht] at h
    refine A.back ⟨fr, x, o, rfl, ha.dest, by rw [ha.fn, ha.blk]; exact hx, by rw [ha.pos]; exact Array.getElem?_eq_none (Nat.le_refl _), ht, ?_⟩
    rw [ha.slots, Ir.Code.close_nil, ha.env.opnds]
    exact h

theorem Aim.go_of {as : List Val} {e : Names} {m : Mem} (hx : M.block? f b = some x)
    (h : A.Safe f x.insts.toList x.term (Names.bind x.params as e) m) : A.Go f b as e m :=
  ⟨x, hx, fun _ ha => A.weak (A.block hx ha h)⟩

theorem enter_of {as : List Val} {m : Mem} (hx : M.block? f 0 = some x) (hs : Ir.slotLays M.tab.types x = [])
    (hl : x.params.length ≤ as.length) :
    (∃ c, ∀ d, ∃ fr n, Ir.enter M c f as d m = .go fr n) ∧ (∀ c d, Ir.enter M c f as d m ≠ .bad) ∧
      ∀ c d fr n, Ir.enter M c f as d m = .go fr n → n = m ∧ At f 0 d 0 (Names.bind x.params as []) fr := by
  have full : ∀ c d, Ir.enter M c f as d m = match Ir.place [] c.slots m.live with
      | none => .noRoom
      | some rs => .go ⟨f, 0, 0, Ir.bind x.params as ∅, rs, d⟩ (m.open rs) := by
    intro c d
    unfold Ir.enter
    rw [hx]
    dsimp only
    rw [ite_eq_right (Nat.not_lt.mpr hl), hs]
    rfl
  refine ⟨⟨⟨false, [], fun _ => 0⟩, fun d => ⟨_, _, full _ d⟩⟩, fun c d => ?_, fun c d fr n' he => ?_⟩
  · rw [full]
    split <;> simp
  · rw [full] at he
    split at he
    · cases he
    · rename_i rs hr
      cases he
      cases hc : c.slots with
      | cons => rw [hc] at hr; cases hr
      | nil =>
        rw [hc] at hr
        cases hr
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Agree.bind fun v => by simp [Ir.Env.val, Names.val]⟩

end

end A64Stave
