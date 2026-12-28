import Leaf.Close

set_option autoImplicit false

namespace Leaf

open Ir (World Module Frame Dest Mem Val FnId Event)

structure Sent (C : Contract) (W : World) (M : Module) (f : FnId) (a0 : C.State)
    (R : Ir.State → C.State → Prop) (fr : Frame) (m : Mem) (g : FnId) (as : List Val) (d : Dest) (b : C.State) : Prop where
  enter : C.enter g as m b
  less : C.room b < C.room a0
  size : C.room a0 ≤ C.room b + C.size f
  back : ∀ c s0 tr v m' b', Ir.start M c g as m = some s0 → Ir.Ends W M s0 tr (.ret v m') → Reach C b b' ∨ 0 < C.room b →
    C.leave g as m b v m' b' → R ⟨[{ fr with env := Ir.give fr.env d v }], m'⟩ b'

inductive Way (C : Contract) (W : World) (M : Module) (calls : FnId → List FnId) (f : FnId) (args : List Val)
    (m0 : Mem) (a0 : C.State) (R : Ir.State → C.State → Prop) (s : Ir.State) (a : C.State) : Prop
  | turn : Turn C W M calls f args m0 a0 R s a → Way C W M calls f args m0 a0 R s a
  | call {tr : List Event} (t : Ir.State) (g : FnId) (as : List Val) (d : Dest) (fr : Frame) (b : C.State) :
      Ir.Runs W M s tr t → AtCall W.toFixed M t g as d [fr] → fr.fn = f → g ∈ calls f → Moves C a tr b →
      Sent C W M f a0 R fr t.mem g as d b → Way C W M calls f args m0 a0 R s a

theorem Way.pre {C : Contract} {W : World} {M : Module} {calls : FnId → List FnId} {f : FnId} {args : List Val} {m0 : Mem}
    {a0 : C.State} {R : Ir.State → C.State → Prop} {s t : Ir.State} {a : C.State} (h : Ir.Runs W M s [] t)
    (k : Way C W M calls f args m0 a0 R t a) : Way C W M calls f args m0 a0 R s a := by
  cases k with
  | call u g as d fr b h1 h2 h3 h4 h5 h6 => exact .call u g as d fr b (h.append h1) h2 h3 h4 h5 h6
  | turn k =>
    refine .turn ?_
    cases k with
    | wrong w b h1 h2 => exact .wrong w b (h1.pre h) h2
    | go s' b h1 h2 h3 => exact .go s' b (h1.pre h) h2 h3
    | ret v m b h1 h2 h3 => exact .ret v m b (h1.pre h) h2 h3
    | trap q st m b h1 h2 h3 h4 => exact .trap q st m b (h1.pre h) h2 h3 h4
    | tight b h1 h2 h3 => exact .tight b h1 h2 h3
    | halt o as m b h1 h2 h3 => exact .halt o as m b (h1.pre h) h2 h3
    | full u g as d fr b h1 h2 h3 h4 h5 h6 => exact .full u g as d fr b (h.append h1) h2 h3 h4 h5 h6
    | call u g as d fr b h1 h2 h3 h4 h5 h6 => exact .call u g as d fr b (h.append h1) h2 h3 h4 h5 h6

structure FnWay (C : Contract) (W : World) (M : Module) (calls : FnId → List FnId) (f : FnId) (args : List Val)
    (m0 : Mem) (a0 : C.State) (R : Ir.State → C.State → Prop) : Prop where
  start : ∃ c s0, Ir.start M c f args m0 = some s0 ∧ R s0 a0
  turn : ∀ s a, R s a → Way C W M calls f args m0 a0 R s a

section Run

variable {C : Contract} {W : World} {M : Module}

theorem FnSim.way {calls : FnId → List FnId} {f : FnId} {args : List Val} {m0 : Mem} {a0 : C.State}
    {R : Ir.State → C.State → Prop} (h : FnSim C W M calls f args m0 a0 R) : FnWay C W M calls f args m0 a0 R :=
  ⟨h.start, fun s a k => .turn (h.turn s a k)⟩

theorem Goes.reach (hq : ∀ a e b, ¬ C.talk a e b) {a b : C.State} {tr : List Event} (h : Goes C a tr b) : Reach C a b := by
  have e := h.quiet hq
  subst e
  exact h

theorem way_next (hq : ∀ a e b, ¬ C.talk a e b) {calls : FnId → List FnId} {f : FnId} {args : List Val} {m0 : Mem} {a0 : C.State}
    {R : Ir.State → C.State → Prop} (hc : ∀ g ∈ calls f, ∀ k < C.room a0, MeetsAt C W M g k) {s : Ir.State}
    {a : C.State} (T : Way C W M calls f args m0 a0 R s a) :
    Done C W M f args m0 a0 s a ∨ ∃ s' b tr, Passes W M s tr s' ∧ Moves C a tr b ∧ R s' b := by
  cases T with
  | turn T => exact turn_next hc T
  | @call tr t g as d fr b h1 h2 hf hg h3 K =>
    obtain ⟨c, s0, hs, D⟩ := hc g hg _ K.less as t.mem b K.enter rfl
    obtain ⟨fr0, hf0, _⟩ := start_frames hs
    have hne : s0.frames ≠ [] := by rw [hf0]; simp
    have hin : Ir.Runs W M s tr (lift d [fr] s0) := by
      have h4 := h1.append (.one (h2.enter hs))
      rwa [List.append_nil] at h4
    have hroom : C.room a0 ≤ C.room b + C.load ([fr].map (·.fn)) := by
      simpa [Contract.load, hf] using K.size
    cases D with
    | wrong w x e1 e2 => exact .inl (.wrong w x ((wrong_under e1 hne).pre hin) (h3.goes.trans e2))
    | ret v m x e1 e2 e3 =>
      exact .inr ⟨_, x, _, (ret_under e1 hne).pre hin, h3.trans e2, K.back c s0 _ v m x hs e1 (.inl (e2.reach hq)) e3⟩
    | trap k st m x e1 e2 e3 e4 => exact .inl (.trap k st m x ((trap_under e1 hne).pre hin) (h3.goes.trans e2) e3 e4)
    | deep x e1 e2 e3 => exact .inl (.deep x ((e1.under hne hroom).pre hin) (h3.goes.trans e2) e3)
    | tight x e1 e2 e3 =>
      refine .inl (.deep (tr := tr ++ []) x ⟨t, g, as, d, [fr], by rwa [List.append_nil], h2, ?_⟩ (h3.goes.trans e2) e3)
      rw [← h2.fns]
      have := K.size
      simp only [Contract.load, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hf]
      omega
    | halt o as m x e1 e2 e3 =>
      exact .inl (.halt o as m x (Unanswered.pre hin ⟨asks_under e1.1 hne, e1.2⟩) (h3.goes.trans e2) e3)
    | forever e1 => exact .inl (.forever (e1.under.pre hin h3.goes))

theorem ways_done (hq : ∀ a e b, ¬ C.talk a e b) {calls : FnId → List FnId} {f : FnId} {args : List Val} {m0 : Mem} {a0 : C.State}
    {R : Ir.State → C.State → Prop} (hc : ∀ g ∈ calls f, ∀ k < C.room a0, MeetsAt C W M g k)
    (turn : ∀ s a, R s a → Way C W M calls f args m0 a0 R s a) {s : Ir.State} {a : C.State} (h : R s a) :
    Done C W M f args m0 a0 s a := by
  by_cases hd : Done C W M f args m0 a0 s a
  · exact hd
  refine .forever (together_of (P := fun s a => R s a ∧ ¬ Done C W M f args m0 a0 s a) ?_ ⟨h, hd⟩)
  rintro s a ⟨h1, h2⟩
  rcases way_next hq hc (turn s a h1) with h3 | ⟨s', b, tr, h3, h4, h5⟩
  · exact absurd h3 h2
  · exact ⟨s', b, tr, h3, h4, h5, fun h6 => h2 (h6.pre h3.runs h4.goes)⟩

theorem fn_goal_way (hq : ∀ a e b, ¬ C.talk a e b) {calls : FnId → List FnId} {f : FnId}
    (h : ∀ args m0 a0, C.enter f args m0 a0 → ∃ R, FnWay C W M calls f args m0 a0 R) : FnGoal C W M calls f := by
  intro n hc args m0 a0 hE hn
  subst hn
  obtain ⟨R, S⟩ := h args m0 a0 hE
  obtain ⟨c, s0, h1, h2⟩ := S.start
  exact ⟨c, s0, h1, ways_done hq hc S.turn h2⟩

end Run

end Leaf
