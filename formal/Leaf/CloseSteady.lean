import Leaf.CloseLoud

set_option autoImplicit false

namespace Leaf

open Ir (World Module Mem Val FnId Event)

def Calm (C : Contract) (Z : C.State → Prop) (a : C.State) : Prop := ∀ tr b, Goes C a tr b → ¬ Z b

theorem Calm.later {C : Contract} {Z : C.State → Prop} {a b : C.State} {tr : List Event} (h : Calm C Z a) (k : Goes C a tr b) : Calm C Z b :=
  fun _ _ h1 => h _ _ (k.trans h1)

def Contract.steady (C : Contract) (Z : C.State → Prop) : Contract :=
  { C with enter := fun f as m a => C.enter f as m a ∧ Calm C Z a }

def Contract.settled (C : Contract) (Z : C.State → Prop) : Contract := (C.steady Z).strict fun _ b => Calm C Z b

section Steady

variable {C : Contract} {Z : C.State → Prop} {W : World} {M : Module}

theorem carry_steady : Carry C (C.steady Z) id :=
  ⟨fun h => h, fun h => h, fun _ => rfl, rfl, rfl, fun h => h, fun h => h, fun h => h⟩

theorem carry_loose : Carry (C.steady Z) C id :=
  ⟨fun h => h, fun h => h, fun _ => rfl, rfl, rfl, fun h => h, fun h => h, fun h => h⟩

theorem carry_settled : Carry C (C.settled Z) id :=
  ⟨fun h => h, fun h => h, fun _ => rfl, rfl, rfl, fun h => h, fun h => h, fun h => h⟩

theorem carry_inner {L : C.State → C.State → Prop} : Carry (C.steady Z) ((C.strict L).steady Z) id :=
  ⟨fun h => h, fun h => h, fun _ => rfl, rfl, rfl, fun h => h, fun h => h, fun h => h⟩

theorem carry_outer {L : C.State → C.State → Prop} : Carry ((C.strict L).steady Z) (C.steady Z) id :=
  ⟨fun h => h, fun h => h, fun _ => rfl, rfl, rfl, fun h => h, fun h => h, fun h => h⟩

theorem calm_strict {L : C.State → C.State → Prop} {a : C.State} : Calm (C.strict L) Z a ↔ Calm C Z a :=
  ⟨fun h tr b k => h tr b (carry_strict.goes k), fun h tr b k => h tr b (carry_relax.goes k)⟩

theorem Meets.steady {f : FnId} (h : Meets C W M f) : Meets (C.steady Z) W M f := by
  intro n args m0 a0 hE hn
  obtain ⟨c, s0, h1, D⟩ := h n args m0 a0 hE.1 hn
  exact ⟨c, s0, h1, carry_steady.done (fun _ _ h2 => h2) D⟩

theorem steady_none {f : FnId} (h : Meets (C.steady fun _ => False) W M f) : Meets C W M f := by
  intro n args m0 a0 hE hn
  obtain ⟨c, s0, h1, D⟩ := h n args m0 a0 ⟨hE, fun _ _ _ h => h⟩ hn
  exact ⟨c, s0, h1, carry_loose.done (fun _ _ h2 => h2) D⟩

theorem Meets.settle {f : FnId} (h : Meets (C.steady Z) W M f) : Meets (C.settled Z) W M f :=
  h.strict fun _ _ _ _ _ hE k => hE.2.later (carry_loose.goes k)

theorem Meets.steady_relax {L : C.State → C.State → Prop} {f : FnId} (h : Meets ((C.strict L).steady Z) W M f) :
    Meets (C.steady Z) W M f := by
  intro n args m0 a0 hE hn
  obtain ⟨c, s0, h1, D⟩ := h n args m0 a0 ⟨hE.1, calm_strict.mpr hE.2⟩ hn
  exact ⟨c, s0, h1, carry_outer.done (fun _ _ h2 => h2.1) D⟩

theorem Meets.steady_strict {L : C.State → C.State → Prop} {f : FnId} (h : Meets (C.steady Z) W M f)
    (hl : ∀ args m0 a0 tr b, C.enter f args m0 a0 → Goes C a0 tr b → L a0 b) : Meets ((C.strict L).steady Z) W M f := by
  intro n args m0 a0 hE hn
  obtain ⟨c, s0, h1, D⟩ := h n args m0 a0 ⟨hE.1, calm_strict.mp hE.2⟩ hn
  exact ⟨c, s0, h1, carry_inner.done (fun _ h2 h3 => ⟨h3, hl _ _ _ _ _ hE.1 (carry_loose.goes h2)⟩) D⟩

theorem Meets.steady_mute {L : C.State → C.State → Prop} {f : FnId} (h : Meets (C.steady Z) W M f) (hm : mute M f = true) :
    Meets ((C.strict L).steady Z) W M f := by
  intro n args m0 a0 hE hn
  obtain ⟨c, s0, h1, D⟩ := h n args m0 a0 ⟨hE.1, calm_strict.mp hE.2⟩ hn
  exact ⟨c, s0, h1, carry_inner.done (fun h2 _ _ => absurd h2 (mute_start hm h1)) D⟩

theorem settled_goal {calls : FnId → List FnId} {f : FnId}
    (h : ∀ args m0 a0, C.enter f args m0 a0 → ∃ R, FnSim C W M calls f args m0 a0 R) : FnGoal (C.settled Z) W M calls f := by
  refine fn_goal fun args m0 a0 hE => ?_
  obtain ⟨R, S⟩ := h args m0 a0 hE.1
  obtain ⟨c, s0, h1, h2⟩ := S.start
  have k : Carry C (C.settled Z) id := carry_settled
  refine ⟨fun s a => R s a ∧ Calm C Z a, ⟨c, s0, h1, h2, hE.2⟩, ?_⟩
  rintro s a ⟨hR, hZ⟩
  cases S.turn s a hR with
  | wrong w b h1 h2 => exact .wrong w b h1 (k.goes h2)
  | go s' b h1 h2 h3 => exact .go s' b h1 (k.moves h2) ⟨h3, hZ.later h2.goes⟩
  | ret v m b h1 h2 h3 => exact .ret v m b h1 (k.goes h2) ⟨h3, hZ.later h2⟩
  | trap q st m b h1 h2 h3 h4 => exact .trap q st m b h1 (k.goes h2) h3 h4
  | tight b h1 h2 h3 => exact .tight b h1 (k.goes h2) h3
  | halt o as m b h1 h2 h3 => exact .halt o as m b h1 (k.goes h2) h3
  | full t g as d fr b h1 h2 hf h3 h4 h5 => exact .full t g as d fr b h1 h2 hf h3 (k.goes h4) h5
  | call t g as d fr b h1 h2 hf hg h3 S =>
    exact .call t g as d fr b h1 h2 hf hg (k.moves h3)
      ⟨⟨S.enter, hZ.later h3.goes⟩, S.less, S.size, fun c s0 tr v m' b' e1 e2 e3 => ⟨S.back c s0 tr v m' b' e1 e2 e3.1, e3.2⟩⟩

theorem close_steady {calls : FnId → List FnId} {fs given : List FnId} (runtime : ∀ f ∈ given, Meets (C.steady Z) W M f)
    (each : ∀ f ∈ fs, Meets C W M f ∨ ∀ args m0 a0, C.enter f args m0 a0 → ∃ R, FnSim C W M calls f args m0 a0 R)
    (closed : ∀ f ∈ fs, ∀ g ∈ calls f, g ∈ fs ∨ g ∈ given) : ∀ f ∈ fs, Meets (C.steady Z) W M f := by
  have h := close_given (C := C.settled Z) (W := W) (M := M) (fun f hf => (runtime f hf).settle)
    (fun f hf => (each f hf).elim (fun h => .of_meets h.steady.settle) settled_goal) closed
  exact fun f hf => (h f hf).relax

end Steady

section Heard

variable {C : Contract} {W : World} {M : Module} {H : Type}
  {Q : Ir.Ask → List Val → C.State → Prop} {K : H → C.State → Option (Event × C.State × H)}

theorem heard_sim (hq : ∀ a e b, ¬ C.talk a e b) {calls : FnId → List FnId} {f : FnId} {args : List Val} {m0 : Mem} {a0 : C.State × H}
    {R : Ir.State → C.State → Prop} (S : FnSim C W M calls f args m0 a0.1 R) :
    ∃ R, FnSim (C.heard H Q K) W M calls f args m0 a0 R :=
  ⟨fun s p => R s p.1, S.start, fun s a hR => (S.turn s a.1 hR).heard hq fun x hx => hx.heard hq a0.2⟩

end Heard

end Leaf
