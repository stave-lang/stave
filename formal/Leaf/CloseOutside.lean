import Leaf.Close

set_option autoImplicit false

namespace Leaf

open Ir (World Module Mem Val FnId Event)

def Contract.heard (C : Contract) (H : Type) (Q : Ir.Ask → List Val → C.State → Prop)
    (K : H → C.State → Option (Event × C.State × H)) : Contract where
  State := C.State × H
  next a b := C.next a.1 b.1 ∧ b.2 = a.2
  talk a e b := K a.2 a.1 = some (e, b.1, b.2)
  room a := C.room a.1
  size := C.size
  own := C.own
  enter f as m a := C.enter f as m a.1
  leave f as m a v m' b := C.leave f as m a.1 v m' b.1
  trap k st m a := C.trap k st m a.1
  fault a := C.fault a.1
  halt o as m a := C.halt o as m a.1 ∨ (K a.2 a.1 = none ∧ (∀ b, ¬ C.next a.1 b) ∧ Q o as a.1)

section Heard

variable {C : Contract} {W : World} {M : Module} {H : Type}
  {Q : Ir.Ask → List Val → C.State → Prop} {K : H → C.State → Option (Event × C.State × H)}

theorem Goes.heard (hq : ∀ a e b, ¬ C.talk a e b) (h : H) {a b : C.State} {tr : List Event} (k : Goes C a tr b) :
    Goes (C.heard H Q K) (a, h) tr (b, h) := by
  induction k with
  | here => exact .here (C := C.heard H Q K) _
  | more h1 _ ih => exact .more (C := C.heard H Q K) (b := (_, h)) ⟨h1, rfl⟩ ih
  | talk h1 _ _ => exact absurd h1 (hq _ _ _)

theorem Moves.heard (hq : ∀ a e b, ¬ C.talk a e b) (h : H) {a b : C.State} {tr : List Event} (k : Moves C a tr b) :
    Moves (C.heard H Q K) (a, h) tr (b, h) := by
  rcases k with ⟨x, h1, h2⟩ | ⟨x, e, t, h1, _, _⟩
  · exact .inl ⟨(x, h), ⟨h1, rfl⟩, h2.heard hq h⟩
  · exact absurd h1 (hq _ _ _)

theorem Contract.Sole.heard (hs : C.Sole) (hk : ∀ {h a r}, K h a = some r → ∀ b, ¬ C.next a b) : (C.heard H Q K).Sole where
  next h k := Prod.ext (hs.next h.1 k.1) (h.2.trans k.2.symm)
  talk h k := by
    have e := Option.some.inj (Eq.trans (Eq.symm h) k)
    exact ⟨congrArg (·.1) e, congrArg (·.2) e⟩
  apart h k := hk k _ h.1

theorem Turn.heard (hq : ∀ a e b, ¬ C.talk a e b) {calls : FnId → List FnId} {f : FnId} {args : List Val} {m0 : Mem}
    {a0 a : C.State} {s : Ir.State} {R : Ir.State → C.State → Prop} {h0 h : H} (hr : ∀ x, Reach C a0 x → Goes (C.heard H Q K) (a0, h0) [] (x, h0))
    (T : Turn C W M calls f args m0 a0 R s a) :
    Turn (C.heard H Q K) W M calls f args m0 (a0, h0) (fun s p => R s p.1) s (a, h) := by
  cases T with
  | wrong w b h1 h2 => exact .wrong w (b, h) h1 (h2.heard hq h)
  | go s' b h1 h2 h3 => exact .go s' (b, h) h1 (h2.heard hq h) h3
  | ret v m b h1 h2 h3 => exact .ret v m (b, h) h1 (h2.heard hq h) h3
  | trap k st m b h1 h2 h3 h4 => exact .trap k st m (b, h) h1 (h2.heard hq h) h3 h4
  | tight b h1 h2 h3 => exact .tight (b, h0) h1 (hr b h2) h3
  | halt o as m b h1 h2 h3 => exact .halt o as m (b, h) h1 (h2.heard hq h) (.inl h3)
  | full t g as d fr b h1 h2 hf h3 h4 h5 => exact .full t g as d fr (b, h) h1 h2 hf h3 (h4.heard hq h) h5
  | call t g as d fr b h1 h2 hf hg h3 k =>
    exact .call t g as d fr (b, h) h1 h2 hf hg (h3.heard hq h)
      ⟨k.enter, k.less, k.size, fun c s0 tr v m' b' e1 e2 e3 => k.back c s0 tr v m' b'.1 e1 e2 e3⟩

theorem heard_goal (hq : ∀ a e b, ¬ C.talk a e b) {calls : FnId → List FnId} {f : FnId}
    (h : ∀ args m0 a0, C.enter f args m0 a0 → ∃ R, FnSim C W M calls f args m0 a0 R) :
    FnGoal (C.heard H Q K) W M calls f := by
  refine fn_goal fun args m0 a0 hE => ?_
  obtain ⟨R, S⟩ := h args m0 a0.1 hE
  exact ⟨fun s p => R s p.1, S.start, fun s a hR => (S.turn s a.1 hR).heard hq fun x hx => hx.heard hq a0.2⟩

theorem heard_meets (hq : ∀ a e b, ¬ C.talk a e b) {f : FnId} (h : Meets C W M f) : Meets (C.heard H Q K) W M f := by
  intro n args m0 a0 hE hn
  obtain ⟨c, s0, h1, D⟩ := h n args m0 a0.1 hE hn
  refine ⟨c, s0, h1, ?_⟩
  cases D with
  | wrong w b h1 h2 => exact .wrong w (b, a0.2) h1 (h2.heard hq _)
  | ret v m b h1 h2 h3 => exact .ret v m (b, a0.2) h1 (h2.heard hq _) h3
  | trap k st m b h1 h2 h3 h4 => exact .trap k st m (b, a0.2) h1 (h2.heard hq _) h3 h4
  | deep b h1 h2 h3 => exact .deep (b, a0.2) h1 (h2.heard hq _) h3
  | tight b h1 h2 h3 => exact .tight (b, a0.2) h1 (h2.heard hq _) h3
  | halt o as m b h1 h2 h3 => exact .halt o as m (b, a0.2) h1 (h2.heard hq _) (.inl h3)
  | forever h1 =>
    obtain ⟨f, g, t, h2, h3, h4⟩ := h1
    exact .forever ⟨f, fun i => (g i, a0.2), t, h2, (congrArg (fun x => (x, a0.2)) h3 : (g 0, a0.2) = (a0.1, a0.2)), fun i => ⟨(h4 i).1, (h4 i).2.heard hq _⟩⟩

theorem close_heard (hq : ∀ a e b, ¬ C.talk a e b) {calls : FnId → List FnId} {fs given : List FnId}
    (runtime : ∀ f ∈ given, Meets (C.heard H Q K) W M f)
    (each : ∀ f ∈ fs, Meets C W M f ∨ ∀ args m0 a0, C.enter f args m0 a0 → ∃ R, FnSim C W M calls f args m0 a0 R)
    (closed : ∀ f ∈ fs, ∀ g ∈ calls f, g ∈ fs ∨ g ∈ given) : ∀ f ∈ fs, Meets (C.heard H Q K) W M f :=
  close_given runtime (fun f hf => (each f hf).elim (fun h => .of_meets (heard_meets hq h)) (heard_goal hq)) closed

end Heard

end Leaf
