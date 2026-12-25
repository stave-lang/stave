import Ir.Typed
set_option autoImplicit false

namespace Ir

structure Event where
  op : Ask
  args : List Val
  answer : List UInt8
  seen : List UInt8

structure World extends Fixed where
  outside : Ask → List Val → Mem → List UInt8 → List UInt8 → Mem → Prop
  less : ∀ {o as m r seen m' n}, outside o as m r seen m' → n.Less m → ∃ n', outside o as n r seen n' ∧ n'.Less m'
  slots : ∀ {o as m r seen m'}, outside o as m r seen m' → ∀ x : Region, x.kind = .slot → (x ∈ m'.live ↔ x ∈ m.live)
  ok : ∀ {o as m r seen m'}, outside o as m r seen m' → m.Ok → m'.Ok

inductive Step (W : World) (M : Module) : State → List Event → State → Prop
  | silent {c s s'} : step W.toFixed M c s = .next s' → Step W M s [] s'
  | outside {c s o as k r seen m'} : step W.toFixed M c s = .ask o as k → W.outside o as s.mem r seen m' →
      Step W M s [⟨o, as, r, seen⟩] (k r m')

inductive Runs (W : World) (M : Module) : State → List Event → State → Prop
  | here (s) : Runs W M s [] s
  | more {s tr s' tr' s''} : Step W M s tr s' → Runs W M s' tr' s'' → Runs W M s (tr ++ tr') s''

def Ends (W : World) (M : Module) (s : State) (tr : List Event) (e : End) : Prop :=
  ∃ s' c, Runs W M s tr s' ∧ step W.toFixed M c s' = .fin e

def Asks (W : World) (M : Module) (s : State) (tr : List Event) (o : Ask) (as : List Val) (m : Mem) : Prop :=
  ∃ s' c k, Runs W M s tr s' ∧ step W.toFixed M c s' = .ask o as k ∧ s'.mem = m

def WrongBy (W : World) (M : Module) (s : State) (tr : List Event) : Prop :=
  ∃ tr' w, tr' <+: tr ∧ Ends W M s tr' (.wrong w)

def Forever (W : World) (M : Module) (s : State) : Prop :=
  ∃ f : Nat → State, f 0 = s ∧ ∀ i, Step W M (f i) [] (f (i + 1))

def Stream (W : World) (M : Module) (s : State) (es : Nat → Event) : Prop :=
  ∃ f : Nat → State, f 0 = s ∧ ∀ i, Runs W M (f i) [es i] (f (i + 1))

def End.Less : End → End → Prop
  | .ret v m, .ret v' m' => v = v' ∧ m.Less m'
  | .trap k s m, .trap k' s' m' => k = k' ∧ s = s' ∧ m.Less m'
  | .wrong _, _ => True
  | _, _ => False

def first (es : Nat → Event) (n : Nat) : List Event := (List.range n).map es

structure Follows (W : World) (I : Module) (s : State) (O : Module) (t : State) : Prop where
  ends : ∀ tr e, Ends W O t tr e → (∃ e', Ends W I s tr e' ∧ e'.Less e) ∨ WrongBy W I s tr
  part : ∀ tr t', Runs W O t tr t' → (∃ s', Runs W I s tr s') ∨ WrongBy W I s tr
  asks : ∀ tr o as m, Asks W O t tr o as m → (∃ n, Asks W I s tr o as n ∧ n.Less m) ∨ WrongBy W I s tr
  loops : ∀ tr t', Runs W O t tr t' → Forever W O t' →
    (∃ s', Runs W I s tr s' ∧ Forever W I s') ∨ WrongBy W I s tr
  streams : ∀ es, Stream W O t es → Stream W I s es ∨ ∃ n, WrongBy W I s (first es n)

def Mem.empty : Mem := ⟨∅, [], 0⟩

def Module.Starts (M : Module) (f : FnId) (as : List Val) : Prop := ∃ c t, start M c f as .empty = some t

theorem start_iff {M : Module} {c : Choice} {f : FnId} {as : List Val} {m : Mem} :
    (∃ t, start M c f as m = some t) ↔
      ∃ b, M.block? f 0 = some b ∧ b.params.length ≤ as.length ∧ (place (slotLays M.tab.types b) c.slots m.live).isSome := by
  unfold start enter
  cases M.block? f 0 with
  | none => simp
  | some b =>
    by_cases h : as.length < b.params.length
    · simp only [h, ite_true, reduceCtorEq, exists_false, false_iff]
      rintro ⟨_, e, hl, _⟩
      cases e
      omega
    · cases hp : place (slotLays M.tab.types b) c.slots m.live <;> simp [h, hp] <;> omega

theorem Module.Starts.or_room {M : Module} {f : FnId} {as : List Val} (h : M.Starts f as) (c : Choice) (m : Mem) :
    (∃ t, start M c f as m = some t) ∨
      ∃ b, M.block? f 0 = some b ∧ place (slotLays M.tab.types b) c.slots m.live = none := by
  obtain ⟨d, h⟩ := h
  obtain ⟨b, h1, h2, _⟩ := start_iff.mp h
  cases hp : place (slotLays M.tab.types b) c.slots m.live with
  | none => exact .inr ⟨b, h1, hp⟩
  | some rs => exact .inl (start_iff.mpr ⟨b, h1, h2, by rw [hp]; rfl⟩)

structure RefinesOn (P : FnId → Prop) (W : World) (I O : Module) : Prop where
  tab : I.tab = O.tab
  head : ∀ f h, P f → I.head? f = some h → O.head? f = some h
  starts : ∀ f as, P f → ArgsOk I f as → I.Starts f as → O.Starts f as
  run : ∀ f as m c t, P f → ArgsOk I f as → m.Ok → start O c f as m = some t →
    ∃ c' s, start I c' f as m = some s ∧ Follows W I s O t

def Refines (W : World) (I O : Module) : Prop := RefinesOn (fun _ => True) W I O

def Fine (W : World) (M : Module) : Prop :=
  ∀ f as m c t tr t', ArgsOk M f as → m.Ok → start M c f as m = some t → Runs W M t tr t' →
    t'.mem.Ok ∧ ∀ fr, t'.frames.head? = some fr → fr.Fine M

theorem Mem.Less.refl (m : Mem) : m.Less m := ⟨fun _ _ h => h, fun _ h => h, rfl⟩

theorem Mem.Less.trans {a b c : Mem} (h : a.Less b) (k : b.Less c) : a.Less c :=
  ⟨fun x y e => k.1 x y (h.1 x y e), fun r e => k.2.1 r (h.2.1 r e), h.2.2.trans k.2.2⟩

theorem End.Less.refl (e : End) : e.Less e := by cases e <;> simp [End.Less, Mem.Less.refl]

theorem End.Less.trans {a b c : End} (h : a.Less b) (k : b.Less c) : a.Less c := by
  cases a <;> cases b <;> cases c <;> simp only [End.Less] at h k ⊢ <;> try contradiction
  · exact ⟨h.1.trans k.1, h.2.trans k.2⟩
  · exact ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

theorem End.Less.of_wrong {e : End} {w : Wrong} (h : e.Less (.wrong w)) : ∃ w', e = .wrong w' := by
  cases e with
  | wrong w' => exact ⟨w', rfl⟩
  | ret v m => simp [End.Less] at h
  | trap => simp [End.Less] at h

theorem WrongBy.pass {W : World} {A B : Module} {s t : State} (h : Follows W A s B t) {tr : List Event}
    (k : WrongBy W B t tr) : WrongBy W A s tr := by
  obtain ⟨tr', w, hp, he⟩ := k
  rcases h.ends _ _ he with ⟨e', he', hl⟩ | ⟨tr'', w', hp', hw⟩
  · obtain ⟨w', rfl⟩ := End.Less.of_wrong hl
    exact ⟨tr', w', hp, he'⟩
  · exact ⟨tr'', w', hp'.trans hp, hw⟩

theorem Follows.refl (W : World) (M : Module) (s : State) : Follows W M s M s where
  ends _ e he := .inl ⟨e, he, .refl e⟩
  part _ t' h := .inl ⟨t', h⟩
  asks _ _ _ m h := .inl ⟨m, h, .refl m⟩
  loops _ t' h hf := .inl ⟨t', h, hf⟩
  streams _ h := .inl h

theorem Follows.trans {W : World} {A B C : Module} {r s t : State} (h : Follows W A r B s) (k : Follows W B s C t) :
    Follows W A r C t where
  ends tr e he := by
    rcases k.ends tr e he with ⟨e', he', hl⟩ | hw
    · rcases h.ends tr e' he' with ⟨e'', he'', hl'⟩ | hw
      · exact .inl ⟨e'', he'', hl'.trans hl⟩
      · exact .inr hw
    · exact .inr (hw.pass h)
  part tr t' ht := by
    rcases k.part tr t' ht with ⟨s', hs⟩ | hw
    · exact h.part tr s' hs
    · exact .inr (hw.pass h)
  asks tr o as m ha := by
    rcases k.asks tr o as m ha with ⟨n, hn, hl⟩ | hw
    · rcases h.asks tr o as n hn with ⟨n', hn', hl'⟩ | hw
      · exact .inl ⟨n', hn', hl'.trans hl⟩
      · exact .inr hw
    · exact .inr (hw.pass h)
  loops tr t' ht hf := by
    rcases k.loops tr t' ht hf with ⟨s', hs, hf'⟩ | hw
    · exact h.loops tr s' hs hf'
    · exact .inr (hw.pass h)
  streams es hs := by
    rcases k.streams es hs with hs' | ⟨n, hw⟩
    · exact h.streams es hs'
    · exact .inr ⟨n, hw.pass h⟩

theorem RefinesOn.mono {P Q : FnId → Prop} {W : World} {A B : Module} (h : RefinesOn P W A B) (k : ∀ f, Q f → P f) :
    RefinesOn Q W A B :=
  ⟨h.tab, fun f x q => h.head f x (k f q), fun f as q => h.starts f as (k f q), fun f as m c t q => h.run f as m c t (k f q)⟩

theorem RefinesOn.refl (P : FnId → Prop) (W : World) (M : Module) : RefinesOn P W M M :=
  ⟨rfl, fun _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ c t _ _ _ ht => ⟨c, t, ht, .refl W M t⟩⟩

theorem ArgsOk.pass {P : FnId → Prop} {W : World} {A B : Module} (h : RefinesOn P W A B) {f : FnId} (hp : P f)
    {as : List Val} (k : ArgsOk A f as) : ArgsOk B f as := by
  obtain ⟨x, hx, hl, ht⟩ := k
  exact ⟨x, h.head f x hp hx, hl, h.tab ▸ ht⟩

theorem RefinesOn.trans {P : FnId → Prop} {W : World} {A B C : Module} (h : RefinesOn P W A B)
    (k : RefinesOn P W B C) : RefinesOn P W A C where
  tab := h.tab.trans k.tab
  head f x hp hx := k.head f x hp (h.head f x hp hx)
  starts f as hp ha hs := k.starts f as hp (ha.pass h hp) (h.starts f as hp ha hs)
  run f as m c t hp ha hm ht := by
    obtain ⟨c', s, hs, hfol⟩ := k.run f as m c t hp (ha.pass h hp) hm ht
    obtain ⟨c'', r, hr, hfol'⟩ := h.run f as m c' s hp ha hm hs
    exact ⟨c'', r, hr, hfol'.trans hfol⟩

theorem Refines.refl (W : World) (M : Module) : Refines W M M := RefinesOn.refl _ W M

theorem Refines.trans {W : World} {A B C : Module} (h : Refines W A B) (k : Refines W B C) : Refines W A C :=
  RefinesOn.trans h k

end Ir
