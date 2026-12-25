import Ir.Run
set_option autoImplicit false

namespace Ir

variable {W : World} {I O M : Module}

theorem Runs.one {s s' : State} {tr : List Event} (h : Step W M s tr s') : Runs W M s tr s' := by
  have := Runs.more h (.here s')
  simpa using this

theorem Runs.append {s s' s'' : State} {a b : List Event} (h : Runs W M s a s') (k : Runs W M s' b s'') :
    Runs W M s (a ++ b) s'' := by
  induction h with
  | here => simpa using k
  | more x _ ih => rw [List.append_assoc]; exact .more x (ih k)

theorem Runs.silent {s s' s'' : State} {b : List Event} (h : Runs W M s [] s') (k : Runs W M s' b s'') :
    Runs W M s b s'' := by simpa using h.append k

theorem Ends.pre {s s' : State} {a b : List Event} {e : End} (h : Runs W M s a s') (k : Ends W M s' b e) :
    Ends W M s (a ++ b) e := by
  obtain ⟨x, c, hx, hc⟩ := k
  exact ⟨x, c, h.append hx, hc⟩

theorem Asks.pre {s s' : State} {a b : List Event} {o : Ask} {as : List Val} {m : Mem} (h : Runs W M s a s')
    (k : Asks W M s' b o as m) : Asks W M s (a ++ b) o as m := by
  obtain ⟨x, c, q, hx, hc, hm⟩ := k
  exact ⟨x, c, q, h.append hx, hc, hm⟩

theorem WrongBy.pre {s s' : State} {a b : List Event} (h : Runs W M s a s') (k : WrongBy W M s' b) :
    WrongBy W M s (a ++ b) := by
  obtain ⟨p, w, hp, he⟩ := k
  exact ⟨a ++ p, w, by simpa using hp, he.pre h⟩

theorem WrongBy.ext {s : State} {a b : List Event} (k : WrongBy W M s a) : WrongBy W M s (a ++ b) := by
  obtain ⟨p, w, hp, he⟩ := k
  exact ⟨p, w, hp.trans (List.prefix_append _ _), he⟩

def Plus (W : World) (M : Module) (s s' : State) : Prop := ∃ x, Step W M s [] x ∧ Runs W M x [] s'

theorem Plus.runs {s s' : State} (h : Plus W M s s') : Runs W M s [] s' := by
  obtain ⟨x, a, b⟩ := h
  simpa using Runs.more a b

structure Sim (W : World) (I O : Module) (R : Nat → State → State → Prop) : Prop where
  next : ∀ {n s t c t'}, R n s t → step W.toFixed O c t = .next t' →
    (∃ s' j, Plus W I s s' ∧ R j s' t') ∨ (∃ j < n, R j s t') ∨ WrongBy W I s []
  ask : ∀ {n s t c o as k}, R n s t → step W.toFixed O c t = .ask o as k →
    (∃ s1 c' k', Runs W I s [] s1 ∧ step W.toFixed I c' s1 = .ask o as k' ∧ s1.mem.Less t.mem ∧
      ∀ r seen m', W.outside o as t.mem r seen m' →
        ∃ n' j, W.outside o as s1.mem r seen n' ∧ R j (k' r n') (k r m')) ∨ WrongBy W I s []
  fin : ∀ {n s t c e}, R n s t → step W.toFixed O c t = .fin e →
    (∃ e', Ends W I s [] e' ∧ e'.Less e) ∨ WrongBy W I s []

variable {R : Nat → State → State → Prop}

theorem Sim.step (S : Sim W I O R) {n : Nat} {s t t' : State} {tr : List Event} (h : R n s t) (k : Step W O t tr t') :
    (∃ s' j, Runs W I s tr s' ∧ R j s' t') ∨ WrongBy W I s tr := by
  cases k with
  | silent e =>
    rcases S.next h e with ⟨s', j, hp, hr⟩ | ⟨j, _, hr⟩ | hw
    · exact .inl ⟨s', j, hp.runs, hr⟩
    · exact .inl ⟨s, j, .here s, hr⟩
    · exact .inr hw
  | outside e w =>
    rename_i c o as k r seen m'
    rcases S.ask h e with ⟨s1, c', k', h1, h2, _, h4⟩ | hw
    · obtain ⟨n', j, w', hr⟩ := h4 r seen m' w
      exact .inl ⟨k' r n', j, h1.silent (Runs.one (Step.outside h2 w')), hr⟩
    · have := hw.ext (b := [⟨o, as, r, seen⟩])
      exact .inr (by simpa using this)

theorem Sim.runs (S : Sim W I O R) {n : Nat} {s t t' : State} {tr : List Event} (h : R n s t) (k : Runs W O t tr t') :
    (∃ s' j, Runs W I s tr s' ∧ R j s' t') ∨ WrongBy W I s tr := by
  induction k generalizing s n with
  | here => exact .inl ⟨s, n, .here s, h⟩
  | more a _ ih =>
    rcases S.step h a with ⟨s', _, h1, h2⟩ | hw
    · rcases ih h2 with ⟨s'', j, h3, h4⟩ | hw
      · exact .inl ⟨s'', j, h1.append h3, h4⟩
      · exact .inr (hw.pre h1)
    · exact .inr hw.ext

theorem forever_of {P : State → Prop} (h : ∀ s, P s → ∃ s', Plus W M s s' ∧ P s') {s : State} (hs : P s) :
    Forever W M s := by
  let Q : State → Prop := fun x => ∃ y, Runs W M x [] y ∧ P y
  have hq : ∀ x, Q x → ∃ x', Step W M x [] x' ∧ Q x' := by
    rintro x ⟨y, hr, hp⟩
    generalize he : ([] : List Event) = e at hr
    cases hr with
    | here =>
      obtain ⟨z, ⟨x', a, b⟩, pz⟩ := h _ hp
      exact ⟨x', a, z, b, pz⟩
    | more a b =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
      exact ⟨_, a, y, b, hp⟩
  let g : Nat → { x // Q x } := fun n => Nat.rec ⟨s, s, .here s, hs⟩
    (fun _ x => ⟨(hq x.1 x.2).choose, (hq x.1 x.2).choose_spec.2⟩) n
  exact ⟨fun n => (g n).1, rfl, fun n => (hq (g n).1 (g n).2).choose_spec.1⟩

theorem Sim.forever (S : Sim W I O R) {n : Nat} {s t : State} (h : R n s t) (k : Forever W O t) :
    Forever W I s ∨ WrongBy W I s [] := by
  by_cases hw : WrongBy W I s []
  · exact .inr hw
  refine .inl (forever_of (P := fun s => (∃ n t, R n s t ∧ Forever W O t) ∧ ¬ WrongBy W I s []) ?_ ⟨⟨n, t, h, k⟩, hw⟩)
  rintro s ⟨⟨n, t, h, k⟩, hw⟩
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    obtain ⟨f, h0, hf⟩ := k
    have h1 := hf 0
    rw [h0] at h1
    have k' : Forever W O (f 1) := ⟨fun i => f (i + 1), rfl, fun i => hf (i + 1)⟩
    generalize f 1 = t' at h1 k'
    cases h1 with
    | silent e =>
      rcases S.next h e with ⟨s', j, hp, hr⟩ | ⟨j, hl, hr⟩ | hw'
      · exact ⟨s', hp, ⟨j, t', hr, k'⟩, fun x => hw (by simpa using x.pre hp.runs)⟩
      · exact ih j hl t' hr k'
      · exact absurd hw' hw

theorem first_succ (es : Nat → Event) (n : Nat) : first es (n + 1) = first es n ++ [es n] := by
  simp [first, List.range_succ]

theorem Sim.stream (S : Sim W I O R) {i : Nat} {s t : State} (h : R i s t) {es : Nat → Event} (k : Stream W O t es) :
    Stream W I s es ∨ ∃ n, WrongBy W I s (first es n) := by
  by_cases hw : ∃ n, WrongBy W I s (first es n)
  · exact .inr hw
  obtain ⟨f, h0, hf⟩ := k
  let P : Nat → State → Prop := fun n x => Runs W I s (first es n) x ∧ ∃ j, R j x (f n)
  have hs : ∀ n x, P n x → ∃ y, Runs W I x [es n] y ∧ P (n + 1) y := by
    rintro n x ⟨hr, _, hx⟩
    rcases S.runs hx (hf n) with ⟨y, j, hy, hR⟩ | hb
    · exact ⟨y, hy, by rw [first_succ]; exact hr.append hy, j, hR⟩
    · exact absurd ⟨n + 1, by rw [first_succ]; exact hb.pre hr⟩ hw
  let g : (n : Nat) → { x // P n x } := fun n => Nat.rec ⟨s, .here s, i, h0 ▸ h⟩
    (fun n x => ⟨(hs n x.1 x.2).choose, (hs n x.1 x.2).choose_spec.2⟩) n
  exact .inl ⟨fun n => (g n).1, rfl, fun n => (hs n (g n).1 (g n).2).choose_spec.1⟩

theorem Sim.follows (S : Sim W I O R) {n : Nat} {s t : State} (h : R n s t) : Follows W I s O t where
  ends tr e he := by
    obtain ⟨t', c, h1, h2⟩ := he
    rcases S.runs h h1 with ⟨s', _, h3, h4⟩ | hw
    · rcases S.fin h4 h2 with ⟨e', h5, h6⟩ | hw
      · exact .inl ⟨e', by simpa using h5.pre h3, h6⟩
      · exact .inr (by simpa using hw.pre h3)
    · exact .inr hw
  part tr t' ht := (S.runs h ht).imp_left fun ⟨s', _, a, _⟩ => ⟨s', a⟩
  asks tr o as n ha := by
    obtain ⟨t', c, k, h1, h2, rfl⟩ := ha
    rcases S.runs h h1 with ⟨s', _, h3, h4⟩ | hw
    · rcases S.ask h4 h2 with ⟨s1, c', k', h5, h6, h7, _⟩ | hw
      · exact .inl ⟨s1.mem, ⟨s1, c', k', by simpa using h3.append h5, h6, rfl⟩, h7⟩
      · exact .inr (by simpa using hw.pre h3)
    · exact .inr hw
  loops tr t' ht hf := by
    rcases S.runs h ht with ⟨s', _, h3, h4⟩ | hw
    · rcases S.forever h4 hf with hi | hw
      · exact .inl ⟨s', h3, hi⟩
      · exact .inr (by simpa using hw.pre h3)
    · exact .inr hw
  streams _ hs := S.stream h hs

end Ir
