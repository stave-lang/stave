import IrMem.Room
set_option autoImplicit false

namespace Ir.Opt.Slot

variable {W : World} {I O M : Module} {d : Nat}

def Bad (W : World) (M : Module) (d : Nat) (s : State) (tr : List Event) : Prop :=
  ∃ tr' s', tr' <+: tr ∧ Runs W M s tr' s' ∧ (d < s'.frames.length ∨ ∃ c w, step W.toFixed M c s' = .fin (.wrong w))

theorem Bad.pre {s s' : State} {a b : List Event} (h : Runs W M s a s') (k : Bad W M d s' b) : Bad W M d s (a ++ b) := by
  obtain ⟨p, x, hp, hr, e⟩ := k
  exact ⟨a ++ p, x, by simpa using hp, h.append hr, e⟩

theorem Bad.ext {s : State} {a b : List Event} (k : Bad W M d s a) : Bad W M d s (a ++ b) := by
  obtain ⟨p, x, hp, e⟩ := k
  exact ⟨p, x, hp.trans (List.prefix_append _ _), e⟩

theorem Bad.pre_nil {s s' : State} (h : Runs W M s [] s') (k : Bad W M d s' []) : Bad W M d s [] := by simpa using k.pre h

theorem Bad.wrong {s : State} {c : Choice} {w : Wrong} (h : step W.toFixed M c s = .fin (.wrong w)) : Bad W M d s [] :=
  ⟨[], s, List.prefix_refl _, .here s, .inr ⟨c, w, h⟩⟩

theorem Bad.deep {s : State} (h : d < s.frames.length) : Bad W M d s [] := ⟨[], s, List.prefix_refl _, .here s, .inl h⟩

structure SimIn (W : World) (I O : Module) (d : Nat) (As : List Region) (R : State → State → Prop) : Prop where
  next : ∀ {s t c t'}, R s t → step W.toFixed O c t = .next t' → (∃ s', Plus W I s s' ∧ R s' t') ∨ Bad W I d s []
  ask : ∀ {s t c o as k}, R s t → step W.toFixed O c t = .ask o as k →
    (∃ s1 c' k', Runs W I s [] s1 ∧ step W.toFixed I c' s1 = .ask o as k' ∧ Near As s1.mem t.mem ∧
      ∀ r seen m', W.outside o as t.mem r seen m' → ∃ n', W.outside o as s1.mem r seen n' ∧ R (k' r n') (k r m')) ∨ Bad W I d s []
  fin : ∀ {s t c e}, R s t → step W.toFixed O c t = .fin e → (∃ e', Ends W I s [] e' ∧ EndNear As e' e) ∨ Bad W I d s []

variable {As : List Region} {R : State → State → Prop}

theorem SimIn.step (S : SimIn W I O d As R) {s t t' : State} {tr : List Event} (h : R s t) (k : Step W O t tr t') :
    (∃ s', Runs W I s tr s' ∧ R s' t') ∨ Bad W I d s tr := by
  cases k with
  | silent e =>
    rcases S.next h e with ⟨s', hp, hr⟩ | hw
    · exact .inl ⟨s', hp.runs, hr⟩
    · exact .inr hw
  | outside e w =>
    rename_i c o as k r seen m'
    rcases S.ask h e with ⟨s1, c', k', h1, h2, _, h4⟩ | hw
    · obtain ⟨n', w', hr⟩ := h4 r seen m' w
      exact .inl ⟨k' r n', h1.silent (Runs.one (Step.outside h2 w')), hr⟩
    · have := hw.ext (b := [⟨o, as, r, seen⟩])
      exact .inr (by simpa using this)

theorem SimIn.runs (S : SimIn W I O d As R) {s t t' : State} {tr : List Event} (h : R s t) (k : Runs W O t tr t') :
    (∃ s', Runs W I s tr s' ∧ R s' t') ∨ Bad W I d s tr := by
  induction k generalizing s with
  | here => exact .inl ⟨s, .here s, h⟩
  | more a _ ih =>
    rcases S.step h a with ⟨s', h1, h2⟩ | hw
    · rcases ih h2 with ⟨s'', h3, h4⟩ | hw
      · exact .inl ⟨s'', h1.append h3, h4⟩
      · exact .inr (hw.pre h1)
    · exact .inr hw.ext

theorem SimIn.forever (S : SimIn W I O d As R) {s t : State} (h : R s t) (k : Forever W O t) : Forever W I s ∨ Bad W I d s [] := by
  by_cases hw : Bad W I d s []
  · exact .inr hw
  refine .inl (forever_of (P := fun s => (∃ t, R s t ∧ Forever W O t) ∧ ¬ Bad W I d s []) ?_ ⟨⟨t, h, k⟩, hw⟩)
  rintro s ⟨⟨t, h, k⟩, hw⟩
  obtain ⟨f, h0, hf⟩ := k
  have h1 := hf 0
  rw [h0] at h1
  have k' : Forever W O (f 1) := ⟨fun i => f (i + 1), rfl, fun i => hf (i + 1)⟩
  generalize f 1 = t' at h1 k'
  cases h1 with
  | silent e =>
    rcases S.next h e with ⟨s', hp, hr⟩ | hw'
    · exact ⟨s', hp, ⟨t', hr, k'⟩, fun x => hw (x.pre_nil hp.runs)⟩
    · exact absurd hw' hw

theorem SimIn.stream (S : SimIn W I O d As R) {s t : State} (h : R s t) {es : Nat → Event} (k : Stream W O t es) :
    Stream W I s es ∨ ∃ n, Bad W I d s (first es n) := by
  by_cases hw : ∃ n, Bad W I d s (first es n)
  · exact .inr hw
  obtain ⟨f, h0, hf⟩ := k
  let P : Nat → State → Prop := fun n x => Runs W I s (first es n) x ∧ R x (f n)
  have hs : ∀ n x, P n x → ∃ y, Runs W I x [es n] y ∧ P (n + 1) y := by
    rintro n x ⟨hr, hx⟩
    rcases S.runs hx (hf n) with ⟨y, hy, hR⟩ | hb
    · exact ⟨y, hy, by rw [first_succ]; exact hr.append hy, hR⟩
    · exact absurd ⟨n + 1, by rw [first_succ]; exact hb.pre hr⟩ hw
  let g : (n : Nat) → { x // P n x } := fun n => Nat.rec ⟨s, .here s, h0 ▸ h⟩
    (fun n x => ⟨(hs n x.1 x.2).choose, (hs n x.1 x.2).choose_spec.2⟩) n
  exact .inl ⟨fun n => (g n).1, rfl, fun n => (hs n (g n).1 (g n).2).choose_spec.1⟩

def Way (W : World) (I : Module) (s : State) (d : Nat) (tr : List Event) : Prop :=
  ∃ tr' s', tr' <+: tr ∧ Runs W I s tr' s' ∧ d < s'.frames.length

theorem Bad.split {s : State} {tr : List Event} (h : Bad W I d s tr) : WrongBy W I s tr ∨ Way W I s d tr := by
  obtain ⟨p, x, h1, h2, h3 | ⟨c, w, h3⟩⟩ := h
  · exact .inr ⟨p, x, h1, h2, h3⟩
  · exact .inl ⟨p, w, h1, x, c, h2, h3⟩

theorem SimIn.follows (S : SimIn W I O d As R) {s t : State} (h : R s t) : FollowsIn W As (Way W I s d) I s O t where
  ends tr e he := by
    obtain ⟨t', c, h1, h2⟩ := he
    rcases S.runs h h1 with ⟨s', h3, h4⟩ | hw
    · rcases S.fin h4 h2 with ⟨e', h5, h6⟩ | hw
      · exact .inl ⟨e', by simpa using h5.pre h3, h6⟩
      · exact .inr (Bad.split (by simpa using hw.pre h3))
    · exact .inr hw.split
  part tr t' ht := (S.runs h ht).imp (fun ⟨s', a, _⟩ => ⟨s', a⟩) Bad.split
  asks tr o as n ha := by
    obtain ⟨t', c, k, h1, h2, rfl⟩ := ha
    rcases S.runs h h1 with ⟨s', h3, h4⟩ | hw
    · rcases S.ask h4 h2 with ⟨s1, c', k', h5, h6, h7, _⟩ | hw
      · exact .inl ⟨s1.mem, ⟨s1, c', k', by simpa using h3.append h5, h6, rfl⟩, h7⟩
      · exact .inr (Bad.split (by simpa using hw.pre h3))
    · exact .inr hw.split
  loops tr t' ht hf := by
    rcases S.runs h ht with ⟨s', h3, h4⟩ | hw
    · rcases S.forever h4 hf with hi | hw
      · exact .inl ⟨s', h3, hi⟩
      · exact .inr (Bad.split (by simpa using hw.pre h3))
    · exact .inr hw.split
  streams _ hs := (S.stream h hs).imp_right fun ⟨n, w⟩ => ⟨n, w.split⟩

end Ir.Opt.Slot
