import Ir.Report
import Ir.Less
set_option autoImplicit false

namespace Ir.Code

def _root_.Ir.Out.Calm (o : Out) : Prop := o = .noChoice ∨ (∃ m, o = .fin (.trap .stackOverflow none m)) ∨ ∃ s, o = .next s

inductive Must (W : World) (M : Module) (Q : State → Prop) : State → Prop
  | here {s : State} : Q s → Must W M Q s
  | more {s : State} : (∃ c s', step W.toFixed M c s = .next s') → (∀ c, (step W.toFixed M c s).Calm) →
      (∀ c s', step W.toFixed M c s = .next s' → Must W M Q s') → Must W M Q s

section
variable {W : World} {M : Module} {Q R : State → Prop} {s : State}

theorem Must.then (h : Must W M Q s) (k : ∀ s, Q s → Must W M R s) : Must W M R s := by
  induction h with
  | here h => exact k _ h
  | more a b _ ih => exact .more a b ih

theorem Must.mono (h : Must W M Q s) (k : ∀ s, Q s → R s) : Must W M R s := h.then fun s hs => .here (k s hs)

theorem Must.one {s' : State} (h : ∀ c, step W.toFixed M c s = .next s') (k : Must W M Q s') : Must W M Q s :=
  .more ⟨⟨false, [], fun _ => 0⟩, s', h _⟩ (fun c => .inr (.inr ⟨s', h c⟩)) fun c s'' e => by
    rw [h c] at e; cases e; exact k

def Done (W : World) (M : Module) (post : Option Val → Mem → Prop) (s : State) : Prop :=
  ∃ v n, (∀ c, step W.toFixed M c s = .fin (.ret v n)) ∧ post v n

variable {post : Option Val → Mem → Prop}

theorem Must.run (h : Must W M (Done W M post) s) : ∃ v n, Ends W M s [] (.ret v n) ∧ post v n := by
  induction h with
  | @here s h =>
    obtain ⟨v, n, h, k⟩ := h
    exact ⟨v, n, ⟨s, ⟨false, [], fun _ => 0⟩, .here s, h _⟩, k⟩
  | more a _ _ ih =>
    obtain ⟨c, s', e⟩ := a
    obtain ⟨v, n, ⟨s'', c', r, f⟩, k⟩ := ih c s' e
    exact ⟨v, n, ⟨s'', c', .more (.silent e) r, f⟩, k⟩

theorem Must.first (h : Must W M (Done W M post) s) {tr : List Event} {s' : State} (st : Step W M s tr s') :
    tr = [] ∧ Must W M (Done W M post) s' := by
  cases h with
  | here h =>
    obtain ⟨v, n, h, _⟩ := h
    cases st with
    | silent e => rw [h] at e; cases e
    | outside e _ => rw [h] at e; cases e
  | more _ b k =>
    cases st with
    | silent e => exact ⟨rfl, k _ _ e⟩
    | @outside c _ _ _ _ _ _ _ e _ => rcases b c with h | ⟨m, h⟩ | ⟨s, h⟩ <;> rw [h] at e <;> cases e

theorem Must.runs (h : Must W M (Done W M post) s) {tr : List Event} {s' : State} (r : Runs W M s tr s') :
    tr = [] ∧ Must W M (Done W M post) s' := by
  induction r with
  | here => exact ⟨rfl, h⟩
  | more st _ ih =>
    obtain ⟨rfl, h'⟩ := h.first st
    obtain ⟨rfl, h''⟩ := ih h'
    exact ⟨rfl, h''⟩

theorem quiet_step {s' : State} {tr : List Event} (h : Step W M s tr s') (e : tr = []) : ∃ c, step W.toFixed M c s = .next s' := by
  cases h with
  | silent h => exact ⟨_, h⟩
  | outside => cases e

theorem Must.finite (h : Must W M (Done W M post) s) : ¬ Forever W M s := by
  induction h with
  | here h =>
    rintro ⟨f, rfl, k⟩
    obtain ⟨v, n, h, _⟩ := h
    obtain ⟨c, e⟩ := quiet_step (k 0) rfl
    rw [h] at e; cases e
  | more _ _ _ ih =>
    rintro ⟨f, rfl, k⟩
    obtain ⟨c, e⟩ := quiet_step (k 0) rfl
    exact ih _ _ e ⟨fun i => f (i + 1), rfl, fun i => k (i + 1)⟩

theorem Must.last (h : Must W M (Done W M post) s) {c : Choice} :
    (step W.toFixed M c s).Calm ∨ ∃ v n, step W.toFixed M c s = .fin (.ret v n) ∧ post v n := by
  cases h with
  | here h => obtain ⟨v, n, h, k⟩ := h; exact .inr ⟨v, n, h c, k⟩
  | more _ b _ => exact .inl (b c)

end

theorem _root_.Ir.Gives.of_must {W : World} {M : Module} {f : FnId} {as : List Val} {m : Mem} {post : Option Val → Mem → Prop}
    (h1 : ∃ c t, start M c f as m = some t)
    (h2 : ∀ c t, start M c f as m = some t → Must W M (Done W M post) t) : Gives W M f as m post where
  some_run := by
    obtain ⟨c, t, h⟩ := h1
    obtain ⟨v, n, e, k⟩ := (h2 c t h).run
    exact ⟨c, t, v, n, h, e, k⟩
  finite c t h := (h2 c t h).finite
  silent := by
    rintro c t tr o bs n h ⟨s', c', k, r, e, _⟩
    rcases ((h2 c t h).runs r).2.last (c := c') with (h | ⟨m, h⟩ | ⟨s, h⟩) | ⟨v, n, h, _⟩ <;> rw [h] at e <;> cases e
  all_runs := by
    rintro c t e h ⟨s', c', r, e'⟩
    rcases ((h2 c t h).runs r).2.last (c := c') with (h | ⟨m, h⟩ | ⟨s, h⟩) | ⟨v, n, h, k⟩ <;> rw [h] at e' <;> cases e'
    · exact .inr ⟨m, rfl⟩
    · exact .inl ⟨v, n, rfl, k⟩

theorem _root_.Ir.Gives.mono {W : World} {M : Module} {f : FnId} {as : List Val} {m : Mem} {p q : Option Val → Mem → Prop}
    (h : Gives W M f as m p) (k : ∀ v n, p v n → q v n) : Gives W M f as m q where
  some_run := by obtain ⟨c, t, v, n, a, b, d⟩ := h.some_run; exact ⟨c, t, v, n, a, b, k v n d⟩
  finite := h.finite
  silent := h.silent
  all_runs c t e a b := by
    rcases h.all_runs c t e a b with ⟨v, n, a, b⟩ | h
    · exact .inl ⟨v, n, a, k v n b⟩
    · exact .inr h

def Back (W : World) (M : Module) (rest : List Frame) (d : Dest) (post : Option Val → Mem → Prop) (s : State) : Prop :=
  ∃ fr b o, s.frames = fr :: rest ∧ fr.dest = d ∧ M.block? fr.fn fr.blk = some b ∧ b.insts[fr.pos]? = none ∧
    b.term = .ret o ∧ post (o.map (opnd W.toFixed M.tab fr.env)) (s.mem.close fr.slots)

structure Spec (W : World) (M : Module) (f : FnId) (as : List Val) (m : Mem) (post : Option Val → Mem → Prop) :
    Prop where
  enters : ∃ c, ∀ d, ∃ fr n, enter M c f as d m = .go fr n
  good : ∀ c d, enter M c f as d m ≠ .bad
  runs : ∀ c d fr n rest, enter M c f as d m = .go fr n → Must W M (Back W M rest d post) ⟨fr :: rest, n⟩

theorem Back.done {W : World} {M : Module} {d : Dest} {post : Option Val → Mem → Prop} {s : State}
    (h : Back W M [] d post s) : Done W M post s := by
  obtain ⟨_, mem⟩ := s
  obtain ⟨fr, b, o, rfl, _, hb, hi, ht, hp⟩ := h
  refine ⟨_, _, fun c => ?_, hp⟩
  unfold step
  dsimp only
  rw [hb]
  dsimp only
  rw [hi, ht]
  rfl

theorem Spec.gives {W : World} {M : Module} {f : FnId} {as : List Val} {m : Mem} {post : Option Val → Mem → Prop}
    (h : Spec W M f as m post) : Gives W M f as m post := by
  refine .of_must ?_ ?_
  · obtain ⟨c, h⟩ := h.enters
    obtain ⟨fr, n, h⟩ := h .none
    exact ⟨c, ⟨[fr], n⟩, by unfold start; rw [h]⟩
  · intro c t ht
    unfold start at ht
    split at ht
    · rename_i fr n he
      cases ht
      exact (h.runs c .none fr n [] he).mono fun _ => Back.done
    · cases ht

theorem Spec.mono {W : World} {M : Module} {f : FnId} {as : List Val} {m : Mem} {p q : Option Val → Mem → Prop}
    (h : Spec W M f as m p) (k : ∀ v n, p v n → q v n) : Spec W M f as m q where
  enters := h.enters
  good := h.good
  runs c d fr n rest e := (h.runs c d fr n rest e).mono fun _ ⟨fr, b, o, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨fr, b, o, h1, h2, h3, h4, h5, k _ _ h6⟩

end Ir.Code
