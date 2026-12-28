import Ir.Sim
set_option autoImplicit false

namespace Ir.Opt.Word

def inWord (w a : Word) : Prop := ∃ i < 4, a = w + BitVec.ofNat 64 i

structure Off (w : Word) (n m : Mem) : Prop where
  bytes : ∀ a b, ¬ inWord w a → n.byte a = some b → m.byte a = some b
  live : ∀ r ∈ n.live, r ∈ m.live
  thread : n.thread = m.thread

theorem Off.of_less {w : Word} {n m : Mem} (h : n.Less m) : Off w n m := ⟨fun a b _ => h.1 a b, h.2.1, h.2.2⟩

theorem Off.before {w : Word} {a b c : Mem} (h : a.Less b) (k : Off w b c) : Off w a c :=
  ⟨fun x y no e => k.bytes x y no (h.1 x y e), fun r hr => k.live r (h.2.1 r hr), h.2.2.trans k.thread⟩

theorem Off.after {w : Word} {a b c : Mem} (h : Off w a b) (k : b.Less c) : Off w a c :=
  ⟨fun x y no e => k.1 x y (h.bytes x y no e), fun r hr => k.2.1 r (h.live r hr), h.thread.trans k.2.2⟩

def EndOff (w : Word) : End → End → Prop
  | .ret v n, .ret u m => v = u ∧ Off w n m
  | .trap k s n, .trap l t m => k = l ∧ s = t ∧ Off w n m
  | .wrong _, _ => True
  | _, _ => False

def tight : End → Prop
  | .trap .stackOverflow none _ => True
  | _ => False

structure FollowsOff (W : World) (w : Word) (I : Module) (s : State) (O : Module) (t : State) : Prop where
  ends : ∀ tr e, Ends W O t tr e → (∃ e', Ends W I s tr e' ∧ EndOff w e' e) ∨ WrongBy W I s tr ∨ tight e
  part : ∀ tr t', Runs W O t tr t' → (∃ s', Runs W I s tr s') ∨ WrongBy W I s tr
  asks : ∀ tr o as m, Asks W O t tr o as m → (∃ n, Asks W I s tr o as n ∧ Off w n m) ∨ WrongBy W I s tr
  loops : ∀ tr t', Runs W O t tr t' → Forever W O t' → (∃ s', Runs W I s tr s' ∧ Forever W I s') ∨ WrongBy W I s tr
  streams : ∀ es, Stream W O t es → Stream W I s es ∨ ∃ n, WrongBy W I s (first es n)

theorem EndOff.of_less {w : Word} {a b : End} (h : a.Less b) : EndOff w a b := by
  cases a <;> cases b <;> simp only [EndOff, End.Less] at h ⊢ <;> try contradiction
  · exact ⟨h.1, .of_less h.2⟩
  · exact ⟨h.1, h.2.1, .of_less h.2.2⟩

theorem EndOff.before {w : Word} {a b c : End} (h : a.Less b) (k : EndOff w b c) : EndOff w a c := by
  cases a <;> cases b <;> cases c <;> simp only [EndOff, End.Less] at h k ⊢ <;> try contradiction
  · exact ⟨h.1.trans k.1, k.2.before h.2⟩
  · exact ⟨h.1.trans k.1, h.2.1.trans k.2.1, k.2.2.before h.2.2⟩

theorem EndOff.after {w : Word} {a b c : End} (h : EndOff w a b) (k : b.Less c) : EndOff w a c := by
  cases a <;> cases b <;> cases c <;> simp only [EndOff, End.Less] at h k ⊢ <;> try contradiction
  · exact ⟨h.1.trans k.1, h.2.after k.2⟩
  · exact ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.after k.2.2⟩

theorem EndOff.of_wrong {w : Word} {e : End} {x : Wrong} (h : EndOff w e (.wrong x)) : ∃ y, e = .wrong y := by
  cases e with
  | wrong y => exact ⟨y, rfl⟩
  | ret v m => simp [EndOff] at h
  | trap => simp [EndOff] at h

theorem tight_less {a b : End} (h : a.Less b) (k : tight a) : tight b := by
  cases a with
  | trap k' s m =>
    cases b with
    | trap l t n => obtain ⟨rfl, rfl, _⟩ := h; revert k; unfold tight; split <;> simp_all
    | ret => cases h
    | wrong => cases h
  | ret => cases k
  | wrong => cases k

variable {W : World} {w : Word} {A B C I O : Module} {r s t : State}

theorem FollowsOff.wrong (h : FollowsOff W w A s B t) {tr : List Event} (k : WrongBy W B t tr) : WrongBy W A s tr := by
  obtain ⟨tr', x, hp, he⟩ := k
  rcases h.ends _ _ he with ⟨e', he', hl⟩ | ⟨tr'', y, hp', hy⟩ | hx
  · obtain ⟨y, rfl⟩ := EndOff.of_wrong hl
    exact ⟨tr', y, hp, he'⟩
  · exact ⟨tr'', y, hp'.trans hp, hy⟩
  · cases hx

theorem FollowsOff.of_follows (h : Follows W A s B t) : FollowsOff W w A s B t where
  ends tr e he := (h.ends tr e he).imp (fun ⟨x, a, b⟩ => ⟨x, a, .of_less b⟩) .inl
  part := h.part
  asks tr o as m ha := (h.asks tr o as m ha).imp_left fun ⟨n, a, b⟩ => ⟨n, a, .of_less b⟩
  loops := h.loops
  streams := h.streams

theorem FollowsOff.before (h : Follows W A r B s) (k : FollowsOff W w B s C t) : FollowsOff W w A r C t where
  ends tr e he := by
    rcases k.ends tr e he with ⟨e', he', hl⟩ | hw | hx
    · rcases h.ends tr e' he' with ⟨e'', he'', hl'⟩ | hw
      · exact .inl ⟨e'', he'', hl.before hl'⟩
      · exact .inr (.inl hw)
    · exact .inr (.inl (hw.pass h))
    · exact .inr (.inr hx)
  part tr t' ht := by
    rcases k.part tr t' ht with ⟨s', hs⟩ | hw
    · exact h.part tr s' hs
    · exact .inr (hw.pass h)
  asks tr o as m ha := by
    rcases k.asks tr o as m ha with ⟨n, hn, hl⟩ | hw
    · exact (h.asks tr o as n hn).imp_left fun ⟨n', a, b⟩ => ⟨n', a, hl.before b⟩
    · exact .inr (hw.pass h)
  loops tr t' ht hf := by
    rcases k.loops tr t' ht hf with ⟨s', hs, hf'⟩ | hw
    · exact h.loops tr s' hs hf'
    · exact .inr (hw.pass h)
  streams es hs := by
    rcases k.streams es hs with hs' | ⟨n, hw⟩
    · exact h.streams es hs'
    · exact .inr ⟨n, hw.pass h⟩

theorem FollowsOff.after (h : FollowsOff W w A r B s) (k : Follows W B s C t) : FollowsOff W w A r C t where
  ends tr e he := by
    rcases k.ends tr e he with ⟨e', he', hl⟩ | hw
    · rcases h.ends tr e' he' with ⟨e'', he'', hl'⟩ | hw | hx
      · exact .inl ⟨e'', he'', hl'.after hl⟩
      · exact .inr (.inl hw)
      · exact .inr (.inr (tight_less hl hx))
    · exact .inr (.inl (h.wrong hw))
  part tr t' ht := by
    rcases k.part tr t' ht with ⟨s', hs⟩ | hw
    · exact h.part tr s' hs
    · exact .inr (h.wrong hw)
  asks tr o as m ha := by
    rcases k.asks tr o as m ha with ⟨n, hn, hl⟩ | hw
    · exact (h.asks tr o as n hn).imp_left fun ⟨n', a, b⟩ => ⟨n', a, b.after hl⟩
    · exact .inr (h.wrong hw)
  loops tr t' ht hf := by
    rcases k.loops tr t' ht hf with ⟨s', hs, hf'⟩ | hw
    · exact h.loops tr s' hs hf'
    · exact .inr (h.wrong hw)
  streams es hs := by
    rcases k.streams es hs with hs' | ⟨n, hw⟩
    · exact h.streams es hs'
    · exact .inr ⟨n, h.wrong hw⟩

structure Sim (W : World) (w : Word) (I O : Module) (R : Nat → State → State → Prop) : Prop where
  next : ∀ {n s t c t'}, R n s t → step W.toFixed O c t = .next t' →
    (∃ s' j, Plus W I s s' ∧ R j s' t') ∨ (∃ j < n, R j s t') ∨ WrongBy W I s []
  ask : ∀ {n s t c o as k}, R n s t → step W.toFixed O c t = .ask o as k →
    (∃ s1 c' k', Runs W I s [] s1 ∧ step W.toFixed I c' s1 = .ask o as k' ∧ Off w s1.mem t.mem ∧
      ∀ r seen m', W.outside o as t.mem r seen m' →
        ∃ n' j, W.outside o as s1.mem r seen n' ∧ R j (k' r n') (k r m')) ∨ WrongBy W I s []
  fin : ∀ {n s t c e}, R n s t → step W.toFixed O c t = .fin e →
    (∃ e', Ends W I s [] e' ∧ EndOff w e' e) ∨ WrongBy W I s [] ∨ tight e

variable {R : Nat → State → State → Prop}

theorem Sim.step (S : Sim W w I O R) {n : Nat} {s t t' : State} {tr : List Event} (h : R n s t) (k : Step W O t tr t') :
    (∃ s' j, Runs W I s tr s' ∧ R j s' t') ∨ WrongBy W I s tr := by
  cases k with
  | silent e =>
    rcases S.next h e with ⟨s', j, hp, hr⟩ | ⟨j, _, hr⟩ | hw
    · exact .inl ⟨s', j, hp.runs, hr⟩
    · exact .inl ⟨s, j, .here s, hr⟩
    · exact .inr hw
  | outside e x =>
    rename_i c o as k r seen m'
    rcases S.ask h e with ⟨s1, c', k', h1, h2, _, h4⟩ | hw
    · obtain ⟨n', j, x', hr⟩ := h4 r seen m' x
      exact .inl ⟨k' r n', j, h1.silent (Runs.one (Step.outside h2 x')), hr⟩
    · have := hw.ext (b := [⟨o, as, r, seen⟩])
      exact .inr (by simpa using this)

theorem Sim.runs (S : Sim W w I O R) {n : Nat} {s t t' : State} {tr : List Event} (h : R n s t) (k : Runs W O t tr t') :
    (∃ s' j, Runs W I s tr s' ∧ R j s' t') ∨ WrongBy W I s tr := by
  induction k generalizing s n with
  | here => exact .inl ⟨s, n, .here s, h⟩
  | more a _ ih =>
    rcases S.step h a with ⟨s', _, h1, h2⟩ | hw
    · rcases ih h2 with ⟨s'', j, h3, h4⟩ | hw
      · exact .inl ⟨s'', j, h1.append h3, h4⟩
      · exact .inr (hw.pre h1)
    · exact .inr hw.ext

theorem Sim.forever (S : Sim W w I O R) {n : Nat} {s t : State} (h : R n s t) (k : Forever W O t) :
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

theorem Sim.stream (S : Sim W w I O R) {i : Nat} {s t : State} (h : R i s t) {es : Nat → Event} (k : Stream W O t es) :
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

theorem Sim.follows (S : Sim W w I O R) {n : Nat} {s t : State} (h : R n s t) : FollowsOff W w I s O t where
  ends tr e he := by
    obtain ⟨t', c, h1, h2⟩ := he
    rcases S.runs h h1 with ⟨s', _, h3, h4⟩ | hw
    · rcases S.fin h4 h2 with ⟨e', h5, h6⟩ | hw | hx
      · exact .inl ⟨e', by simpa using h5.pre h3, h6⟩
      · exact .inr (.inl (by simpa using hw.pre h3))
      · exact .inr (.inr hx)
    · exact .inr (.inl hw)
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

end Ir.Opt.Word
