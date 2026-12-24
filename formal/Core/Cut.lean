import Core.Blocks

namespace Core.Cut

variable {σ α : Type}

inductive Body (σ : Type) where
  | done
  | step (f : σ → σ) (k : σ → Body σ)

inductive Runs : Body σ → σ → Body σ → σ → Prop
  | refl {b h} : Runs b h b h
  | step {f k h b h'} : Runs (k (f h)) (f h) b h' → Runs (.step f k) h b h'

inductive At (σ α : Type) where
  | out
  | test (a : α)
  | set (a : α)
  | work (b : Body σ)

structure Conf (σ α : Type) where
  heap : σ
  busy : Bool
  at_ : At σ α

inductive Move (body : α → σ → Body σ) : Conf σ α → Conf σ α → Prop
  | enter {h b a} : Move body ⟨h, b, .out⟩ ⟨h, b, .test a⟩
  | refuse {h a} : Move body ⟨h, true, .test a⟩ ⟨h, true, .out⟩
  | pass {h a} : Move body ⟨h, false, .test a⟩ ⟨h, false, .set a⟩
  | set {h b a} : Move body ⟨h, b, .set a⟩ ⟨h, true, .work (body a h)⟩
  | work {h b f k} : Move body ⟨h, b, .work (.step f k)⟩ ⟨f h, b, .work (k (f h))⟩
  | clear {h b} : Move body ⟨h, b, .work .done⟩ ⟨h, false, .out⟩
  | cut {h b p} : Move body ⟨h, b, p⟩ ⟨h, b, .out⟩

inductive Bare (body : α → σ → Body σ) : Conf σ α → Conf σ α → Prop
  | enter {h b a} : Bare body ⟨h, b, .out⟩ ⟨h, b, .work (body a h)⟩
  | work {h b f k} : Bare body ⟨h, b, .work (.step f k)⟩ ⟨f h, b, .work (k (f h))⟩
  | leave {h b} : Bare body ⟨h, b, .work .done⟩ ⟨h, b, .out⟩
  | cut {h b p} : Bare body ⟨h, b, p⟩ ⟨h, b, .out⟩

inductive Star (R : Conf σ α → Conf σ α → Prop) : Conf σ α → Conf σ α → Prop
  | refl {c} : Star R c c
  | step {c d e} : Star R c d → R d e → Star R c e

theorem Runs.snoc {b : Body σ} {h h' : σ} {f : σ → σ} {k : σ → Body σ} (r : Runs b h (.step f k) h') :
    Runs b h (k (f h')) (f h') := by
  generalize hb : Body.step f k = b' at r
  induction r with
  | refl => subst hb; exact .step .refl
  | step _ ih => exact .step (ih hb)

def KeepsWhole (Inv : σ → Prop) (body : α → σ → Body σ) : Prop :=
  ∀ a h h', Inv h → Runs (body a h) h .done h' → Inv h'

def KeepsAnywhere (Inv : σ → Prop) (body : α → σ → Body σ) : Prop :=
  ∀ a h b h', Inv h → Runs (body a h) h b h' → Inv h'

structure Sound (Inv : σ → Prop) (body : α → σ → Body σ) (c : Conf σ α) : Prop where
  whole : c.busy = false → Inv c.heap
  set : ∀ a, c.at_ = .set a → c.busy = false
  work : ∀ b, c.at_ = .work b → c.busy = true ∧ ∃ a h, Inv h ∧ Runs (body a h) h b c.heap

theorem Sound.move {Inv : σ → Prop} {body : α → σ → Body σ} (hk : KeepsWhole Inv body) {c d : Conf σ α} (h : Sound Inv body c)
    (hm : Move body c d) : Sound Inv body d := by
  cases hm with
  | enter => exact ⟨h.whole, nofun, nofun⟩
  | refuse => exact ⟨nofun, nofun, nofun⟩
  | pass => exact ⟨h.whole, fun _ _ => rfl, nofun⟩
  | @set x b a =>
    have hi := h.whole (h.set a rfl)
    exact ⟨nofun, nofun, fun b' e => ⟨rfl, a, x, hi, by cases e; exact .refl⟩⟩
  | work =>
    obtain ⟨hb, a, h₀, hi, hr⟩ := h.work _ rfl
    exact ⟨fun e => (by rw [show _ = true from hb] at e; cases e), nofun, fun b' e => ⟨hb, a, h₀, hi, by cases e; exact hr.snoc⟩⟩
  | clear =>
    obtain ⟨_, a, h₀, hi, hr⟩ := h.work _ rfl
    exact ⟨fun _ => hk a h₀ _ hi hr, nofun, nofun⟩
  | cut => exact ⟨h.whole, nofun, nofun⟩

theorem reached_sound {Inv : σ → Prop} {body : α → σ → Body σ} (hk : KeepsWhole Inv body) {h₀ : σ} (hi : Inv h₀) {c : Conf σ α}
    (hr : Star (Move body) ⟨h₀, false, .out⟩ c) : Sound Inv body c := by
  induction hr with
  | refl => exact ⟨fun _ => hi, nofun, nofun⟩
  | step _ hm ih => exact ih.move hk hm

theorem no_entry_on_a_half_written_heap {Inv : σ → Prop} {body : α → σ → Body σ} (hk : KeepsWhole Inv body) {h₀ : σ}
    (hi : Inv h₀) {h : σ} {b : Bool} {a : α} (hr : Star (Move body) ⟨h₀, false, .out⟩ ⟨h, b, .set a⟩) : Inv h :=
  (reached_sound hk hi hr).whole ((reached_sound hk hi hr).set a rfl)

theorem returned_heap_is_whole {Inv : σ → Prop} {body : α → σ → Body σ} (hk : KeepsWhole Inv body) {h₀ : σ} (hi : Inv h₀)
    {h : σ} {b : Bool} {d : Conf σ α} (hr : Star (Move body) ⟨h₀, false, .out⟩ ⟨h, b, .work .done⟩)
    (hm : Move body ⟨h, b, .work .done⟩ d) : Inv d.heap := by
  obtain ⟨_, a, h', h1, h2⟩ := (reached_sound hk hi hr).work _ rfl
  cases hm <;> exact hk a h' _ h1 h2

theorem cut_heap_is_never_touched {body : α → σ → Body σ} {h : σ} {c : Conf σ α} (hr : Star (Move body) ⟨h, true, .out⟩ c) :
    c.heap = h ∧ c.busy = true ∧ (c.at_ = .out ∨ ∃ a, c.at_ = .test a) := by
  induction hr with
  | refl => exact ⟨rfl, rfl, .inl rfl⟩
  | step _ hm ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    cases hm with
    | enter => exact ⟨h1, h2, .inr ⟨_, rfl⟩⟩
    | refuse => exact ⟨h1, h2, .inl rfl⟩
    | pass => cases h2
    | set => rcases h3 with h3 | ⟨_, h3⟩ <;> cases h3
    | work => rcases h3 with h3 | ⟨_, h3⟩ <;> cases h3
    | clear => rcases h3 with h3 | ⟨_, h3⟩ <;> cases h3
    | cut => exact ⟨h1, h2, .inl rfl⟩

theorem bare_ok {Inv : σ → Prop} {body : α → σ → Body σ} (hk : KeepsAnywhere Inv body) {h₀ : σ} {b₀ : Bool} (hi : Inv h₀)
    {c : Conf σ α} (hr : Star (Bare body) ⟨h₀, b₀, .out⟩ c) :
    Inv c.heap ∧ ∀ b, c.at_ = .work b → ∃ a h, Inv h ∧ Runs (body a h) h b c.heap := by
  induction hr with
  | refl => exact ⟨hi, nofun⟩
  | step _ hm ih =>
    obtain ⟨h1, h2⟩ := ih
    cases hm with
    | enter => exact ⟨h1, fun b' e => ⟨_, _, h1, by cases e; exact .refl⟩⟩
    | work =>
      obtain ⟨a, h, g1, g2⟩ := h2 _ rfl
      exact ⟨hk a h _ _ g1 g2.snoc, fun b' e => ⟨a, h, g1, by cases e; exact g2.snoc⟩⟩
    | leave => exact ⟨h1, nofun⟩
    | cut => exact ⟨h1, nofun⟩

structure Stock where
  lo : Nat
  len : Nat
  given : List (Nat × Nat)
deriving DecidableEq, Repr

def Far (a b : Nat × Nat) : Prop := ∀ x, a.1 ≤ x ∧ x < a.1 + a.2 → ¬ (b.1 ≤ x ∧ x < b.1 + b.2)

structure Stock.Good (s : Stock) : Prop where
  apart : s.given.Pairwise Far
  rest : ∀ g ∈ s.given, Far (s.lo, s.len) g

def lengthFirst (n : Nat) (s : Stock) : Body Stock :=
  if n > s.len then .done else
    .step (fun t => { t with len := s.len - n }) fun _ => .step (fun t => { t with lo := s.lo + n }) fun _ =>
      .step (fun t => { t with given := (s.lo, n) :: t.given }) fun _ => .done

def startFirst (n : Nat) (s : Stock) : Body Stock :=
  if n > s.len then .done else
    .step (fun t => { t with lo := s.lo + n }) fun _ => .step (fun t => { t with len := s.len - n }) fun _ =>
      .step (fun t => { t with given := (s.lo, n) :: t.given }) fun _ => .done

theorem Stock.Good.shrink {s : Stock} (h : s.Good) {lo len : Nat} (h1 : s.lo ≤ lo) (h2 : lo + len ≤ s.lo + s.len) :
    Stock.Good ⟨lo, len, s.given⟩ :=
  ⟨h.apart, fun g hg x hx => h.rest g hg x (by simp only at hx ⊢; omega)⟩

theorem Stock.Good.give {s : Stock} (h : s.Good) {n : Nat} (hn : n ≤ s.len) :
    Stock.Good ⟨s.lo + n, s.len - n, (s.lo, n) :: s.given⟩ := by
  refine ⟨List.pairwise_cons.mpr ⟨fun g hg x hx => h.rest g hg x (by simp only at hx ⊢; omega), h.apart⟩, fun g hg => ?_⟩
  rcases List.mem_cons.mp hg with rfl | hg
  · intro x hx; simp only at hx ⊢; omega
  · exact (h.shrink (lo := s.lo + n) (len := s.len - n) (by omega) (by omega)).rest g hg

theorem length_first_keeps : KeepsAnywhere Stock.Good lengthFirst := by
  intro n s b s' h hr
  unfold lengthFirst at hr
  split at hr
  · cases hr; exact h
  · rename_i hn
    cases hr with
    | refl => exact h
    | step hr => cases hr with
      | refl => exact h.shrink (lo := s.lo) (len := s.len - n) (Nat.le_refl _) (by omega)
      | step hr => cases hr with
        | refl => exact h.shrink (lo := s.lo + n) (len := s.len - n) (Nat.le_add_right _ _) (by omega)
        | step hr => cases hr; exact h.give (by omega)

theorem length_first_is_take {n : Nat} {s t : Stock} (hr : Runs (lengthFirst n s) s .done t) :
    (⟨t.lo, t.len⟩ : Blocks.Rest) = (Blocks.Rest.take ⟨s.lo, s.len⟩ n).2 ∧
      t.given = (match (Blocks.Rest.take ⟨s.lo, s.len⟩ n).1 with | none => s.given | some a => (a, n) :: s.given) := by
  unfold lengthFirst at hr
  unfold Blocks.Rest.take
  split at hr
  · rename_i hn
    cases hr
    simp only [hn, ite_true, and_self]
  · rename_i hn
    cases hr with
    | step hr => cases hr with
      | step hr => cases hr with
        | step hr => cases hr; simp only [hn, ite_false, and_self]

def startThenLength (r : Nat × Nat) (_ : Stock) : Body Stock :=
  .step (fun t => { t with lo := r.1 }) fun _ => .step (fun t => { t with len := r.2 }) fun _ => .done

theorem a_region_put_over_a_shorter_rest_keeps {r : Nat × Nat} {s t : Stock} {b : Body Stock} (h : s.Good) (hl : s.len ≤ r.2)
    (hf : ∀ g ∈ s.given, Far r g) (hr : Runs (startThenLength r s) s b t) : t.Good := by
  have key : ∀ n, n ≤ r.2 → Stock.Good ⟨r.1, n, s.given⟩ := fun n hn =>
    ⟨h.apart, fun g hg x hx => hf g hg x (by simp only at hx ⊢; omega)⟩
  unfold startThenLength at hr
  cases hr with
  | refl => exact h
  | step hr => cases hr with
    | refl => exact key _ hl
    | step hr => cases hr; exact key _ (Nat.le_refl _)

theorem start_first_keeps_when_whole : KeepsWhole Stock.Good startFirst := by
  intro n s s' h hr
  unfold startFirst at hr
  split at hr
  · cases hr; exact h
  · rename_i hn
    cases hr with
    | step hr => cases hr with
      | step hr => cases hr with
        | step hr => cases hr; exact h.give (by omega)

def held : Stock := ⟨100, 8, [(108, 8)]⟩

theorem held_good : held.Good := by
  refine ⟨List.pairwise_singleton _ _, fun g hg x hx => ?_⟩
  rw [List.mem_singleton.mp hg]; simp only [held] at hx ⊢; omega

theorem start_first_breaks_when_cut : ¬ KeepsAnywhere Stock.Good startFirst := by
  intro h
  have := h 8 held _ _ held_good (.step .refl)
  exact this.rest (108, 8) List.mem_cons_self 108 (by simp [held]) (by simp)

def long : Stock := ⟨0, 100, [(520, 8)]⟩

theorem long_good : long.Good := by
  refine ⟨List.pairwise_singleton _ _, fun g hg x hx => ?_⟩
  rw [List.mem_singleton.mp hg]; simp only [long] at hx ⊢; omega

theorem a_region_put_over_a_longer_rest_breaks_when_cut : ∃ t, Runs (startThenLength (500, 10) long) long
    (.step (fun t => { t with len := 10 }) fun _ => .done) t ∧ (∀ g ∈ long.given, Far (500, 10) g) ∧ ¬ t.Good := by
  refine ⟨⟨500, 100, [(520, 8)]⟩, .step .refl, fun g hg x hx => ?_, fun h => ?_⟩
  · rw [List.mem_singleton.mp hg]; simp only at hx ⊢; omega
  · exact h.rest (520, 8) List.mem_cons_self 520 (by simp) (by simp)

theorem a_second_call_gives_held_memory : ∃ c : Conf Stock Nat, Star (Bare startFirst) ⟨held, false, .out⟩ c ∧
    c.at_ = .out ∧ c.heap.given = [(108, 8), (108, 8)] :=
  ⟨⟨⟨116, 0, [(108, 8), (108, 8)]⟩, false, .out⟩,
    .step (.step (.step (.step (.step (.step (.step (.step .refl (.enter (a := 8))) .work) .cut) (.enter (a := 8))) .work) .work) .work) .leave, rfl, rfl⟩

theorem without_the_word_a_call_starts_on_a_half_written_heap : ¬ ∀ (σ α : Type) (Inv : σ → Prop) (body : α → σ → Body σ),
    KeepsWhole Inv body → ∀ (h₀ : σ), Inv h₀ → ∀ c, Star (Bare body) ⟨h₀, false, .out⟩ c → c.at_ = .out → Inv c.heap := by
  intro h
  obtain ⟨c, h1, h2, h3⟩ := a_second_call_gives_held_memory
  have := (h Stock Nat Stock.Good startFirst start_first_keeps_when_whole held held_good c h1 h2).apart
  rw [h3] at this
  exact (List.pairwise_cons.mp this).1 (108, 8) List.mem_cons_self 108 (by simp) (by simp)

theorem with_the_word_the_second_call_is_refused {c : Conf Stock Nat} (hr : Star (Move startFirst) ⟨held, false, .out⟩ c)
    (hb : c.busy = false) : c.heap.Good := (reached_sound start_first_keeps_when_whole held_good hr).whole hb

end Core.Cut
