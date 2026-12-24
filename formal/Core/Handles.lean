import Core.Update

namespace Core.Handles

inductive Body where
  | none
  | start
  | run
  | left
  | gone
deriving DecidableEq, Repr

structure Rec where
  mapped : Bool
  word : Nat
  queued : Bool
  body : Body
  runs : Nat
  frees : Nat
deriving DecidableEq, Repr

def nothing : Rec := ⟨false, 0, false, .none, 0, 0⟩

inductive Tok where
  | idle
  | handle
  | number
  | ask
  | poll
  | hung (on : Nat)
deriving DecidableEq, Repr

abbrev Toks := Nat → List Tok

inductive Begun where
  | ran (id : Nat)
  | kept
deriving DecidableEq, Repr

inductive Api where
  | make (n : Nat)
  | begin (n : Nat) (o : Begun)
  | intoRaw (n : Nat)
  | fromRaw (n : Nat)
  | take (n k : Nat)
  | put (n k : Nat)
  | ask (n : Nat)
  | look (n : Nat)
  | poll (n : Nat)
  | free (n : Nat)
  | lose (n : Nat) (t : Tok)
deriving DecidableEq, Repr

def move (a : Toks) (n : Nat) (t u : Tok) : Option Toks := if t ∈ a n then some (set a n (u :: (a n).erase t)) else none

def drop (a : Toks) (n : Nat) (t : Tok) : Option Toks := if t ∈ a n then some (set a n ((a n).erase t)) else none

def apply (a : Toks) : Api → Option Toks
  | .make n => some (set a n (.idle :: a n))
  | .begin n _ => move a n .idle .handle
  | .intoRaw n => move a n .handle .number
  | .fromRaw n => move a n .number .handle
  | .take n k => if .handle ∈ a n then move a k (.hung n) .handle else none
  | .put n k => if .handle ∈ a n ∧ n ≠ k then move a k .handle (.hung n) else none
  | .ask n => move a n .handle .ask
  | .look n => move a n .ask .poll
  | .poll n => move a n .poll .idle
  | .free n => drop a n .idle
  | .lose n t => drop a n t

structure World where
  made : Nat
  recs : Nat → Rec
  toks : Toks

def Api.at : Api → Nat
  | .make n | .begin n _ | .intoRaw n | .fromRaw n | .take n _ | .put n _ | .ask n | .look n | .poll n | .free n | .lose n _ => n

def Api.touches : Api → Option Nat
  | .make _ | .intoRaw _ | .fromRaw _ | .ask _ | .lose _ _ => none
  | a => some a.at

def Api.ready (w : World) : Api → Prop
  | .make n => n = w.made
  | .begin n (.ran id) => (w.recs n).body = .none ∧ (w.recs n).queued = false ∧ id ≠ 0
  | .begin n .kept => (w.recs n).body = .none ∧ (w.recs n).queued = false
  | .poll n => (w.recs n).word = 0
  | _ => True

def Api.does (r : Nat → Rec) : Api → Nat → Rec
  | .make n => set r n { nothing with mapped := true }
  | .begin n (.ran id) => set r n { r n with word := id, body := .start }
  | .begin n .kept => set r n { r n with queued := true }
  | .look n => if (r n).queued = true then set r n { r n with runs := (r n).runs + 1 } else r
  | .free n => set r n { r n with mapped := false, frees := (r n).frees + 1 }
  | _ => r

def Api.more (n : Nat) : Api → Nat
  | .make _ => n + 1
  | _ => n

inductive Step (clears : Body → Prop) : World → List Api → Option Nat → World → Prop
  | call {w : World} {a : Api} {t : Toks} : apply w.toks a = some t → a.ready w → Step clears w [a] a.touches ⟨a.more w.made, a.does w.recs, t⟩
  | sleep {w : World} {n : Nat} : .poll ∈ w.toks n → Step clears w [] (some n) w
  | enter {w : World} {n : Nat} : (w.recs n).body = .start → Step clears w [] (some n) { w with recs := set w.recs n { w.recs n with body := .run, runs := (w.recs n).runs + 1 } }
  | use {w : World} {n : Nat} : (w.recs n).body = .start ∨ (w.recs n).body = .run → Step clears w [] (some n) w
  | leave {w : World} {n : Nat} : (w.recs n).body = .run → Step clears w [] (some n) { w with recs := set w.recs n { w.recs n with body := .left } }
  | clear {w : World} {n : Nat} : clears (w.recs n).body → (w.recs n).word ≠ 0 →
      Step clears w [] (some n) { w with recs := set w.recs n { w.recs n with word := 0, body := if (w.recs n).body = .left then .gone else (w.recs n).body } }

inductive Steps (clears : Body → Prop) : World → List Api → World → Prop
  | refl {w} : Steps clears w [] w
  | step {w cs v c o u} : Steps clears w cs v → Step clears v c o u → Steps clears w (cs ++ c) u

def Kernel (clears : Body → Prop) : Prop := ∀ b, clears b → b = .left

def begun : World := ⟨0, fun _ => nothing, fun _ => []⟩

def Busy (b : Body) : Prop := b = .start ∨ b = .run ∨ b = .left

structure Sound (r : Rec) : Prop where
  fresh : r.body = .none → r.word = 0
  busy : Busy r.body → r.word ≠ 0
  done : r.body = .gone → r.word = 0
  alone : r.queued = true → r.body = .none
  early : r.body = .start → r.runs = 0
  late : r.body = .run ∨ r.body = .left ∨ r.body = .gone → r.runs = 1
  never : r.body = .none → r.queued = false → r.runs = 0
  kept : r.queued = true → r.runs ≤ 1

def Over (r : Rec) : Prop := (r.body = .none ∧ r.queued = false) ∨ r.body = .gone ∨ (r.queued = true ∧ r.runs = 1)

def Fits (r : Rec) : Tok → Prop
  | .idle => Over r
  | .poll => (r.queued = true ∧ r.runs = 1) ∨ r.body ≠ .none
  | _ => (r.queued = true ∧ r.runs = 0) ∨ r.body ≠ .none

inductive Fine (r : Rec) : List Tok → Prop
  | held {t} : r.mapped = true → r.frees = 0 → Fits r t → Fine r [t]
  | lost : r.mapped = true → r.frees = 0 → Fine r []
  | freed : r.mapped = false → r.frees = 1 → Over r → Fine r []

structure Good (w : World) : Prop where
  here : ∀ n, n < w.made → Sound (w.recs n) ∧ Fine (w.recs n) (w.toks n)
  later : ∀ n, w.made ≤ n → w.recs n = nothing ∧ w.toks n = []

theorem good_begun : Good begun := ⟨fun n h => absurd h (Nat.not_lt_zero n), fun _ _ => ⟨rfl, rfl⟩⟩

theorem Good.known {w : World} (g : Good w) {n : Nat} {t : Tok} (h : t ∈ w.toks n) :
    n < w.made ∧ w.toks n = [t] ∧ Sound (w.recs n) ∧ (w.recs n).mapped = true ∧ (w.recs n).frees = 0 ∧ Fits (w.recs n) t := by
  by_cases hn : n < w.made
  · obtain ⟨h1, h2⟩ := g.here n hn
    generalize w.toks n = ts at h h2
    cases h2 with
    | held a b c => rw [List.mem_singleton] at h; subst h; exact ⟨hn, rfl, h1, a, b, c⟩
    | lost _ _ => cases h
    | freed _ _ _ => cases h
  · rw [(g.later n (by omega)).2] at h; cases h

theorem Good.awake {w : World} (g : Good w) {n : Nat} (h : Busy (w.recs n).body) : n < w.made ∧ Sound (w.recs n) ∧ (w.recs n).mapped = true ∧ (w.recs n).frees = 0 := by
  by_cases hn : n < w.made
  · obtain ⟨h1, h2⟩ := g.here n hn
    refine ⟨hn, h1, ?_⟩
    generalize w.toks n = ts at h2
    cases h2 with
    | held a b _ => exact ⟨a, b⟩
    | lost a b => exact ⟨a, b⟩
    | freed _ _ c =>
      exfalso
      rcases c with ⟨c, _⟩ | c | ⟨c, _⟩
      · rw [c] at h; simp [Busy] at h
      · rw [c] at h; simp [Busy] at h
      · rw [h1.alone c] at h; simp [Busy] at h
  · rw [(g.later n (by omega)).1] at h; simp [nothing, Busy] at h

theorem good_at {w : World} (g : Good w) {n : Nat} (hn : n < w.made) {r : Rec} {ts : List Tok} (h1 : Sound r) (h2 : Fine r ts) :
    Good ⟨w.made, set w.recs n r, set w.toks n ts⟩ := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · by_cases h : k = n
    · subst h; simp only [set_same]; exact ⟨h1, h2⟩
    · simp only [set_other _ h]; exact g.here k hk
  · have h : k ≠ n := by simp only at hk; omega
    simp only [set_other _ h]; exact g.later k hk

theorem good_rec {w : World} (g : Good w) {n : Nat} (hn : n < w.made) {r : Rec} (h1 : Sound r) (h2 : Fine r (w.toks n)) : Good { w with recs := set w.recs n r } := by
  have := good_at g hn h1 h2
  rwa [set_id] at this

theorem good_tok {w : World} (g : Good w) {n : Nat} {t u : Tok} (h : t ∈ w.toks n) (hf : Fits (w.recs n) t → Fits (w.recs n) u) {a : Toks}
    (ha : move w.toks n t u = some a) : Good ⟨w.made, w.recs, a⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := g.known h
  unfold move at ha
  rw [ite_eq_left h, h2] at ha
  cases ha
  have := good_at g h1 (r := w.recs n) (ts := u :: [t].erase t) h3 (by simpa using Fine.held h4 h5 (hf h6))
  rwa [set_id] at this

theorem of_ite {α : Type} {c : Prop} [Decidable c] {x : Option α} {y : α} (h : (if c then x else none) = some y) : c ∧ x = some y := by
  by_cases hc : c
  · exact ⟨hc, (ite_eq_left hc).symm.trans h⟩
  · rw [ite_eq_right hc] at h; cases h

theorem moved {a b : Toks} {n : Nat} {t u : Tok} (h : move a n t u = some b) : t ∈ a n := by
  unfold move at h
  by_cases c : t ∈ a n
  · exact c
  · rw [ite_eq_right c] at h; cases h

theorem call_good {w : World} (g : Good w) {a : Api} {t : Toks} (h : apply w.toks a = some t) (hr : a.ready w) : Good ⟨a.more w.made, a.does w.recs, t⟩ := by
  cases a with
  | make n =>
    cases h
    have hn : n = w.made := hr
    subst hn
    have hl := g.later w.made (Nat.le_refl _)
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · by_cases h : k = w.made
      · subst h
        simp only [Api.does, set_same, hl.2]
        exact ⟨⟨fun _ => rfl, by simp [Busy, nothing], by simp [nothing], fun _ => rfl, fun _ => rfl, by simp [nothing], fun _ _ => rfl, fun _ => by simp [nothing]⟩,
          .held rfl rfl (.inl ⟨rfl, rfl⟩)⟩
      · simp only [Api.does, set_other _ h]
        exact g.here k (by simp only [Api.more] at hk; omega)
    · simp only [Api.more] at hk
      have h : k ≠ w.made := by omega
      simp only [Api.does, set_other _ h]; exact g.later k (by omega)
  | begin n o =>
    have hm := moved h
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := g.known hm
    have h : some (set w.toks n (.handle :: (w.toks n).erase .idle)) = some t := (ite_eq_left hm).symm.trans h
    rw [h2, List.erase_cons_head] at h
    cases h
    cases o with
    | ran id =>
      obtain ⟨r1, r2, r3⟩ := hr
      refine good_at g h1 ⟨by simp, fun _ => r3, by simp, by simp [r2], fun _ => h3.never r1 r2, by simp, by simp, by simp [r2]⟩ (.held h4 h5 (.inr (by simp)))
    | kept =>
      obtain ⟨r1, r2⟩ := hr
      have r3 := h3.never r1 r2
      exact good_at g h1 ⟨h3.fresh, h3.busy, h3.done, fun _ => r1, h3.early, h3.late, fun _ h => (by cases h), fun _ => by simp [r3]⟩ (.held h4 h5 (.inl ⟨rfl, r3⟩))
  | intoRaw n =>
    have h : move w.toks n .handle .number = some t := h
    exact good_tok (u := .number) g (moved h) (fun x => x) h
  | fromRaw n =>
    have h : move w.toks n .number .handle = some t := h
    exact good_tok (u := .handle) g (moved h) (fun x => x) h
  | take n k =>
    have h := of_ite h
    exact good_tok (u := .handle) g (moved h.2) (fun x => x) h.2
  | put n k =>
    have h := of_ite h
    exact good_tok (u := .hung n) g (moved h.2) (fun x => x) h.2
  | ask n =>
    have h : move w.toks n .handle .ask = some t := h
    exact good_tok (u := .ask) g (moved h) (fun x => x) h
  | look n =>
    have hm := moved h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := g.known hm
    have h : some (set w.toks n (.poll :: (w.toks n).erase .ask)) = some t := (ite_eq_left hm).symm.trans h
    rw [h2, List.erase_cons_head] at h
    cases h
    simp only [Api.does, Api.more]
    by_cases hq : (w.recs n).queued = true
    · rw [ite_eq_left hq]
      have hb := h3.alone hq
      have h0 : (w.recs n).runs = 0 := by rcases h6 with h | h
                                          · exact h.2
                                          · exact absurd hb h
      exact good_at g h1 ⟨h3.fresh, h3.busy, h3.done, h3.alone, by simp [hb], by simp [hb], by simp [hq], fun _ => by simp [h0]⟩ (.held h4 h5 (.inl ⟨hq, by simp [h0]⟩))
    · rw [ite_eq_right hq]
      have := good_at g h1 (r := w.recs n) h3 (.held (t := .poll) h4 h5 (.inr (h6.resolve_left fun h => hq h.1)))
      rwa [set_id] at this
  | poll n =>
    have hm := moved h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := g.known hm
    refine good_tok g hm (fun _ => ?_) h
    rcases h6 with h | h
    · exact .inr (.inr h)
    · have h0 : (w.recs n).word = 0 := hr
      refine .inr (.inl ?_)
      have : ¬ Busy (w.recs n).body := fun hb => h3.busy hb h0
      revert this h
      cases (w.recs n).body <;> simp [Busy]
  | free n =>
    · obtain ⟨hm, h⟩ := of_ite h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := g.known hm
      rw [h2, List.erase_cons_head] at h
      cases h
      exact good_at g h1 ⟨h3.fresh, h3.busy, h3.done, h3.alone, h3.early, h3.late, h3.never, h3.kept⟩ (.freed rfl (by simp [h5]) h6)
  | lose n u =>
    · obtain ⟨hm, h⟩ := of_ite h
      obtain ⟨h1, h2, h3, h4, h5, _⟩ := g.known hm
      rw [h2, List.erase_cons_head] at h
      cases h
      have := good_at g h1 (r := w.recs n) h3 (.lost h4 h5)
      rwa [set_id] at this

def Rec.on (r : Rec) (b : Body) (word runs : Nat) : Rec := { r with body := b, word := word, runs := runs }

theorem Fits.on {r : Rec} (h2 : r.body ≠ .none) (h4 : r.body ≠ .gone) (h5 : r.queued = false) {t : Tok} (h : Fits r t) {b : Body} (h3 : b ≠ .none) (x y : Nat) :
    Fits (r.on b x y) t := by
  cases t with
  | idle =>
    rcases h with h | h | h
    · exact absurd h.1 h2
    · exact absurd h h4
    · rw [h5] at h; cases h.1
  | _ => exact .inr h3

theorem Fine.on {r : Rec} (h2 : r.body ≠ .none) (h4 : r.body ≠ .gone) (h5 : r.queued = false) {ts : List Tok} (h : Fine r ts) {b : Body} (h3 : b ≠ .none) (x y : Nat) :
    Fine (r.on b x y) ts := by
  cases h with
  | held a b c => exact .held a b (c.on h2 h4 h5 h3 x y)
  | lost a b => exact .lost a b
  | freed a b c =>
    rcases c with h | h | h
    · exact absurd h.1 h2
    · exact absurd h h4
    · rw [h5] at h; cases h.1

theorem step_good {clears : Body → Prop} (k : Kernel clears) {w v : World} {c : List Api} {o : Option Nat} (g : Good w) (h : Step clears w c o v) : Good v := by
  have quiet : ∀ n, Busy (w.recs n).body → Sound (w.recs n) → (w.recs n).queued = false := fun n hb s => by
    cases hq : (w.recs n).queued with
    | false => rfl
    | true => rw [s.alone hq] at hb; simp [Busy] at hb
  cases h with
  | call h hr => exact call_good g h hr
  | sleep _ => exact g
  | use _ => exact g
  | @enter n h =>
    obtain ⟨h1, h2, _, _⟩ := g.awake (n := n) (.inl h)
    have hq := quiet n (.inl h) h2
    exact good_rec g h1 ⟨by simp, fun _ => h2.busy (.inl h), by simp, by simp [hq], by simp, fun _ => by simp [h2.early h], by simp, by simp [hq]⟩
      ((g.here n h1).2.on (by simp [h]) (by simp [h]) hq (by simp) _ _)
  | @leave n h =>
    obtain ⟨h1, h2, _, _⟩ := g.awake (n := n) (.inr (.inl h))
    have hq := quiet n (.inr (.inl h)) h2
    exact good_rec g h1 ⟨by simp, fun _ => h2.busy (.inr (.inl h)), by simp, by simp [hq], by simp, fun _ => h2.late (.inl h), by simp, by simp [hq]⟩
      ((g.here n h1).2.on (by simp [h]) (by simp [h]) hq (by simp) _ _)
  | @clear n h _ =>
    have h := k _ h
    obtain ⟨h1, h2, _, _⟩ := g.awake (n := n) (.inr (.inr h))
    have hq := quiet n (.inr (.inr h)) h2
    rw [ite_eq_left h]
    exact good_rec g h1 ⟨fun _ => rfl, by simp [Busy], fun _ => rfl, by simp [hq], by simp, fun _ => h2.late (.inr (.inl h)), by simp, by simp [hq]⟩
      ((g.here n h1).2.on (by simp [h]) (by simp [h]) hq (by simp) _ _)

theorem steps_good {clears : Body → Prop} (k : Kernel clears) {w v : World} {cs : List Api} (g : Good w) (h : Steps clears w cs v) : Good v := by
  induction h with
  | refl => exact g
  | step _ h ih => exact step_good k ih h

variable {clears : Body → Prop} {w : World} {cs : List Api}

theorem no_step_touches_a_record_after_its_free (k : Kernel clears) (hs : Steps clears begun cs w) {c : List Api} {n : Nat} {v : World}
    (h : Step clears w c (some n) v) : (w.recs n).mapped = true := by
  have g := steps_good k good_begun hs
  generalize ho : some n = o at h
  cases h with
  | @call a t h hr =>
    have key : ∀ t, t ∈ w.toks n → (w.recs n).mapped = true := fun t h => (g.known h).2.2.2.1
    cases a <;> simp only [Api.touches, Api.at, reduceCtorEq, Option.some.injEq] at ho <;> subst ho
    · exact key _ (of_ite h).1
    · exact key _ (of_ite h).1
    · exact key _ (of_ite h).1.1
    · exact key _ (of_ite h).1
    · exact key _ (of_ite h).1
    · exact key _ (of_ite h).1
  | sleep h => cases ho; exact (g.known h).2.2.2.1
  | enter h => cases ho; exact (g.awake (.inl h)).2.2.1
  | use h => cases ho; exact (g.awake (h.imp id .inl)).2.2.1
  | leave h => cases ho; exact (g.awake (.inr (.inl h))).2.2.1
  | clear h _ => cases ho; exact (g.awake (.inr (.inr (k _ h)))).2.2.1

theorem a_record_is_freed_at_most_once (k : Kernel clears) (hs : Steps clears begun cs w) (n : Nat) : (w.recs n).frees ≤ 1 := by
  have g := steps_good k good_begun hs
  by_cases hn : n < w.made
  · have h := (g.here n hn).2
    generalize w.toks n = ts at h
    cases h with
    | held _ b _ => omega
    | lost _ b => omega
    | freed _ b _ => omega
  · rw [(g.later n (by omega)).1]; exact Nat.zero_le _

theorem a_freed_record_is_over (k : Kernel clears) (hs : Steps clears begun cs w) {n : Nat} (h : (w.recs n).frees ≠ 0) :
    (w.recs n).mapped = false ∧ Over (w.recs n) ∧ w.toks n = [] := by
  have g := steps_good k good_begun hs
  by_cases hn : n < w.made
  · have h2 := (g.here n hn).2
    generalize w.toks n = ts at h2
    cases h2 with
    | held _ b _ => exact absurd b h
    | lost _ b => exact absurd b h
    | freed a _ c => exact ⟨a, c, rfl⟩
  · rw [(g.later n (by omega)).1] at h; exact absurd rfl h

theorem a_fn_runs_at_most_once (k : Kernel clears) (hs : Steps clears begun cs w) (n : Nat) : (w.recs n).runs ≤ 1 := by
  have g := steps_good k good_begun hs
  by_cases hn : n < w.made
  · have s := (g.here n hn).1
    cases hq : (w.recs n).queued with
    | true => exact s.kept hq
    | false =>
      cases hb : (w.recs n).body with
      | none => rw [s.never hb hq]; omega
      | start => rw [s.early hb]; omega
      | run => rw [s.late (.inl hb)]; omega
      | left => rw [s.late (.inr (.inl hb))]; omega
      | gone => rw [s.late (.inr (.inr hb))]; omega
  · rw [(g.later n (by omega)).1]; exact Nat.zero_le _

theorem a_thread_is_over_when_its_wait_returns (k : Kernel clears) (hs : Steps clears begun cs w) {n : Nat} (h : .idle ∈ w.toks n) :
    ¬ Busy (w.recs n).body ∧ ((w.recs n).queued = true ∨ (w.recs n).body ≠ .none → (w.recs n).runs = 1) := by
  have g := steps_good k good_begun hs
  obtain ⟨_, _, s, _, _, f⟩ := g.known h
  rcases f with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
  · exact ⟨by simp [h1, Busy], fun h => h.elim (fun h => by rw [h2] at h; cases h) (absurd h1)⟩
  · exact ⟨by simp [h1, Busy], fun _ => s.late (.inr (.inr h1))⟩
  · exact ⟨by simp [s.alone h1, Busy], fun _ => h2⟩

theorem a_record_has_one_owner (k : Kernel clears) (hs : Steps clears begun cs w) (n : Nat) : (w.toks n).length ≤ 1 := by
  have g := steps_good k good_begun hs
  by_cases hn : n < w.made
  · have h2 := (g.here n hn).2
    generalize w.toks n = ts at h2
    cases h2 <;> simp
  · rw [(g.later n (by omega)).2]; exact Nat.zero_le _

theorem a_wait_sleeps_only_for_a_thread_that_is_there (k : Kernel clears) (hs : Steps clears begun cs w) {n : Nat} (h : .poll ∈ w.toks n) (h0 : (w.recs n).word ≠ 0) :
    Busy (w.recs n).body := by
  have g := steps_good k good_begun hs
  obtain ⟨_, _, s, _, _, f⟩ := g.known h
  have hn : (w.recs n).body ≠ .none := fun e => h0 (s.fresh e)
  have hg : (w.recs n).body ≠ .gone := fun e => h0 (s.done e)
  revert hn hg
  cases (w.recs n).body <;> simp [Busy]

theorem Step.quiet {v u : World} {o : Option Nat} {cs : List Api} (h : Step clears w [] o v) (h2 : Steps clears v cs u) : Steps clears w cs u := by
  induction h2 with
  | refl => exact .step (cs := []) .refl h
  | step _ h ih => exact .step ih h

theorem every_wait_can_end (k : Kernel clears) (hc : clears .left) (hs : Steps clears begun cs w) {n : Nat} (h : .poll ∈ w.toks n) : ∃ v, Steps clears w [.poll n] v := by
  have done : ∀ w : World, .poll ∈ w.toks n → (w.recs n).word = 0 → ∃ v, Steps clears w [.poll n] v := fun w h h0 =>
    ⟨_, .step (cs := []) .refl (.call (a := .poll n) (ite_eq_left h) h0)⟩
  have left : ∀ w : World, .poll ∈ w.toks n → (w.recs n).body = .left → ∃ v, Steps clears w [.poll n] v := fun w h hb => by
    by_cases h0 : (w.recs n).word = 0
    · exact done w h h0
    · obtain ⟨v, hv⟩ := done { w with recs := set w.recs n { w.recs n with word := 0, body := if (w.recs n).body = .left then .gone else (w.recs n).body } } h (by simp [set_same])
      exact ⟨v, (Step.clear (by rw [hb]; exact hc) h0).quiet hv⟩
  have run : ∀ w : World, .poll ∈ w.toks n → (w.recs n).body = .run → ∃ v, Steps clears w [.poll n] v := fun w h hb => by
    obtain ⟨v, hv⟩ := left { w with recs := set w.recs n { w.recs n with body := .left } } h (by simp [set_same])
    exact ⟨v, (Step.leave hb).quiet hv⟩
  by_cases h0 : (w.recs n).word = 0
  · exact done w h h0
  · rcases a_wait_sleeps_only_for_a_thread_that_is_there k hs h h0 with hb | hb | hb
    · obtain ⟨v, hv⟩ := run { w with recs := set w.recs n { w.recs n with body := .run, runs := (w.recs n).runs + 1 } } h (by simp [set_same])
      exact ⟨v, (Step.enter hb).quiet hv⟩
    · exact run w h hb
    · exact left w h hb

def all : Toks → List Api → Option Toks
  | a, [] => some a
  | a, c :: cs => (apply a c).bind (all · cs)

theorem all_append (cs ds : List Api) (a : Toks) : all a (cs ++ ds) = (all a cs).bind (all · ds) := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, all]
    cases apply a c with
    | none => rfl
    | some b => exact ih b

theorem steps_toks {v : World} (h : Steps clears w cs v) : all w.toks cs = some v.toks := by
  induction h with
  | refl => rfl
  | step _ h ih =>
    rw [all_append, ih]
    cases h with
    | call h _ => simp [all, h]
    | _ => rfl

theorem steps_append {v u : World} {ds : List Api} (h : Steps clears w cs v) (h2 : Steps clears v ds u) : Steps clears w (cs ++ ds) u := by
  induction h2 with
  | refl => rwa [List.append_nil]
  | step _ h ih => rw [← List.append_assoc]; exact .step ih h

theorem calls_free (k : Kernel clears) {v : World} (g : Good w) (h : Steps clears w cs v) (n : Nat) : (v.recs n).frees = (w.recs n).frees + cs.count (.free n) := by
  induction h with
  | refl => rfl
  | @step cs v c o u h1 h ih =>
    have gv := steps_good k g h1
    rw [List.count_append, ← Nat.add_assoc, ← ih]
    have same : ∀ m r, r.frees = (v.recs m).frees → (set v.recs m r n).frees = (v.recs n).frees := fun m r e => by
      by_cases hm : n = m
      · subst hm; rw [set_same, e]
      · rw [set_other _ hm]
    cases h with
    | @call a t h hr =>
      cases a with
      | make m =>
        have hm : m = v.made := hr
        exact same m _ (by rw [(gv.later m (by omega)).1])
      | begin m o => cases o <;> exact same m _ rfl
      | look m =>
        simp only [Api.does]
        by_cases hq : (v.recs m).queued = true
        · rw [ite_eq_left hq]; exact same m _ rfl
        · rw [ite_eq_right hq]; rfl
      | free m =>
        simp only [Api.does]
        by_cases hm : n = m
        · subst hm; rw [set_same]; simp
        · rw [set_other _ hm, List.count_eq_zero.mpr (by simp [hm]), Nat.add_zero]
      | _ => rfl
    | sleep _ => rfl
    | use _ => rfl
    | enter _ => exact same _ _ rfl
    | leave _ => exact same _ _ rfl
    | clear _ _ => exact same _ _ rfl

def ending (n : Nat) : List Api := [.ask n, .look n, .poll n, .free n]

def join (n : Nat) : List Api := .fromRaw n :: ending n

def nexts (n : Nat) : List Nat → List Api
  | [] => []
  | k :: _ => [.take n k]

def back (n : Nat) : List Nat → List Api
  | [] => []
  | k :: _ => [.put n k]

def turnRound : List Nat → List Nat → List Api
  | _, [] => []
  | old, n :: new => nexts n new ++ back n old ++ turnRound (n :: old) new

def endAll : List Nat → List Api
  | [] => []
  | n :: old => nexts n old ++ ending n ++ endAll old

def scopeJoin : List Nat → List Api
  | [] => []
  | n :: ns => .fromRaw n :: (turnRound [] (n :: ns) ++ endAll (n :: ns).reverse)

def scopeSpawn (n : Nat) (o : Begun) : List Nat → List Api
  | [] => [.make n, .begin n o, .intoRaw n, .fromRaw n, .intoRaw n]
  | k :: _ => [.make n, .begin n o, .intoRaw n, .fromRaw n, .fromRaw k, .put n k, .intoRaw n]

def Hangs (a : Toks) : List Nat → Prop
  | [] => True
  | [_] => True
  | n :: k :: ns => a k = [.hung n] ∧ Hangs a (k :: ns)

def Chained (a : Toks) (t : Tok) : List Nat → Prop
  | [] => True
  | n :: ns => a n = [t] ∧ Hangs a (n :: ns)

theorem hangs_frame {a b : Toks} : ∀ ns : List Nat, (∀ k ∈ ns.tail, b k = a k) → Hangs a ns → Hangs b ns
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: k :: ns, h, g => ⟨(h k List.mem_cons_self).trans g.1, hangs_frame (k :: ns) (fun j hj => h j (List.mem_cons_of_mem _ hj)) g.2⟩

theorem move_one {a : Toks} {n : Nat} {t : Tok} (u : Tok) (h : a n = [t]) : move a n t u = some (set a n [u]) := by simp [move, h]

theorem nexts_ok {a : Toks} {n : Nat} {ns : List Nat} (h : Chained a .handle (n :: ns)) (hd : (n :: ns).Nodup) :
    ∃ b, all a (nexts n ns) = some b ∧ b n = [.handle] ∧ Chained b .handle ns ∧ ∀ k, k ∉ ns → b k = a k := by
  cases ns with
  | nil => exact ⟨a, rfl, h.1, trivial, fun _ _ => rfl⟩
  | cons k ns =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    refine ⟨set a k [.handle], ?_, ?_, ⟨set_same _ _ _, hangs_frame _ (fun j hj => set_other _ ?_) h3⟩, fun j hj => set_other _ (by simp at hj; exact hj.1)⟩
    · simp [nexts, all, apply, h1, move_one _ h2]
    · rw [set_other _ hd.1.1, h1]
    · rintro rfl; exact hd.2.1 hj

theorem back_ok {a : Toks} {n : Nat} {ns : List Nat} (h0 : a n = [.handle]) (h : Chained a .handle ns) (hd : (n :: ns).Nodup) :
    ∃ b, all a (back n ns) = some b ∧ Chained b .handle (n :: ns) ∧ ∀ k, k ∉ ns → b k = a k := by
  cases ns with
  | nil => exact ⟨a, rfl, ⟨h0, trivial⟩, fun _ _ => rfl⟩
  | cons k ns =>
    obtain ⟨h1, h2⟩ := h
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    refine ⟨set a k [.hung n], ?_, ⟨?_, set_same _ _ _, hangs_frame _ (fun j hj => set_other _ ?_) h2⟩, fun j hj => set_other _ (by simp at hj; exact hj.1)⟩
    · simp [back, all, apply, h0, hd.1.1, move_one _ h1]
    · rw [set_other _ hd.1.1, h0]
    · rintro rfl; exact hd.2.1 hj

theorem chained_frame {a b : Toks} {t : Tok} : ∀ ns : List Nat, (∀ k ∈ ns, b k = a k) → Chained a t ns → Chained b t ns
  | [], _, _ => trivial
  | n :: _, h, g => ⟨(h n List.mem_cons_self).trans g.1, hangs_frame _ (fun k hk => h k (List.mem_cons_of_mem _ hk)) g.2⟩

theorem turn_round_ok : ∀ (new old : List Nat) (a : Toks), Chained a .handle new → Chained a .handle old → (new ++ old).Nodup →
    ∃ b, all a (turnRound old new) = some b ∧ Chained b .handle (new.reverse ++ old) ∧ ∀ k, k ∉ new → k ∉ old → b k = a k
  | [], old, a, _, h, _ => ⟨a, rfl, h, fun _ _ _ => rfl⟩
  | n :: new, old, a, h1, h2, hd => by
    have hd' := hd
    rw [List.cons_append, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hd
    obtain ⟨⟨d1, d2⟩, d3, d4, d5⟩ := hd
    obtain ⟨b, b1, b2, b3, b4⟩ := nexts_ok h1 (List.nodup_cons.mpr ⟨d1, d3⟩)
    have h2' : Chained b .handle old := chained_frame old (fun k hk => b4 k fun g => d5 k g k hk rfl) h2
    obtain ⟨c, c1, c2, c3⟩ := back_ok b2 h2' (List.nodup_cons.mpr ⟨d2, d4⟩)
    have h1' : Chained c .handle new := chained_frame new (fun k hk => c3 k fun g => d5 k hk k g rfl) b3
    obtain ⟨d, e1, e2, e3⟩ := turn_round_ok new (n :: old) c h1' c2 (List.perm_middle.nodup_iff.mpr hd')
    refine ⟨d, ?_, by simpa using e2, fun k k1 k2 => ?_⟩
    · simp only [turnRound, all_append, b1, c1, e1, Option.bind_some]
    · rw [List.mem_cons, not_or] at k1
      rw [e3 k k1.2 (by simp [k1.1, k2]), c3 k k2, b4 k k1.2]

theorem ending_ok {a : Toks} {n : Nat} (h : a n = [.handle]) : all a (ending n) = some (set a n []) := by
  have e : ∀ (x y : List Tok), set (set a n x) n y = set a n y := fun x y => by
    funext k; by_cases hk : k = n
    · rw [hk, set_same, set_same]
    · rw [set_other _ hk, set_other _ hk, set_other _ hk]
  simp [ending, all, apply, move, drop, h, set_same, e]

theorem end_all_ok : ∀ (ns : List Nat) (a : Toks), Chained a .handle ns → ns.Nodup → ∃ b, all a (endAll ns) = some b ∧ (∀ k ∈ ns, b k = []) ∧ ∀ k, k ∉ ns → b k = a k
  | [], a, _, _ => ⟨a, rfl, by simp, fun _ _ => rfl⟩
  | n :: ns, a, h, hd => by
    obtain ⟨b, b1, b2, b3, b4⟩ := nexts_ok h hd
    obtain ⟨d1, d2⟩ := List.nodup_cons.mp hd
    have h' : Chained (set b n []) .handle ns := chained_frame ns (fun k hk => set_other _ (by rintro rfl; exact d1 hk)) b3
    obtain ⟨c, c1, c2, c3⟩ := end_all_ok ns _ h' d2
    refine ⟨c, ?_, fun k hk => ?_, fun k hk => ?_⟩
    · simp only [endAll, all_append, b1, ending_ok b2, c1, Option.bind_some]
    · rcases List.mem_cons.mp hk with rfl | hk
      · rw [c3 _ d1, set_same]
      · exact c2 k hk
    · rw [List.mem_cons, not_or] at hk
      rw [c3 k hk.2, set_other _ hk.1, b4 k hk.2]

theorem scope_join_has_every_token {a : Toks} {ns : List Nat} (h : Chained a .number ns) (hd : ns.Nodup) :
    ∃ b, all a (scopeJoin ns) = some b ∧ (∀ n ∈ ns, b n = []) ∧ ∀ k, k ∉ ns → b k = a k := by
  cases ns with
  | nil => exact ⟨a, rfl, by simp, fun _ _ => rfl⟩
  | cons n ns =>
    have h1 : Chained (set a n [.handle]) .handle (n :: ns) :=
      ⟨set_same _ _ _, hangs_frame _ (fun k hk => set_other _ (by rintro rfl; exact (List.nodup_cons.mp hd).1 hk)) h.2⟩
    obtain ⟨b, b1, b2, b3⟩ := turn_round_ok (n :: ns) [] _ h1 trivial (by simpa using hd)
    obtain ⟨c, c1, c2, c3⟩ := end_all_ok (n :: ns).reverse b (by simpa using b2) ((List.reverse_perm _).nodup_iff.mpr hd)
    refine ⟨c, ?_, fun k hk => c2 k (List.mem_reverse.mpr hk), fun k hk => ?_⟩
    · simp only [scopeJoin, all, apply, move_one _ h.1, Option.bind_some, all_append, b1, c1]
    · rw [c3 k (fun g => hk (List.mem_reverse.mp g)), b3 k hk (by simp), set_other _ (by rintro rfl; exact hk List.mem_cons_self)]

theorem count_free_ending (n k : Nat) : (ending n).count (.free k) = if n = k then 1 else 0 := by
  by_cases h : n = k <;> simp [ending, h]

theorem count_free_nexts (n k : Nat) (ns : List Nat) : (nexts n ns).count (.free k) = 0 ∧ (back n ns).count (.free k) = 0 := by
  cases ns <;> simp [nexts, back]

theorem count_free_turn : ∀ (new old : List Nat) (k : Nat), (turnRound old new).count (.free k) = 0
  | [], _, _ => rfl
  | _ :: new, _, _ => by simp only [turnRound, List.count_append, count_free_nexts, count_free_turn new]

theorem count_free_all : ∀ (ns : List Nat) (k : Nat), (endAll ns).count (.free k) = ns.count k
  | [], _ => rfl
  | n :: ns, k => by simp only [endAll, List.count_append, count_free_nexts, count_free_ending, count_free_all ns, List.count_cons, beq_iff_eq]; omega

theorem count_free_scope (ns : List Nat) (k : Nat) : (scopeJoin ns).count (.free k) = ns.count k := by
  cases ns with
  | nil => rfl
  | cons n ns =>
    simp only [scopeJoin, List.count_cons, List.count_append, count_free_turn, count_free_all, List.count_reverse]
    simp

theorem scope_join_frees_each_record_once (k : Kernel clears) (hs : Steps clears begun cs w) {ns : List Nat} (hd : ns.Nodup) {v : World} (h : Steps clears w (scopeJoin ns) v) :
    (∀ n ∈ ns, (w.recs n).frees = 0 ∧ (v.recs n).frees = 1 ∧ (v.recs n).mapped = false ∧ Over (v.recs n) ∧ v.toks n = []) ∧
    ∀ n, n ∉ ns → (v.recs n).frees = (w.recs n).frees := by
  have hf := calls_free k (steps_good k good_begun hs) h
  have hv := steps_append hs h
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have h1 := hf n
    rw [count_free_scope, hd.count, ite_eq_left hn] at h1
    have h2 := a_record_is_freed_at_most_once k hv n
    exact ⟨by omega, by omega, a_freed_record_is_over k hv (by omega)⟩
  · rw [hf n, count_free_scope, List.count_eq_zero.mpr hn]; rfl

def Rec.Given (r : Rec) : Prop := r.queued = true ∨ r.body ≠ .none

theorem given_step {v : World} {c : List Api} {o : Option Nat} (h : Step clears w c o v) {n : Nat} (hn : n < w.made) (h0 : (w.recs n).Given) :
    n < v.made ∧ (v.recs n).Given := by
  have at_ : ∀ m r, ((w.recs m).Given → r.Given) → (set w.recs m r n).Given := fun m r e => by
    by_cases hm : n = m
    · subst hm; rw [set_same]; exact e h0
    · rw [set_other _ hm]; exact h0
  cases h with
  | @call a t h hr =>
    cases a with
    | make m =>
      have hm : m = w.made := hr
      refine ⟨Nat.lt_succ_of_lt hn, ?_⟩
      simp only [Api.does]
      rw [set_other _ (by omega)]; exact h0
    | begin m o =>
      cases o with
      | ran id => exact ⟨hn, at_ m _ fun _ => .inr (by simp)⟩
      | kept => exact ⟨hn, at_ m _ fun _ => .inl rfl⟩
    | look m =>
      refine ⟨hn, ?_⟩
      simp only [Api.does]
      by_cases hq : (w.recs m).queued = true
      · rw [ite_eq_left hq]; exact at_ m _ fun _ => .inl hq
      · rw [ite_eq_right hq]; exact h0
    | free m => exact ⟨hn, at_ m _ id⟩
    | _ => exact ⟨hn, h0⟩
  | sleep _ => exact ⟨hn, h0⟩
  | use _ => exact ⟨hn, h0⟩
  | enter _ => exact ⟨hn, at_ _ _ fun _ => .inr (by simp)⟩
  | leave _ => exact ⟨hn, at_ _ _ fun _ => .inr (by simp)⟩
  | clear _ _ =>
    refine ⟨hn, at_ _ _ fun h => h.imp id fun h => ?_⟩
    show (if _ then _ else _) ≠ Body.none
    split
    · simp
    · exact h

theorem given_steps {v : World} (h : Steps clears w cs v) {n : Nat} (hn : n < w.made) (h0 : (w.recs n).Given) : n < v.made ∧ (v.recs n).Given := by
  induction h with
  | refl => exact ⟨hn, h0⟩
  | step _ h ih => exact given_step h ih.1 ih.2

theorem join_frees_the_record_once (k : Kernel clears) (hs : Steps clears begun cs w) {n : Nat} {v : World} (h : Steps clears w (join n) v) :
    (w.recs n).frees = 0 ∧ (v.recs n).frees = 1 ∧ (v.recs n).mapped = false ∧ Over (v.recs n) ∧ (v.recs n).runs = 1 ∧ v.toks n = [] := by
  have gw := steps_good k good_begun hs
  have h1 := calls_free k gw h n
  have h0 : (join n).count (.free n) = 1 := by simp [join, ending]
  rw [h0] at h1
  have hv := steps_append hs h
  have h2 := a_record_is_freed_at_most_once k hv n
  obtain ⟨a1, a2, a3⟩ := a_freed_record_is_over k hv (n := n) (by omega)
  have ht : .number ∈ w.toks n := by
    have h := steps_toks h
    cases hm : apply w.toks (.fromRaw n) with
    | none => simp [join, all, hm] at h
    | some b => exact moved (show move w.toks n .number .handle = some b from hm)
  obtain ⟨b1, _, _, _, _, b2⟩ := gw.known ht
  obtain ⟨c1, c2⟩ := given_steps h b1 (b2.imp And.left id)
  have hr : (v.recs n).runs = 1 := by
    rcases a2 with ⟨d1, d2⟩ | d | ⟨_, d⟩
    · rcases c2 with c | c
      · rw [d2] at c; cases c
      · exact absurd d1 c
    · exact ((steps_good k good_begun hv).here n c1).1.late (.inr (.inr d))
    · exact d
  exact ⟨by omega, by omega, a1, a2, hr, a3⟩

theorem scope_spawn_adds_to_the_chain {a : Toks} {ns : List Nat} (h : Chained a .number ns) {n : Nat} (hd : (n :: ns).Nodup) (h0 : a n = []) (o : Begun) :
    ∃ b, all a (scopeSpawn n o ns) = some b ∧ Chained b .number (n :: ns) ∧ ∀ k, k ∉ n :: ns → b k = a k := by
  have e : ∀ (a : Toks) (x y : List Tok), set (set a n x) n y = set a n y := fun a x y => by
    funext k; by_cases hk : k = n
    · rw [hk, set_same, set_same]
    · rw [set_other _ hk, set_other _ hk, set_other _ hk]
  cases ns with
  | nil =>
    exact ⟨set a n [.number], by simp [scopeSpawn, all, apply, move, h0, set_same, e], ⟨set_same _ _ _, trivial⟩, fun k hk => set_other _ (by simpa using hk)⟩
  | cons j ns =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨d1, d2⟩ := List.nodup_cons.mp hd
    rw [List.mem_cons, not_or] at d1
    refine ⟨set (set (set (set a n [.handle]) j [.handle]) j [.hung n]) n [.number], ?_, ⟨set_same _ _ _, ?_, hangs_frame _ (fun k hk => ?_) h2⟩, fun k hk => ?_⟩
    · simp [scopeSpawn, all, apply, move, h0, set_same, e, set_other _ d1.1, set_other _ (Ne.symm d1.1), h1, d1.1]
    · rw [set_other _ (Ne.symm d1.1), set_same]
    · have k1 : k ≠ n := by rintro rfl; exact d1.2 hk
      have k2 : k ≠ j := by rintro rfl; exact (List.nodup_cons.mp d2).1 hk
      rw [set_other _ k1, set_other _ k2, set_other _ k2, set_other _ k1]
    · simp only [List.mem_cons, not_or] at hk
      rw [set_other _ hk.1, set_other _ hk.2.1, set_other _ hk.2.1, set_other _ hk.1]

theorem hangs_at {a : Toks} : ∀ (ns : List Nat), Hangs a ns → ∀ i (h : i + 1 < ns.length), a ns[i + 1] = [.hung ns[i]]
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | _ :: _ :: _, g, 0, _ => g.1
  | _ :: k :: ns, g, i + 1, h => hangs_at (k :: ns) g.2 i (by simpa using h)

theorem a_chain_names_no_record_twice {a : Toks} {ns : List Nat} (h : Chained a .number ns) : ns.Nodup := by
  have key : ∀ i j (hi : i < ns.length) (hj : j < ns.length), i < j → ns[i] ≠ ns[j] := by
    intro i
    induction i with
    | zero =>
      intro j hi hj hij e
      obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      cases ns with
      | nil => cases hi
      | cons n ns =>
        have h2 := hangs_at _ h.2 j hj
        rw [← e] at h2
        exact absurd (h.1.symm.trans h2) (by simp)
    | succ i ih =>
      intro j hi hj hij e
      obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hh : Hangs a ns := by cases ns with
        | nil => trivial
        | cons n ns => exact h.2
      have h1 := hangs_at _ hh i hi
      rw [e, hangs_at _ hh j hj] at h1
      exact ih j (by omega) (by omega) (by omega) (by simpa using h1.symm)
  exact List.pairwise_iff_getElem.mpr key

def Api.starts : Api → Bool
  | .make _ | .begin _ _ => true
  | _ => false

theorem calls_can_run (k : Kernel clears) (hc : clears .left) : ∀ (ds : List Api) (w : World) (cs : List Api), Steps clears begun cs w → (∀ d ∈ ds, d.starts = false) →
    ∀ b, all w.toks ds = some b → ∃ v, Steps clears w ds v
  | [], w, _, _, _, _, _ => ⟨w, .refl⟩
  | d :: ds, w, cs, hs, hd, b, h => by
    obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have first : ∃ v, Steps clears w [d] v := by
      cases d with
      | make n => exact absurd (hd _ List.mem_cons_self) (by simp [Api.starts])
      | begin n o => exact absurd (hd _ List.mem_cons_self) (by simp [Api.starts])
      | poll n => exact every_wait_can_end k hc hs (moved h1)
      | _ => exact ⟨_, .step (cs := []) .refl (.call h1 trivial)⟩
    obtain ⟨v, hv⟩ := first
    have ht : v.toks = t := by
      have := steps_toks hv
      simp only [all, h1, Option.bind_some, Option.some.injEq] at this
      exact this.symm
    obtain ⟨u, hu⟩ := calls_can_run k hc ds v _ (steps_append hs hv) (fun d h => hd d (List.mem_cons_of_mem _ h)) b (ht ▸ h2)
    exact ⟨u, steps_append hv hu⟩

theorem nexts_start_nothing (n : Nat) (ns : List Nat) : ∀ d, d ∈ nexts n ns ∨ d ∈ back n ns ∨ d ∈ ending n → d.starts = false := by
  cases ns <;> simp [nexts, back, ending, Api.starts]

theorem turn_starts_nothing : ∀ (new old : List Nat), ∀ d ∈ turnRound old new, d.starts = false
  | [], _, _, h => by cases h
  | n :: new, old, d, h => by
    simp only [turnRound, List.mem_append] at h
    rcases h with (h | h) | h
    · exact nexts_start_nothing n new d (.inl h)
    · exact nexts_start_nothing n old d (.inr (.inl h))
    · exact turn_starts_nothing new (n :: old) d h

theorem end_all_starts_nothing : ∀ (ns : List Nat), ∀ d ∈ endAll ns, d.starts = false
  | [], _, h => by cases h
  | n :: ns, d, h => by
    simp only [endAll, List.mem_append] at h
    rcases h with (h | h) | h
    · exact nexts_start_nothing n ns d (.inl h)
    · exact nexts_start_nothing n ns d (.inr (.inr h))
    · exact end_all_starts_nothing ns d h

theorem a_scope_join_can_end (k : Kernel clears) (hc : clears .left) (hs : Steps clears begun cs w) {ns : List Nat} (h : Chained w.toks .number ns) :
    (∃ v, Steps clears w (scopeJoin ns) v) ∧ ∀ v, Steps clears w (scopeJoin ns) v → ∀ n ∈ ns, (w.recs n).frees = 0 ∧ (v.recs n).frees = 1 ∧ Over (v.recs n) := by
  have hd := a_chain_names_no_record_twice h
  obtain ⟨b, hb, _⟩ := scope_join_has_every_token h hd
  refine ⟨calls_can_run k hc _ w _ hs (fun d hm => ?_) b hb, fun v hv n hn => ?_⟩
  · cases ns with
    | nil => cases hm
    | cons n ns =>
      simp only [scopeJoin, List.mem_cons, List.mem_append] at hm
      rcases hm with rfl | hm | hm
      · rfl
      · exact turn_starts_nothing _ _ d hm
      · exact end_all_starts_nothing _ d hm
  · obtain ⟨h1, h2, _, h4, _⟩ := (scope_join_frees_each_record_once k hs hd hv).1 n hn
    exact ⟨h1, h2, h4⟩

theorem a_join_can_end (k : Kernel clears) (hc : clears .left) (hs : Steps clears begun cs w) {n : Nat} (h : w.toks n = [.number]) : ∃ v, Steps clears w (join n) v :=
  calls_can_run k hc _ w _ hs (by simp [join, ending, Api.starts]) (set w.toks n []) (by
    have : ∀ (x y : List Tok), set (set w.toks n x) n y = set w.toks n y := fun x y => by
      funext k; by_cases hk : k = n
      · rw [hk, set_same, set_same]
      · rw [set_other _ hk, set_other _ hk, set_other _ hk]
    simp [join, ending, all, apply, move, drop, h, set_same, this])

end Core.Handles
