import Threads.Pool

namespace Threads

section Ranks

inductive RThread where
  | done
  | lock (r : Nat) (k : RThread)
  | unlock (r : Nat) (k : RThread)
  | work (k : RThread)

structure RState where
  holder : Nat → Option Nat
  threads : List RThread

def RState.start (ts : List RThread) : RState := ⟨fun _ => none, ts⟩

inductive RTurn : RState → RState → Prop
  | lock {s : RState} {i r k} : s.threads[i]? = some (.lock r k) → s.holder r = none →
      RTurn s ⟨fun q => if q = r then some i else s.holder q, s.threads.set i k⟩
  | unlock {s : RState} {i r k} : s.threads[i]? = some (.unlock r k) → s.holder r = some i →
      RTurn s ⟨fun q => if q = r then none else s.holder q, s.threads.set i k⟩
  | work {s : RState} {i k} : s.threads[i]? = some (.work k) → RTurn s ⟨s.holder, s.threads.set i k⟩

inductive RTurns : RState → RState → Prop
  | refl {s} : RTurns s s
  | step {s t u} : RTurns s t → RTurn t u → RTurns s u

inductive Ranked : List Nat → RThread → Prop
  | done : Ranked [] .done
  | lock {hs r k} : (∀ h ∈ hs, h < r) → Ranked (r :: hs) k → Ranked hs (.lock r k)
  | unlock {hs r k} : r ∈ hs → Ranked (hs.filter (· ≠ r)) k → Ranked hs (.unlock r k)
  | work {hs k} : Ranked hs k → Ranked hs (.work k)

theorem ranked_done {hs : List Nat} (h : Ranked hs .done) : hs = [] := by cases h; rfl

theorem ranked_lock {hs : List Nat} {r : Nat} {k : RThread} (h : Ranked hs (.lock r k)) :
    (∀ h ∈ hs, h < r) ∧ Ranked (r :: hs) k := by cases h with | lock h1 h2 => exact ⟨h1, h2⟩

theorem ranked_unlock {hs : List Nat} {r : Nat} {k : RThread} (h : Ranked hs (.unlock r k)) :
    r ∈ hs ∧ Ranked (hs.filter (· ≠ r)) k := by cases h with | unlock h1 h2 => exact ⟨h1, h2⟩

theorem ranked_work {hs : List Nat} {k : RThread} (h : Ranked hs (.work k)) : Ranked hs k := by cases h; assumption

structure Orderly (s : RState) (held : Nat → List Nat) : Prop where
  ranked : ∀ (i : Nat) (t : RThread), s.threads[i]? = some t → Ranked (held i) t
  owner : ∀ r i, s.holder r = some i ↔ r ∈ held i
  present : ∀ i, held i ≠ [] → ∃ t, s.threads[i]? = some t

theorem rset_present {l : List RThread} {i j : Nat} {t : RThread} (h : ∃ u, l[j]? = some u) : ∃ u, (l.set i t)[j]? = some u := by
  obtain ⟨u, hu⟩ := h
  have := (List.getElem?_eq_some_iff.mp hu).1
  exact ⟨(l.set i t)[j]'(by simpa using this), List.getElem?_eq_getElem _⟩

theorem Orderly.turn {s s' : RState} {held : Nat → List Nat} (h : Orderly s held) (hr : RTurn s s') :
    ∃ held', Orderly s' held' := by
  cases hr with
  | @lock i r k ht hf =>
    obtain ⟨hlt, hk⟩ := ranked_lock (h.ranked i _ ht)
    refine ⟨fun j => if j = i then r :: held i else held j, ?_, ?_, ?_⟩
    · intro j t hj
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
      · simp only [ite_true]; exact hk
      · simp only [ite_eq_right hne]; exact h.ranked j t hj
    · intro q j
      have ho := h.owner q j
      have hn : ∀ j, r ∉ held j := fun j hm => by rw [(h.owner r j).mpr hm] at hf; cases hf
      by_cases e : q = r
      · subst e
        simp only [ite_true, Option.some.injEq]
        by_cases g : j = i
        · subst g; simp
        · rw [ite_eq_right g]
          exact ⟨fun e => absurd e.symm g, fun hm => absurd hm (hn j)⟩
      · simp only [ite_eq_right e]
        by_cases g : j = i
        · subst g; simp [e, ho]
        · rw [ite_eq_right g]; exact ho
    · intro j hj
      refine rset_present ?_
      by_cases g : j = i
      · subst g; exact ⟨_, ht⟩
      · rw [ite_eq_right g] at hj; exact h.present j hj
  | @unlock i r k ht hf =>
    obtain ⟨hm, hk⟩ := ranked_unlock (h.ranked i _ ht)
    refine ⟨fun j => if j = i then (held i).filter (· ≠ r) else held j, ?_, ?_, ?_⟩
    · intro j t hj
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
      · simp only [ite_true]; exact hk
      · simp only [ite_eq_right hne]; exact h.ranked j t hj
    · intro q j
      have ho := h.owner q j
      by_cases e : q = r
      · subst e
        simp only [ite_true]
        by_cases g : j = i
        · subst g; simp
        · rw [ite_eq_right g]
          refine ⟨fun e => (by cases e), fun hm' => ?_⟩
          rw [(h.owner q j).mpr hm'] at hf
          exact absurd (Option.some.inj hf) g
      · simp only [ite_eq_right e]
        by_cases g : j = i
        · subst g; simp [e, ho]
        · rw [ite_eq_right g]; exact ho
    · intro j hj
      refine rset_present ?_
      by_cases g : j = i
      · subst g; exact ⟨_, ht⟩
      · rw [ite_eq_right g] at hj; exact h.present j hj
  | @work i k ht =>
    refine ⟨held, ?_, h.owner, fun j hj => rset_present (h.present j hj)⟩
    intro j t hj
    rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨_, hj⟩
    · exact ranked_work (h.ranked _ _ ht)
    · exact h.ranked j t hj

theorem orderly_start {ts : List RThread} (h : ∀ t ∈ ts, Ranked [] t) : Orderly (.start ts) (fun _ => []) :=
  ⟨fun _ t ht => h t (mem_of_at ht), fun _ _ => by simp [RState.start], fun _ hn => absurd rfl hn⟩

theorem orderly_turns {ts : List RThread} {s : RState} (h : ∀ t ∈ ts, Ranked [] t) (hr : RTurns (.start ts) s) :
    ∃ held, Orderly s held := by
  induction hr with
  | refl => exact ⟨_, orderly_start h⟩
  | step _ hs ih =>
    obtain ⟨_, h'⟩ := ih
    exact h'.turn hs

def RThread.wants : RThread → Nat
  | .lock r _ => r
  | _ => 0

theorem wants_bounded : ∀ (ts : List RThread), ∃ n, ∀ t ∈ ts, t.wants ≤ n
  | [] => ⟨0, fun _ h => by cases h⟩
  | t :: ts => by
    obtain ⟨n, hn⟩ := wants_bounded ts
    refine ⟨max t.wants n, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (hn u hu) (Nat.le_max_right _ _)

theorem ranked_never_stuck {ts : List RThread} {s : RState} (h : ∀ t ∈ ts, Ranked [] t) (hr : RTurns (.start ts) s)
    (hn : ∃ t ∈ s.threads, t ≠ .done) : ∃ s', RTurn s s' := by
  obtain ⟨held, ho⟩ := orderly_turns h hr
  refine Classical.byContradiction fun hstuck => ?_
  have hwait : ∀ {i : Nat} {t : RThread}, s.threads[i]? = some t → t ≠ .done →
      ∃ r k j, t = .lock r k ∧ s.holder r = some j := by
    intro i t ht hne
    cases t with
    | done => exact absurd rfl hne
    | work k => exact absurd ⟨_, .work ht⟩ hstuck
    | unlock r k =>
      exact absurd ⟨_, .unlock ht ((ho.owner r i).mpr (ranked_unlock (ho.ranked i _ ht)).1)⟩ hstuck
    | lock r k =>
      cases hh : s.holder r with
      | none => exact absurd ⟨_, .lock ht hh⟩ hstuck
      | some j => exact ⟨r, k, j, rfl, hh⟩
  have hclimb : ∀ n, ∃ t ∈ s.threads, t ≠ .done ∧ n ≤ t.wants := by
    intro n
    induction n with
    | zero =>
      obtain ⟨t, ht, hne⟩ := hn
      exact ⟨t, ht, hne, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨t, ht, hne, hle⟩ := ih
      obtain ⟨i, hi⟩ := at_of_mem ht
      obtain ⟨r, k, j, rfl, hh⟩ := hwait hi hne
      have hm := (ho.owner r j).mp hh
      obtain ⟨u, hu⟩ := ho.present j (fun e => by rw [e] at hm; cases hm)
      have hu' := ho.ranked j u hu
      have hd : u ≠ .done := by
        rintro rfl
        rw [ranked_done hu'] at hm; cases hm
      obtain ⟨r', k', _, rfl, _⟩ := hwait hu hd
      exact ⟨_, mem_of_at hu, hd, Nat.lt_of_le_of_lt hle ((ranked_lock hu').1 r hm)⟩
  obtain ⟨n, hb⟩ := wants_bounded s.threads
  obtain ⟨t, ht, _, hle⟩ := hclimb (n + 1)
  exact absurd (hb t ht) (by omega)

def upDown : List RThread := [.lock 1 (.lock 2 (.unlock 2 (.unlock 1 .done))), .lock 2 (.lock 1 (.unlock 1 (.unlock 2 .done)))]

def crossed : RState := ⟨fun q => if q = 2 then some 1 else if q = 1 then some 0 else none,
  [.lock 2 (.unlock 2 (.unlock 1 .done)), .lock 1 (.unlock 1 (.unlock 2 .done))]⟩

theorem crossed_reached : RTurns (.start upDown) crossed :=
  .step (.step .refl (.lock (i := 0) (r := 1) rfl rfl)) (.lock (i := 1) (r := 2) rfl rfl)

theorem unranked_can_stick : ∃ s, RTurns (.start upDown) s ∧ (∃ t ∈ s.threads, t ≠ .done) ∧ ¬ ∃ s', RTurn s s' := by
  refine ⟨crossed, crossed_reached, ⟨_, List.mem_cons_self, by simp⟩, ?_⟩
  rintro ⟨s', hs⟩
  cases hs with
  | @lock i _ _ ht hf =>
    match i with
    | 0 => cases ht; cases hf
    | 1 => cases ht; cases hf
    | _ + 2 => cases ht
  | @unlock i _ _ ht _ =>
    match i with
    | 0 => cases ht
    | 1 => cases ht
    | _ + 2 => cases ht
  | @work i _ ht =>
    match i with
    | 0 => cases ht
    | 1 => cases ht
    | _ + 2 => cases ht

theorem down_refused : ¬ Ranked [] (.lock 2 (.lock 1 (.unlock 1 (.unlock 2 .done)))) := by
  intro h
  cases h with
  | lock _ h =>
    cases h with
    | lock h _ => exact absurd (h 2 List.mem_cons_self) (by decide)

theorem up_accepted : Ranked [] (.lock 1 (.lock 2 (.unlock 2 (.unlock 1 .done)))) :=
  .lock (by simp) (.lock (by simp) (.unlock (by simp) (.unlock (by simp) (by simpa using Ranked.done))))

end Ranks

end Threads
