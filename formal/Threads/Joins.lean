import Threads.Pool

namespace Threads

section Joins

inductive JThread where
  | done
  | lock (r : Nat) (k : JThread)
  | unlock (r : Nat) (k : JThread)
  | start (j : Nat) (k : JThread)
  | join (j : Nat) (k : JThread)
  | work (k : JThread)

structure JState where
  holder : Nat → Option Nat
  started : Nat → Bool
  threads : List JThread

def JState.first (ts : List JThread) : JState := ⟨fun _ => none, fun i => i == 0, ts⟩

inductive JTurn : JState → JState → Prop
  | lock {s : JState} {i r k} : s.started i = true → s.threads[i]? = some (.lock r k) → s.holder r = none →
      JTurn s ⟨fun q => if q = r then some i else s.holder q, s.started, s.threads.set i k⟩
  | unlock {s : JState} {i r k} : s.started i = true → s.threads[i]? = some (.unlock r k) → s.holder r = some i →
      JTurn s ⟨fun q => if q = r then none else s.holder q, s.started, s.threads.set i k⟩
  | start {s : JState} {i j k} : s.started i = true → s.threads[i]? = some (.start j k) →
      JTurn s ⟨s.holder, fun q => q == j || s.started q, s.threads.set i k⟩
  | join {s : JState} {i j k} : s.started i = true → s.threads[i]? = some (.join j k) → s.threads[j]? = some .done →
      JTurn s ⟨s.holder, s.started, s.threads.set i k⟩
  | work {s : JState} {i k} : s.started i = true → s.threads[i]? = some (.work k) →
      JTurn s ⟨s.holder, s.started, s.threads.set i k⟩

inductive JTurns : JState → JState → Prop
  | refl {s} : JTurns s s
  | step {s t u} : JTurns s t → JTurn t u → JTurns s u

inductive Rising (low : Nat → Nat) (n i : Nat) : List Nat → List Nat → JThread → Prop
  | done {cs} : Rising low n i [] cs .done
  | lock {hs cs r k} : (∀ h ∈ hs, h < r) → low i ≤ r → Rising low n i (r :: hs) cs k → Rising low n i hs cs (.lock r k)
  | unlock {hs cs r k} : r ∈ hs → Rising low n i (hs.filter (· ≠ r)) cs k → Rising low n i hs cs (.unlock r k)
  | start {hs cs j k} : i < j → j < n → Rising low n i hs (j :: cs) k → Rising low n i hs cs (.start j k)
  | join {hs cs j k} : j ∈ cs → i < j → low i ≤ low j → (∀ h ∈ hs, h < low j) → Rising low n i hs cs k →
      Rising low n i hs cs (.join j k)
  | work {hs cs k} : Rising low n i hs cs k → Rising low n i hs cs (.work k)

theorem rising_step {low : Nat → Nat} {n i : Nat} {hs cs : List Nat} {t : JThread} (h : Rising low n i hs cs t) :
    (t = .done → hs = []) ∧
      (∀ r k, t = .lock r k → (∀ h ∈ hs, h < r) ∧ low i ≤ r ∧ Rising low n i (r :: hs) cs k) ∧
      (∀ r k, t = .unlock r k → r ∈ hs ∧ Rising low n i (hs.filter (· ≠ r)) cs k) ∧
      (∀ j k, t = .start j k → i < j ∧ j < n ∧ Rising low n i hs (j :: cs) k) ∧
      (∀ j k, t = .join j k → j ∈ cs ∧ i < j ∧ low i ≤ low j ∧ (∀ h ∈ hs, h < low j) ∧ Rising low n i hs cs k) ∧
      (∀ k, t = .work k → Rising low n i hs cs k) := by
  cases h with
  | done => simp
  | lock h1 h2 h3 => exact ⟨by simp, fun r k e => by cases e; exact ⟨h1, h2, h3⟩, by simp, by simp, by simp, by simp⟩
  | unlock h1 h2 => exact ⟨by simp, by simp, fun r k e => by cases e; exact ⟨h1, h2⟩, by simp, by simp, by simp⟩
  | start h1 h2 h3 => exact ⟨by simp, by simp, by simp, fun r k e => by cases e; exact ⟨h1, h2, h3⟩, by simp, by simp⟩
  | join h1 h2 h3 h4 h5 =>
    exact ⟨by simp, by simp, by simp, by simp, fun r k e => by cases e; exact ⟨h1, h2, h3, h4, h5⟩, by simp⟩
  | work h1 => exact ⟨by simp, by simp, by simp, by simp, by simp, fun k e => by cases e; exact h1⟩

structure Forest (low : Nat → Nat) (n : Nat) (s : JState) (held kids : Nat → List Nat) : Prop where
  len : s.threads.length = n
  rising : ∀ (i : Nat) (t : JThread), s.threads[i]? = some t → Rising low n i (held i) (kids i) t
  owner : ∀ r i, s.holder r = some i ↔ r ∈ held i
  begun : ∀ i, held i ≠ [] → s.started i = true ∧ i < n
  known : ∀ i, ∀ j ∈ kids i, s.started j = true ∧ j < n

theorem Forest.turn {low : Nat → Nat} {n : Nat} {s s' : JState} {held kids : Nat → List Nat} (h : Forest low n s held kids)
    (hr : JTurn s s') : ∃ held' kids', Forest low n s' held' kids' := by
  cases hr with
  | @lock i r k hst ht hf =>
    obtain ⟨hlt, _, hk⟩ := (rising_step (h.rising i _ ht)).2.1 _ _ rfl
    have hin : i < n := by rw [← h.len]; exact (List.getElem?_eq_some_iff.mp ht).1
    refine ⟨fun j => if j = i then r :: held i else held j, kids, by simp [h.len], ?_, ?_, ?_, h.known⟩
    · intro j t hj
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
      · simp only [ite_true]; exact hk
      · simp only [ite_eq_right hne]; exact h.rising j t hj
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
      by_cases g : j = i
      · subst g; exact ⟨hst, hin⟩
      · rw [ite_eq_right g] at hj; exact h.begun j hj
  | @unlock i r k hst ht hf =>
    obtain ⟨hm, hk⟩ := (rising_step (h.rising i _ ht)).2.2.1 _ _ rfl
    have hin : i < n := by rw [← h.len]; exact (List.getElem?_eq_some_iff.mp ht).1
    refine ⟨fun j => if j = i then (held i).filter (· ≠ r) else held j, kids, by simp [h.len], ?_, ?_, ?_, h.known⟩
    · intro j t hj
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
      · simp only [ite_true]; exact hk
      · simp only [ite_eq_right hne]; exact h.rising j t hj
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
      by_cases g : j = i
      · subst g; exact ⟨hst, hin⟩
      · rw [ite_eq_right g] at hj; exact h.begun j hj
  | @start i c k _ ht =>
    obtain ⟨_, hc, hk⟩ := (rising_step (h.rising i _ ht)).2.2.2.1 _ _ rfl
    refine ⟨held, fun j => if j = i then c :: kids i else kids j, by simp [h.len], ?_, h.owner, ?_, ?_⟩
    · intro j t hj
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
      · simp only [ite_true]; exact hk
      · simp only [ite_eq_right hne]; exact h.rising j t hj
    · intro j hj
      exact ⟨by simp [(h.begun j hj).1], (h.begun j hj).2⟩
    · intro j q hq
      by_cases g : j = i
      · rw [ite_eq_left g] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨by simp, hc⟩
        · exact ⟨by simp [(h.known i q hq).1], (h.known i q hq).2⟩
      · rw [ite_eq_right g] at hq
        exact ⟨by simp [(h.known j q hq).1], (h.known j q hq).2⟩
  | @join i c k _ ht _ =>
    refine ⟨held, kids, by simp [h.len], ?_, h.owner, h.begun, h.known⟩
    intro j t hj
    rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨_, hj⟩
    · exact ((rising_step (h.rising _ _ ht)).2.2.2.2.1 _ _ rfl).2.2.2.2
    · exact h.rising j t hj
  | @work i k _ ht =>
    refine ⟨held, kids, by simp [h.len], ?_, h.owner, h.begun, h.known⟩
    intro j t hj
    rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨_, hj⟩
    · exact (rising_step (h.rising _ _ ht)).2.2.2.2.2 _ rfl
    · exact h.rising j t hj

theorem forest_first {low : Nat → Nat} {ts : List JThread}
    (h : ∀ (i : Nat) (t : JThread), ts[i]? = some t → Rising low ts.length i [] [] t) :
    Forest low ts.length (.first ts) (fun _ => []) (fun _ => []) :=
  ⟨rfl, h, fun _ _ => by simp [JState.first], fun _ hn => absurd rfl hn, fun _ _ hj => by cases hj⟩

theorem forest_turns {low : Nat → Nat} {ts : List JThread} {s : JState}
    (h : ∀ (i : Nat) (t : JThread), ts[i]? = some t → Rising low ts.length i [] [] t) (hr : JTurns (.first ts) s) :
    ∃ held kids, Forest low ts.length s held kids := by
  induction hr with
  | refl => exact ⟨_, _, forest_first h⟩
  | step _ hs ih =>
    obtain ⟨_, _, h'⟩ := ih
    exact h'.turn hs

def JThread.rank : JThread → Nat
  | .lock r _ => r
  | _ => 0

theorem rank_bounded : ∀ (ts : List JThread), ∃ n, ∀ t ∈ ts, t.rank ≤ n
  | [] => ⟨0, fun _ h => by cases h⟩
  | t :: ts => by
    obtain ⟨n, hn⟩ := rank_bounded ts
    refine ⟨max t.rank n, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (hn u hu) (Nat.le_max_right _ _)

theorem rising_never_stuck {low : Nat → Nat} {ts : List JThread} {s : JState}
    (h : ∀ (i : Nat) (t : JThread), ts[i]? = some t → Rising low ts.length i [] [] t) (hr : JTurns (.first ts) s)
    (hn : ∃ (i : Nat) (t : JThread), s.started i = true ∧ s.threads[i]? = some t ∧ t ≠ .done) : ∃ s', JTurn s s' := by
  obtain ⟨held, kids, hf⟩ := forest_turns h hr
  refine Classical.byContradiction fun hstuck => ?_
  have hstep : ∀ {i : Nat} {t : JThread}, s.threads[i]? = some t → _ := fun ht => rising_step (hf.rising _ _ ht)
  have hdescend : ∀ (d i : Nat) (t : JThread) (m : Nat), ts.length ≤ i + d → s.started i = true → s.threads[i]? = some t →
      t ≠ .done → ((∀ r k, t = .lock r k → m ≤ r) ∧ ∀ j k, t = .join j k → m ≤ low j) →
      ∃ i r k, s.started i = true ∧ s.threads[i]? = some (.lock r k) ∧ m ≤ r := by
    intro d
    induction d with
    | zero =>
      intro i t m hd _ ht _ _
      have := (List.getElem?_eq_some_iff.mp ht).1
      rw [hf.len] at this
      omega
    | succ d ih =>
      intro i t m hd hst ht hne hm
      have hu := hstep ht
      cases t with
      | done => exact absurd rfl hne
      | work k => exact absurd ⟨_, .work hst ht⟩ hstuck
      | start j k => exact absurd ⟨_, .start hst ht⟩ hstuck
      | unlock r k => exact absurd ⟨_, .unlock hst ht ((hf.owner r i).mpr (hu.2.2.1 _ _ rfl).1)⟩ hstuck
      | lock r k => exact ⟨i, r, k, hst, ht, hm.1 _ _ rfl⟩
      | join j k =>
        obtain ⟨hj, hij, _, _, _⟩ := hu.2.2.2.2.1 _ _ rfl
        obtain ⟨hsj, hjn⟩ := hf.known i j hj
        have hjl : j < s.threads.length := by rw [hf.len]; exact hjn
        have hat := List.getElem?_eq_getElem hjl
        by_cases hd' : s.threads[j] = .done
        · rw [hd'] at hat
          exact absurd ⟨_, .join hst ht hat⟩ hstuck
        · have hlow := hm.2 _ _ rfl
          have hu' := hstep hat
          refine ih j _ m (by omega) hsj hat hd' ⟨fun r k' e => ?_, fun j' k' e => ?_⟩
          · exact Nat.le_trans hlow (hu'.2.1 _ _ e).2.1
          · exact Nat.le_trans hlow (hu'.2.2.2.2.1 _ _ e).2.2.1
  have hclimb : ∀ m, ∃ i r k, s.started i = true ∧ s.threads[i]? = some (.lock r k) ∧ m ≤ r := by
    intro m
    induction m with
    | zero =>
      obtain ⟨i, t, hst, ht, hne⟩ := hn
      exact hdescend ts.length i t 0 (by omega) hst ht hne ⟨fun _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨i, r, k, hst, ht, hle⟩ := ih
      cases hh : s.holder r with
      | none => exact absurd ⟨_, .lock hst ht hh⟩ hstuck
      | some j =>
        have hm := (hf.owner r j).mp hh
        obtain ⟨hsj, hjn⟩ := hf.begun j (fun e => by rw [e] at hm; cases hm)
        have hjl : j < s.threads.length := by rw [hf.len]; exact hjn
        have hat := List.getElem?_eq_getElem hjl
        have hu := hstep hat
        refine hdescend ts.length j _ (m + 1) (by omega) hsj hat (fun e => ?_) ⟨fun r' k' e => ?_, fun j' k' e => ?_⟩
        · rw [hu.1 e] at hm; cases hm
        · exact Nat.lt_of_le_of_lt hle ((hu.2.1 _ _ e).1 r hm)
        · exact Nat.lt_of_le_of_lt hle ((hu.2.2.2.2.1 _ _ e).2.2.2.1 r hm)
  obtain ⟨n, hb⟩ := rank_bounded s.threads
  obtain ⟨i, r, k, _, ht, hle⟩ := hclimb (n + 1)
  have : r ≤ n := hb _ (mem_of_at ht)
  omega

def holdAcross : List JThread := [.start 1 (.lock 1 (.join 1 (.unlock 1 .done))), .lock 1 (.unlock 1 .done)]

def holdStuck : JState := ⟨fun q => if q = 1 then some 0 else none, fun q => q == 1 || q == 0,
  [.join 1 (.unlock 1 .done), .lock 1 (.unlock 1 .done)]⟩

theorem holdStuck_reached : JTurns (.first holdAcross) holdStuck :=
  .step (.step .refl (.start (i := 0) (j := 1) rfl rfl)) (.lock (i := 0) (r := 1) rfl rfl rfl)

theorem lock_across_join_can_stick : ∃ s, JTurns (.first holdAcross) s ∧
    (∃ (i : Nat) (t : JThread), s.started i = true ∧ s.threads[i]? = some t ∧ t ≠ .done) ∧ ¬ ∃ s', JTurn s s' := by
  refine ⟨holdStuck, holdStuck_reached, ⟨0, _, rfl, rfl, by simp⟩, ?_⟩
  rintro ⟨s', hs⟩
  cases hs with
  | @lock i _ _ _ ht hf =>
    match i with
    | 0 => cases ht
    | 1 => cases ht; cases hf
    | _ + 2 => cases ht
  | @unlock i _ _ _ ht _ =>
    match i with
    | 0 => cases ht
    | 1 => cases ht
    | _ + 2 => cases ht
  | @start i _ _ _ ht =>
    match i with
    | 0 => cases ht
    | 1 => cases ht
    | _ + 2 => cases ht
  | @join i _ _ _ ht hd =>
    match i with
    | 0 => cases ht; cases hd
    | 1 => cases ht
    | _ + 2 => cases ht
  | @work i _ _ ht =>
    match i with
    | 0 => cases ht
    | 1 => cases ht
    | _ + 2 => cases ht

def holdBelow : List JThread := [.start 1 (.lock 1 (.join 1 (.unlock 1 .done))), .lock 2 (.unlock 2 .done)]

theorem holdBelow_rising : ∀ (i : Nat) (t : JThread), holdBelow[i]? = some t → Rising (fun i => i + 1) holdBelow.length i [] [] t := by
  intro i t ht
  match i with
  | 0 =>
    cases ht
    exact .start (by decide) (by decide) (.lock (by simp) (by decide) (.join (by simp) (by decide) (by decide) (by simp)
      (.unlock (by simp) .done)))
  | 1 => cases ht; exact .lock (by simp) (by decide) (.unlock (by simp) .done)
  | i + 2 => cases ht

end Joins

end Threads
