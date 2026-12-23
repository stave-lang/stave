import Threads.Lock

open Model

namespace Threads

section Futex

inductive FThread where
  | run (t : LThread)
  | swap (k : LThread)
  | wait (k : LThread)
  | asleep (k : LThread)
  | wake (k : LThread)

structure FState where
  mem : Mem
  word : Nat
  threads : List FThread

inductive FTurn : FState → FState → Prop
  | cas_free {s : FState} {i k} : s.threads[i]? = some (.run (.lock k)) → s.word = 0 →
      FTurn s { s with word := 1, threads := s.threads.set i (.run k) }
  | cas_held {s : FState} {i k} : s.threads[i]? = some (.run (.lock k)) → s.word ≠ 0 → s.word ≠ 2 →
      FTurn s { s with threads := s.threads.set i (.swap k) }
  | cas_busy {s : FState} {i k} : s.threads[i]? = some (.run (.lock k)) → s.word = 2 →
      FTurn s { s with threads := s.threads.set i (.wait k) }
  | swap_free {s : FState} {i k} : s.threads[i]? = some (.swap k) → s.word = 0 →
      FTurn s { s with word := 2, threads := s.threads.set i (.run k) }
  | swap_held {s : FState} {i k} : s.threads[i]? = some (.swap k) → s.word ≠ 0 →
      FTurn s { s with word := 2, threads := s.threads.set i (.wait k) }
  | sleep {s : FState} {i k} : s.threads[i]? = some (.wait k) → s.word = 2 →
      FTurn s { s with threads := s.threads.set i (.asleep k) }
  | no_sleep {s : FState} {i k} : s.threads[i]? = some (.wait k) → s.word ≠ 2 →
      FTurn s { s with threads := s.threads.set i (.swap k) }
  | unlock_quiet {s : FState} {i k} : s.threads[i]? = some (.run (.unlock k)) → s.word ≠ 2 →
      FTurn s { s with word := 0, threads := s.threads.set i (.run k) }
  | unlock_wake {s : FState} {i k} : s.threads[i]? = some (.run (.unlock k)) → s.word = 2 →
      FTurn s { s with word := 0, threads := s.threads.set i (.wake k) }
  | wake_one {s : FState} {i j k k'} : s.threads[i]? = some (.wake k) → s.threads[j]? = some (.asleep k') →
      FTurn s { s with threads := (s.threads.set i (.run k)).set j (.swap k') }
  | wake_none {s : FState} {i k} : s.threads[i]? = some (.wake k) → (∀ k', .asleep k' ∉ s.threads) →
      FTurn s { s with threads := s.threads.set i (.run k) }
  | read {s : FState} {i p k v m'} : s.threads[i]? = some (.run (.read p k)) → s.mem.read p = some (v, m') →
      FTurn s { s with mem := m', threads := s.threads.set i (.run (k v)) }
  | write {s : FState} {i p v k m'} : s.threads[i]? = some (.run (.write p v k)) → s.mem.write p v = some m' →
      FTurn s { s with mem := m', threads := s.threads.set i (.run k) }

inductive Doze : FState → FState → Prop
  | mk {s : FState} {i k} : s.threads[i]? = some (.asleep k) → Doze s { s with threads := s.threads.set i (.swap k) }

inductive FTurns : FState → FState → Prop
  | refl {s} : FTurns s s
  | step {s t u} : FTurns s t → FTurn t u → FTurns s u
  | doze {s t u} : FTurns s t → Doze t u → FTurns s u

def FThread.means : FThread → LThread
  | .run t => t
  | .swap k => .lock k
  | .wait k => .lock k
  | .asleep k => .lock k
  | .wake k => k

def fnext : FThread → Option (Ptr × Kind)
  | .run t => lnext t
  | _ => none

def FRacy (ts : List FThread) : Prop := ∃ (i j : Nat) (t u : FThread) (p q : Ptr) (k l : Kind), i ≠ j ∧
  ts[i]? = some t ∧ ts[j]? = some u ∧ fnext t = some (p, k) ∧ fnext u = some (q, l) ∧ p.block = q.block ∧ p.off = q.off ∧ (k = .write ∨ l = .write)

structure Same (s : FState) (l : LState) : Prop where
  mem : l.mem = s.mem
  threads : l.threads = s.threads.map FThread.means
  word : s.word = 0 ↔ l.holder = none

theorem LTurns.one {s t : LState} (h : LTurn s t) : LTurns s t := .step .refl h

theorem LTurns.trans {s t u : LState} (h : LTurns s t) (h' : LTurns t u) : LTurns s u := by
  induction h' with
  | refl => exact h
  | step _ hs ih => exact .step ih hs

theorem Same.at {s : FState} {l : LState} (h : Same s l) {i : Nat} {t : FThread} (ht : s.threads[i]? = some t) :
    l.threads[i]? = some t.means := by rw [h.threads, List.getElem?_map, ht]; rfl

theorem set_means_same {ts : List FThread} {i : Nat} {t u : FThread} (ht : ts[i]? = some t) (hu : u.means = t.means) :
    (ts.set i u).map FThread.means = ts.map FThread.means := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map]
  by_cases e : j = i
  · subst e; rw [set_at_self ht, ht]; simp [hu]
  · rw [set_at_other e]

theorem Same.quiet {s : FState} {l : LState} (h : Same s l) {i : Nat} {t u : FThread} {w : Nat} (ht : s.threads[i]? = some t)
    (hu : u.means = t.means) (hw : w = 0 ↔ s.word = 0) : Same { s with word := w, threads := s.threads.set i u } l :=
  ⟨h.mem, by rw [h.threads]; exact (set_means_same ht hu).symm, hw.trans h.word⟩

theorem futex_turn {data : Region} {s s' : FState} {l : LState} (h : Same s l) (hl : Held data l) (hr : FTurn s s') :
    ∃ l', LTurns l l' ∧ Same s' l' := by
  have hset : ∀ {i : Nat} {k : LThread}, l.threads.set i k = (s.threads.set i (.run k)).map FThread.means := by
    intro i k; rw [h.threads, List.map_set]; rfl
  cases hr with
  | cas_free ht hw => exact ⟨_, .one (.lock (h.at ht) (h.word.mp hw)), h.mem, hset, by simp⟩
  | cas_held ht _ _ => exact ⟨l, .refl, h.quiet ht rfl .rfl⟩
  | cas_busy ht _ => exact ⟨l, .refl, h.quiet ht rfl .rfl⟩
  | swap_free ht hw => exact ⟨_, .one (.lock (h.at ht) (h.word.mp hw)), h.mem, hset, by simp⟩
  | swap_held ht hw => exact ⟨l, .refl, h.quiet ht rfl (by simp [hw])⟩
  | sleep ht _ => exact ⟨l, .refl, h.quiet ht rfl .rfl⟩
  | no_sleep ht _ => exact ⟨l, .refl, h.quiet ht rfl .rfl⟩
  | unlock_quiet ht _ =>
    have hh := (unlock_holds (hl.inside _ _ (h.at ht)))
    exact ⟨_, .one (.unlock (h.at ht) hh), h.mem, hset, by simp⟩
  | unlock_wake ht _ =>
    have hh := (unlock_holds (hl.inside _ _ (h.at ht)))
    exact ⟨_, .one (.unlock (h.at ht) hh), h.mem, by rw [h.threads, List.map_set]; rfl, by simp⟩
  | @wake_one i j k k' ht hj =>
    have hne : j ≠ i := by rintro rfl; rw [ht] at hj; cases hj
    refine ⟨l, .refl, h.mem, ?_, h.word⟩
    have h1 := set_means_same (u := .swap k') ((set_at_other (b := .run k) hne).trans hj) rfl
    exact h.threads.trans ((set_means_same (u := .run k) ht rfl).symm.trans h1.symm)
  | wake_none ht _ => exact ⟨l, .refl, h.quiet ht rfl .rfl⟩
  | read ht hm => exact ⟨_, .one (.read (h.at ht) (by rw [h.mem]; exact hm)), rfl, hset, h.word⟩
  | write ht hm => exact ⟨_, .one (.write (h.at ht) (by rw [h.mem]; exact hm)), rfl, hset, h.word⟩

theorem futex_refines {data : Region} {m : Mem} {ts : List LThread} {s : FState} (h : ∀ t ∈ ts, Guarded data false t)
    (hr : FTurns ⟨m, 0, ts.map .run⟩ s) : ∃ l, LTurns ⟨m, none, ts⟩ l ∧ Same s l := by
  induction hr with
  | refl => exact ⟨_, .refl, rfl, by simp [Function.comp_def, FThread.means], by simp⟩
  | step _ hs ih =>
    obtain ⟨l, h1, h2⟩ := ih
    obtain ⟨l', h3, h4⟩ := futex_turn h2 ((Held.start h rfl).turns h1) hs
    exact ⟨l', h1.trans h3, h4⟩
  | doze _ hs ih =>
    obtain ⟨l, h1, h2⟩ := ih
    cases hs with
    | mk ht => exact ⟨l, h1, h2.quiet ht rfl .rfl⟩

theorem futex_never_races {data : Region} {m : Mem} {ts : List LThread} {s : FState} (h : ∀ t ∈ ts, Guarded data false t)
    (hr : FTurns ⟨m, 0, ts.map .run⟩ s) : ¬ FRacy s.threads := by
  obtain ⟨l, h1, h2⟩ := futex_refines h hr
  rintro ⟨i, j, t, u, p, q, k, k', hne, hi, hj, hp, hq, hrest⟩
  have hn : ∀ {t : FThread} {x : Ptr × Kind}, fnext t = some x → lnext t.means = some x := by
    intro t x ht
    cases t <;> first | exact ht | cases ht
  exact locked_never_races h rfl h1 ⟨i, j, _, _, p, q, k, k', hne, h2.at hi, h2.at hj, hn hp, hn hq, hrest⟩

theorem futex_invariant_when_free {data : Region} {inv : Vals → Prop} {m : Mem} {ts : List LThread} {s : FState}
    (h : ∀ t ∈ ts, Guarded data false t) (hk : ∀ t ∈ ts, Keeps data inv none t) (hi : inv m.valAt)
    (hr : FTurns ⟨m, 0, ts.map .run⟩ s) (hw : s.word = 0) : inv s.mem.valAt := by
  obtain ⟨l, h1, h2⟩ := futex_refines h hr
  rw [← h2.mem]
  exact invariant_when_free (s := ⟨m, none, ts⟩) hk rfl hi h1 (h2.word.mp hw)

def Roused (s : FState) : Prop :=
  (∃ k, .asleep k ∈ s.threads) → s.word = 2 ∨ (∃ k, .wake k ∈ s.threads) ∨ ∃ k, .swap k ∈ s.threads

theorem mem_set_other {ts : List FThread} {i : Nat} {t u x : FThread} (ht : ts[i]? = some t) (hx : x ∈ ts) (hne : x ≠ t) :
    x ∈ ts.set i u := by
  obtain ⟨j, hj⟩ := at_of_mem hx
  have : j ≠ i := by rintro rfl; rw [ht] at hj; cases hj; exact hne rfl
  exact mem_of_at ((set_at_other this).trans hj)

theorem mem_set_self {ts : List FThread} {i : Nat} {t u : FThread} (ht : ts[i]? = some t) : u ∈ ts.set i u :=
  mem_of_at (set_at_self ht)

theorem Roused.pass {s : FState} (h : Roused s) {i : Nat} {t u : FThread} {w : Nat} {m : Mem} (ht : s.threads[i]? = some t)
    (hu : ∀ k, u ≠ .asleep k) (hs : ∀ k, t ≠ .swap k) (hk : ∀ k, t ≠ .wake k) (hw : s.word = 2 → w = 2) :
    Roused ⟨m, w, s.threads.set i u⟩ := by
  rintro ⟨k, hm⟩
  rcases List.mem_or_eq_of_mem_set hm with hm | e
  · rcases h ⟨k, hm⟩ with h | ⟨k', h⟩ | ⟨k', h⟩
    · exact .inl (hw h)
    · exact .inr (.inl ⟨k', mem_set_other ht h (fun e => hk k' e.symm)⟩)
    · exact .inr (.inr ⟨k', mem_set_other ht h (fun e => hs k' e.symm)⟩)
  · exact absurd e.symm (hu k)

theorem Roused.turn {s s' : FState} (h : Roused s) (hr : FTurn s s') : Roused s' := by
  cases hr with
  | cas_free ht hw => exact h.pass ht (by simp) (by simp) (by simp) (by simp [hw])
  | cas_held ht _ _ => exact fun _ => .inr (.inr ⟨_, mem_set_self ht⟩)
  | cas_busy ht hw => exact fun _ => .inl hw
  | swap_free ht _ => exact fun _ => .inl rfl
  | swap_held ht _ => exact fun _ => .inl rfl
  | sleep ht hw => exact fun _ => .inl hw
  | no_sleep ht _ => exact fun _ => .inr (.inr ⟨_, mem_set_self ht⟩)
  | unlock_quiet ht hw => exact h.pass ht (by simp) (by simp) (by simp) (fun e => absurd e hw)
  | unlock_wake ht _ => exact fun _ => .inr (.inl ⟨_, mem_set_self ht⟩)
  | wake_one ht hj =>
    refine fun _ => .inr (.inr ⟨_, mem_of_at (List.getElem?_set_self ?_)⟩)
    rw [List.length_set]; exact (List.getElem?_eq_some_iff.mp hj).1
  | wake_none ht hn =>
    rintro ⟨k, hm⟩
    rcases List.mem_or_eq_of_mem_set hm with hm | e
    · exact absurd hm (hn k)
    · cases e
  | read ht _ => exact h.pass ht (by simp) (by simp) (by simp) id
  | write ht _ => exact h.pass ht (by simp) (by simp) (by simp) id

theorem futex_roused {m : Mem} {ts : List LThread} {s : FState} (hr : FTurns ⟨m, 0, ts.map .run⟩ s) : Roused s := by
  induction hr with
  | refl =>
    rintro ⟨k, hm⟩
    obtain ⟨_, _, e⟩ := List.mem_map.mp hm
    cases e
  | step _ hs ih => exact ih.turn hs
  | doze _ hs _ =>
    cases hs with
    | mk ht => exact fun _ => .inr (.inr ⟨_, mem_set_self ht⟩)

theorem futex_never_stuck {data : Region} {m : Mem} {ts : List LThread} {s : FState} (h : ∀ t ∈ ts, Guarded data false t)
    (hd : data.Ready m) (hf : data.Filled m) (hr : FTurns ⟨m, 0, ts.map .run⟩ s) (hn : ∃ t ∈ s.threads, t ≠ .run .done) : ∃ s', FTurn s s' := by
  obtain ⟨l, h1, h2⟩ := futex_refines h hr
  have hl := (Held.start (s := ⟨m, none, ts⟩) h rfl).turns h1
  have hready := (Held.start (s := ⟨m, none, ts⟩) h rfl).readies ⟨hd, hf⟩ h1
  rw [h2.mem] at hready
  have hgo : ∀ {i : Nat} {t : FThread}, s.threads[i]? = some t → t ≠ .run .done → (∀ k, t ≠ .asleep k) → ∃ s', FTurn s s' := by
    intro i t ht hne hna
    cases t with
    | swap k =>
      by_cases hw : s.word = 0
      · exact ⟨_, .swap_free ht hw⟩
      · exact ⟨_, .swap_held ht hw⟩
    | wait k =>
      by_cases hw : s.word = 2
      · exact ⟨_, .sleep ht hw⟩
      · exact ⟨_, .no_sleep ht hw⟩
    | asleep k => exact absurd rfl (hna k)
    | wake k =>
      by_cases ha : ∃ k', .asleep k' ∈ s.threads
      · obtain ⟨k', hk'⟩ := ha
        obtain ⟨j, hj⟩ := at_of_mem hk'
        exact ⟨_, .wake_one ht hj⟩
      · exact ⟨_, .wake_none ht (fun k' hk' => ha ⟨k', hk'⟩)⟩
    | run t =>
      cases t with
      | done => exact absurd rfl hne
      | lock k =>
        by_cases h0 : s.word = 0
        · exact ⟨_, .cas_free ht h0⟩
        · by_cases hw : s.word = 2
          · exact ⟨_, .cas_busy ht hw⟩
          · exact ⟨_, .cas_held ht h0 hw⟩
      | unlock k =>
        by_cases hw : s.word = 2
        · exact ⟨_, .unlock_wake ht hw⟩
        · exact ⟨_, .unlock_quiet ht hw⟩
      | read p k =>
        obtain ⟨v, m', hm⟩ := filled_reads hready.1 hready.2 (guarded_access (hl.inside _ _ (h2.at ht)) rfl).2
        exact ⟨_, .read ht hm⟩
      | write p v k =>
        obtain ⟨m', hm⟩ := ready_writes hready.1 (guarded_access (hl.inside _ _ (h2.at ht)) rfl).2 v
        exact ⟨_, .write ht hm⟩
  obtain ⟨t, ht, hne⟩ := hn
  obtain ⟨i, hi⟩ := at_of_mem ht
  by_cases ha : ∃ k, t = .asleep k
  · obtain ⟨k, rfl⟩ := ha
    rcases futex_roused hr ⟨k, ht⟩ with hw | ⟨k', hk'⟩ | ⟨k', hk'⟩
    · cases hh : l.holder with
      | none => rw [h2.word.mpr hh] at hw; cases hw
      | some j =>
        obtain ⟨u, hu⟩ := hl.present j hh
        have hg := hl.inside j u hu
        rw [hh, LThread.inside_held] at hg
        rw [h2.threads, List.getElem?_map] at hu
        cases hf : s.threads[j]? with
        | none => rw [hf] at hu; cases hu
        | some x =>
          rw [hf] at hu; cases hu
          exact hgo hf (fun e => by subst e; cases hg) (fun k e => by subst e; cases hg)
    · obtain ⟨j, hj⟩ := at_of_mem hk'
      exact hgo hj (by simp) (by simp)
    · obtain ⟨j, hj⟩ := at_of_mem hk'
      exact hgo hj (by simp) (by simp)
  · exact hgo hi hne (fun k e => ha ⟨k, e⟩)

def wordBlock (p q : Perm) : Mem := ⟨[⟨true, [⟨some 0, [([2, 0], q), ([1, 0], p), ([0], .active)]⟩]⟩], 3⟩

def lockWordA : Ptr := ⟨0, 0, [1, 0]⟩

def lockWordB : Ptr := ⟨0, 0, [2, 0]⟩

theorem lock_word_by_mut_refused :
    (wordBlock .reserved .reserved).accesses [.write lockWordA 1, .write lockWordB 2, .write lockWordA 0] = none := by decide

theorem lock_word_by_cell_accepted :
    ((wordBlock .cell .cell).accesses [.write lockWordA 1, .write lockWordB 2, .write lockWordA 0]).isSome = true := by decide

end Futex

end Threads
