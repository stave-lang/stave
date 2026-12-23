import Threads.Races

open Model

namespace Threads

section Lock

inductive LThread where
  | done
  | lock (k : LThread)
  | unlock (k : LThread)
  | read (p : Ptr) (k : Nat → LThread)
  | write (p : Ptr) (v : Nat) (k : LThread)

structure LState where
  mem : Mem
  holder : Option Nat
  threads : List LThread

inductive LTurn : LState → LState → Prop
  | lock {s : LState} {i k} : s.threads[i]? = some (.lock k) → s.holder = none →
      LTurn s { s with holder := some i, threads := s.threads.set i k }
  | unlock {s : LState} {i k} : s.threads[i]? = some (.unlock k) → s.holder = some i →
      LTurn s { s with holder := none, threads := s.threads.set i k }
  | read {s : LState} {i p k v m'} : s.threads[i]? = some (.read p k) → s.mem.read p = some (v, m') →
      LTurn s { s with mem := m', threads := s.threads.set i (k v) }
  | write {s : LState} {i p v k m'} : s.threads[i]? = some (.write p v k) → s.mem.write p v = some m' →
      LTurn s { s with mem := m', threads := s.threads.set i k }

inductive LTurns : LState → LState → Prop
  | refl {s} : LTurns s s
  | step {s t u} : LTurns s t → LTurn t u → LTurns s u

inductive Guarded (data : Region) : Bool → LThread → Prop
  | done : Guarded data false .done
  | lock {k} : Guarded data true k → Guarded data false (.lock k)
  | unlock {k} : Guarded data false k → Guarded data true (.unlock k)
  | read {p k} : data.has p → (∀ v, Guarded data true (k v)) → Guarded data true (.read p k)
  | write {p v k} : data.has p → Guarded data true k → Guarded data true (.write p v k)

def lnext : LThread → Option (Ptr × Kind)
  | .read p _ => some (p, .read)
  | .write p _ _ => some (p, .write)
  | _ => none

structure Desk where
  mem : Mem
  holder : Option Nat

inductive LMove : Nat → LThread → Desk → LThread → Desk → Prop
  | lock {i k d} : d.holder = none → LMove i (.lock k) d k ⟨d.mem, some i⟩
  | unlock {i k d} : d.holder = some i → LMove i (.unlock k) d k ⟨d.mem, none⟩
  | read {i p k v m'} {d : Desk} : d.mem.read p = some (v, m') → LMove i (.read p k) d (k v) ⟨m', d.holder⟩
  | write {i p v k m'} {d : Desk} : d.mem.write p v = some m' → LMove i (.write p v k) d k ⟨m', d.holder⟩

instance : Program LThread Desk := ⟨.done, lnext, LMove⟩

abbrev LRacy (ts : List LThread) : Prop := Racy ts

theorem desk_turn {d d' : Desk} {ts ts' : List LThread} (h : Turn d ts d' ts') : LTurn ⟨d.mem, d.holder, ts⟩ ⟨d'.mem, d'.holder, ts'⟩ := by
  cases h with
  | go ht hm =>
    cases hm with
    | lock hf => exact .lock (s := ⟨d.mem, d.holder, ts⟩) ht hf
    | unlock hf => exact .unlock (s := ⟨d.mem, d.holder, ts⟩) ht hf
    | read hm => exact .read (s := ⟨d.mem, d.holder, ts⟩) ht hm
    | write hm => exact .write (s := ⟨d.mem, d.holder, ts⟩) ht hm

theorem desk_turns {d d' : Desk} {ts ts' : List LThread} (h : Turns d ts d' ts') : LTurns ⟨d.mem, d.holder, ts⟩ ⟨d'.mem, d'.holder, ts'⟩ := by
  induction h with
  | refl => exact .refl
  | step _ hs ih => exact .step ih (desk_turn hs)

def LThread.inside (data : Region) (holder : Option Nat) (i : Nat) (t : LThread) : Prop :=
  Guarded data (decide (holder = some i)) t

theorem LThread.inside_free {data : Region} {i : Nat} {t : LThread} :
    t.inside data none i ↔ Guarded data false t := by simp [LThread.inside]

theorem LThread.inside_held {data : Region} {i : Nat} {t : LThread} :
    t.inside data (some i) i ↔ Guarded data true t := by simp [LThread.inside]

theorem LThread.inside_other {data : Region} {i j : Nat} {t : LThread} (h : j ≠ i) :
    t.inside data (some i) j ↔ Guarded data false t := by simp [LThread.inside, h.symm]

theorem guarded_access {data : Region} {holder : Option Nat} {i : Nat} {t : LThread} {p : Ptr} {k : Kind}
    (h : t.inside data holder i) (hn : lnext t = some (p, k)) : holder = some i ∧ data.has p := by
  unfold LThread.inside at h
  generalize hb : decide (holder = some i) = b at h
  cases h with
  | done => cases hn
  | lock _ => cases hn
  | unlock _ => cases hn
  | read hp _ => cases hn; exact ⟨of_decide_eq_true hb, hp⟩
  | write hp _ => cases hn; exact ⟨of_decide_eq_true hb, hp⟩

theorem unlock_holds {data : Region} {holder : Option Nat} {i : Nat} {k : LThread} (h : LThread.inside data holder i (.unlock k)) :
    holder = some i := by
  unfold LThread.inside at h
  generalize hb : decide (holder = some i) = b at h
  cases h with
  | unlock _ => exact of_decide_eq_true hb

structure Held (data : Region) (s : LState) : Prop where
  inside : ∀ (i : Nat) (t : LThread), s.threads[i]? = some t → t.inside data s.holder i
  present : ∀ i, s.holder = some i → ∃ t, s.threads[i]? = some t

theorem Held.start {data : Region} {s : LState} (h : ∀ t ∈ s.threads, Guarded data false t) (h₀ : s.holder = none) :
    Held data s := by
  refine ⟨fun i t ht => ?_, fun i hi => ?_⟩
  · rw [h₀, LThread.inside_free]; exact h t (mem_of_at ht)
  · rw [h₀] at hi; cases hi

theorem present_set {l : List LThread} {i j : Nat} {t : LThread} (h : ∃ u, l[j]? = some u) :
    ∃ u, (l.set i t)[j]? = some u := by
  obtain ⟨u, hu⟩ := h
  have := (List.getElem?_eq_some_iff.mp hu).1
  exact ⟨(l.set i t)[j]'(by simpa using this), List.getElem?_eq_getElem _⟩

theorem Held.turn {data : Region} {s s' : LState} (h : Held data s) (hr : LTurn s s') : Held data s' := by
  cases hr with
  | @lock i k ht hf =>
    refine ⟨fun j t hj => ?_, fun j hj => ?_⟩
    · have hi := h.inside i _ ht
      rw [hf, LThread.inside_free] at hi
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
      · refine LThread.inside_held.mpr ?_
        cases hi with
        | lock hk => exact hk
      · refine (LThread.inside_other hne).mpr ?_
        have := h.inside j t hj
        rwa [hf, LThread.inside_free] at this
    · cases hj; exact ⟨k, set_at_self ht⟩
  | @unlock i k ht hf =>
    refine ⟨fun j t hj => ?_, fun j hj => by cases hj⟩
    refine LThread.inside_free.mpr ?_
    rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
    · have hi := h.inside _ _ ht
      rw [hf, LThread.inside_held] at hi
      cases hi with
      | unlock hk => exact hk
    · have := h.inside j t hj
      rwa [hf, LThread.inside_other hne] at this
  | @read i p k v m' ht hm =>
    have hi := h.inside i _ ht
    have hh := (guarded_access hi rfl).1
    refine ⟨fun j t hj => ?_, fun j hj => present_set (h.present j hj)⟩
    rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
    · rw [hh, LThread.inside_held] at hi
      refine (congrArg (fun x => LThread.inside data x _ _) hh).mpr (LThread.inside_held.mpr ?_)
      cases hi with
      | read _ hk => exact hk v
    · exact h.inside j t hj
  | @write i p v k m' ht hm =>
    have hi := h.inside i _ ht
    have hh := (guarded_access hi rfl).1
    refine ⟨fun j t hj => ?_, fun j hj => present_set (h.present j hj)⟩
    rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
    · rw [hh, LThread.inside_held] at hi
      refine (congrArg (fun x => LThread.inside data x _ _) hh).mpr (LThread.inside_held.mpr ?_)
      cases hi with
      | write _ hk => exact hk
    · exact h.inside j t hj

theorem Held.turns {data : Region} {s s' : LState} (h : Held data s) (hr : LTurns s s') : Held data s' := by
  induction hr with
  | refl => exact h
  | step _ ht ih => exact ih.turn ht

theorem locked_never_races {s s' : LState} {data : Region} (h : ∀ t ∈ s.threads, Guarded data false t)
    (h₀ : s.holder = none) (hr : LTurns s s') : ¬ LRacy s'.threads := by
  rintro ⟨i, j, t, u, p, q, k, l, hne, hi, hj, hp, hq, _⟩
  have h' := (Held.start h h₀).turns hr
  have h1 := (guarded_access (h'.inside i t hi) hp).1
  have h2 := (guarded_access (h'.inside j u hj) hq).1
  rw [h1] at h2
  exact hne (Option.some.inj h2)

theorem Held.ready {data : Region} {s s' : LState} (h : Held data s) (hd : data.Ready s.mem ∧ data.Filled s.mem) (hr : LTurn s s') :
    data.Ready s'.mem ∧ data.Filled s'.mem := by
  cases hr with
  | lock _ _ => exact hd
  | unlock _ _ => exact hd
  | read ht hm =>
    have hp := (guarded_access (h.inside _ _ ht) rfl).2
    exact ⟨ready_read hd.1 hm (fun _ => by rw [hp.2.1]; exact Above.refl _), filled_read hd.2 hm⟩
  | write ht hm =>
    have hp := (guarded_access (h.inside _ _ ht) rfl).2
    exact ⟨ready_write hd.1 hm (fun _ => by rw [hp.2.1]; exact Above.refl _), filled_write hd.2 hm⟩

theorem Held.readies {data : Region} {s s' : LState} (h : Held data s) (hd : data.Ready s.mem ∧ data.Filled s.mem) (hr : LTurns s s') :
    data.Ready s'.mem ∧ data.Filled s'.mem := by
  induction hr with
  | refl => exact hd
  | step hr₁ ht ih => exact (h.turns hr₁).ready ih ht

theorem locked_never_fails {s s' : LState} {data : Region} (h : ∀ t ∈ s.threads, Guarded data false t)
    (h₀ : s.holder = none) (hd : data.Ready s.mem) (hf : data.Filled s.mem) (hr : LTurns s s') {i : Nat} {p : Ptr} :
    (∀ k, s'.threads[i]? = some (.read p k) → (s'.mem.read p).isSome) ∧
    (∀ v k, s'.threads[i]? = some (.write p v k) → (s'.mem.write p v).isSome) := by
  have h' := (Held.start h h₀).turns hr
  have hd' := (Held.start h h₀).readies ⟨hd, hf⟩ hr
  refine ⟨fun k ht => ?_, fun v k ht => ?_⟩
  · obtain ⟨v, m', hm⟩ := filled_reads hd'.1 hd'.2 (guarded_access (h'.inside i _ ht) rfl).2
    rw [hm]; rfl
  · obtain ⟨m', hm⟩ := ready_writes hd'.1 (guarded_access (h'.inside i _ ht) rfl).2 v
    rw [hm]; rfl

theorem lock_free_or_moving {s s' : LState} {data : Region} (h : ∀ t ∈ s.threads, Guarded data false t)
    (h₀ : s.holder = none) (hd : data.Ready s.mem) (hf : data.Filled s.mem) (hr : LTurns s s') (hn : ∃ t ∈ s'.threads, t ≠ .done) :
    ∃ s'', LTurn s' s'' := by
  have h' := (Held.start h h₀).turns hr
  have hd' := (Held.start h h₀).readies ⟨hd, hf⟩ hr
  cases hh : s'.holder with
  | none =>
    obtain ⟨t, ht, hne⟩ := hn
    obtain ⟨i, hi⟩ := at_of_mem ht
    have hg := h'.inside i t hi
    rw [hh, LThread.inside_free] at hg
    cases hg with
    | done => exact absurd rfl hne
    | lock _ => exact ⟨_, .lock hi hh⟩
  | some i =>
    obtain ⟨t, hi⟩ := h'.present i hh
    have hg := h'.inside i t hi
    rw [hh, LThread.inside_held] at hg
    cases hg with
    | unlock _ => exact ⟨_, .unlock hi hh⟩
    | read hp _ =>
      obtain ⟨v, m', hm⟩ := filled_reads hd'.1 hd'.2 hp
      exact ⟨_, .read hi hm⟩
    | write hp _ =>
      obtain ⟨m', hm⟩ := ready_writes hd'.1 hp _
      exact ⟨_, .write hi hm⟩

def mutexMem : Mem := ⟨[⟨true, [⟨some 0, [([0], .active)]⟩, ⟨some 0, [([0], .active)]⟩]⟩], 1⟩

def mutexData : Region := ⟨0, 0, 2, [0]⟩

theorem unlocked_access_races : ∃ (s : LState) (data : Region), data.Ready s.mem ∧ LRacy s.threads := by
  refine ⟨⟨mutexMem, none, [.write ⟨0, 0, [0]⟩ 1 .done, .read ⟨0, 0, [0]⟩ (fun _ => .done)]⟩, mutexData,
    ready_of_check (by decide), ?_⟩
  exact ⟨0, 1, _, _, _, _, _, _, by decide, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩

inductive Keeps (data : Region) (inv : Vals → Prop) : Option Vals → LThread → Prop
  | done : Keeps data inv none .done
  | lock {k} : (∀ f, inv f → Keeps data inv (some f) k) → Keeps data inv none (.lock k)
  | unlock {f k} : inv f → Keeps data inv none k → Keeps data inv (some f) (.unlock k)
  | read {f p k v} : data.has p → f p.block p.off = some v → Keeps data inv (some f) (k v) →
      Keeps data inv (some f) (.read p k)
  | write {f p v k} : data.has p → Keeps data inv (some (put f p v)) k → Keeps data inv (some f) (.write p v k)

structure Kept (data : Region) (inv : Vals → Prop) (s : LState) : Prop where
  free : s.holder = none → inv s.mem.valAt
  keeps : ∀ (i : Nat) (t : LThread), s.threads[i]? = some t →
    Keeps data inv (if s.holder = some i then some s.mem.valAt else none) t

theorem kept_access {data : Region} {inv : Vals → Prop} {holder : Option Nat} {f : Vals} {i : Nat} {t : LThread}
    {p : Ptr} {k : Kind} (h : Keeps data inv (if holder = some i then some f else none) t) (hn : lnext t = some (p, k)) :
    holder = some i := by
  by_cases e : holder = some i
  · exact e
  · rw [ite_eq_right e] at h
    cases h <;> cases hn

theorem Kept.turn {data : Region} {inv : Vals → Prop} {s s' : LState} (h : Kept data inv s) (hr : LTurn s s') :
    Kept data inv s' := by
  cases hr with
  | @lock i k ht hf =>
    refine ⟨fun g => (by cases g), fun j t hj => ?_⟩
    have hi := h.keeps i _ ht
    rw [hf] at hi
    rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
    · simp only [ite_true]
      cases hi with
      | lock hk => exact hk _ (h.free hf)
    · have := h.keeps j t hj
      rw [hf] at this
      simpa [hne.symm] using this
  | @unlock i k ht hf =>
    have hi := h.keeps i _ ht
    rw [hf] at hi
    simp only [ite_true] at hi
    cases hi with
    | unlock hv hk =>
      refine ⟨fun _ => hv, fun j t hj => ?_⟩
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
      · exact hk
      · have := h.keeps j t hj
        rw [hf] at this
        simpa [hne.symm] using this
  | @read i p k v m' ht hm =>
    have hi := h.keeps i _ ht
    have hh := kept_access hi rfl
    refine ⟨fun g => (by rw [hh] at g; cases g), fun j t hj => ?_⟩
    simp only [read_vals hm]
    rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
    · rw [ite_eq_left hh] at hi ⊢
      cases hi with
      | read _ hv hk => rw [read_gives hm] at hv; cases hv; exact hk
    · exact h.keeps j t hj
  | @write i p v k m' ht hm =>
    have hi := h.keeps i _ ht
    have hh := kept_access hi rfl
    refine ⟨fun g => (by rw [hh] at g; cases g), fun j t hj => ?_⟩
    simp only [write_vals hm]
    rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
    · rw [ite_eq_left hh] at hi ⊢
      cases hi with
      | write _ hk => exact hk
    · have := h.keeps j t hj
      rw [hh] at this ⊢
      simpa [hne.symm] using this

theorem invariant_when_free {s s' : LState} {data : Region} {inv : Vals → Prop} (h : ∀ t ∈ s.threads, Keeps data inv none t)
    (h₀ : s.holder = none) (hi : inv s.mem.valAt) (hr : LTurns s s') (hf : s'.holder = none) : inv s'.mem.valAt := by
  have h' : Kept data inv s' := by
    clear hf
    induction hr with
    | refl => exact ⟨fun _ => hi, fun i t ht => by rw [h₀]; exact h t (mem_of_at ht)⟩
    | step _ ht ih => exact ih.turn ht
  exact h'.free hf

def bothPlusOne : LThread :=
  .lock (.read ⟨0, 0, [0]⟩ fun a => .write ⟨0, 0, [0]⟩ (a + 1) (.read ⟨0, 1, [0]⟩ fun b => .write ⟨0, 1, [0]⟩ (b + 1) (.unlock .done)))

def onlyFirst : LThread := .lock (.read ⟨0, 0, [0]⟩ fun a => .write ⟨0, 0, [0]⟩ (a + 1) (.unlock .done))

def samePair (f : Vals) : Prop := ∃ v, f 0 0 = some v ∧ f 0 1 = some v

theorem in_mutex (o : Nat) (h : o < 2) : mutexData.has ⟨0, o, [0]⟩ := ⟨rfl, rfl, Nat.zero_le _, h⟩

theorem bothPlusOne_guarded : Guarded mutexData false bothPlusOne :=
  .lock (.read (in_mutex 0 (by decide)) fun _ => .write (in_mutex 0 (by decide)) (.read (in_mutex 1 (by decide)) fun _ =>
    .write (in_mutex 1 (by decide)) (.unlock .done)))

theorem bothPlusOne_keeps : Keeps mutexData samePair none bothPlusOne := by
  refine .lock fun f ⟨v, h1, h2⟩ => ?_
  refine .read (in_mutex 0 (by decide)) h1 (.write (in_mutex 0 (by decide)) ?_)
  refine .read (v := v) (in_mutex 1 (by decide)) (by simpa [put] using h2) (.write (in_mutex 1 (by decide)) ?_)
  exact .unlock ⟨v + 1, by simp [put], by simp [put]⟩ .done

theorem pair_stays_equal {n : Nat} {s : LState} (hr : LTurns ⟨mutexMem, none, List.replicate n bothPlusOne⟩ s)
    (hf : s.holder = none) : samePair s.mem.valAt := by
  refine invariant_when_free (data := mutexData) (fun t ht => ?_) rfl ⟨0, rfl, rfl⟩ hr hf
  rw [List.eq_of_mem_replicate ht]
  exact bothPlusOne_keeps

theorem onlyFirst_refused : ¬ Keeps mutexData samePair none onlyFirst := by
  intro h
  cases h with
  | lock h =>
    have := h (fun _ _ => some 0) ⟨0, rfl, rfl⟩
    cases this with
    | read _ hv h =>
      cases hv
      cases h with
      | write _ h =>
        cases h with
        | unlock h _ =>
          obtain ⟨v, h1, h2⟩ := h
          simp [put] at h1 h2
          omega

end Lock

end Threads
