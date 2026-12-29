namespace Core.Stream

structure Hist where
  seq : Nat
  active : Bool
deriving DecidableEq, Repr

structure Poison where
  failSeq : Nat
  untilSeq : Nat
  remaining : Nat
deriving DecidableEq, Repr

structure State where
  nextSeq : Nat
  hist : List Hist
  poison : List Poison
deriving DecidableEq, Repr

structure Record where
  refs : Nat
  freed : Bool
  frees : Nat
  locked : Bool
  state : State
deriving DecidableEq, Repr

inductive Fault where
  | usedFreed
  | freedTwice
deriving DecidableEq, Repr

def fresh : Record := ⟨1, false, 0, false, ⟨1, [], []⟩⟩

def use (r next : Record) : Except Fault Record := if r.freed then .error .usedFreed else .ok next

def free (r : Record) : Except Fault Record :=
  if r.freed then .error .freedTwice else .ok { r with freed := true, frees := r.frees + 1 }

def read (r : Record) : Except Fault Record := use r r

def retain (r : Record) : Except Fault Record := use r { r with refs := r.refs + 1 }

def release (r : Record) : Except Fault Record :=
  (use r { r with refs := r.refs - 1 }).bind fun s => if r.refs = 1 then free s else .ok s

def take (r : Record) : Except Fault Record := use r { r with locked := true }

def unlock (r : Record) : Except Fault Record := use r { r with locked := false }

def change (f : State → State) (r : Record) : Except Fault Record := use r { r with state := f r.state }

structure World where
  record : Record
  handles : Nat
  guards : Nat
deriving DecidableEq, Repr

inductive Op where
  | clone
  | drop
  | read
  | lock
  | unlock
  | change (f : State → State)

def Op.ready (w : World) : Op → Prop
  | .clone | .read => 0 < w.handles
  | .drop => w.guards < w.handles
  | .lock => 0 < w.handles ∧ w.record.locked = false
  | .unlock | .change _ => 0 < w.guards

def Op.act (w : World) : Op → Except Fault World
  | .clone => (retain w.record).map (⟨·, w.handles + 1, w.guards⟩)
  | .drop => (release w.record).map (⟨·, w.handles - 1, w.guards⟩)
  | .read => (Stream.read w.record).map (⟨·, w.handles, w.guards⟩)
  | .lock => (take w.record).map (⟨·, w.handles, w.guards + 1⟩)
  | .unlock => (Stream.unlock w.record).map (⟨·, w.handles, w.guards - 1⟩)
  | .change f => (Stream.change f w.record).map (⟨·, w.handles, w.guards⟩)

def begun : World := ⟨fresh, 1, 0⟩

inductive Run : Except Fault World → Prop
  | begin : Run (.ok begun)
  | step {w : World} (o : Op) : Run (.ok w) → o.ready w → Run (o.act w)

def Live (r : Record) (handles : Nat) : Prop :=
  r.refs = handles ∧ (r.freed = true ↔ handles = 0) ∧ r.frees = if r.freed then 1 else 0

theorem live_fresh : Live fresh 1 := by simp [Live, fresh]

theorem Live.held {r : Record} {n : Nat} (h : Live r n) (hn : 0 < n) : r.freed = false := by
  cases hf : r.freed
  · rfl
  · have := h.2.1.mp hf
    omega

theorem use_live {r s : Record} {n : Nat} (h : Live r n) (hn : 0 < n) : use r s = .ok s := by simp [use, h.held hn]

theorem retain_live {r : Record} {n : Nat} (h : Live r n) (hn : 0 < n) :
    ∃ s, retain r = .ok s ∧ Live s (n + 1) ∧ s.locked = r.locked := by
  have hf := h.held hn
  exact ⟨_, use_live h hn, ⟨by simp [h.1], by simp [hf], by simpa [hf] using h.2.2⟩, rfl⟩

theorem release_live {r : Record} {n : Nat} (h : Live r (n + 1)) :
    ∃ s, release r = .ok s ∧ Live s n ∧ s.locked = r.locked := by
  have hf := h.held (Nat.succ_pos n)
  have hr := h.1
  have hc : r.frees = 0 := by simpa [hf] using h.2.2
  by_cases h1 : n = 0
  · subst h1
    exact ⟨{ r with refs := 0, freed := true, frees := 1 }, by simp [release, use, free, hf, hr, hc, Except.bind], by simp [Live], rfl⟩
  · exact ⟨{ r with refs := n }, by simp [release, use, hf, hr, h1, Except.bind], by simp [Live, hf, hc, h1], rfl⟩

structure Good (w : World) : Prop where
  live : Live w.record w.handles
  alone : w.guards = if w.record.locked then 1 else 0
  borrows : w.guards ≤ w.handles

theorem good_begun : Good begun := ⟨live_fresh, rfl, by decide⟩

theorem act_good {w : World} {o : Op} (g : Good w) (h : o.ready w) : ∃ v, o.act w = .ok v ∧ Good v := by
  obtain ⟨live, alone, borrows⟩ := g
  obtain ⟨r, n, k⟩ := w
  cases o with
  | clone =>
    obtain ⟨s, e, hs, hl⟩ := retain_live live h
    exact ⟨⟨s, n + 1, k⟩, by simp [Op.act, e, Except.map], hs, by simpa [hl] using alone, Nat.le_succ_of_le borrows⟩
  | drop =>
    simp only [Op.ready] at h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨s, e, hs, hl⟩ := release_live live
    exact ⟨⟨s, m, k⟩, by simp [Op.act, e, Except.map], hs, by simpa [hl] using alone, by simp only; omega⟩
  | read => exact ⟨_, by simp only [Op.act, Stream.read, use_live live h, Except.map], live, alone, borrows⟩
  | lock =>
    obtain ⟨hn, hu⟩ := h
    simp only at hu hn
    have hk : k = 0 := by simpa [hu] using alone
    subst hk
    exact ⟨⟨{ r with locked := true }, n, 1⟩, by simp only [Op.act, take, use_live live hn, Except.map], live, rfl, hn⟩
  | unlock =>
    simp only [Op.ready] at h borrows alone
    have hk : k = 1 := by cases hl : r.locked <;> simp [hl] at alone <;> omega
    subst hk
    exact ⟨⟨{ r with locked := false }, n, 0⟩, by simp only [Op.act, Stream.unlock, use_live live (Nat.lt_of_lt_of_le h borrows), Except.map],
      live, rfl, Nat.zero_le _⟩
  | change f =>
    exact ⟨⟨{ r with state := f r.state }, n, k⟩, by simp only [Op.act, Stream.change, use_live live (Nat.lt_of_lt_of_le h borrows), Except.map],
      live, alone, borrows⟩

theorem run_good {x : Except Fault World} (h : Run x) : ∃ w, x = .ok w ∧ Good w := by
  induction h with
  | begin => exact ⟨_, rfl, good_begun⟩
  | step o _ hr ih =>
    obtain ⟨w, e, g⟩ := ih
    cases e
    exact act_good g hr

theorem no_run_uses_a_freed_record {x : Except Fault World} (h : Run x) : x ≠ .error .usedFreed := by
  obtain ⟨w, rfl, _⟩ := run_good h
  simp

theorem no_run_frees_a_record_twice {x : Except Fault World} (h : Run x) : x ≠ .error .freedTwice := by
  obtain ⟨w, rfl, _⟩ := run_good h
  simp

theorem a_record_is_freed_at_most_once {w : World} (h : Run (.ok w)) : w.record.frees ≤ 1 := by
  obtain ⟨_, e, g⟩ := run_good h
  cases e
  have := g.live.2.2
  split at this <;> omega

theorem a_live_handle_reads_a_live_record {w : World} (h : Run (.ok w)) (hn : 0 < w.handles) :
    w.record.freed = false ∧ read w.record = .ok w.record := by
  obtain ⟨_, e, g⟩ := run_good h
  cases e
  exact ⟨g.live.held hn, use_live g.live hn⟩

theorem a_record_is_freed_with_its_last_handle {w : World} (h : Run (.ok w)) :
    w.record.refs = w.handles ∧ (w.record.freed = true ↔ w.handles = 0) := by
  obtain ⟨_, e, g⟩ := run_good h
  cases e
  exact ⟨g.live.1, g.live.2.1⟩

theorem one_guard_at_a_time {w : World} (h : Run (.ok w)) : w.guards ≤ 1 ∧ (w.guards = 1 ↔ w.record.locked = true) := by
  obtain ⟨_, e, g⟩ := run_good h
  cases e
  have := g.alone
  cases hl : w.record.locked <;> simp [hl] at this <;> simp [this]

theorem no_guard_lives_when_the_record_goes {w : World} (h : Run (.ok w)) (hr : Op.ready w .drop) (h1 : w.record.refs = 1) :
    w.guards = 0 ∧ w.record.locked = false := by
  obtain ⟨_, e, g⟩ := run_good h
  cases e
  have hk : w.guards = 0 := by
    have := g.live.1
    simp only [Op.ready] at hr
    omega
  refine ⟨hk, ?_⟩
  have := g.alone
  cases hl : w.record.locked <;> simp [hl] at this ⊢
  omega

def inRange (lo hi seq : Nat) : Bool := decide (lo ≤ seq ∧ seq ≤ hi)

def Poison.covers (p : Poison) (seq : Nat) : Bool := inRange p.failSeq p.untilSeq seq

def activeIn (hs : List Hist) (lo hi : Nat) : Nat := hs.countP fun h => h.active && inRange lo hi h.seq

def markRetired : List Hist → Nat → List Hist
  | [], _ => []
  | h :: rest, seq =>
      if rest.any (·.seq == seq) then h :: markRetired rest seq
      else if h.seq = seq then { h with active := false } :: rest
      else h :: rest

def lastFirst {α : Type} (l : List α) : List α :=
  match l.getLast? with
  | none => []
  | some x => x :: l.dropLast

def consume : List Poison → Nat → List Poison × Option Poison
  | [], _ => ([], none)
  | p :: rest, seq =>
      if p.covers seq then (if p.remaining > 1 then { p with remaining := p.remaining - 1 } :: rest else lastFirst rest, some p)
      else (p :: (consume rest seq).1, (consume rest seq).2)

def pushPoison (hs : List Hist) (ps : List Poison) (failSeq untilSeq : Nat) : List Poison :=
  if activeIn hs failSeq untilSeq = 0 then ps else ps ++ [⟨failSeq, untilSeq, activeIn hs failSeq untilSeq⟩]

def retire (seq : Nat) (s : State) : State :=
  { s with hist := markRetired s.hist seq, poison := (consume s.poison seq).1 }

def Apart (p q : Poison) : Prop := p.untilSeq < q.failSeq ∨ q.untilSeq < p.failSeq

structure Counted (hs : List Hist) (ps : List Poison) : Prop where
  numbered : (hs.map (·.seq)).Nodup
  apart : ps.Pairwise Apart
  counts : ∀ p ∈ ps, 0 < p.remaining ∧ p.remaining = activeIn hs p.failSeq p.untilSeq

theorem lastFirst_perm {α : Type} (l : List α) : (lastFirst l).Perm l := by
  unfold lastFirst
  cases h : l.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp h]
  | some x =>
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
    simpa using (List.perm_append_singleton x ys).symm

theorem apart_symm {p q : Poison} (h : Apart p q) : Apart q p := h.symm

theorem apart_covers {p q : Poison} {seq : Nat} (h : Apart p q) (hp : p.covers seq = true) : q.covers seq = false := by
  simp only [Poison.covers, inRange, decide_eq_true_eq, decide_eq_false_iff_not] at hp ⊢
  rcases h with h | h <;> omega

theorem markRetired_seqs (hs : List Hist) (seq : Nat) : (markRetired hs seq).map (·.seq) = hs.map (·.seq) := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
    unfold markRetired
    split
    · simp [ih]
    · split <;> simp

theorem markRetired_none {hs : List Hist} {seq : Nat} (h : seq ∉ hs.map (·.seq)) : markRetired hs seq = hs := by
  cases hs with
  | nil => rfl
  | cons x rest =>
    simp only [List.map_cons, List.mem_cons, not_or, List.mem_map, not_exists, not_and] at h
    unfold markRetired
    rw [ite_eq_right (by simpa using h.2), ite_eq_right fun e => h.1 e.symm]

theorem activeIn_retired {hs : List Hist} {lo hi seq : Nat} (hn : (hs.map (·.seq)).Nodup) (ha : ⟨seq, true⟩ ∈ hs) :
    activeIn (markRetired hs seq) lo hi + (if inRange lo hi seq then 1 else 0) = activeIn hs lo hi := by
  induction hs with
  | nil => cases ha
  | cons h rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    unfold markRetired
    rcases List.mem_cons.mp ha with rfl | hm
    · have : rest.any (·.seq == seq) = false := by simpa using hn.1
      simp only [this, Bool.false_eq_true, ite_false, ite_true, activeIn, List.countP_cons, Bool.false_and, Bool.true_and, Nat.add_zero]
    · have : rest.any (·.seq == seq) = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
      have := ih hn.2 hm
      simp only [*, ite_true, activeIn, List.countP_cons] at this ⊢
      omega

theorem consume_apart {ps : List Poison} {seq : Nat} (h : ps.Pairwise Apart) :
    (consume ps seq = (ps, none) ∧ ∀ q ∈ ps, q.covers seq = false) ∨
    ∃ p ∈ ps, p.covers seq = true ∧ (consume ps seq).2 = some p ∧
      ∃ others, (∀ q ∈ others, q ∈ ps ∧ q.covers seq = false) ∧ (p :: others).Perm ps ∧
      (consume ps seq).1.Perm (if p.remaining > 1 then { p with remaining := p.remaining - 1 } :: others else others) := by
  induction ps with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons x rest ih =>
    obtain ⟨hx, hrest⟩ := List.pairwise_cons.mp h
    unfold consume
    cases hc : x.covers seq
    · rcases ih hrest with ⟨e, hn⟩ | ⟨p, hp, hpc, he, others, ho, hperm, hres⟩
      · exact .inl ⟨by simp [e], by simpa [hc] using hn⟩
      · refine .inr ⟨p, .tail _ hp, hpc, by simpa using he, x :: others, ?_, (List.Perm.swap x p others).trans (hperm.cons x), ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨.head _, hc⟩
          · exact ⟨.tail _ (ho q hq).1, (ho q hq).2⟩
        · simp only [Bool.false_eq_true, ite_false]
          refine (hres.cons x).trans ?_
          split
          · exact .swap _ _ _
          · exact .refl _
    · refine .inr ⟨x, .head _, hc, by simp, rest, fun q hq => ⟨.tail _ hq, apart_covers (hx q hq) hc⟩, .refl _, ?_⟩
      simp only [ite_true]
      split
      · exact .refl _
      · exact lastFirst_perm rest

theorem a_launch_gets_the_entry_of_its_range {ps : List Poison} {p : Poison} {seq : Nat} (h : ps.Pairwise Apart) (hp : p ∈ ps)
    (hc : p.covers seq = true) : (consume ps seq).2 = some p := by
  rcases consume_apart (seq := seq) h with ⟨_, hn⟩ | ⟨q, _, _, he, others, ho, hperm, _⟩
  · exact absurd hc (by simp [hn p hp])
  · rcases List.mem_cons.mp (hperm.mem_iff.mpr hp) with rfl | hm
    · exact he
    · exact absurd hc (by simp [(ho p hm).2])

theorem retire_keeps_the_counts {s : State} {seq : Nat} (h : Counted s.hist s.poison) (ha : ⟨seq, true⟩ ∈ s.hist) :
    Counted (retire seq s).hist (retire seq s).poison := by
  have hdec : ∀ q : Poison, activeIn (markRetired s.hist seq) q.failSeq q.untilSeq + (if q.covers seq then 1 else 0) =
      activeIn s.hist q.failSeq q.untilSeq := fun q => activeIn_retired h.numbered ha
  refine ⟨by simpa [retire, markRetired_seqs] using h.numbered, ?_, ?_⟩ <;> simp only [retire] <;>
    rcases consume_apart (seq := seq) h.apart with ⟨e, hn⟩ | ⟨p, hp, hpc, _, others, ho, hperm, hres⟩
  · simpa [e] using h.apart
  · have hall := (hperm.pairwise_iff (R := Apart) apart_symm).mpr h.apart
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hall
    refine (hres.pairwise_iff (R := Apart) apart_symm).mpr ?_
    split
    · exact List.pairwise_cons.mpr ⟨h1, h2⟩
    · exact h2
  · intro q hq
    rw [e] at hq
    have := hdec q
    simp only [hn q hq, Bool.false_eq_true, ite_false, Nat.add_zero] at this
    exact ⟨(h.counts q hq).1, by rw [this]; exact (h.counts q hq).2⟩
  · intro q hq
    have hold : ∀ r ∈ others, 0 < r.remaining ∧ r.remaining = activeIn (markRetired s.hist seq) r.failSeq r.untilSeq := by
      intro r hr
      have := hdec r
      simp only [(ho r hr).2, Bool.false_eq_true, ite_false, Nat.add_zero] at this
      exact ⟨(h.counts r (ho r hr).1).1, by rw [this]; exact (h.counts r (ho r hr).1).2⟩
    have hq := hres.mem_iff.mp hq
    split at hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · have h1 := hdec p
        have h2 := (h.counts p hp).2
        simp only [hpc, ite_true] at h1
        constructor <;> simp only <;> omega
      · exact hold q hq
    · exact hold q hq

theorem an_entry_goes_with_its_last_launch {s : State} {p : Poison} {seq : Nat} (h : Counted s.hist s.poison) (ha : ⟨seq, true⟩ ∈ s.hist)
    (hp : p ∈ s.poison) (hc : p.covers seq = true) (h1 : p.remaining = 1) :
    activeIn (retire seq s).hist p.failSeq p.untilSeq = 0 ∧ ∀ q ∈ (retire seq s).poison, q.covers seq = false := by
  constructor
  · have hd := activeIn_retired (lo := p.failSeq) (hi := p.untilSeq) h.numbered ha
    have hr := (h.counts p hp).2
    simp only [Poison.covers] at hc
    simp only [hc, ite_true] at hd
    simp only [retire]
    omega
  · rcases consume_apart (seq := seq) h.apart with ⟨_, hn⟩ | ⟨q, _, _, he, others, ho, _, hres⟩
    · exact absurd hc (by simp [hn p hp])
    · have := a_launch_gets_the_entry_of_its_range h.apart hp hc
      rw [he] at this
      cases this
      intro r hr
      simp only [retire] at hr
      have hr := hres.mem_iff.mp hr
      rw [ite_eq_right (by omega)] at hr
      exact (ho r hr).2

theorem a_launch_keeps_the_counts {hs : List Hist} {ps : List Poison} {seq : Nat} (h : Counted hs ps) (hs' : ∀ x ∈ hs, x.seq < seq)
    (hp : ∀ p ∈ ps, p.untilSeq < seq) : Counted (hs ++ [⟨seq, true⟩]) ps := by
  refine ⟨?_, h.apart, fun p m => ⟨(h.counts p m).1, ?_⟩⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, h.numbered, List.nodup_cons, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_self, true_and, List.mem_map, List.mem_singleton]
    rintro _ ⟨x, hx, rfl⟩ _ rfl
    exact Nat.ne_of_lt (hs' x hx)
  · have hout : inRange p.failSeq p.untilSeq seq = false := by
      have := hp p m
      simp only [inRange, decide_eq_false_iff_not]
      omega
    simpa [activeIn, hout] using (h.counts p m).2

theorem a_new_entry_keeps_the_counts {hs : List Hist} {ps : List Poison} {failSeq untilSeq : Nat} (h : Counted hs ps)
    (hp : ∀ p ∈ ps, p.untilSeq < failSeq) : Counted hs (pushPoison hs ps failSeq untilSeq) := by
  unfold pushPoison
  split
  · exact h
  · refine ⟨h.numbered, List.pairwise_append.mpr ⟨h.apart, by simp, ?_⟩, ?_⟩
    · intro p m q hq
      cases List.mem_singleton.mp hq
      exact .inl (hp p m)
    · intro p m
      rcases List.mem_append.mp m with m | m
      · exact h.counts p m
      · cases List.mem_singleton.mp m
        exact ⟨by simp only; omega, rfl⟩

end Core.Stream
