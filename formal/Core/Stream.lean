namespace Core.Stream

structure HistEntry where
  seq : Nat
  active : Bool
deriving DecidableEq, Repr

structure PoisonEntry where
  failSeq : Nat
  untilSeq : Nat
  remaining : Nat
deriving DecidableEq, Repr

structure StreamState where
  refs : Nat
  freed : Bool
  frees : Nat
  locked : Bool
  holder : Option Nat
  nextSeq : Nat
  hist : List HistEntry
  poison : List PoisonEntry
deriving DecidableEq, Repr

structure StreamBox where
  id : Nat
  active : Bool
deriving DecidableEq, Repr

structure StreamGuard where
  owner : Nat
  active : Bool
deriving DecidableEq, Repr

def newStream : StreamState :=
  { refs := 1
    freed := false
    frees := 0
    locked := false
    holder := none
    nextSeq := 1
    hist := []
    poison := [] }

def newBox : StreamBox :=
  { id := 0, active := true }

def LiveInv (s : StreamState) (activeHandles : Nat) : Prop :=
  s.refs = activeHandles ∧ (s.freed = true ↔ s.refs = 0) ∧ s.frees = if s.freed then 1 else 0

def LockInv (s : StreamState) : Prop :=
  s.locked = true ↔ s.holder ≠ none

def retain (s : StreamState) : StreamState :=
  if s.freed then s else { s with refs := s.refs + 1 }

def release (s : StreamState) : StreamState :=
  if s.freed then s
  else if s.refs = 0 then s
  else if s.refs = 1 then { s with refs := 0, freed := true, frees := s.frees + 1 }
  else { s with refs := s.refs - 1 }

def readStream (s : StreamState) : Option Nat :=
  if s.freed then none else some s.nextSeq

def lock (s : StreamState) (tid : Nat) : Option (StreamState × StreamGuard) :=
  if s.freed || s.locked then none
  else some ({ s with locked := true, holder := some tid }, { owner := tid, active := true })

def unlock (s : StreamState) (g : StreamGuard) : StreamState :=
  if g.active && s.holder == some g.owner then
    { s with locked := false, holder := none }
  else s

def inRange (lo hi seq : Nat) : Bool :=
  decide (lo ≤ seq ∧ seq ≤ hi)

def activeCountInRange (hist : List HistEntry) (lo hi : Nat) : Nat :=
  (hist.filter (fun h => h.active && inRange lo hi h.seq)).length

def recordPoison (s : StreamState) (failSeq untilSeq : Nat) : StreamState :=
  if !s.locked then s
  else
    let rem := activeCountInRange s.hist failSeq untilSeq
    if rem = 0 then s
    else { s with poison := { failSeq := failSeq, untilSeq := untilSeq, remaining := rem } :: s.poison }

def consumePoisonList : List PoisonEntry → Nat → List PoisonEntry × Option PoisonEntry
  | [], _ => ([], none)
  | p :: rest, seq =>
      if inRange p.failSeq p.untilSeq seq then
        if p.remaining > 1 then
          ({ p with remaining := p.remaining - 1 } :: rest, some p)
        else
          (rest, some p)
      else
        let (rest', hit) := consumePoisonList rest seq
        (p :: rest', hit)

def consumePoison (s : StreamState) (seq : Nat) : StreamState × Option PoisonEntry :=
  if !s.locked then (s, none)
  else
    let (p', hit) := consumePoisonList s.poison seq
    ({ s with poison := p' }, hit)

def retireHist : List HistEntry → Nat → List HistEntry
  | [], _ => []
  | h :: rest, seq =>
      if h.seq = seq && h.active then
        { h with active := false } :: rest
      else
        h :: retireHist rest seq

def retireSeq (s : StreamState) (seq : Nat) : StreamState × Option PoisonEntry :=
  if !s.locked then (s, none)
  else
    let h' := retireHist s.hist seq
    let (p', hit) := consumePoisonList s.poison seq
    ({ s with hist := h', poison := p' }, hit)

theorem newStream_liveInv : LiveInv newStream 1 := by
  simp [LiveInv, newStream]

theorem newStream_lockInv : LockInv newStream := by
  simp [LockInv, newStream]

theorem retain_preserves_live {s : StreamState} (hpos : s.refs > 0) (hlive : s.freed = false) :
    (retain s).refs > 1 ∧ (retain s).freed = false := by
  simp [retain, hlive]
  omega

theorem release_frees_at_most_once {s : StreamState} (hinv : s.frees = if s.freed then 1 else 0) :
    let s' := release s
    (s.freed = true → s'.freed = true ∧ s'.frees = s.frees) ∧
    (s.freed = false → s.refs = 1 → s'.freed = true ∧ s'.refs = 0 ∧ s'.frees = 1) ∧
    (s.freed = false → s.refs > 1 → s'.freed = false ∧ s'.refs = s.refs - 1 ∧ s'.frees = 0) ∧
    (s'.frees = if s'.freed then 1 else 0) ∧
    (s'.frees ≤ 1) := by
  cases hf : s.freed
  · by_cases h0 : s.refs = 0
    · simp [release, hf, h0] at hinv ⊢
      exact ⟨hinv, by omega⟩
    · by_cases h1 : s.refs = 1
      · simp [release, hf, h1] at hinv ⊢
        exact hinv
      · have hgt : s.refs > 1 := by omega
        simp [release, hf, h0, h1, hgt] at hinv ⊢
        exact ⟨hinv, by omega⟩
  · simp [release, hf] at hinv ⊢
    exact ⟨hinv, by omega⟩

theorem live_handle_never_reads_freed {s : StreamState} {activeHandles : Nat}
    (hinv : LiveInv s activeHandles) (hpos : activeHandles > 0) :
    s.freed = false ∧ (readStream s).isSome = true := by
  obtain ⟨hrefs, hiff, _⟩ := hinv
  have hnfree : s.freed = false := by
    cases hf : s.freed
    · rfl
    · have hz : s.refs = 0 := hiff.mp hf
      omega
  refine ⟨hnfree, ?_⟩
  simp [readStream, hnfree]

theorem lock_serializes_state {s s' : StreamState} {tid tid2 : Nat} {g : StreamGuard}
    (hinv : LockInv s) (hacq : lock s tid = some (s', g)) :
    s.locked = false ∧
    s.holder = none ∧
    s'.locked = true ∧
    s'.holder = some tid ∧
    g.owner = tid ∧
    g.active = true ∧
    LockInv s' ∧
    lock s' tid2 = none ∧
    (unlock s' g).locked = false ∧
    (unlock s' g).holder = none ∧
    LockInv (unlock s' g) := by
  unfold lock at hacq
  cases hf : s.freed <;> cases hl : s.locked <;> simp [hf, hl] at hacq
  obtain ⟨hs', hg⟩ := hacq
  subst hs' hg
  have hh : s.holder = none := by
    cases hho : s.holder with
    | none => rfl
    | some _ =>
        have : s.locked = true := hinv.mpr (by simp [hho])
        simp [hl] at this
  refine ⟨rfl, hh, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [LockInv]
  · simp [lock]
  · simp [unlock]
  · simp [unlock]
  · simp [LockInv, unlock]

private theorem retireHist_inRange_count_dec (hs : List HistEntry) (lo hi seq : Nat)
    (hin : inRange lo hi seq = true)
    (hex : ∃ h ∈ hs, h.seq = seq ∧ h.active = true) :
    activeCountInRange (retireHist hs seq) lo hi + 1 = activeCountInRange hs lo hi := by
  induction hs with
  | nil =>
      obtain ⟨_, hmem, _⟩ := hex
      cases hmem
  | cons h rest ih =>
      unfold retireHist
      cases hm : (decide (h.seq = seq) && h.active)
      · have hexRest : ∃ h' ∈ rest, h'.seq = seq ∧ h'.active = true := by
          obtain ⟨h', hmem, hs', ha'⟩ := hex
          rcases List.mem_cons.mp hmem with rfl | hmemRest
          · simp [hs', ha'] at hm
          · exact ⟨h', hmemRest, hs', ha'⟩
        have hstep := ih hexRest
        simp only [Bool.false_eq_true, ↓reduceIte, activeCountInRange, List.filter_cons] at hstep ⊢
        cases hcond : (h.active && inRange lo hi h.seq)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hstep
        · simp only [↓reduceIte, List.length_cons]
          omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        obtain ⟨hseq, hact⟩ := hm
        simp [hseq, hact, activeCountInRange, hin]

theorem poison_retires_in_range (failSeq untilSeq seq : Nat) (hs : List HistEntry)
    (p : PoisonEntry) (hpf : p.failSeq = failSeq) (hpu : p.untilSeq = untilSeq)
    (hrem : p.remaining = activeCountInRange hs failSeq untilSeq) :
    (¬ (failSeq ≤ seq ∧ seq ≤ untilSeq) → consumePoisonList [p] seq = ([p], none)) ∧
    (failSeq ≤ seq ∧ seq ≤ untilSeq →
      (∃ h ∈ hs, h.seq = seq ∧ h.active = true) →
      let (ps', hit) := consumePoisonList [p] seq
      let hs' := retireHist hs seq
      hit = some p ∧
      (p.remaining = 1 → ps' = [] ∧ activeCountInRange hs' failSeq untilSeq = 0) ∧
      (p.remaining > 1 →
        ∃ p', ps' = [p'] ∧
          p'.failSeq = failSeq ∧
          p'.untilSeq = untilSeq ∧
          p'.remaining = p.remaining - 1 ∧
          p'.remaining = activeCountInRange hs' failSeq untilSeq)) := by
  refine ⟨?_, ?_⟩
  · intro hout
    have hnr : inRange failSeq untilSeq seq = false := by
      simp [inRange, hout]
    simp [consumePoisonList, hpf, hpu, hnr]
  · intro hin hex
    have hr : inRange failSeq untilSeq seq = true := by
      simp [inRange, hin]
    have hdec := retireHist_inRange_count_dec hs failSeq untilSeq seq hr hex
    by_cases hgt : p.remaining > 1
    · simp only [consumePoisonList, hpf, hpu, hr, ↓reduceIte, hgt]
      refine ⟨trivial, fun h1 => by omega, fun _ => ?_⟩
      refine ⟨{ failSeq := failSeq, untilSeq := untilSeq, remaining := p.remaining - 1 }, ?_, rfl, rfl, rfl, ?_⟩
      · cases p; simp_all
      · dsimp only
        omega
    · simp only [consumePoisonList, hpf, hpu, hr, ↓reduceIte, hgt]
      refine ⟨trivial, fun h1 => ⟨trivial, by omega⟩, False.elim⟩

end Core.Stream
