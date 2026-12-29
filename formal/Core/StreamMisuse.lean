import Core.Stream

namespace Core.Stream

def uncheckedRelease (s : StreamState) : StreamState :=
  { s with refs := s.refs - 1, freed := true, frees := s.frees + 1 }

def unlockedMutate (s : StreamState) (newSeq : Nat) : StreamState :=
  { s with nextSeq := newSeq }

def concurrentMutationWitness (s : StreamState) (tid1 tid2 : Nat) : Prop :=
  tid1 ≠ tid2 ∧ s.locked = false ∧ s.holder = none ∧
    unlockedMutate s 10 ≠ unlockedMutate s 20

theorem release_without_ref_causes_uaf :
    ∃ s : StreamState,
      s.refs = 1 ∧
      (readStream s).isSome = true ∧
      (uncheckedRelease s).freed = true ∧
      (readStream (uncheckedRelease s)) = none := by
  refine ⟨newStream, rfl, rfl, rfl, rfl⟩

theorem release_with_extra_ref_breaks_live_handle :
    ∃ s : StreamState,
      let s1 := retain s
      let s2 := uncheckedRelease s1
      s1.refs = 2 ∧
      s2.refs = 1 ∧
      s2.freed = true ∧
      readStream s2 = none := by
  refine ⟨newStream, rfl, rfl, rfl, rfl⟩

theorem double_release_double_frees :
    ∃ s : StreamState,
      let s1 := uncheckedRelease s
      let s2 := uncheckedRelease s1
      s1.freed = true ∧
      s1.frees = 1 ∧
      s2.freed = true ∧
      s2.frees = 2 := by
  refine ⟨newStream, rfl, rfl, rfl, rfl⟩

theorem mutate_without_lock_races :
    ∃ s : StreamState, ∃ tid1 tid2 : Nat,
      concurrentMutationWitness s tid1 tid2 := by
  refine ⟨newStream, 1, 2, by decide, rfl, rfl, ?_⟩
  simp [unlockedMutate, newStream]

theorem unlock_wrong_owner_keeps_lock :
    ∃ s s' : StreamState, ∃ g : StreamGuard,
      lock s 1 = some (s', g) ∧
      (unlock s' { owner := 2, active := true }).locked = true ∧
      (unlock s' { owner := 2, active := true }).holder = some 1 := by
  refine ⟨newStream, { newStream with locked := true, holder := some 1 }, { owner := 1, active := true }, ?_, ?_, ?_⟩
  · rfl
  · simp [unlock, newStream]
  · simp [unlock, newStream]

end Core.Stream
