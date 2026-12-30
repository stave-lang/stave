import A64Run.Loop

set_option autoImplicit false

namespace A64Safe

open A64 A64Run

def layout (parts : List (BitVec 64 × List (BitVec 8))) : Mem := fun a =>
  match parts with
  | [] => none
  | (p, l) :: t => match l[(a - p).toNat]? with
    | some b => some b
    | none => layout t a

def bytesOfWords (l : List (BitVec 32)) : List (BitVec 8) :=
  l.flatMap fun w => [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

def poised (base sp : BitVec 64) (depth : Nat) (regs : List (BitVec 64)) (code : List (BitVec 32)) (bufs : List (BitVec 64 × List (BitVec 8)))
    (floats : List (BitVec 64) := []) (unsaid : Unsaid := {}) : State :=
  { State.empty with
    pc := base
    sp := sp
    gprs := fun r => regs.getD r.val 0#64
    vregs := fun r => (floats.getD r.val 0#64).setWidth 128
    mem := layout ((base, bytesOfWords code) :: (sp - BitVec.ofNat 64 depth, List.replicate depth 0#8) :: bufs)
    unsaid := unsaid }

def stopsAt : Nat → State → Option (BitVec 64)
  | 0, _ => none
  | k + 1, s => match next1 s with
    | some t => stopsAt k t
    | none => some s.pc

theorem stops_run (k : Nat) : ∀ (s : State) (pc : BitVec 64), stopsAt k s = some pc →
    ∃ i t, i < k ∧ runN i s = some t ∧ t.pc = pc ∧ next1 t = none := by
  induction k with
  | zero => exact fun s pc h => by cases h
  | succ k ih =>
    intro s pc h
    unfold stopsAt at h
    cases hn : next1 s with
    | none =>
      rw [hn] at h
      cases h
      exact ⟨0, s, by omega, rfl, rfl, hn⟩
    | some t =>
      rw [hn] at h
      obtain ⟨i, u, h1, h2, h3, h4⟩ := ih t pc h
      refine ⟨i + 1, u, by omega, ?_, h3, h4⟩
      show (next1 s).bind (runN i) = some u
      rw [hn]
      exact h2

theorem stops_mono (k : Nat) : ∀ (s : State) (pc : BitVec 64), stopsAt k s = some pc → stopsAt (k + 1) s = some pc := by
  induction k with
  | zero => exact fun s pc h => by cases h
  | succ k ih =>
    intro s pc h
    unfold stopsAt at h ⊢
    cases hn : next1 s with
    | none => rw [hn] at h; exact h
    | some t => rw [hn] at h; exact ih t pc h

end A64Safe
