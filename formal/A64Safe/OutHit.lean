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

def zeroMem (base : BitVec 64) (len : Nat) : Mem := fun a =>
  if (a - base).toNat < len then some 0#8 else none

def layoutZero (parts : List (BitVec 64 × List (BitVec 8))) (base : BitVec 64) (len : Nat) : Mem := fun a =>
  match layout parts a with
  | some b => some b
  | none => zeroMem base len a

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

inductive BadArith where
  | div0
  | minus
  | shift
  deriving DecidableEq, Repr

def arithHit (b : BadArith) (s : State) : Bool :=
  match s.readU32 s.pc with
  | some w => match b, decode w with
    | .div0, some (.udiv wd _ _ rm) | .div0, some (.sdiv wd _ _ rm) => Nat.beq (s.readGpr rm wd).toNat 0
    | .minus, some (.sdiv wd _ rn rm) => Nat.beq (s.readGpr rn wd).toNat (2 ^ (wd.bits - 1)) && Nat.beq (s.readGpr rm wd).toNat (2 ^ wd.bits - 1)
    | .shift, some (.shiftReg _ wd _ _ rm) => Nat.ble wd.bits (s.readGpr rm wd).toNat
    | _, _ => false
  | none => false

def arithAt (b : BadArith) (pc : BitVec 64) : Nat → State → Bool
  | 0, _ => false
  | k + 1, s => (s.pc == pc && arithHit b s) || match next1 s with
    | some t => arithAt b pc k t
    | none => false

theorem arith_run (b : BadArith) (pc : BitVec 64) (k : Nat) : ∀ (s : State), arithAt b pc k s = true →
    ∃ i t, i < k ∧ runN i s = some t ∧ t.pc = pc ∧ arithHit b t = true := by
  induction k with
  | zero => exact fun _ h => by cases h
  | succ k ih =>
    intro s h
    unfold arithAt at h
    rw [Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨0, s, by omega, rfl, h1.1, h1.2⟩
    · cases hn : next1 s with
      | none => rw [hn] at h2; cases h2
      | some t =>
        rw [hn] at h2
        obtain ⟨i, u, h1, h3, h4, h5⟩ := ih t h2
        refine ⟨i + 1, u, by omega, ?_, h4, h5⟩
        show (next1 s).bind (runN i) = some u
        rw [hn]
        exact h3

def stopState : Nat → State → Option State
  | 0, _ => none
  | k + 1, s => match next1 s with
    | some t => stopState k t
    | none => some s

end A64Safe
