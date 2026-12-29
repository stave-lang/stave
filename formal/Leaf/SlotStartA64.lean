import Leaf.SlotBumpA64
import Leaf.SlotStart

set_option autoImplicit false

namespace Leaf.OnceA

open Ir (World Mem Val FnId)
open A64Leaf (Code readReg)
open Leaf.A
open Leaf.Once (main int_rep)

def stackMem (lo hi : Nat) : X64.MemFn := fun x =>
  if code.inBounds x 1 = true then code.readU8 x else if lo ≤ x.toNat ∧ x.toNat < hi then some 0#8 else none

def begin (lo hi : Nat) (s n : BitVec 64) : A64.State where
  gprs i := if i.val = 0 then n else 0#64
  sp := s
  pc := (body 0).base
  nzcv := ⟨false, false, false, false⟩
  mem := stackMem lo hi
  sysregs _ := 0#64

theorem in_code (x : BitVec 64) : code.inBounds x 1 = true ↔ 0x4237a0 ≤ x.toNat ∧ x.toNat + 1 ≤ 0x4237a0 + 272 := by
  have h1 : code.base.toNat = 0x4237a0 := by decide
  have h2 : code.bytes.size = 272 := code_size
  unfold Code.inBounds
  rw [h1, h2]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem begin_enter {lo hi guard : Nat} (h1 : 4096 ≤ guard) (h3 : hi < 2 ^ 64) (h4 : 0x4238b0 + guard ≤ lo) {n : Int}
    (hn : (Ir.IT.mk false 64).fits n = true) {s : BitVec 64} (hs : s.toNat % 16 = 0) (hl : lo ≤ s.toNat) (hu : s.toNat ≤ hi) :
    Enter (prog lo hi guard) mod 0 [.int n] Mem.empty (begin lo hi s (BitVec.ofInt 64 n)) := by
  have hc : ∀ x : BitVec 64, lo ≤ x.toNat + guard → code.inBounds x 1 = false := by
    intro x hx
    refine Bool.eq_false_iff.mpr fun h => ?_
    have := (in_code x).mp h
    omega
  have hm : MemOk (prog lo hi guard) s.toNat Mem.empty (stackMem lo hi) := by
    refine ⟨X64Leaf.Witness.empty_ok, fun i hi' => ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), fun x h5 h6 => ?_, fun x h5 => ?_,
      (fun _ h => nomatch h), fun _ h => nomatch h⟩
    · have hi' : i < 272 := by rw [← code_size]; exact hi'
      have hb : code.base.toNat = 0x4237a0 := by decide
      have h : code.inBounds (code.base + BitVec.ofNat 64 i) 1 = true := by
        rw [in_code, Duo.add_nat (by rw [hb]; omega), hb]
        omega
      show stackMem lo hi (code.base + BitVec.ofNat 64 i) = code.readU8 (code.base + BitVec.ofNat 64 i)
      unfold stackMem
      rw [ite_eq_left h]
    · have h5 : lo ≤ x.toNat := h5
      have h6 : x.toNat < hi := h6
      show ∃ b, stackMem lo hi x = some b
      unfold stackMem
      rw [ite_eq_right (by rw [hc x (by omega)]; decide), ite_eq_left ⟨h5, h6⟩]
      exact ⟨_, rfl⟩
    · have h7 : lo ≤ x.toNat + guard := h5.1
      have h8 : x.toNat < lo := h5.2
      show stackMem lo hi x = none
      unfold stackMem
      rw [ite_eq_right (by rw [hc x h7]; decide), ite_eq_right (by omega)]
  refine ⟨⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k t v p h1 h2 h3 => ?_⟩, ⟨_, rfl, rfl, fun i t v h1 h2 => ?_⟩, rfl, hs, ?_, hu, hm,
    fun _ => ?_, ⟨(fun _ h => nomatch h), fun x hx => ?_⟩, Block.of (fun _ => rfl) fun t => absurd t (by decide +kernel)⟩
  · match k with
    | 0 =>
      cases h1; cases h2; cases h3
      exact (held_scalar rfl).mpr ⟨_, rfl, int_rep hn⟩
    | k + 1 => cases h1
  · match i with
    | 0 => cases h1; cases h2; exact hn
    | i + 1 => cases h1
  · show lo ≤ s.toNat + guard / 2
    omega
  · show (body 0).inBounds 0#64 1 = false
    decide +kernel
  · obtain ⟨_, h, _⟩ := hx
    cases h

theorem suite_runs {W : World} {lo hi guard : Nat} (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64)
    (h4 : 0x4238b0 + guard ≤ lo) {n : Int} (hn : (Ir.IT.mk false 64).fits n = true) {s : BitVec 64} (hs : s.toNat % 16 = 0)
    (hl : lo ≤ s.toNat) (hu : s.toNat ≤ hi) :
    Enter (prog lo hi guard) mod 0 [.int n] Mem.empty (begin lo hi s (BitVec.ofInt 64 n)) ∧
      ∃ c s0, Ir.start mod c 0 [.int n] Mem.empty = some s0 ∧
        Meets (contract (prog lo hi guard) mod) W mod 0 ∧ ∃ r, s0.mem.live = [r] ∧ r.kind = .slot ∧ r.base = s - 48#64 := by
  have hE := begin_enter (guard := guard) h1 h3 h4 hn hs hl hu
  have hP := prog_ok h1 h2 h3 (.inl h4)
  refine ⟨hE, _, _, start_open (b := main) (room := 32) (sv := []) (os := [32]) hP hE rfl (by show 32 + 16 < guard / 2; omega) (by decide) false
    fun _ => 0, suite_meets h1 h2 h3 (.inl h4) 0 (by decide), ⟨s - 48#64, 8, .slot⟩, ?_, rfl, rfl⟩
  show spot s ++ [] = _
  rw [spot_eq]
  rfl

end Leaf.OnceA
