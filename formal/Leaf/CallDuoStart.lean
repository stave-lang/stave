import Leaf.CallDuoRun

set_option autoImplicit false

namespace Leaf.Duo2

open Ir (World Mem Val FnId)
open A64Leaf (Code)
open Leaf.X
open Leaf.Once (types int_rep rep_ref spot spot_eq)

def stackMem (lo hi : Nat) : X64.MemFn := fun x =>
  if code.inBounds x 1 = true then code.readU8 x else if lo ≤ x.toNat ∧ x.toNat < hi then some 0#8 else none

def begin (lo hi : Nat) (s n : BitVec 64) : X64.State where
  gprs r := if r = X64.Reg.rsp then s else if r = X64.Reg.rsi then n else 0#64
  xmm _ := 0#128
  rip := (body 1).base
  flags := ⟨none, none, none, none, none, none⟩
  mem := stackMem lo hi

theorem in_code (x : BitVec 64) : code.inBounds x 1 = true ↔ 0x4154b0 ≤ x.toNat ∧ x.toNat + 1 ≤ 0x4154b0 + 925 := by
  have h1 : code.base.toNat = 0x4154b0 := by decide
  have h2 : code.bytes.size = 925 := code_size
  unfold Code.inBounds
  rw [h1, h2]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem stack_zero {lo hi : Nat} {s : BitVec 64} (hl : lo ≤ s.toNat) (hu : s.toNat + 8 ≤ hi) (h3 : hi < 2 ^ 64)
    (hc : ∀ x : BitVec 64, lo ≤ x.toNat → code.inBounds x 1 = false) : X64.load64 (stackMem lo hi) s = some 0#64 := by
  refine (X64Leaf.load_of_bytes (wd := .q) (v := 0#64) fun j hj => ?_).trans rfl
  have hj : j < 8 := hj
  have h5 : (s + BitVec.ofNat 64 j).toNat = s.toNat + j := Duo.add_nat (by omega)
  unfold stackMem
  rw [ite_eq_right (by rw [hc _ (by omega)]; decide), ite_eq_left (by omega)]
  simp

theorem begin_enter {lo hi guard : Nat} (h1 : 4096 ≤ guard) (h3 : hi < 2 ^ 64) (h4 : 0x416000 + guard ≤ lo) {n : Int}
    (hn : (Ir.IT.mk false 64).fits n = true) {s : BitVec 64} (hs : s.toNat % 16 = 8) (hl : lo ≤ s.toNat) (hu : s.toNat + 16 ≤ hi) :
    Enter (prog lo hi guard) mod 1 (down 0#64 n 0) Mem.empty (begin lo hi s (BitVec.ofInt 64 n)) := by
  have hc : ∀ x : BitVec 64, lo ≤ x.toNat + guard → code.inBounds x 1 = false := by
    intro x hx
    refine Bool.eq_false_iff.mpr fun h => ?_
    have := (in_code x).mp h
    omega
  have hm : MemOk (prog lo hi guard) (s.toNat + 8 + 8) Mem.empty (stackMem lo hi) := by
    refine ⟨X64Leaf.Witness.empty_ok, fun i hi' => ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), fun x h5 h6 => ?_, fun x h5 => ?_,
      (fun _ h => nomatch h), fun _ h => nomatch h⟩
    · have hi' : i < 925 := by rw [← code_size]; exact hi'
      have hb : code.base.toNat = 0x4154b0 := by decide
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
  have h8 : (s + 8#64).toNat = s.toNat + 8 := Duo.add_nat (by omega)
  have hr := stack_zero hl (by omega) h3 fun x hx => hc x (by omega)
  have hr8 := stack_zero (lo := lo) (s := s + 8#64) (by omega) (by omega) h3 fun x hx => hc x (by omega)
  have hz : A64Leaf.ValRep types 0 (.int 0) 0#64 := int_rep (z := 0) (by decide)
  refine ⟨⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k t v p h1 h2 h3 => ?_⟩, ⟨_, rfl, rfl, fun i t v h1 h2 => ?_⟩, rfl, hs, hl, hu, hm,
    fun _ r hq => ?_, ⟨(fun _ h => nomatch h), fun x hx => ?_⟩, rfl⟩
  · match k with
    | 0 => cases h1; cases h2; cases h3; exact (held_scalar rfl).mpr ⟨_, rfl, rep_ref 0#64⟩
    | 1 => cases h1; cases h2; cases h3; exact (held_scalar rfl).mpr ⟨_, rfl, int_rep hn⟩
    | 2 | 3 | 4 | 5 => cases h1; cases h2; cases h3; exact (held_scalar rfl).mpr ⟨_, rfl, hz⟩
    | 6 => cases h1; cases h2; cases h3; exact (held_scalar rfl).mpr ⟨_, hr8, hz⟩
    | k + 7 => cases h1
  · match i with
    | 0 => cases h1; cases h2; rfl
    | 1 => cases h1; cases h2; exact hn
    | 2 | 3 | 4 | 5 | 6 => cases h1; cases h2; rfl
    | i + 7 => cases h1
  · rw [show X64.load64 (begin lo hi s (BitVec.ofInt 64 n)).mem (sp (begin lo hi s (BitVec.ofInt 64 n))) = some 0#64 from hr] at hq
    cases hq
    show (body 1).inBounds 0#64 1 = false
    decide +kernel
  · obtain ⟨_, h, _⟩ := hx
    cases h

theorem pair_runs {W : World} {lo hi guard : Nat} (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64)
    (h4 : 0x416000 + guard ≤ lo) {n : Int} (hn : (Ir.IT.mk false 64).fits n = true) {s : BitVec 64} (hs : s.toNat % 16 = 8)
    (hl : lo + 16 ≤ s.toNat) (hu : s.toNat + 16 ≤ hi) :
    Enter (prog lo hi guard) mod 1 (down 0#64 n 0) Mem.empty (begin lo hi s (BitVec.ofInt 64 n)) ∧
      ∃ c s0, Ir.start mod c 1 (down 0#64 n 0) Mem.empty = some s0 ∧
        Meets (contract (prog lo hi guard) mod) W mod 1 ∧ ∃ r, s0.mem.live = [r] ∧ r.kind = .slot ∧ r.base = s - 16#64 := by
  have hE := begin_enter (guard := guard) h1 h3 h4 hn hs (by omega : lo ≤ s.toNat) hu
  have hP := prog_ok h1 h2 h3 (.inl h4)
  refine ⟨hE, _, _, start_open (b := main) (room := 8) (sv := []) (os := [8]) hP hE rfl (by show 8 + 8 < guard; omega) (by decide) false fun _ => 0,
    pair_meets h1 h2 h3 (.inl h4) 1 (by decide), ⟨s - 16#64, 8, .slot⟩, ?_, rfl, rfl⟩
  show spot s ++ [] = _
  rw [spot_eq]
  rfl

end Leaf.Duo2
