import Leaf.CloseDuoRun

set_option autoImplicit false

namespace Leaf.Duo

open Ir (World Mem Val FnId)
open A64Leaf (Code)
open Leaf.X

def stackMem (lo hi : Nat) : X64.MemFn := fun x =>
  if code.inBounds x 1 = true then code.readU8 x else if lo ≤ x.toNat ∧ x.toNat < hi then some 0#8 else none

theorem add_nat {a : BitVec 64} {i : Nat} (h : a.toNat + i < 2 ^ 64) : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def begin (lo hi : Nat) (fn : FnId) (s n : BitVec 64) : X64.State where
  gprs r := if r = X64.Reg.rsp then s else if r = X64.Reg.rdi then n else 0#64
  xmm _ := 0#128
  rip := (body fn).base
  flags := ⟨none, none, none, none, none, none⟩
  mem := stackMem lo hi

theorem in_code (x : BitVec 64) : code.inBounds x 1 = true ↔ 0x401000 ≤ x.toNat ∧ x.toNat + 1 ≤ 0x401000 + 75 := by
  have h1 : code.base.toNat = 0x401000 := by decide
  have h2 : code.bytes.size = 75 := by decide
  unfold Code.inBounds
  rw [h1, h2]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem stack_ret {lo hi : Nat} {s : BitVec 64} (hl : lo ≤ s.toNat) (hu : s.toNat + 8 ≤ hi) (h3 : hi < 2 ^ 64)
    (hc : ∀ x : BitVec 64, lo ≤ x.toNat → code.inBounds x 1 = false) : X64.load64 (stackMem lo hi) s = some 0#64 := by
  have hz : ∀ i, i < 8 → (stackMem lo hi) (s + BitVec.ofNat 64 i) = some 0#8 := by
    intro i hi'
    have h5 : (s + BitVec.ofNat 64 i).toNat = s.toNat + i := add_nat (by omega)
    unfold stackMem
    rw [ite_eq_right (by rw [hc _ (by omega)]; decide), ite_eq_left (by omega)]
  have e0 := hz 0 (by omega)
  rw [show s + BitVec.ofNat 64 0 = s from BitVec.add_zero s] at e0
  unfold X64.load64 X64.load32
  simp only [e0, show stackMem lo hi (s + 1#64) = _ from hz 1 (by omega), show stackMem lo hi (s + 2#64) = _ from hz 2 (by omega),
    show stackMem lo hi (s + 3#64) = _ from hz 3 (by omega)]
  have h4 : ∀ k : BitVec 64, s + 4#64 + k = s + (4#64 + k) := fun k => BitVec.add_assoc _ _ _
  simp only [h4, show stackMem lo hi (s + 4#64) = _ from hz 4 (by omega), show stackMem lo hi (s + (4#64 + 1#64)) = _ from hz 5 (by omega),
      show stackMem lo hi (s + (4#64 + 2#64)) = _ from hz 6 (by omega), show stackMem lo hi (s + (4#64 + 3#64)) = _ from hz 7 (by omega)]
  rfl

theorem begin_enter {lo hi guard : Nat} {fn : FnId} (hf : fn = 0 ∨ fn = 1) (h1 : 4096 ≤ guard) (h2 : guard ≤ lo)
    (h3 : hi < 2 ^ 64) (h4 : 0x402000 + guard ≤ lo) {n : Int} (hn : (Ir.IT.mk false 64).fits n = true)
    {s : BitVec 64} (hs : s.toNat % 16 = 8) (hl : lo ≤ s.toNat) (hu : s.toNat + 8 ≤ hi) :
    Enter (prog lo hi guard) duo fn [.int n] Mem.empty (begin lo hi fn s (BitVec.ofInt 64 n)) := by
  have hP := prog_ok h1 h2 h3 (.inl h4)
  have hc : ∀ x : BitVec 64, lo ≤ x.toNat + guard → code.inBounds x 1 = false := by
    intro x hx
    refine Bool.eq_false_iff.mpr fun h => ?_
    have := (in_code x).mp h
    omega
  have hm : MemOk (prog lo hi guard) (s.toNat + 8) Mem.empty (stackMem lo hi) := by
    refine ⟨X64Leaf.Witness.empty_ok, fun i hi' => ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), fun x h5 h6 => ?_, fun x h5 => ?_,
      (fun _ h => nomatch h), fun _ h => nomatch h⟩
    · have hi' : i < 75 := hi'
      have h : code.inBounds (code.base + BitVec.ofNat 64 i) 1 = true := by
        rw [in_code, add_nat (by show 0x401000 + i < 2 ^ 64; omega)]
        show 0x401000 ≤ 0x401000 + i ∧ 0x401000 + i + 1 ≤ 0x401000 + 75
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
  have hr := stack_ret hl hu h3 fun x hx => hc x (by omega)
  exact enter_of (r := 0#64) hf hn rfl hs hl hu hm hr (by rcases hf with rfl | rfl <;> decide +kernel) rfl rfl

theorem duo_runs {W : World} {lo hi guard : Nat} {fn : FnId} (hf : fn = 0 ∨ fn = 1) (h1 : 4096 ≤ guard) (h2 : guard ≤ lo)
    (h3 : hi < 2 ^ 64) (h4 : 0x402000 + guard ≤ lo) {n : Int} (hn : (Ir.IT.mk false 64).fits n = true)
    {s : BitVec 64} (hs : s.toNat % 16 = 8) (hl : lo + 16 ≤ s.toNat) (hu : s.toNat + 8 ≤ hi) :
    ∃ c s0, Ir.start duo c fn [.int n] Mem.empty = some s0 ∧
      ((∃ tr w b, Ir.Ends W duo s0 tr (.wrong w) ∧
          Goes (contract (prog lo hi guard) duo) (begin lo hi fn s (BitVec.ofInt 64 n)) tr b) ∨
        (∃ tr v m b, Ir.Ends W duo s0 tr (.ret v m) ∧
          Goes (contract (prog lo hi guard) duo) (begin lo hi fn s (BitVec.ofInt 64 n)) tr b ∧
          Leave (prog lo hi guard) duo fn Mem.empty (begin lo hi fn s (BitVec.ofInt 64 n)) v m b) ∨
        (∃ tr k st m b, Ir.Ends W duo s0 tr (.trap k st m) ∧
          Goes (contract (prog lo hi guard) duo) (begin lo hi fn s (BitVec.ofInt 64 n)) tr b ∧
          Trapped (prog lo hi guard) k st m b ∧ (k = .stackOverflow → st ≠ none)) ∨
        (∃ tr m b, Deep (contract (prog lo hi guard) duo) W duo s0 tr (s.toNat - lo) ∧
          Ir.Ends W duo s0 tr (.trap .stackOverflow none m) ∧
          Goes (contract (prog lo hi guard) duo) (begin lo hi fn s (BitVec.ofInt 64 n)) tr b ∧ Fault (prog lo hi guard) b) ∨
        (∃ tr o as m b, Unanswered W duo s0 tr o as m ∧
          Goes (contract (prog lo hi guard) duo) (begin lo hi fn s (BitVec.ofInt 64 n)) tr b ∧ False) ∨
        Together (contract (prog lo hi guard) duo) W duo s0 (begin lo hi fn s (BitVec.ofInt 64 n))) := by
  have hE := begin_enter (guard := guard) hf h1 h2 h3 h4 hn hs (by omega : lo ≤ s.toNat) hu
  have hM := duo_meets (W := W) h1 h2 h3 (.inl h4) fn (by rcases hf with rfl | rfl <;> decide)
  refine root hM hE ?_
  show (if fn = 0 then 16 else 8) ≤ s.toNat - lo
  split <;> omega

end Leaf.Duo
