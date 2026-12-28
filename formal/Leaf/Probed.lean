import Leaf.CallStep

set_option autoImplicit false

namespace Leaf.X

open Ir (Module Mem Val FnId)
open A64Leaf (Code)
open X64Leaf (CodeLoaded decodeAt climbs Frame)

def Probed (P : Prog X64.Reg) (M : Module) (f : FnId) : Prop :=
  ∀ args m0 a0, Enter P M f args m0 a0 →
    P.lo + P.own f + 16 ≤ (sp a0).toNat + P.guard ∨ ∃ b, Reach (contract P M) a0 b ∧ Fault P b

theorem Probed.small {P : Prog X64.Reg} {M : Module} {f : FnId} (h : P.own f + 16 ≤ P.guard) : Probed P M f :=
  fun _ _ _ E => .inl (by have := E.low; omega)

theorem Probed.tight {P : Prog X64.Reg} {M : Module} {f : FnId} (hP : P.Ok) (h : Probed P M f) {args : List Val} {m0 : Mem}
    {a0 : X64.State} (E : Enter P M f args m0 a0) (hs : ¬ P.lo + P.own f + 16 ≤ (sp a0).toNat + P.guard) :
    (sp a0).toNat - P.lo < P.own f ∧ ∃ b, Reach (contract P M) a0 b ∧ Fault P b := by
  have hg := hP.guard
  have hl := E.low
  exact ⟨by omega, (h _ _ _ E).resolve_left hs⟩

theorem first {P : Prog X64.Reg} {M : Module} {a b c : X64.State} (h : X64.step a = .next b)
    (k : Reach (contract P M) b c) : Reach (contract P M) a c := .more h k

section Touch

variable {c : Code} {a : X64.State} {pc : BitVec 64} {n : Nat} {r : X64.Reg} {d : BitVec 64}

theorem do_or {v w : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.bin .or .q (.mem ⟨.reg r, none, d⟩) (.imm w)), n))
    (h : X64.load64 a.mem (a.gprs r + d) = some v) (hm : X64.mapped a.mem (a.gprs r + d) 8 = true) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) a.gprs (X64.storeRaw a.mem .q (a.gprs r + d) (v ||| w)) := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨a.gprs, a.xmm, _, X64.flagsLogic .q (v ||| w), _, a.junk, a.fs⟩) ?_⟩
  rw [← BitVec.add_zero (a.gprs r)] at h hm ⊢
  show (a.readMem .q (a.gprs r + 0#64 + d) >>= fun x => a.writeMem .q (a.gprs r + 0#64 + d) (x ||| w) >>= fun s =>
    pure ({ s with flags := X64.flagsLogic .q (x ||| w) }.go (pc + BitVec.ofNat 64 n)) : X64.Exec X64.State) = _
  rw [read_ok h]
  show (a.writeMem .q (a.gprs r + 0#64 + d) (v ||| w) >>= fun s =>
    pure ({ s with flags := X64.flagsLogic .q (v ||| w) }.go (pc + BitVec.ofNat 64 n)) : X64.Exec X64.State) = _
  rw [write_ok hm]
  rfl

theorem no_or {w : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.bin .or .q (.mem ⟨.reg r, none, d⟩) (.imm w)), n))
    (h : X64.load64 a.mem (a.gprs r + d) = none) : X64.step a = .fault (.unmapped (a.gprs r + d)) a := by
  refine fault_at hc hpc hd ?_
  rw [← BitVec.add_zero (a.gprs r)] at h ⊢
  show (a.readMem .q (a.gprs r + 0#64 + d) >>= fun x => a.writeMem .q (a.gprs r + 0#64 + d) (x ||| w) >>= fun s =>
    pure ({ s with flags := X64.flagsLogic .q (x ||| w) }.go (pc + BitVec.ofNat 64 n)) : X64.Exec X64.State) = _
  have h1 : a.readMem .q (a.gprs r + 0#64 + d) = .error (.fault (.unmapped (a.gprs r + 0#64 + d))) := by
    show (match X64.load64 a.mem (a.gprs r + 0#64 + d) with
      | some v => Except.ok v
      | none => Except.error (X64.Stop.fault (.unmapped (a.gprs r + 0#64 + d))) : X64.Exec (BitVec 64)) = _
    rw [h]
  rw [h1]
  rfl

end Touch

section Climb

variable {P : Prog X64.Reg} {M : Module} {f : FnId} {args : List Val} {m0 : Mem} {a0 : X64.State} {c : Code}

theorem page_down {l k s t : Nat} (h : l + 4096 * k ≤ t) (hn : t = s - 4096) (hs : 4096 ≤ s) : l + 4096 * (k + 1) ≤ s := by
  rw [Nat.mul_succ, ← Nat.add_assoc]
  rw [hn] at h
  exact (Nat.le_sub_iff_add_le hs).mp h

theorem climb (hP : P.Ok) (hc : ∀ g, CodeLoaded P.code g → CodeLoaded c g) {t : Nat} (ht : t ≤ P.hi) :
    ∀ (k : Nat) (pc : BitVec 64) (a : X64.State), climbs c pc k = true → a.rip = pc → MemOk P t m0 a.mem →
      (sp a).toNat + 8 ≤ t → P.lo ≤ (sp a).toNat →
      P.lo + 4096 * k ≤ (sp a).toNat ∨ ∃ b, Reach (contract P M) a b ∧ Fault P b := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ h; exact .inl (by omega)
  | succ k ih =>
    intro pc a hk hpc hm h1 h2
    unfold climbs at hk
    split at hk
    · rename_i r v n hd1
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨⟨rfl, rfl⟩, hk⟩ := hk
      split at hk
      · rename_i q d w j hd2
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hk⟩ := hk
        have hg := hP.guard
        have hl := hP.low
        have hh := hP.hi
        obtain ⟨b1, D1⟩ := do_sub (hc _ hm.code) hpc hd1
        have hs : sp b1 = sp a - 4096#64 := by
          show b1.gprs X64.Reg.rsp = _
          rw [D1.gprs]
          exact upd_same _ _ _
        have hn : (sp b1).toNat = (sp a).toNat - 4096 := by rw [hs]; exact sub_toNat (k := 4096) (by omega)
        have hm1 : MemOk P t m0 b1.mem := by rw [D1.mem]; exact hm
        have h0 : b1.gprs X64.Reg.rsp + 0#64 = sp b1 := BitVec.add_zero _
        by_cases h3 : P.lo ≤ (sp b1).toNat
        · obtain ⟨v, hv⟩ := load64_some (hm1.mapped (a := sp b1) h3 (by omega) hh)
          obtain ⟨b2, D2⟩ := do_or (hc _ hm1.code) D1.rip hd2 (by rw [h0]; exact hv)
            (by rw [h0]; exact X64Leaf.mapped_iff.mpr (hm1.mapped h3 (by omega) hh))
          have hs2 : sp b2 = sp b1 := congrFun D2.gprs X64.Reg.rsp
          have hm2 : MemOk P t m0 b2.mem := by
            rw [D2.mem, h0]
            exact hm1.store hP ht h3 (by omega)
          rcases ih _ b2 hk D2.rip hm2 (by rw [hs2]; omega) (by rw [hs2]; exact h3) with h4 | ⟨b, h4, h5⟩
          · rw [hs2] at h4
            exact .inl (page_down h4 hn (Nat.le_trans (Nat.le_trans hg hl) h2))
          · exact .inr ⟨b, first D1.step (first D2.step h4), h5⟩
        · have h4 : P.InGuard (sp b1) := ⟨by omega, by omega⟩
          have h5 := no_or (hc _ hm1.code) D1.rip hd2 (by rw [h0]; exact load64_none (hm1.guard _ h4))
          rw [h0] at h5
          exact .inr ⟨b1, first D1.step (.here _), Fault.of h5 h4⟩
      · cases hk
    · cases hk

theorem climbed (hP : P.Ok) (hc : ∀ g, CodeLoaded P.code g → CodeLoaded (P.body f) g) {fr : Frame}
    (h : fr.climbed (P.body f) = true) (E : Enter P M f args m0 a0) :
    P.lo + 8 + 4096 * (fr.locals / 4096) ≤ (sp a0).toNat ∨ ∃ b, Reach (contract P M) a0 b ∧ Fault P b := by
  have hg := hP.guard
  have hl := hP.low
  have hh := hP.hi
  have hlow := E.low
  have hhi := E.high
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  unfold Frame.climbed at h
  split at h
  · rename_i r n hd1
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i p q m hd2
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := sub_toNat (k := 8) (by omega)
      by_cases h3 : P.lo ≤ (sp a0 - 8#64).toNat
      · obtain ⟨b1, D1⟩ := do_push (hc _ E.mem.code) E.pc hd1
          (X64Leaf.mapped_iff.mpr (E.mem.mapped h3 (by omega) hh))
        have hm1 : MemOk P (P.top f (sp a0).toNat) m0 b1.mem := by
          rw [D1.mem]; exact E.mem.store hP hhi h3 (by omega)
        obtain ⟨b2, D2⟩ := do_mov (hc _ hm1.code) D1.rip hd2
        have hs : sp b2 = sp a0 - 8#64 := by show b2.gprs X64.Reg.rsp = _; rw [D2.gprs, D1.gprs]; rfl
        rcases climb (M := M) hP hc hhi _ _ b2 h D2.rip (by rw [D2.mem]; exact hm1) (by rw [hs]; omega) (by rw [hs]; exact h3)
          with h4 | ⟨b, h4, h5⟩
        · rw [hs] at h4
          exact .inl (by omega)
        · exact .inr ⟨b, first D1.step (first D2.step h4), h5⟩
      · have h4 : P.InGuard (sp a0 - 8#64) := ⟨by omega, by omega⟩
        exact .inr ⟨a0, .here _, Fault.of (no_push (hc _ E.mem.code) E.pc hd1 (E.mem.unmapped h4.1 h4.2)) h4⟩
    · cases h
  · cases h

theorem climbed_probed (hP : P.Ok) (hc : ∀ g, CodeLoaded P.code g → CodeLoaded (P.body f) g) {fr : Frame}
    (h : fr.climbed (P.body f) = true) (hown : P.own f ≤ 24 + fr.locals) (hg : 32 + fr.locals % 4096 ≤ P.guard) :
    Probed P M f := by
  intro args m0 a0 E
  rcases climbed hP hc h E with h1 | h1
  · exact .inl (by omega)
  · exact .inr h1

end Climb

end Leaf.X
