import Leaf.Stack
import X64Leaf.Sim.Decode

set_option autoImplicit false

namespace Leaf.X

open Ir (World Module Mem Val FnId)
open A64Leaf (Code TrapEnv CodeMatchesText trapKindCode)
open X64Leaf (CodeLoaded MemAgree calleeSaved)

abbrev sp (a : X64.State) : BitVec 64 := a.gprs X64.Reg.rsp

def _root_.Leaf.Prog.top (P : Prog X64.Reg) (f : FnId) (s : Nat) : Nat := s + 8 + (P.abi f).stack

def place (g : X64.State) : Loc X64.Reg → Option (BitVec 64)
  | .reg r => some (g.gprs r)
  | .mem off => X64.load64 g.mem (sp g + BitVec.ofNat 64 (8 + off))

def InOut (P : Prog X64.Reg) (M : Module) (f : FnId) (a0 : X64.State) (x : BitVec 64) : Prop :=
  ∃ r, (P.abi f).out = some r ∧ ∃ i, i < outSize M f ∧ x = a0.gprs r + BitVec.ofNat 64 i

def Block (m : Mem) (a : X64.State) : Prop := a.fs = m.thread

structure Enter (P : Prog X64.Reg) (M : Module) (f : FnId) (args : List Val) (m : Mem) (a : X64.State) : Prop where
  head : ∃ h b, M.head? f = some h ∧ M.block? f 0 = some b ∧ h.hasBody = true ∧ h.variadic = false ∧
    b.params.map Prod.snd = h.params ∧
    ArgsHeld (place a) M.tab.types h.params args (P.abi f).args
  typed : Ir.ArgsOk M f args
  pc : a.rip = (P.body f).base
  align : (sp a).toNat % 16 = 8
  low : P.lo ≤ (sp a).toNat
  high : P.top f (sp a).toNat ≤ P.hi
  mem : MemOk P (P.top f (sp a).toNat) m a.mem
  back : P.loops f = false → ∀ r, X64.load64 a.mem (sp a) = some r → (P.body f).inBounds r 1 = false
  out : (∀ r, (P.abi f).out = some r → (a.gprs r).toNat + outSize M f ≤ 2 ^ 64) ∧
    ∀ x, InOut P M f a x → (∃ b : BitVec 8, a.mem x = some b) ∧ ¬ Below P (P.top f (sp a).toNat) x ∧
      P.code.inBounds x 1 = false ∧ ∀ r ∈ m.live, r.has x 1 = false
  block : Block m a

structure Leave (P : Prog X64.Reg) (M : Module) (f : FnId) (m0 : Mem) (a0 : X64.State) (v : Option Val) (m : Mem)
    (a : X64.State) : Prop where
  pc : X64.load64 a0.mem (sp a0) = some a.rip
  sp : sp a = sp a0 + 8#64
  regs : ∀ r ∈ calleeSaved, a.gprs r = a0.gprs r
  mem : MemOk P (P.top f (Leaf.X.sp a0).toNat) m a.mem
  live : Fresh m0 a0.mem m
  slots : ∀ r ∈ m0.live, r.kind = .slot → r ∈ m.live
  maps : Maps m0 a0.mem a.mem
  value : ∃ h, M.head? f = some h ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => match (P.abi f).out with
      | none => Held (fun r => some (a.gprs r)) M.tab.types t v (P.abi f).ret
      | some r => a.gprs X64.Reg.rax = a0.gprs r ∧ M.tab.types.ok t v ∧ ImageAt a.mem (M.tab.types.store t v) (a0.gprs r)
    | _, _ => False
  kept : ∀ (x : BitVec 64) (b : BitVec 8), a0.mem x = some b → ¬ Below P (P.top f (Leaf.X.sp a0).toNat) x →
    (∀ r ∈ m0.live, r.has x 1 = false) → ¬ InOut P M f a0 x → a.mem x = some b
  fs : a.fs = a0.fs
  thread : m.thread = m0.thread

def Trapped (P : Prog X64.Reg) (k : Ir.TrapKind) (st : Option Nat) (m : Mem) (a : X64.State) : Prop :=
  CodeLoaded P.code a.mem ∧ MemAgree m a.mem ∧
    ((X64.step a = .fault .ud2 a ∧ P.tenv.siteAt a.rip = some (k, st)) ∨
      (P.tenv.handlerPc = some a.rip ∧ a.gprs X64.Reg.rdi = BitVec.ofNat 64 (trapKindCode k) ∧
        ∃ n, st = some n ∧ n < 2 ^ 32 ∧ a.gprs X64.Reg.rsi = BitVec.ofNat 64 n))

def Fault (P : Prog X64.Reg) (a : X64.State) : Prop :=
  ∃ (x : BitVec 64) (i : Nat), X64.step a = .fault (.unmapped x) a ∧ i < 16 ∧ P.InGuard (x + BitVec.ofNat 64 i)

def contract (P : Prog X64.Reg) (M : Module) : Contract where
  State := X64.State
  next a b := X64.step a = .next b
  talk _ _ _ := False
  room a := (sp a).toNat - P.lo
  size := P.size
  own := P.own
  enter := Enter P M
  leave f _ m0 a0 v m a := Leave P M f m0 a0 v m a
  trap := Trapped P
  fault := Fault P
  halt _ _ _ _ := False

theorem contract_sole (P : Prog X64.Reg) (M : Module) : (contract P M).Sole where
  next h k := X64.StepOut.next.inj (Eq.trans (Eq.symm h) k)
  talk h := h.elim
  apart _ h := h

theorem step_at {c : Code} {a a' : X64.State} {pc : BitVec 64} {i : X64.Instr} {n : Nat} (hc : CodeLoaded c a.mem)
    (hpc : a.rip = pc) (hd : X64Leaf.decodeAt c pc = some (i, n))
    (he : X64.execInstr a (pc + BitVec.ofNat 64 n) i = .ok a') : X64.step a = .next a' := by
  subst hpc
  exact X64Leaf.Sim.Flow.step_ok X64Leaf.Sim.decodeGoal hc hd he

theorem fault_at {c : Code} {a : X64.State} {pc : BitVec 64} {i : X64.Instr} {n : Nat} {k : X64.FaultKind}
    (hc : CodeLoaded c a.mem) (hpc : a.rip = pc) (hd : X64Leaf.decodeAt c pc = some (i, n))
    (he : X64.execInstr a (pc + BitVec.ofNat 64 n) i = .error (.fault k)) : X64.step a = .fault k a := by
  subst hpc
  rw [X64Leaf.Sim.Flow.step_exec X64Leaf.Sim.decodeGoal hc hd, he]
  rfl

structure InFrame (P : Prog X64.Reg) (M : Module) (f : FnId) (sv : List (X64.Reg × Nat)) (m0 : Mem) (a0 : X64.State) (m : Mem)
    (a : X64.State) : Prop where
  rbp : a.gprs X64.Reg.rbp = sp a0 - 8#64
  old : X64.load64 a.mem (sp a0 - 8#64) = some (a0.gprs X64.Reg.rbp)
  ret : X64.load64 a.mem (sp a0) = X64.load64 a0.mem (sp a0)
  saved : ∀ p ∈ sv, X64.load64 a.mem (sp a0 - BitVec.ofNat 64 (8 + p.2)) = some (a0.gprs p.1)
  regs : ∀ r ∈ X64Leaf.savable, r ∉ sv.map Prod.fst → a.gprs r = a0.gprs r
  mem : MemOk P (P.top f (sp a0).toNat) m a.mem
  live : Fresh m0 a0.mem m
  slots : ∀ r ∈ m0.live, r.kind = .slot → r ∈ m.live
  maps : Maps m0 a0.mem a.mem
  kept : ∀ (x : BitVec 64) (b : BitVec 8), a0.mem x = some b → ¬ Below P (P.top f (sp a0).toNat) x →
    (∀ r ∈ m0.live, r.has x 1 = false) → ¬ InOut P M f a0 x → a.mem x = some b
  fs : a.fs = a0.fs
  thread : m.thread = m0.thread

theorem InFrame.block {P : Prog X64.Reg} {M : Module} {f : FnId} {sv : List (X64.Reg × Nat)} {m0 m : Mem} {a0 a : X64.State}
    (F : InFrame P M f sv m0 a0 m a) (h : Block m0 a0) : Block m a := F.fs.trans (Eq.trans h F.thread.symm)

theorem Leave.word {P : Prog X64.Reg} (hP : P.Ok) {M : Module} {g : FnId} {t : Nat} {m0 m : Mem} {b0 b : X64.State}
    {v : Option Val} (h : MemOk P t m0 b0.mem) (ht : t ≤ P.hi) (L : Leave P M g m0 b0 v m b)
    (ho : (P.abi g).out = none) (hs : P.lo ≤ (Leaf.X.sp b0).toNat) {a : BitVec 64} (h1 : P.top g (Leaf.X.sp b0).toNat ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ t) : X64.load64 b.mem a = X64.load64 b0.mem a := by
  have hh := hP.hi
  refine load64_congr fun j hj => ?_
  have e := off_add (a := a) (by omega) hj
  unfold Prog.top at h1
  obtain ⟨c, hc⟩ := h.stack (a + BitVec.ofNat 64 j) (by omega) (by omega)
  rw [hc]
  refine L.kept _ _ hc (fun hb => ?_) (fun r hr => ?_) (fun hx => ?_)
  · have := hb.2
    unfold Prog.top at this
    omega
  · cases hq : r.has (a + BitVec.ofNat 64 j) 1 with
    | false => rfl
    | true =>
      have hlow := hP.low
      exact absurd (⟨by omega, by omega⟩ : Below P t (a + BitVec.ofNat 64 j)) (h.off r hr _ hq).1
  · obtain ⟨r, hr, _⟩ := hx
    rw [ho] at hr
    cases hr

theorem InFrame.call {P : Prog X64.Reg} (hP : P.Ok) {M : Module} {f g : FnId} {sv : List (X64.Reg × Nat)} {m0 m m' : Mem}
    {a0 a a' : X64.State} {v : Option Val} (F : InFrame P M f sv m0 a0 m a)
    (hhi : P.top f (sp a0).toNat ≤ P.hi) (L : Leave P M g m a v m' a') (ho : (P.abi g).out = none)
    (hs : P.lo ≤ (sp a).toNat) (hd : P.top g (sp a).toNat + 8 ≤ (sp a0).toNat)
    (hv : ∀ p ∈ sv, P.top g (sp a).toNat + 8 + p.2 ≤ (sp a0).toNat) : InFrame P M f sv m0 a0 m' a' := by
  have hh := hP.hi
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have hg : P.top g (sp a).toNat = (sp a).toNat + 8 + (P.abi g).stack := rfl
  have hsub : ∀ k : Nat, k ≤ (sp a0).toNat → (sp a0 - BitVec.ofNat 64 k).toNat = (sp a0).toNat - k := by
    intro k hk
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (sp a0).isLt
    omega
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := hsub 8 (by omega)
  have hbp : X64.Reg.rbp ∈ calleeSaved := by decide
  refine ⟨(L.regs _ hbp).trans F.rbp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, L.fs.trans F.fs, L.thread.trans F.thread⟩
  · rw [L.word hP F.mem hhi ho hs (by omega) (by omega)]; exact F.old
  · rw [L.word hP F.mem hhi ho hs (by omega) (by omega)]; exact F.ret
  · intro p hp
    have h1 := hv p hp
    have h2 := hsub (8 + p.2) (by omega)
    rw [L.word hP F.mem hhi ho hs (by omega) (by omega)]
    exact F.saved p hp
  · intro r hr hn
    rw [L.regs r (List.mem_cons_of_mem _ hr)]
    exact F.regs r hr hn
  · exact F.mem.fresh hhi L.mem L.live
  · intro r hr
    rcases L.live r hr with h1 | h1
    · exact F.live r h1
    · refine .inr fun x hx => ?_
      rcases h1 x hx with h2 | ⟨q, hq, h2⟩
      · cases hc : a0.mem x with
        | none => exact .inl rfl
        | some b =>
          refine .inr (Classical.byContradiction fun hn => ?_)
          obtain ⟨c, hc'⟩ := F.maps x b hc fun q hq => by
            cases hz : q.has x 1 with
            | false => rfl
            | true => exact absurd ⟨q, hq, hz⟩ hn
          rw [h2] at hc'
          cases hc'
      · rcases F.live q hq with h3 | h3
        · exact .inr ⟨q, h3, h2⟩
        · exact h3 x (.inl h2)
  · exact fun r hr hk => L.slots r (F.slots r hr hk) hk
  · intro x b hb hn
    obtain ⟨c, hc⟩ := F.maps x b hb hn
    refine L.maps x c hc fun r hr => ?_
    cases hz : r.has x 1 with
    | false => rfl
    | true =>
      rcases F.live r hr with h1 | h1
      · rw [hn r h1] at hz; cases hz
      · rcases h1 x (.inl hz) with h2 | ⟨q, hq, h2⟩
        · rw [hb] at h2; cases h2
        · rw [hn q hq] at h2; cases h2
  · intro x b hb h1 h2 h3
    refine L.kept x b (F.kept x b hb h1 h2 h3) (fun h4 => h1 ⟨h4.1, by have := h4.2; omega⟩) (fun r hr => ?_) (fun h4 => ?_)
    · cases hz : r.has x 1 with
      | false => rfl
      | true =>
        rcases F.live r hr with h5 | h5
        · rw [h2 r h5] at hz; cases hz
        · rcases h5 x (.inl hz) with h6 | ⟨q, hq, h6⟩
          · rw [hb] at h6; cases h6
          · rw [h2 q hq] at h6; cases h6
    · obtain ⟨r, hr, _⟩ := h4
      rw [ho] at hr
      cases hr

theorem InFrame.store {P : Prog X64.Reg} (hP : P.Ok) {M : Module} {f : FnId} {sv : List (X64.Reg × Nat)} {m0 m : Mem}
    {a0 a b : X64.State} (F : InFrame P M f sv m0 a0 m a) (hhi : P.top f (sp a0).toNat ≤ P.hi) {x v : BitVec 64}
    (h1 : P.lo ≤ x.toNat) (h2 : x.toNat + 16 ≤ (sp a0).toNat) (hv : ∀ p ∈ sv, x.toNat + 16 + p.2 ≤ (sp a0).toNat)
    (hm : b.mem = X64.storeRaw a.mem .q x v) (hr : ∀ r ∈ calleeSaved, b.gprs r = a.gprs r) (hfs : b.fs = a.fs) :
    InFrame P M f sv m0 a0 m b := by
  have hh := hP.hi
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have hsub : ∀ k : Nat, k ≤ (sp a0).toNat → (sp a0 - BitVec.ofNat 64 k).toNat = (sp a0).toNat - k := by
    intro k hk
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (sp a0).isLt
    omega
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := hsub 8 (by omega)
  have hbp : X64.Reg.rbp ∈ calleeSaved := by decide
  refine ⟨(hr _ hbp).trans F.rbp, ?_, ?_, ?_, ?_, ?_, F.live, F.slots, ?_, ?_, hfs.trans F.fs, F.thread⟩
  · rw [hm, load64_other (.inr (by omega)) (by omega) (by omega)]; exact F.old
  · rw [hm, load64_other (.inr (by omega)) (by omega) (by omega)]; exact F.ret
  · intro p hp
    have h3 := hv p hp
    have h4 := hsub (8 + p.2) (by omega)
    rw [hm, load64_other (.inr (by omega)) (by omega) (by omega)]
    exact F.saved p hp
  · intro r h3 h4
    rw [hr r (List.mem_cons_of_mem _ h3)]
    exact F.regs r h3 h4
  · rw [hm]; exact F.mem.store hP hhi h1 (by omega)
  · intro y c hc hn
    rw [hm]
    exact store_some _ _ _ _ (F.maps y c hc hn)
  · intro y c hc h3 h4 h5
    rw [hm, store_other _ _ _ _ ?_]
    · exact F.kept y c hc h3 h4 h5
    · intro j hj e
      refine h3 ⟨?_, ?_⟩
      · rw [e, off_add (by omega) hj]; omega
      · rw [e, off_add (by omega) hj]; omega

theorem InFrame.regs_only {P : Prog X64.Reg} {M : Module} {f : FnId} {sv : List (X64.Reg × Nat)} {m0 m : Mem}
    {a0 a b : X64.State} (F : InFrame P M f sv m0 a0 m a) (hm : b.mem = a.mem)
    (hr : ∀ r ∈ calleeSaved, b.gprs r = a.gprs r) (hfs : b.fs = a.fs) : InFrame P M f sv m0 a0 m b := by
  have hbp : X64.Reg.rbp ∈ calleeSaved := by decide
  exact ⟨(hr _ hbp).trans F.rbp, hm ▸ F.old, hm ▸ F.ret, fun p hp => hm ▸ F.saved p hp,
    fun r h1 h2 => (hr r (List.mem_cons_of_mem _ h1)).trans (F.regs r h1 h2), hm ▸ F.mem, F.live, F.slots, hm ▸ F.maps,
    fun x c h1 h2 h3 h4 => hm ▸ F.kept x c h1 h2 h3 h4, hfs.trans F.fs, F.thread⟩

end Leaf.X
