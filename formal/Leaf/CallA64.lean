import Leaf.Stack
import A64Leaf.PrologueSound

set_option autoImplicit false

namespace Leaf.A

open Ir (World Module Mem Val FnId Dest)
open A64Leaf (Code TrapEnv CodeMatchesText trapKindCode readReg calleeSavedNoLr)
open X64Leaf (CodeLoaded MemAgree)

def _root_.Leaf.Prog.edge (P : Prog A64.Reg) (f : FnId) (s : Nat) : Nat := s + (P.abi f).stack

def place (a : A64.State) : Loc A64.Reg → Option (BitVec 64)
  | .reg r => some (readReg a r)
  | .mem off => X64.load64 a.mem (a.sp + BitVec.ofNat 64 off)

def InOut (P : Prog A64.Reg) (M : Module) (f : FnId) (a0 : A64.State) (x : BitVec 64) : Prop :=
  ∃ r, (P.abi f).out = some r ∧ ∃ i, i < outSize M f ∧ x = readReg a0 r + BitVec.ofNat 64 i

def holder (t : String) (a : A64.State) : BitVec 64 := if A64Leaf.inX28 t then readReg a 28#5 else a.sysregs .tpidr_el0

def Block (M : Module) (m : Mem) (a : A64.State) : Prop := holder M.tab.target a = m.thread

def SysSame (M : Module) (a b : A64.State) : Prop :=
  A64Leaf.inX28 M.tab.target = false → a.sysregs .tpidr_el0 = b.sysregs .tpidr_el0

theorem SysSame.trans {M : Module} {a b c : A64.State} (h : SysSame M a b) (k : SysSame M b c) : SysSame M a c := fun t => Eq.trans (h t) (k t)

theorem SysSame.of {M : Module} {a b : A64.State} (h : a.sysregs = b.sysregs) : SysSame M a b := fun _ => congrFun h _

theorem Block.sys {M : Module} {m : Mem} {a : A64.State} (h : Block M m a) (t : A64Leaf.inX28 M.tab.target = false) :
    a.sysregs .tpidr_el0 = m.thread := by
  unfold Block holder at h
  rwa [t] at h

theorem Block.reg {M : Module} {m : Mem} {a : A64.State} (h : Block M m a) (t : A64Leaf.inX28 M.tab.target = true) :
    readReg a 28#5 = m.thread := by
  unfold Block holder at h
  rwa [t] at h

theorem Block.of {M : Module} {m : Mem} {a : A64.State}
    (h : A64Leaf.inX28 M.tab.target = false → a.sysregs .tpidr_el0 = m.thread)
    (k : A64Leaf.inX28 M.tab.target = true → readReg a 28#5 = m.thread) : Block M m a := by
  unfold Block holder
  cases t : A64Leaf.inX28 M.tab.target with
  | false => exact h t
  | true => exact k t

theorem Block.keep {M : Module} {m0 m : Mem} {a0 a : A64.State} (h : Block M m0 a0) (hs : SysSame M a a0)
    (hr : A64Leaf.inX28 M.tab.target = true → readReg a 28#5 = readReg a0 28#5) (hm : m.thread = m0.thread) : Block M m a :=
  .of (fun t => (hs t).trans ((h.sys t).trans hm.symm)) fun t => (hr t).trans ((h.reg t).trans hm.symm)

structure Enter (P : Prog A64.Reg) (M : Module) (f : FnId) (args : List Val) (m : Mem) (a : A64.State) : Prop where
  head : ∃ h b, M.head? f = some h ∧ M.block? f 0 = some b ∧ h.hasBody = true ∧ h.variadic = false ∧
    b.params.map Prod.snd = h.params ∧
    ArgsHeld (place a) M.tab.types h.params args (P.abi f).args
  typed : Ir.ArgsOk M f args
  pc : a.pc = (P.body f).base
  align : a.sp.toNat % 16 = 0
  low : P.lo ≤ a.sp.toNat + P.guard / 2
  high : P.edge f a.sp.toNat ≤ P.hi
  mem : MemOk P (P.edge f a.sp.toNat) m a.mem
  back : P.loops f = false → (P.body f).inBounds (readReg a A64.Reg.lr) 1 = false
  out : (∀ r, (P.abi f).out = some r → (readReg a r).toNat + outSize M f ≤ 2 ^ 64) ∧
    ∀ x, InOut P M f a x → (∃ b : BitVec 8, a.mem x = some b) ∧ ¬ Below P (P.edge f a.sp.toNat) x ∧
      P.code.inBounds x 1 = false ∧ ∀ r ∈ m.live, r.has x 1 = false
  block : Block M m a

structure Leave (P : Prog A64.Reg) (M : Module) (f : FnId) (m0 : Mem) (a0 : A64.State) (v : Option Val) (m : Mem)
    (a : A64.State) : Prop where
  pc : a.pc = readReg a0 A64.Reg.lr
  sp : a.sp = a0.sp
  regs : ∀ r ∈ calleeSavedNoLr, readReg a r = readReg a0 r
  mem : MemOk P (P.edge f a0.sp.toNat) m a.mem
  live : Fresh m0 a0.mem m
  slots : ∀ r ∈ m0.live, r.kind = .slot → r ∈ m.live
  maps : Maps m0 a0.mem a.mem
  value : ∃ h, M.head? f = some h ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => match (P.abi f).out with
      | none => Held (fun r => some (readReg a r)) M.tab.types t v (P.abi f).ret
      | some r => M.tab.types.ok t v ∧ ImageAt a.mem (M.tab.types.store t v) (readReg a0 r)
    | _, _ => False
  kept : ∀ (x : BitVec 64) (b : BitVec 8), a0.mem x = some b → ¬ Below P (P.edge f a0.sp.toNat) x →
    (∀ r ∈ m0.live, r.has x 1 = false) → ¬ InOut P M f a0 x → a.mem x = some b
  sys : SysSame M a a0
  thread : m.thread = m0.thread

def Trapped (P : Prog A64.Reg) (k : Ir.TrapKind) (st : Option Nat) (m : Mem) (a : A64.State) : Prop :=
  CodeLoaded P.code a.mem ∧ MemAgree m a.mem ∧
    (((A64.step a = .trap (.brk (BitVec.ofNat 16 (0x100 + trapKindCode k))) a ∨ A64.step a = .fault (.udf 0#16) a) ∧
        P.tenv.siteAt a.pc = some (k, st)) ∨
      (P.tenv.handlerPc = some a.pc ∧ a.readGpr 0#5 .w = BitVec.ofNat 64 (trapKindCode k) ∧
        ∃ n, st = some n ∧ n < 2 ^ 32 ∧ a.readGpr 1#5 .w = BitVec.ofNat 64 n))

def Fault (P : Prog A64.Reg) (a : A64.State) : Prop :=
  ∃ (x : BitVec 64) (i : Nat), A64.step a = .fault (.memUnmapped x) a ∧ i < 16 ∧ P.InGuard (x + BitVec.ofNat 64 i)

def contract (P : Prog A64.Reg) (M : Module) : Contract where
  State := A64.State
  next a b := A64.step a = .next b
  talk _ _ _ := False
  room a := a.sp.toNat - P.lo
  size := P.size
  own := P.own
  enter := Enter P M
  leave f _ m0 a0 v m a := Leave P M f m0 a0 v m a
  trap := Trapped P
  fault := Fault P
  halt _ _ _ _ := False

theorem contract_sole (P : Prog A64.Reg) (M : Module) : (contract P M).Sole where
  next h k := A64.StepOut.next.inj (Eq.trans (Eq.symm h) k)
  talk h := h.elim
  apart _ h := h

structure InFrame (P : Prog A64.Reg) (M : Module) (f : FnId) (sv : List (A64.Reg × Nat)) (m0 : Mem) (a0 : A64.State)
    (m : Mem) (a : A64.State) : Prop where
  fp : readReg a A64.Reg.fp = a0.sp - 16#64
  old : X64.load64 a.mem (a0.sp - 16#64) = some (readReg a0 A64.Reg.fp)
  link : X64.load64 a.mem (a0.sp - 8#64) = some (readReg a0 A64.Reg.lr)
  saved : ∀ p ∈ sv, X64.load64 a.mem (a0.sp - BitVec.ofNat 64 (16 + p.2)) = some (readReg a0 p.1)
  regs : ∀ r ∈ calleeSavedNoLr, r ≠ A64.Reg.fp → r ∉ sv.map Prod.fst → readReg a r = readReg a0 r
  mem : MemOk P (P.edge f a0.sp.toNat) m a.mem
  live : Fresh m0 a0.mem m
  slots : ∀ r ∈ m0.live, r.kind = .slot → r ∈ m.live
  maps : Maps m0 a0.mem a.mem
  kept : ∀ (x : BitVec 64) (b : BitVec 8), a0.mem x = some b → ¬ Below P (P.edge f a0.sp.toNat) x →
    (∀ r ∈ m0.live, r.has x 1 = false) → ¬ InOut P M f a0 x → a.mem x = some b
  sys : SysSame M a a0
  thread : m.thread = m0.thread

theorem Leave.block {P : Prog A64.Reg} {M : Module} {f : FnId} {m0 m : Mem} {a0 a : A64.State} {v : Option Val}
    (L : Leave P M f m0 a0 v m a) (h : Block M m0 a0) : Block M m a := h.keep L.sys (fun _ => L.regs _ (by decide)) L.thread

theorem InFrame.block {P : Prog A64.Reg} {M : Module} {f : FnId} {sv : List (A64.Reg × Nat)} {m0 m : Mem} {a0 a : A64.State}
    (F : InFrame P M f sv m0 a0 m a) (h : Block M m0 a0) (hv : A64Leaf.inX28 M.tab.target = true → 28#5 ∉ sv.map Prod.fst) : Block M m a :=
  h.keep F.sys (fun t => F.regs _ (by decide) (by decide) (hv t)) F.thread

theorem Leave.word {P : Prog A64.Reg} (hP : P.Ok) {M : Module} {g : FnId} {t : Nat} {m0 m : Mem} {b0 b : A64.State}
    {v : Option Val} (h : MemOk P t m0 b0.mem) (ht : t ≤ P.hi) (L : Leave P M g m0 b0 v m b)
    (ho : (P.abi g).out = none) {a : BitVec 64} (hs : P.lo ≤ a.toNat) (h1 : P.edge g b0.sp.toNat ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ t) : X64.load64 b.mem a = X64.load64 b0.mem a := by
  have hh := hP.hi
  refine load64_congr fun j hj => ?_
  have e := off_add (a := a) (by omega) hj
  unfold Prog.edge at h1
  obtain ⟨c, hc⟩ := h.stack (a + BitVec.ofNat 64 j) (by omega) (by omega)
  rw [hc]
  refine L.kept _ _ hc (fun hb => ?_) (fun r hr => ?_) (fun hx => ?_)
  · have := hb.2
    unfold Prog.edge at this
    omega
  · cases hq : r.has (a + BitVec.ofNat 64 j) 1 with
    | false => rfl
    | true =>
      have hlow := hP.low
      exact absurd (⟨by omega, by omega⟩ : Below P t (a + BitVec.ofNat 64 j)) (h.off r hr _ hq).1
  · obtain ⟨r, hr, _⟩ := hx
    rw [ho] at hr
    cases hr

theorem InFrame.call {P : Prog A64.Reg} (hP : P.Ok) {M : Module} {f g : FnId} {sv : List (A64.Reg × Nat)} {m0 m m' : Mem}
    {a0 a a' : A64.State} {v : Option Val} (F : InFrame P M f sv m0 a0 m a)
    (hhi : P.edge f a0.sp.toNat ≤ P.hi) (L : Leave P M g m a v m' a') (ho : (P.abi g).out = none)
    (hl : P.lo ≤ a0.sp.toNat) (hd : P.edge g a.sp.toNat + 16 ≤ a0.sp.toNat)
    (hv : ∀ p ∈ sv, P.edge g a.sp.toNat + 16 + p.2 ≤ a0.sp.toNat) (hn : ∀ p ∈ sv, 16 + p.2 ≤ P.guard) : InFrame P M f sv m0 a0 m' a' := by
  have hh := hP.hi
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hg : P.edge g a.sp.toNat = a.sp.toNat + (P.abi g).stack := rfl
  have hsub : ∀ k : Nat, k ≤ a0.sp.toNat → (a0.sp - BitVec.ofNat 64 k).toNat = a0.sp.toNat - k := by
    intro k hk
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := a0.sp.isLt
    omega
  have h8 : (a0.sp - 8#64).toNat = a0.sp.toNat - 8 := hsub 8 (by omega)
  have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := hsub 16 (by omega)
  have hgg := hP.guard
  have l16 := F.mem.load_low F.old (by omega)
  have hbp : A64.Reg.fp ∈ calleeSavedNoLr := by decide
  refine ⟨(L.regs _ hbp).trans F.fp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, L.sys.trans F.sys, L.thread.trans F.thread⟩
  · rw [L.word hP F.mem hhi ho l16 (by omega) (by omega)]; exact F.old
  · rw [L.word hP F.mem hhi ho (by omega) (by omega) (by omega)]; exact F.link
  · intro p hp
    have h1 := hv p hp
    have h2 := hsub (16 + p.2) (by omega)
    have h3 := F.mem.load_low (F.saved p hp) (by have := hn p hp; omega)
    rw [L.word hP F.mem hhi ho h3 (by omega) (by omega)]
    exact F.saved p hp
  · intro r hr hne hn
    rw [L.regs r hr]
    exact F.regs r hr hne hn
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

theorem reg_write {a : A64.State} {r q : A64.Reg} {v : BitVec 64} (h : q ≠ r) : readReg (a.writeGpr r .x v) q = readReg a q := by
  unfold readReg A64.State.readGpr A64.State.writeGpr
  split
  · split
    · dsimp only
      rw [ite_eq_right fun e => h (BitVec.eq_of_toNat_eq e)]
    · rfl
  · rfl

theorem reg_same {a : A64.State} {r : A64.Reg} {v : BitVec 64} (h : r.toNat < 31) : readReg (a.writeGpr r .x v) r = v := by
  unfold readReg A64.State.readGpr A64.State.writeGpr
  rw [dite_eq_left h, ite_eq_left h]
  dsimp only
  rw [ite_eq_left rfl]
  rfl

theorem write_sys {a : A64.State} {r : A64.Reg} {v : BitVec 64} : (a.writeGpr r .x v).sysregs = a.sysregs := by
  unfold A64.State.writeGpr
  split <;> rfl

theorem write_same {a : A64.State} {r : A64.Reg} {v : BitVec 64} : (a.writeGpr r .x v).sp = a.sp ∧ (a.writeGpr r .x v).mem = a.mem := by
  unfold A64.State.writeGpr
  split <;> exact ⟨rfl, rfl⟩

structure Places (abi : Abi A64.Reg) : Prop where
  regs : ∀ q ∈ abi.args, Loc.reg A64.Reg.lr ∉ q

structure Takes (M : Module) (abi : Abi A64.Reg) (g : FnId) (as : List Val) (a : A64.State) : Prop where
  head : ∃ h b, M.head? g = some h ∧ M.block? g 0 = some b ∧ h.hasBody = true ∧ h.variadic = false ∧
    b.params.map Prod.snd = h.params ∧ ArgsHeld (place a) M.tab.types h.params as abi.args
  typed : Ir.ArgsOk M g as

structure Back (P : Prog A64.Reg) (M : Module) (f g : FnId) (sv : List (A64.Reg × Nat)) (m0 : Mem) (a0 a : A64.State)
    (v : Option Val) (m : Mem) (b : A64.State) : Prop where
  pc : b.pc = a.pc + 4#64
  sp : b.sp = a.sp
  regs : ∀ r ∈ calleeSavedNoLr, readReg b r = readReg a r
  frame : InFrame P M f sv m0 a0 m b
  words : ∀ x : BitVec 64, P.lo ≤ x.toNat → P.edge g a.sp.toNat ≤ x.toNat → x.toNat + 8 ≤ P.edge f a0.sp.toNat →
    X64.load64 b.mem x = X64.load64 a.mem x
  value : ∃ h, M.head? g = some h ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => Held (fun r => some (readReg b r)) M.tab.types t v (P.abi g).ret
    | _, _ => False

structure Site (P : Prog A64.Reg) (f g : FnId) (sv : List (A64.Reg × Nat)) (a0 a : A64.State) : Prop where
  code : ∃ w imm, P.code.decodeAt a.pc = some (w, .bl imm) ∧ a.pc + (imm.signExtend 64 <<< 2) = (P.body g).base
  aligned : a.pc.toNat % 4 = 0
  inside : P.code.inBounds a.pc 4 = true
  align : a.sp.toNat % 16 = 0
  down : P.edge g a.sp.toNat + 16 ≤ a0.sp.toNat
  saved : ∀ p ∈ sv, P.edge g a.sp.toNat + 16 + p.2 ≤ a0.sp.toNat ∧ 16 + p.2 ≤ P.guard
  size : a0.sp.toNat ≤ a.sp.toNat + P.size f
  near : P.lo ≤ a.sp.toNat + P.guard / 2
  back : P.loops g = false → (P.body g).inBounds (a.pc + 4#64) 1 = false

section Turns

variable {P : Prog A64.Reg} {M : Module} {f g : FnId} {args as : List Val} {sv : List (A64.Reg × Nat)} {m0 m : Mem}
  {a0 a : A64.State}

theorem call_here (hP : P.Ok) (hhi : P.edge f a0.sp.toNat ≤ P.hi) (hlo : P.lo ≤ a0.sp.toNat) (F : InFrame P M f sv m0 a0 m a)
    (S : Site P f g sv a0 a) (hq : Places (P.abi g)) (ho : (P.abi g).out = none) (A : Takes M (P.abi g) g as a) (hb : Block M m0 a0)
    (hv : A64Leaf.inX28 M.tab.target = true → 28#5 ∉ sv.map Prod.fst) :
    ∃ b, A64.step a = .next b ∧ Enter P M g as m b ∧ b.sp.toNat - P.lo < a0.sp.toNat - P.lo ∧
      a0.sp.toNat - P.lo ≤ b.sp.toNat - P.lo + P.size f ∧
      ∀ v m' b', Leave P M g m b v m' b' → Back P M f g sv m0 a0 a v m' b' := by
  obtain ⟨w, imm, hd, htgt⟩ := S.code
  have hgg := hP.guard
  have hgl := hP.low
  have s1 := S.down
  have s2 := S.size
  have hge : P.edge g a.sp.toNat = a.sp.toNat + (P.abi g).stack := rfl
  have hfe : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := by
    rw [BitVec.toNat_sub]
    have := a0.sp.isLt
    show (2 ^ 64 - 16 + a0.sp.toNat) % 2 ^ 64 = _
    omega
  have l16 := F.mem.load_low F.old (by omega)
  have hs := A64Leaf.code_step_eq_execInstr (a := a) F.mem.code S.aligned S.inside hd
  obtain ⟨w1, w2⟩ := write_same (a := a) (r := A64.Reg.lr) (v := a.pc + 4#64)
  let b : A64.State := (a.writeGpr A64.Reg.lr .x (a.pc + 4#64)).setPc (a.pc + (imm.signExtend 64 <<< 2))
  have b1 : b.sp = a.sp := w1
  have b2 : b.mem = a.mem := w2
  have b6 : b.sysregs = a.sysregs := write_sys (a := a) (r := A64.Reg.lr) (v := a.pc + 4#64)
  have b3 : ∀ r, r ≠ A64.Reg.lr → readReg b r = readReg a r := fun r hr => reg_write hr
  have b4 : readReg b A64.Reg.lr = a.pc + 4#64 := reg_same (a := a) (by decide)
  have b5 : ∀ r ∈ calleeSavedNoLr, readReg b r = readReg a r := fun r hr => b3 r (by rintro rfl; revert hr; decide)
  have Fb : InFrame P M f sv m0 a0 m b :=
    ⟨(b5 _ (by decide)).trans F.fp, by rw [b2]; exact F.old, by rw [b2]; exact F.link, fun p hp => by rw [b2]; exact F.saved p hp,
      fun r h1 h2 h3 => (b5 r h1).trans (F.regs r h1 h2 h3), by rw [b2]; exact F.mem, F.live, F.slots, by rw [b2]; exact F.maps,
      by rw [b2]; exact F.kept, (SysSame.of b6).trans F.sys, F.thread⟩
  have hsent : ∀ q ∈ (P.abi g).args, ∀ p ∈ q, place a p = place b p := by
    intro q hq1 p hp
    cases p with
    | reg r =>
      show some (readReg a r) = some (readReg b r)
      rw [b3 r]
      rintro rfl
      exact hq.regs q hq1 hp
    | mem off =>
      show X64.load64 a.mem (a.sp + _) = X64.load64 b.mem (b.sp + _)
      rw [b1, b2]
  refine ⟨b, hs, ?_, by rw [b1]; omega, by rw [b1]; omega, fun v m' b' L => ?_⟩
  · obtain ⟨h, b0, h1, h2, h3, h4, h6, h7⟩ := A.head
    refine ⟨⟨h, b0, h1, h2, h3, h4, h6, args_congr h7 hsent⟩, A.typed, htgt, by rw [b1]; exact S.align, by rw [b1]; exact S.near,
      by rw [b1]; omega, by rw [b1]; exact Fb.mem.less (by omega), fun hq1 => by rw [b4]; exact S.back hq1,
      ⟨fun r hr => (by rw [ho] at hr; cases hr), fun x hx => ?_⟩, Fb.block hb hv⟩
    obtain ⟨r, hr, _⟩ := hx
    rw [ho] at hr
    cases hr
  · refine ⟨L.pc.trans b4, L.sp.trans b1, fun r hr => (L.regs r hr).trans (b5 r hr),
      Fb.call hP hhi L ho hlo (by rw [b1]; exact s1) (fun p hp => by rw [b1]; exact (S.saved p hp).1) fun p hp => (S.saved p hp).2,
      fun x h1 h2 h3 => ?_, ?_⟩
    · rw [L.word hP Fb.mem hhi ho h1 (by rw [b1]; exact h2) h3, b2]
    · obtain ⟨h, h1, h2⟩ := L.value
      refine ⟨h, h1, ?_⟩
      rw [ho] at h2
      exact h2

theorem turn_call {W : World} {calls : FnId → List FnId} {R : Ir.State → A64.State → Prop} {s t : Ir.State}
    {a1 : A64.State} {d : Dest} {fr : Ir.Frame} (hP : P.Ok) (hhi : P.edge f a0.sp.toNat ≤ P.hi) (hlo : P.lo ≤ a0.sp.toNat)
    (hr : Ir.Runs W M s [] t) (hc : AtCall W.toFixed M t g as d [fr]) (hf : fr.fn = f) (hg : g ∈ calls f)
    (hm : Reach (contract P M) a1 a) (F : InFrame P M f sv m0 a0 t.mem a) (S : Site P f g sv a0 a) (hq : Places (P.abi g))
    (ho : (P.abi g).out = none) (A : Takes M (P.abi g) g as a) (hb : Block M m0 a0)
    (hv : A64Leaf.inX28 M.tab.target = true → 28#5 ∉ sv.map Prod.fst)
    (hR : ∀ v m' b, Back P M f g sv m0 a0 a v m' b → R ⟨[{ fr with env := Ir.give fr.env d v }], m'⟩ b) :
    Turn (contract P M) W M calls f args m0 a0 R s a1 := by
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := call_here hP hhi hlo F S hq ho A hb hv
  exact .call t g as d fr b hr hc hf hg (Moves.of_goes hm h1) ⟨h2, h3, h4, fun _ _ _ v m' b' _ _ L => hR v m' b' (h5 v m' b' L)⟩

end Turns

end Leaf.A
