import Leaf.Probed

set_option autoImplicit false

namespace Leaf.X

open Ir (Module Mem Val FnId)
open A64Leaf (Code)
open X64Leaf (CodeLoaded decodeAt calleeSaved savable)

def follow (c : Code) : BitVec 64 → List X64.Instr → Option (BitVec 64)
  | pc, [] => some pc
  | pc, i :: is =>
    match decodeAt c pc with
    | some (j, n) => if j = i then follow c (pc + BitVec.ofNat 64 n) is else none
    | none => none

theorem follow_cons {c : Code} {pc e : BitVec 64} {i : X64.Instr} {is : List X64.Instr} (h : follow c pc (i :: is) = some e) :
    ∃ n, decodeAt c pc = some (i, n) ∧ follow c (pc + BitVec.ofNat 64 n) is = some e := by
  unfold follow at h
  split at h
  · rename_i j n hd
    split at h
    · rename_i he
      exact ⟨n, he ▸ hd, h⟩
    · cases h
  · cases h

theorem follow_nil {c : Code} {pc e : BitVec 64} (h : follow c pc [] = some e) : pc = e := by
  unfold follow at h
  exact Option.some.inj h

namespace Asm

def push (r : X64.Reg) : X64.Instr := .mem (.push (.reg r))
def mov (r q : X64.Reg) : X64.Instr := .alu (.mov .q (.reg r) (.reg q))
def subI (r : X64.Reg) (v : Nat) : X64.Instr := .alu (.bin .sub .q (.reg r) (.imm (BitVec.ofNat 64 v)))
def addI (r : X64.Reg) (v : Nat) : X64.Instr := .alu (.bin .add .q (.reg r) (.imm (BitVec.ofNat 64 v)))
def subR (r q : X64.Reg) : X64.Instr := .alu (.bin .sub .q (.reg r) (.reg q))
def cmpR (r q : X64.Reg) : X64.Instr := .alu (.bin .cmp .q (.reg r) (.reg q))
def peek (r : X64.Reg) : X64.Instr := .alu (.bin .cmp .q (.mem ⟨.reg r, none, 0#64⟩) (.imm 0#64))
def touch : X64.Instr := .alu (.bin .or .q (.mem ⟨.reg X64.Reg.rsp, none, 0#64⟩) (.imm 0#64))
def word (r : X64.Reg) (d : BitVec 64) : X64.Instr := .alu (.mov .q (.reg r) (.mem ⟨.rip, none, d⟩))
def count (r : X64.Reg) (v : Nat) : X64.Instr := .alu (.mov .d (.reg r) (.imm (BitVec.ofNat 64 v)))
def jmp (d : BitVec 64) : X64.Instr := .flow (.jmp d)
def jcc (k : X64.Cond) (d : BitVec 64) : X64.Instr := .flow (.jcc k d)

def start : List X64.Instr := [push X64.Reg.rbp, mov X64.Reg.rbp X64.Reg.rsp]

def pages : Nat → List X64.Instr → List X64.Instr
  | 0, is => is
  | k + 1, is => subI X64.Reg.rsp 4096 :: touch :: pages k is

def rest (n : Nat) : List X64.Instr := if n = 0 then [] else [subI X64.Reg.rsp n]

def frame (locals : Nat) : List X64.Instr :=
  push X64.Reg.rbp :: mov X64.Reg.rbp X64.Reg.rsp :: pages (locals / 4096) (rest (locals % 4096))

end Asm

def Stops (P : Prog X64.Reg) (M : Module) (a : X64.State) : Prop := ∃ b, Reach (contract P M) a b ∧ Fault P b

section Steps

variable {c : Code} {a : X64.State} {pc : BitVec 64} {n : Nat}

theorem do_word {r : X64.Reg} {d v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (Asm.word r d, n)) (h : X64.load64 a.mem (pc + BitVec.ofNat 64 n + d) = some v) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r v) a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨_, a.xmm, _, a.flags, _, a.junk, a.fs⟩) ?_⟩
  rw [← BitVec.add_zero (pc + BitVec.ofNat 64 n)] at h
  show (a.readMem .q (pc + BitVec.ofNat 64 n + 0#64 + d) >>= fun x =>
    pure ((a.writeReg r .q x).go (pc + BitVec.ofNat 64 n)) : X64.Exec X64.State) = _
  rw [read_ok h]
  rfl

theorem do_addI {r : X64.Reg} {v : Nat} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (Asm.addI r v, n)) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r (a.gprs r + BitVec.ofNat 64 v)) a.mem := by
  refine ⟨_, Did.of hc hpc hd
    (b := ⟨_, a.xmm, _, (X64.flagsAdd .q (a.gprs r) (BitVec.ofNat 64 v) false).2, _, a.junk, a.fs⟩) ?_⟩
  rw [← BitVec.add_zero (a.gprs r + BitVec.ofNat 64 v)]
  rfl

theorem do_subR {r q : X64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc) (hd : decodeAt c pc = some (Asm.subR r q, n)) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r (a.gprs r - a.gprs q)) a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨_, a.xmm, _, (X64.flagsSub .q (a.gprs r) (a.gprs q) false).2, _, a.junk, a.fs⟩) ?_⟩
  rw [← BitVec.sub_zero (a.gprs r - a.gprs q)]
  rfl

theorem do_less {r : X64.Reg} {v : Nat} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (Asm.subI r v, n)) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r (a.gprs r - BitVec.ofNat 64 v)) a.mem ∧
      X64.holds .ne b.flags = some (decide (a.gprs r - BitVec.ofNat 64 v ≠ 0#64)) := by
  refine ⟨_, Did.of hc hpc hd
    (b := ⟨_, a.xmm, _, (X64.flagsSub .q (a.gprs r) (BitVec.ofNat 64 v) false).2, _, a.junk, a.fs⟩) ?_, ?_⟩
  · rw [← BitVec.sub_zero (a.gprs r - BitVec.ofNat 64 v)]
    rfl
  · show some (!(X64.trunc .q (a.gprs r - BitVec.ofNat 64 v - 0#64) == 0#64)) = _
    rw [BitVec.sub_zero]
    show some (!(a.gprs r - BitVec.ofNat 64 v == 0#64)) = _
    by_cases h : a.gprs r - BitVec.ofNat 64 v = 0#64 <;> simp [h]

theorem do_cmpR {r q : X64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc) (hd : decodeAt c pc = some (Asm.cmpR r q, n)) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) a.gprs a.mem ∧
      X64.holds .a b.flags = some (decide ((a.gprs q).toNat < (a.gprs r).toNat)) := by
  refine ⟨⟨a.gprs, a.xmm, _, (X64.flagsSub .q (a.gprs r) (a.gprs q) false).2, a.mem, a.junk, a.fs⟩,
    Did.of hc hpc hd rfl, ?_⟩
  show some (!decide ((a.gprs r).toNat < (a.gprs q).toNat + 0) && !(a.gprs r - a.gprs q - 0#64 == 0#64)) = _
  rw [BitVec.sub_zero, Nat.add_zero]
  have h0 : (a.gprs r - a.gprs q = 0#64) ↔ (a.gprs r).toNat = (a.gprs q).toNat := by
    constructor
    · intro h
      have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_sub] at h1
      have h2 := (a.gprs r).isLt
      have h3 := (a.gprs q).isLt
      have h4 : (0#64).toNat = 0 := rfl
      rw [h4] at h1
      omega
    · intro h
      rw [BitVec.eq_of_toNat_eq h, BitVec.sub_self]
  by_cases h1 : (a.gprs r).toNat < (a.gprs q).toNat
  · have h2 : ¬ (a.gprs q).toNat < (a.gprs r).toNat := by omega
    simp [h1, h2]
  · by_cases h2 : (a.gprs r).toNat = (a.gprs q).toNat
    · have h3 : ¬ (a.gprs q).toNat < (a.gprs r).toNat := by omega
      rw [h0.mpr h2]
      simp [h3]
    · have h3 : (a.gprs q).toNat < (a.gprs r).toNat := by omega
      have h4 : a.gprs r - a.gprs q ≠ 0#64 := fun e => h2 (h0.mp e)
      simp [h1, h3, h4]

theorem do_jmp {d : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc) (hd : decodeAt c pc = some (Asm.jmp d, n)) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n + d) a.gprs a.mem :=
  ⟨_, Did.of hc hpc hd (b := ⟨a.gprs, a.xmm, _, a.flags, a.mem, a.junk, a.fs⟩) rfl⟩

theorem do_jcc {k : X64.Cond} {d : BitVec 64} {z : Bool} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (Asm.jcc k d, n)) (h : X64.holds k a.flags = some z) :
    ∃ b, Did a b (if z then pc + BitVec.ofNat 64 n + d else pc + BitVec.ofNat 64 n) a.gprs a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨a.gprs, a.xmm, _, a.flags, a.mem, a.junk, a.fs⟩) ?_⟩
  show X64.execFlow a (pc + BitVec.ofNat 64 n) (.jcc k d) = _
  unfold X64.execFlow
  dsimp only
  rw [h]
  rfl

theorem do_peek {r : X64.Reg} {v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (Asm.peek r, n)) (h : X64.load64 a.mem (a.gprs r) = some v) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) a.gprs a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨a.gprs, a.xmm, _, (X64.flagsSub .q v 0#64 false).2, _, a.junk, a.fs⟩) ?_⟩
  have h1 : X64.load64 a.mem (a.gprs r + 0#64 + 0#64) = some v := by rw [BitVec.add_zero, BitVec.add_zero]; exact h
  show (a.readMem .q (a.gprs r + 0#64 + 0#64) >>= fun x =>
    pure ({ a with flags := (X64.flagsSub .q x 0#64 false).2 }.go (pc + BitVec.ofNat 64 n)) : X64.Exec X64.State) = _
  rw [read_ok h1]
  rfl

theorem no_peek {r : X64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (Asm.peek r, n)) (h : X64.load64 a.mem (a.gprs r) = none) :
    X64.step a = .fault (.unmapped (a.gprs r)) a := by
  have h0 : a.gprs r + 0#64 + 0#64 = a.gprs r := by rw [BitVec.add_zero, BitVec.add_zero]
  have h1 : a.readMem .q (a.gprs r + 0#64 + 0#64) = .error (.fault (.unmapped (a.gprs r))) := by
    rw [h0]
    show (match X64.load64 a.mem (a.gprs r) with
      | some v => Except.ok v
      | none => Except.error (X64.Stop.fault (.unmapped (a.gprs r))) : X64.Exec (BitVec 64)) = _
    rw [h]
  refine fault_at hc hpc hd ?_
  show (a.readMem .q (a.gprs r + 0#64 + 0#64) >>= fun x =>
    pure ({ a with flags := (X64.flagsSub .q x 0#64 false).2 }.go (pc + BitVec.ofNat 64 n)) : X64.Exec X64.State) = _
  rw [h1]
  rfl

end Steps

structure Down (P : Prog X64.Reg) (M : Module) (f : FnId) (m0 : Mem) (a0 : X64.State) (pc : BitVec 64) (d q : Nat)
    (a : X64.State) : Prop where
  reach : Reach (contract P M) a0 a
  rip : a.rip = pc
  stk : sp a = sp a0 - BitVec.ofNat 64 d
  frame : InFrame P M f [] m0 a0 m0 a
  room : P.lo + q ≤ (sp a0).toNat
  same : ∀ r, r ≠ X64.Reg.rsp → r ≠ X64.Reg.rbp → r ≠ X64.Reg.r10 → r ≠ X64.Reg.r11 → a.gprs r = a0.gprs r

section Sink

variable {P : Prog X64.Reg} {M : Module} {f : FnId} {args : List Val} {m0 : Mem} {a0 a b : X64.State} {pc pc' e : BitVec 64}
  {d q : Nat} {is : List X64.Instr}

theorem Down.quiet (D : Down P M f m0 a0 pc d q a) {g : X64.Reg → BitVec 64} (h : Did a b pc' g a.mem)
    (hg : ∀ r, r ≠ X64.Reg.r10 → r ≠ X64.Reg.r11 → g r = a.gprs r) : Down P M f m0 a0 pc' d q b := by
  have hs : ∀ r ∈ calleeSaved, r ≠ X64.Reg.r10 ∧ r ≠ X64.Reg.r11 := by decide
  refine ⟨D.reach.trans (first h.step (.here _)), h.rip, ?_, D.frame.regs_only h.mem (fun r hr => ?_) h.fs, D.room,
    fun r h1 h2 h3 h4 => ?_⟩
  · rw [← D.stk]
    show b.gprs X64.Reg.rsp = a.gprs X64.Reg.rsp
    rw [h.gprs]
    exact hg _ (by decide) (by decide)
  · rw [h.gprs]
    exact hg r (hs r hr).1 (hs r hr).2
  · rw [h.gprs, hg r h3 h4]
    exact D.same r h1 h2 h3 h4

theorem Down.lower (D : Down P M f m0 a0 pc d q a) {k : Nat}
    (h : Did a b pc' (upd a.gprs X64.Reg.rsp (a.gprs X64.Reg.rsp - BitVec.ofNat 64 k)) a.mem) :
    Down P M f m0 a0 pc' (d + k) q b := by
  have hs : ∀ r ∈ calleeSaved, r ≠ X64.Reg.rsp := by decide
  refine ⟨D.reach.trans (first h.step (.here _)), h.rip, ?_, D.frame.regs_only h.mem (fun r hr => ?_) h.fs, D.room,
    fun r h1 h2 h3 h4 => ?_⟩
  · show b.gprs X64.Reg.rsp = _
    rw [h.gprs, upd_same, show a.gprs X64.Reg.rsp = _ from D.stk, BitVec.sub_sub, BitVec.ofNat_add]
  · rw [h.gprs]
    exact upd_other (hs r hr)
  · rw [h.gprs, upd_other h1]
    exact D.same r h1 h2 h3 h4

theorem Down.depth (D : Down P M f m0 a0 pc d q a) (h : d ≤ (sp a0).toNat) : (sp a).toNat = (sp a0).toNat - d := by
  rw [D.stk]
  exact sub_toNat h

theorem Down.page (hP : P.Ok) (E : Enter P M f args m0 a0) (D : Down P M f m0 a0 pc d d a) (hd : 8 ≤ d)
    (h : follow P.code pc (Asm.subI X64.Reg.rsp 4096 :: Asm.touch :: is) = some e) :
    (∃ pc' b, Down P M f m0 a0 pc' (d + 4096) (d + 4096) b ∧ follow P.code pc' is = some e ∧
      ∀ r, r ≠ X64.Reg.rsp → b.gprs r = a.gprs r) ∨ Stops P M a0 := by
  have hg := hP.guard
  have hl := hP.low
  have hh := hP.hi
  have hhi := E.high
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have hr := D.room
  obtain ⟨n1, h1, h⟩ := follow_cons h
  obtain ⟨n2, h2, h⟩ := follow_cons h
  obtain ⟨b1, D1⟩ := do_sub D.frame.mem.code D.rip h1
  have L := D.lower (k := 4096) D1
  have hroom : d + 4096 ≤ (sp a0).toNat := by omega
  have hn := L.depth hroom
  have h0 : b1.gprs X64.Reg.rsp + 0#64 = sp b1 := BitVec.add_zero _
  by_cases h3 : P.lo ≤ (sp b1).toNat
  · obtain ⟨v, hv⟩ := load64_some (L.frame.mem.mapped (a := sp b1) h3 (by omega) hh)
    obtain ⟨b2, D2⟩ := do_or L.frame.mem.code L.rip h2 (by rw [h0]; exact hv)
      (by rw [h0]; exact X64Leaf.mapped_iff.mpr (L.frame.mem.mapped h3 (by omega) hh))
    refine .inl ⟨_, b2, ⟨L.reach.trans (first D2.step (.here _)), D2.rip, ?_, ?_, (Nat.le_sub_iff_add_le hroom).mp (hn ▸ h3), fun r h5 h6 h7 h8 => ?_⟩, h,
      fun r h5 => ?_⟩
    · exact (congrFun D2.gprs X64.Reg.rsp).trans L.stk
    · exact L.frame.store hP hhi (x := sp b1) h3 (by omega) (fun _ hp => nomatch hp) (by rw [D2.mem, h0])
        (fun r _ => congrFun D2.gprs r) D2.fs
    · rw [D2.gprs]
      exact L.same r h5 h6 h7 h8
    · rw [D2.gprs, D1.gprs]
      exact upd_other h5
  · have h4 : P.InGuard (sp b1) := ⟨by omega, by omega⟩
    have h5 := no_or L.frame.mem.code L.rip h2 (by rw [h0]; exact load64_none (L.frame.mem.guard _ h4))
    rw [h0] at h5
    exact .inr ⟨b1, L.reach, Fault.of h5 h4⟩

theorem Down.pages (hP : P.Ok) (E : Enter P M f args m0 a0) (k : Nat) :
    ∀ {pc : BitVec 64} {d : Nat} {a : X64.State}, Down P M f m0 a0 pc d d a → 8 ≤ d →
      follow P.code pc (Asm.pages k is) = some e →
      (∃ pc' b, Down P M f m0 a0 pc' (d + 4096 * k) (d + 4096 * k) b ∧ follow P.code pc' is = some e) ∨ Stops P M a0 := by
  induction k with
  | zero => intro pc d a D _ h; exact .inl ⟨pc, a, D, h⟩
  | succ k ih =>
    intro pc d a D hd h
    rcases D.page hP E hd h with ⟨p, b, D1, h1, _⟩ | h1
    · rcases ih D1 (Nat.le_trans hd (Nat.le_add_right _ _)) h1 with ⟨p2, b2, D2, h2⟩ | h2
      · refine .inl ⟨p2, b2, ?_, h2⟩
        rw [Nat.mul_succ, Nat.add_comm (4096 * k), ← Nat.add_assoc]
        exact D2
      · exact .inr h2
    · exact .inr h1

theorem Down.rest (D : Down P M f m0 a0 pc d q a) {n : Nat} (h : follow P.code pc (Asm.rest n) = some e) :
    ∃ b, Down P M f m0 a0 e (d + n) q b := by
  unfold Asm.rest at h
  split at h
  · rename_i h0
    subst h0
    cases follow_nil h
    exact ⟨a, D⟩
  · obtain ⟨n1, h1, h⟩ := follow_cons h
    cases follow_nil h
    obtain ⟨b, D1⟩ := do_sub D.frame.mem.code D.rip h1
    exact ⟨b, D.lower D1⟩

theorem Down.start (hP : P.Ok) (E : Enter P M f args m0 a0)
    (h : follow P.code (P.body f).base (Asm.push X64.Reg.rbp :: Asm.mov X64.Reg.rbp X64.Reg.rsp :: is) = some e) :
    (∃ pc a, Down P M f m0 a0 pc 8 8 a ∧ follow P.code pc is = some e) ∨ Stops P M a0 := by
  have hg := hP.guard
  have hl := hP.low
  have hlow := E.low
  obtain ⟨n1, h1, h⟩ := follow_cons h
  obtain ⟨n2, h2, h⟩ := follow_cons h
  by_cases hr : P.lo + 8 ≤ (sp a0).toNat
  · obtain ⟨b, r1, r2, r3, r4, r5⟩ := InFrame.open hP E hr h1 h2
    exact .inl ⟨_, b, ⟨r1, r2, r4, r3, hr, fun r h5 h6 _ _ => r5 r h5 h6⟩, h⟩
  · have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := sub_toNat (k := 8) (by omega)
    have h4 : P.InGuard (sp a0 - 8#64) := ⟨by omega, by omega⟩
    exact .inr ⟨a0, .here _, Fault.of (no_push E.mem.code E.pc h1 (E.mem.unmapped h4.1 h4.2)) h4⟩

theorem sink (hP : P.Ok) (E : Enter P M f args m0 a0) {locals : Nat}
    (h : follow P.code (P.body f).base (Asm.frame locals) = some e) :
    (∃ a, Down P M f m0 a0 e (8 + locals) (8 + 4096 * (locals / 4096)) a) ∨ Stops P M a0 := by
  rcases Down.start hP E h with ⟨pc, a, D, h1⟩ | h1
  · rcases D.pages hP E _ (Nat.le_refl _) h1 with ⟨p2, b2, D2, h2⟩ | h2
    · obtain ⟨b3, D3⟩ := D2.rest h2
      refine .inl ⟨b3, ?_⟩
      rw [Nat.add_assoc, Nat.div_add_mod] at D3
      exact D3
    · exact .inr h2
  · exact .inr h1

theorem Down.loop (hP : P.Ok) (E : Enter P M f args m0 a0) {top last back : BitVec 64}
    (h : follow P.code top [Asm.subI X64.Reg.rsp 4096, Asm.touch, Asm.subI X64.Reg.r11 1, Asm.jcc .ne back] = some last)
    (hb : last + back = top) (j : Nat) :
    ∀ {d : Nat} {a : X64.State}, Down P M f m0 a0 top d d a → 8 ≤ d → a.gprs X64.Reg.r11 = BitVec.ofNat 64 (j + 1) →
      j + 1 < 2 ^ 64 →
      (∃ b, Down P M f m0 a0 last (d + 4096 * (j + 1)) (d + 4096 * (j + 1)) b) ∨ Stops P M a0 := by
  induction j with
  | zero =>
    intro d a D hd h11 _
    rcases D.page hP E hd h with ⟨p, b, D1, h1, h2⟩ | h1
    · obtain ⟨n1, h3, h1⟩ := follow_cons h1
      obtain ⟨n2, h4, h1⟩ := follow_cons h1
      cases follow_nil h1
      obtain ⟨b1, S1, F1⟩ := do_less D1.frame.mem.code D1.rip h3
      have Q1 := D1.quiet S1 fun r _ h6 => upd_other h6
      rw [h2 _ (by decide), h11] at F1
      obtain ⟨b2, S2⟩ := do_jcc Q1.frame.mem.code Q1.rip h4 F1
      exact .inl ⟨b2, Q1.quiet S2 fun _ _ _ => rfl⟩
    · exact .inr h1
  | succ j ih =>
    intro d a D hd h11 hj
    rcases D.page hP E hd h with ⟨p, b, D1, h1, h2⟩ | h1
    · obtain ⟨n1, h3, h1⟩ := follow_cons h1
      obtain ⟨n2, h4, h1⟩ := follow_cons h1
      have h5 := follow_nil h1
      obtain ⟨b1, S1, F1⟩ := do_less D1.frame.mem.code D1.rip h3
      have Q1 := D1.quiet S1 fun r _ h6 => upd_other h6
      have hv : b.gprs X64.Reg.r11 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j + 1) := by
        rw [h2 _ (by decide), h11, BitVec.ofNat_add (x := j + 1) (y := 1), BitVec.add_sub_cancel]
      have hne : decide (BitVec.ofNat 64 (j + 1) ≠ 0#64) = true := by
        refine decide_eq_true fun e => ?_
        have e := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hj)] at e
        exact absurd e (Nat.succ_ne_zero j)
      rw [hv, hne] at F1
      obtain ⟨b2, S2⟩ := do_jcc Q1.frame.mem.code Q1.rip h4 F1
      have Q2 := Q1.quiet S2 fun _ _ _ => rfl
      rw [ite_eq_left rfl, h5, hb] at Q2
      have h6 : b2.gprs X64.Reg.r11 = BitVec.ofNat 64 (j + 1) := by
        rw [S2.gprs, S1.gprs, upd_same, hv]
      rcases ih Q2 (Nat.le_trans hd (Nat.le_add_right _ _)) h6 (Nat.lt_of_succ_lt hj) with ⟨b3, D3⟩ | h7
      · refine .inl ⟨b3, ?_⟩
        rw [Nat.mul_succ 4096 (j + 1), Nat.add_comm (4096 * (j + 1)), ← Nat.add_assoc]
        exact D3
      · exact .inr h7
    · exact .inr h1

structure Turns where
  pages : Nat
  back : BitVec 64
  top : BitVec 64
  last : BitVec 64

def Turns.Ok (w : Turns) (c : Code) (pc e : BitVec 64) (locals : Nat) : Prop :=
  w.pages = locals / 4096 ∧ 0 < w.pages ∧ w.pages < 2 ^ 32 ∧
    follow c pc [Asm.push X64.Reg.rbp, Asm.mov X64.Reg.rbp X64.Reg.rsp, Asm.count X64.Reg.r11 w.pages] = some w.top ∧
    follow c w.top [Asm.subI X64.Reg.rsp 4096, Asm.touch, Asm.subI X64.Reg.r11 1, Asm.jcc .ne w.back] = some w.last ∧
    w.last + w.back = w.top ∧ follow c w.last (Asm.rest (locals % 4096)) = some e

instance (w : Turns) (c : Code) (pc e : BitVec 64) (locals : Nat) : Decidable (w.Ok c pc e locals) := by
  unfold Turns.Ok
  infer_instance

theorem sink_loop (hP : P.Ok) (E : Enter P M f args m0 a0) {locals : Nat} {w : Turns}
    (h : w.Ok P.code (P.body f).base e locals) :
    (∃ a, Down P M f m0 a0 e (8 + locals) (8 + 4096 * (locals / 4096)) a) ∨ Stops P M a0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rcases Down.start hP E h4 with ⟨pc, a, D, h8⟩ | h8
  · obtain ⟨n, h9, h8⟩ := follow_cons h8
    have h8 := follow_nil h8
    have ht : X64.trunc .d (X64.trunc .d (BitVec.ofNat 64 w.pages)) = BitVec.ofNat 64 w.pages := by
      show ((((BitVec.ofNat 64 w.pages).setWidth 32).setWidth 64).setWidth 32).setWidth 64 = _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    obtain ⟨b, S⟩ := do_imm D.frame.mem.code D.rip h9 ht
    have Q := D.quiet S fun r _ h10 => upd_other h10
    rw [h8] at Q
    obtain ⟨j, hj⟩ : ∃ j, w.pages = j + 1 := ⟨w.pages - 1, by omega⟩
    rcases Q.loop hP E h5 h6 j (Nat.le_refl _) (by rw [S.gprs, upd_same, hj]) (by omega) with ⟨b2, D2⟩ | h10
    · rw [← hj] at D2
      obtain ⟨b3, D3⟩ := D2.rest h7
      refine .inl ⟨b3, ?_⟩
      rw [h1, Nat.add_assoc, Nat.div_add_mod] at D3
      exact D3
    · exact .inr h10
  · exact .inr h8

structure Slide where
  disp : BitVec 64
  below : Nat
  stride : Nat
  fwd : BitVec 64
  back : BitVec 64
  mid : BitVec 64
  top : BitVec 64
  probe : BitVec 64
  last : BitVec 64

def Slide.table (w : Slide) : BitVec 64 := w.mid + w.disp

def Slide.Ok (w : Slide) (c : Code) (pc e : BitVec 64) : Prop :=
  0 < w.stride ∧
    follow c pc [Asm.word X64.Reg.r11 w.disp] = some w.mid ∧
    follow c w.mid ((if w.below = 0 then [] else [Asm.addI X64.Reg.r11 w.below]) ++
      [Asm.mov X64.Reg.r10 X64.Reg.rsp, Asm.subR X64.Reg.r10 X64.Reg.r11, Asm.mov X64.Reg.r11 X64.Reg.r10,
        Asm.mov X64.Reg.r10 X64.Reg.rsp, Asm.jmp w.fwd]) = some w.top ∧
    follow c w.top [Asm.peek X64.Reg.r10] = some w.probe ∧ w.top + w.fwd = w.probe ∧
    follow c w.probe [Asm.subI X64.Reg.r10 w.stride, Asm.cmpR X64.Reg.r10 X64.Reg.r11, Asm.jcc .a w.back] = some w.last ∧
    w.last + w.back = w.top ∧ follow c w.last [Asm.peek X64.Reg.r11] = some e

instance (w : Slide) (c : Code) (pc e : BitVec 64) : Decidable (w.Ok c pc e) := by
  unfold Slide.Ok
  infer_instance

theorem Down.look (hP : P.Ok) (E : Enter P M f args m0 a0) (D : Down P M f m0 a0 pc d q a) {r : X64.Reg}
    (h : follow P.code pc [Asm.peek r] = some e) (h1 : P.lo ≤ (a.gprs r).toNat + P.guard)
    (h2 : (a.gprs r).toNat + 8 ≤ (sp a0).toNat) :
    (P.lo ≤ (a.gprs r).toNat ∧ ∃ b, Down P M f m0 a0 e d q b ∧ b.gprs = a.gprs) ∨ Stops P M a0 := by
  have hh := hP.hi
  have hhi := E.high
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  obtain ⟨n, h3, h⟩ := follow_cons h
  cases follow_nil h
  by_cases h4 : P.lo ≤ (a.gprs r).toNat
  · obtain ⟨v, hv⟩ := load64_some (D.frame.mem.mapped (a := a.gprs r) h4 (by omega) hh)
    obtain ⟨b, S⟩ := do_peek D.frame.mem.code D.rip h3 hv
    exact .inl ⟨h4, b, D.quiet S fun _ _ _ => rfl, S.gprs⟩
  · have h5 : P.InGuard (a.gprs r) := ⟨h1, by omega⟩
    exact .inr ⟨a, D.reach, Fault.of (no_peek D.frame.mem.code D.rip h3 (load64_none (D.frame.mem.guard _ h5))) h5⟩

theorem Down.slide (hP : P.Ok) (E : Enter P M f args m0 a0) {w : Slide} (h : w.Ok P.code pc e)
    (hg : w.stride + 4096 ≤ P.guard) (hd : 8 ≤ d) (hs : d ≤ (sp a0).toNat) (n : Nat) :
    ∀ {a : X64.State}, Down P M f m0 a0 w.probe d q a → (a.gprs X64.Reg.r10).toNat ≤ n →
      P.lo ≤ (a.gprs X64.Reg.r10).toNat + 4080 → (a.gprs X64.Reg.r10).toNat + d ≤ (sp a0).toNat →
      (a.gprs X64.Reg.r11).toNat + d ≤ (sp a0).toNat →
      (P.lo ≤ (a.gprs X64.Reg.r11).toNat ∧ ∃ b, Down P M f m0 a0 e d q b) ∨ Stops P M a0 := by
  obtain ⟨h0, _, _, h3, _, h5, h6, h7⟩ := h
  have hl := hP.low
  induction n with
  | zero => intro a D k1 k2 _ _; omega
  | succ n ih =>
    intro a D k1 k2 k3 k4
    obtain ⟨n1, g1, h5'⟩ := follow_cons h5
    obtain ⟨n2, g2, h5'⟩ := follow_cons h5'
    obtain ⟨n3, g3, h5'⟩ := follow_cons h5'
    have h8 := follow_nil h5'
    obtain ⟨b1, S1⟩ := do_sub D.frame.mem.code D.rip g1
    have Q1 := D.quiet S1 fun r h9 _ => upd_other h9
    obtain ⟨b2, S2, F2⟩ := do_cmpR Q1.frame.mem.code Q1.rip g2
    have Q2 := Q1.quiet S2 fun _ _ _ => rfl
    obtain ⟨b3, S3⟩ := do_jcc Q2.frame.mem.code Q2.rip g3 F2
    have Q3 := Q2.quiet S3 fun _ _ _ => rfl
    have e10 : (b1.gprs X64.Reg.r10).toNat = (a.gprs X64.Reg.r10).toNat - w.stride := by
      rw [S1.gprs, upd_same]
      exact sub_toNat (by omega)
    have e11 : b1.gprs X64.Reg.r11 = a.gprs X64.Reg.r11 := by
      rw [S1.gprs]
      exact upd_other (by decide)
    have e3 : b3.gprs = b1.gprs := S3.gprs.trans S2.gprs
    by_cases hc : (b1.gprs X64.Reg.r11).toNat < (b1.gprs X64.Reg.r10).toNat
    · rw [decide_eq_true hc, ite_eq_left rfl, h8, h6] at Q3
      rcases Q3.look hP E h3 (by rw [e3]; omega) (by rw [e3]; omega) with ⟨k5, b4, D4, e4⟩ | h9
      · rw [e3] at k5 e4
        have k6 := ih D4 (by rw [e4]; omega) (by rw [e4]; omega) (by rw [e4]; omega) (by rw [e4, e11]; exact k4)
        rw [e4, e11] at k6
        exact k6
      · exact .inr h9
    · rw [decide_eq_false hc, ite_eq_right Bool.false_ne_true, h8] at Q3
      rcases Q3.look hP E h7 (by rw [e3, e11]; rw [e11] at hc; omega) (by rw [e3, e11]; omega) with ⟨k5, b4, D4, _⟩ | h9
      · rw [e3, e11] at k5
        exact .inl ⟨k5, b4, D4⟩
      · exact .inr h9

theorem Down.reserve (hP : P.Ok) (E : Enter P M f args m0 a0) (D : Down P M f m0 a0 pc d q a) {w : Slide} (h : w.Ok P.code pc e)
    (hg : w.stride + 4096 ≤ P.guard) (hd : 8 ≤ d) (hq : d ≤ q + 4080) {v : BitVec 64}
    (hT : X64.load64 a.mem w.table = some v) (hv : v.toNat + w.below + 4080 ≤ P.lo) :
    (∃ b, Down P M f m0 a0 e d (d + (v.toNat + w.below)) b) ∨ Stops P M a0 := by
  have hl := hP.low
  have hr := D.room
  have hs : d ≤ (sp a0).toNat := by omega
  have hw := h
  obtain ⟨_, h1, h2, _, h4, _⟩ := hw
  obtain ⟨n1, g1, h1⟩ := follow_cons h1
  have h1 := follow_nil h1
  obtain ⟨b1, S1⟩ := do_word D.frame.mem.code D.rip g1 (by rw [h1]; exact hT)
  have Q1 := D.quiet S1 fun r _ h9 => upd_other h9
  rw [h1] at Q1
  have e1 : b1.gprs X64.Reg.r11 = v := by rw [S1.gprs, upd_same]
  have step2 : ∃ p b2, Down P M f m0 a0 p d q b2 ∧ b2.gprs X64.Reg.r11 = v + BitVec.ofNat 64 w.below ∧
      follow P.code p [Asm.mov X64.Reg.r10 X64.Reg.rsp, Asm.subR X64.Reg.r10 X64.Reg.r11, Asm.mov X64.Reg.r11 X64.Reg.r10,
        Asm.mov X64.Reg.r10 X64.Reg.rsp, Asm.jmp w.fwd] = some w.top := by
    split at h2
    · rename_i h0
      exact ⟨_, b1, Q1, by rw [e1, h0, BitVec.add_zero], h2⟩
    · obtain ⟨n2, g2, h2⟩ := follow_cons h2
      obtain ⟨b2, S2⟩ := do_addI Q1.frame.mem.code Q1.rip g2
      exact ⟨_, b2, Q1.quiet S2 fun r _ h9 => upd_other h9, by rw [S2.gprs, upd_same, e1], h2⟩
  obtain ⟨p, b2, Q2, e2, h2⟩ := step2
  obtain ⟨m1, k1, h2⟩ := follow_cons h2
  obtain ⟨m2, k2, h2⟩ := follow_cons h2
  obtain ⟨m3, k3, h2⟩ := follow_cons h2
  obtain ⟨m4, k4, h2⟩ := follow_cons h2
  obtain ⟨m5, k5, h2⟩ := follow_cons h2
  have h2 := follow_nil h2
  obtain ⟨b3, S3⟩ := do_mov Q2.frame.mem.code Q2.rip k1
  have Q3 := Q2.quiet S3 fun r h9 _ => upd_other h9
  obtain ⟨b4, S4⟩ := do_subR Q3.frame.mem.code Q3.rip k2
  have Q4 := Q3.quiet S4 fun r h9 _ => upd_other h9
  obtain ⟨b5, S5⟩ := do_mov Q4.frame.mem.code Q4.rip k3
  have Q5 := Q4.quiet S5 fun r _ h9 => upd_other h9
  obtain ⟨b6, S6⟩ := do_mov Q5.frame.mem.code Q5.rip k4
  have Q6 := Q5.quiet S6 fun r h9 _ => upd_other h9
  obtain ⟨b7, S7⟩ := do_jmp Q6.frame.mem.code Q6.rip k5
  have Q7 := Q6.quiet S7 fun _ _ _ => rfl
  rw [h2, h4] at Q7
  have hsp := Q2.stk
  have hx : b7.gprs X64.Reg.r10 = sp a0 - BitVec.ofNat 64 d := by
    rw [S7.gprs, S6.gprs, upd_same]
    exact Q5.stk
  have hz : b7.gprs X64.Reg.r11 = sp a0 - BitVec.ofNat 64 d - (v + BitVec.ofNat 64 w.below) := by
    rw [S7.gprs, S6.gprs, upd_other (by decide), S5.gprs, upd_same, S4.gprs, upd_same, S3.gprs, upd_same,
      upd_other (by decide), e2]
    rw [show b2.gprs X64.Reg.rsp = _ from hsp]
  have hx' : (b7.gprs X64.Reg.r10).toNat = (sp a0).toNat - d := by rw [hx]; exact sub_toNat hs
  have hR : (v + BitVec.ofNat 64 w.below).toNat = v.toNat + w.below := by
    have := (sp a0).isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hz' : (b7.gprs X64.Reg.r11).toNat = (sp a0).toNat - d - (v.toNat + w.below) := by
    have h9 : (sp a0 - BitVec.ofNat 64 d).toNat = (sp a0).toNat - d := sub_toNat hs
    have := (sp a0).isLt
    rw [hz, BitVec.toNat_sub, h9, hR]
    omega
  rcases Down.slide hP E h hg hd hs _ Q7 (Nat.le_refl _) (by omega) (by omega) (by omega) with ⟨h9, b, D9⟩ | h9
  · exact .inl ⟨b, { D9 with room := by omega }⟩
  · exact .inr h9

def Fixed (P : Prog X64.Reg) (M : Module) (f : FnId) (x v : BitVec 64) : Prop :=
  ∀ args m0 a0, Enter P M f args m0 a0 → X64.load64 a0.mem x = some v ∧ ∀ j : Nat, j < 8 →
    (∃ b : BitVec 8, a0.mem (x + BitVec.ofNat 64 j) = some b) ∧ ¬ Below P (P.top f (sp a0).toNat) (x + BitVec.ofNat 64 j) ∧
      (∀ r ∈ m0.live, r.has (x + BitVec.ofNat 64 j) 1 = false) ∧ ¬ InOut P M f a0 (x + BitVec.ofNat 64 j)

theorem Fixed.load {x v : BitVec 64} (h : Fixed P M f x v) (E : Enter P M f args m0 a0) {m : Mem} {sv : List (X64.Reg × Nat)}
    (F : InFrame P M f sv m0 a0 m a) : X64.load64 a.mem x = some v := by
  obtain ⟨h1, h2⟩ := h _ _ _ E
  rw [← h1]
  refine load64_congr fun j hj => ?_
  obtain ⟨⟨b, h3⟩, h4, h5, h6⟩ := h2 j hj
  rw [h3]
  exact F.kept _ _ h3 h4 h5 h6

def Sinks (P : Prog X64.Reg) (f : FnId) (e : BitVec 64) (locals : Nat) : Prop :=
  follow P.code (P.body f).base (Asm.frame locals) = some e ∨ ∃ w : Turns, w.Ok P.code (P.body f).base e locals

theorem Sinks.down (hP : P.Ok) (E : Enter P M f args m0 a0) {locals : Nat} (h : Sinks P f e locals) :
    (∃ a, Down P M f m0 a0 e (8 + locals) (8 + 4096 * (locals / 4096)) a) ∨ Stops P M a0 := by
  rcases h with h | ⟨w, h⟩
  · exact sink hP E h
  · exact sink_loop hP E h

theorem frame_probed (hP : P.Ok) {locals : Nat} (h : Sinks P f e locals) (hown : P.own f ≤ 24 + locals)
    (hg : 32 + locals % 4096 ≤ P.guard) : Probed P M f := by
  intro args m0 a0 E
  rcases h.down hP E with ⟨a, D⟩ | h1
  · have := D.room
    exact .inl (by omega)
  · exact .inr h1

theorem reserve_probed (hP : P.Ok) {locals : Nat} {t v : BitVec 64} (h : Sinks P f t locals) (h16 : locals % 16 = 0) {w : Slide}
    (hw : w.Ok P.code t e) (hT : Fixed P M f w.table v) (hv : v.toNat + w.below + 4080 ≤ P.lo) (hg : w.stride + 4096 ≤ P.guard)
    (hown : P.own f ≤ 24 + locals + (v.toNat + w.below)) : Probed P M f := by
  intro args m0 a0 E
  rcases h.down hP E with ⟨a, D⟩ | h1
  · rcases D.reserve hP E hw hg (Nat.le_add_right _ _) (by omega) (hT.load E D.frame) hv with ⟨b, D2⟩ | h2
    · have := D2.room
      have := hP.guard
      exact .inl (by omega)
    · exact .inr h2
  · exact .inr h1

end Sink

namespace Prologue

def probing : Code := ⟨0x4155d0#64, ⟨#[
    0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0xa0, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x1d, 0x16, 0x5f, 0xff, 0xff, 0x49, 0x89,
    0xe2, 0x4d, 0x29, 0xda, 0x4d, 0x89, 0xd3, 0x49, 0x89, 0xe2, 0xeb, 0x04, 0x49, 0x83, 0x3a, 0x00, 0x49, 0x81, 0xea, 0x00,
    0xf0, 0x00, 0x00, 0x4d, 0x39, 0xda, 0x77, 0xf0, 0x49, 0x83, 0x3b, 0x00]⟩⟩

def slide : Slide where
  disp := 0xffffffffffff5f16#64
  below := 0
  stride := 61440
  fwd := 4#64
  back := 0xfffffffffffffff0#64
  mid := 0x4155e2#64
  top := 0x4155f0#64
  probe := 0x4155f4#64
  last := 0x415600#64

theorem probing_frame : follow probing 0x4155d0#64 (Asm.frame 160) = some 0x4155db#64 := by decide +kernel

theorem probing_slide : slide.Ok probing 0x4155db#64 0x415604#64 := by decide +kernel

theorem probing_table : slide.table = 0x40b4f8#64 := by decide +kernel

def looping : Code := ⟨0xc659f0#64, ⟨#[
    0x55, 0x48, 0x89, 0xe5, 0x41, 0xbb, 0x12, 0x00, 0x00, 0x00, 0x48, 0x81, 0xec, 0x00, 0x10, 0x00, 0x00, 0x48, 0x83, 0x0c,
    0x24, 0x00, 0x49, 0x83, 0xeb, 0x01, 0x75, 0xee, 0x48, 0x81, 0xec, 0x20, 0x08, 0x00, 0x00]⟩⟩

def turns : Turns where
  pages := 18
  back := 0xffffffffffffffee#64
  top := 0xc659fa#64
  last := 0xc65a0c#64

theorem looping_frame : turns.Ok looping 0xc659f0#64 0xc65a13#64 (18 * 4096 + 2080) := by decide +kernel

theorem looping_short : ¬ turns.Ok looping 0xc659f0#64 0xc65a13#64 (19 * 4096 + 2080) := by decide +kernel

end Prologue

end Leaf.X
