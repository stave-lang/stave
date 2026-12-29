import Leaf.CallA64
import Leaf.CallLeaf
import A64Leaf.EntryExists

set_option autoImplicit false

namespace Leaf.A

open Ir (Module Mem Val FnId)
open A64Leaf (Code readReg calleeSavedNoLr)
open A64Leaf.Descend
open X64Leaf (CodeLoaded)

def Probed (P : Prog A64.Reg) (M : Module) (f : FnId) : Prop :=
  ∀ args m0 a0, Enter P M f args m0 a0 →
    P.lo + P.own f + 16 ≤ a0.sp.toNat + P.guard ∨ ∃ b, Reach (contract P M) a0 b ∧ Fault P b

theorem Probed.small {P : Prog A64.Reg} {M : Module} {f : FnId} (hP : P.Ok) (h : P.own f + 16 ≤ P.guard / 2) : Probed P M f :=
  fun _ _ _ E => .inl (by have := E.low; omega)

theorem Probed.tight {P : Prog A64.Reg} {M : Module} {f : FnId} (hP : P.Ok) (h : Probed P M f) {args : List Val} {m0 : Mem}
    {a0 : A64.State} (E : Enter P M f args m0 a0) (hs : ¬ P.lo + P.own f + 16 ≤ a0.sp.toNat + P.guard) :
    a0.sp.toNat - P.lo < P.own f ∧ ∃ b, Reach (contract P M) a0 b ∧ Fault P b := by
  have hg := hP.guard
  have hl := E.low
  exact ⟨by omega, (h _ _ _ E).resolve_left hs⟩

section Steps

variable {c : Code} {a : A64.State} {pc : BitVec 64}

theorem mem_write (s : A64.State) (x v : BitVec 64) : (A64.writeMem s .x x v).mem = X64.storeRaw s.mem .q x v := by
  rw [A64Leaf.writeMem_mem_eq, X64Leaf.storeRaw_eq]
  rfl

theorem wrote (s : A64.State) (x v : BitVec 64) : (A64.advance (A64.writeMem s .x x v)).pc = s.pc + 4#64 ∧
    (A64.advance (A64.writeMem s .x x v)).sp = s.sp ∧ (A64.advance (A64.writeMem s .x x v)).mem = X64.storeRaw s.mem .q x v ∧
    (A64.advance (A64.writeMem s .x x v)).sysregs = s.sysregs ∧
    ∀ r, readReg (A64.advance (A64.writeMem s .x x v)) r = readReg s r := by
  obtain ⟨h1, h2, h3, h4⟩ := writeMem_rest s x v
  obtain ⟨k1, k2, k3, k4, k5⟩ := advance_rest (A64.writeMem s .x x v)
  exact ⟨by rw [k1, h1], k2.trans h2, k3.trans (mem_write s x v), k4.trans h3, read_gprs (k5.trans h4)⟩

theorem touched (h : Here c pc Asm.touch) (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (ha : a.sp.toNat % 16 = 0)
    (hm : ∀ j : Nat, j < 8 → ∃ b : BitVec 8, a.mem (a.sp + BitVec.ofNat 64 j) = some b) :
    ∃ b, A64.step a = .next b ∧ b.pc = pc + 4#64 ∧ b.sp = a.sp ∧ b.mem = X64.storeRaw a.mem .q a.sp 0#64 ∧
      b.sysregs = a.sysregs ∧ ∀ r, readReg b r = readReg a r := by
  have h1 := step_touch h hc hpc ha hm
  obtain ⟨k1, k2, k3, k4, k5⟩ := wrote a a.sp 0#64
  exact ⟨_, h1, by rw [k1, hpc], k2, k3, k4, k5⟩

theorem step_count {n : Nat} (hn : n < 2 ^ 16) (h : Here c pc (Asm.count n)) (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) :
    A64.step a = .next ((a.writeGpr 16#5 .x (BitVec.ofNat 64 n)).setPc (pc + 4#64)) := by
  obtain ⟨w, hs⟩ := h.step hc hpc
  rw [hs]
  subst hpc
  show A64.StepOut.next ((a.writeGpr 16#5 .x ((BitVec.ofNat 16 n).setWidth 64 <<< 0)).setPc (a.pc + 4#64)) = _
  have e : (BitVec.ofNat 16 n).setWidth 64 <<< 0 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.shiftLeft_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e]

theorem step_down (h : Here c pc Asm.down) (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) :
    ∃ fl : A64.Nzcv, A64.step a = .next (((a.writeGpr 16#5 .x (readReg a 16#5 - 1#64)).setNzcv fl).setPc (pc + 4#64)) ∧
      fl.z = (readReg a 16#5 - 1#64 == 0#64) := by
  obtain ⟨w, hs⟩ := h.step hc hpc
  rw [hs]
  subst hpc
  refine ⟨(A64.addWithCarry .x (readReg a 16#5) (~~~1#64) true).2, ?_, ?_⟩
  · show A64.StepOut.next (((a.writeGpr 16#5 .x (BitVec.ofNat 64 ((readReg a 16#5).toNat + (~~~1#64).toNat + 1))).setNzcv _).setPc
      (a.pc + 4#64)) = _
    rw [sub_carry]
    rfl
  · show (BitVec.ofNat 64 ((readReg a 16#5).toNat + (~~~1#64).toNat + 1) == 0#64) = _
    rw [sub_carry]

theorem step_again {d : BitVec 19} (h : Here c pc (Asm.again d)) (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) :
    A64.step a = .next (a.setPc (if a.nzcv.z then pc + 4#64 else pc + (d.signExtend 64 <<< 2))) := by
  obtain ⟨w, hs⟩ := h.step hc hpc
  rw [hs]
  subst hpc
  show (if (!a.nzcv.z) = true then A64.StepOut.next (a.setPc (a.pc + (d.signExtend 64 <<< 2))) else .next (A64.advance a)) = _
  cases a.nzcv.z <;> rfl

end Steps

theorem InFrame.quiet {P : Prog A64.Reg} {M : Module} {f : FnId} {sv : List (A64.Reg × Nat)} {m0 m : Mem} {a0 a b : A64.State}
    (F : InFrame P M f sv m0 a0 m a) (hm : b.mem = a.mem) (hr : ∀ r ∈ calleeSavedNoLr, readReg b r = readReg a r)
    (hs : b.sysregs = a.sysregs) : InFrame P M f sv m0 a0 m b :=
  ⟨(hr _ (by decide)).trans F.fp, hm ▸ F.old, hm ▸ F.link, fun p hp => hm ▸ F.saved p hp,
    fun r h1 h2 h3 => (hr r h1).trans (F.regs r h1 h2 h3), hm ▸ F.mem, F.live, F.slots, hm ▸ F.maps,
    fun x c h1 h2 h3 h4 => hm ▸ F.kept x c h1 h2 h3 h4, (SysSame.of hs).trans F.sys, F.thread⟩

theorem InFrame.store {P : Prog A64.Reg} (hP : P.Ok) {M : Module} {f : FnId} {sv : List (A64.Reg × Nat)} {m0 m : Mem}
    {a0 a b : A64.State} (F : InFrame P M f sv m0 a0 m a) (hhi : P.edge f a0.sp.toNat ≤ P.hi) {x v : BitVec 64}
    (h1 : P.lo ≤ x.toNat) (h2 : x.toNat + 24 ≤ a0.sp.toNat) (hv : ∀ p ∈ sv, x.toNat + 24 + p.2 ≤ a0.sp.toNat)
    (hm : b.mem = X64.storeRaw a.mem .q x v) (hr : ∀ r ∈ calleeSavedNoLr, readReg b r = readReg a r) (hs : b.sysregs = a.sysregs) :
    InFrame P M f sv m0 a0 m b := by
  have hh := hP.hi
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have h8 : (a0.sp - 8#64).toNat = a0.sp.toNat - 8 := sub_toNat (k := 8) (by omega)
  have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := sub_toNat (k := 16) (by omega)
  refine ⟨(hr _ (by decide)).trans F.fp, ?_, ?_, ?_, fun r k1 k2 k3 => (hr r k1).trans (F.regs r k1 k2 k3), ?_, F.live, F.slots,
    ?_, ?_, (SysSame.of hs).trans F.sys, F.thread⟩
  · rw [hm, load64_other (.inr (by omega)) (by omega) (by omega)]; exact F.old
  · rw [hm, load64_other (.inr (by omega)) (by omega) (by omega)]; exact F.link
  · intro p hp
    have h3 := hv p hp
    have h4 := sub_toNat (s := a0.sp) (k := 16 + p.2) (by omega)
    rw [hm, load64_other (.inr (by omega)) (by omega) (by omega)]
    exact F.saved p hp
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

theorem Fault.of {P : Prog A64.Reg} {a : A64.State} {x : BitVec 64} (h : A64.step a = .fault (.memUnmapped x) a) (hx : P.InGuard x) :
    Fault P a := ⟨x, 0, h, by decide, by rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x]; exact hx⟩

theorem wrote_other (a : A64.State) (v pc : BitVec 64) {r : A64.Reg} (h : r ≠ 29#5) :
    readReg ((a.writeGpr 29#5 .x v).setPc pc) r = readReg a r := reg_write h

theorem counted0 (a : A64.State) (v pc : BitVec 64) {r : A64.Reg} (h : r ≠ 16#5) :
    readReg ((a.writeGpr 16#5 .x v).setPc pc) r = readReg a r := reg_write h

theorem counted (a : A64.State) (fl : A64.Nzcv) (v pc : BitVec 64) {r : A64.Reg} (h : r ≠ 16#5) :
    readReg (((a.writeGpr 16#5 .x v).setNzcv fl).setPc pc) r = readReg a r := reg_write h

def Stops (P : Prog A64.Reg) (M : Module) (a : A64.State) : Prop := ∃ b, Reach (contract P M) a b ∧ Fault P b

theorem first {P : Prog A64.Reg} {M : Module} {a b c : A64.State} (h : A64.step a = .next b)
    (k : Reach (contract P M) b c) : Reach (contract P M) a c := .more h k

structure Down (P : Prog A64.Reg) (M : Module) (f : FnId) (m0 : Mem) (a0 : A64.State) (pc : BitVec 64) (d q : Nat)
    (a : A64.State) : Prop where
  reach : Reach (contract P M) a0 a
  pc : a.pc = pc
  stk : a.sp = a0.sp - BitVec.ofNat 64 d
  frame : InFrame P M f [] m0 a0 m0 a
  room : P.lo + q ≤ a0.sp.toNat
  same : ∀ r, r ≠ 29#5 → r ≠ 16#5 → readReg a r = readReg a0 r

section Sink

variable {P : Prog A64.Reg} {M : Module} {f : FnId} {args : List Val} {m0 : Mem} {a0 a b : A64.State} {pc pc' e : BitVec 64}
  {d q : Nat} {is : List A64.Instr}

theorem Down.depth (D : Down P M f m0 a0 pc d q a) (h : d ≤ a0.sp.toNat) : a.sp.toNat = a0.sp.toNat - d := by
  rw [D.stk]
  exact sub_toNat h

theorem Down.lower (D : Down P M f m0 a0 pc d q a) {k : Nat}
    (h : A64.step a = .next { a with sp := a.sp - BitVec.ofNat 64 k, pc := pc' }) :
    Down P M f m0 a0 pc' (d + k) q { a with sp := a.sp - BitVec.ofNat 64 k, pc := pc' } := by
  refine ⟨D.reach.trans (first h (.here _)), rfl, ?_, D.frame.quiet rfl (fun _ _ => rfl) rfl, D.room, D.same⟩
  show a.sp - BitVec.ofNat 64 k = _
  rw [D.stk, BitVec.sub_sub, BitVec.ofNat_add]

theorem Down.quiet (D : Down P M f m0 a0 pc d q a) (h : A64.step a = .next b) (hpc : b.pc = pc') (hsp : b.sp = a.sp)
    (hm : b.mem = a.mem) (hs : b.sysregs = a.sysregs) (hr : ∀ r, r ≠ 16#5 → readReg b r = readReg a r) :
    Down P M f m0 a0 pc' d q b := by
  have h16 : ∀ r ∈ calleeSavedNoLr, r ≠ 16#5 := by decide
  exact ⟨D.reach.trans (first h (.here _)), hpc, hsp.trans D.stk, D.frame.quiet hm (fun r k => hr r (h16 r k)) hs, D.room,
    fun r h1 h2 => (hr r h2).trans (D.same r h1 h2)⟩

theorem Down.page (hP : P.Ok) (E : Enter P M f args m0 a0) (D : Down P M f m0 a0 pc d d a) (hd : 16 ≤ d) (h16 : d % 16 = 0)
    (h : follow P.code pc (Asm.page :: Asm.touch :: is) = some e) :
    (∃ pc' b, Down P M f m0 a0 pc' (d + 4096) (d + 4096) b ∧ follow P.code pc' is = some e ∧
      ∀ r, readReg b r = readReg a r) ∨ Stops P M a0 := by
  have hg := hP.guard
  have hl := hP.low
  have hh := hP.hi
  have hhi := E.high
  have hal := E.align
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hr := D.room
  obtain ⟨h1, h⟩ := follow_cons h
  obtain ⟨h2, h⟩ := follow_cons h
  have s1 := step_less h1 D.frame.mem.code D.pc page_size
  have L := D.lower s1
  generalize hb1 : ({ a with sp := a.sp - BitVec.ofNat 64 4096, pc := pc + 4#64 } : A64.State) = b1 at s1 L
  have hroom : d + 4096 ≤ a0.sp.toNat := by omega
  have hn := L.depth hroom
  have h3 : b1.sp.toNat % 16 = 0 := by omega
  have hq : ∀ r, readReg b1 r = readReg a r := fun r => by rw [← hb1]; rfl
  by_cases h4 : P.lo ≤ b1.sp.toNat
  · have h6 : P.lo + (d + 4096) ≤ a0.sp.toNat := Nat.add_le_of_le_sub hroom (hn ▸ h4)
    have h7 : b1.sp.toNat + 24 ≤ a0.sp.toNat := by omega
    obtain ⟨b2, s2, p2, k2, m2, y2, q2⟩ := touched h2 L.frame.mem.code L.pc h3 (L.frame.mem.mapped h4 (by omega) hh)
    exact .inl ⟨pc + 4#64 + 4#64, b2, ⟨L.reach.trans (first s2 (.here _)), p2, k2.trans L.stk,
      L.frame.store hP hhi h4 h7 (fun _ hp => nomatch hp) m2 (fun r _ => q2 r) y2, h6,
      fun r k1 k2 => (q2 r).trans (L.same r k1 k2)⟩, h, fun r => (q2 r).trans (hq r)⟩
  · have h5 : P.InGuard b1.sp := ⟨by omega, by omega⟩
    exact .inr ⟨b1, L.reach, Fault.of (no_touch h2 L.frame.mem.code L.pc h3 (L.frame.mem.guard _ h5)) h5⟩

theorem Down.pages (hP : P.Ok) (E : Enter P M f args m0 a0) (k : Nat) :
    ∀ {pc : BitVec 64} {d : Nat} {a : A64.State}, Down P M f m0 a0 pc d d a → 16 ≤ d → d % 16 = 0 →
      follow P.code pc (Asm.pages k is) = some e →
      (∃ pc' b, Down P M f m0 a0 pc' (d + 4096 * k) (d + 4096 * k) b ∧ follow P.code pc' is = some e) ∨ Stops P M a0 := by
  induction k with
  | zero => intro pc d a D _ _ h; exact .inl ⟨pc, a, D, h⟩
  | succ k ih =>
    intro pc d a D hd h16 h
    rcases D.page hP E hd h16 h with ⟨p, b, D1, h1, _⟩ | h1
    · rcases ih D1 (by omega) (by omega) h1 with ⟨p2, b2, D2, h2⟩ | h2
      · refine .inl ⟨p2, b2, ?_, h2⟩
        rw [Nat.mul_succ, Nat.add_comm (4096 * k), ← Nat.add_assoc]
        exact D2
      · exact .inr h2
    · exact .inr h1

theorem Down.rest (D : Down P M f m0 a0 pc d q a) {n : Nat} (hn : n < 4096) (h : follow P.code pc (Asm.rest n) = some e) :
    ∃ b, Down P M f m0 a0 e (d + n) q b := by
  unfold Asm.rest at h
  split at h
  · rename_i h0
    subst h0
    cases follow_nil h
    exact ⟨a, D⟩
  · obtain ⟨h1, h⟩ := follow_cons h
    cases follow_nil h
    refine ⟨_, D.lower (step_less h1 D.frame.mem.code D.pc (n := n) ?_)⟩
    apply BitVec.eq_of_toNat_eq
    show ((BitVec.ofNat 12 n).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

theorem opened (hP : P.Ok) (E : Enter P M f args m0 a0) (h1 : Here P.code (P.body f).base Asm.push)
    (h2 : Here P.code ((P.body f).base + 4#64) Asm.link) (hr : P.lo + 16 ≤ a0.sp.toNat) :
    ∃ b, Down P M f m0 a0 ((P.body f).base + 4#64 + 4#64) 16 16 b := by
  have hh := hP.hi
  have hhi := E.high
  have hal := E.align
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have h8 : (a0.sp - 8#64).toNat = a0.sp.toNat - 8 := sub_toNat (k := 8) (by omega)
  have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := sub_toNat (k := 16) (by omega)
  have e8 : a0.sp - 16#64 + 8#64 = a0.sp - 8#64 := by bv_omega
  obtain ⟨w, hs⟩ := h1.step E.mem.code E.pc
  have m1 := checkMapped_some (E.mem.mapped (a := a0.sp - 16#64) (by omega) (by omega) hh)
  have m2 := checkMapped_some (E.mem.mapped (a := a0.sp - 8#64) (by omega) (by omega) hh)
  rw [push_eq w hal, e8, m1, m2] at hs
  dsimp only at hs
  generalize hb0 : ({ a0 with sp := a0.sp - 16#64 } : A64.State) = b0 at hs
  generalize hb1 : A64.writeMem b0 .x (a0.sp - 16#64) (readReg a0 29#5) = b1 at hs
  obtain ⟨p1, s1, y1, g1⟩ := writeMem_rest b0 (a0.sp - 16#64) (readReg a0 29#5)
  have w1 := mem_write b0 (a0.sp - 16#64) (readReg a0 29#5)
  rw [hb1] at p1 s1 y1 g1 w1
  obtain ⟨p2, s2, w2, y2, g2⟩ := wrote b1 (a0.sp - 8#64) (readReg a0 30#5)
  generalize A64.advance (A64.writeMem b1 .x (a0.sp - 8#64) (readReg a0 30#5)) = b2 at hs p2 s2 w2 y2 g2
  have p3 : b2.pc = (P.body f).base + 4#64 := by rw [p2, p1, ← hb0]; exact congrArg (· + 4#64) E.pc
  have s3 : b2.sp = a0.sp - 16#64 := by rw [s2, s1, ← hb0]
  have y3 : b2.sysregs = a0.sysregs := by rw [y2, y1, ← hb0]
  have g3 : ∀ r, readReg b2 r = readReg a0 r := fun r => (g2 r).trans (read_gprs (by rw [g1, ← hb0]) r)
  have w3 : b2.mem = X64.storeRaw (X64.storeRaw a0.mem .q (a0.sp - 16#64) (readReg a0 29#5)) .q (a0.sp - 8#64) (readReg a0 30#5) := by
    rw [w2, w1, ← hb0]
  have M1 := E.mem.store hP hhi (a := a0.sp - 16#64) (v := readReg a0 29#5) (by omega) (by omega)
  have M2 := M1.store hP hhi (a := a0.sp - 8#64) (v := readReg a0 30#5) (by omega) (by omega)
  rw [← w3] at M2
  have hl := step_link h2 M2.code p3
  have g4 : ∀ r, r ≠ 29#5 → readReg ((b2.writeGpr 29#5 .x b2.sp).setPc ((P.body f).base + 4#64 + 4#64)) r = readReg b2 r :=
    fun r hr => wrote_other b2 b2.sp _ hr
  have g5 : readReg ((b2.writeGpr 29#5 .x b2.sp).setPc ((P.body f).base + 4#64 + 4#64)) 29#5 = b2.sp := rfl
  have w4 : ((b2.writeGpr 29#5 .x b2.sp).setPc ((P.body f).base + 4#64 + 4#64)).mem = b2.mem := rfl
  have y4 : ((b2.writeGpr 29#5 .x b2.sp).setPc ((P.body f).base + 4#64 + 4#64)).sysregs = b2.sysregs := rfl
  have s4 : ((b2.writeGpr 29#5 .x b2.sp).setPc ((P.body f).base + 4#64 + 4#64)).sp = b2.sp := rfl
  have p4 : ((b2.writeGpr 29#5 .x b2.sp).setPc ((P.body f).base + 4#64 + 4#64)).pc = (P.body f).base + 4#64 + 4#64 := rfl
  generalize (b2.writeGpr 29#5 .x b2.sp).setPc ((P.body f).base + 4#64 + 4#64) = b3 at hl g4 g5 w4 y4 s4 p4
  refine ⟨b3, first hs (first hl (.here _)), p4, s4.trans s3, ⟨g5.trans s3, ?_, ?_, (fun _ hp => nomatch hp), ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩,
    hr, fun r k1 _ => (g4 r k1).trans (g3 r)⟩
  · rw [w4, w3, load64_other (.inl (by omega)) (by omega) (by omega), load64_same]; rfl
  · rw [w4, w3, load64_same]; rfl
  · exact fun r _ k2 _ => (g4 r k2).trans (g3 r)
  · rw [w4]; exact M2
  · exact fun r hr => .inl hr
  · exact fun r hr _ => hr
  · intro y c hc _
    rw [w4, w3]
    exact store_some _ _ _ _ (store_some _ _ _ _ ⟨c, hc⟩)
  · intro y c hc k3 _ _
    have far : ∀ (k : Nat), k ≤ 16 → 8 ≤ k → ∀ j : Nat, j < 8 → y ≠ a0.sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j := by
      intro k k1 k2 j hj e
      have h3 := sub_toNat (s := a0.sp) (k := k) (by omega)
      refine k3 ⟨?_, ?_⟩
      · rw [e, off_add (by omega) hj]; omega
      · rw [e, off_add (by omega) hj]; omega
    rw [w4, w3, store_other _ _ _ _ (far 8 (by decide) (by decide)), store_other _ _ _ _ (far 16 (by decide) (by decide))]
    exact hc
  · exact SysSame.of (y4.trans y3)

theorem Down.start (hP : P.Ok) (E : Enter P M f args m0 a0) (h : follow P.code (P.body f).base (Asm.push :: Asm.link :: is) = some e) :
    (∃ pc a, Down P M f m0 a0 pc 16 16 a ∧ follow P.code pc is = some e) ∨ Stops P M a0 := by
  have hg := hP.guard
  have hl := hP.low
  have hh := hP.hi
  have hhi := E.high
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hlow := E.low
  obtain ⟨h1, h⟩ := follow_cons h
  obtain ⟨h2, h⟩ := follow_cons h
  by_cases hr : P.lo + 16 ≤ a0.sp.toNat
  · obtain ⟨b, D⟩ := opened hP E h1 h2 hr
    exact .inl ⟨_, b, D, h⟩
  · have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := sub_toNat (k := 16) (by omega)
    have h4 : P.InGuard (a0.sp - 16#64) := ⟨by omega, by omega⟩
    obtain ⟨w, hs⟩ := h1.step E.mem.code E.pc
    rw [push_eq w E.align, checkMapped_none (E.mem.guard _ h4)] at hs
    exact .inr ⟨a0, .here _, Fault.of hs h4⟩

theorem sink (hP : P.Ok) (E : Enter P M f args m0 a0) {locals : Nat} (h : follow P.code (P.body f).base (Asm.frame locals) = some e) :
    (∃ a, Down P M f m0 a0 e (16 + locals) (16 + 4096 * (locals / 4096)) a) ∨ Stops P M a0 := by
  rcases Down.start hP E h with ⟨pc, a, D, h1⟩ | h1
  · rcases D.pages hP E _ (Nat.le_refl _) (by decide) h1 with ⟨p2, b2, D2, h2⟩ | h2
    · obtain ⟨b3, D3⟩ := D2.rest (Nat.mod_lt _ (by decide)) h2
      refine .inl ⟨b3, ?_⟩
      rw [Nat.add_assoc, Nat.div_add_mod] at D3
      exact D3
    · exact .inr h2
  · exact .inr h1

theorem Down.turn (hP : P.Ok) (E : Enter P M f args m0 a0) {top last : BitVec 64} {back : BitVec 19}
    (h : follow P.code top [Asm.page, Asm.touch, Asm.down, Asm.again back] = some last)
    (hb : last - 4#64 + (back.signExtend 64 <<< 2) = top) {j d : Nat} (D : Down P M f m0 a0 top d d a) (hd : 16 ≤ d) (h16 : d % 16 = 0)
    (hx : readReg a 16#5 = BitVec.ofNat 64 (j + 1)) (hj : j + 1 < 2 ^ 64) :
    (∃ b, Down P M f m0 a0 (if j = 0 then last else top) (d + 4096) (d + 4096) b ∧ readReg b 16#5 = BitVec.ofNat 64 j) ∨
      Stops P M a0 := by
  rcases D.page hP E hd h16 h with ⟨p, b, D1, h1, h2⟩ | h1
  · obtain ⟨h3, h1⟩ := follow_cons h1
    obtain ⟨h4, h1⟩ := follow_cons h1
    have h5 := follow_nil h1
    obtain ⟨fl, S1, F1⟩ := step_down h3 D1.frame.mem.code D1.pc
    have hv : readReg b 16#5 - 1#64 = BitVec.ofNat 64 j := by
      rw [h2, hx, BitVec.ofNat_add (x := j) (y := 1), BitVec.add_sub_cancel]
    rw [hv] at S1 F1
    have hz : fl.z = decide (j = 0) := by
      rw [F1]
      by_cases h0 : j = 0
      · subst h0; rfl
      · rw [decide_eq_false h0, beq_eq_false_iff_ne]
        intro e
        have e := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hj)] at e
        exact h0 e
    have Q1 := D1.quiet (pc' := p + 4#64) S1 rfl rfl rfl rfl fun r hr => counted b fl _ _ hr
    have g1 : readReg (((b.writeGpr 16#5 .x (BitVec.ofNat 64 j)).setNzcv fl).setPc (p + 4#64)) 16#5 = BitVec.ofNat 64 j := rfl
    have z1 : (((b.writeGpr 16#5 .x (BitVec.ofNat 64 j)).setNzcv fl).setPc (p + 4#64)).nzcv.z = fl.z := rfl
    generalize ((b.writeGpr 16#5 .x (BitVec.ofNat 64 j)).setNzcv fl).setPc (p + 4#64) = b1 at Q1 g1 z1
    have S2 := step_again h4 Q1.frame.mem.code Q1.pc
    refine .inl ⟨b1.setPc _, Q1.quiet S2 ?_ rfl rfl rfl fun _ _ => rfl, g1⟩
    show (if b1.nzcv.z = true then p + 4#64 + 4#64 else p + 4#64 + (back.signExtend 64 <<< 2)) = _
    rw [z1, hz, h5]
    by_cases h0 : j = 0
    · rw [ite_eq_left h0, ite_eq_left (decide_eq_true h0)]
    · rw [ite_eq_right h0, ite_eq_right (by rw [decide_eq_false h0]; decide), ← hb, ← h5, BitVec.add_sub_cancel]
  · exact .inr h1

theorem Down.loop (hP : P.Ok) (E : Enter P M f args m0 a0) {top last : BitVec 64} {back : BitVec 19}
    (h : follow P.code top [Asm.page, Asm.touch, Asm.down, Asm.again back] = some last)
    (hb : last - 4#64 + (back.signExtend 64 <<< 2) = top) (j : Nat) :
    ∀ {d : Nat} {a : A64.State}, Down P M f m0 a0 top d d a → 16 ≤ d → d % 16 = 0 → readReg a 16#5 = BitVec.ofNat 64 (j + 1) →
      j + 1 < 2 ^ 64 → (∃ b, Down P M f m0 a0 last (d + 4096 * (j + 1)) (d + 4096 * (j + 1)) b) ∨ Stops P M a0 := by
  induction j with
  | zero =>
    intro d a D hd h16 hx hj
    rcases D.turn hP E h hb hd h16 hx hj with ⟨b, D1, _⟩ | h1
    · exact .inl ⟨b, D1⟩
    · exact .inr h1
  | succ j ih =>
    intro d a D hd h16 hx hj
    rcases D.turn hP E h hb hd h16 hx hj with ⟨b, D1, hx1⟩ | h1
    · rw [ite_eq_right (Nat.succ_ne_zero j)] at D1
      rcases ih D1 (by omega) (by omega) hx1 (Nat.lt_of_succ_lt hj) with ⟨b2, D2⟩ | h2
      · refine .inl ⟨b2, ?_⟩
        rw [Nat.mul_succ, Nat.add_comm (4096 * (j + 1)), ← Nat.add_assoc]
        exact D2
      · exact .inr h2
    · exact .inr h1

structure Turns where
  pages : Nat
  back : BitVec 19
  top : BitVec 64
  last : BitVec 64

structure Turns.Ok (t : Turns) (c : Code) (base e : BitVec 64) (locals : Nat) : Prop where
  any : t.pages ≠ 0
  few : t.pages < 2 ^ 16
  size : locals = 4096 * t.pages + locals % 4096
  head : follow c base [Asm.push, Asm.link, Asm.count t.pages] = some t.top
  body : follow c t.top [Asm.page, Asm.touch, Asm.down, Asm.again t.back] = some t.last
  back : t.last - 4#64 + (t.back.signExtend 64 <<< 2) = t.top
  tail : follow c t.last (Asm.rest (locals % 4096)) = some e

instance (t : Turns) (c : Code) (base e : BitVec 64) (locals : Nat) : Decidable (t.Ok c base e locals) :=
  decidable_of_iff (t.pages ≠ 0 ∧ t.pages < 2 ^ 16 ∧ locals = 4096 * t.pages + locals % 4096 ∧
      follow c base [Asm.push, Asm.link, Asm.count t.pages] = some t.top ∧
      follow c t.top [Asm.page, Asm.touch, Asm.down, Asm.again t.back] = some t.last ∧
      t.last - 4#64 + (t.back.signExtend 64 <<< 2) = t.top ∧ follow c t.last (Asm.rest (locals % 4096)) = some e)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩, fun h => ⟨h.any, h.few, h.size, h.head, h.body, h.back, h.tail⟩⟩

theorem sink_loop (hP : P.Ok) (E : Enter P M f args m0 a0) {locals : Nat} {t : Turns} (h : t.Ok P.code (P.body f).base e locals) :
    (∃ a, Down P M f m0 a0 e (16 + locals) (16 + 4096 * (locals / 4096)) a) ∨ Stops P M a0 := by
  have hsz := h.size
  have hlt : locals % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have hdiv : locals / 4096 = t.pages := by omega
  rcases Down.start hP E h.head with ⟨pc, a, D, h1⟩ | h1
  · obtain ⟨h2, h1⟩ := follow_cons h1
    have h3 := follow_nil h1
    have D1 := D.quiet (step_count h.few h2 D.frame.mem.code D.pc) (pc' := t.top) h3 rfl rfl rfl fun r hr => counted0 a _ _ hr
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h.any
    have hx : readReg ((a.writeGpr 16#5 .x (BitVec.ofNat 64 t.pages)).setPc (pc + 4#64)) 16#5 = BitVec.ofNat 64 (j + 1) := by
      rw [← Nat.succ_eq_add_one, ← hj]; rfl
    have hf := h.few
    rcases Down.loop hP E h.body h.back j D1 (Nat.le_refl _) (by decide) hx (by omega) with ⟨b, D2⟩ | h4
    · rw [← Nat.succ_eq_add_one, ← hj] at D2
      obtain ⟨b3, D3⟩ := D2.rest hlt h.tail
      refine .inl ⟨b3, ?_⟩
      rw [Nat.add_assoc, ← hsz, ← hdiv] at D3
      exact D3
    · exact .inr h4
  · exact .inr h1

inductive Sinks (P : Prog A64.Reg) (f : FnId) (e : BitVec 64) (locals : Nat) : Prop where
  | line : follow P.code (P.body f).base (Asm.frame locals) = some e → Sinks P f e locals
  | loop (t : Turns) : t.Ok P.code (P.body f).base e locals → Sinks P f e locals

theorem Sinks.down {locals : Nat} (h : Sinks P f e locals) (hP : P.Ok) (E : Enter P M f args m0 a0) :
    (∃ a, Down P M f m0 a0 e (16 + locals) (16 + 4096 * (locals / 4096)) a) ∨ Stops P M a0 := by
  cases h with
  | line h => exact sink hP E h
  | loop t h => exact sink_loop hP E h

theorem frame_probed (hP : P.Ok) {locals : Nat} (h : Sinks P f e locals) (hown : P.own f ≤ 16 + locals)
    (hg : 16 + locals % 4096 ≤ P.guard) : Probed P M f := by
  intro args m0 a0 E
  rcases h.down hP E with ⟨a, D⟩ | h1
  · have := D.room
    exact .inl (by omega)
  · exact .inr h1

end Sink

section Accepted

open Leaf.X (Inside)

theorem Inside.byte {c d : Code} (h : Inside c d) (hf : d.base.toNat + d.size ≤ 2 ^ 64) {x : BitVec 64} (hx : c.inBounds x 4 = true) {k : Nat}
    (hk : k < 4) : c.readU8 (x + BitVec.ofNat 64 k) = d.readU8 (x + BitVec.ofNat 64 k) := by
  refine h.same _ ?_
  unfold Code.inBounds at hx ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  have : (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [this]
  omega

theorem Inside.decode {c d : Code} (h : Inside c d) (hf : d.base.toNat + d.size ≤ 2 ^ 64) {x : BitVec 64} (hx : c.inBounds x 4 = true) :
    c.decodeAt x = d.decodeAt x := by
  have h0 := Inside.byte h hf hx (k := 0) (by decide)
  have h1 := Inside.byte h hf hx (k := 1) (by decide)
  have h2 := Inside.byte h hf hx (k := 2) (by decide)
  have h3 := Inside.byte h hf hx (k := 3) (by decide)
  rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x] at h0
  unfold Code.decodeAt Code.readU32
  rw [h0, h1, h2, h3]

theorem Inside.bounds {c d : Code} (h : Inside c d) (hf : d.base.toNat + d.size ≤ 2 ^ 64) {x : BitVec 64} (hx : c.inBounds x 4 = true) :
    d.inBounds x 4 = true := by
  have h1 := h.low
  have h2 := h.high
  unfold Code.size at h2 hf
  unfold Code.inBounds at hx ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  omega

theorem Inside.follow {c d : Code} (h : Inside c d) (hf : d.base.toNat + d.size ≤ 2 ^ 64) {e : BitVec 64} :
    ∀ {is : List A64.Instr} {pc : BitVec 64}, A64Leaf.Descend.follow c pc is = some e → A64Leaf.Descend.follow d pc is = some e
  | [], _, hs => by cases follow_nil hs; rfl
  | i :: is, pc, hs => by
    obtain ⟨h1, hs⟩ := follow_cons hs
    obtain ⟨w, hw⟩ := h1.word
    unfold A64Leaf.Descend.follow
    rw [ite_eq_left ⟨h1.aligned, Inside.bounds h hf h1.inside⟩, ← Inside.decode h hf h1.inside, hw]
    dsimp only
    rw [ite_eq_left rfl]
    exact Inside.follow h hf hs

theorem accepted_probed {P : Prog A64.Reg} {M : Module} {f : FnId} {cfg : A64Leaf.CheckConfig} {hint : A64Leaf.FnHint} (hP : P.Ok)
    (hck : A64Leaf.checkLeaf cfg M (P.body f) hint P.tenv f = .ok ()) (hin : Inside (P.body f) P.code)
    (hown : P.own f ≤ hint.frameMode.totalSize) (hg : 8256 ≤ P.guard) : Probed P M f := by
  have ht : hint.frameMode.totalSize ≤ 16 + hint.frameMode.locals := by
    cases hint.frameMode with
    | frameless => exact Nat.zero_le _
    | leafFrame n hls => exact Nat.le_refl _
  by_cases hd : 4096 < hint.frameMode.locals
  · obtain ⟨e, he⟩ := A64Leaf.accepted_deep hck hd
    exact frame_probed hP (.line (Inside.follow hin hP.fits he)) (Nat.le_trans hown ht) (by omega)
  · exact .small hP (by omega)

end Accepted

namespace Prologue

def straight : Code := ⟨0xc759b0#64, ⟨#[
    0xfd, 0x7b, 0xbf, 0xa9, 0xfd, 0x03, 0x00, 0x91, 0xff, 0x07, 0x40, 0xd1, 0xff, 0x03, 0x00, 0xf9, 0xff, 0x07, 0x40, 0xd1,
    0xff, 0x03, 0x00, 0xf9, 0xff, 0x43, 0x0f, 0xd1]⟩⟩

theorem straight_frame : follow straight 0xc759b0#64 (Asm.frame 9168) = some 0xc759cc#64 := by decide +kernel

theorem straight_short : follow straight 0xc759b0#64 (Asm.frame (4096 + 976)) = none := by decide +kernel

def untouched : Code := ⟨0xc759b0#64, ⟨#[
    0xfd, 0x7b, 0xbf, 0xa9, 0xfd, 0x03, 0x00, 0x91, 0xff, 0x07, 0x40, 0xd1, 0xff, 0x07, 0x40, 0xd1, 0xff, 0x03, 0x00, 0xf9,
    0xff, 0x43, 0x0f, 0xd1]⟩⟩

theorem untouched_refused : follow untouched 0xc759b0#64 (Asm.frame 9168) = none := by decide +kernel

def looping : Code := ⟨0xf55450#64, ⟨#[
    0xfd, 0x7b, 0xbf, 0xa9, 0xfd, 0x03, 0x00, 0x91, 0x10, 0x03, 0x80, 0xd2, 0xff, 0x07, 0x40, 0xd1, 0xff, 0x03, 0x00, 0xf9,
    0x10, 0x06, 0x00, 0xf1, 0xa1, 0xff, 0xff, 0x54, 0xff, 0x03, 0x15, 0xd1]⟩⟩

def turns : Turns where
  pages := 24
  back := -3#19
  top := 0xf5545c#64
  last := 0xf5546c#64

theorem looping_frame : turns.Ok looping 0xf55450#64 0xf55470#64 99648 := by decide +kernel

theorem looping_short : ¬ turns.Ok looping 0xf55450#64 0xf55470#64 (99648 + 4096) := by decide +kernel

theorem looping_count : ¬ ({ turns with pages := 25 } : Turns).Ok looping 0xf55450#64 0xf55470#64 (99648 + 4096) := by decide +kernel

end Prologue

end Leaf.A
