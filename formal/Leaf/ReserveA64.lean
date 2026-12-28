import Leaf.ProbedA64
import Leaf.StepA64

set_option autoImplicit false

namespace Leaf.A

open Ir (Module Mem Val FnId)
open A64Leaf (Code readReg calleeSavedNoLr)
open A64Leaf.Descend (follow follow_cons follow_nil Here)
open Leaf.X (sub_toNat)
open X64Leaf (CodeLoaded)

namespace Asm

def pageOf (r : A64.Reg) (k : BitVec 21) : A64.Instr := .adrp r k
def wordAt (r : A64.Reg) (k : BitVec 12) : A64.Instr := .ldr .x r (.unsignedOff r k)
def moreI (r : A64.Reg) (n : Nat) : A64.Instr := .addSubImm .add .x r r (BitVec.ofNat 12 n) false
def fromSp (r : A64.Reg) : A64.Instr := .addSubImm .add .x r 31#5 0#12 false
def lessR (r p q : A64.Reg) : A64.Instr := .addSubReg .sub .x r p q .lsl 0#6
def lessP (r : A64.Reg) (k : BitVec 12) : A64.Instr := .addSubImm .sub .x r r k true
def cmpR (p q : A64.Reg) : A64.Instr := .addSubReg .subs .x 31#5 p q .lsl 0#6
def peek (r : A64.Reg) : A64.Instr := .ldr .x 31#5 (.unsignedOff r 0#12)
def goto (d : BitVec 26) : A64.Instr := .b d
def above (d : BitVec 19) : A64.Instr := .bCond .hi d

end Asm

theorem here_at {c : Code} {pc : BitVec 64} {i : A64.Instr} (h : Here c pc i) : ∃ w, At c pc w i :=
  let ⟨w, hw⟩ := h.word
  ⟨w, h.aligned, h.inside, hw⟩

section Steps

variable {c : Code} {a : A64.State} {pc : BitVec 64}

theorem do_page {r : A64.Reg} {k : BitVec 21} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (hd : Here c pc (Asm.pageOf r k))
    (hr : r.toNat < 31) :
    ∃ b, Did a b (pc + 4#64) a.sp (upd (readReg a) r ((pc &&& ~~~0xfff#64) + (k.signExtend 64 <<< 12))) a.mem := by
  obtain ⟨w, hd⟩ := here_at hd
  subst hpc
  exact ⟨_, did_write hr (step_at hc rfl hd)⟩

theorem do_moreI {r : A64.Reg} {n : Nat} (hn : n < 4096) (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (hd : Here c pc (Asm.moreI r n))
    (hr : r.toNat < 31) : ∃ b, Did a b (pc + 4#64) a.sp (upd (readReg a) r (readReg a r + BitVec.ofNat 64 n)) a.mem := by
  obtain ⟨w, hd⟩ := here_at hd
  obtain ⟨b, h⟩ := do_add hc hpc hd hr
  have e1 : a.readGprSp r .x = readReg a r := by
    unfold readReg A64.State.readGprSp A64.State.readGpr
    rw [dite_eq_left hr, dite_eq_left hr]
  have e2 : (BitVec.ofNat 12 n).setWidth 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e1, e2] at h
  exact ⟨b, h⟩

theorem do_fromSp {r : A64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (hd : Here c pc (Asm.fromSp r)) (hr : r.toNat < 31) :
    ∃ b, Did a b (pc + 4#64) a.sp (upd (readReg a) r a.sp) a.mem := by
  obtain ⟨w, hd⟩ := here_at hd
  obtain ⟨b, h⟩ := do_add hc hpc hd hr
  have e : a.readGprSp 31#5 .x + (0#12).setWidth 64 = a.sp := BitVec.add_zero a.sp
  rw [e] at h
  exact ⟨b, h⟩

theorem do_lessR {r p q : A64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (hd : Here c pc (Asm.lessR r p q)) (hr : r.toNat < 31) :
    ∃ b, Did a b (pc + 4#64) a.sp (upd (readReg a) r (readReg a p - readReg a q)) a.mem := by
  obtain ⟨w, hd⟩ := here_at hd
  refine ⟨_, hpc ▸ did_write hr ((step_at hc hpc hd).trans ?_)⟩
  rw [← gap_x]
  have e : (readReg a q) <<< 0 = readReg a q := by simp
  conv => rhs; rw [← e]
  rfl

theorem do_lessP {r : A64.Reg} {k : BitVec 12} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (hd : Here c pc (Asm.lessP r k))
    (hr : r.toNat < 31) : ∃ b, Did a b (pc + 4#64) a.sp (upd (readReg a) r (readReg a r - (k.setWidth 64 <<< 12))) a.mem := by
  obtain ⟨w, hd⟩ := here_at hd
  have e1 : a.readGprSp r .x = readReg a r := by
    unfold readReg A64.State.readGprSp A64.State.readGpr
    rw [dite_eq_left hr, dite_eq_left hr]
  have e : a.writeGprSp r .x (readReg a r - (k.setWidth 64 <<< 12)) = a.writeGpr r .x (readReg a r - (k.setWidth 64 <<< 12)) := by
    unfold A64.State.writeGprSp A64.State.writeGpr
    rw [ite_eq_left hr, ite_eq_left hr]
  refine ⟨_, hpc ▸ did_write hr ((step_at hc hpc hd).trans ?_)⟩
  rw [← e, ← gap_x, ← e1]
  rfl

theorem higher (a b : BitVec 64) :
    A64.Nzcv.condHolds .hi (A64.addWithCarry .x a (~~~b) true).2 = decide (b.toNat < a.toNat) := by
  have h1 := borrow a b
  have h2 := no_gap a b
  have h3 : ∀ f : A64.Nzcv, A64.Nzcv.condHolds .hi f = (!A64.Nzcv.condHolds .lo f && !A64.Nzcv.condHolds .eq f) := by
    intro f
    show (f.c && !f.z) = (!!f.c && !f.z)
    rw [Bool.not_not]
  rw [h3, h1, h2]
  by_cases k1 : a.toNat < b.toNat
  · have k2 : ¬ b.toNat < a.toNat := by omega
    simp [k1, k2]
  · by_cases k2 : a = b
    · subst k2
      simp
    · have k3 : b.toNat < a.toNat := by
        have : a.toNat ≠ b.toNat := fun e => k2 (BitVec.eq_of_toNat_eq e)
        omega
      simp [k1, k2, k3]

theorem do_cmpR {p q : A64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (hd : Here c pc (Asm.cmpR p q)) :
    ∃ b, Did a b (pc + 4#64) a.sp (readReg a) a.mem ∧
      A64.Nzcv.condHolds .hi b.nzcv = decide ((readReg a q).toNat < (readReg a p).toNat) := by
  obtain ⟨w, hd⟩ := here_at hd
  let f := (A64.addWithCarry .x (readReg a p) (~~~(readReg a q <<< 0)) true).2
  refine ⟨A64.advance (a.setNzcv f), ⟨(step_at hc hpc hd).trans rfl, ?_, rfl, fun _ => rfl, rfl, rfl⟩, ?_⟩
  · show a.pc + 4#64 = _
    rw [hpc]
  · have e : (readReg a q) <<< 0 = readReg a q := by simp
    show A64.Nzcv.condHolds .hi (A64.addWithCarry .x (readReg a p) (~~~(readReg a q <<< 0)) true).2 = _
    rw [e]
    exact higher _ _

theorem do_goto {d : BitVec 26} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (hd : Here c pc (Asm.goto d)) :
    ∃ b, Did a b (pc + (d.signExtend 64 <<< 2)) a.sp (readReg a) a.mem := by
  obtain ⟨w, hd⟩ := here_at hd
  subst hpc
  exact ⟨_, step_at hc rfl hd, rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem peek_place {r : A64.Reg} (hr : r.toNat < 31) : A64.evalAddr a .x (.unsignedOff r 0#12) = .ok (readReg a r, none) := by
  have hne : r = A64.Reg.sp → a.sp.toNat % 16 = 0 := fun e => absurd (e ▸ hr) (by decide)
  rw [place_of hne]
  have e1 : a.readGprSp r .x = readReg a r := by
    unfold readReg A64.State.readGprSp A64.State.readGpr
    rw [dite_eq_left hr, dite_eq_left hr]
  have e2 : (0#12).setWidth 64 <<< 3 = 0#64 := by decide
  rw [e1, e2, BitVec.add_zero]

theorem do_peek {r : A64.Reg} {v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (hd : Here c pc (Asm.peek r))
    (hr : r.toNat < 31) (h : X64.load64 a.mem (readReg a r) = some v) : ∃ b, Did a b (pc + 4#64) a.sp (readReg a) a.mem := by
  obtain ⟨w, hd⟩ := here_at hd
  change At c pc w (.ldr .x 31#5 (.unsignedOff r 0#12)) at hd
  subst hpc
  refine ⟨A64.advance a, (step_at hc rfl hd).trans ?_, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  unfold A64.execInstr
  rw [peek_place hr]
  dsimp only [A64.wbHasAlias, A64.applyWb]
  rw [show A64.readMem a .x (readReg a r) = some v from h]
  rfl

theorem no_peek {r : A64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (hd : Here c pc (Asm.peek r))
    (hr : r.toNat < 31) (h : a.mem (readReg a r) = none) : A64.step a = .fault (.memUnmapped (readReg a r)) a := by
  obtain ⟨w, hd⟩ := here_at hd
  change At c pc w (.ldr .x 31#5 (.unsignedOff r 0#12)) at hd
  refine (step_at hc hpc hd).trans ?_
  unfold A64.execInstr
  rw [peek_place hr]
  dsimp only [A64.wbHasAlias, A64.applyWb]
  have h1 : A64.readMem a .x (readReg a r) = none := by
    show X64.load64 a.mem (readReg a r) = none
    exact load64_none h
  rw [h1]
  try rfl

end Steps

structure Slide where
  page : BitVec 21
  word : BitVec 12
  below : Nat
  stride : BitVec 12
  fwd : BitVec 26
  back : BitVec 19
  mid : BitVec 64
  top : BitVec 64
  probe : BitVec 64
  last : BitVec 64

def Slide.table (w : Slide) (pc : BitVec 64) : BitVec 64 :=
  (pc &&& ~~~0xfff#64) + (w.page.signExtend 64 <<< 12) + (w.word.setWidth 64 <<< 3)

def Slide.span (w : Slide) : Nat := w.stride.toNat * 4096

def Slide.Ok (w : Slide) (c : Code) (pc e : BitVec 64) : Prop :=
  0 < w.stride.toNat ∧ w.below < 4096 ∧
    follow c pc ([Asm.pageOf 16#5 w.page, Asm.wordAt 16#5 w.word] ++ (if w.below = 0 then [] else [Asm.moreI 16#5 w.below]) ++
      [Asm.fromSp 17#5, Asm.lessR 16#5 17#5 16#5]) = some w.mid ∧
    follow c w.mid [Asm.goto w.fwd] = some w.top ∧ w.mid + (w.fwd.signExtend 64 <<< 2) = w.probe ∧
    follow c w.top [Asm.peek 17#5] = some w.probe ∧
    follow c w.probe [Asm.lessP 17#5 w.stride, Asm.cmpR 17#5 16#5] = some w.last ∧
    (∃ e', follow c w.last [Asm.above w.back] = some e' ∧ follow c e' [Asm.peek 16#5] = some e) ∧
    w.last + (w.back.signExtend 64 <<< 2) = w.top

section Sink

variable {P : Prog A64.Reg} {M : Module} {f : FnId} {args : List Val} {m0 : Mem} {a0 a b : A64.State} {pc pc' e : BitVec 64}
  {d q : Nat}

structure Slip (P : Prog A64.Reg) (M : Module) (f : FnId) (m0 : Mem) (a0 : A64.State) (pc : BitVec 64) (d q : Nat)
    (a : A64.State) : Prop where
  reach : Reach (contract P M) a0 a
  pc : a.pc = pc
  stk : a.sp = a0.sp - BitVec.ofNat 64 d
  frame : InFrame P M f [] m0 a0 m0 a
  room : P.lo + q ≤ a0.sp.toNat

theorem Down.slip (D : Down P M f m0 a0 pc d q a) : Slip P M f m0 a0 pc d q a := ⟨D.reach, D.pc, D.stk, D.frame, D.room⟩

theorem Slip.quiet (D : Slip P M f m0 a0 pc d q a) {g : A64.Reg → BitVec 64} (S : Did a b pc' a.sp g a.mem)
    (hr : ∀ r, r ≠ 16#5 → r ≠ 17#5 → g r = readReg a r) : Slip P M f m0 a0 pc' d q b := by
  have h16 : ∀ r ∈ calleeSavedNoLr, r ≠ 16#5 ∧ r ≠ 17#5 := by decide
  exact ⟨D.reach.trans (first S.step (.here _)), S.pc, S.sp.trans D.stk,
    D.frame.quiet S.mem (fun r h => (S.regs r).trans (hr r (h16 r h).1 (h16 r h).2)) S.sys, D.room⟩

theorem Slip.look (hP : P.Ok) (E : Enter P M f args m0 a0) (D : Slip P M f m0 a0 pc d q a) {r : A64.Reg} (hr : r.toNat < 31)
    (h : follow P.code pc [Asm.peek r] = some e) (h1 : P.lo ≤ (readReg a r).toNat + P.guard)
    (h2 : (readReg a r).toNat + 8 ≤ a0.sp.toNat) :
    (P.lo ≤ (readReg a r).toNat ∧ ∃ b, Slip P M f m0 a0 e d q b ∧ ∀ s, readReg b s = readReg a s) ∨ Stops P M a0 := by
  have hh := hP.hi
  have hhi := E.high
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  obtain ⟨h3, h⟩ := follow_cons h
  cases follow_nil h
  by_cases h4 : P.lo ≤ (readReg a r).toNat
  · obtain ⟨v, hv⟩ := load64_some (D.frame.mem.mapped (a := readReg a r) h4 (by omega) hh)
    obtain ⟨b, S⟩ := do_peek D.frame.mem.code D.pc h3 hr hv
    exact .inl ⟨h4, b, D.quiet S fun _ _ _ => rfl, S.regs⟩
  · have h5 : P.InGuard (readReg a r) := ⟨h1, by omega⟩
    exact .inr ⟨a, D.reach, Fault.of (no_peek D.frame.mem.code D.pc h3 hr (D.frame.mem.guard _ h5)) h5⟩

theorem span_eq (w : Slide) : (w.stride.setWidth 64 <<< 12).toNat = w.span := by
  have := w.stride.isLt
  unfold Slide.span
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  omega

theorem Slip.slide (hP : P.Ok) (E : Enter P M f args m0 a0) {w : Slide} (h : w.Ok P.code pc e)
    (hg : w.span + 4096 ≤ P.guard) (hd : 8 ≤ d) (hs : d ≤ a0.sp.toNat) (n : Nat) :
    ∀ {a : A64.State}, Slip P M f m0 a0 w.probe d q a → (readReg a 17#5).toNat ≤ n →
      P.lo ≤ (readReg a 17#5).toNat + 4080 → (readReg a 17#5).toNat + d ≤ a0.sp.toNat →
      (readReg a 16#5).toNat + d ≤ a0.sp.toNat →
      (P.lo ≤ (readReg a 16#5).toNat ∧ ∃ b, Slip P M f m0 a0 e d q b) ∨ Stops P M a0 := by
  obtain ⟨h0, _, _, _, _, h3, h5, ⟨e', h6, h7⟩, h8⟩ := h
  have hl := hP.low
  have hsp := span_eq w
  have hpos : 0 < w.span := Nat.mul_pos h0 (by decide)
  induction n with
  | zero => intro a D k1 k2 _ _; omega
  | succ n ih =>
    intro a D k1 k2 k3 k4
    obtain ⟨g1, h5'⟩ := follow_cons h5
    obtain ⟨g2, h5'⟩ := follow_cons h5'
    have h9 := follow_nil h5'
    obtain ⟨g3, h6'⟩ := follow_cons h6
    have h10 := follow_nil h6'
    obtain ⟨w3, g3⟩ := here_at g3
    obtain ⟨b1, S1⟩ := do_lessP D.frame.mem.code D.pc g1 (by decide)
    have Q1 := D.quiet S1 fun r _ h9 => upd_other h9
    obtain ⟨b2, S2, F2⟩ := do_cmpR Q1.frame.mem.code Q1.pc g2
    have Q2 := Q1.quiet S2 fun _ _ _ => rfl
    rw [h9] at Q2
    obtain ⟨b3, S3⟩ := do_if Q2.frame.mem.code Q2.pc g3 F2
    have Q3 := Q2.quiet S3 fun _ _ _ => rfl
    have e10 : (readReg b1 17#5).toNat = (readReg a 17#5).toNat - w.span := by
      rw [S1.regs, upd_same, BitVec.toNat_sub, hsp]
      have := (readReg a 17#5).isLt
      omega
    have e11 : readReg b1 16#5 = readReg a 16#5 := by
      rw [S1.regs]
      exact upd_other (by decide)
    have e3 : ∀ s, readReg b3 s = readReg b1 s := fun s => (S3.regs s).trans (S2.regs s)
    by_cases hc : (readReg b1 16#5).toNat < (readReg b1 17#5).toNat
    · rw [decide_eq_true hc, ite_eq_left rfl, h8] at Q3
      rcases Q3.look hP E (by decide) h3 (by rw [e3]; omega) (by rw [e3]; omega) with ⟨k5, b4, D4, e4⟩ | h9
      · rw [e3] at k5
        have e5 : ∀ s, readReg b4 s = readReg b1 s := fun s => (e4 s).trans (e3 s)
        have k6 := ih D4 (by rw [e5]; omega) (by rw [e5]; omega) (by rw [e5]; omega) (by rw [e5, e11]; exact k4)
        rw [e5, e11] at k6
        exact k6
      · exact .inr h9
    · rw [decide_eq_false hc, ite_eq_right Bool.false_ne_true, h10] at Q3
      rcases Q3.look hP E (by decide) h7 (by rw [e3, e11]; rw [e11] at hc; omega) (by rw [e3, e11]; omega) with ⟨k5, b4, D4, _⟩ | h9
      · rw [e3, e11] at k5
        exact .inl ⟨k5, b4, D4⟩
      · exact .inr h9

theorem Slip.reserve (hP : P.Ok) (E : Enter P M f args m0 a0) (D : Slip P M f m0 a0 pc d q a) {w : Slide} (h : w.Ok P.code pc e)
    (hg : w.span + 4096 ≤ P.guard) (hd : 8 ≤ d) (hq : d ≤ q + 4080) {v : BitVec 64}
    (hT : X64.load64 a.mem (w.table pc) = some v) (hv : v.toNat + w.below + 4080 ≤ P.lo) :
    (∃ b, Slip P M f m0 a0 e d (d + (v.toNat + w.below)) b) ∨ Stops P M a0 := by
  have hl := hP.low
  have hr := D.room
  have hs : d ≤ a0.sp.toNat := by omega
  have hw := h
  obtain ⟨_, hb, h1, h2, h4, _⟩ := hw
  obtain ⟨g1, h1⟩ := follow_cons h1
  obtain ⟨g2, h1⟩ := follow_cons h1
  obtain ⟨b0, S0⟩ := do_page D.frame.mem.code D.pc g1 (by decide)
  have Q0 := D.quiet S0 fun r h9 _ => upd_other h9
  obtain ⟨w2, g2⟩ := here_at g2
  have e0 : b0.readGprSp 16#5 .x + (w.word.setWidth 64 <<< 3) = w.table pc := by
    show readReg b0 16#5 + _ = _
    rw [S0.regs, upd_same]
    rfl
  obtain ⟨b1, S1⟩ := do_ldr (v := v) Q0.frame.mem.code Q0.pc g2 (by decide) (fun e => absurd e (by decide))
    (by rw [e0, S0.mem]; exact hT)
  have Q1 := Q0.quiet S1 fun r h9 _ => upd_other h9
  have e1 : readReg b1 16#5 = v := by rw [S1.regs, upd_same]
  have step2 : ∃ p b2, Slip P M f m0 a0 p d q b2 ∧ readReg b2 16#5 = v + BitVec.ofNat 64 w.below ∧
      follow P.code p [Asm.fromSp 17#5, Asm.lessR 16#5 17#5 16#5] = some w.mid := by
    split at h1
    · rename_i h0
      exact ⟨_, b1, Q1, by rw [e1, h0, BitVec.add_zero], h1⟩
    · obtain ⟨g3, h1⟩ := follow_cons h1
      obtain ⟨b2, S2⟩ := do_moreI hb Q1.frame.mem.code Q1.pc g3 (by decide)
      exact ⟨_, b2, Q1.quiet S2 fun r h9 _ => upd_other h9, by rw [S2.regs, upd_same, e1], h1⟩
  obtain ⟨p, b2, Q2, e2, h1⟩ := step2
  obtain ⟨k1, h1⟩ := follow_cons h1
  obtain ⟨k2, h1⟩ := follow_cons h1
  have h1 := follow_nil h1
  obtain ⟨k3, h2⟩ := follow_cons h2
  obtain ⟨b3, S3⟩ := do_fromSp Q2.frame.mem.code Q2.pc k1 (by decide)
  have Q3 := Q2.quiet S3 fun r _ h9 => upd_other h9
  obtain ⟨b4, S4⟩ := do_lessR Q3.frame.mem.code Q3.pc k2 (by decide)
  have Q4 := Q3.quiet S4 fun r h9 _ => upd_other h9
  rw [h1] at Q4
  obtain ⟨b5, S5⟩ := do_goto Q4.frame.mem.code Q4.pc k3
  have Q5 := Q4.quiet S5 fun _ _ _ => rfl
  rw [h4] at Q5
  have hx : readReg b5 17#5 = a0.sp - BitVec.ofNat 64 d := by
    rw [S5.regs, S4.regs, upd_other (by decide), S3.regs, upd_same]
    exact Q2.stk
  have hz : readReg b5 16#5 = a0.sp - BitVec.ofNat 64 d - (v + BitVec.ofNat 64 w.below) := by
    rw [S5.regs, S4.regs, upd_same, S3.regs, S3.regs, upd_same, upd_other (by decide), e2, Q2.stk]
  have hx' : (readReg b5 17#5).toNat = a0.sp.toNat - d := by rw [hx]; exact sub_toNat hs
  have hR : (v + BitVec.ofNat 64 w.below).toNat = v.toNat + w.below := by
    have := a0.sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hz' : (readReg b5 16#5).toNat = a0.sp.toNat - d - (v.toNat + w.below) := by
    have h9 : (a0.sp - BitVec.ofNat 64 d).toNat = a0.sp.toNat - d := sub_toNat hs
    have := a0.sp.isLt
    rw [hz, BitVec.toNat_sub, h9, hR]
    omega
  rcases Slip.slide hP E h hg hd hs _ Q5 (Nat.le_refl _) (by omega) (by omega) (by omega) with ⟨h9, b, D9⟩ | h9
  · exact .inl ⟨b, { D9 with room := by omega }⟩
  · exact .inr h9

def Fixed (P : Prog A64.Reg) (M : Module) (f : FnId) (x v : BitVec 64) : Prop :=
  ∀ args m0 a0, Enter P M f args m0 a0 → X64.load64 a0.mem x = some v ∧ ∀ j : Nat, j < 8 →
    (∃ b : BitVec 8, a0.mem (x + BitVec.ofNat 64 j) = some b) ∧ ¬ Below P (P.edge f a0.sp.toNat) (x + BitVec.ofNat 64 j) ∧
      (∀ r ∈ m0.live, r.has (x + BitVec.ofNat 64 j) 1 = false) ∧ ¬ InOut P M f a0 (x + BitVec.ofNat 64 j)

theorem Fixed.load {x v : BitVec 64} (h : Fixed P M f x v) (E : Enter P M f args m0 a0) {m : Mem} {sv : List (A64.Reg × Nat)}
    (F : InFrame P M f sv m0 a0 m a) : X64.load64 a.mem x = some v := by
  obtain ⟨h1, h2⟩ := h _ _ _ E
  rw [← h1]
  refine load64_congr fun j hj => ?_
  obtain ⟨⟨b, h3⟩, h4, h5, h6⟩ := h2 j hj
  rw [h3]
  exact F.kept _ _ h3 h4 h5 h6

theorem reserve_probed (hP : P.Ok) {locals : Nat} {t v : BitVec 64} (h : Sinks P f t locals) (h16 : locals % 16 = 0) {w : Slide}
    (hw : w.Ok P.code t e) (hT : Fixed P M f (w.table t) v) (hv : v.toNat + w.below + 4080 ≤ P.lo) (hg : w.span + 4096 ≤ P.guard)
    (hown : P.own f ≤ 16 + locals + (v.toNat + w.below)) : Probed P M f := by
  intro args m0 a0 E
  rcases h.down hP E with ⟨a, D⟩ | h1
  · rcases D.slip.reserve hP E hw hg (by omega) (by omega) (hT.load E D.frame) hv with ⟨b, D2⟩ | h2
    · have := D2.room
      exact .inl (by omega)
    · exact .inr h2
  · exact .inr h1

end Sink

end Leaf.A
