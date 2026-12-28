import Leaf.CallA64
import A64Leaf.SymA64Mem

set_option autoImplicit false

namespace Leaf.A

open Ir (World Module Mem Val FnId Dest Region Lay)
open A64Leaf (Code readReg calleeSavedNoLr)
open X64Leaf (CodeLoaded)

def upd (g : A64.Reg → BitVec 64) (r : A64.Reg) (v : BitVec 64) : A64.Reg → BitVec 64 := fun q => if q = r then v else g q

theorem upd_same (g : A64.Reg → BitVec 64) (r : A64.Reg) (v : BitVec 64) : upd g r v r = v := ite_eq_left rfl

theorem upd_other {g : A64.Reg → BitVec 64} {r q : A64.Reg} {v : BitVec 64} (h : q ≠ r) : upd g r v q = g q := ite_eq_right h

theorem upd_saved {g : A64.Reg → BitVec 64} {r : A64.Reg} {v : BitVec 64} (h : r ∉ calleeSavedNoLr) :
    ∀ q ∈ calleeSavedNoLr, upd g r v q = g q := fun _ hq => upd_other fun e => h (e ▸ hq)

structure Did (a b : A64.State) (pc sp : BitVec 64) (g : A64.Reg → BitVec 64) (m : X64.MemFn) : Prop where
  step : A64.step a = .next b
  pc : b.pc = pc
  sp : b.sp = sp
  regs : ∀ r, readReg b r = g r
  mem : b.mem = m
  sys : b.sysregs = a.sysregs

structure At (c : Code) (pc : BitVec 64) (w : BitVec 32) (i : A64.Instr) : Prop where
  even : pc.toNat % 4 = 0
  inside : c.inBounds pc 4 = true
  code : c.decodeAt pc = some (w, i)

section Steps

variable {c : Code} {a : A64.State} {pc : BitVec 64} {w : BitVec 32}

theorem sys_gpr {s : A64.State} {r : A64.Reg} {v : BitVec 64} : (s.writeGpr r .x v).sysregs = s.sysregs := by
  unfold A64.State.writeGpr
  split <;> rfl

theorem step_at {i : A64.Instr} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (h : At c pc w i) :
    A64.step a = A64.execInstr a w i := by
  subst hpc
  exact A64Leaf.code_step_eq_execInstr hc h.even h.inside h.code

theorem reg_all {r : A64.Reg} {v : BitVec 64} (h : r.toNat < 31) (q : A64.Reg) :
    readReg (a.writeGpr r .x v) q = upd (readReg a) r v q := by
  by_cases e : q = r
  · rw [e, upd_same, reg_same h]
  · rw [upd_other e, reg_write e]

theorem did_write {r : A64.Reg} {v : BitVec 64} (h : r.toNat < 31) (hs : A64.step a = .next (A64.advance (a.writeGpr r .x v))) :
    Did a (A64.advance (a.writeGpr r .x v)) (a.pc + 4#64) a.sp (upd (readReg a) r v) a.mem where
  step := hs
  pc := by
    show (a.writeGpr r .x v).pc + 4#64 = _
    rw [A64.writeGpr_preserves_pc]
  sp := write_same.1
  regs q := reg_all h q
  mem := write_same.2
  sys := sys_gpr

theorem next_sp (s : A64.State) : (A64.advance s).sp = s.sp := rfl

theorem next_pc (s : A64.State) : (A64.advance s).pc = s.pc + 4#64 := rfl

theorem next_mem (s : A64.State) : (A64.advance s).mem = s.mem := rfl

theorem reg_mem (s : A64.State) (mw : A64.MemWidth) (x v : BitVec 64) (q : A64.Reg) :
    readReg (A64.advance (A64.writeMem s mw x v)) q = readReg s q := by
  have h : (A64.advance (A64.writeMem s mw x v)).gprs = s.gprs := A64Leaf.writeMem_preserves_gprs s mw x v
  unfold readReg A64.State.readGpr
  rw [h]

theorem reg_put (s : A64.State) (mw : A64.MemWidth) (x v : BitVec 64) (q : A64.Reg) :
    readReg (A64.writeMem s mw x v) q = readReg s q := by
  unfold readReg A64.State.readGpr
  rw [A64Leaf.writeMem_preserves_gprs]

theorem sys_mem (s : A64.State) (mw : A64.MemWidth) (x v : BitVec 64) : (A64.writeMem s mw x v).sysregs = s.sysregs := by
  cases mw <;> simp [A64.writeMem, A64.State.writeU8, A64.State.writeU16, A64.State.writeU32, A64.State.writeU64, A64.State.writeByte]

theorem next_sys (s : A64.State) : (A64.advance s).sysregs = s.sysregs := rfl

theorem sum_x (a b : BitVec 64) : (A64.addWithCarry .x a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 (a.toNat + b.toNat + 0)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_add]
  rfl

theorem gap_x (a b : BitVec 64) : (A64.addWithCarry .x a (~~~b) true).1 = a - b := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 (a.toNat + (~~~b).toNat + 1)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not]
  have := b.isLt
  congr 1
  omega

theorem do_add {r q : A64.Reg} {k : BitVec 12} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.addSubImm .add .x r q k false)) (hr : r.toNat < 31) :
    ∃ b, Did a b (pc + 4#64) a.sp (upd (readReg a) r (a.readGprSp q .x + k.setWidth 64)) a.mem := by
  have e : a.writeGprSp r .x (a.readGprSp q .x + k.setWidth 64) = a.writeGpr r .x (a.readGprSp q .x + k.setWidth 64) := by
    unfold A64.State.writeGprSp A64.State.writeGpr
    rw [ite_eq_left hr, ite_eq_left hr]
  refine ⟨_, hpc ▸ did_write hr ((step_at hc hpc hd).trans ?_)⟩
  rw [← e, ← sum_x]
  rfl

theorem do_sp {q : A64.Reg} {k : BitVec 12} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.addSubImm .add .x A64.Reg.sp q k false)) :
    ∃ b, Did a b (pc + 4#64) (a.readGprSp q .x + k.setWidth 64) (readReg a) a.mem := by
  refine ⟨A64.advance { a with sp := a.readGprSp q .x + k.setWidth 64 }, (step_at hc hpc hd).trans ?_, by rw [← hpc]; rfl, rfl,
    fun _ => rfl, rfl, rfl⟩
  rw [← sum_x]
  rfl

theorem do_down {k : BitVec 12} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.addSubImm .sub .x A64.Reg.sp A64.Reg.sp k false)) :
    ∃ b, Did a b (pc + 4#64) (a.sp - k.setWidth 64) (readReg a) a.mem := by
  refine ⟨A64.advance { a with sp := a.sp - k.setWidth 64 }, (step_at hc hpc hd).trans ?_, by rw [← hpc]; rfl, rfl,
    fun _ => rfl, rfl, rfl⟩
  rw [← gap_x]
  rfl

theorem do_mov {r q : A64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.logicReg .orr .x r 31#5 q .lsl 0#6)) (hr : r.toNat < 31) :
    ∃ b, Did a b (pc + 4#64) a.sp (upd (readReg a) r (readReg a q)) a.mem := by
  refine ⟨_, hpc ▸ did_write hr ((step_at hc hpc hd).trans ?_)⟩
  have e : 0#64 ||| (readReg a q) <<< 0 = readReg a q := by simp
  conv => rhs; rw [← e]
  rfl

theorem mapped_check {s : A64.State} {x : BitVec 64} (h : X64.mapped s.mem x 8 = true) : A64.checkMapped s x 8 = true :=
  A64Leaf.checkMapped_of_mem_exists 8 (X64Leaf.mapped_iff.mp h)

theorem unmapped_check {s : A64.State} {x : BitVec 64} (h : s.mem x = none) : A64.checkMapped s x 8 = false := by
  unfold A64.checkMapped
  rw [h]
  rfl

theorem place_of {q : A64.Reg} {k : BitVec 12} (h : q = A64.Reg.sp → a.sp.toNat % 16 = 0) :
    A64.evalAddr a .x (.unsignedOff q k) = .ok (a.readGprSp q .x + (k.setWidth 64 <<< 3), none) := by
  unfold A64.evalAddr
  have h1 : (true && q == A64.Reg.sp && !A64.isAligned (a.readGprSp q .x) 16) = false := by
    by_cases e : q = A64.Reg.sp
    · subst e
      have h2 : A64.isAligned (a.readGprSp A64.Reg.sp .x) 16 = true := beq_iff_eq.mpr (h rfl)
      rw [h2]
      simp
    · simp [e]
  dsimp only
  rw [h1]
  rfl

theorem place_near {q : A64.Reg} {k : BitVec 9} (h : q = A64.Reg.sp → a.sp.toNat % 16 = 0) :
    A64.evalAddr a .x (.unscaledOff q k) = .ok (a.readGprSp q .x + k.signExtend 64, none) := by
  unfold A64.evalAddr
  have h1 : (true && q == A64.Reg.sp && !A64.isAligned (a.readGprSp q .x) 16) = false := by
    by_cases e : q = A64.Reg.sp
    · subst e
      have h2 : A64.isAligned (a.readGprSp A64.Reg.sp .x) 16 = true := beq_iff_eq.mpr (h rfl)
      rw [h2]
      simp
    · simp [e]
  dsimp only
  rw [h1]
  rfl

theorem str_at {r : A64.Reg} {o : A64.AddrMode} {x : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.str .x r o)) (he : A64.evalAddr a .x o = .ok (x, none)) (h : X64.mapped a.mem x 8 = true) :
    ∃ b, Did a b (pc + 4#64) a.sp (readReg a) (X64.storeRaw a.mem .q x (readReg a r)) := by
  refine ⟨A64.advance (A64.writeMem a .x x (readReg a r)), (step_at hc hpc hd).trans ?_, ?_, ?_, fun q => ?_, ?_, sys_mem _ _ _ _⟩
  · unfold A64.execInstr
    dsimp only
    rw [he]
    dsimp only [A64.wbHasAlias, A64.applyWb]
    rw [show A64.checkMapped a x A64.MemWidth.x.bytes = true from mapped_check h]
    rfl
  · rw [next_pc, A64Leaf.writeMem_preserves_pc, hpc]
  · exact A64Leaf.writeMem_preserves_sp _ _ _ _
  · exact reg_mem _ _ _ _ _
  · rw [X64Leaf.storeRaw_eq]
    exact A64Leaf.writeMem_mem_eq _ _ _ _

theorem no_str_at {r : A64.Reg} {o : A64.AddrMode} {x : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.str .x r o)) (he : A64.evalAddr a .x o = .ok (x, none)) (h : a.mem x = none) :
    A64.step a = .fault (.memUnmapped x) a := by
  refine (step_at hc hpc hd).trans ?_
  unfold A64.execInstr
  dsimp only
  rw [he]
  dsimp only [A64.wbHasAlias, A64.applyWb]
  rw [show A64.checkMapped a x A64.MemWidth.x.bytes = false from unmapped_check h]
  rfl

theorem ldr_at {r : A64.Reg} {o : A64.AddrMode} {x v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.ldr .x r o)) (hr : r.toNat < 31) (he : A64.evalAddr a .x o = .ok (x, none))
    (h : X64.load64 a.mem x = some v) : ∃ b, Did a b (pc + 4#64) a.sp (upd (readReg a) r v) a.mem := by
  refine ⟨_, hpc ▸ did_write hr ((step_at hc hpc hd).trans ?_)⟩
  unfold A64.execInstr
  rw [he]
  dsimp only [A64.wbHasAlias, A64.applyWb]
  rw [show A64.readMem a .x x = some v from h]
  rfl

theorem do_str {r q : A64.Reg} {k : BitVec 12} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.str .x r (.unsignedOff q k))) (hs : q = A64.Reg.sp → a.sp.toNat % 16 = 0)
    (h : X64.mapped a.mem (a.readGprSp q .x + (k.setWidth 64 <<< 3)) 8 = true) :
    ∃ b, Did a b (pc + 4#64) a.sp (readReg a) (X64.storeRaw a.mem .q (a.readGprSp q .x + (k.setWidth 64 <<< 3)) (readReg a r)) :=
  str_at hc hpc hd (place_of hs) h

theorem no_str {r q : A64.Reg} {k : BitVec 12} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.str .x r (.unsignedOff q k))) (hs : q = A64.Reg.sp → a.sp.toNat % 16 = 0)
    (h : a.mem (a.readGprSp q .x + (k.setWidth 64 <<< 3)) = none) :
    A64.step a = .fault (.memUnmapped (a.readGprSp q .x + (k.setWidth 64 <<< 3))) a := no_str_at hc hpc hd (place_of hs) h

theorem do_ldr {r q : A64.Reg} {k : BitVec 12} {v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.ldr .x r (.unsignedOff q k))) (hr : r.toNat < 31) (hs : q = A64.Reg.sp → a.sp.toNat % 16 = 0)
    (h : X64.load64 a.mem (a.readGprSp q .x + (k.setWidth 64 <<< 3)) = some v) :
    ∃ b, Did a b (pc + 4#64) a.sp (upd (readReg a) r v) a.mem := ldr_at hc hpc hd hr (place_of hs) h

theorem do_sum {r p q : A64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (hd : At c pc w (.addSubReg .add .x r p q .lsl 0#6))
    (hr : r.toNat < 31) : ∃ b, Did a b (pc + 4#64) a.sp (upd (readReg a) r (readReg a p + readReg a q)) a.mem := by
  refine ⟨_, hpc ▸ did_write hr ((step_at hc hpc hd).trans ?_)⟩
  rw [← sum_x]
  have e : (readReg a q) <<< 0 = readReg a q := by simp
  conv => rhs; rw [← e]
  rfl

theorem do_eor {r p q : A64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (hd : At c pc w (.logicReg .eor .x r p q .lsl 0#6))
    (hr : r.toNat < 31) : ∃ b, Did a b (pc + 4#64) a.sp (upd (readReg a) r (readReg a p ^^^ readReg a q)) a.mem := by
  refine ⟨_, hpc ▸ did_write hr ((step_at hc hpc hd).trans ?_)⟩
  have e : (readReg a q) <<< 0 = readReg a q := by simp
  conv => rhs; rw [← e]
  rfl

theorem borrow (a b : BitVec 64) :
    A64.Nzcv.condHolds .lo (A64.addWithCarry .x a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  show (!((BitVec.ofNat 64 (a.toNat + (~~~b).toNat + 1)).toNat != a.toNat + (~~~b).toNat + 1)) = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_not]
  have h1 := a.isLt
  have h2 := b.isLt
  by_cases h : a.toNat < b.toNat
  · rw [decide_eq_true h, Nat.mod_eq_of_lt (by omega)]
    simp
  · rw [decide_eq_false h, Bool.not_eq_false', bne_iff_ne]
    omega

theorem no_gap (a b : BitVec 64) : A64.Nzcv.condHolds .eq (A64.addWithCarry .x a (~~~b) true).2 = decide (a = b) := by
  have h : A64.Nzcv.condHolds .eq (A64.addWithCarry .x a (~~~b) true).2 = ((A64.addWithCarry .x a (~~~b) true).1 == 0#64) := rfl
  rw [h, gap_x]
  by_cases e : a = b
  · rw [e, decide_eq_true rfl, BitVec.sub_self]
    rfl
  · rw [decide_eq_false e, beq_eq_false_iff_ne]
    intro h1
    exact e (by bv_omega)

theorem do_subs {r q : A64.Reg} {k : BitVec 12} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.addSubImm .subs .x r q k false)) (hr : r.toNat < 31) :
    ∃ b, Did a b (pc + 4#64) a.sp (upd (readReg a) r (a.readGprSp q .x - k.setWidth 64)) a.mem ∧
      A64.Nzcv.condHolds .lo b.nzcv = decide ((a.readGprSp q .x).toNat < (k.setWidth 64).toNat) := by
  let f := (A64.addWithCarry .x (a.readGprSp q .x) (~~~(k.setWidth 64)) true).2
  refine ⟨A64.advance ((a.writeGpr r .x (a.readGprSp q .x - k.setWidth 64)).setNzcv f), ⟨(step_at hc hpc hd).trans ?_, ?_, ?_, fun q => ?_, ?_, sys_gpr⟩,
    borrow _ _⟩
  · rw [← gap_x]
    rfl
  · show (a.writeGpr r .x _).pc + 4#64 = _
    rw [A64.writeGpr_preserves_pc, hpc]
  · exact write_same.1
  · exact reg_all hr q
  · exact write_same.2

theorem do_cmp {q : A64.Reg} {k : BitVec 12} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.addSubImm .subs .x 31#5 q k false)) :
    ∃ b, Did a b (pc + 4#64) a.sp (readReg a) a.mem ∧
      A64.Nzcv.condHolds .eq b.nzcv = decide (a.readGprSp q .x = k.setWidth 64) := by
  let f := (A64.addWithCarry .x (a.readGprSp q .x) (~~~(k.setWidth 64)) true).2
  refine ⟨A64.advance (a.setNzcv f), ⟨(step_at hc hpc hd).trans rfl, ?_, rfl, fun _ => rfl, rfl, rfl⟩, no_gap _ _⟩
  show a.pc + 4#64 = _
  rw [hpc]

theorem do_if {q : A64.Cond} {k : BitVec 19} {z : Bool} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.bCond q k)) (h : A64.Nzcv.condHolds q a.nzcv = z) :
    ∃ b, Did a b (if z then pc + (k.signExtend 64 <<< 2) else pc + 4#64) a.sp (readReg a) a.mem := by
  subst hpc
  have hs : A64.step a = (if A64.Nzcv.condHolds q a.nzcv then .next (a.setPc (a.pc + (k.signExtend 64 <<< 2))) else .next (A64.advance a)) :=
    step_at hc rfl hd
  rw [h] at hs
  cases z with
  | true => exact ⟨_, hs, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  | false => exact ⟨_, hs, rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem do_ret (hc : CodeLoaded c a.mem) (hpc : a.pc = pc) (hd : At c pc w (.ret A64.Reg.lr)) :
    ∃ b, Did a b (readReg a A64.Reg.lr) a.sp (readReg a) a.mem :=
  ⟨_, (step_at hc hpc hd).trans rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem pair_down (hs : a.sp.toNat % 16 = 0) :
    A64.evalPairAddr a .x (.preIdx A64.Reg.sp 0x7e#7) = .ok (a.sp - 16#64, some (A64.Reg.sp, a.sp - 16#64)) := by
  unfold A64.evalPairAddr
  have h2 : A64.isAligned (a.readGprSp A64.Reg.sp .x) 16 = true := beq_iff_eq.mpr hs
  dsimp only
  rw [h2]
  have e : a.sp - 16#64 = a.readGprSp A64.Reg.sp .x + ((0x7e#7).signExtend 64 <<< 3) := by
    show a.sp - 16#64 = a.sp + _
    rw [show ((0x7e#7).signExtend 64 <<< 3 : BitVec 64) = 0xfffffffffffffff0#64 from by decide]
    bv_omega
  rw [e]
  rfl

theorem pair_up (hs : a.sp.toNat % 16 = 0) :
    A64.evalPairAddr a .x (.postIdx A64.Reg.sp 0x02#7) = .ok (a.sp, some (A64.Reg.sp, a.sp + 16#64)) := by
  unfold A64.evalPairAddr
  have h2 : A64.isAligned (a.readGprSp A64.Reg.sp .x) 16 = true := beq_iff_eq.mpr hs
  dsimp only
  rw [h2]
  rfl

theorem do_stp (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.stp .x A64.Reg.fp A64.Reg.lr (.preIdx A64.Reg.sp 0x7e#7))) (hs : a.sp.toNat % 16 = 0)
    (h1 : X64.mapped a.mem (a.sp - 16#64) 8 = true) (h2 : X64.mapped a.mem (a.sp - 16#64 + 8#64) 8 = true) :
    ∃ b, Did a b (pc + 4#64) (a.sp - 16#64) (readReg a)
      (X64.storeRaw (X64.storeRaw a.mem .q (a.sp - 16#64) (readReg a A64.Reg.fp)) .q (a.sp - 16#64 + 8#64) (readReg a A64.Reg.lr)) := by
  let s : A64.State := { a with sp := a.sp - 16#64 }
  let s1 := A64.writeMem s .x (a.sp - 16#64) (readReg a A64.Reg.fp)
  refine ⟨A64.advance (A64.writeMem s1 .x (a.sp - 16#64 + 8#64) (readReg a A64.Reg.lr)), (step_at hc hpc hd).trans ?_, ?_, ?_,
    fun q => ?_, ?_, by rw [next_sys, sys_mem, sys_mem]⟩
  · unfold A64.execInstr
    dsimp only
    rw [pair_down hs]
    have e1 : A64.applyWb a (some (A64.Reg.sp, a.sp - 16#64)) = s := rfl
    have e2 : (A64.wbHasAlias A64.Reg.fp (some (A64.Reg.sp, a.sp - 16#64)) ||
      A64.wbHasAlias A64.Reg.lr (some (A64.Reg.sp, a.sp - 16#64))) = false := rfl
    dsimp only
    rw [e2, e1, show A64.checkMapped a (a.sp - 16#64) A64.MemWidth.x.bytes = true from mapped_check h1,
      show A64.checkMapped a (a.sp - 16#64 + 8#64) A64.MemWidth.x.bytes = true from mapped_check h2]
    exact ite_eq_right Bool.false_ne_true
  · rw [next_pc, A64Leaf.writeMem_preserves_pc, A64Leaf.writeMem_preserves_pc, ← hpc]
  · rw [next_sp, A64Leaf.writeMem_preserves_sp, A64Leaf.writeMem_preserves_sp]
  · exact (reg_mem _ _ _ _ _).trans (reg_put _ _ _ _ _)
  · rw [X64Leaf.storeRaw_eq, X64Leaf.storeRaw_eq]
    have e : s1.mem = A64Leaf.applyMemWrite a.mem .x (a.sp - 16#64) (readReg a A64.Reg.fp) := A64Leaf.writeMem_mem_eq s .x _ _
    rw [next_mem, A64Leaf.writeMem_mem_eq, e]
    rfl

theorem no_stp (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.stp .x A64.Reg.fp A64.Reg.lr (.preIdx A64.Reg.sp 0x7e#7))) (hs : a.sp.toNat % 16 = 0)
    (h : a.mem (a.sp - 16#64) = none) : A64.step a = .fault (.memUnmapped (a.sp - 16#64)) a := by
  refine (step_at hc hpc hd).trans ?_
  unfold A64.execInstr
  dsimp only
  rw [pair_down hs]
  dsimp only
  rw [show A64.checkMapped a (a.sp - 16#64) A64.MemWidth.x.bytes = false from unmapped_check h]
  rfl

theorem do_ldp {u v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.pc = pc)
    (hd : At c pc w (.ldp .x A64.Reg.fp A64.Reg.lr (.postIdx A64.Reg.sp 0x02#7))) (hs : a.sp.toNat % 16 = 0)
    (h1 : X64.load64 a.mem a.sp = some u) (h2 : X64.load64 a.mem (a.sp + 8#64) = some v) :
    ∃ b, Did a b (pc + 4#64) (a.sp + 16#64) (upd (upd (readReg a) A64.Reg.fp u) A64.Reg.lr v) a.mem := by
  let s : A64.State := { a with sp := a.sp + 16#64 }
  let s1 := s.writeGpr A64.Reg.fp .x u
  refine ⟨A64.advance (s1.writeGpr A64.Reg.lr .x v), (step_at hc hpc hd).trans ?_, ?_, ?_, fun q => ?_, ?_,
    by rw [next_sys, sys_gpr, sys_gpr]⟩
  · unfold A64.execInstr
    dsimp only
    rw [pair_up hs]
    dsimp only
    rw [show A64.readMem a .x a.sp = some u from h1, show A64.readMem a .x (a.sp + 8#64) = some v from h2]
    rfl
  · rw [next_pc, A64.writeGpr_preserves_pc, A64.writeGpr_preserves_pc, ← hpc]
  · exact write_same.1.trans write_same.1
  · show readReg (s1.writeGpr A64.Reg.lr .x v) q = _
    rw [reg_all (by decide)]
    unfold upd
    split
    · rfl
    · exact reg_all (a := s) (by decide) q
  · exact write_same.2.trans write_same.2

end Steps

section Frames

variable {P : Prog A64.Reg} {M : Module} {f : FnId} {args : List Val} {sv : List (A64.Reg × Nat)} {m0 m : Mem} {a0 a b : A64.State}

theorem Fault.at {x : BitVec 64} (h : A64.step a = .fault (.memUnmapped x) a) (hx : P.InGuard x) : Fault P a :=
  ⟨x, 0, h, by decide, by rw [BitVec.add_zero]; exact hx⟩

theorem guard_none {t : Nat} {g : X64.MemFn} (h : MemOk P t m g) {x : BitVec 64} (h1 : x.toNat < P.lo)
    (h2 : P.lo ≤ x.toNat + P.guard) : g x = none ∧ P.InGuard x := ⟨h.guard x ⟨h2, h1⟩, h2, h1⟩

theorem low_sub {s : BitVec 64} {k : Nat} (h : k ≤ s.toNat) : (s - BitVec.ofNat 64 k).toNat = s.toNat - k := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := s.isLt
  omega

theorem InFrame.open {w1 w2 : BitVec 32} (hP : P.Ok) (E : Enter P M f args m0 a0) (hr : P.lo + 16 ≤ a0.sp.toNat)
    (h1 : At P.code (P.body f).base w1 (.stp .x A64.Reg.fp A64.Reg.lr (.preIdx A64.Reg.sp 0x7e#7)))
    (h2 : At P.code ((P.body f).base + 4#64) w2 (.addSubImm .add .x A64.Reg.fp A64.Reg.sp 0#12 false)) :
    ∃ b, Reach (contract P M) a0 b ∧ b.pc = (P.body f).base + 4#64 + 4#64 ∧ InFrame P M f [] m0 a0 m0 b ∧ b.sp = a0.sp - 16#64 ∧
      ∀ r, r ≠ A64.Reg.fp → readReg b r = readReg a0 r := by
  have hh := hP.hi
  have hg := hP.guard
  have hl := hP.low
  have hhi := E.high
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := low_sub (k := 16) (by omega)
  have h8 : (a0.sp - 8#64).toNat = a0.sp.toNat - 8 := low_sub (k := 8) (by omega)
  have e8 : a0.sp - 16#64 + 8#64 = a0.sp - 8#64 := by bv_omega
  obtain ⟨b1, D1⟩ := do_stp E.mem.code E.pc h1 E.align (X64Leaf.mapped_iff.mpr (E.mem.mapped (by omega) (by omega) hh))
    (by rw [e8]; exact X64Leaf.mapped_iff.mpr (E.mem.mapped (by omega) (by omega) hh))
  have dm := D1.mem
  rw [e8] at dm
  have hm1 : MemOk P (P.edge f a0.sp.toNat) m0 b1.mem := by
    rw [dm]
    exact (E.mem.store hP hhi (by omega) (by omega)).store hP hhi (by omega) (by omega)
  obtain ⟨b2, D2⟩ := do_add hm1.code D1.pc h2 (by decide)
  have hs : b2.sp = a0.sp - 16#64 := D2.sp.trans D1.sp
  have hfp : readReg b2 A64.Reg.fp = a0.sp - 16#64 := by
    rw [D2.regs, upd_same]
    show b1.sp + 0#64 = _
    rw [BitVec.add_zero, D1.sp]
  have ho : ∀ r, r ≠ A64.Reg.fp → readReg b2 r = readReg a0 r := fun r hr => by rw [D2.regs, upd_other hr, D1.regs]
  have hm := D2.mem.trans dm
  refine ⟨b2, .more D1.step (.more D2.step (.here _)), D2.pc, ?_, hs, ho⟩
  refine ⟨hfp, ?_, ?_, (fun _ h => nomatch h), fun r _ hr _ => ho r hr, ?_, fun r hr => .inl hr, fun r hr _ => hr, ?_, ?_,
    congrFun (D2.sys.trans D1.sys) _, rfl⟩
  · rw [hm, load64_other (.inl (by omega)) (by omega) (by omega)]; exact load64_same _ _ _
  · rw [hm]; exact load64_same _ _ _
  · rw [D2.mem]; exact hm1
  · intro x b hb _
    rw [hm]; exact store_some _ _ _ _ (store_some _ _ _ _ ⟨b, hb⟩)
  · intro x b hb h3 _ _
    rw [hm, store_other _ _ _ _ fun j hj e => h3 ⟨?_, ?_⟩, store_other _ _ _ _ fun j hj e => h3 ⟨?_, ?_⟩]
    · exact hb
    · rw [e, off_add (by omega) hj]; omega
    · rw [e, off_add (by omega) hj]; omega
    · rw [e, off_add (by omega) hj]; omega
    · rw [e, off_add (by omega) hj]; omega

theorem InFrame.spill (hP : P.Ok) (F : InFrame P M f sv m0 a0 m a) (hhi : P.edge f a0.sp.toNat ≤ P.hi) {x v : BitVec 64}
    (h1 : P.lo ≤ x.toNat) (h2 : x.toNat + 24 ≤ a0.sp.toNat) (hv : ∀ p ∈ sv, x.toNat + 24 + p.2 ≤ a0.sp.toNat)
    (hm : b.mem = X64.storeRaw a.mem .q x v) (hr : ∀ r ∈ calleeSavedNoLr, readReg b r = readReg a r)
    (hs : b.sysregs = a.sysregs) : InFrame P M f sv m0 a0 m b := by
  have hh := hP.hi
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := low_sub (k := 16) (by omega)
  have h8 : (a0.sp - 8#64).toNat = a0.sp.toNat - 8 := low_sub (k := 8) (by omega)
  refine ⟨(hr _ (by decide)).trans F.fp, ?_, ?_, ?_, ?_, ?_, F.live, F.slots, ?_, ?_, (congrFun hs _).trans F.sys, F.thread⟩
  · rw [hm, load64_other (.inr (by omega)) (by omega) (by omega)]; exact F.old
  · rw [hm, load64_other (.inr (by omega)) (by omega) (by omega)]; exact F.link
  · intro p hp
    have h3 := hv p hp
    have h4 : (a0.sp - BitVec.ofNat 64 (16 + p.2)).toNat = a0.sp.toNat - (16 + p.2) := low_sub (by omega)
    rw [hm, load64_other (.inr (by omega)) (by omega) (by omega)]
    exact F.saved p hp
  · intro r h3 h4 h5
    rw [hr r h3]
    exact F.regs r h3 h4 h5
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

theorem save {r : A64.Reg} {k : Nat} (F : InFrame P M f [] m0 a0 m a)
    (h : X64.load64 a.mem (a0.sp - BitVec.ofNat 64 (16 + k)) = some (readReg a0 r)) : InFrame P M f [(r, k)] m0 a0 m a :=
  { F with
    saved := fun p hp => by cases List.mem_singleton.mp hp; exact h
    regs := fun q hq h1 _ => F.regs q hq h1 (fun h => nomatch h) }

theorem reuse (F : InFrame P M f sv m0 a0 m a) (hm : b.mem = a.mem) (hb : A64.Reg.fp ∉ sv.map Prod.fst)
    (hr : ∀ r ∈ calleeSavedNoLr, r ∉ sv.map Prod.fst → readReg b r = readReg a r) (hs : b.sysregs = a.sysregs) :
    InFrame P M f sv m0 a0 m b :=
  ⟨(hr _ (by decide) hb).trans F.fp, hm ▸ F.old, hm ▸ F.link, fun p hp => hm ▸ F.saved p hp,
    fun r h1 h2 h3 => (hr r h1 h3).trans (F.regs r h1 h2 h3), hm ▸ F.mem, F.live, F.slots, hm ▸ F.maps, hm ▸ F.kept,
    (congrFun hs _).trans F.sys, F.thread⟩

theorem InFrame.finish {q : A64.Reg} {k : Nat} {o : BitVec 9} {pc : BitVec 64} {w1 w2 w3 w4 : BitVec 32} (hal : a0.sp.toNat % 16 = 0)
    (h16 : 16 ≤ a0.sp.toNat) (hq : q ∈ calleeSavedNoLr) (hn : q ≠ A64.Reg.fp) (hs : q.toNat < 31)
    (hk : a0.sp - 16#64 + o.signExtend 64 = a0.sp - BitVec.ofNat 64 (16 + k)) (F : InFrame P M f [(q, k)] m0 a0 m a) (hpc : a.pc = pc)
    (h1 : At P.code pc w1 (.ldr .x q (.unscaledOff A64.Reg.fp o)))
    (h2 : At P.code (pc + 4#64) w2 (.addSubImm .add .x A64.Reg.sp A64.Reg.fp 0#12 false))
    (h3 : At P.code (pc + 4#64 + 4#64) w3 (.ldp .x A64.Reg.fp A64.Reg.lr (.postIdx A64.Reg.sp 0x02#7)))
    (h4 : At P.code (pc + 4#64 + 4#64 + 4#64) w4 (.ret A64.Reg.lr)) :
    ∃ b, Reach (contract P M) a b ∧ b.mem = a.mem ∧ b.pc = readReg a0 A64.Reg.lr ∧ b.sp = a0.sp ∧
      (∀ r ∈ calleeSavedNoLr, readReg b r = readReg a0 r) ∧
      (∀ r, r ≠ q → r ≠ A64.Reg.fp → r ≠ A64.Reg.lr → readReg b r = readReg a r) ∧ b.sysregs = a.sysregs := by
  have c0 := F.mem.code
  have e16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := low_sub (k := 16) h16
  have hf : a.readGprSp A64.Reg.fp .x = a0.sp - 16#64 := F.fp
  have hw : X64.load64 a.mem (a.readGprSp A64.Reg.fp .x + o.signExtend 64) = some (readReg a0 q) := by
    rw [hf, hk]
    exact F.saved (q, k) (List.mem_singleton.mpr rfl)
  have he : A64.evalAddr a .x (.unscaledOff A64.Reg.fp o) = .ok (a.readGprSp A64.Reg.fp .x + o.signExtend 64, none) :=
    place_near (q := A64.Reg.fp) (k := o) (a := a) (fun h => absurd h (by decide))
  obtain ⟨b1, D1⟩ := ldr_at c0 hpc h1 hs he hw
  have c1 : CodeLoaded P.code b1.mem := D1.mem ▸ c0
  obtain ⟨b2, D2⟩ := do_sp c1 D1.pc h2
  have c2 : CodeLoaded P.code b2.mem := D2.mem ▸ c1
  have s2 : b2.sp = a0.sp - 16#64 := by
    rw [D2.sp]
    show readReg b1 A64.Reg.fp + 0#64 = _
    rw [BitVec.add_zero, D1.regs, upd_other (Ne.symm hn)]
    exact F.fp
  have e2 : b2.mem = a.mem := D2.mem.trans D1.mem
  obtain ⟨b3, D3⟩ := do_ldp c2 D2.pc h3 (by rw [s2, e16]; omega) (by rw [s2, e2]; exact F.old)
    (by rw [s2, e2, show a0.sp - 16#64 + 8#64 = a0.sp - 8#64 by bv_omega]; exact F.link)
  obtain ⟨b4, D4⟩ := do_ret (D3.mem ▸ c2) D3.pc h4
  refine ⟨b4, .more D1.step (.more D2.step (.more D3.step (.more D4.step (.here _)))), D4.mem.trans (D3.mem.trans e2),
    by rw [D4.pc, D3.regs, upd_same], by rw [D4.sp, D3.sp, s2]; bv_omega, fun r hr => ?_, fun r r1 r2 r3 => ?_,
    D4.sys.trans (D3.sys.trans (D2.sys.trans D1.sys))⟩
  · rw [D4.regs, D3.regs]
    have hl : r ≠ A64.Reg.lr := fun e => absurd (e ▸ hr) (by decide)
    rw [upd_other hl]
    by_cases e1 : r = A64.Reg.fp
    · rw [e1, upd_same]
    · rw [upd_other e1, D2.regs, D1.regs]
      by_cases e3 : r = q
      · rw [e3, upd_same]
      · rw [upd_other e3]
        exact F.regs r hr e1 fun h => e3 (List.mem_singleton.mp h)
  · rw [D4.regs, D3.regs, upd_other r3, upd_other r2, D2.regs, D1.regs, upd_other r1]

end Frames

end Leaf.A
