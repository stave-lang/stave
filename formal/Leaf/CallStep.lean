import Leaf.CallX64

set_option autoImplicit false

namespace Leaf.X

open Ir (Module Mem Val FnId)
open A64Leaf (Code)
open X64Leaf (CodeLoaded calleeSaved savable decodeAt)

def upd (g : X64.Reg → BitVec 64) (r : X64.Reg) (v : BitVec 64) : X64.Reg → BitVec 64 := fun i => if i = r then v else g i

theorem upd_same (g : X64.Reg → BitVec 64) (r : X64.Reg) (v : BitVec 64) : upd g r v r = v := ite_eq_left rfl

theorem upd_other {g : X64.Reg → BitVec 64} {r q : X64.Reg} {v : BitVec 64} (h : q ≠ r) : upd g r v q = g q :=
  ite_eq_right h

theorem upd_saved {g : X64.Reg → BitVec 64} {r : X64.Reg} {v : BitVec 64} (h : r ∉ calleeSaved) :
    ∀ q ∈ calleeSaved, upd g r v q = g q := fun _ hq => upd_other fun e => h (e ▸ hq)

structure Did (a b : X64.State) (pc : BitVec 64) (g : X64.Reg → BitVec 64) (m : X64.MemFn) : Prop where
  step : X64.step a = .next b
  rip : b.rip = pc
  gprs : b.gprs = g
  mem : b.mem = m
  fs : b.fs = a.fs

theorem Did.of {c : Code} {a : X64.State} {pc : BitVec 64} {i : X64.Instr} {n : Nat} {b : X64.State}
    (hc : CodeLoaded c a.mem) (hpc : a.rip = pc) (hd : decodeAt c pc = some (i, n))
    (he : X64.execInstr a (pc + BitVec.ofNat 64 n) i = .ok b) (hf : b.fs = a.fs := by rfl) : Did a b b.rip b.gprs b.mem :=
  ⟨step_at hc hpc hd he, rfl, rfl, rfl, hf⟩

theorem write_ok {a : X64.State} {x v : BitVec 64} (h : X64.mapped a.mem x 8 = true) :
    a.writeMem .q x v = .ok { a with mem := X64.storeRaw a.mem .q x v } := ite_eq_left h

theorem write_bad {a : X64.State} {x v : BitVec 64} (h : X64.mapped a.mem x 8 = false) :
    a.writeMem .q x v = .error (.fault (.unmapped x)) :=
  ite_eq_right (fun e : X64.mapped a.mem x 8 = true => by rw [h] at e; cases e)

theorem read_ok {a : X64.State} {x v : BitVec 64} (h : X64.load64 a.mem x = some v) : a.readMem .q x = .ok v := by
  show (match X64.load64 a.mem x with
    | some v => Except.ok v
    | none => Except.error (X64.Stop.fault (.unmapped x)) : X64.Exec (BitVec 64)) = _
  rw [h]

section Steps

variable {c : Code} {a : X64.State} {pc : BitVec 64} {n : Nat}

theorem do_push {r : X64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.mem (.push (.reg r)), n)) (h : X64.mapped a.mem (sp a - 8#64) 8 = true) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs X64.Reg.rsp (sp a - 8#64))
      (X64.storeRaw a.mem .q (sp a - 8#64) (a.gprs r)) := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨_, a.xmm, _, a.flags, _, a.junk, a.fs⟩) ?_⟩
  show (a.push64 (a.gprs r)).map (·.go (pc + BitVec.ofNat 64 n)) = _
  unfold X64.State.push64
  rw [write_ok h]
  rfl

theorem no_push {r : X64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.mem (.push (.reg r)), n)) (h : X64.mapped a.mem (sp a - 8#64) 8 = false) :
    X64.step a = .fault (.unmapped (sp a - 8#64)) a := by
  refine fault_at hc hpc hd ?_
  show (a.push64 (a.gprs r)).map (·.go (pc + BitVec.ofNat 64 n)) = _
  unfold X64.State.push64
  rw [write_bad h]
  rfl

theorem do_mov {r q : X64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.mov .q (.reg r) (.reg q)), n)) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r (a.gprs q)) a.mem :=
  ⟨_, Did.of hc hpc hd (b := ⟨_, a.xmm, _, a.flags, _, a.junk, a.fs⟩) rfl⟩

theorem do_sub {r : X64.Reg} {v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.bin .sub .q (.reg r) (.imm v)), n)) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r (a.gprs r - v)) a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨_, a.xmm, _, (X64.flagsSub .q (a.gprs r) v false).2, _, a.junk, a.fs⟩) ?_⟩
  rw [← BitVec.sub_zero (a.gprs r - v)]
  rfl

theorem do_test {r : X64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.bin .test .q (.reg r) (.reg r)), n)) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) a.gprs a.mem ∧ X64.holds .e b.flags = some (decide (a.gprs r = 0#64)) := by
  refine ⟨⟨a.gprs, a.xmm, _, X64.flagsLogic .q (a.gprs r &&& a.gprs r), a.mem, a.junk, a.fs⟩, Did.of hc hpc hd rfl, ?_⟩
  show some (X64.trunc .q (a.gprs r &&& a.gprs r) == 0#64) = _
  rw [BitVec.and_self]
  rfl

theorem do_je {rel : BitVec 64} {z : Bool} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.flow (.jcc .e rel), n)) (h : X64.holds .e a.flags = some z) :
    ∃ b, Did a b (if z then pc + BitVec.ofNat 64 n + rel else pc + BitVec.ofNat 64 n) a.gprs a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨a.gprs, a.xmm, _, a.flags, a.mem, a.junk, a.fs⟩) ?_⟩
  show X64.execFlow a (pc + BitVec.ofNat 64 n) (.jcc .e rel) = _
  unfold X64.execFlow
  dsimp only
  rw [h]
  rfl

theorem do_store {r q : X64.Reg} {d : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.mov .q (.mem ⟨.reg r, none, d⟩) (.reg q)), n))
    (h : X64.mapped a.mem (a.gprs r + d) 8 = true) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) a.gprs (X64.storeRaw a.mem .q (a.gprs r + d) (a.gprs q)) := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨a.gprs, a.xmm, _, a.flags, _, a.junk, a.fs⟩) ?_⟩
  rw [← BitVec.add_zero (a.gprs r)] at h ⊢
  show (a.writeMem .q (a.gprs r + 0#64 + d) (a.gprs q) >>= fun s => pure (s.go (pc + BitVec.ofNat 64 n))) = _
  rw [write_ok h]
  rfl

theorem no_store {r q : X64.Reg} {d : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.mov .q (.mem ⟨.reg r, none, d⟩) (.reg q)), n))
    (h : X64.mapped a.mem (a.gprs r + d) 8 = false) : X64.step a = .fault (.unmapped (a.gprs r + d)) a := by
  refine fault_at hc hpc hd ?_
  rw [← BitVec.add_zero (a.gprs r)] at h ⊢
  show (a.writeMem .q (a.gprs r + 0#64 + d) (a.gprs q) >>= fun s => pure (s.go (pc + BitVec.ofNat 64 n))) = _
  rw [write_bad h]
  rfl

theorem do_addm {r q : X64.Reg} {d v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.bin .add .q (.reg r) (.mem ⟨.reg q, none, d⟩)), n))
    (h : X64.load64 a.mem (a.gprs q + d) = some v) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r (a.gprs r + v)) a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨_, a.xmm, _, (X64.flagsAdd .q (a.gprs r) v false).2, _, a.junk, a.fs⟩) ?_⟩
  rw [← BitVec.add_zero (a.gprs q)] at h
  have h1 := read_ok h
  show (a.readMem .q (a.gprs q + 0#64 + d) >>= fun b =>
    pure ({ (a.writeReg r .q (X64.flagsAdd .q (a.gprs r) b false).1) with
      flags := (X64.flagsAdd .q (a.gprs r) b false).2 }.go (pc + BitVec.ofNat 64 n)) : X64.Exec X64.State) = _
  rw [h1, ← BitVec.add_zero (a.gprs r + v)]
  rfl

theorem do_zero {r : X64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.bin .xor .d (.reg r) (.reg r)), n)) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r 0#64) a.mem := by
  let y := X64.trunc .d (a.gprs r)
  refine ⟨_, Did.of hc hpc hd (b := ⟨_, a.xmm, _, X64.flagsLogic .d (y ^^^ y), _, a.junk, a.fs⟩) ?_⟩
  have h : X64.trunc .d (y ^^^ y) = 0#64 := by rw [BitVec.xor_self]; rfl
  rw [← h]
  rfl

theorem do_imm {r : X64.Reg} {v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.mov .d (.reg r) (.imm v)), n)) (h : X64.trunc .d (X64.trunc .d v) = v) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r v) a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨_, a.xmm, _, a.flags, _, a.junk, a.fs⟩) ?_⟩
  conv => rhs; rw [← h]
  rfl

theorem do_call {rel : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.flow (.call rel), n)) (h : X64.mapped a.mem (sp a - 8#64) 8 = true) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n + rel) (upd a.gprs X64.Reg.rsp (sp a - 8#64))
      (X64.storeRaw a.mem .q (sp a - 8#64) (pc + BitVec.ofNat 64 n)) := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨_, a.xmm, _, a.flags, _, a.junk, a.fs⟩) ?_⟩
  show (a.writeMem .q (sp a - 8#64) (pc + BitVec.ofNat 64 n) >>= fun s =>
    pure ((s.setReg X64.Reg.rsp (sp a - 8#64)).go ((pc + BitVec.ofNat 64 n) + rel)) : X64.Exec X64.State) = _
  rw [write_ok h]
  rfl

theorem no_call {rel : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.flow (.call rel), n)) (h : X64.mapped a.mem (sp a - 8#64) 8 = false) :
    X64.step a = .fault (.unmapped (sp a - 8#64)) a := by
  refine fault_at hc hpc hd ?_
  show (a.writeMem .q (sp a - 8#64) (pc + BitVec.ofNat 64 n) >>= fun s =>
    pure ((s.setReg X64.Reg.rsp (sp a - 8#64)).go ((pc + BitVec.ofNat 64 n) + rel)) : X64.Exec X64.State) = _
  rw [write_bad h]
  rfl

theorem do_leave {v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.mem .leave, n)) (h : X64.load64 a.mem (a.gprs X64.Reg.rbp) = some v) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n)
      (upd (upd a.gprs X64.Reg.rsp (a.gprs X64.Reg.rbp + 8#64)) X64.Reg.rbp v) a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨_, a.xmm, _, a.flags, _, a.junk, a.fs⟩) ?_⟩
  show X64.execMem a (pc + BitVec.ofNat 64 n) .leave = _
  unfold X64.execMem
  dsimp only
  rw [read_ok h]
  rfl

theorem do_ret {v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.flow .ret, n)) (h : X64.load64 a.mem (sp a) = some v) :
    ∃ b, Did a b v (upd a.gprs X64.Reg.rsp (sp a + 8#64)) a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨_, a.xmm, _, a.flags, _, a.junk, a.fs⟩) ?_⟩
  show (a.readMem .q (sp a) >>= fun v => pure ((a.setReg X64.Reg.rsp (sp a + 8#64)).go v) : X64.Exec X64.State) = _
  rw [read_ok h]
  rfl

end Steps

theorem sub_toNat {s : BitVec 64} {k : Nat} (h : k ≤ s.toNat) : (s - BitVec.ofNat 64 k).toNat = s.toNat - k := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := s.isLt
  omega

theorem saved_not : ∀ r ∈ savable, r ≠ X64.Reg.rsp ∧ r ≠ X64.Reg.rbp := by decide

section Frames

variable {P : Prog X64.Reg} {M : Module} {f : FnId} {args : List Val} {m0 m : Mem} {a0 a : X64.State}

theorem fault_low (hP : P.Ok) {t : Nat} {g : X64.MemFn} (h : MemOk P t m g) {x : BitVec 64} (h1 : x.toNat < P.lo)
    (h2 : P.lo ≤ x.toNat + 4096) : X64.mapped g x 8 = false ∧ P.InGuard x := by
  have := hP.guard
  exact ⟨h.unmapped (by omega) h1, by omega, h1⟩

theorem Fault.of {x : BitVec 64} (h : X64.step a = .fault (.unmapped x) a) (hx : P.InGuard x) : Fault P a :=
  ⟨x, 0, h, by decide, by rw [BitVec.add_zero]; exact hx⟩

theorem InFrame.open {n k : Nat} (hP : P.Ok) (E : Enter P M f args m0 a0) (hr : P.lo + 8 ≤ (sp a0).toNat)
    (h1 : decodeAt P.code (P.body f).base = some (.mem (.push (.reg X64.Reg.rbp)), n))
    (h2 : decodeAt P.code ((P.body f).base + BitVec.ofNat 64 n) = some (.alu (.mov .q (.reg X64.Reg.rbp) (.reg X64.Reg.rsp)), k)) :
    ∃ b, Reach (contract P M) a0 b ∧ b.rip = (P.body f).base + BitVec.ofNat 64 n + BitVec.ofNat 64 k ∧
      InFrame P M f [] m0 a0 m0 b ∧ sp b = sp a0 - 8#64 ∧
      ∀ r, r ≠ X64.Reg.rsp → r ≠ X64.Reg.rbp → b.gprs r = a0.gprs r := by
  have hh := hP.hi
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have hhi := E.high
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := sub_toNat (k := 8) (by omega)
  obtain ⟨b1, D1⟩ := do_push E.mem.code E.pc h1 (X64Leaf.mapped_iff.mpr (E.mem.mapped (by omega) (by omega) hh))
  have hm1 : MemOk P (P.top f (sp a0).toNat) m0 b1.mem := by
    rw [D1.mem]; exact E.mem.store hP hhi (by omega) (by omega)
  obtain ⟨b2, D2⟩ := do_mov hm1.code D1.rip h2
  have hs : b2.gprs X64.Reg.rsp = sp a0 - 8#64 := by rw [D2.gprs, D1.gprs]; rfl
  have hbp : b2.gprs X64.Reg.rbp = sp a0 - 8#64 := by rw [D2.gprs, D1.gprs]; rfl
  have ho : ∀ r, r ≠ X64.Reg.rsp → r ≠ X64.Reg.rbp → b2.gprs r = a0.gprs r := by
    intro r hr1 hr2
    rw [D2.gprs, upd_other hr2, D1.gprs, upd_other hr1]
  have hm : b2.mem = X64.storeRaw a0.mem .q (sp a0 - 8#64) (a0.gprs X64.Reg.rbp) := by rw [D2.mem, D1.mem]
  refine ⟨b2, .more D1.step (.more D2.step (.here _)), D2.rip, ?_, hs, ho⟩
  refine ⟨hbp, ?_, ?_, (fun _ h => nomatch h), fun r hr _ => ?_, ?_, fun r hr => .inl hr, fun r hr _ => hr, ?_, ?_, D2.fs.trans D1.fs, rfl⟩
  · rw [hm]; exact load64_same _ _ _
  · rw [hm]; exact load64_other (.inr (by omega)) (by omega) (by omega)
  · exact ho r (saved_not r hr).1 (saved_not r hr).2
  · rw [D2.mem]; exact hm1
  · intro x b hb _
    rw [hm]; exact store_some _ _ _ _ ⟨b, hb⟩
  · intro x b hb h3 _ _
    rw [hm, store_other _ _ _ _ fun j hj e => h3 ⟨?_, ?_⟩]
    · exact hb
    · rw [e, off_add (by omega) hj]; omega
    · rw [e, off_add (by omega) hj]; omega

theorem InFrame.finish {pc : BitVec 64} {v : Option Val} {sv : List (X64.Reg × Nat)} (hP : P.Ok)
    (E : Enter P M f args m0 a0) (F : InFrame P M f sv m0 a0 m a) (hreg : ∀ r ∈ savable, a.gprs r = a0.gprs r)
    (hpc : a.rip = pc) (h1 : decodeAt P.code pc = some (.mem .leave, 1))
    (h2 : decodeAt P.code (pc + 1#64) = some (.flow .ret, 1))
    (hv : ∀ b : X64.State, (∀ r, r ≠ X64.Reg.rsp → r ≠ X64.Reg.rbp → b.gprs r = a.gprs r) → b.mem = a.mem →
      ∃ h, M.head? f = some h ∧ match h.ret, v with
        | none, none => True
        | some t, some v => match (P.abi f).out with
          | none => Held (fun r => some (b.gprs r)) M.tab.types t v (P.abi f).ret
          | some r => b.gprs X64.Reg.rax = a0.gprs r ∧ M.tab.types.ok t v ∧
              ImageAt b.mem (M.tab.types.store t v) (a0.gprs r)
        | _, _ => False) :
    ∃ b, Moves (contract P M) a [] b ∧ Leave P M f m0 a0 v m b := by
  have hh := hP.hi
  have hhi := E.high
  have hlo := E.low
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  obtain ⟨r, hr⟩ := load64_some (E.mem.mapped (a := sp a0) hlo (by omega) hh)
  obtain ⟨b1, D1⟩ := do_leave F.mem.code hpc h1 (by rw [F.rbp]; exact F.old)
  have hs1 : sp b1 = sp a0 := by
    show b1.gprs X64.Reg.rsp = _
    rw [D1.gprs, upd_other (by decide), upd_same, F.rbp, BitVec.sub_add_cancel]
  obtain ⟨b2, D2⟩ := do_ret (by rw [D1.mem]; exact F.mem.code) D1.rip h2 (v := r) (by rw [D1.mem, hs1, F.ret]; exact hr)
  have hm : b2.mem = a.mem := D2.mem.trans D1.mem
  have ho : ∀ q, q ≠ X64.Reg.rsp → q ≠ X64.Reg.rbp → b2.gprs q = a.gprs q := by
    intro q h3 h4
    rw [D2.gprs, upd_other h3, D1.gprs, upd_other h4, upd_other h3]
  refine ⟨b2, .inl ⟨b1, D1.step, .more D2.step (.here _)⟩, ?_⟩
  refine ⟨by rw [D2.rip]; exact hr, ?_, ?_, hm ▸ F.mem, F.live, F.slots, hm ▸ F.maps, hv b2 ho hm, ?_, D2.fs.trans (D1.fs.trans F.fs), F.thread⟩
  · show b2.gprs X64.Reg.rsp = _
    rw [D2.gprs, upd_same, hs1]
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [D2.gprs, upd_other (by decide), D1.gprs, upd_same]
    · rw [ho q (saved_not q hq).1 (saved_not q hq).2]
      exact hreg q hq
  · intro x b h3 h4 h5 h6
    rw [hm]; exact F.kept x b h3 h4 h5 h6

end Frames

end Leaf.X
