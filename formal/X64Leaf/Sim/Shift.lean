import X64Leaf.Sim.Accept
import X64Leaf.Sim.ShiftValue

set_option autoImplicit false

namespace X64Leaf.Sim

open X64 (MemFn Exec)
open A64Leaf (SymExpr SymCond SymEnv SymWrite SymRead SymBin evalSymExpr evalSymCond evalSymBin evalSymUn
  evalSymCmp simpConst CanonIntsOk zextBv sextBv evalMulOv)

namespace ShiftSim

theorem sext_trunc (wd : X64.Width) (v : BitVec 64) : X64.sext wd (X64.trunc wd v) = X64.sext wd v := by
  cases wd <;> simp [X64.trunc, X64.sext]

theorem merge_congr (wd : X64.Width) (old v v' : BitVec 64) (h : X64.trunc wd v = X64.trunc wd v') :
    X64.merge wd old v = X64.merge wd old v' := by
  cases wd <;> simp only [X64.merge, h]
  exact h

theorem writesOk_suffix {X : Ctx} {ρ : SymEnv} {ws ws' : List SymWrite} (h : ws <:+ ws')
    (hok : WritesOk X ρ ws') : WritesOk X ρ ws := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => exact hok
  | cons w t ih => exact ih hok.1

theorem logOk_of {X : Ctx} {ρ : SymEnv} {ss ss' : SymState} (hw : ss.writes <:+ ss'.writes)
    (hr : ss.reads <:+ ss'.reads) (h : LogOk X ρ ss') : LogOk X ρ ss :=
  ⟨writesOk_suffix hw h.writes, fun r hm => h.reads r (hr.subset hm)⟩

theorem machRel_reads {ρ : SymEnv} {base : MemFn} {ss ss1 : SymState} {a : X64.State}
    (h : ReadsMore ss ss1) (hm : MachRel ρ base ss a) : MachRel ρ base ss1 a := by
  obtain ⟨rs, rfl⟩ := h.same
  exact ⟨hm.pc, hm.regs, hm.xmm, hm.flags, hm.mem, hm.memId, hm.junk, hm.fs⟩

theorem symNext_reads {ss ss1 s2 : SymState} (f : SymFlags) (next : BitVec 64) (h : ReadsMore ss ss1)
    (hp : s2.path = ss1.path) (hs : s2.steps = ss1.steps) (hc : s2.ci = ss1.ci)
    (hw : ss1.writes <:+ s2.writes) (hr : ss1.reads <:+ s2.reads) :
    SymNext ss ({ s2 with flags := f }.go next) next := by
  obtain ⟨rs, rfl⟩ := h.same
  exact ⟨rfl, hp, congrArg (· + 1) hs, hc, hw, List.IsSuffix.trans ⟨rs, rfl⟩ hr⟩

theorem reads_trans {a b c : SymState} (h : ReadsMore a b) (h' : ReadsMore b c) : ReadsMore a c := by
  obtain ⟨r, rfl⟩ := h.same
  obtain ⟨r', rfl⟩ := h'.same
  exact ⟨⟨r' ++ r, by simp [List.append_assoc]⟩⟩

theorem reads_writes {a b : SymState} (h : ReadsMore a b) : b.writes = a.writes := by
  obtain ⟨r, rfl⟩ := h.same; rfl

theorem reads_reads {a b : SymState} (h : ReadsMore a b) : a.reads <:+ b.reads := by
  obtain ⟨r, rfl⟩ := h.same; exact ⟨r, rfl⟩

theorem machRel_go {ρ : SymEnv} {base : MemFn} {ss : SymState} {a : X64.State} {f : SymFlags}
    {g : X64.Flags} (next : BitVec 64) (hm : MachRel ρ base ss a) (hf : FlagsRel ρ f g) :
    MachRel ρ base ({ ss with flags := f }.go next) ({ a with flags := g }.go next) :=
  ⟨rfl, hm.regs, hm.xmm, hf, hm.mem, hm.memId, hm.junk, hm.fs⟩

theorem machRel_writeReg {ρ : SymEnv} {base : MemFn} {ss : SymState} {a : X64.State} (r : X64.Reg)
    (wd : X64.Width) (e : SymExpr) (v : BitVec 64) (hm : MachRel ρ base ss a)
    (hv : X64.trunc wd (evalSymExpr ρ e) = X64.trunc wd v) :
    MachRel ρ base (ss.writeReg r wd e) (a.writeReg r wd v) := by
  refine ⟨hm.pc, ?_, hm.xmm, hm.flags, hm.mem, hm.memId, hm.junk, hm.fs⟩
  intro i
  change (if i = r then X64.merge wd (a.gprs r) v else a.gprs i) =
    evalSymExpr ρ (if i = r then simpConst (mergeE wd (ss.regs r) e) else ss.regs i)
  by_cases h : i = r
  · rw [ite_eq_left h, ite_eq_left h, A64Leaf.eval_simpConst, eval_mergeE, ← hm.regs r]
    exact (merge_congr wd _ _ _ hv).symm
  · rw [ite_eq_right h, ite_eq_right h]; exact hm.regs i

theorem machRel_pair {ρ : SymEnv} {base : MemFn} {ss : SymState} {a : X64.State} (wd : X64.Width)
    (hw : SymShift.wide wd = true) (hiE loE : SymExpr) (hi lo : BitVec 64) (hm : MachRel ρ base ss a)
    (h1 : X64.trunc wd (evalSymExpr ρ hiE) = X64.trunc wd hi)
    (h2 : X64.trunc wd (evalSymExpr ρ loE) = X64.trunc wd lo) :
    MachRel ρ base (SymShift.writePair ss wd hiE loE) (X64.Shift.writeWide a wd hi lo) := by
  have h := machRel_writeReg X64.Reg.rdx wd hiE hi (machRel_writeReg X64.Reg.rax wd loE lo hm h2) h1
  cases wd <;> first | exact h | cases hw

theorem flagRel_none (ρ : SymEnv) (m : Option Bool) : FlagRel ρ none m := fun _ h => nomatch h

theorem flagRel_some {ρ : SymEnv} {c : SymCond} {b : Bool} (h : b = evalSymCond ρ c) :
    FlagRel ρ (some c) (some b) := fun _ hc => by cases hc; exact congrArg some h

theorem flagsRel_unknown (ρ : SymEnv) (g : X64.Flags) : FlagsRel ρ SymFlags.unknown g :=
  ⟨flagRel_none ρ _, flagRel_none ρ _, flagRel_none ρ _, flagRel_none ρ _, flagRel_none ρ _, flagRel_none ρ _⟩

theorem flagsRel_mul {ρ : SymEnv} (signed : Bool) (wd : X64.Width) (a b : SymExpr) {o : Bool}
    (h : o = evalMulOv signed wd.bits (evalSymExpr ρ a) (evalSymExpr ρ b)) :
    FlagsRel ρ (SymShift.mulFlags signed wd a b) (X64.Shift.mulFlags o) :=
  ⟨flagRel_some h, flagRel_none ρ _, flagRel_none ρ _, flagRel_none ρ _, flagRel_none ρ _, flagRel_some h⟩

theorem flagsRel_res {ρ : SymEnv} (wd : X64.Width) (r : SymExpr) (v : BitVec 64) (cf ofl : Option Bool)
    (h : X64.trunc wd (evalSymExpr ρ r) = X64.trunc wd v) :
    FlagsRel ρ (SymShift.resFlags wd r) (X64.Shift.resFlags wd v cf ofl) := by
  have hz : evalSymExpr ρ (simpConst (zextE wd r)) = X64.trunc wd v := by
    rw [A64Leaf.eval_simpConst, eval_zextE, h]
  refine ⟨flagRel_none ρ _, flagRel_none ρ _, flagRel_none ρ _, flagRel_some ?_, flagRel_some ?_, flagRel_none ρ _⟩
  · change (X64.trunc wd v == 0#64) = (evalSymExpr ρ (simpConst (zextE wd r)) == 0#64)
    rw [hz]
  · change v.getLsbD (wd.bits - 1) = (evalSymExpr ρ (simpConst (zextE wd r))).getLsbD (wd.bits - 1)
    rw [hz]
    cases wd <;> simp [X64.trunc, X64.Width.bits]

theorem count_ok {ρ : SymEnv} {ss : SymState} {a : X64.State} (wd : X64.Width) (n : X64.Count)
    (hr : ∀ r, a.gprs r = evalSymExpr ρ (ss.regs r)) :
    (evalSymExpr ρ (SymShift.countE ss wd n)).toNat % X64.Shift.countMod wd = X64.Shift.countOf a wd n := by
  cases n with
  | imm k =>
    change (BitVec.ofNat 64 (X64.Shift.masked wd k)).toNat % _ = X64.Shift.masked wd k
    rw [BitVec.toNat_ofNat]
    unfold X64.Shift.masked
    cases wd <;> simp only [X64.Shift.countMod] <;> omega
  | cl =>
    change (evalSymExpr ρ (ss.regs X64.Reg.rcx)).toNat % _ = X64.Shift.masked wd ((a.gprs X64.Reg.rcx).setWidth 8)
    rw [hr]
    unfold X64.Shift.masked
    rw [BitVec.toNat_setWidth]
    cases wd <;> simp only [X64.Shift.countMod] <;> omega

theorem shiftFlags_ok {ρ : SymEnv} {ss : SymState} {a : X64.State} {op : X64.ShiftOp} {bop : SymBin}
    (hop : SymShift.plainOp op = some bop) (wd : X64.Width) (n : X64.Count) (r : SymExpr) (v : BitVec 64)
    (hf : FlagsRel ρ ss.flags a.flags)
    (h : X64.trunc wd (evalSymExpr ρ r) = X64.trunc wd (X64.Shift.res op wd v (X64.Shift.countOf a wd n))) :
    FlagsRel ρ (SymShift.shiftFlags ss wd n r) (X64.Shift.flags op wd v (X64.Shift.countOf a wd n) a.flags) := by
  cases n with
  | cl => exact flagsRel_unknown ρ _
  | imm k =>
    unfold SymShift.shiftFlags X64.Shift.flags
    change FlagsRel ρ (if X64.Shift.masked wd k = 0 then _ else _) (if X64.Shift.masked wd k = 0 then _ else _)
    by_cases h0 : X64.Shift.masked wd k = 0
    · rw [ite_eq_left h0, ite_eq_left h0]; exact hf
    · rw [ite_eq_right h0, ite_eq_right h0]
      cases op <;> cases hop <;> exact flagsRel_res wd r _ _ _ h

theorem plain_sym (hO : OpdSym) {fr : Frame} {ss ss' : SymState} {next : BitVec 64} {op : X64.ShiftOp}
    {bop : SymBin} {wd : X64.Width} {dst : X64.Opd} {n : X64.Count}
    (h : SymShift.plain fr ss next op bop wd dst n = .ok ss') : SymNext ss ss' next := by
  unfold SymShift.plain at h
  split at h
  · cases h
  · rename_i e s1 hrd
    unfold SymShift.writeBack at h
    dsimp only at h
    split at h
    · cases h
    · rename_i s2 hwr
      cases h
      have hw := hO.2 _ _ _ _ _ _ _ hwr
      exact symNext_reads _ next (hO.1 _ _ _ _ _ _ _ _ hrd) hw.path hw.steps hw.ci hw.writes
        (hw.reads ▸ List.suffix_refl _)

theorem mulA_sym (hO : OpdSym) {fr : Frame} {ss ss' : SymState} {next : BitVec 64} {signed : Bool}
    {wd : X64.Width} {src : X64.Opd}
    (h : SymShift.mulA fr ss next signed wd src = .ok ss') : SymNext ss ss' next := by
  unfold SymShift.mulA at h
  split at h
  · split at h
    · cases h
    · rename_i b s1 hrd
      cases h
      exact symNext_reads _ next (hO.1 _ _ _ _ _ _ _ _ hrd) rfl rfl rfl (List.suffix_refl _) (List.suffix_refl _)
  · cases h

theorem imul_sym (hO : OpdSym) {fr : Frame} {ss ss' : SymState} {next : BitVec 64}
    {wd : X64.Width} {dst : X64.Reg} {x y : X64.Opd}
    (h : SymShift.imul fr ss next wd dst x y = .ok ss') : SymNext ss ss' next := by
  unfold SymShift.imul at h
  split at h
  · split at h
    · cases h
    · rename_i a s1 h1
      split at h
      · cases h
      · rename_i b s2 h2
        cases h
        exact symNext_reads _ next (reads_trans (hO.1 _ _ _ _ _ _ _ _ h1) (hO.1 _ _ _ _ _ _ _ _ h2)) rfl rfl rfl
          (List.suffix_refl _) (List.suffix_refl _)
  · cases h

theorem signA_sym {ss ss' : SymState} {next : BitVec 64} {wd : X64.Width}
    (h : SymShift.signA ss next wd = .ok ss') : SymNext ss ss' next := by
  unfold SymShift.signA at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, List.suffix_refl _, List.suffix_refl _⟩
  · cases h

theorem rotate_sym (hO : OpdSym) {fr : Frame} {ss ss' : SymState} {next : BitVec 64} {left : Bool}
    {wd : X64.Width} {dst : X64.Opd} {n : X64.Count}
    (h : SymShift.rotate fr ss next left wd dst n = .ok ss') : SymNext ss ss' next := by
  unfold SymShift.rotate at h
  split at h
  · split at h
    · cases h
    · rename_i e s1 hrd
      unfold SymShift.writeBack at h
      split at h
      · cases h
      · rename_i s2 hwr
        cases h
        have hw := hO.2 _ _ _ _ _ _ _ hwr
        exact symNext_reads _ next (hO.1 _ _ _ _ _ _ _ _ hrd) hw.path hw.steps hw.ci hw.writes
          (hw.reads ▸ List.suffix_refl _)
  · cases h

theorem ofRead_elim {fr : Frame} {ss ss' : SymState} {next : BitVec 64} {wd : X64.Width} {src : X64.Opd}
    {k : SymExpr → SymState → Except Refusal SymState} (h : SymShift.ofRead fr ss next wd src k = .ok ss') :
    SymShift.wide wd = true ∧ ∃ e s1, symReadOpd fr ss next wd false src = .ok (e, s1) ∧ k e s1 = .ok ss' := by
  unfold SymShift.ofRead at h
  split at h
  · rename_i hw
    split at h
    · cases h
    · rename_i e s1 hrd
      exact ⟨hw, e, s1, hrd, h⟩
  · cases h

theorem scanOut_form {s1 ss' : SymState} {next : BitVec 64} {wd : X64.Width} {dst : X64.Reg} {e v : SymExpr}
    (h : SymShift.scanOut s1 next wd dst e v = .ok ss') : s1.draws < junkMax ∧
      ss' = { s1.setReg dst (simpConst (.ite (tidy s1.ci (.cmp .eq .x e (.const 0#64))) (.var (junkVar s1.draws)) (zextE wd v))) with
        flags := { SymFlags.unknown with zf := some (tidy s1.ci (.cmp .eq .x e (.const 0#64))) }, draws := s1.draws + 1 }.go next := by
  unfold SymShift.scanOut at h
  split at h
  · rename_i hd
    cases h
    exact ⟨hd, rfl⟩
  · cases h

theorem bits_sym (hO : OpdSym) {fr : Frame} {ss s1 s2 : SymState} {next : BitVec 64} {wd : X64.Width}
    {src : X64.Opd} {e : SymExpr} (f : SymFlags) (hrd : symReadOpd fr ss next wd false src = .ok (e, s1))
    (h : s2 = { s1 with regs := s2.regs, flags := s2.flags, draws := s2.draws }) : SymNext ss ({ s2 with flags := f }.go next) next := by
  rw [h]
  exact symNext_reads _ next (hO.1 _ _ _ _ _ _ _ _ hrd) rfl rfl rfl (List.suffix_refl _) (List.suffix_refl _)

theorem divE_form {ss s1 ss' : SymState} {next : BitVec 64} {signed : Bool} {wd : X64.Width} {b : SymExpr}
    (h : SymShift.divE ss s1 next signed wd b = .ok ss') :
    ss'.writes = s1.writes ∧ ss'.reads = s1.reads ∧
      ∃ hi lo, ss' = { SymShift.writePair s1 wd hi lo with flags := SymFlags.unknown }.go next := by
  unfold SymShift.divE at h
  dsimp only at h
  repeat (split at h; · cases h)
  cases h; exact ⟨rfl, rfl, _, _, rfl⟩

theorem divA_sym (hO : OpdSym) {fr : Frame} {ss ss' : SymState} {next : BitVec 64} {signed : Bool}
    {wd : X64.Width} {src : X64.Opd} (h : SymShift.divA fr ss next signed wd src = .ok ss') :
    SymNext ss ss' next := by
  unfold SymShift.divA at h
  split at h
  · obtain ⟨_, _, _, _, rfl⟩ := divE_form h
    exact ⟨rfl, rfl, rfl, rfl, List.suffix_refl _, List.suffix_refl _⟩
  · obtain ⟨_, e, s1, hrd, h⟩ := ofRead_elim h
    obtain ⟨_, _, _, _, rfl⟩ := divE_form h
    exact bits_sym hO _ hrd rfl

theorem pair_sym (hO : OpdSym) {fr : Frame} {ss ss' : SymState} {next : BitVec 64} {left : Bool}
    {wd : X64.Width} {dst : X64.Opd} {src : X64.Reg} {n : X64.Count}
    (h : SymShift.pair fr ss next left wd dst src n = .ok ss') : SymNext ss ss' next := by
  unfold SymShift.pair at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · rename_i e s1 hrd
        dsimp only at h
        unfold SymShift.writeBack at h
        split at h
        · cases h
        · rename_i s2 hwr
          cases h
          have hw := hO.2 _ _ _ _ _ _ _ hwr
          exact symNext_reads _ next (hO.1 _ _ _ _ _ _ _ _ hrd) hw.path hw.steps hw.ci hw.writes
            (hw.reads ▸ List.suffix_refl _)
    · cases h

theorem shift_sym (hO : OpdSym) : FamilySym symShift := by
  intro fr ss ss' next i h
  unfold symShift at h
  split at h
  · split at h
    · exact plain_sym hO h
    · exact rotate_sym hO h
  · exact mulA_sym hO h
  · exact imul_sym hO h
  · exact signA_sym h
  · exact divA_sym hO h
  · split at h
    · obtain ⟨_, e, s1, hrd, h⟩ := ofRead_elim h
      cases h; exact bits_sym hO _ hrd rfl
    · cases h
  · obtain ⟨_, e, s1, hrd, h⟩ := ofRead_elim h
    cases h; exact bits_sym hO _ hrd rfl
  · obtain ⟨_, e, s1, hrd, h⟩ := ofRead_elim h
    cases h; exact bits_sym hO _ hrd rfl
  · obtain ⟨_, e, s1, hrd, h⟩ := ofRead_elim h
    cases h; exact bits_sym hO _ hrd rfl
  · obtain ⟨_, e, s1, hrd, h⟩ := ofRead_elim h
    obtain ⟨_, rfl⟩ := scanOut_form h
    exact bits_sym hO (s2 := { s1.setReg _ _ with draws := s1.draws + 1 }) _ hrd rfl
  · obtain ⟨_, e, s1, hrd, h⟩ := ofRead_elim h
    cases h; exact bits_sym hO _ hrd rfl
  · obtain ⟨_, e, s1, hrd, h⟩ := ofRead_elim h
    obtain ⟨_, rfl⟩ := scanOut_form h
    exact bits_sym hO (s2 := { s1.setReg _ _ with draws := s1.draws + 1 }) _ hrd rfl
  · obtain ⟨_, e, s1, hrd, h⟩ := ofRead_elim h
    cases h; exact bits_sym hO _ hrd rfl
  · obtain ⟨_, e, s1, hrd, h⟩ := ofRead_elim h
    cases h; exact bits_sym hO _ hrd rfl
  · exact pair_sym hO h
  · exact pair_sym hO h
  · unfold SymShift.bswap at h
    split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, List.suffix_refl _, List.suffix_refl _⟩
    · cases h; exact ⟨rfl, rfl, rfl, rfl, List.suffix_refl _, List.suffix_refl _⟩
    · cases h
  · cases h

theorem plain_real (hO : OpdSym) (hR : OpdRead) (hW : OpdWrite) {X : Ctx} {ρ : SymEnv} {base : MemFn}
    {ss ss' : SymState} {a : X64.State} {next : BitVec 64} {op : X64.ShiftOp} {bop : SymBin}
    {wd : X64.Width} {dst : X64.Opd} {n : X64.Count} (hop : SymShift.plainOp op = some bop)
    (henv : BlockEnv X ρ base) (h : SymShift.plain X.fr ss next op bop wd dst n = .ok ss')
    (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.sh op wd dst n) = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold SymShift.plain at h
  split at h
  · cases h
  · rename_i e s1 hrd
    unfold SymShift.writeBack at h
    dsimp only at h
    split at h
    · cases h
    · rename_i s2 hwr
      cases h
      have hr1 := hO.1 _ _ _ _ _ _ _ _ hrd
      have hw := hO.2 _ _ _ _ _ _ _ hwr
      have hlog2 : LogOk X ρ s2 := ⟨hlog.writes, hlog.reads⟩
      have hlog1 : LogOk X ρ s1 := logOk_of hw.writes (hw.reads ▸ List.suffix_refl _) hlog2
      obtain ⟨v, hv, he⟩ := hR X ρ base ss s1 a next wd _ dst e henv hrd hlog1 hm
      have hval : X64.trunc wd (evalSymExpr ρ (simpConst (.bin bop (SymShift.armW wd) e (SymShift.countE ss wd n)))) =
          X64.trunc wd (X64.Shift.res op wd v (X64.Shift.countOf a wd n)) := by
        rw [A64Leaf.eval_simpConst, ← count_ok wd n hm.regs]
        change X64.trunc wd (evalSymBin bop _ (evalSymExpr ρ e) _) = _
        rw [he]
        exact shift_value wd v _ hop
      obtain ⟨a2, hw2, hm2, _, hfl⟩ := hW X ρ base s1 s2 a next wd dst _
        (X64.Shift.res op wd v (X64.Shift.countOf a wd n)) henv hwr hlog2 (machRel_reads hr1 hm) hval
      refine ⟨{ a2 with flags := X64.Shift.flags op wd v (X64.Shift.countOf a wd n) a2.flags }.go next, ?_,
        machRel_go next hm2 ?_⟩
      · simp only [X64.execShift, hv, hw2, bind, Except.bind, pure, Except.pure]
      · rw [hfl]
        exact shiftFlags_ok hop wd n _ v hm.flags hval

theorem mulU_trunc (wd : X64.Width) (a b : BitVec 64) :
    X64.Shift.mulU wd a (X64.trunc wd b) = X64.Shift.mulU wd a b := by
  unfold X64.Shift.mulU; rw [trunc_trunc]

theorem mulS_trunc (wd : X64.Width) (a b : BitVec 64) :
    X64.Shift.mulS wd (X64.trunc wd a) (X64.trunc wd b) = X64.Shift.mulS wd a b := by
  unfold X64.Shift.mulS; rw [sext_trunc, sext_trunc]

theorem mulS_trunc_right (wd : X64.Width) (a b : BitVec 64) :
    X64.Shift.mulS wd a (X64.trunc wd b) = X64.Shift.mulS wd a b := by
  unfold X64.Shift.mulS; rw [sext_trunc]

theorem mulA_real (hO : OpdSym) (hR : OpdRead) {X : Ctx} {ρ : SymEnv} {base : MemFn}
    {ss ss' : SymState} {a : X64.State} {next : BitVec 64} {signed : Bool} {wd : X64.Width} {src : X64.Opd}
    (henv : BlockEnv X ρ base) (h : SymShift.mulA X.fr ss next signed wd src = .ok ss')
    (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.mulA signed wd src) = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold SymShift.mulA at h
  split at h
  · rename_i hwide
    split at h
    · cases h
    · rename_i b s1 hrd
      cases h
      have hr1 := hO.1 _ _ _ _ _ _ _ _ hrd
      have hlog1 : LogOk X ρ s1 := ⟨hlog.writes, hlog.reads⟩
      obtain ⟨v, hv, he⟩ := hR X ρ base ss s1 a next wd _ src b henv hrd hlog1 hm
      have he' : evalSymExpr ρ b = X64.trunc wd v := he
      refine ⟨_, by simp only [X64.execShift, hv, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
      refine machRel_go next (machRel_pair wd hwide _ _ _ _ (machRel_reads hr1 hm) ?_ ?_) (flagsRel_mul signed wd _ _ ?_)
      all_goals
        cases signed
        · first
          | (rw [mul_high_u wd hwide, he', mulU_trunc, ← hm.regs]; rfl)
          | (change X64.trunc wd (evalSymBin .mul _ (evalSymExpr ρ _) (evalSymExpr ρ _)) = _
             rw [mul_low_u wd hwide, he', mulU_trunc, ← hm.regs]; rfl)
          | (rw [← over_u wd hwide, he', mulU_trunc, ← hm.regs]; rfl)
        · first
          | (rw [mul_high_s wd hwide, he', mulS_trunc_right, ← hm.regs]; rfl)
          | (change X64.trunc wd (evalSymBin .mul _ (evalSymExpr ρ _) (evalSymExpr ρ _)) = _
             rw [mul_low_s wd hwide, he', mulS_trunc_right, ← hm.regs]; rfl)
          | (rw [← over_s wd hwide, he', mulS_trunc_right, ← hm.regs]; rfl)
  · cases h

theorem imul_real (hO : OpdSym) (hR : OpdRead) {X : Ctx} {ρ : SymEnv} {base : MemFn}
    {ss ss' : SymState} {a : X64.State} {next : BitVec 64} {wd : X64.Width} {dst : X64.Reg} {x y : X64.Opd}
    (henv : BlockEnv X ρ base) (h : SymShift.imul X.fr ss next wd dst x y = .ok ss')
    (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.imul wd dst x y) = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold SymShift.imul at h
  split at h
  · rename_i hwide
    split at h
    · cases h
    · rename_i ea s1 h1
      split at h
      · cases h
      · rename_i eb s2 h2
        cases h
        have hr1 := hO.1 _ _ _ _ _ _ _ _ h1
        have hr2 := hO.1 _ _ _ _ _ _ _ _ h2
        have hlog2 : LogOk X ρ s2 := ⟨hlog.writes, hlog.reads⟩
        have hlog1 : LogOk X ρ s1 := logOk_of (reads_writes hr2 ▸ List.suffix_refl _) (reads_reads hr2) hlog2
        have hm1 := machRel_reads hr1 hm
        obtain ⟨u, hu, heu⟩ := hR X ρ base ss s1 a next wd _ x ea henv h1 hlog1 hm
        obtain ⟨v, hv, hev⟩ := hR X ρ base s1 s2 a next wd _ y eb henv h2 hlog2 hm1
        have heu' : evalSymExpr ρ ea = X64.trunc wd u := heu
        have hev' : evalSymExpr ρ eb = X64.trunc wd v := hev
        have hb : wd ≠ .b := fun hb => by subst hb; cases hwide
        refine ⟨_, by simp only [X64.execShift, hb, ite_false, hu, hv, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
        refine machRel_go next (machRel_writeReg dst wd _ _ (machRel_reads hr2 hm1) ?_) (flagsRel_mul true wd _ _ ?_)
        · change X64.trunc wd (evalSymBin .mul _ (evalSymExpr ρ _) (evalSymExpr ρ _)) = _
          rw [mul_low_s wd hwide, heu', hev', mulS_trunc]
        · rw [← over_s wd hwide, heu', hev', mulS_trunc]
  · cases h

theorem signA_real {ρ : SymEnv} {base : MemFn} {ss ss' : SymState} {a : X64.State} {next : BitVec 64}
    {wd : X64.Width} (h : SymShift.signA ss next wd = .ok ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.signA wd) = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold SymShift.signA at h
  split at h
  · rename_i hwide
    cases h
    have hb : wd ≠ .b := fun hb => by subst hb; cases hwide
    refine ⟨_, by simp only [X64.execShift, hb, ite_false]; rfl, ?_⟩
    refine machRel_go next (machRel_writeReg X64.Reg.rdx wd _ _ hm ?_) hm.flags
    change X64.trunc wd (evalSymBin .asr _ (evalSymExpr ρ _) _) = _
    rw [← hm.regs]
    exact sign_value wd hwide _
  · cases h

theorem low_zero {v : BitVec 64} (h : X64.trunc .d v = 0#64) : v.setWidth 32 = 0#32 := by
  have := congrArg (BitVec.setWidth 32) h
  simpa [X64.trunc] using this

theorem divisorOk_sound {ρ : SymEnv} {ss : SymState} {wd : X64.Width} {b : SymExpr}
    (hp : evalSymCond ρ ss.path = true) (hci : CanonIntsOk ρ ss.ci) (h : SymShift.divisorOk ss wd b = true) :
    X64.trunc wd (evalSymExpr ρ b) ≠ 0#64 := by
  cases wd with
  | b => cases h
  | w => cases h
  | q => exact differs_sound hp .x b 0#64 h
  | d =>
    intro hz
    have hl := low_zero hz
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact differs_sound hp .w b 0#64 h (by rw [hl]; rfl)
    · obtain ⟨hc, hd⟩ := Bool.and_eq_true _ _ ▸ h
      have hd' := differs_sound hp .x b 0#64 hd
      rcases Bool.or_eq_true _ _ ▸ hc with hc | hc
      · have he := canon_sound hci false b hc
        exact hd' (he ▸ hz)
      · have he := canon_sound hci true b hc
        refine hd' (he ▸ ?_)
        change (BitVec.setWidth 32 (evalSymExpr ρ b)).signExtend 64 = 0#64
        rw [hl]; decide

theorem underZext_low (ρ : SymEnv) (e : SymExpr) :
    (evalSymExpr ρ (SymShift.underZext e)).setWidth 32 = (evalSymExpr ρ e).setWidth 32 := by
  unfold SymShift.underZext
  split
  · simp only [evalSymExpr, A64Leaf.evalSymUn, A64.State.maskWidth, A64Leaf.zextBv]
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.reduceLeDiff, ge_iff_le, ite_false, BitVec.toNat_setWidth]
    omega
  · rfl

theorem differsLow_sound {ρ : SymEnv} {ss : SymState} {e : SymExpr} {v : BitVec 64}
    (hp : evalSymCond ρ ss.path = true) (hci : CanonIntsOk ρ ss.ci) (hv : X64.sext .d v = v)
    (h : SymShift.differsLow ss e v = true) : (evalSymExpr ρ e).setWidth 32 ≠ v.setWidth 32 := by
  intro hz
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact differs_sound hp .w e v h hz
  · obtain ⟨hc, hd⟩ := Bool.and_eq_true _ _ ▸ h
    have he := canon_sound hci true (SymShift.underZext e) hc
    refine differs_sound hp .x (SymShift.underZext e) v hd ?_
    rw [← he, ← hv]
    change (BitVec.setWidth 32 (evalSymExpr ρ (SymShift.underZext e))).signExtend 64 = (BitVec.setWidth 32 v).signExtend 64
    rw [underZext_low, hz]

theorem highU_sound {ρ : SymEnv} {ss : SymState} {wd : X64.Width} (h : SymShift.highOk ss false wd = true) :
    X64.trunc wd (evalSymExpr ρ (ss.regs X64.Reg.rdx)) = 0#64 := by
  have h1 := congrArg (evalSymExpr ρ) (beq_iff_eq.mp h)
  rw [A64Leaf.eval_simpConst, eval_zextE] at h1
  exact h1

theorem highS_sound {ρ : SymEnv} {ss : SymState} {wd : X64.Width} (h : SymShift.highOk ss true wd = true) :
    evalSymExpr ρ (ss.regs X64.Reg.rdx) = X64.trunc wd (evalSymBin .asr (SymShift.armW wd)
      (evalSymExpr ρ (ss.regs X64.Reg.rax)) (BitVec.ofNat 64 (wd.bits - 1))) := by
  have h1 := congrArg (evalSymExpr ρ) (beq_iff_eq.mp h)
  rw [A64Leaf.eval_simpConst, eval_zextE] at h1
  exact h1

theorem wideU {a : X64.State} (wd : X64.Width) (hw : SymShift.wide wd = true)
    (h : X64.trunc wd (a.gprs X64.Reg.rdx) = 0#64) :
    X64.Shift.readWide a wd = (X64.trunc wd (a.gprs X64.Reg.rax)).toNat := by
  cases wd <;> first | cases hw | skip
  all_goals
    change (X64.trunc _ (a.gprs X64.Reg.rdx)).toNat * _ + (X64.trunc _ (a.gprs X64.Reg.rax)).toNat = _
    rw [h]
    simp

theorem wideS_d {a : X64.State} (h : a.gprs X64.Reg.rdx =
      X64.trunc .d (evalSymBin .asr .w (a.gprs X64.Reg.rax) (BitVec.ofNat 64 31))) :
    (BitVec.ofNat 64 (X64.Shift.readWide a .d)).toInt = ((a.gprs X64.Reg.rax).setWidth 32).toInt := by
  have h1 : (X64.trunc .d (a.gprs X64.Reg.rdx)).toNat =
      (if ((a.gprs X64.Reg.rax).setWidth 32).getLsbD 31 then BitVec.allOnes 32 else 0#32 : BitVec 32).toNat := by
    rw [h, trunc_trunc, sign_eval_d]
    have hb : ((a.gprs X64.Reg.rax).setWidth 32).getLsbD 31 = (a.gprs X64.Reg.rax).getLsbD 31 := by
      simp
    rw [hb]
    cases (a.gprs X64.Reg.rax).getLsbD 31 <;> decide
  have h2 : (X64.trunc .d (a.gprs X64.Reg.rax)).toNat = ((a.gprs X64.Reg.rax).setWidth 32).toNat := by
    simp only [X64.trunc, BitVec.toNat_setWidth]; omega
  change (BitVec.ofNat 64 ((X64.trunc .d (a.gprs X64.Reg.rdx)).toNat * 2 ^ 32 +
    (X64.trunc .d (a.gprs X64.Reg.rax)).toNat)).toInt = _
  rw [h1, h2]
  exact wide_d _

theorem wideS_q {a : X64.State} (h : a.gprs X64.Reg.rdx =
      evalSymBin .asr .x (a.gprs X64.Reg.rax) (BitVec.ofNat 64 63)) :
    (BitVec.ofNat 128 (X64.Shift.readWide a .q)).toInt = (a.gprs X64.Reg.rax).toInt := by
  change (BitVec.ofNat 128 ((a.gprs X64.Reg.rdx).toNat * 2 ^ 64 + (a.gprs X64.Reg.rax).toNat)).toInt = _
  rw [h, sign_eval_q]
  exact wide_q _

theorem highS_d {ρ : SymEnv} {ss : SymState} (h : SymShift.highOk ss true .d = true) :
    evalSymExpr ρ (ss.regs X64.Reg.rdx) = X64.trunc .d (evalSymBin .asr .w
      (evalSymExpr ρ (ss.regs X64.Reg.rax)) (BitVec.ofNat 64 31)) := by
  have h1 := highS_sound (ρ := ρ) h
  simp only [SymShift.armW, X64.Width.bits, Nat.reduceSub] at h1
  exact h1

theorem highS_q {ρ : SymEnv} {ss : SymState} (h : SymShift.highOk ss true .q = true) :
    evalSymExpr ρ (ss.regs X64.Reg.rdx) = evalSymBin .asr .x
      (evalSymExpr ρ (ss.regs X64.Reg.rax)) (BitVec.ofNat 64 63) := by
  have h1 := highS_sound (ρ := ρ) h
  simp only [SymShift.armW, X64.Width.bits, Nat.reduceSub, X64.trunc] at h1
  exact h1

def DivOk (signed : Bool) (wd : X64.Width) (n : Nat) (a b : BitVec 64) : Prop :=
  ∃ q m, X64.Shift.div signed wd n (X64.trunc wd b) = some (q, m) ∧
    X64.trunc wd (evalSymBin (if signed then .sdiv else .udiv) (SymShift.armW wd) a b) = X64.trunc wd q ∧
    X64.trunc wd (evalSymBin (if signed then .smod else .umod) (SymShift.armW wd) a b) = X64.trunc wd m

theorem divOk_u {wd : X64.Width} (hw : SymShift.wide wd = true) (a b : BitVec 64)
    (hb : X64.trunc wd b ≠ 0#64) : DivOk false wd (X64.trunc wd a).toNat a b := by
  obtain ⟨q, m, h1, h2, h3⟩ := divU_ok wd hw a b hb
  refine ⟨q, m, ?_, ?_, ?_⟩
  · simp only [X64.Shift.div, Bool.false_eq_true, ite_false]; exact h1
  · simp only [Bool.false_eq_true, ite_false]; exact h2
  · simp only [Bool.false_eq_true, ite_false]; exact h3

theorem divOk_d {n : Nat} {a b : BitVec 64} (hn : (BitVec.ofNat 64 n).toInt = (a.setWidth 32).toInt)
    (hb : b.setWidth 32 ≠ 0#32) (hq : ¬ (a.setWidth 32 = 0x80000000#32 ∧ b.setWidth 32 = -1#32)) :
    DivOk true .d n a b := by
  obtain ⟨q, m, h1, h2, h3⟩ := divS_ok_d a b n hn hb hq
  refine ⟨q, m, ?_, ?_, ?_⟩
  · simp only [X64.Shift.div, ite_true]; exact h1
  · simp only [ite_true, SymShift.armW]; exact h2
  · simp only [ite_true, SymShift.armW]; exact h3

theorem divOk_q {n : Nat} {a b : BitVec 64} (hn : (BitVec.ofNat 128 n).toInt = a.toInt)
    (hb : b ≠ 0#64) (hq : ¬ (a = 0x8000000000000000#64 ∧ b = -1#64)) : DivOk true .q n a b := by
  obtain ⟨q, m, h1, h2, h3⟩ := divS_ok_q a b n hn hb hq
  refine ⟨q, m, ?_, ?_, ?_⟩
  · simp only [X64.Shift.div, ite_true, X64.trunc]; exact h1
  · simp only [ite_true, SymShift.armW, X64.trunc]; exact h2
  · simp only [ite_true, SymShift.armW, X64.trunc]; exact h3

theorem small_low {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} {e : SymExpr} (hci : CanonIntsOk ρ ci)
    (h : SymShift.isSmall ci e = true) : (evalSymExpr ρ e).setWidth 32 ≠ 0x80000000#32 := by
  intro hb
  have he := congrArg (evalSymExpr ρ) (beq_iff_eq.mp h)
  rw [A64Leaf.eval_simpCanon ρ ci hci, A64Leaf.eval_simpConst] at he
  have h3 : BitVec.ofInt 64 ((evalSymExpr ρ e).setWidth 16).toInt = evalSymExpr ρ e := he
  have h1 := BitVec.le_toInt ((evalSymExpr ρ e).setWidth 16)
  have h2 := BitVec.toInt_lt (x := (evalSymExpr ρ e).setWidth 16)
  rw [← h3] at hb
  generalize ((evalSymExpr ρ e).setWidth 16).toInt = z at h1 h2 hb
  have h4 := congrArg BitVec.toNat hb
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceSub, Int.reducePow,
    Int.cast_ofNat_Int, Nat.reduceMod] at h4 h1 h2
  omega

theorem fits_d {ρ : SymEnv} {ss : SymState} {x y : SymExpr} (hp : evalSymCond ρ ss.path = true)
    (hci : CanonIntsOk ρ ss.ci) (h : SymShift.quotientFits ss .d x y = true) :
    ¬ ((evalSymExpr ρ x).setWidth 32 = 0x80000000#32 ∧ (evalSymExpr ρ y).setWidth 32 = -1#32) := by
  rintro ⟨ha, hb⟩
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  rotate_left
  · exact small_low hci h (by rw [underZext_low, ha])
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · have h1 := differsLow_sound hp hci (by decide) h
    rw [hb] at h1
    exact h1 (by decide)
  · have h1 := differsLow_sound hp hci (by decide) h
    rw [ha] at h1
    exact h1 (by decide)

theorem fits_q {ρ : SymEnv} {ss : SymState} {x y : SymExpr} (hp : evalSymCond ρ ss.path = true)
    (h : SymShift.quotientFits ss .q x y = true) :
    ¬ (evalSymExpr ρ x = 0x8000000000000000#64 ∧ evalSymExpr ρ y = -1#64) := by
  rintro ⟨ha, hb⟩
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact differs_sound hp .x _ _ h hb
  · exact differs_sound hp .x _ _ h ha

theorem div_ok {ρ : SymEnv} {ss : SymState} {a : X64.State} {signed : Bool} {wd : X64.Width} {b : SymExpr}
    (hreg : ∀ r, a.gprs r = evalSymExpr ρ (ss.regs r)) (hp : evalSymCond ρ ss.path = true)
    (hci : CanonIntsOk ρ ss.ci) (hw : SymShift.wide wd = true) (hh : SymShift.highOk ss signed wd = true)
    (hd : SymShift.divisorOk ss wd b = true)
    (hq : signed = true → SymShift.quotientFits ss wd (ss.regs X64.Reg.rax) b = true) :
    DivOk signed wd (X64.Shift.readWide a wd) (evalSymExpr ρ (ss.regs X64.Reg.rax)) (evalSymExpr ρ b) := by
  have hd0 := divisorOk_sound hp hci hd
  cases signed with
  | false =>
    have hz := highU_sound (ρ := ρ) hh
    rw [← hreg] at hz
    rw [wideU wd hw hz, hreg]
    exact divOk_u hw _ _ hd0
  | true =>
    have hq := hq rfl
    cases wd with
    | b => cases hw
    | w => cases hw
    | d =>
      have hs := highS_d (ρ := ρ) hh
      rw [← hreg, ← hreg] at hs
      have hn := wideS_d hs
      rw [hreg X64.Reg.rax] at hn
      refine divOk_d hn (fun h => hd0 ?_) (fits_d hp hci hq)
      simp only [X64.trunc, h]
      decide
    | q =>
      have hs := highS_q (ρ := ρ) hh
      rw [← hreg, ← hreg] at hs
      have hn := wideS_q hs
      rw [hreg X64.Reg.rax] at hn
      exact divOk_q hn hd0 (fits_q hp hq)

theorem divE_real {ρ : SymEnv} {base : MemFn} {ss s1 ss' : SymState} {a : X64.State} {next : BitVec 64}
    {signed : Bool} {wd : X64.Width} {src : X64.Opd} {e : SymExpr} {v : BitVec 64}
    (h : SymShift.divE ss s1 next signed wd e = .ok ss')
    (hp : evalSymCond ρ ss.path = true) (hci : CanonIntsOk ρ ss.ci) (hm : MachRel ρ base ss a)
    (hm1 : MachRel ρ base s1 a) (hv : a.readOpd next wd src = .ok v)
    (hdv : X64.trunc wd (evalSymExpr ρ e) = v) :
    ∃ a', X64.execShift a next (.divA signed wd src) = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold SymShift.divE at h
  dsimp only at h
  split at h
  · cases h
  rename_i hw
  split at h
  · cases h
  rename_i hh
  split at h
  · cases h
  rename_i hd
  split at h
  · cases h
  rename_i hq
  cases h
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hw hh hd
  have hq' : signed = true → SymShift.quotientFits ss wd (ss.regs X64.Reg.rax) e = true := by
    intro hs; subst hs; simpa using hq
  obtain ⟨q, m, hdiv, h1, h2⟩ := div_ok hm.regs hp hci hw hh hd hq'
  rw [hdv] at hdiv
  refine ⟨{ X64.Shift.writeWide a wd m q with flags := X64.Flags.unknown }.go next, ?_, ?_⟩
  · simp only [X64.execShift, hv, bind, Except.bind, pure, Except.pure, hdiv]
  · exact machRel_go next (machRel_pair wd hw _ _ _ _ hm1 h2 h1) (flagsRel_unknown ρ _)

theorem read_ok (hO : OpdSym) (hR : OpdRead) {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss s1 ss' : SymState}
    {a : X64.State} {next : BitVec 64} {wd : X64.Width} {src : X64.Opd} {e : SymExpr}
    (henv : BlockEnv X ρ base) (hrd : symReadOpd X.fr ss next wd false src = .ok (e, s1))
    (hlog : LogOk X ρ ss') (hw : ss'.writes = s1.writes) (hr : ss'.reads = s1.reads) (hm : MachRel ρ base ss a) :
    ∃ v, a.readOpd next wd src = .ok v ∧ evalSymExpr ρ e = X64.trunc wd v ∧ MachRel ρ base s1 a := by
  have hlog1 : LogOk X ρ s1 := ⟨hw ▸ hlog.writes, hr ▸ hlog.reads⟩
  obtain ⟨v, hv, he⟩ := hR X ρ base ss s1 a next wd _ src e henv hrd hlog1 hm
  exact ⟨v, hv, he, machRel_reads (hO.1 _ _ _ _ _ _ _ _ hrd) hm⟩

theorem read_trunc {a : X64.State} {next : BitVec 64} {wd : X64.Width} {o : X64.Opd} {v : BitVec 64}
    (h : a.readOpd next wd o = .ok v) : X64.trunc wd v = v := by
  unfold X64.State.readOpd at h
  split at h
  · cases h; exact trunc_trunc wd _
  · split at h
    · rename_i hw; cases h; subst hw; exact trunc_trunc .b _
    · cases h
  · unfold X64.State.readMem at h
    split at h
    · rename_i w hl
      cases h
      cases wd
      · simp only [X64.load, Option.map_eq_some_iff] at hl
        obtain ⟨x, _, rfl⟩ := hl
        simp only [X64.trunc]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_setWidth]; grind
      · simp only [X64.load, Option.map_eq_some_iff] at hl
        obtain ⟨x, _, rfl⟩ := hl
        simp only [X64.trunc]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_setWidth]; grind
      · simp only [X64.load, Option.map_eq_some_iff] at hl
        obtain ⟨x, _, rfl⟩ := hl
        simp only [X64.trunc]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_setWidth]; grind
      · rfl
    · cases h
  · cases h; exact trunc_trunc wd _

theorem wide_cases {wd : X64.Width} (h : SymShift.wide wd = true) : wd = .d ∨ wd = .q := by
  cases wd <;> first | cases h | skip
  · exact .inl rfl
  · exact .inr rfl

theorem divA_real (hO : OpdSym) (hR : OpdRead) {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState}
    {a : X64.State} {next : BitVec 64} {signed : Bool} {wd : X64.Width} {src : X64.Opd} (henv : BlockEnv X ρ base)
    (h : SymShift.divA X.fr ss next signed wd src = .ok ss') (hlog : LogOk X ρ ss')
    (hp : evalSymCond ρ ss.path = true) (hci : CanonIntsOk ρ ss.ci) (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.divA signed wd src) = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold SymShift.divA at h
  split at h
  · rename_i r
    refine divE_real h hp hci hm hm (rfl : a.readOpd next wd (.reg r) = .ok (a.readReg r wd)) ?_
    rw [← hm.regs]; rfl
  · obtain ⟨hwide, e, s1, hrd, h⟩ := ofRead_elim h
    obtain ⟨hw, hr, _⟩ := divE_form h
    obtain ⟨v, hv, he, hm1⟩ := read_ok hO hR henv hrd hlog hw hr hm
    refine divE_real h hp hci hm hm1 hv ?_
    rw [he, trunc_trunc, read_trunc hv]

theorem countMod_wide {wd : X64.Width} (h : SymShift.wide wd = true) : X64.Shift.countMod wd = wd.bits := by
  rcases wide_cases h with rfl | rfl <;> rfl

theorem rotCount_ok {ρ : SymEnv} {ss : SymState} {a : X64.State} {wd : X64.Width} (hw : SymShift.wide wd = true)
    (n : X64.Count) (hr : ∀ r, a.gprs r = evalSymExpr ρ (ss.regs r)) :
    (evalSymExpr ρ (SymShift.rotCount ss false wd n)).toNat % wd.bits = X64.Shift.countOf a wd n % wd.bits ∧
    (evalSymExpr ρ (SymShift.rotCount ss true wd n)).toNat % wd.bits =
      (wd.bits - X64.Shift.countOf a wd n % wd.bits) % wd.bits := by
  have h1 := count_ok wd n hr
  rw [countMod_wide hw] at h1
  constructor
  · change (evalSymExpr ρ (SymShift.countE ss wd n)).toNat % _ = _
    rw [← h1, Nat.mod_mod]
  · cases n with
    | imm k =>
      change (BitVec.ofNat 64 ((wd.bits - X64.Shift.masked wd k) % wd.bits)).toNat % _ =
        (wd.bits - X64.Shift.masked wd k % wd.bits) % _
      rw [BitVec.toNat_ofNat]
      unfold X64.Shift.masked
      rcases wide_cases hw with rfl | rfl <;> simp only [X64.Shift.countMod, X64.Width.bits] <;> omega
    | cl =>
      rw [← h1, Nat.mod_mod]
      change (evalSymBin .sub _ 0#64 (evalSymExpr ρ (ss.regs X64.Reg.rcx))).toNat % _ =
        (_ - (evalSymExpr ρ (ss.regs X64.Reg.rcx)).toNat % _) % _
      generalize evalSymExpr ρ (ss.regs X64.Reg.rcx) = c
      rcases wide_cases hw with rfl | rfl
      · simp only [evalSymBin, SymShift.armW, X64.Width.bits, A64.State.maskWidth, mod_w, BitVec.toNat_sub,
          BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      · simp only [evalSymBin, SymShift.armW, X64.Width.bits, A64.State.maskWidth, BitVec.toNat_sub,
          BitVec.toNat_ofNat]
        omega

theorem rot_flags {ρ : SymEnv} {f : SymFlags} {g : X64.Flags} (left : Bool) (wd : X64.Width) (v : BitVec 64)
    (n : Nat) (h : FlagsRel ρ f g) :
    FlagsRel ρ { f with cf := none, of := none } (X64.Shift.flags (if left then .rol else .ror) wd v n g) := by
  unfold X64.Shift.flags
  by_cases h0 : n = 0
  · rw [ite_eq_left h0]
    exact ⟨flagRel_none ρ _, h.pf, h.af, h.zf, h.sf, flagRel_none ρ _⟩
  · rw [ite_eq_right h0]
    cases left <;> exact ⟨flagRel_none ρ _, h.pf, h.af, h.zf, h.sf, flagRel_none ρ _⟩

theorem rotate_real (hO : OpdSym) (hR : OpdRead) (hW : OpdWrite) {X : Ctx} {ρ : SymEnv} {base : MemFn}
    {ss ss' : SymState} {a : X64.State} {next : BitVec 64} {left : Bool} {wd : X64.Width} {dst : X64.Opd}
    {n : X64.Count} (henv : BlockEnv X ρ base) (h : SymShift.rotate X.fr ss next left wd dst n = .ok ss')
    (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.sh (if left then .rol else .ror) wd dst n) = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold SymShift.rotate at h
  split at h
  · rename_i hwide
    split at h
    · cases h
    · rename_i e s1 hrd
      unfold SymShift.writeBack at h
      split at h
      · cases h
      · rename_i s2 hwr
        cases h
        have hr1 := hO.1 _ _ _ _ _ _ _ _ hrd
        have hw := hO.2 _ _ _ _ _ _ _ hwr
        have hlog2 : LogOk X ρ s2 := ⟨hlog.writes, hlog.reads⟩
        have hlog1 : LogOk X ρ s1 := logOk_of hw.writes (hw.reads ▸ List.suffix_refl _) hlog2
        obtain ⟨v, hv, he⟩ := hR X ρ base ss s1 a next wd _ dst e henv hrd hlog1 hm
        have he' : evalSymExpr ρ e = X64.trunc wd v := he
        have hc := rotCount_ok (ρ := ρ) (ss := ss) (a := a) hwide n hm.regs
        have hval : X64.trunc wd (evalSymExpr ρ (simpConst (.bin .ror (SymShift.armW wd) e (SymShift.rotCount ss left wd n)))) =
            X64.trunc wd (X64.Shift.res (if left then .rol else .ror) wd v (X64.Shift.countOf a wd n)) := by
          rw [A64Leaf.eval_simpConst]
          change X64.trunc wd (evalSymBin .ror _ (evalSymExpr ρ e) _) = _
          rw [he']
          cases left with
          | false => exact ror_value wd hwide v _ _ hc.1
          | true => exact (ror_value wd hwide v _ _ rfl).trans (rol_as_ror wd hwide v _ _ hc.2)
        obtain ⟨a2, hw2, hm2, _, hfl⟩ := hW X ρ base s1 s2 a next wd dst _
          (X64.Shift.res (if left then .rol else .ror) wd v (X64.Shift.countOf a wd n)) henv hwr hlog2
          (machRel_reads hr1 hm) hval
        refine ⟨{ a2 with flags := X64.Shift.flags (if left then .rol else .ror) wd v (X64.Shift.countOf a wd n) a2.flags }.go next, ?_,
          machRel_go next hm2 ?_⟩
        · simp only [X64.execShift, hv, hw2, bind, Except.bind, pure, Except.pure]
        · rw [hfl]
          exact rot_flags left wd v _ hm.flags
  · cases h

theorem rotate_op (hO : OpdSym) (hR : OpdRead) (hW : OpdWrite) {X : Ctx} {ρ : SymEnv} {base : MemFn}
    {ss ss' : SymState} {a : X64.State} {next : BitVec 64} {op : X64.ShiftOp} {wd : X64.Width} {dst : X64.Opd}
    {n : X64.Count} (hop : SymShift.plainOp op = none) (henv : BlockEnv X ρ base)
    (h : SymShift.rotate X.fr ss next (op == .rol) wd dst n = .ok ss')
    (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.sh op wd dst n) = .ok a' ∧ MachRel ρ base ss' a' := by
  have hl := rotate_real hO hR hW henv h hlog hm
  cases op with
  | shl => cases hop
  | shr => cases hop
  | sar => cases hop
  | rol => exact hl
  | ror => exact hl

theorem shx_real (hO : OpdSym) (hR : OpdRead) {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState}
    {a : X64.State} {next : BitVec 64} {op : X64.ShiftOp} {bop : SymBin} {wd : X64.Width} {dst : X64.Reg}
    {src : X64.Opd} {n : X64.Reg} (hop : SymShift.plainOp op = some bop) (henv : BlockEnv X ρ base)
    (h : SymShift.shx X.fr ss next bop wd dst src n = .ok ss') (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.shx op wd dst src n) = .ok a' ∧ MachRel ρ base ss' a' := by
  obtain ⟨hwide, e, s1, hrd, h⟩ := ofRead_elim h
  cases h
  obtain ⟨v, hv, he, hm1⟩ := read_ok hO hR henv hrd hlog rfl rfl hm
  have hc : (wd = .d ∨ wd = .q) ∧ (op = .shl ∨ op = .shr ∨ op = .sar) :=
    ⟨wide_cases hwide, by cases op <;> simp [SymShift.plainOp] at hop ⊢⟩
  have hs : SymShift.signedRead op wd = false := by
    rcases wide_cases hwide with rfl | rfl <;> cases op <;> rfl
  have hval := shift_value wd v (a.gprs n) hop
  rw [hs] at hval
  have hn : (a.gprs n).toNat % X64.Shift.countMod wd = X64.Shift.masked wd ((a.gprs n).setWidth 8) := by
    unfold X64.Shift.masked
    rw [BitVec.toNat_setWidth]
    rcases wide_cases hwide with rfl | rfl <;> simp only [X64.Shift.countMod] <;> omega
  rw [hn] at hval
  refine ⟨_, by simp only [X64.execShift, hc, and_self, ite_true, hv, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
  refine machRel_go next (machRel_writeReg dst wd _ _ hm1 ?_) hm.flags
  change X64.trunc wd (evalSymBin bop _ (evalSymExpr ρ e) (evalSymExpr ρ (ss.regs n))) = _
  rw [he, ← hm.regs]
  exact hval

theorem rorx_real (hO : OpdSym) (hR : OpdRead) {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState}
    {a : X64.State} {next : BitVec 64} {wd : X64.Width} {dst : X64.Reg}
    {src : X64.Opd} {n : BitVec 8} (henv : BlockEnv X ρ base)
    (h : SymShift.rorx X.fr ss next wd dst src n = .ok ss') (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.rorx wd dst src n) = .ok a' ∧ MachRel ρ base ss' a' := by
  obtain ⟨hwide, e, s1, hrd, h⟩ := ofRead_elim h
  cases h
  obtain ⟨v, hv, he, hm1⟩ := read_ok hO hR henv hrd hlog rfl rfl hm
  have hc := (rotCount_ok (ρ := ρ) (ss := ss) (a := a) hwide (.imm n) hm.regs).1
  refine ⟨_, by simp only [X64.execShift, wide_cases hwide, ite_true, hv, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
  refine machRel_go next (machRel_writeReg dst wd _ _ hm1 ?_) hm.flags
  change X64.trunc wd (evalSymBin .ror _ (evalSymExpr ρ e) (evalSymExpr ρ (SymShift.countE ss wd (.imm n)))) = _
  rw [he]
  exact ror_value wd hwide v _ _ hc

theorem mulx_real (hO : OpdSym) (hR : OpdRead) {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState}
    {a : X64.State} {next : BitVec 64} {wd : X64.Width} {hi lo : X64.Reg}
    {src : X64.Opd} (henv : BlockEnv X ρ base)
    (h : SymShift.mulx X.fr ss next wd hi lo src = .ok ss') (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.mulx wd hi lo src) = .ok a' ∧ MachRel ρ base ss' a' := by
  obtain ⟨hwide, e, s1, hrd, h⟩ := ofRead_elim h
  cases h
  obtain ⟨v, hv, he, hm1⟩ := read_ok hO hR henv hrd hlog rfl rfl hm
  refine ⟨_, by simp only [X64.execShift, wide_cases hwide, ite_true, hv, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
  refine machRel_go next (machRel_writeReg hi wd _ _ (machRel_writeReg lo wd _ _ hm1 ?_) ?_) hm.flags
  · change X64.trunc wd (evalSymBin .mul _ (evalSymExpr ρ _) (evalSymExpr ρ _)) = _
    rw [mul_low_u wd hwide, he, mulU_trunc, ← hm.regs]
  · rw [mul_high_u wd hwide, he, mulU_trunc, ← hm.regs]

theorem highest_congr (v w : BitVec 64) : ∀ n : Nat, (∀ i, i < n → v.getLsbD i = w.getLsbD i) →
    X64.Shift.highest v n = X64.Shift.highest w n
  | 0, _ => rfl
  | n + 1, h => by
    unfold X64.Shift.highest
    rw [h n (by omega), highest_congr v w n (fun i hi => h i (by omega))]

theorem highest_trunc (wd : X64.Width) (v : BitVec 64) :
    X64.Shift.highest (X64.trunc wd v) wd.bits = X64.Shift.highest v wd.bits := by
  refine highest_congr _ _ _ fun i hi => ?_
  cases wd <;> simp only [X64.trunc, X64.Width.bits, BitVec.getLsbD_setWidth] at hi ⊢ <;> grind

theorem lzcnt_real (hO : OpdSym) (hR : OpdRead) {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState}
    {a : X64.State} {next : BitVec 64} {wd : X64.Width} {dst : X64.Reg} {src : X64.Opd} (henv : BlockEnv X ρ base)
    (h : SymShift.lzcnt X.fr ss next wd dst src = .ok ss') (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.scan .lzcnt wd dst src) = .ok a' ∧ MachRel ρ base ss' a' := by
  obtain ⟨hwide, e, s1, hrd, h⟩ := ofRead_elim h
  cases h
  obtain ⟨v, hv, he, hm1⟩ := read_ok hO hR henv hrd hlog rfl rfl hm
  have hb : wd ≠ .b := fun hb => by subst hb; cases hwide
  have hx : evalSymUn .clz (SymShift.armW wd) (evalSymExpr ρ e) =
      BitVec.ofNat 64 (fromTop wd.bits (X64.Shift.highest v wd.bits)) := by
    rw [he, clz_value wd hwide, highest_trunc]
  refine ⟨_, by simp only [X64.execShift, hb, ite_false, hv, X64.Shift.scan, X64.Shift.skipJunk, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
  refine machRel_go next (machRel_writeReg dst wd _ _ hm1 ?_) (flagsRel_unknown ρ _)
  change X64.trunc wd (evalSymUn .clz _ (evalSymExpr ρ e)) = _
  rw [hx]
  cases X64.Shift.highest v wd.bits <;> rfl

theorem popcnt_real (hO : OpdSym) (hR : OpdRead) {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState}
    {a : X64.State} {next : BitVec 64} {wd : X64.Width} {dst : X64.Reg} {src : X64.Opd} (henv : BlockEnv X ρ base)
    (h : SymShift.popcnt X.fr ss next wd dst src = .ok ss') (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.scan .popcnt wd dst src) = .ok a' ∧ MachRel ρ base ss' a' := by
  obtain ⟨hwide, e, s1, hrd, h⟩ := ofRead_elim h
  cases h
  obtain ⟨v, hv, he, hm1⟩ := read_ok hO hR henv hrd hlog rfl rfl hm
  have hb : wd ≠ .b := fun hb => by subst hb; cases hwide
  refine ⟨_, by simp only [X64.execShift, hb, ite_false, hv, X64.Shift.scan, X64.Shift.skipJunk, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
  refine machRel_go next (machRel_writeReg dst wd _ _ hm1 ?_) (flagsRel_unknown ρ _)
  change X64.trunc wd (evalSymUn .ones _ (evalSymExpr ρ e)) = _
  rw [he, ones_value wd hwide]

theorem scan_mach {ρ : SymEnv} {base : MemFn} {s1 : SymState} {a : X64.State} {next : BitVec 64} {wd : X64.Width} {dst : X64.Reg}
    {c : SymCond} {v : SymExpr} {w : BitVec 64} (hm : MachRel ρ base s1 a) (hd : s1.draws < junkMax)
    (hw : w = if evalSymCond ρ c then a.junk 0 else X64.trunc wd (evalSymExpr ρ v)) :
    MachRel ρ base ({ s1.setReg dst (simpConst (.ite c (.var (junkVar s1.draws)) (zextE wd v))) with
        flags := { SymFlags.unknown with zf := some c }, draws := s1.draws + 1 }.go next)
      ({ a.setReg dst w with junk := fun i => a.junk (i + 1), flags := { X64.Flags.unknown with zf := some (evalSymCond ρ c) } }.go next) := by
  refine ⟨rfl, ?_, hm.xmm, ⟨flagRel_none ρ _, flagRel_none ρ _, flagRel_none ρ _, flagRel_some rfl, flagRel_none ρ _, flagRel_none ρ _⟩,
    hm.mem, hm.memId, ?_, hm.fs⟩
  · intro i
    change (if i = dst then w else a.gprs i) =
      evalSymExpr ρ (if i = dst then simpConst (.ite c (.var (junkVar s1.draws)) (zextE wd v)) else s1.regs i)
    by_cases h : i = dst
    · rw [ite_eq_left h, ite_eq_left h, A64Leaf.eval_simpConst, hw]
      have hj : a.junk 0 = ρ.vars (junkVar s1.draws) := hm.junk 0 hd
      simp only [evalSymExpr, eval_zextE, hj]
    · rw [ite_eq_right h, ite_eq_right h]; exact hm.regs i
  · intro n hn
    have hn : s1.draws + 1 + n < junkMax := hn
    have := hm.junk (n + 1) (by omega)
    change a.junk (n + 1) = ρ.vars (junkVar (s1.draws + 1 + n))
    rw [this]; congr 2; omega

theorem zero_cond {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) {e : SymExpr} {v : BitVec 64}
    (he : evalSymExpr ρ e = v) : evalSymCond ρ (tidy ci (.cmp .eq .x e (.const 0#64))) = (v == 0#64) := by
  rw [eval_tidy hci]
  simp only [evalSymCond, evalSymCmp, evalSymExpr, he]

theorem merge_wide {wd : X64.Width} (hw : SymShift.wide wd = true) (old v : BitVec 64) : X64.merge wd old v = X64.trunc wd v := by
  cases wd <;> first | rfl | cases hw

theorem reads_ci {fr : Frame} {ss s1 : SymState} {next : BitVec 64} {wd : X64.Width} {src : X64.Opd} {e : SymExpr} (hO : OpdSym)
    (h : symReadOpd fr ss next wd false src = .ok (e, s1)) : s1.ci = ss.ci := by
  obtain ⟨_, rfl⟩ := (hO.1 _ _ _ _ _ _ _ _ h).same; rfl

theorem bsr_real (hO : OpdSym) (hR : OpdRead) {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState}
    {a : X64.State} {next : BitVec 64} {wd : X64.Width} {dst : X64.Reg} {src : X64.Opd} (henv : BlockEnv X ρ base)
    (h : SymShift.bsr X.fr ss next wd dst src = .ok ss') (hlog : LogOk X ρ ss')
    (hci : CanonIntsOk ρ ss.ci) (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.scan .bsr wd dst src) = .ok a' ∧ MachRel ρ base ss' a' := by
  obtain ⟨hwide, e, s1, hrd, h⟩ := ofRead_elim h
  obtain ⟨hd, rfl⟩ := scanOut_form h
  obtain ⟨v, hv, he, hm1⟩ := read_ok hO hR henv hrd hlog rfl rfl hm
  have hb : wd ≠ .b := fun hb => by subst hb; cases hwide
  have hz := zero_cond (reads_ci hO hrd ▸ hci) he
  by_cases h0 : X64.trunc wd v = 0#64
  · refine ⟨_, by simp only [X64.execShift, hb, ite_false, hv, X64.Shift.scan, highest_zero wd v h0, X64.Shift.skipJunk, Option.map,
      bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
    have := scan_mach (next := next) (dst := dst) (wd := wd) (w := a.junk 0)
      (v := .bin .sub .x (.const (BitVec.ofNat 64 (wd.bits - 1))) (.un .clz (SymShift.armW wd) e)) hm1 hd
      (by rw [hz, h0]; rfl)
    rw [hz, h0] at this
    exact this
  · obtain ⟨j, hj⟩ := highest_some wd v h0
    have hlt := highest_lt v _ _ hj
    have hf : (X64.trunc wd v == 0#64) = false := by simpa using h0
    refine ⟨_, by simp only [X64.execShift, hb, ite_false, hv, X64.Shift.scan, hj, X64.Shift.skipJunk, Option.map, bind, Except.bind,
      pure, Except.pure]; rfl, ?_⟩
    have hx : evalSymUn .clz (SymShift.armW wd) (evalSymExpr ρ e) = BitVec.ofNat 64 (wd.bits - 1 - j) := by
      rw [he, clz_value wd hwide, highest_trunc, hj]; rfl
    have := scan_mach (next := next) (dst := dst) (wd := wd) (w := X64.merge wd (a.gprs dst) (BitVec.ofNat 64 j))
      (v := .bin .sub .x (.const (BitVec.ofNat 64 (wd.bits - 1))) (.un .clz (SymShift.armW wd) e)) hm1 hd (by
        rw [hz, hf, merge_wide hwide]
        simp only [Bool.false_eq_true, ite_false]
        change _ = X64.trunc wd (BitVec.ofNat 64 (wd.bits - 1) - evalSymUn .clz _ (evalSymExpr ρ e))
        rw [hx]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat]
        rcases wide_cases hwide with rfl | rfl <;> simp only [X64.Width.bits] at hlt ⊢ <;> omega)
    rw [hz, hf] at this
    exact this

theorem tzcnt_real (hO : OpdSym) (hR : OpdRead) {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState}
    {a : X64.State} {next : BitVec 64} {wd : X64.Width} {dst : X64.Reg} {src : X64.Opd} (henv : BlockEnv X ρ base)
    (h : SymShift.tzcnt X.fr ss next wd dst src = .ok ss') (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.scan .tzcnt wd dst src) = .ok a' ∧ MachRel ρ base ss' a' := by
  obtain ⟨hwide, e, s1, hrd, h⟩ := ofRead_elim h
  cases h
  obtain ⟨v, hv, he, hm1⟩ := read_ok hO hR henv hrd hlog rfl rfl hm
  have hb : wd ≠ .b := fun hb => by subst hb; cases hwide
  refine ⟨_, by simp only [X64.execShift, hb, ite_false, hv, X64.Shift.scan, X64.Shift.skipJunk, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
  refine machRel_go next (machRel_writeReg dst wd _ _ hm1 ?_) (flagsRel_unknown ρ _)
  change X64.trunc wd (evalSymUn .clz _ (evalSymUn .rbit _ (evalSymExpr ρ e))) = _
  rw [he, ctz_value wd hwide]

theorem bsf_real (hO : OpdSym) (hR : OpdRead) {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState}
    {a : X64.State} {next : BitVec 64} {wd : X64.Width} {dst : X64.Reg} {src : X64.Opd} (henv : BlockEnv X ρ base)
    (h : SymShift.bsf X.fr ss next wd dst src = .ok ss') (hlog : LogOk X ρ ss')
    (hci : CanonIntsOk ρ ss.ci) (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.scan .bsf wd dst src) = .ok a' ∧ MachRel ρ base ss' a' := by
  obtain ⟨hwide, e, s1, hrd, h⟩ := ofRead_elim h
  obtain ⟨hd, rfl⟩ := scanOut_form h
  obtain ⟨v, hv, he, hm1⟩ := read_ok hO hR henv hrd hlog rfl rfl hm
  have hb : wd ≠ .b := fun hb => by subst hb; cases hwide
  have hz := zero_cond (reads_ci hO hrd ▸ hci) he
  by_cases h0 : X64.trunc wd v = 0#64
  · refine ⟨_, by simp only [X64.execShift, hb, ite_false, hv, X64.Shift.scan, lowest_zero wd v h0, X64.Shift.skipJunk, Option.map,
      bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
    have := scan_mach (next := next) (dst := dst) (wd := wd) (w := a.junk 0) (v := SymShift.lowZeros wd e) hm1 hd
      (by rw [hz, h0]; rfl)
    rw [hz, h0] at this
    exact this
  · obtain ⟨j, hj⟩ := lowest_some wd v h0
    have hf : (X64.trunc wd v == 0#64) = false := by simpa using h0
    refine ⟨_, by simp only [X64.execShift, hb, ite_false, hv, X64.Shift.scan, hj, X64.Shift.skipJunk, Option.map, bind, Except.bind,
      pure, Except.pure]; rfl, ?_⟩
    have := scan_mach (next := next) (dst := dst) (wd := wd) (w := X64.merge wd (a.gprs dst) (BitVec.ofNat 64 j))
      (v := SymShift.lowZeros wd e) hm1 hd (by
        rw [hz, hf, merge_wide hwide]
        simp only [Bool.false_eq_true, ite_false]
        change _ = X64.trunc wd (evalSymUn .clz _ (evalSymUn .rbit _ (evalSymExpr ρ e)))
        rw [he, ctz_value wd hwide, hj]; rfl)
    rw [hz, hf] at this
    exact this

theorem andn_real (hO : OpdSym) (hR : OpdRead) {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState}
    {a : X64.State} {next : BitVec 64} {wd : X64.Width} {dst x : X64.Reg} {src : X64.Opd} (henv : BlockEnv X ρ base)
    (h : SymShift.andn X.fr ss next wd dst x src = .ok ss') (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.andn wd dst x src) = .ok a' ∧ MachRel ρ base ss' a' := by
  obtain ⟨hwide, e, s1, hrd, h⟩ := ofRead_elim h
  cases h
  obtain ⟨v, hv, he, hm1⟩ := read_ok hO hR henv hrd hlog rfl rfl hm
  have ht := read_trunc hv
  have hval : X64.trunc wd (evalSymExpr ρ (simpConst (.bin .and (SymShift.armW wd) (.un .not (SymShift.armW wd) (ss.regs x)) e))) =
      X64.trunc wd (~~~(a.readReg x wd) &&& v) := by
    rw [A64Leaf.eval_simpConst]
    change X64.trunc wd (evalSymBin .and _ (evalSymUn .not _ (evalSymExpr ρ (ss.regs x))) (evalSymExpr ρ e)) = _
    rw [he, andn_value wd hwide, ← hm.regs, ht]; rfl
  have hf := flagsRel_res wd _ _ (some false) (some false) hval
  refine ⟨_, by simp only [X64.execShift, wide_cases hwide, ite_true, hv, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
  exact machRel_go next (machRel_writeReg dst wd _ _ hm1 hval)
    ⟨flagRel_some rfl, flagRel_none ρ _, flagRel_none ρ _, hf.zf, hf.sf, flagRel_some rfl⟩

theorem pair_real (hO : OpdSym) (hR : OpdRead) (hW : OpdWrite) {X : Ctx} {ρ : SymEnv} {base : MemFn}
    {ss ss' : SymState} {a : X64.State} {next : BitVec 64} {left : Bool} {wd : X64.Width} {dst : X64.Opd}
    {src : X64.Reg} {n : X64.Count} (henv : BlockEnv X ρ base)
    (h : SymShift.pair X.fr ss next left wd dst src n = .ok ss')
    (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.Shift.execPair a next left wd dst src n = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold SymShift.pair at h
  split at h
  · cases h
  · rename_i k
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      obtain ⟨hwide, h0⟩ := hc
      split at h
      · cases h
      · rename_i e s1 hrd
        dsimp only at h
        unfold SymShift.writeBack at h
        split at h
        · cases h
        · rename_i s2 hwr
          cases h
          have hr1 := hO.1 _ _ _ _ _ _ _ _ hrd
          have hw := hO.2 _ _ _ _ _ _ _ hwr
          have hlog2 : LogOk X ρ s2 := ⟨hlog.writes, hlog.reads⟩
          have hlog1 : LogOk X ρ s1 := logOk_of hw.writes (hw.reads ▸ List.suffix_refl _) hlog2
          obtain ⟨v, hv, he⟩ := hR X ρ base ss s1 a next wd _ dst e henv hrd hlog1 hm
          have he' : evalSymExpr ρ e = X64.trunc wd v := he
          have hlt : X64.Shift.masked wd k < wd.bits := by
            unfold X64.Shift.masked
            rw [countMod_wide hwide]
            exact Nat.mod_lt _ (by cases wd <;> decide)
          have hval : X64.trunc wd (evalSymExpr ρ (simpConst (SymShift.pairE left wd e (ss.regs src) (X64.Shift.masked wd k)))) =
              X64.trunc wd (X64.Shift.pair left wd v (a.readReg src wd) (X64.Shift.masked wd k)) := by
            rw [A64Leaf.eval_simpConst, pair_value left wd hwide v (a.gprs src) _ h0 hlt ρ e (ss.regs src) he' (by rw [hm.regs]),
              read_trunc hv]
            rfl
          obtain ⟨a2, hw2, hm2, _, hfl⟩ := hW X ρ base s1 s2 a next wd dst _ _ henv hwr hlog2
            (machRel_reads hr1 hm) hval
          have hb : wd ≠ .b := fun hb => by subst hb; cases hwide
          refine ⟨_, by
            simp only [X64.Shift.execPair, X64.Shift.countOf, hb, h0, Nat.not_lt.mpr (Nat.le_of_lt hlt), ite_false, hv, hw2,
              bind, Except.bind, pure, Except.pure]; rfl, machRel_go next hm2 ?_⟩
          exact flagsRel_res wd _ _ _ _ hval
    · cases h

theorem bswap_real {ρ : SymEnv} {base : MemFn} {ss ss' : SymState} {a : X64.State} {next : BitVec 64}
    {wd : X64.Width} {r : X64.Reg} (h : SymShift.bswap ss next wd r = .ok ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execShift a next (.bswap wd r) = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold SymShift.bswap at h
  split at h
  · cases h
    refine ⟨_, rfl, machRel_go next (machRel_writeReg r .d _ _ hm ?_) hm.flags⟩
    rw [hm.regs]; rfl
  · cases h
    refine ⟨_, rfl, machRel_go next (machRel_writeReg r .q _ _ hm ?_) hm.flags⟩
    rw [hm.regs]; rfl
  · cases h

theorem shift_real (hO : OpdSym) (hR : OpdRead) (hW : OpdWrite) : FamilyReal symShift X64.execShift := by
  intro X ρ base ss ss' a next i henv h hlog hp hci hm
  unfold symShift at h
  split at h
  · split at h
    · rename_i hop
      exact plain_real hO hR hW hop henv h hlog hm
    · rename_i hop
      exact rotate_op hO hR hW hop henv h hlog hm
  · exact mulA_real hO hR henv h hlog hm
  · exact imul_real hO hR henv h hlog hm
  · exact signA_real h hm
  · exact divA_real hO hR henv h hlog hp hci hm
  · split at h
    · rename_i hop
      exact shx_real hO hR hop henv h hlog hm
    · cases h
  · exact rorx_real hO hR henv h hlog hm
  · exact mulx_real hO hR henv h hlog hm
  · exact lzcnt_real hO hR henv h hlog hm
  · exact bsr_real hO hR henv h hlog hci hm
  · exact tzcnt_real hO hR henv h hlog hm
  · exact bsf_real hO hR henv h hlog hci hm
  · exact popcnt_real hO hR henv h hlog hm
  · exact andn_real hO hR henv h hlog hm
  · exact pair_real hO hR hW henv h hlog hm
  · exact pair_real hO hR hW henv h hlog hm
  · exact bswap_real h hm
  · cases h

end ShiftSim

theorem shift_goal (hO : OpdSym) (hR : OpdRead) (hW : OpdWrite) : ShiftGoal :=
  ⟨ShiftSim.shift_sym hO, ShiftSim.shift_real hO hR hW⟩

theorem shift_goal_of_mem (h : MemGoal) : ShiftGoal := shift_goal h.opdSym h.opdRead h.opdWrite

theorem shift_accept : Accepts symShift bodyState shiftSome := by
  intro i hi
  simp only [shiftSome, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem shift_accept_more : Accepts symShift divPath [
    .sh .rol .d (.reg 0) (.imm 7#8), .sh .ror .q (.reg 0) .cl, .shld .q (.reg 0) 2 (.imm 5#8),
    .shrd .d (.reg 0) 2 (.imm 31#8), .scan .bsf .q 0 (.reg 1), .scan .bsr .d 0 (.reg 1), .scan .tzcnt .d 0 (.reg 2),
    .scan .lzcnt .q 0 (.reg 2), .bswap .d 0, .bswap .q 3, .andn .q 0 1 (.reg 2), .shx .shl .q 0 (.reg 1) 2,
    .shx .sar .d 0 (.reg 1) 2, .rorx .d 0 (.reg 1) 9#8, .mulx .q 0 3 (.reg 1), .scan .popcnt .q 0 (.reg 2)] := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem shift_accept_div : Accepts symShift divPath [.divA false .d (.reg 1), .divA false .q (.reg 1)] := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> decide

end X64Leaf.Sim
