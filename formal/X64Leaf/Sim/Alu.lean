import X64Leaf.Sim.Accept
import X64Leaf.Sim.Mem
import X64Leaf.Sym.AluSound

set_option autoImplicit false

namespace X64Leaf.Sim

open A64Leaf (SymExpr SymCond SymEnv SymWrite SymRead evalSymExpr evalSymCond evalSymBin simpConst CanonIntsOk)

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : x >>= f = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem ReadsMore.next {ss s1 : SymState} (h : ReadsMore ss s1) :
    s1.pc = ss.pc ∧ s1.path = ss.path ∧ s1.steps = ss.steps ∧ s1.ci = ss.ci ∧ s1.flags = ss.flags ∧
      s1.regs = ss.regs ∧ s1.writes = ss.writes ∧ ss.reads <:+ s1.reads := by
  obtain ⟨rs, rfl⟩ := h.same
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.suffix_append _ _⟩

theorem WritesMore.refl (ss : SymState) : WritesMore ss ss := ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.suffix_refl _⟩

theorem LogOk.ofReads {X : Ctx} {ρ : SymEnv} {ss s' : SymState} (h : LogOk X ρ s') (hm : ReadsMore ss s') :
    LogOk X ρ ss := by
  obtain ⟨_, _, _, _, _, _, hw, hr⟩ := hm.next
  exact h.mono (hw ▸ List.suffix_refl _) hr

theorem LogOk.ofWrites {X : Ctx} {ρ : SymEnv} {ss s' : SymState} (h : LogOk X ρ s') (hm : WritesMore ss s') :
    LogOk X ρ ss := h.mono hm.writes (hm.reads ▸ List.suffix_refl _)

theorem symNext_of {ss s1 s2 : SymState} {f : SymFlags} {next : BitVec 64} (h1 : ReadsMore ss s1)
    (h2 : WritesMore s1 s2) : SymNext ss (({ s2 with flags := f } : SymState).go next) next := by
  obtain ⟨_, r2, r3, r4, _, _, r7, r8⟩ := h1.next
  exact ⟨rfl, h2.path.trans r2, congrArg (· + 1) (h2.steps.trans r3), h2.ci.trans r4,
    r7 ▸ h2.writes, by change _ <:+ s2.reads; rw [h2.reads]; exact r8⟩

theorem writeReg_more (ss : SymState) (r : X64.Reg) (wd : X64.Width) (e : SymExpr) :
    WritesMore ss (ss.writeReg r wd e) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.suffix_refl _⟩

theorem writeIf_more (hs : OpdSym) {fr : Frame} {b : Bool} {s2 s3 : SymState} {next : BitVec 64} {wd : X64.Width}
    {dst : X64.Opd} {e : SymExpr} (h : symWriteIf b fr s2 next wd dst e = .ok s3) : WritesMore s2 s3 := by
  cases b
  · cases h; exact WritesMore.refl _
  · exact hs.2 _ _ _ _ _ _ _ h

theorem alu_sym (hs : OpdSym) : FamilySym symAlu := by
  intro fr ss ss' next i h
  cases i with
  | mov wd dst src =>
    obtain ⟨⟨e, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨s2, h2, h⟩ := bind_ok h
    cases h
    exact symNext_of (f := s2.flags) (hs.1 _ _ _ _ _ _ _ _ h1) (hs.2 _ _ _ _ _ _ _ h2)
  | movzx dw sw dst src =>
    obtain ⟨⟨e, s1⟩, h1, h⟩ := bind_ok h
    cases h
    exact symNext_of (f := s1.flags) (hs.1 _ _ _ _ _ _ _ _ h1) (writeReg_more s1 dst dw e)
  | movsx dw sw dst src =>
    obtain ⟨⟨e, s1⟩, h1, h⟩ := bind_ok h
    cases h
    exact symNext_of (f := s1.flags) (hs.1 _ _ _ _ _ _ _ _ h1) (writeReg_more s1 dst dw e)
  | lea wd dst a =>
    cases h
    exact symNext_of (f := ss.flags) (ReadsMore.refl _) (writeReg_more ss dst wd _)
  | bin op wd dst src =>
    obtain ⟨⟨a, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨b, s2⟩, h2, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · cases h
    · rename_i e f _
      obtain ⟨s3, h3, h⟩ := bind_ok h
      cases h
      exact symNext_of ((hs.1 _ _ _ _ _ _ _ _ h1).trans (hs.1 _ _ _ _ _ _ _ _ h2)) (writeIf_more hs h3)
  | un op wd dst =>
    obtain ⟨⟨a, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨s2, h2, h⟩ := bind_ok h
    cases h
    exact symNext_of (hs.1 _ _ _ _ _ _ _ _ h1) (hs.2 _ _ _ _ _ _ _ h2)
  | setcc c dst =>
    obtain ⟨e, h1, h⟩ := bind_ok h
    obtain ⟨s1, h2, h⟩ := bind_ok h
    cases h
    exact symNext_of (f := s1.flags) (ReadsMore.refl _) (hs.2 _ _ _ _ _ _ _ h2)
  | cmovcc c wd dst src =>
    obtain ⟨⟨e, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨k, h2, h⟩ := bind_ok h
    cases h
    exact symNext_of (f := s1.flags) (hs.1 _ _ _ _ _ _ _ _ h1) (writeReg_more s1 dst wd _)
  | xchg wd dst src =>
    unfold symAlu at h
    dsimp only at h
    split at h
    · rename_i d s
      cases h
      have h1 := writeReg_more ss d wd (ss.regs s)
      have h2 := writeReg_more (ss.writeReg d wd (ss.regs s)) s wd (ss.regs d)
      exact symNext_of (f := ss.flags) (ReadsMore.refl _) (s2 := (ss.writeReg d wd (ss.regs s)).writeReg s wd (ss.regs d))
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.suffix_refl _⟩
    · cases h

section Real

variable {X : Ctx} {ρ : SymEnv} {base : X64.MemFn} {ss s2 : SymState} {a : X64.State}

theorem MachRel.goFlags {f : SymFlags} {g : X64.Flags} (h : MachRel ρ base ss a) (hf : FlagsRel ρ f g)
    (next : BitVec 64) :
    MachRel ρ base (({ ss with flags := f } : SymState).go next) (({ a with flags := g } : X64.State).go next) :=
  ⟨rfl, h.regs, h.xmm, hf, h.mem, h.memId, h.junk, h.fs⟩

theorem MachRel.go (h : MachRel ρ base ss a) (next : BitVec 64) : MachRel ρ base (ss.go next) (a.go next) :=
  ⟨rfl, h.regs, h.xmm, h.flags, h.mem, h.memId, h.junk, h.fs⟩

theorem MachRel.writeReg (h : MachRel ρ base ss a) (r : X64.Reg) {wd : X64.Width} {e : SymExpr} {v : BitVec 64}
    (hv : X64.trunc wd (evalSymExpr ρ e) = X64.trunc wd v) :
    MachRel ρ base (ss.writeReg r wd e) (a.writeReg r wd v) := by
  refine ⟨h.pc, ?_, h.xmm, h.flags, h.mem, h.memId, h.junk, h.fs⟩
  intro i
  simp only [X64.State.writeReg, X64.State.setReg, SymState.writeReg, SymState.setReg]
  split
  · rw [A64Leaf.eval_simpConst, eval_mergeE, h.regs r]
    exact (merge_congr _ hv).symm
  · exact h.regs i

theorem ext_trunc {wd : X64.Width} {u v : BitVec 64} (h : u = extV false wd v) :
    X64.trunc wd u = X64.trunc wd v := by rw [h]; exact trunc_idem _ _

theorem logOk_go {f : SymFlags} {next : BitVec 64} (h : LogOk X ρ (({ s2 with flags := f } : SymState).go next)) :
    LogOk X ρ s2 := ⟨h.writes, h.reads⟩

theorem writeIf_real (hw : OpdWrite) {b : Bool} {next : BitVec 64} {wd : X64.Width} {o : X64.Opd} {e : SymExpr}
    {v : BitVec 64} (hbe : BlockEnv X ρ base) (h : symWriteIf b X.fr ss next wd o e = .ok s2) (hl : LogOk X ρ s2)
    (hm : MachRel ρ base ss a) (hv : X64.trunc wd (evalSymExpr ρ e) = X64.trunc wd v) :
    ∃ a', (if b then a.writeOpd next wd o v else pure a) = .ok a' ∧ MachRel ρ base s2 a' := by
  cases b
  · cases h; exact ⟨a, rfl, hm⟩
  · obtain ⟨a', h1, h2, _⟩ := hw X ρ base ss s2 a next wd o e v hbe h hl hm hv
    exact ⟨a', h1, h2⟩

end Real

theorem alu_real (hs : OpdSym) (hr : OpdRead) (hw : OpdWrite) : FamilyReal symAlu X64.execAlu := by
  intro X ρ base ss ss' a next i hbe h hlog _ hci hm
  cases i with
  | mov wd dst src =>
    obtain ⟨⟨e, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨s2, h2, h⟩ := bind_ok h
    cases h
    have l2 : LogOk X ρ s2 := logOk_go (f := s2.flags) hlog
    have m1 := hs.1 _ _ _ _ _ _ _ _ h1
    obtain ⟨v, hv, he⟩ := hr X ρ base ss s1 a next wd false src e hbe h1 (l2.ofWrites (hs.2 _ _ _ _ _ _ _ h2)) hm
    obtain ⟨a', ha', hm', _⟩ := hw X ρ base s1 s2 a next wd dst e v hbe h2 l2 (m1.mach hm) (ext_trunc he)
    refine ⟨a'.go next, ?_, hm'.go next⟩
    simp only [X64.execAlu, hv, ha', bind, Except.bind, pure, Except.pure]
  | movzx dw sw dst src =>
    obtain ⟨⟨e, s1⟩, h1, h⟩ := bind_ok h
    cases h
    have m1 := hs.1 _ _ _ _ _ _ _ _ h1
    obtain ⟨v, hv, he⟩ := hr X ρ base ss s1 a next sw false src e hbe h1 ⟨hlog.writes, hlog.reads⟩ hm
    refine ⟨_, ?_, ((m1.mach hm).writeReg dst (v := v) ?_).go next⟩
    · simp only [X64.execAlu, hv, bind, Except.bind, pure, Except.pure]
    · rw [he]; exact congrArg _ (readOpd_trunc hv)
  | movsx dw sw dst src =>
    obtain ⟨⟨e, s1⟩, h1, h⟩ := bind_ok h
    cases h
    have m1 := hs.1 _ _ _ _ _ _ _ _ h1
    obtain ⟨v, hv, he⟩ := hr X ρ base ss s1 a next sw true src e hbe h1 ⟨hlog.writes, hlog.reads⟩ hm
    refine ⟨_, ?_, ((m1.mach hm).writeReg dst (v := X64.sext sw v) ?_).go next⟩
    · simp only [X64.execAlu, hv, bind, Except.bind, pure, Except.pure]
    · rw [he]; rfl
  | lea wd dst x =>
    cases h
    exact ⟨_, rfl, (hm.writeReg dst (by rw [eval_symEa next x hm.regs])).go next⟩
  | bin op wd dst src =>
    obtain ⟨⟨ea, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨eb, s2⟩, h2, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · cases h
    · rename_i e f hb
      obtain ⟨s3, h3, h⟩ := bind_ok h
      cases h
      have l3 : LogOk X ρ s3 := logOk_go hlog
      have l2 : LogOk X ρ s2 := l3.ofWrites (writeIf_more hs h3)
      have m2 := hs.1 _ _ _ _ _ _ _ _ h2
      have m1 := hs.1 _ _ _ _ _ _ _ _ h1
      obtain ⟨x, hx, hex⟩ := hr X ρ base ss s1 a next wd false dst ea hbe h1 (l2.ofReads m2) hm
      obtain ⟨y, hy, hey⟩ := hr X ρ base s1 s2 a next wd false src eb hbe h2 l2 (m1.mach hm)
      obtain ⟨v, g, hv, he, hf⟩ := symBin_rel a.flags.cf hex hey hb
      obtain ⟨a', ha', hm'⟩ := writeIf_real hw hbe h3 l3 (m2.mach (m1.mach hm)) he
      refine ⟨({ a' with flags := g } : X64.State).go next, ?_, hm'.goFlags hf next⟩
      simp only [X64.execAlu, hx, hy, hv, bind, Except.bind]
      cases hop : op.writes
      · rw [hop] at ha'; cases ha'; rfl
      · rw [hop] at ha'
        change a.writeOpd next wd dst v = .ok a' at ha'
        rw [ha']; rfl
  | un op wd dst =>
    obtain ⟨⟨ea, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨s2, h2, h⟩ := bind_ok h
    cases h
    have l2 : LogOk X ρ s2 := logOk_go hlog
    have m1 := hs.1 _ _ _ _ _ _ _ _ h1
    obtain ⟨x, hx, hex⟩ := hr X ρ base ss s1 a next wd false dst ea hbe h1 (l2.ofWrites (hs.2 _ _ _ _ _ _ _ h2)) hm
    have hu := symUn_rel (op := op) hex hm.flags
    obtain ⟨a', ha', hm', _⟩ := hw X ρ base s1 s2 a next wd dst _ _ hbe h2 l2 (m1.mach hm) hu.1
    refine ⟨({ a' with flags := (X64.aluUn op wd x a.flags).2 } : X64.State).go next, ?_, hm'.goFlags hu.2 next⟩
    simp only [X64.execAlu, hx, ha', bind, Except.bind, pure, Except.pure]
  | setcc c dst =>
    obtain ⟨e, h1, h⟩ := bind_ok h
    obtain ⟨s1, h2, h⟩ := bind_ok h
    cases h
    have hc := symCond_holds h1 hm.flags hci
    obtain ⟨a', ha', hm', _⟩ := hw X ρ base ss s1 a next .b dst _ (if evalSymCond ρ e then 1#64 else 0#64) hbe h2
      (logOk_go (f := s1.flags) hlog) hm rfl
    refine ⟨a'.go next, ?_, hm'.go next⟩
    simp only [X64.execAlu, hc, ha', bind, Except.bind, pure, Except.pure]
  | cmovcc c wd dst src =>
    obtain ⟨⟨e, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨k, h2, h⟩ := bind_ok h
    cases h
    have m1 := hs.1 _ _ _ _ _ _ _ _ h1
    obtain ⟨v, hv, he⟩ := hr X ρ base ss s1 a next wd false src e hbe h1 ⟨hlog.writes, hlog.reads⟩ hm
    have hc := symCond_holds h2 hm.flags hci
    refine ⟨_, ?_, ((m1.mach hm).writeReg dst (v := if evalSymCond ρ k then v else a.readReg dst wd) ?_).go next⟩
    · simp only [X64.execAlu, hv, hc, bind, Except.bind, pure, Except.pure]
    · change X64.trunc wd (if evalSymCond ρ k then evalSymExpr ρ e else evalSymExpr ρ (elseOf k (simpConst (ss.readReg dst wd)))) = _
      split
      · exact ext_trunc he
      · rename_i hk
        rw [eval_elseOf (by simpa using hk), A64Leaf.eval_simpConst, SymState.readReg, eval_zextE, ← hm.regs dst]; rfl
  | xchg wd dst src =>
    unfold symAlu at h
    dsimp only at h
    split at h
    · rename_i d s
      cases h
      refine ⟨_, rfl, ((hm.writeReg d ?_).writeReg s ?_).go next⟩
      · rw [← hm.regs s]; exact (trunc_idem _ _).symm
      · rw [← hm.regs d]; exact (trunc_idem _ _).symm
    · cases h

theorem mov_imm : MovImm := by
  intro s next r v
  change Except.ok ((s.writeReg r .d (X64.trunc .d v)).go next) = _
  unfold X64.State.writeReg
  rw [merge_congr (wd := .d) (s.gprs r) (trunc_idem .d v)]

theorem alu_goal_of (hs : OpdSym) (hr : OpdRead) (hw : OpdWrite) : AluGoal :=
  ⟨alu_sym hs, alu_real hs hr hw, mov_imm⟩

theorem alu_goal (h : MemGoal) : AluGoal := alu_goal_of h.opdSym h.opdRead h.opdWrite

theorem aluGoal : AluGoal := alu_goal memGoal

theorem alu_accept : Accepts symAlu bodyState aluSome := by
  unfold Accepts
  decide

end X64Leaf.Sim
