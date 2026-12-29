import A64Run.AtomM

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

namespace A64Run

open A64

def tpOf (s : State) : BitVec 64 := s.sysregs .tpidr_el0

theorem tp_gpr (s : State) (r : Reg) (wd : Width) (v : BitVec 64) : tpOf (s.writeGpr r wd v) = tpOf s :=
  congrFun (writeGpr_preserves_sysregs s r wd v) _

theorem tp_gprSp (s : State) (r : Reg) (wd : Width) (v : BitVec 64) : tpOf (s.writeGprSp r wd v) = tpOf s := by
  unfold State.writeGprSp
  split <;> first | exact tp_gpr s r wd v | (cases wd <;> rfl)

theorem tp_advance (s : State) : tpOf (advance s) = tpOf s := rfl

theorem tp_pc (s : State) (p : BitVec 64) : tpOf (s.setPc p) = tpOf s := rfl

theorem tp_flags (s : State) (f : Nzcv) : tpOf (s.setNzcv f) = tpOf s := rfl

theorem tp_mem (s : State) (mw : MemWidth) (a v : BitVec 64) : tpOf (writeMem s mw a v) = tpOf s := by
  cases mw <;> simp only [tpOf, writeMem, State.writeU8, State.writeU16, State.writeU32, State.writeU64, State.writeByte]

theorem tp_wb (s : State) (wb : Option (Reg × BitVec 64)) : tpOf (applyWb s wb) = tpOf s := by
  cases wb with
  | none => rfl
  | some p => exact tp_gprSp s p.1 .x p.2

theorem tp_nzcv (s : State) (v : BitVec 64) : tpOf (s.writeSysReg .nzcv v) = tpOf s := rfl

theorem tp_putQ (s : State) (r : Reg) (v : BitVec 128) : tpOf (putQ s r v) = tpOf s := rfl

theorem tp_ofArch (s : State) (a : Arm64.ArchState) : tpOf (ofArch s a) = tpOf s := rfl

def outTp : StepOut → BitVec 64
  | .next t | .ask _ t | .fault _ t | .trap _ t | .unmodeled _ t => tpOf t

macro "tp_simp" : tactic => `(tactic| simp only [outTp, tp_advance, tp_gpr, tp_gprSp, tp_pc, tp_flags, tp_mem, tp_wb, tp_nzcv, tp_putQ, tp_ofArch])

set_option maxHeartbeats 4000000 in
theorem instr_tp (s : State) (w : BitVec 32) (i : Instr) : outTp (execInstr s w i) = tpOf s := by
  cases i <;> unfold execInstr <;> (try dsimp only) <;> (repeat' split) <;> first | (tp_simp; done) | rfl

theorem execFp_tp {s t : State} {i : Arm64.SimdFpInst} (h : execFp s i = some t) : tpOf t = tpOf s := by
  unfold execFp at h
  split at h
  · cases h; rfl
  · cases h

theorem putDst_tp (s : State) (x : BitVec 128) (d : Arm64.Dst) : tpOf (putDst s x d) = tpOf s := by
  cases d <;> unfold putDst <;> tp_simp

theorem execAny_tp {s t : State} {w : BitVec 32} {a : Any} (h : execAny s w a = some t) : tpOf t = tpOf s := by
  cases a <;> unfold execAny at h <;> dsimp only at h
  · cases h; rfl
  · exact execFp_tp h
  · split at h <;> cases h
    rfl
  · split at h <;> cases h <;> rw [tp_advance, putDst_tp]

theorem tp_putD (s : State) (r : Reg) (v : BitVec 64) : tpOf (putD s r v) = tpOf s := rfl

theorem execDM_tp {s t : State} {d : DM} (h : execDM s d = some t) : tpOf t = tpOf s := by
  have one {α : Type} {o : Option α} {f : α → State} (hf : ∀ x, tpOf (f x) = tpOf s) (h : o.map f = some t) : tpOf t = tpOf s := by
    rw [Option.map_eq_some_iff] at h
    obtain ⟨x, _, rfl⟩ := h
    exact hf x
  cases d <;> unfold execDM at h <;> dsimp only at h <;> (repeat' split at h)
  all_goals first
    | (cases h; done)
    | (cases h; simp only [tp_advance, tp_mem, tp_wb, tp_putD]; done)
    | exact one (fun x => by simp only [tp_advance, tp_mem, tp_wb, tp_putD]) h
    | (rw [Option.bind_eq_some_iff] at h
       obtain ⟨v, _, h⟩ := h
       exact one (fun x => by simp only [tp_advance, tp_mem, tp_wb, tp_putD]) h)

theorem putAll_tp (l : List (BitVec 64)) : ∀ (s : State) (a : BitVec 64), tpOf (putAll s a l) = tpOf s := by
  induction l with
  | nil => intro s a; rfl
  | cons v l ih => intro s a; unfold putAll; rw [ih, tp_mem]

theorem loadC_tp (cs : List Chunk) : ∀ {s t : State} {a : BitVec 64}, loadC s a cs = some t → tpOf t = tpOf s := by
  induction cs with
  | nil => intro s t a h; cases h; rfl
  | cons c cs ih =>
    intro s t a h
    unfold loadC at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    exact (ih h).trans rfl

theorem storeC_tp (cs : List Chunk) : ∀ {s t : State} {a : BitVec 64}, storeC s a cs = some t → tpOf t = tpOf s := by
  induction cs with
  | nil => intro s t a h; cases h; rfl
  | cons c cs ih =>
    intro s t a h
    unfold storeC at h
    split at h
    · exact (ih h).trans (tp_mem _ _ _ _)
    · cases h

theorem execVM_tp {s t : State} {m : VM} (h : execVM s m = some t) : tpOf t = tpOf s := by
  unfold execVM at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, wb⟩, _, h⟩ := h
  dsimp only at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨t', h, rfl⟩ := h
  rw [tp_advance]
  split at h
  · exact (storeC_tp _ h).trans (tp_wb _ _)
  · exact (loadC_tp _ h).trans (tp_wb _ _)

theorem execV_tp {s t : State} {v : V} (h : execV s v = some t) : tpOf t = tpOf s := by
  cases v with
  | mem m => exact execVM_tp h
  | st rs q rn off =>
    unfold execV at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
        exact putAll_tp _ _ _
      · cases h
  | ldq rt rn off =>
    unfold execV at h
    dsimp only at h
    split at h
    · cases h
    · rw [Option.bind_eq_some_iff] at h
      obtain ⟨lo, _, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨hi, _, rfl⟩ := h
      rfl
  | _ =>
    unfold execV at h
    cases h
    rfl

theorem setQs_tp (l : List (Reg × BitVec 128)) : ∀ s : State, tpOf (setQs s l) = tpOf s := by
  induction l with
  | nil => intro s; rfl
  | cons p l ih => intro s; exact (ih (putQ s p.1 p.2)).trans rfl

theorem execFan_tp {s t : State} {d : Fan} (h : execFan s d = some t) : tpOf t = tpOf s := by
  unfold execFan at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨t', h, rfl⟩ := h
  exact (setQs_tp _ _).trans (execVM_tp h)

theorem next_tp {s t : State} {w : BitVec 32} {i : Instr} (h : execInstr s w i = .next t) : tpOf t = tpOf s := by
  have := instr_tp s w i
  rw [h] at this
  exact this

theorem execAtom_tp {s t : State} {a : Atom} (h : execAtom s a = some t) : tpOf t = tpOf s := by
  cases a with
  | ld mw rt rn =>
    unfold execAtom at h
    dsimp only at h
    split at h
    · rename_i t' h1
      cases h
      exact next_tp h1
    · cases h
  | st mw rt rn =>
    unfold execAtom at h
    dsimp only at h
    split at h
    · rename_i t' h1
      cases h
      exact next_tp h1
    · cases h
  | stx mw rs rt rn =>
    unfold execAtom at h
    dsimp only at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨b, _, h⟩ := h
    split at h
    · split at h <;> cases h
      · rw [tp_advance, tp_gpr]
      · rw [tp_advance, tp_mem, tp_gpr]
    · cases h
  | rmw op mw rs rt rn =>
    unfold execAtom at h
    dsimp only at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨b, _, h⟩ := h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨o, _, rfl⟩ := h
    rw [tp_advance, tp_mem, tp_gpr]
  | cas mw rs rt rn =>
    unfold execAtom at h
    dsimp only at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨b, _, h⟩ := h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨o, _, rfl⟩ := h
    rw [tp_advance, tp_mem, tp_gpr]

theorem execX_tp {s t : State} {w : BitVec 32} (h : execX w s = some t) : tpOf t = tpOf s := by
  unfold execX at h
  split at h
  · exact execDM_tp h
  · split at h
    · exact execV_tp h
    · split at h
      · exact execFp_tp h
      · rw [Option.bind_eq_some_iff] at h
        obtain ⟨a, _, h⟩ := h
        exact execAny_tp h

theorem execY_tp {s t : State} {w : BitVec 32} (h : execY w s = some t) : tpOf t = tpOf s := by
  unfold execY at h
  split at h
  · rename_i t' h1
    cases h
    exact execX_tp h1
  · split at h
    · split at h
      · exact execAtom_tp h
      · rw [Option.bind_eq_some_iff] at h
        obtain ⟨d, _, h⟩ := h
        exact execFan_tp h
    · cases h

theorem stepAtom_tp {s t : State} (h : stepAtom s = some t) : tpOf t = tpOf s := by
  unfold stepAtom at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨w, _, h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨i, _, h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨a, _, h⟩ := h
  exact execAtom_tp h

end A64Run
