import A64Leaf.Pair
import X64Leaf.Sim.Pair

set_option autoImplicit false

namespace A64Leaf

open X64Leaf.Pairs (plainE plusE apart implied)
open X64Leaf.Sim.Pair (eval_plain eval_plus apart_ok implied_ok find_of_args)

theorem RunLen.le_of_lt {a b : RunLen} (h : a < b) : a ≤ b := by
  cases a <;> cases b <;> first
    | exact (h : False).elim
    | exact Nat.le_of_lt (h : _ < _)
    | trivial
    | exact ⟨h.1, Nat.le_of_lt h.2⟩

theorem eval_times (ρ : SymEnv) (x : BitVec 64) (k : Nat) : x * (1#64 <<< k) = x <<< k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat, Nat.one_mod_two_pow_eq_one.mpr (by decide : 0 < 64), Nat.one_mul]
  exact Nat.mul_mod_mod _ _ _

theorem eq_shift_w (a c z : BitVec 64) :
    ((evalSymBin .add .w a c).setWidth 32 == z.setWidth 32) =
      (a.setWidth 32 == (A64.State.maskWidth .w (z - c)).setWidth 32) := by
  have ha := a.isLt
  have hc := c.isLt
  have hz := z.isLt
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  simp only [evalSymBin, A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem eq_shift_x (a c z : BitVec 64) : (a + c == z) = (a == z - c) := by
  have ha := a.isLt
  have hc := c.isLt
  have hz := z.isLt
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem eq_mask (wd : A64.Width) (a z : BitVec 64) :
    evalSymCmp .eq wd a (A64.State.maskWidth wd z) = evalSymCmp .eq wd a z := by
  cases wd
  · simp only [evalSymCmp, A64.State.maskWidth]
    rw [show ((z.setWidth 32).setWidth 64).setWidth 32 = z.setWidth 32 from by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      omega]
  · rfl

theorem eval_eqArgs (ρ : SymEnv) (wd : A64.Width) (a b : SymExpr) :
    evalSymCmp .eq wd (evalSymExpr ρ (eqArgs wd a b).1) (evalSymExpr ρ (eqArgs wd a b).2) =
      evalSymCmp .eq wd (evalSymExpr ρ a) (evalSymExpr ρ b) := by
  unfold eqArgs
  split
  · split
    · split
      · rename_i h
        subst h
        rename_i wd' x c
        cases wd'
        · exact (eq_shift_w _ _ _).symm
        · exact (eq_shift_x _ _ _).symm
      · exact eq_mask _ _ _
    · exact eq_mask _ _ _
  · rfl

theorem ne_not (wd : A64.Width) (a b : BitVec 64) : evalSymCmp .ne wd a b = !evalSymCmp .eq wd a b := by
  cases wd <;> rfl

theorem eval_eqC (ρ : SymEnv) (op : SymCmp) (wd : A64.Width) (a b : SymExpr) :
    evalSymCond ρ (eqC op wd a b) = evalSymCond ρ (.cmp op wd a b) := by
  unfold eqC
  split
  · exact eval_eqArgs ρ wd a b
  · simp only [evalSymCond]
    rw [ne_not, ne_not, eval_eqArgs]
  · rfl

mutual

theorem eval_timesX (ρ : SymEnv) : ∀ e : SymExpr, evalSymExpr ρ (timesX e) = evalSymExpr ρ e
  | .const _ | .var _ => rfl
  | .bin op wd a b => by
    unfold timesX
    split
    · rename_i heq; cases heq
      simp only [evalSymExpr, eval_timesX ρ a]
      exact eval_times ρ _ _
    · rename_i heq; cases heq
      simp only [evalSymExpr, eval_timesX ρ a, eval_timesX ρ b]
    all_goals (rename_i heq; cases heq)
  | .un op wd a => by simp only [timesX, evalSymExpr]; rw [eval_timesX ρ a]
  | .extr wd a b lsb => by simp only [timesX, evalSymExpr]; rw [eval_timesX ρ a, eval_timesX ρ b]
  | .ite c t f => by simp only [timesX, evalSymExpr]; rw [eval_timesC ρ c, eval_timesX ρ t, eval_timesX ρ f]
  | .load mid mw s wd a => by simp only [timesX, evalSymExpr]; rw [eval_timesX ρ a]

theorem eval_timesC (ρ : SymEnv) : ∀ c : SymCond, evalSymCond ρ (timesC c) = evalSymCond ρ c
  | .tt | .ff => rfl
  | .cmp op wd a b => by unfold timesC; rw [eval_eqC]; simp only [evalSymCond, eval_timesX ρ a, eval_timesX ρ b]
  | .addOv wd a b => by simp only [timesC, evalSymCond]; rw [eval_timesX ρ a, eval_timesX ρ b]
  | .subOv wd a b => by simp only [timesC, evalSymCond]; rw [eval_timesX ρ a, eval_timesX ρ b]
  | .addCarry wd a b => by simp only [timesC, evalSymCond]; rw [eval_timesX ρ a, eval_timesX ρ b]
  | .subNoBorrow wd a b => by simp only [timesC, evalSymCond]; rw [eval_timesX ρ a, eval_timesX ρ b]
  | .mulOv s bits a b => by simp only [timesC, evalSymCond]; rw [eval_timesX ρ a, eval_timesX ρ b]
  | .bit wd e idx => by cases wd <;> simp only [timesC, evalSymCond, eval_timesX ρ e]
  | .not c => by simp only [timesC, evalSymCond]; rw [eval_timesC ρ c]
  | .and a b => by simp only [timesC, evalSymCond]; rw [eval_timesC ρ a, eval_timesC ρ b]
  | .or a b => by simp only [timesC, evalSymCond]; rw [eval_timesC ρ a, eval_timesC ρ b]

end

theorem eval_timesE {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) (e : SymExpr) :
    evalSymExpr ρ (timesE ci e) = evalSymExpr ρ e := by
  unfold timesE
  rw [eval_plain hci, eval_timesX, eval_plus hci]

theorem noPair_ok {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) {a b : SymCond} (ha : evalSymCond ρ a = true)
    (hb : evalSymCond ρ b = true) : noPair ci a b = false := by
  unfold noPair
  rw [apart_ok hci ha hb, apart_ok hci ((eval_timesC ρ a).trans ha) ((eval_timesC ρ b).trans hb)]
  rfl

theorem same_ok {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) {x y : SymExpr} (h : same ci x y = true) :
    evalSymExpr ρ x = evalSymExpr ρ y := by
  unfold same at h
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · rw [eq_of_beq h]
  · have := congrArg (evalSymExpr ρ) (eq_of_beq h)
    rwa [eval_plain hci, eval_plain hci] at this
  · have := congrArg (evalSymExpr ρ) (eq_of_beq h)
    rwa [eval_plus hci, eval_plus hci] at this
  · have := congrArg (evalSymExpr ρ) (eq_of_beq h)
    rwa [eval_timesE hci, eval_timesE hci] at this

theorem zext_low {n : Nat} (hn : n < 64) {a b : BitVec 64} (h : zextBv n a = zextBv n b) : a.setWidth n = b.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := congrArg (·.getLsbD i) h
  simpa [zextBv, BitVec.getLsbD_setWidth, hi, show i < 64 by omega, show ¬ 64 ≤ n by omega] using hb

theorem apply_low {ρ : SymEnv} {m : BitVec 64 → Option (BitVec 8)} {mw : A64.MemWidth} {a : BitVec 64} {x y : SymExpr}
    (h : evalSymExpr ρ (lowBitsOf mw x) = evalSymExpr ρ (lowBitsOf mw y)) :
    applyMemWrite m mw a (evalSymExpr ρ x) = applyMemWrite m mw a (evalSymExpr ρ y) := by
  cases mw with
  | x => exact congrArg _ h
  | w => simp only [applyMemWrite]; rw [zext_low (n := 32) (by decide) h]
  | h => simp only [applyMemWrite]; rw [zext_low (n := 16) (by decide) h]
  | b => simp only [applyMemWrite]; rw [zext_low (n := 8) (by decide) h]

structure WriteSame (ρ : SymEnv) (w w' : SymWrite) : Prop where
  mw : w'.mw = w.mw
  space : w'.space = w.space
  addr : evalSymExpr ρ w'.addr = evalSymExpr ρ w.addr
  val : ∀ m a, applyMemWrite m w'.mw a (evalSymExpr ρ w'.val) = applyMemWrite m w.mw a (evalSymExpr ρ w.val)

theorem alignWrite_ok {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) (a w : SymWrite) :
    WriteSame ρ w (alignWrite ci a w) := by
  unfold alignWrite
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨rfl, rfl, same_ok hci h.1.2, fun m x => apply_low (same_ok hci h.2)⟩
  · exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem alignWrites_len {ci : Canons} : ∀ (as ws : List SymWrite), (alignWrites ci as ws).length = ws.length
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | _ :: as, _ :: ws => congrArg (· + 1) (alignWrites_len as ws)

theorem alignWrites_at {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) : ∀ (as ws : List SymWrite) (k : Nat)
    (h : k < ws.length) (h' : k < (alignWrites ci as ws).length), WriteSame ρ ws[k] (alignWrites ci as ws)[k]
  | [], [], _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, h, _ => absurd h (Nat.not_lt_zero _)
  | [], _ :: _, _, _, _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | a :: _, w :: _, 0, _, _ => alignWrite_ok hci a w
  | _ :: as, _ :: ws, k + 1, h, h' =>
    alignWrites_at hci as ws k (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')

theorem alignWrites_mem {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) {as ws : List SymWrite} {w' : SymWrite}
    (h : w' ∈ alignWrites ci as ws) : ∃ w ∈ ws, WriteSame ρ w w' := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  have hk' : k < ws.length := by rwa [alignWrites_len] at hk
  exact ⟨ws[k], List.getElem_mem hk', alignWrites_at hci as ws k hk' hk⟩

theorem alignReads_mem {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) {as rs : List SymRead} {r' : SymRead}
    (h : r' ∈ alignReads ci as rs) :
    ∃ r ∈ rs, r'.memId = r.memId ∧ r'.mw = r.mw ∧ evalSymExpr ρ r'.addr = evalSymExpr ρ r.addr := by
  rcases List.mem_append.mp h with h | h
  · exact ⟨r', h, rfl, rfl, rfl⟩
  · obtain ⟨r, hr, he⟩ := List.any_eq_true.mp (List.mem_filter.mp h).2
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact ⟨r, hr, he.1.1, he.1.2, same_ok hci he.2⟩

theorem align_step {L : Layout} {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) {as ws : List SymWrite}
    {ars rs : List SymRead} (h : MemIrStepOk L ρ ws rs) :
    MemIrStepOk L ρ (alignWrites ci as ws) (alignReads ci ars rs) := by
  have hl := alignWrites_len (ci := ci) as ws
  have hat : ∀ k, k < ws.length → ∀ h1 : ws.length - 1 - k < ws.length,
      ∀ h2 : (alignWrites ci as ws).length - 1 - k < (alignWrites ci as ws).length,
      WriteSame ρ ws[ws.length - 1 - k] (alignWrites ci as ws)[(alignWrites ci as ws).length - 1 - k] := by
    intro k _ h1 h2
    have := alignWrites_at hci as ws (ws.length - 1 - k) h1 (by rw [hl]; exact h1)
    simpa only [hl] using this
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun k hk => ?_, fun k hk j hj => ?_, fun k hk j hj => ?_, fun r hr j hj => ?_, h5⟩
  · have hk' : k < ws.length := by rwa [hl] at hk
    have hs := hat k hk' (by omega) (by omega)
    dsimp only
    rw [h1 k hk', hs.addr, hs.val]
  · have hk' : k < ws.length := by rwa [hl] at hk
    have hs := hat k hk' (by omega) (by omega)
    rw [hs.addr]
    exact h2 k hk' j (by rw [← hs.mw]; exact hj)
  · have hk' : k < ws.length := by rwa [hl] at hk
    have hs := hat k hk' (by omega) (by omega)
    rw [hs.addr]
    exact h3 k hk' j (by rw [← hs.mw]; exact hj)
  · obtain ⟨r0, hr0, hm, hw, ha⟩ := alignReads_mem hci hr
    rw [ha, hm]
    exact h4 r0 hr0 j (by rw [← hw]; exact hj)

theorem align_code {c : Code} {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) {as ws : List SymWrite}
    (h : IrWritesCodeDisj c ρ ws) : IrWritesCodeDisj c ρ (alignWrites ci as ws) := by
  intro w' hw' j hj i hi
  obtain ⟨w, hw, hs⟩ := alignWrites_mem hci hw'
  rw [hs.addr]
  exact h w hw j (by rw [← hs.mw]; exact hj) i hi

theorem align_frame {L : Layout} {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) {as rs : List SymRead}
    (h : IrReadsFrameDisj L ρ rs) : IrReadsFrameDisj L ρ (alignReads ci as rs) := by
  intro r' hr' j hj
  obtain ⟨r, hr, _, hw, ha⟩ := alignReads_mem hci hr'
  rw [ha]
  exact h r hr j (by rw [← hw]; exact hj)

theorem align_all {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) {as ws : List SymWrite}
    (h : ∀ w ∈ ws, w.space = .irMem) : ∀ w ∈ alignWrites ci as ws, w.space = .irMem := by
  intro w' hw'
  obtain ⟨w, hw, hs⟩ := alignWrites_mem hci hw'
  rw [hs.space]
  exact h w hw

theorem alignExpr_ok {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) {path : SymCond} (hp : evalSymCond ρ path = true)
    (a : Option SymExpr) (e : SymExpr) : evalSymExpr ρ (alignExpr ci path a e) = evalSymExpr ρ e := by
  unfold alignExpr
  split
  · split
    · rename_i h
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact (same_ok hci h).symm
      · have := same_ok hci h
        rw [X64Leaf.Sim.Pair.eval_pick hci hp, X64Leaf.Sim.Pair.eval_pick hci hp] at this
        exact this.symm
    · rfl
  · rfl

structure AlignLogs (L : Layout) (c : Code) (ρ : SymEnv) (n : Nat) (io : IrSymOutcome) : Prop where
  step : MemIrStepOk L ρ io.writes io.reads
  all : ∀ w ∈ io.writes, w.space = .irMem
  code : IrWritesCodeDisj c ρ io.writes
  reads : IrReadsFrameDisj L ρ io.reads
  len : io.writes.length = n

theorem align_logs {L : Layout} {c : Code} {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) {fm : FrameMode}
    {ao : A64Outcome} {io : IrSymOutcome} (hs : MemIrStepOk L ρ io.writes io.reads)
    (ha : ∀ w ∈ io.writes, w.space = .irMem) (hc : IrWritesCodeDisj c ρ io.writes)
    (hr : IrReadsFrameDisj L ρ io.reads) : AlignLogs L c ρ io.writes.length (align ci fm ao io) :=
  ⟨align_step hci hs, align_all hci ha, align_code hci hc, align_frame hci hr, alignWrites_len _ _⟩

theorem align_ret {T : Ir.Types} {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) {fm : FrameMode}
    {ao : A64Outcome} {io : IrSymOutcome} {val : Option (Ir.Ty × SymExpr)} {v : Option Ir.Val}
    (hp : evalSymCond ρ (simpAnd ao.cond io.cond) = true) (h : io.end_ = .ret val)
    (hv : match val, v with
      | none, none => True
      | some (t, e), some x => ValRep T t x (evalSymExpr ρ e)
      | _, _ => False) :
    ∃ val', (align ci fm ao io).end_ = .ret val' ∧ val'.map Prod.fst = val.map Prod.fst ∧
      match val', v with
      | none, none => True
      | some (t, e), some x => ValRep T t x (evalSymExpr ρ e)
      | _, _ => False := by
  cases val with
  | none =>
    refine ⟨none, by simp only [align, h, alignEnd], rfl, ?_⟩
    cases v with
    | none => trivial
    | some x => exact hv
  | some p =>
    obtain ⟨t, e⟩ := p
    refine ⟨some (t, alignExpr ci (simpAnd ao.cond io.cond) (some (ao.state.readGpr 0#5 .x)) e), by simp only [align, h, alignEnd], rfl, ?_⟩
    cases v with
    | none => exact hv
    | some x =>
      dsimp only at hv ⊢
      rw [alignExpr_ok hci hp]
      exact hv

theorem align_jump {T : Ir.Types} {ρ : SymEnv} {ci : Canons} (hci : CanonIntsOk ρ ci) {fm : FrameMode}
    {ao : A64Outcome} {io : IrSymOutcome} {t : Ir.Bid} {args : List (Ir.Vid × Ir.Ty × SymExpr)} {e : Ir.Env}
    (hc : evalSymCond ρ (simpAnd ao.cond io.cond) = true)
    (h : io.end_ = .jump t args) (hv : ∀ p ∈ args, ∃ v, e[p.1]? = some v ∧ ValRep T p.2.1 v (evalSymExpr ρ p.2.2)) :
    ∃ args', (align ci fm ao io).end_ = .jump t args' ∧
      ∀ p ∈ args', ∃ v, e[p.1]? = some v ∧ ValRep T p.2.1 v (evalSymExpr ρ p.2.2) := by
  cases ho : ao.end_ with
  | atCut cs =>
    refine ⟨args.map (alignArg ci (simpAnd ao.cond io.cond) fm ao.state cs), by simp only [align, h, alignEnd, ho], fun p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, h1, h2⟩ := hv q hq
    refine ⟨v, h1, ?_⟩
    simp only [alignArg, alignExpr_ok hci hc]
    exact h2
  | _ => exact ⟨args, by simp only [align, h, alignEnd, ho], hv⟩

theorem align_trap {ci : Canons} {fm : FrameMode} {ao : A64Outcome} {io : IrSymOutcome} {k : Ir.TrapKind}
    {site : Option Nat} (h : io.end_ = .trap k site) : (align ci fm ao io).end_ = .trap k site := by
  simp only [align, h, alignEnd]

theorem aim_end (r : A64.Reg) (ao : A64Outcome) : (aim r ao).end_ = ao.end_ := by
  unfold aim
  cases h : ao.end_ <;> simp [h]

theorem aim_cond (r : A64.Reg) (ao : A64Outcome) : (aim r ao).cond = ao.cond := by
  unfold aim
  cases h : ao.end_ <;> rfl

theorem aim_other {r : A64.Reg} {ao : A64Outcome} (h : ao.end_ ≠ .ret) : aim r ao = ao := by
  unfold aim
  cases h1 : ao.end_ with
  | ret => exact absurd h1 h
  | _ => rfl

theorem aim_ret {r : A64.Reg} {ao : A64Outcome} (h : ao.end_ = .ret) :
    aim r ao = { ao with state := { ao.state with regs := fun i => if i.val = 0 then ao.state.readGpr r .x else ao.state.regs i } } := by
  unfold aim
  rw [h]

theorem pair_ends {M : Ir.Module} {fm : FrameMode} {regs : Fin 31 → SymExpr} {ci : Canons}
    {blk : Ir.Bid} {setup : Bool} {ao : A64Outcome} {io : IrSymOutcome} {ρ : SymEnv}
    (hmp : checkMatchPair M fm spVarId fpVarId regs ci blk setup ao io = .ok ())
    (hao_cond : evalSymCond ρ ao.cond = true) (hi_cond : evalSymCond ρ io.cond = true) (h : ao.end_ = .ret) :
    ∃ v, io.end_ = .ret v := by
  obtain ⟨hsteps_pos, hwr, hrd_c⟩ := checkMatchPair_sound_aux hmp ρ hao_cond hi_cond
  unfold checkMatchPair at hmp
  have hboth : evalSymCond ρ (normCond (simpAnd ao.cond io.cond)) = true := by
    rw [eval_normCond, eval_simpAnd, hao_cond, hi_cond]; rfl
  have hnu : unsat (normCond (simpAnd ao.cond io.cond)) = false := by
    cases hu : unsat (normCond (simpAnd ao.cond io.cond)) with
    | false => rfl
    | true => have := unsat_sound _ hu ρ; rw [hboth] at this; cases this
  have hstne : (ao.steps == 0) = false := by
    cases hst0 : ao.steps with | zero => simp [hst0] at hsteps_pos | succ _ => rfl
  simp only [hnu, Bool.false_eq_true, ite_false, hstne, hwr, hrd_c, Bool.not_true,
    Bind.bind, Except.bind, h] at hmp
  cases he : io.end_ with
  | ret v => exact ⟨v, rfl⟩
  | _ => rw [he] at hmp; cases hmp

theorem checkPair_parts {M : Ir.Module} {fm : FrameMode} {regs : Fin 31 → SymExpr} {tbl : Known} {ci : Canons}
    {blk : Ir.Bid} {setup : Bool} {ao : A64Outcome} {io : IrSymOutcome} {ρ : SymEnv}
    (h : checkPair M fm regs tbl ci blk setup ao io = .ok ()) (hci : CanonIntsOk ρ ci)
    (ha : evalSymCond ρ ao.cond = true) (hi : evalSymCond ρ io.cond = true) (hu : io.end_ ≠ .unreachable) :
    checkMatchPair M fm spVarId fpVarId regs ci blk setup (aim tbl.ret ao) (align ci fm (aim tbl.ret ao) io) = .ok () ∧
      factsHere tbl ci blk ao io = .ok () ∧ heldHere tbl blk ao = .ok () := by
  unfold checkPair at h
  rw [ite_eq_right hu, ite_eq_right (by rw [noPair_ok hci ha hi]; exact Bool.false_ne_true)] at h
  cases hm : checkMatchPair M fm 10000 10001 regs ci blk setup (aim tbl.ret ao) (align ci fm (aim tbl.ret ao) io) with
  | error e => rw [hm] at h; cases h
  | ok u =>
    rw [hm] at h
    dsimp only at h
    cases hf : factsHere tbl ci blk ao io with
    | error e => rw [hf] at h; cases h
    | ok u => rw [hf] at h; exact ⟨hm, rfl, h⟩

theorem checkPair_going {M : Ir.Module} {fm : FrameMode} {regs : Fin 31 → SymExpr} {tbl : Known} {ci : Canons}
    {blk : Ir.Bid} {setup : Bool} {ao : A64Outcome} {io : IrSymOutcome} {ρ : SymEnv}
    (h : checkPair M fm regs tbl ci blk setup ao io = .ok ()) (hci : CanonIntsOk ρ ci)
    (ha : evalSymCond ρ ao.cond = true) (hi : evalSymCond ρ io.cond = true) (hu : io.end_ ≠ .unreachable)
    (hr : ∀ v, (align ci fm (aim tbl.ret ao) io).end_ ≠ .ret v) :
    checkMatchPair M fm spVarId fpVarId regs ci blk setup ao (align ci fm ao io) = .ok () ∧
      factsHere tbl ci blk ao io = .ok () ∧ heldHere tbl blk ao = .ok () := by
  obtain ⟨h1, h2, h3⟩ := checkPair_parts h hci ha hi hu
  have hne : ao.end_ ≠ .ret := fun he => by
    obtain ⟨v, hv⟩ := pair_ends (ρ := ρ) h1 (by rw [aim_cond]; exact ha) hi (by rw [aim_end]; exact he)
    exact hr v hv
  rw [aim_other hne] at h1
  exact ⟨h1, h2, h3⟩

theorem held_here {tbl : Known} {blk : Ir.Bid} {ao : A64Outcome} {cs : CutSpec} {ρ : SymEnv} {a : A64.State}
    (h : heldHere tbl blk ao = .ok ()) (hao : ao.end_ = .atCut cs)
    (hr : ∀ i : Fin 31, a.gprs i = evalSymExpr ρ (ao.state.regs i)) : RegsHold (heldAt tbl cs.blk) a := by
  unfold heldHere at h
  rw [hao] at h
  dsimp only at h
  split at h
  · rename_i hall
    intro p hp
    rw [hr p.1, eq_of_beq (List.all_eq_true.mp hall p hp)]
    rfl
  · cases h

theorem facts_here {T : Ir.Types} {tbl : Known} {ci : Canons} {blk : Ir.Bid} {ao : A64Outcome} {io : IrSymOutcome}
    {ρ : SymEnv} {cs : CutSpec} {t : Ir.Bid} {args : List (Ir.Vid × Ir.Ty × SymExpr)} {e : Ir.Env}
    (h : factsHere tbl ci blk ao io = .ok ()) (hci : CanonIntsOk ρ ci) (ha : evalSymCond ρ ao.cond = true)
    (hi : evalSymCond ρ io.cond = true) (hao : ao.end_ = .atCut cs) (hio : io.end_ = .jump t args)
    (hv : ∀ p ∈ args, ∃ v, e[p.1]? = some v ∧ ValRep T p.2.1 v (evalSymExpr ρ p.2.2)) :
    FactsHold (factsAt tbl cs.blk) e := by
  unfold factsHere at h
  rw [hao, hio] at h
  dsimp only at h
  split at h
  · rename_i hall
    intro φ hφ
    have hp : evalSymCond ρ (simpAnd ao.cond io.cond) = true := by rw [eval_simpAnd, ha, hi]; rfl
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hall φ hφ) with h | h
    · exact implied_ok hci hp (find_of_args hv) h
    · exact implied_ok hci ((eval_timesC ρ _).trans hp) (find_of_args hv) h
  · cases h

theorem follow_ok {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blocks : Array Ir.Block} {L : Layout} {c : Code}
    {aTpl : A64.State} {nn : List Nat} {goals : List Ir.Bid} {endOut : Ir.End → Prop} {n : RunLen} {ρ0 : SymEnv}
    (hLOk : L.Ok c)
    (hbo : ∀ (bi : Nat) (b' : Ir.Block), blocks[bi]? = some b' →
      (b'.params.map Prod.fst).Nodup ∧
      (∀ p ∈ b'.params, isScalarTy M.tab.types p.2 = true) ∧
      (∀ inst ∈ b'.insts.toList,
        inst.op ≠ .slot ∧
        (inst.op ≠ .total .mulWide → match inst.ty with | some t => isScalarTy M.tab.types t = true | none => True) ∧
        (∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)))
    (hblocks_eq : ∀ bi, blocks[bi]? = M.block? f bi) (hnw : ∀ w, ¬ endOut (.wrong w)) (hnn : NonNegVarsOk ρ0 nn)
    (hhv : homeOf M = L.homeVar) :
    ∀ (k : Nat) (io : IrSymOutcome), IrSymRunRes W M f L c aTpl ρ0 0 n endOut io →
      ∃ o ∈ follow M f blocks nn goals k io, IrSymRunRes W M f L c aTpl ρ0 0 n endOut o := by
  intro k
  induction k with
  | zero => exact fun io h => ⟨io, List.mem_singleton_self _, h⟩
  | succ k ih =>
    intro io h
    have here : ∃ o ∈ [io], IrSymRunRes W M f L c aTpl ρ0 0 n endOut o := ⟨io, List.mem_singleton_self _, h⟩
    unfold follow
    cases hio : io.end_ with
    | jump t args =>
      dsimp only
      split
      · exact here
      cases hb : blocks[t]? with
      | none => exact here
      | some b =>
        dsimp only
        cases hr : runIrInsts M f t blocks nn b.insts.toList 0 args io.cond io.writes io.reads io.writes.length with
        | error e => exact here
        | ok outs =>
          dsimp only
          cases h with
          | jump ρ' t' args' e' m' hv hs hm hc hi ha hru hst hall hcd hrd hmid hmO hd hcm hag hle =>
            rw [hio] at hi
            cases hi
            obtain ⟨n', hlt, hn'⟩ := hru
            obtain ⟨o, ho, hres⟩ := runIrInsts_sound hLOk.codeOk hbo hblocks_eq hb hnw hhv b.insts.toList 0 e' m' args ρ' io.cond
              io.writes io.reads io.writes.length n' outs List.drop_zero hr (find_of_args ha) hle.args
              (fun id hid => by rw [hv]; exact hnn id hid) hc hle.cond hle.writes hle.reads hst hcd hrd hmO hd hcm hag hn'
            have hsat : unsat o.cond = false := by
              cases hu : unsat o.cond with
              | false => rfl
              | true =>
                exfalso
                cases hres with
                | ret ρ _ _ _ _ _ _ hc => rw [unsat_sound _ hu ρ] at hc; cases hc
                | jump ρ _ _ _ _ _ _ _ hc => rw [unsat_sound _ hu ρ] at hc; cases hc
                | trap ρ _ _ _ _ _ _ hc => rw [unsat_sound _ hu ρ] at hc; cases hc
                | wrong w hw => exact hnw w hw
            obtain ⟨o', ho', h'⟩ := ih o (hres.mono_mem (Nat.zero_le _) (RunLen.le_of_lt hlt) hv hs hm)
            exact ⟨o', List.mem_flatMap.mpr ⟨o, List.mem_filter.mpr ⟨ho, by rw [hsat]; rfl⟩, ho'⟩, h'⟩
          | ret _ _ _ _ _ _ _ _ hi => rw [hio] at hi; cases hi
          | trap _ _ _ _ _ _ _ _ hi => rw [hio] at hi; cases hi
          | wrong w hw => exact absurd hw (hnw w)
    | _ => exact here

theorem runIrPaths_ok {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid} {blocks : Array Ir.Block} {L : Layout}
    {c : Code} {aTpl : A64.State} {b : Ir.Block} {nn : List Nat} {cuts : List CutSpec} {endOut : Ir.End → Prop}
    {n : RunLen} {ρ : SymEnv} {irEnv : Ir.Env} {m : Ir.Mem} {env : List (Ir.Vid × Ir.Ty × SymExpr)}
    {outs : List IrSymOutcome} (hLOk : L.Ok c)
    (hbo : ∀ (bi : Nat) (b' : Ir.Block), blocks[bi]? = some b' →
      (b'.params.map Prod.fst).Nodup ∧
      (∀ p ∈ b'.params, isScalarTy M.tab.types p.2 = true) ∧
      (∀ inst ∈ b'.insts.toList,
        inst.op ≠ .slot ∧
        (inst.op ≠ .total .mulWide → match inst.ty with | some t => isScalarTy M.tab.types t = true | none => True) ∧
        (∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)))
    (hblocks_eq : ∀ bi, blocks[bi]? = M.block? f bi) (hb : blocks[blk]? = some b) (hnw : ∀ w, ¬ endOut (.wrong w))
    (hrun : runIrPaths M f cuts blocks nn blk b.insts.toList env = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv env) (hle : IrEnvMemLe 0 env) (hnn : NonNegVarsOk ρ nn)
    (hmOk : m.Ok) (hdisj : DisjointMem L m) (hcmt : CodeMatchesText c m)
    (hagree : MemAgree m { aTpl with mem := ρ.memAt 0 })
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, 0, irEnv, [], .none⟩], m⟩ endOut)
    (hthr : Homes L ρ.vars) (hhv : homeOf M = L.homeVar) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ 0 n endOut io := by
  unfold runIrPaths at hrun
  cases hr : runIrInsts M f blk blocks nn b.insts.toList 0 env .tt [] [] 0 with
  | error e => rw [hr] at hrun; cases hrun
  | ok os =>
    rw [hr] at hrun
    simp only [Except.ok.injEq] at hrun
    subst hrun
    obtain ⟨io, hio, hres⟩ := runIrInsts_sound hLOk.codeOk hbo hblocks_eq hb hnw hhv b.insts.toList 0 irEnv m env ρ .tt [] [] 0 n os
      List.drop_zero hr henv hle hnn rfl ⟨.tt, trivial, fun _ => rfl⟩
      ⟨rfl, fun _ h => nomatch h⟩ (fun _ h => nomatch h)
      ⟨fun _ hk => by simp at hk, fun _ hk => by simp at hk, fun _ hk => by simp at hk, (fun _ h => nomatch h), hthr⟩
      (fun _ h => nomatch h) (fun _ h => nomatch h)
      hmOk hdisj hcmt hagree hEnds
    obtain ⟨o, ho, h⟩ := follow_ok hLOk hbo hblocks_eq hnw hnn hhv 16 io hres
    exact ⟨o, List.mem_flatMap.mpr ⟨io, hio, ho⟩, h⟩

end A64Leaf
