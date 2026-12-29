import A64Leaf.Leaf
import A64Leaf.PairSound

set_option autoImplicit false

namespace A64Leaf

private theorem forIn_pair_ok' {α β : Type} (xs : List α) (ys : List β) (f : α → β → Except Refusal Unit)
    (g : α → PUnit → Except Refusal (ForInStep PUnit))
    (hfor : forIn (m := Except Refusal) xs PUnit.unit g = Except.ok PUnit.unit)
    (hg : ∀ x s, ∃ (gi : β → PUnit → Except Refusal (ForInStep PUnit)),
      g x s = Except.casesOn (forIn (m := Except Refusal) ys PUnit.unit gi) Except.error (fun _ => Except.ok (ForInStep.yield PUnit.unit)) ∧
      ∀ y t, gi y t = Except.casesOn (f x y) Except.error (fun _ => Except.ok (ForInStep.yield PUnit.unit))) :
    ∀ x ∈ xs, ∀ y ∈ ys, f x y = .ok () := by
  induction xs with
  | nil => exact fun _ hx => nomatch hx
  | cons x xs ih =>
    rw [List.forIn_cons] at hfor
    obtain ⟨gi, hgx, hgi⟩ := hg x PUnit.unit
    rw [hgx] at hfor
    cases hf : forIn (m := Except Refusal) ys PUnit.unit gi with
    | error e => rw [hf] at hfor; simp only [Bind.bind, Except.bind] at hfor; cases hfor
    | ok u =>
      cases u; rw [hf] at hfor; simp only [Bind.bind, Except.bind] at hfor
      intro a ha b hb
      cases ha with
      | head => exact forIn_unit_ok' ys (f x) gi hgi hf b hb
      | tail _ hm => exact ih hfor a hm b hb

theorem checkBlock_init_extract {cfg : CheckConfig} {M : Ir.Module} {f : Ir.FnId} {c : Code}
    {tenv : TrapEnv} {fm : FrameMode} {cuts : List CutSpec} {blocks : Array Ir.Block}
    {afterFramePc : BitVec 64} {b0HasSetup : Bool} {tbl : Known} {cs : CutSpec}
    (hOk : checkBlock cfg M f c tenv fm cuts blocks afterFramePc b0HasSetup tbl cs = .ok ()) :
    ∃ (b : Ir.Block) (ss0 : SymState) (irOuts : List IrSymOutcome) (a64Outs : List A64Outcome),
      blocks[cs.blk]? = some b ∧
      (savedOk fm spVarId fpVarId cs = true ∧ homeKept M cs = true) ∧
      let accF := cs.bindings.foldl (cutInitStep M.tab.types)
        { irEnv := [], nonNegVars := [], canonInts := [], nextVar := 40000 }
      let initSpExpr : SymExpr := match fm with
        | .frameless => .var spVarId
        | .leafFrame locals hls => symAddrOffset (.var spVarId) (BitVec.ofInt 64 (-(16 + locals : Nat)))
      let initRegs : Fin 31 → SymExpr := match fm with
        | .leafFrame _ _ => fun i =>
            if i.val == 29 then .var fpVarId
            else if i.val == 30 then .var lrCurVarId
            else baseReg i
        | .frameless => baseReg
      let ssInit : SymState := {
        regs := initRegs
        sp := initSpExpr
        pc := cs.pc
        flags := { n := .cmp .ne .x (.var 30000) (.const 0#64)
                   z := .cmp .ne .x (.var 30001) (.const 0#64)
                   c := .cmp .ne .x (.var 30002) (.const 0#64)
                   v := .cmp .ne .x (.var 30003) (.const 0#64) }
        memId := 0, writes := startWrites fm spVarId fpVarId cs, reads := [], path := .tt, steps := 0
      }
      ((∀ locals hls, cs.blk = 0 → fm = .leafFrame locals hls →
          if afterFramePc == cs.pc then ss0 = ssInit
          else ∃ sPost,
            runPrologueSpills c fm spVarId fpVarId baseReg cs.pc 16 { ssInit with pc := afterFramePc } = .ok sPost ∧
            ss0 = { sPost with steps := 0, reads := [] }) ∧
       ((cs.blk ≠ 0 ∨ fm = .frameless) → ss0 = ssInit)) ∧
      runIrPaths M f cuts blocks accF.nonNegVars cs.blk b.insts.toList accF.irEnv = .ok irOuts ∧
      runA64Paths cfg c tenv fm spVarId fpVarId (entryReg cs.saved) cuts cs.blk cfg.maxBlockSteps
        { ss0 with path := Facts.startPath accF.irEnv (factsAt tbl cs.blk), regs := withHeld (heldAt tbl cs.blk) ss0.regs } true = .ok a64Outs ∧
      ∀ ao ∈ a64Outs, ∀ io ∈ irOuts,
        checkPair M fm (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io = .ok () := by
  unfold checkBlock at hOk
  dsimp (config := { zeta := true, zetaHave := true }) only at hOk
  split at hOk
  · rename_i b hb
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
    cases hsv : (savedOk fm 10000 10001 cs && homeKept M cs) with
    | false => simp only [hsv, Bool.not_false, ite_true] at hOk; cases hOk
    | true =>
    simp only [hsv, Bool.not_true, Bool.false_eq_true, ite_false] at hOk
    have hfor_eq : ∀ (bs : List CutBinding) (acc : CutInitAcc)
        (g : CutBinding → (List (Ir.Vid × Ir.Ty × SymExpr) × List Nat × List (Nat × Bool × Nat) × Nat) →
          Except Refusal (ForInStep (List (Ir.Vid × Ir.Ty × SymExpr) × List Nat × List (Nat × Bool × Nat) × Nat))),
        (∀ bind r,
          let f := cutInitStep M.tab.types { irEnv := r.1, nonNegVars := r.2.1, canonInts := r.2.2.1, nextVar := r.2.2.2 } bind
          g bind r = .ok (ForInStep.yield (f.irEnv, f.nonNegVars, f.canonInts, f.nextVar))) →
        forIn (m := Except Refusal) bs (acc.irEnv, acc.nonNegVars, acc.canonInts, acc.nextVar) g =
        let f := bs.foldl (cutInitStep M.tab.types) acc
        .ok (f.irEnv, f.nonNegVars, f.canonInts, f.nextVar) := by
      intro bs
      induction bs with
      | nil => intro acc g _; rfl
      | cons bind bs ih =>
        intro acc g hg
        rw [List.forIn_cons, hg bind (acc.irEnv, acc.nonNegVars, acc.canonInts, acc.nextVar)]
        dsimp only [Bind.bind, Except.bind, List.foldl_cons]
        exact ih (cutInitStep M.tab.types acc bind) g hg
    rw [hfor_eq cs.bindings { irEnv := [], nonNegVars := [], canonInts := [], nextVar := 40000 } _ (fun bind r => by
      unfold cutInitStep
      dsimp only [Pure.pure, Except.pure, Bind.bind, Except.bind, spVarId, fpVarId, lrCurVarId, baseReg]
      cases hpl : bind.place with
      | const v => rfl
      | addr off total => rfl
      | slotSp off sz =>
        cases bind.mode with
        | lowBits => rfl
        | canon =>
          cases M.tab.types.key bind.ty with
          | int s bw => cases s <;> (dsimp only; split <;> rfl)
          | bool => rfl
          | char => rfl
          | _ => rfl
      | reg rg =>
        dsimp only
        by_cases hlt : rg.toNat < 31
        · rw [dite_eq_left hlt]; dsimp only
          cases bind.mode with
          | lowBits => rfl
          | canon =>
            cases M.tab.types.key bind.ty with
            | int s bw => cases s <;> (dsimp only; split <;> rfl)
            | bool => rfl
            | char => rfl
            | _ => rfl
        · rw [dite_eq_right hlt]; dsimp only
          cases bind.mode with
          | lowBits => rfl
          | canon =>
            cases M.tab.types.key bind.ty with
            | int s bw => cases s <;> (dsimp only; split <;> rfl)
            | bool => rfl
            | char => rfl
            | _ => rfl)] at hOk
    dsimp (config := { zeta := true, zetaHave := true }) only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
    generalize haccF : cs.bindings.foldl (cutInitStep M.tab.types)
      { irEnv := [], nonNegVars := [], canonInts := [], nextVar := 40000 } = accF at hOk ⊢
    cases h : runIrPaths M f cuts blocks accF.nonNegVars cs.blk b.insts.toList accF.irEnv with
    | error e =>
      cases fm with
      | frameless =>
        cases h0 : (cs.blk == 0) <;> simp only [h0, h] at hOk <;> cases hOk
      | leafFrame locals hls =>
        cases h0 : (cs.blk == 0) with
        | false => simp only [h0, h] at hOk; cases hOk
        | true =>
          simp only [h0] at hOk
          by_cases hpc : (afterFramePc == cs.pc) = true
          · simp only [hpc, ite_true, h] at hOk; cases hOk
          · simp only [hpc, ite_false] at hOk
            cases hp : runPrologueSpills c (FrameMode.leafFrame locals hls) 10000 10001 (fun i : Fin 31 => SymExpr.var (20000 + i.val)) cs.pc 16
              { regs := fun i : Fin 31 => if (i.val == 29) = true then SymExpr.var 10001 else if (i.val == 30) = true then SymExpr.var 10002 else SymExpr.var (20000 + i.val)
                sp := symAddrOffset (SymExpr.var 10000) (BitVec.ofInt 64 (-(16 + locals : Nat)))
                pc := afterFramePc
                flags := { n := .cmp .ne .x (.var 30000) (.const 0#64)
                           z := .cmp .ne .x (.var 30001) (.const 0#64)
                           c := .cmp .ne .x (.var 30002) (.const 0#64)
                           v := .cmp .ne .x (.var 30003) (.const 0#64) }
                memId := 0, writes := startWrites (FrameMode.leafFrame locals hls) 10000 10001 cs, reads := [], path := .tt, steps := 0 } with
            | error e2 => rw [hp] at hOk; cases hOk
            | ok sPost => rw [hp] at hOk; simp only [h] at hOk; cases hOk
    | ok irOuts =>
      cases fm with
      | frameless =>
        cases h0 : (cs.blk == 0) <;> simp only [h0, h] at hOk ⊢
        · split at hOk
          · cases hOk
          · rename_i a64Outs ha64
            split at hOk
            · cases hOk
            · split at hOk
              · cases hOk
              · rename_i u hfa; cases u
                exact ⟨b, _, irOuts, a64Outs, hb, (Bool.and_eq_true _ _).mp hsv,
                  ⟨(fun _ _ _ hf => nomatch hf), (fun _ => rfl)⟩, h, ha64,
                  forIn_pair_ok' a64Outs irOuts
                    (fun ao io => checkPair M FrameMode.frameless (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io) _ hfa
                    (fun ao _ => ⟨_, by dsimp only; cases forIn (m := Except Refusal) irOuts PUnit.unit _ <;> rfl,
                      fun io _ => by dsimp only [spVarId, fpVarId]; cases hcmp : checkPair M FrameMode.frameless (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io <;> simp only [hcmp]⟩)⟩
        · split at hOk
          · cases hOk
          · rename_i a64Outs ha64
            split at hOk
            · cases hOk
            · split at hOk
              · cases hOk
              · rename_i u hfa; cases u
                exact ⟨b, _, irOuts, a64Outs, hb, (Bool.and_eq_true _ _).mp hsv,
                  ⟨(fun _ _ _ hf => nomatch hf), (fun _ => rfl)⟩, h, ha64,
                  forIn_pair_ok' a64Outs irOuts
                    (fun ao io => checkPair M FrameMode.frameless (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io) _ hfa
                    (fun ao _ => ⟨_, by dsimp only; cases forIn (m := Except Refusal) irOuts PUnit.unit _ <;> rfl,
                      fun io _ => by dsimp only [spVarId, fpVarId]; cases hcmp : checkPair M FrameMode.frameless (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io <;> simp only [hcmp]⟩)⟩
      | leafFrame locals hls =>
        cases h0 : (cs.blk == 0) with
        | false =>
          simp only [h0, h] at hOk ⊢
          split at hOk
          · cases hOk
          · rename_i a64Outs ha64
            split at hOk
            · cases hOk
            · split at hOk
              · cases hOk
              · rename_i u hfa; cases u
                exact ⟨b, _, irOuts, a64Outs, hb, (Bool.and_eq_true _ _).mp hsv,
                  ⟨fun _ _ h0t _ => by simp [h0t] at h0, fun _ => rfl⟩, h, ha64,
                  forIn_pair_ok' a64Outs irOuts
                    (fun ao io => checkPair M (FrameMode.leafFrame locals hls) (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io) _ hfa
                    (fun ao _ => ⟨_, by dsimp only; cases forIn (m := Except Refusal) irOuts PUnit.unit _ <;> rfl,
                      fun io _ => by dsimp only [spVarId, fpVarId]; cases hcmp : checkPair M (FrameMode.leafFrame locals hls) (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io <;> simp only [hcmp]⟩)⟩
        | true =>
          simp only [h0] at hOk ⊢
          by_cases hpc : (afterFramePc == cs.pc) = true
          · simp only [hpc, ite_true, h] at hOk ⊢
            split at hOk
            · cases hOk
            · rename_i a64Outs ha64
              split at hOk
              · cases hOk
              · split at hOk
                · cases hOk
                · rename_i u hfa; cases u
                  exact ⟨b, _, irOuts, a64Outs, hb, (Bool.and_eq_true _ _).mp hsv,
                    ⟨(fun _ _ _ _ => rfl), (fun hor => hor.elim (fun hne => absurd (eq_of_beq h0) hne) (fun hf => nomatch hf))⟩, h, ha64,
                    forIn_pair_ok' a64Outs irOuts
                      (fun ao io => checkPair M (FrameMode.leafFrame locals hls) (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io) _ hfa
                      (fun ao _ => ⟨_, by dsimp only; cases forIn (m := Except Refusal) irOuts PUnit.unit _ <;> rfl,
                        fun io _ => by dsimp only [spVarId, fpVarId]; cases hcmp : checkPair M (FrameMode.leafFrame locals hls) (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io <;> simp only [hcmp]⟩)⟩
          · simp only [hpc, ite_false] at hOk ⊢
            generalize hp : runPrologueSpills c (FrameMode.leafFrame locals hls) 10000 10001
              (fun i => SymExpr.var (20000 + ↑i)) cs.pc 16
              { regs := fun i =>
                  if (↑i == 29) = true then SymExpr.var 10001
                  else if (↑i == 30) = true then SymExpr.var 10002
                  else SymExpr.var (20000 + ↑i),
                sp := symAddrOffset (SymExpr.var 10000) (BitVec.ofInt 64 (-↑(16 + locals))),
                pc := afterFramePc,
                flags := { n := .cmp .ne .x (.var 30000) (.const 0#64),
                           z := .cmp .ne .x (.var 30001) (.const 0#64),
                           c := .cmp .ne .x (.var 30002) (.const 0#64),
                           v := .cmp .ne .x (.var 30003) (.const 0#64) },
                memId := 0, writes := startWrites (FrameMode.leafFrame locals hls) 10000 10001 cs, reads := [], path := .tt, steps := 0 } = spRes at hOk ⊢
            cases spRes with
            | error e2 => cases hOk
            | ok sPost =>
              simp only [h] at hOk
              cases ha64 : runA64Paths cfg c tenv (FrameMode.leafFrame locals hls) 10000 10001
                (entryReg cs.saved) cuts cs.blk cfg.maxBlockSteps
                { regs := withHeld (heldAt tbl cs.blk) sPost.regs, sp := sPost.sp, pc := sPost.pc, flags := sPost.flags,
                  memId := sPost.memId, writes := sPost.writes, reads := [],
                  path := Facts.startPath accF.irEnv (factsAt tbl cs.blk), steps := 0 } true with
              | error e3 => rw [ha64] at hOk; cases hOk
              | ok a64Outs =>
                rw [ha64] at hOk; dsimp only at hOk
                by_cases hemp : a64Outs.isEmpty = true
                · simp only [hemp, ite_true] at hOk; cases hOk
                · simp only [hemp, ite_false] at hOk
                  cases hfa : forIn (m := Except Refusal) a64Outs PUnit.unit _ with
                  | error e4 => rw [hfa] at hOk; cases hOk
                  | ok u => cases u; exact ⟨b, _, irOuts, a64Outs, hb, (Bool.and_eq_true _ _).mp hsv,
                      ⟨fun _ _ _ _ => ⟨sPost, hp, rfl⟩, fun hor => hor.elim (fun hne => absurd (eq_of_beq h0) hne) (fun hf => nomatch hf)⟩, h, ha64,
                      forIn_pair_ok' a64Outs irOuts
                        (fun ao io => checkPair M (FrameMode.leafFrame locals hls) (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io) _ hfa
                        (fun ao _ => ⟨_, by dsimp only; cases forIn (m := Except Refusal) irOuts PUnit.unit _ <;> rfl,
                          fun io _ => by dsimp only [spVarId, fpVarId]; cases hcmp : checkPair M (FrameMode.leafFrame locals hls) (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io <;> simp only [hcmp]⟩)⟩
  · cases hOk

inductive BlockStepRes (W : Ir.World) (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv)
    (cuts : List CutSpec) (b0HasSetup : Bool) (known : Known) (a0 : A64.State) (n : RunLen)
    (endOut : Ir.End → Prop) (k : Nat) (aStart : A64.State) : Prop where
  | jump (cs' : CutSpec) (irEnv' : Ir.Env) (m' : Ir.Mem) (a' : A64.State) (n' : RunLen)
      (hmem : cs' ∈ cuts)
      (hno_b0 : cs'.blk = 0 → b0HasSetup = false)
      (hlt_n : n' < n)
      (hsteps : A64StepsUntil (leafStop c tenv (readReg a0 A64.Reg.lr)) k aStart a')
      (hcut : CutRel M.tab.types L c f cs' a0 ⟨[⟨f, cs'.blk, 0, irEnv', [], .none⟩], m'⟩ a')
      (hruns : IrEndsInitN W M n' ⟨[⟨f, cs'.blk, 0, irEnv', [], .none⟩], m'⟩ endOut)
      (hknown : known.Holds cs'.blk irEnv' a')
  | ret (retVal : Option Ir.Val) (m' : Ir.Mem) (a' : A64.State)
      (hend : endOut (.ret retVal m'))
      (hsteps : A64StepsToExit c tenv (readReg a0 A64.Reg.lr) k aStart a')
      (hexit : ExitAt known.ret M f L c a0 retVal m' a')
  | trap (kind : Ir.TrapKind) (site : Option Nat) (m' : Ir.Mem) (aTerm : A64Term)
      (hend : endOut (.trap kind site m'))
      (hsteps : A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k aStart aTerm)
      (htrap : TrapRel tenv L c a0 kind site m' aTerm)

theorem start_path {T : Ir.Types} {ρ0 : SymEnv} {irEnv : Ir.Env} {env : List (Ir.Vid × Ir.Ty × SymExpr)}
    {fs : List SymCond} (h : IrEnvFindRel T ρ0 irEnv env) (hle : IrEnvMemLe 0 env) (hf : FactsHold fs irEnv)
    (ρ' : SymEnv) (hv : ρ'.vars = ρ0.vars) (hm : ρ'.memAt 0 = ρ0.memAt 0) :
    evalSymCond ρ' (Facts.startPath env fs) = true := by
  refine Facts.startPath_ok (T := T) (e := irEnv) (fun vid p hp => ?_) hf
  obtain ⟨v, hg, hr⟩ := h vid p hp
  refine ⟨v, hg, ?_⟩
  rw [evalSymExpr_congr_memLe hv (fun k hk => by rw [Nat.le_zero.mp hk]; exact hm)
    (hle p (List.mem_of_find?_eq_some hp))]
  exact hr

theorem A64FrameRel.held {L : Layout} {c : Code} {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr} {ρ : SymEnv}
    {s : SymState} {a : A64.State} {hs : Consts} (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a)
    (hh : RegsHold hs a) : A64FrameRel L c spVarId fpVarId initRegs ρ { s with regs := withHeld hs s.regs } a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, withHeld_ok hh h4, h5⟩

theorem withHeld_memLe {hs : Consts} {regs : Fin 31 → SymExpr} (h : ∀ i : Fin 31, exprMemLe 0 (regs i)) (i : Fin 31) :
    exprMemLe 0 (withHeld hs regs i) := by
  unfold withHeld
  split
  · exact exprMemLe_const _
  · exact h i

theorem checkBlock_sound_from_ss0 {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module}
    {f : Ir.FnId} {L : Layout} {c : Code} {tenv : TrapEnv}
    {cuts : List CutSpec} {blocks : Array Ir.Block}
    {b0HasSetup : Bool} {tbl : Known} {cs : CutSpec} {b : Ir.Block}
    {accF : CutInitAcc} {ss0 : SymState}
    {irOuts : List IrSymOutcome} {a64Outs : List A64Outcome}
    {ρ0 : SymEnv} {a0 aStart : A64.State} {irEnv : Ir.Env} {m : Ir.Mem} {n : RunLen} {endOut : Ir.End → Prop}
    (hHead : ∃ h : Ir.Head, M.head? f = some h)
    (ha0_sp : a0.sp = L.entrySp)
    (hLOk : L.Ok c)
    (hbo : ∀ (bi : Nat) (b' : Ir.Block), blocks[bi]? = some b' →
      (b'.params.map Prod.fst).Nodup ∧
      (∀ p ∈ b'.params, isScalarTy M.tab.types p.2 = true) ∧
      (∀ inst ∈ b'.insts.toList,
        inst.op ≠ .slot ∧
        (inst.op ≠ .total .mulWide → match inst.ty with | some t => isScalarTy M.tab.types t = true | none => True) ∧
        (∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)))
    (hblocks_eq : ∀ bi, blocks[bi]? = M.block? f bi)
    (hcuts_ok : ∀ cs' ∈ cuts, CutSpecOk M.tab.types c tenv L.frameMode cs')
    (hb : blocks[cs.blk]? = some b)
    (hnotWrong : ∀ w, ¬ endOut (.wrong w))
    (hir : runIrPaths M f cuts blocks accF.nonNegVars cs.blk b.insts.toList accF.irEnv = .ok irOuts)
    (ha64 : runA64Paths cfg c tenv L.frameMode spVarId fpVarId (entryReg cs.saved) cuts cs.blk cfg.maxBlockSteps ss0 true = .ok a64Outs)
    (hpairs : ∀ ao ∈ a64Outs, ∀ io ∈ irOuts,
      checkPair M L.frameMode (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io = .ok ())
    (hsp_var : ρ0.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ0.vars fpVarId = L.savedFpAddr)
    (hreg_cs : ∀ i : Fin 31, i.val ≥ 19 → ρ0.vars (entryId cs.saved i.val) = a0.gprs i)
    (hss0_mid : ss0.memId = 0)
    (hss0_path : ∀ ρ' : SymEnv, ρ'.vars = ρ0.vars → ρ'.memAt 0 = ρ0.memAt 0 → evalSymCond ρ' ss0.path = true)
    (hss0_steps : ss0.steps = 0)
    (hss0_wir : SymWriteIr ss0.writes = [])
    (hss0_ml0 : SymStateMemLe0 { ss0 with path := .tt })
    (hrel0 : A64FrameRel L c spVarId fpVarId (entryReg cs.saved) ρ0 ss0 aStart)
    (henv0 : IrEnvFindRel M.tab.types ρ0 irEnv accF.irEnv)
    (hle0 : IrEnvMemLe 0 accF.irEnv)
    (hnn0 : NonNegVarsOk ρ0 accF.nonNegVars)
    (hci0 : CanonIntsOk ρ0 accF.canonInts)
    (hmOk : m.Ok) (hdisj : DisjointMem L m) (hcmt : CodeMatchesText c m)
    (hagree0 : MemAgree m { a0 with mem := ρ0.memAt 0 })
    (hEnds : IrEndsInitN W M n ⟨[⟨f, cs.blk, 0, irEnv, [], .none⟩], m⟩ endOut)
    (hthr : Homes L ρ0.vars) (hhv : homeOf M = L.homeVar) (hmute : Mac.Mute L c) :
    ∃ k : Nat, 0 < k ∧ BlockStepRes W M f L c tenv cuts b0HasSetup tbl a0 n endOut k aStart := by
  have hmid_len : ss0.memId = (SymWriteIr ss0.writes).length := by rw [hss0_mid, hss0_wir]; rfl
  have hmemId_step : ∀ {fm : FrameMode} {s s' : SymState} {w : BitVec 32} {instr : A64.Instr} {st : SymA64Step},
      symStepA64 fm spVarId fpVarId (entryReg cs.saved) s w instr = .ok st →
      (match st with | .next x => x | .jump _ x => x | .ret x => x | .branch _ _ _ x => x) = s' →
      s.memId = (SymWriteIr s.writes).length →
      s'.memId = (SymWriteIr s'.writes).length := by
    intro fm s s' w instr st hst he hm
    cases st with
    | next x =>
      dsimp only at he; subst he
      obtain ⟨_, hdiff, _, _⟩ := symStepA64_writes_monotone hst (.inl rfl)
      omega
    | jump t x =>
      dsimp only at he; subst he
      obtain ⟨_, hdiff, _, _⟩ := symStepA64_writes_monotone hst (.inr (.inl ⟨t, rfl⟩))
      omega
    | ret x =>
      dsimp only at he; subst he
      obtain ⟨_, hdiff, _, _⟩ := symStepA64_writes_monotone hst (.inr (.inr (.inl rfl)))
      omega
    | branch c1 t f1 x =>
      dsimp only at he; subst he
      obtain ⟨_, hdiff, _, _⟩ := symStepA64_writes_monotone hst (.inr (.inr (.inr ⟨c1, t, f1, rfl⟩)))
      omega
  have hmemId_trace : ∀ {s : SymState} {ao : A64Outcome},
      A64SymTrace c tenv L.frameMode spVarId fpVarId (entryReg cs.saved) cuts s ao →
      s.memId = (SymWriteIr s.writes).length →
      ao.state.memId = (SymWriteIr ao.state.writes).length := by
    intro s ao htr
    induction htr with
    | stub _ _ => exact id
    | cut _ _ _ => exact id
    | ret _ _ _ hst => exact hmemId_step hst rfl
    | next _ _ _ hst _ ih => intro h; exact ih (hmemId_step hst rfl h)
    | ones hst _ ih =>
      obtain ⟨_, hw, _, hm, _⟩ := onesStep_same hst
      intro h; exact ih (by rw [hm, hw]; exact h)
    | quad hst _ ih =>
      obtain ⟨_, _, _, _, hm⟩ := quadStep_same hst
      intro h; exact ih (by omega)
    | jump _ _ _ hst _ ih => intro h; exact ih (hmemId_step hst rfl h)
    | branchTrue _ _ _ hst _ ih =>
      intro h
      exact ih (by dsimp only; exact hmemId_step hst rfl h)
    | branchFalse _ _ _ hst _ ih =>
      intro h
      exact ih (by dsimp only; exact hmemId_step hst rfl h)
  obtain ⟨io, hio_mem, hio_res⟩ :=
    runIrPaths_ok (aTpl := a0) hLOk hbo hblocks_eq hb hnotWrong hir henv0 hle0 hnn0 hmOk hdisj hcmt hagree0 hEnds hthr hhv
  have hstep_replay : ∀ {io : IrSymOutcome} (ρ' : SymEnv),
      ρ'.vars = ρ0.vars → ρ'.initSp = ρ0.initSp → ρ'.memAt 0 = ρ0.memAt 0 →
      ∀ (ao : A64Outcome),
      A64SymTrace c tenv L.frameMode spVarId fpVarId (entryReg cs.saved) cuts ss0 ao →
      evalSymCond ρ' ao.cond = true →
      MemIrStepOk L ρ' io.writes io.reads →
      (∀ w ∈ io.writes, w.space = .irMem) →
      IrWritesCodeDisj c ρ' io.writes →
      IrReadsFrameDisj L ρ' io.reads →
      writeListsEq ao.state.writes io.writes = true →
      readsCovered ao.state.reads io.reads = true →
      ∃ a',
        A64StepsUntil (leafStop c tenv (readReg a0 A64.Reg.lr)) ao.steps aStart a' ∧
        a'.pc = (match ao.end_ with | .ret => evalSymExpr ρ' (ao.state.regs ⟨30, by decide⟩) | _ => ao.state.pc) ∧
        A64FrameRel L c spVarId fpVarId (entryReg cs.saved) ρ' { ao.state with pc := a'.pc } a' := by
    intro io ρ' hvars hsp hm0 ao htr ha_cond hms hall hcd hrd hmatch hcov
    have hrel0' := A64FrameRel_change_env hrel0 hvars hm0 hss0_mid
      hss0_ml0.2.2.1 hss0_ml0.2.2.2.1 (fun i => exprMemLe_var _) hss0_ml0.2.2.2.2.1 hss0_ml0.2.2.2.2.2
    obtain ⟨a', hst, hpc, hrel', _⟩ :=
      replayA64Trace_sound hLOk hmute (by rw [hvars]; exact hsp_var) (fun hne => by rw [hvars]; exact hfp_var hne)
        hrel0' htr ha_cond hms hall hcd hrd hmatch hcov hmid_len
    rw [hss0_steps, Nat.sub_zero] at hst
    exact ⟨a', hst, hpc, hrel'⟩
  have hagree_of_res : ∀ {io : IrSymOutcome} {ρ' : SymEnv} {m' : Ir.Mem} {ao : A64Outcome} {a' : A64.State},
      A64SymTrace c tenv L.frameMode spVarId fpVarId (entryReg cs.saved) cuts ss0 ao →
      writeListsEq ao.state.writes io.writes = true →
      (∀ w ∈ io.writes, w.space = .irMem) →
      m'.Ok → DisjointMem L m' →
      A64FrameRel L c spVarId fpVarId (entryReg cs.saved) ρ' { ao.state with pc := a'.pc } a' →
      MemAgree m' { a0 with mem := ρ'.memAt io.writes.length } →
      MemAgree m' a' := by
    intro io ρ' m' ao a' htr hwr hall hmOk' hdisj' hrel' hagree' r hr i hi
    have hlen_eq : ao.state.memId = io.writes.length := by
      have hm_eq := hmemId_trace htr hmid_len
      have hwr_len : (SymWriteIr ao.state.writes).length = (SymWriteIr io.writes).length := by
        unfold writeListsEq at hwr
        simp only [Bool.and_eq_true, beq_iff_eq] at hwr
        exact hwr.1
      have hio_len : (SymWriteIr io.writes).length = io.writes.length := by
        unfold SymWriteIr
        have hf : io.writes.filter (fun w => w.space == .irMem) = io.writes :=
          List.filter_eq_self.mpr (fun w hw => by rw [hall w hw]; rfl)
        rw [hf]
      omega
    let addr := r.base + BitVec.ofNat 64 i
    have h_no : L.localsSpan.contains addr 1 = false := by
      have hdis := (hdisj' r hr).1
      by_cases hc : L.localsSpan.contains addr 1 = true
      · exact absurd rfl (span_disjoint_ne hdis (region_contains (hmOk'.fits r hr) hi) (localsSpan_sub_frameSpan_ok hLOk hc))
      · exact Bool.eq_false_iff.mpr hc
    have hmeq : a'.mem addr = ρ'.memAt io.writes.length addr := by
      rw [hrel'.2.2.2.2.1 addr h_no, hlen_eq]
    dsimp only [addr] at hmeq ⊢
    rw [hmeq]
    exact hagree' r hr i hi
  have hpatch_a0 : ∀ (ρ' : SymEnv), ρ'.vars = ρ0.vars →
      let a0' : A64.State := { a0 with gprs := fun i => if i.val < 19 then ρ'.vars (entryId cs.saved i.val) else a0.gprs i }
      (∀ i : Fin 31, evalSymExpr ρ' (entryReg cs.saved i) = a0'.gprs i) ∧
      a0'.sp = a0.sp ∧
      (∀ r ∈ calleeSavedRegs, readReg a0' r = readReg a0 r) ∧
      (∀ r ∈ calleeSavedNoLr, readReg a0' r = readReg a0 r) ∧
      readReg a0' A64.Reg.fp = readReg a0 A64.Reg.fp ∧
      readReg a0' A64.Reg.lr = readReg a0 A64.Reg.lr := by
    intro ρ' hvars a0'
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [entryReg, evalSymExpr, a0']
      split
      · rfl
      · rename_i hge; rw [hvars]; exact hreg_cs i (Nat.le_of_not_lt hge)
    · intro r hr
      unfold readReg A64.State.readGpr
      have hge19 : r.toNat ≥ 19 ∧ r.toNat < 31 := by
        simp only [calleeSavedRegs, calleeSavedNoLr, List.mem_append, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        rcases hr with ⟨n, hn, rfl⟩ | rfl
        · rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · decide
      simp [a0', hge19.2, show ¬ r.toNat < 19 by omega]
    · intro r hr
      unfold readReg A64.State.readGpr
      have hge19 : r.toNat ≥ 19 ∧ r.toNat < 31 := by
        simp only [calleeSavedNoLr, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
        obtain ⟨n, hn, rfl⟩ := hr
        rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp [a0', hge19.2, show ¬ r.toNat < 19 by omega]
    · unfold readReg A64.State.readGpr; simp [a0', show A64.Reg.fp.toNat = 29 from by decide]
    · unfold readReg A64.State.readGpr; simp [a0', show A64.Reg.lr.toNat = 30 from by decide]
  cases hio_res with
  | wrong w hw => exact absurd hw (hnotWrong w)
  | ret ρ' val0 retVal m' hvars hsp hmem_le hi_cond hio_end0 hout hret_ty0 hret0 hms0 hall0 hcd0 hrd0 _ hmOk' hdisj' hcmt' hagree0' =>
    have hci' : CanonIntsOk ρ' accF.canonInts := fun p hp => by
      rw [hvars]; exact hci0 p hp
    obtain ⟨ao, hao_mem, hao_cond, htr⟩ := runA64Paths_exists_trace ha64 (hss0_path ρ' hvars (hmem_le 0 (Nat.le_refl 0)))
    have hpair := checkPair_parts (hpairs ao hao_mem io hio_mem) hci' hao_cond hi_cond (by rw [hio_end0]; exact fun h => nomatch h)
    have hmp := hpair.1
    have hlogs := align_logs (c := c) hci' (fm := L.frameMode) (ao := aim tbl.ret ao) hms0 hall0 hcd0 hrd0
    obtain ⟨val?, hio_end, hty_al, hret⟩ := align_ret (T := M.tab.types) hci' (fm := L.frameMode) (ao := aim tbl.ret ao) (v := retVal)
      (by rw [aim_cond, eval_simpAnd, hao_cond, hi_cond]; rfl) hio_end0
      (by cases val0 <;> cases retVal <;> exact hret0)
    have hret_ty := hty_al.trans hret_ty0
    generalize hal : align accF.canonInts L.frameMode (aim tbl.ret ao) io = al at *
    obtain ⟨hms, hall, hcd, hrd, hlen_al⟩ := hlogs
    have hagree' : MemAgree m' { a0 with mem := ρ'.memAt al.writes.length } := by rw [hlen_al]; exact hagree0'
    replace hi_cond : evalSymCond ρ' al.cond = true := by rw [← hal]; exact hi_cond
    have hret_end : ao.end_ = .ret := by
      by_cases he : ao.end_ = .ret
      · exact he
      · exfalso
        rw [aim_other he] at hmp
        have ⟨hsteps_pos, hwr, hrd_c⟩ := checkMatchPair_sound_aux hmp ρ' hao_cond hi_cond
        unfold checkMatchPair at hmp
        have hboth : evalSymCond ρ' (normCond (simpAnd ao.cond al.cond)) = true := by
          rw [eval_normCond, eval_simpAnd, hao_cond, hi_cond]; rfl
        have hnu : unsat (normCond (simpAnd ao.cond al.cond)) = false := by
          cases hu : unsat (normCond (simpAnd ao.cond al.cond)) with
          | false => rfl
          | true => have := unsat_sound _ hu ρ'; rw [hboth] at this; cases this
        have hstne : (ao.steps == 0) = false := by
          cases hst0 : ao.steps with | zero => simp [hst0] at hsteps_pos | succ _ => rfl
        simp only [hnu, Bool.false_eq_true, ite_false, hstne, hwr, hrd_c, Bool.not_true,
          Bind.bind, Except.bind, hio_end] at hmp
        cases he : ao.end_ <;> rw [he] at hmp <;> first | contradiction | cases hmp
    rw [aim_ret hret_end] at hmp
    have ⟨hsteps_pos, hwr, hrd_c⟩ := checkMatchPair_sound_aux hmp ρ' hao_cond hi_cond
    obtain ⟨a', hst, hpc_end, hrel'⟩ :=
      hstep_replay ρ' hvars hsp (hmem_le 0 (Nat.le_refl 0)) ao htr hao_cond hms hall hcd hrd hwr hrd_c
    have hagree_a' := hagree_of_res htr hwr hall hmOk' hdisj' hrel' hagree'
    have ⟨hregs0', hsp0', hcs_eq', _, _, hlr_eq'⟩ := hpatch_a0 ρ' hvars
    have hmp_pc : checkMatchPair M L.frameMode spVarId fpVarId (entryReg cs.saved) accF.canonInts cs.blk b0HasSetup
        { ao with state := { ao.state with
          regs := fun i => if i.val = 0 then ao.state.readGpr tbl.ret .x else ao.state.regs i, pc := a'.pc } } al = .ok () := by
      unfold checkMatchPair at hmp ⊢
      have hboth : evalSymCond ρ' (normCond (simpAnd ao.cond al.cond)) = true := by
        rw [eval_normCond, eval_simpAnd, hao_cond, hi_cond]; rfl
      have hnu : unsat (normCond (simpAnd ao.cond al.cond)) = false := by
        cases hu : unsat (normCond (simpAnd ao.cond al.cond)) with
        | false => rfl
        | true => have := unsat_sound _ hu ρ'; rw [hboth] at this; cases this
      have hstne : (ao.steps == 0) = false := by
        cases hst0 : ao.steps with | zero => simp [hst0] at hsteps_pos | succ _ => rfl
      simp only [hnu, Bool.false_eq_true, ite_false, hstne, hwr, hrd_c, Bool.not_true,
        hret_end, hio_end, Bind.bind, Except.bind] at hmp ⊢
      cases hsd : isConstSpDelta ao.state.sp spVarId with
      | none => simp only [hsd] at hmp; cases hmp
      | some d =>
        simp only [hsd] at hmp ⊢
        cases d with
        | ofNat k =>
          cases k with
          | zero => exact hmp
          | succ _ => cases hmp
        | negSucc _ => cases hmp
    have hret_reg : a'.readGpr tbl.ret .x = evalSymExpr ρ' (ao.state.readGpr tbl.ret .x) := by
      unfold A64.State.readGpr SymState.readGpr
      split
      · exact hrel'.2.2.2.1 _
      · rfl
    have heq_st : SymEnv.eqState ρ'
        { ao.state with regs := fun i => if i.val = 0 then ao.state.readGpr tbl.ret .x else ao.state.regs i, pc := a'.pc }
        { a' with mem := ρ'.memAt ao.state.memId, gprs := fun i => if i.val = 0 then a'.readGpr tbl.ret .x else a'.gprs i } := by
      refine ⟨hrel'.1, hrel'.2.1, hrel'.2.2.1, rfl, fun i => ?_⟩
      dsimp only
      split
      · exact hret_reg
      · exact hrel'.2.2.2.1 i
    have ⟨_, _, _, ha'_sp, ha'_cs, _, ha'_ret⟩ :=
      checkMatchPair_ret_sound hmp_pc hret_end hio_end hao_cond hi_cond hci' heq_st
        (by rw [hvars, hsp_var, hsp0', ha0_sp]) hregs0'
    obtain ⟨hd, hhd⟩ := hHead
    refine ⟨ao.steps, hsteps_pos, .ret retVal m' a' hout ⟨hst, ?_⟩ ⟨hd, hhd, ?_, ?_, ?_, hmOk', hdisj', hrel'.2.2.2.2.2.1, hcmt', hrel'.2.2.2.2.2.2.1, hagree_a', ?_⟩⟩
    · simp only [hret_end] at hpc_end
      rw [hpc_end, ← hrel'.2.2.2.1 ⟨30, by decide⟩]
      exact (ha'_cs A64.Reg.lr (by decide)).trans hlr_eq'
    · simp only [hret_end] at hpc_end
      rw [hpc_end, ← hrel'.2.2.2.1 ⟨30, by decide⟩]
      exact (ha'_cs A64.Reg.lr (by decide)).trans hlr_eq'
    · exact ha'_sp
    · intro r hr
      refine Eq.trans ?_ ((ha'_cs r hr).trans (hcs_eq' r hr))
      have hne : r.toNat ≠ 0 := by
        simp only [calleeSavedRegs, calleeSavedNoLr, List.mem_append, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        rcases hr with ⟨n, hn, rfl⟩ | rfl
        · rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · decide
      unfold readReg A64.State.readGpr
      simp [hne]
    · cases val? with
      | none =>
        cases retVal with
        | none =>
          simp only [Option.map_none, hhd, Option.bind_some] at hret_ty
          rw [← hret_ty]; trivial
        | some _ => exact False.elim hret
      | some p =>
        obtain ⟨rty, irE⟩ := p
        cases retVal with
        | none => exact False.elim hret
        | some rv =>
          simp only [Option.map_some, hhd, Option.bind_some] at hret_ty
          rw [← hret_ty]
          exact ha'_ret rty irE rv rfl hret
  | jump ρ' tgtBlk irArgs0 irEnv' m' hvars hsp hmem_le hi_cond hio_end0 hargs0 hruns hms0 hall0 hcd0 hrd0 _ hmOk' hdisj' hcmt' hagree0' _ =>
    have hci' : CanonIntsOk ρ' accF.canonInts := fun p hp => by
      rw [hvars]; exact hci0 p hp
    obtain ⟨ao, hao_mem, hao_cond, htr⟩ := runA64Paths_exists_trace ha64 (hss0_path ρ' hvars (hmem_le 0 (Nat.le_refl 0)))
    have hboth : evalSymCond ρ' (simpAnd (aim tbl.ret ao).cond io.cond) = true := by rw [aim_cond, eval_simpAnd, hao_cond, hi_cond]; rfl
    have hpair := checkPair_going (hpairs ao hao_mem io hio_mem) hci' hao_cond hi_cond (by rw [hio_end0]; exact fun h => nomatch h)
      (fun v h => by obtain ⟨_, h1, _⟩ := align_jump (T := M.tab.types) hci' (fm := L.frameMode) (ao := aim tbl.ret ao) hboth hio_end0 hargs0; rw [h1] at h; cases h)
    have hmp := hpair.1
    have hlogs := align_logs (c := c) hci' (fm := L.frameMode) (ao := ao) hms0 hall0 hcd0 hrd0
    have hfacts : ∀ cs' : CutSpec, ao.end_ = .atCut cs' → FactsHold (factsAt tbl cs'.blk) irEnv' :=
      fun cs' h => facts_here (T := M.tab.types) hpair.2.1 hci' hao_cond hi_cond h hio_end0 hargs0
    obtain ⟨irArgs, hio_end, hargs⟩ := align_jump (T := M.tab.types) hci' (fm := L.frameMode) (ao := ao)
      (by rw [eval_simpAnd, hao_cond, hi_cond]; rfl) hio_end0 hargs0
    generalize hal : align accF.canonInts L.frameMode ao io = al at *
    obtain ⟨hms, hall, hcd, hrd, hlen_al⟩ := hlogs
    have hagree' : MemAgree m' { a0 with mem := ρ'.memAt al.writes.length } := by rw [hlen_al]; exact hagree0'
    replace hi_cond : evalSymCond ρ' al.cond = true := by rw [← hal]; exact hi_cond
    have ⟨hsteps_pos, hwr, hrd_c⟩ := checkMatchPair_sound_aux hmp ρ' hao_cond hi_cond
    have ⟨cs', hao_end⟩ : ∃ cs', ao.end_ = .atCut cs' := by
      unfold checkMatchPair at hmp
      have hboth : evalSymCond ρ' (normCond (simpAnd ao.cond al.cond)) = true := by
        rw [eval_normCond, eval_simpAnd, hao_cond, hi_cond]; rfl
      have hnu : unsat (normCond (simpAnd ao.cond al.cond)) = false := by
        cases hu : unsat (normCond (simpAnd ao.cond al.cond)) with
        | false => rfl
        | true => have := unsat_sound _ hu ρ'; rw [hboth] at this; cases this
      have hstne : (ao.steps == 0) = false := by
        cases hst0 : ao.steps with | zero => simp [hst0] at hsteps_pos | succ _ => rfl
      simp only [hnu, Bool.false_eq_true, ite_false, hstne, hwr, hrd_c, Bool.not_true,
        Bind.bind, Except.bind, hio_end] at hmp
      cases he : ao.end_ with
      | atCut cs' => exact ⟨cs', rfl⟩
      | _ => rw [he] at hmp; cases hmp
    obtain ⟨hcs_mem, hao_pc⟩ := A64SymTrace.cut_spec htr hao_end
    obtain ⟨a', hst, hpc_end, hrel'⟩ :=
      hstep_replay ρ' hvars hsp (hmem_le 0 (Nat.le_refl 0)) ao htr hao_cond hms hall hcd hrd hwr hrd_c
    have hrel_ao : A64FrameRel L c spVarId fpVarId (entryReg cs.saved) ρ' ao.state a' := by
      have hpce : a'.pc = ao.state.pc := by simp only [hao_end] at hpc_end; exact hpc_end
      rw [hpce] at hrel'; exact hrel'
    have hagree_a' := hagree_of_res htr hwr hall hmOk' hdisj' hrel' hagree'
    have ⟨hregs0', _, hcs_eq', hcs_no_eq', hfp_eq', hlr_eq'⟩ := hpatch_a0 ρ' hvars
    have ⟨_, _, _, hblk_eq, hno_b0, hcut'⟩ :=
      checkMatchPair_cut_sound (f := f) hLOk (hcuts_ok cs' hcs_mem) hmp hao_end hio_end hao_pc
        hao_cond hi_cond hci' hrel_ao (by rw [hvars]; exact hsp_var)
        (fun hne => by rw [hvars]; exact hfp_var hne) hregs0' hargs hmOk' hdisj' hcmt' hagree_a'
    have hcut_a0 : CutRel M.tab.types L c f cs' a0 ⟨[⟨f, cs'.blk, 0, irEnv', [], .none⟩], m'⟩ a' := by
      subst hblk_eq
      dsimp only [CutRel] at hcut' ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hcsOk_p, h17⟩ := hcut'
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hcsOk_p.from hcs_eq', h17⟩
    obtain ⟨n', hlt_n, hn'⟩ := hruns
    refine ⟨ao.steps, hsteps_pos, .jump cs' irEnv' m' a' n' hcs_mem hno_b0 hlt_n hst hcut_a0 (by rw [hblk_eq]; exact hn') ⟨hfacts _ hao_end, held_here hpair.2.2 hao_end hrel_ao.2.2.2.1⟩⟩
  | trap ρ' kind site m' hvars hsp hmem_le hi_cond hio_end0 hout hms0 hall0 hcd0 hrd0 _ hmOk' hdisj' hcmt' hagree0' =>
    obtain ⟨ao, hao_mem, hao_cond, htr⟩ := runA64Paths_exists_trace ha64 (hss0_path ρ' hvars (hmem_le 0 (Nat.le_refl 0)))
    have hci' : CanonIntsOk ρ' accF.canonInts := fun p hp => by
      rw [hvars]; exact hci0 p hp
    have hpair := checkPair_going (hpairs ao hao_mem io hio_mem) hci' hao_cond hi_cond (by rw [hio_end0]; exact fun h => nomatch h)
      (fun v h => by rw [align_trap hio_end0] at h; cases h)
    have hmp := hpair.1
    have hlogs := align_logs (c := c) hci' (fm := L.frameMode) (ao := ao) hms0 hall0 hcd0 hrd0
    have hio_end := align_trap (ci := accF.canonInts) (fm := L.frameMode) (ao := ao) hio_end0
    generalize hal : align accF.canonInts L.frameMode ao io = al at *
    obtain ⟨hms, hall, hcd, hrd, hlen_al⟩ := hlogs
    have hagree' : MemAgree m' { a0 with mem := ρ'.memAt al.writes.length } := by rw [hlen_al]; exact hagree0'
    replace hi_cond : evalSymCond ρ' al.cond = true := by rw [← hal]; exact hi_cond
    have ⟨hsteps_pos, hwr, hrd_c⟩ := checkMatchPair_sound_aux hmp ρ' hao_cond hi_cond
    have ⟨stubPc, stub, hao_end⟩ : ∃ stubPc stub, ao.end_ = .atStub stubPc stub := by
      unfold checkMatchPair at hmp
      have hboth : evalSymCond ρ' (normCond (simpAnd ao.cond al.cond)) = true := by
        rw [eval_normCond, eval_simpAnd, hao_cond, hi_cond]; rfl
      have hnu : unsat (normCond (simpAnd ao.cond al.cond)) = false := by
        cases hu : unsat (normCond (simpAnd ao.cond al.cond)) with
        | false => rfl
        | true => have := unsat_sound _ hu ρ'; rw [hboth] at this; cases this
      have hstne : (ao.steps == 0) = false := by
        cases hst0 : ao.steps with | zero => simp [hst0] at hsteps_pos | succ _ => rfl
      simp only [hnu, Bool.false_eq_true, ite_false, hstne, hwr, hrd_c, Bool.not_true,
        Bind.bind, Except.bind, hio_end] at hmp
      cases he : ao.end_ with
      | atStub p st => exact ⟨p, st, rfl⟩
      | _ => rw [he] at hmp; cases hmp
    obtain ⟨hstub_dec, hao_pc⟩ := A64SymTrace.stub_spec htr hao_end
    obtain ⟨a', hst, hpc_end, hrel'⟩ :=
      hstep_replay ρ' hvars hsp (hmem_le 0 (Nat.le_refl 0)) ao htr hao_cond hms hall hcd hrd hwr hrd_c
    have hpc_stub : a'.pc = stubPc := by simp only [hao_end] at hpc_end; rw [hpc_end, hao_pc]
    have hagree_a' := hagree_of_res htr hwr hall hmOk' hdisj' hrel' hagree'
    have ⟨_, _, _, hkind_eq, hstub_info⟩ := checkMatchPair_trap_sound hmp hao_end hio_end hao_cond hi_cond
    cases stub with
    | brkSite imm tk sOpt =>
      dsimp only [TrapStub.kind] at hkind_eq; subst hkind_eq
      dsimp only at hstub_info; subst hstub_info
      obtain ⟨_, hstep_a, himm_code, hsite_at⟩ := runTrapStub_brk_sound hrel'.2.2.2.2.2.1 hpc_stub hstub_dec
      refine ⟨ao.steps + 1, by omega, .trap tk sOpt m' (.brk imm a') hout
        ⟨ao.steps, a', rfl, hst, by rw [hpc_stub, hstub_dec]; rfl, hstep_a⟩
        ⟨hmOk', hdisj', himm_code, by rw [hpc_stub]; exact hsite_at,
          hrel'.2.2.2.2.2.1, hcmt', hrel'.2.2.2.2.2.2.1, hagree_a'⟩⟩
    | udfSite imm tk sOpt =>
      dsimp only [TrapStub.kind] at hkind_eq; subst hkind_eq
      dsimp only at hstub_info; subst hstub_info
      obtain ⟨_, hstep_a, himm_code, hsite_at⟩ := runTrapStub_udf_sound hrel'.2.2.2.2.2.1 hpc_stub hstub_dec
      refine ⟨ao.steps + 1, by omega, .trap tk sOpt m' (.udf imm a') hout
        ⟨ao.steps, a', rfl, hst, by rw [hpc_stub, hstub_dec]; rfl, hstep_a⟩
        ⟨hmOk', hdisj', himm_code, by rw [hpc_stub]; exact hsite_at,
          hrel'.2.2.2.2.2.1, hcmt', hrel'.2.2.2.2.2.2.1, hagree_a'⟩⟩
    | callHandler hpc tk sNat =>
      have ⟨hregs0', _, _, hcs_no_eq', hfp_eq', _⟩ := hpatch_a0 ρ' hvars
      have hmp_pc : checkMatchPair M L.frameMode spVarId fpVarId (entryReg cs.saved) accF.canonInts cs.blk b0HasSetup
          { ao with state := { ao.state with pc := a'.pc } } al = .ok () := by
        have hpce : a'.pc = ao.state.pc := by simp only [hao_end] at hpc_end; exact hpc_end
        have heq_ao : ({ ao with state := { ao.state with pc := a'.pc } } : A64Outcome) = ao := by
          cases ao with | mk cond steps st e => dsimp only at hpce ⊢; cases st; simp at hpce; simp [hpce]
        rw [heq_ao]; exact hmp
      have heq_st : SymEnv.eqState ρ' { ao.state with pc := a'.pc } { a' with mem := ρ'.memAt ao.state.memId } :=
        ⟨hrel'.1, hrel'.2.1, hrel'.2.2.1, rfl, hrel'.2.2.2.1⟩
      have ⟨_, _, _, htk_eq, hs_lt, hsite_eq, hsp_call, hcs_chk⟩ :=
        checkMatchPair_trap_call_sound hLOk hmp_pc hao_end hio_end hao_cond hi_cond heq_st
          (by rw [hvars]; exact hsp_var)
      subst htk_eq; subst hsite_eq
      have hcs_trap : CalleeSavedTrapOk L a0 a' :=
        (checkCalleeSavedState_trap_sound hLOk (by rw [hvars]; exact hsp_var) hcs_chk hrel'
          (fun hne => by rw [hvars]; exact hfp_var hne) hregs0').from hcs_no_eq'
      have ⟨hhpc_some, hhpc_out⟩ : tenv.handlerPc = some hpc ∧ c.inBounds hpc 1 = false := by
        unfold decodeTrapStub at hstub_dec
        by_cases hbad : (stubPc.toNat % 4 != 0 || !c.inBounds stubPc 4) = true
        · simp [hbad] at hstub_dec
        simp only [hbad, Bool.false_eq_true, ite_false] at hstub_dec
        cases hd : c.decodeAt stubPc with
        | none => rw [hd] at hstub_dec; cases hstub_dec
        | some p =>
          obtain ⟨ws, instrs⟩ := p; rw [hd] at hstub_dec
          have hch : ∀ {hp}, (if c.inBounds hp 1 then none else decodeCallHandlerLoop c hp maxStubMovs stubPc none none) = some (.callHandler hpc tk sNat) →
              hp = hpc ∧ c.inBounds hpc 1 = false := by
            intro hp hh
            by_cases hcb : c.inBounds hp 1 = true
            · rw [ite_eq_left hcb] at hh; cases hh
            · rw [ite_eq_right hcb] at hh
              have he := decodeCallHandlerLoop_same_hpc hh
              subst he; exact ⟨rfl, by cases h : c.inBounds hp 1 <;> simp_all⟩
          cases instrs with
          | brk imm =>
            dsimp only at hstub_dec
            split at hstub_dec
            · cases hstub_dec
            · cases ht : trapKindOfCode (imm.toNat - 0x100) with
              | none => rw [ht] at hstub_dec; cases hstub_dec
              | some _ =>
                rw [ht] at hstub_dec
                cases hs' : tenv.siteAt stubPc with
                | none => rw [hs'] at hstub_dec; cases hstub_dec
                | some q => rw [hs'] at hstub_dec; dsimp only at hstub_dec; split at hstub_dec <;> cases hstub_dec
          | udf imm =>
            dsimp only at hstub_dec
            split at hstub_dec
            · cases hstub_dec
            · cases hs' : tenv.siteAt stubPc with
              | none => rw [hs'] at hstub_dec; cases hstub_dec
              | some q => rw [hs'] at hstub_dec; cases hstub_dec
          | _ =>
            cases hhp : tenv.handlerPc with
            | none => rw [hhp] at hstub_dec; cases hstub_dec
            | some hp =>
              rw [hhp] at hstub_dec
              obtain ⟨he, hcb⟩ := hch hstub_dec
              subst he; exact ⟨rfl, hcb⟩
      obtain ⟨kStub, aEnd, hpos_s, hst_s, hpc_end_s, htrap⟩ :=
        runTrapStub_callHandler_steps hstub_dec hpc_stub hhpc_out hs_lt hsp_call hcs_trap
          hmOk' hdisj' hrel'.2.2.2.2.2.1 hcmt' hrel'.2.2.2.2.2.2.1 hagree_a'
      refine ⟨ao.steps + kStub, by omega, .trap tk (some sNat) m'
        (.callTrap hpc ((aEnd.readGpr 0#5 .w).setWidth 32) ((aEnd.readGpr 1#5 .w).setWidth 32) aEnd) hout
        ⟨ao.steps, kStub, a', rfl, hpos_s, hst, by rw [hpc_stub, hstub_dec]; rfl, hst_s, hpc_end_s, rfl, rfl⟩
        htrap⟩

end A64Leaf
