import X64Leaf.Sim.Alu
import X64Leaf.Sim.Shift
import X64Leaf.Sim.Mem
import X64Leaf.Sim.Flow
import X64Leaf.Sim.Jump
import X64Leaf.Sim.Cut
import A64Leaf.Forever

set_option autoImplicit false

namespace X64Leaf.Sim

open A64Leaf (Code TrapEnv CheckConfig SymExpr SymCond SymEnv IrSymOutcome evalSymExpr evalSymCond
  IrEndsInit IrEndsInitN RunLen initLeafIrState runIrInsts checkLeafBodyOps)

structure Goals : Prop where
  jumps : JumpEnds
  mem : MemGoal
  paths : PathsGoal
  pair : PairGoal
  cut : CutGoal
  close : CloseGoal

structure Codes (X : Ctx) (cs : CutSpec) (st : BlockStart) (irOuts : List IrSymOutcome) (outs : List Outcome) :
    Prop where
  run : runX64Paths X.c X.tenv X.fr X.cuts cs.blk X.cfg.maxBlockSteps st.ss true = .ok outs
  steps : ∀ ao ∈ outs, 0 < ao.state.steps
  pairs : ∀ ao ∈ outs, ∀ io ∈ irOuts, checkMatchPair X.rr X.M X.f X.fr X.cuts st.ci cs.blk ao io = .ok ()

structure Parts (X : Ctx) (cs : CutSpec) where
  b : Ir.Block
  st : BlockStart
  irOuts : List IrSymOutcome
  block : X.blocks[cs.blk]? = some b
  start : startBlock X.M X.fr cs = .ok st
  irRun : runIrInsts X.M X.f cs.blk X.blocks st.nn b.insts.toList 0 st.env .tt [] [] 0 = .ok irOuts
  code : (∃ outs, Codes X cs st irOuts outs) ∨
    ∀ io ∈ irOuts, checkMatchPair X.rr X.M X.f X.fr (later X.cuts cs) st.ci cs.blk (stay st cs) io = .ok ()

theorem block_parts {X : Ctx} {cs : CutSpec} (h : BlockOk X cs) : Nonempty (Parts X cs) := by
  unfold BlockOk checkBlock at h
  split at h
  · cases h
  · rename_i b hb
    split at h
    · cases h
    · rename_i st hst
      split at h
      · cases h
      · rename_i irOuts hir
        refine ⟨⟨b, st, irOuts, hb, hst, hir, ?_⟩⟩
        rcases orElse_ok h with h | h
        · unfold checkCode at h
          split at h
          · cases h
          · rename_i outs hr
            have hall : ∀ ao ∈ outs, 0 < ao.state.steps ∧
                ∀ io ∈ irOuts, checkMatchPair X.rr X.M X.f X.fr X.cuts st.ci cs.blk ao io = .ok () := by
              intro ao hao
              have h := eachOk_ok h ao hao
              unfold checkRun at h
              split at h
              · cases h
              · rename_i hs
                exact ⟨Nat.pos_of_ne_zero hs, eachOk_ok h⟩
            exact .inl ⟨outs, hr, fun ao hao => (hall ao hao).1, fun ao hao => (hall ao hao).2⟩
        · exact .inr (eachOk_ok h)

structure Made (X : Ctx) (cs : CutSpec) (ρ : SymEnv) (io : IrSymOutcome) (m' : Ir.Mem) (a : X64.State) (cuts : List CutSpec)
    (ae : OutcomeEnd) (a' : X64.State) (n : Nat) : Prop where
  goes : (0 < n ∧ cuts = X.cuts) ∨ cuts = later X.cuts cs
  run : StepsUntil X.Stop n a a'
  at_ : EndAt X X.cuts ae a'
  ends : PairEnd X ρ ae io.end_ m' a'
  jump : ∀ tgt args, io.end_ = .jump tgt args → ∀ e, ArgVals X.T ρ args e →
    JumpTo X cuts ae (initState X.f tgt e m') m' a'
  code : CodeLoaded X.c a'.mem

theorem machine_part (G : Goals) {X : Ctx} (hX : LeafOk X) {cs : CutSpec} (hcs : cs ∈ X.cuts) (P : Parts X cs)
    {s : Ir.State} {a : X64.State} (hpc : a.rip = cs.pc) {vars : Nat → BitVec 64} (hS : StartOk X P.st s a vars)
    {ρ : SymEnv} (hv : ρ.vars = vars) (h0 : ρ.memAt 0 = a.mem) {io : IrSymOutcome} (hio : io ∈ P.irOuts)
    (hc : evalSymCond ρ io.cond = true) (hne : io.end_ ≠ .unreachable) {m' : Ir.Mem} (hF : IrFacts X.L X.c ρ io m') :
    ∃ cuts ae a' n, Made X cs ρ io m' a cuts ae a' n := by
  have R := hS.rel ρ hv h0
  have key : ∀ (cuts : List CutSpec) (ao : Outcome) (a' : X64.State) (n : Nat),
      (0 < n ∧ cuts = X.cuts) ∨ cuts = later X.cuts cs →
      checkMatchPair X.rr X.M X.f X.fr cuts P.st.ci cs.blk ao io = .ok () → evalSymCond ρ ao.cond = true →
      LogOk X ρ ao.state → StepsUntil X.Stop n a a' → MachRel ρ a.mem (Outcome.last X ao) a' →
      EndAt X X.cuts ao.end_ a' → ∃ cuts ae a' n, Made X cs ρ io m' a cuts ae a' n := by
    intro cuts ao a' n hg hp hacond hlog hrun hmach hend
    refine ⟨cuts, ao.end_, a', n, hg, hrun, hend,
      G.pair.ends X cuts P.st.ci cs.blk ao io ρ a.mem m' a' hX hp hacond hc R.canon R.env hF hlog hmach hend,
      fun tgt args he => G.jumps X cuts P.st.ci cs.blk ao io ρ a.mem m' a' tgt args he hX hp hacond hc R.canon R.env hF
        hlog hmach hend, ?_⟩
    have hw : (Outcome.last X ao).writes = ao.state.writes := by unfold Outcome.last; split <;> rfl
    rw [hmach.mem, hw]
    exact (G.mem.keep X ρ a.mem ao.state.writes R.env hlog.writes).code
  rcases P.code with ⟨outs, C⟩ | hstay
  · obtain ⟨ao, hao, hacond⟩ := G.paths.exist _ _ _ _ _ _ _ _ _ ρ C.run R.path
    have hp := C.pairs ao hao io hio
    have hlog := G.pair.logs X X.cuts P.st.ci cs.blk ao io ρ m' hX hp hacond hc hne R.canon R.env.entry hF
    obtain ⟨n, a', hrun, hmach, hcount, hend⟩ :=
      G.paths.real X ρ a.mem a X.cuts cs.blk _ P.st.ss true outs R.env C.run (hS.ci ▸ R.canon) R.mach ao hao hacond hlog
    have hpos := C.steps ao hao
    exact key X.cuts ao a' n (.inl ⟨by have := hS.steps; omega, rfl⟩) hp hacond hlog hrun hmach hend
  · have hp := hstay io hio
    have hlog := G.pair.logs X _ P.st.ci cs.blk (stay P.st cs) io ρ m' hX hp R.path hc hne R.canon R.env.entry hF
    exact key _ (stay P.st cs) a 0 (.inr rfl) hp R.path hlog .zero R.mach ⟨hcs, hpc⟩

theorem Reaches.back {X : Ctx} {a a' : X64.State} {out : Ir.End} (h : ReachStop X.Stop a a')
    (k : Reached X a' out) : Reached X a out := by
  cases out with
  | ret v m => obtain ⟨b, hb, he⟩ := k; exact ⟨b, h.trans hb, he⟩
  | trap kd site m => obtain ⟨b, t, hb, he⟩ := k; exact ⟨b, t, h.trans hb, he⟩
  | wrong w => trivial

theorem trap_end (G : Goals) {X : Ctx} {ae : OutcomeEnd} {k : Ir.TrapKind} {site : Option Nat}
    {m' : Ir.Mem} {a' : X64.State} (hE : EndAt X X.cuts ae a') (hP : TrapHere X ae k site m' a')
    (hcode : CodeLoaded X.c a'.mem) : Reached X a' (.trap k site m') := by
  obtain ⟨pc, stub, rfl, hmap, ht⟩ := hP
  obtain ⟨hpc, hdec⟩ := hE
  obtain ⟨t, hrt, hse⟩ := G.paths.stubs X a' stub hcode (by rw [hpc]; exact hdec) hmap
  exact ⟨a', t, .refl _, hrt, ht t hse⟩

theorem forever_of_blocks {Stop : X64.State → Prop} {P : X64.State → Prop}
    (h : ∀ a, P a → ∃ k b, 0 < k ∧ StepsUntil Stop k a b ∧ P b) {a : X64.State} (ha : P a) :
    ForeverStop Stop a := by
  let Q : X64.State → Prop := fun a => ∃ k b, StepsUntil Stop k a b ∧ P b
  have start : ∀ a, P a → Q a := fun a hp => ⟨0, a, .zero, hp⟩
  have next : ∀ a, Q a → ∃ b, (¬ Stop a ∧ X64.step a = .next b) ∧ Q b := by
    intro a hq
    have : ∃ k b, 0 < k ∧ StepsUntil Stop k a b ∧ P b := by
      obtain ⟨k, b, hs, hp⟩ := hq
      cases hs with
      | zero => exact h a hp
      | succ hns hst hr => exact ⟨_, b, Nat.succ_pos _, .succ hns hst hr, hp⟩
    obtain ⟨k, b, hk, hs, hp⟩ := this
    cases hs with
    | zero => omega
    | succ hns hst hr => exact ⟨_, ⟨hns, hst⟩, _, b, hr, hp⟩
  let step : {a // Q a} → {a // Q a} := fun x =>
    ⟨Classical.choose (next x.1 x.2), (Classical.choose_spec (next x.1 x.2)).2⟩
  let g : Nat → {a // Q a} := fun n => Nat.rec ⟨a, start a ha⟩ (fun _ x => step x) n
  exact ⟨fun n => (g n).1, rfl, fun i => (Classical.choose_spec (next (g i).1 (g i).2)).1⟩

inductive BlockRes (X : Ctx) (n : RunLen) (E : Ir.End → Prop) (k : Nat) (a : X64.State) : Prop where
  | stop (out : Ir.End) : E out → Reached X a out → BlockRes X n E k a
  | jump (cs : CutSpec) (s : Ir.State) (a' : X64.State) (j : RunLen) : cs ∈ X.cuts → j < n →
      StepsUntil X.Stop k a a' → CutRelX64 X.T X.L X.c X.f cs X.a0 s a' → IrEndsInitN X.W X.M j s E →
      BlockRes X n E k a

theorem len_trans {a b c : RunLen} (h : a < b) (k : b < c) : a < c := by
  cases a <;> cases b <;> try exact h.elim
  all_goals cases c <;> try exact k.elim
  · exact Nat.lt_trans (m := _) h k
  · trivial
  · exact ⟨h.1.trans k.1, Nat.lt_trans k.2 h.2⟩

inductive BlockGo (X : Ctx) (n : RunLen) (E : Ir.End → Prop) (cs : CutSpec) (a : X64.State) : Prop where
  | stop (out : Ir.End) : E out → Reached X a out → BlockGo X n E cs a
  | jump (cs' : CutSpec) (s : Ir.State) (a' : X64.State) (k : Nat) (j : RunLen) : cs' ∈ X.cuts → j < n →
      0 < k → StepsUntil X.Stop k a a' → CutRelX64 X.T X.L X.c X.f cs' X.a0 s a' → IrEndsInitN X.W X.M j s E →
      BlockGo X n E cs a
  | fall (cs' : CutSpec) (s : Ir.State) (a' : X64.State) (k : Nat) (j : RunLen) : cs' ∈ X.cuts → j < n →
      cs.blk < cs'.blk → StepsUntil X.Stop k a a' → CutRelX64 X.T X.L X.c X.f cs' X.a0 s a' →
      IrEndsInitN X.W X.M j s E → BlockGo X n E cs a

theorem block_go (G : Goals) {X : Ctx} (hX : LeafOk X) {cs : CutSpec} (hcs : cs ∈ X.cuts) (hB : BlockOk X cs)
    {s : Ir.State} {a : X64.State} (hcut : CutRelX64 X.T X.L X.c X.f cs X.a0 s a) {n : RunLen} {E : Ir.End → Prop}
    (hnw : ∀ w, ¬ E (.wrong w)) (hend : IrEndsInitN X.W X.M n s E) : BlockGo X n E cs a := by
  obtain ⟨P⟩ := block_parts hB
  obtain ⟨vars, hS⟩ := G.cut.starts X cs s a P.st hX hcs hcut P.start
  let ρ0 : SymEnv := ⟨vars, fun _ => a.mem, X.L.entrySp⟩
  have R0 := hS.rel ρ0 rfl rfl
  obtain ⟨e, hfr, _⟩ := hcut.frame
  have hs : s = initState X.f cs.blk e s.mem := by
    obtain ⟨frames, mem⟩ := s
    simp only at hfr
    rw [hfr]; rfl
  rw [hs] at hend
  obtain ⟨io, hio, ρ, m', hv, h0, hc, hF, hout⟩ := ir_block hcut.layout (Cut.resolved hX.cuts).target hX.body hX.ops P.block hnw P.irRun
    (R0.ir ⟨X.f, cs.blk, 0, e, [], .none⟩ (by rw [hfr]; exact List.mem_cons_self)) hS.envLe R0.nonNeg hcut.mem R0.env.thread hend
  have hne : io.end_ ≠ .unreachable := by
    cases hout with
    | ret _ _ hi _ => rw [hi]; exact nofun
    | trap _ _ hi => rw [hi]; exact nofun
    | jump _ _ _ _ hi _ _ _ => rw [hi]; exact nofun
  obtain ⟨cuts, ae, a', k, R⟩ := machine_part G hX hcs P hcut.pc hS hv h0 hio hc hne hF
  have hP := R.ends
  have hrun := R.run
  cases hout with
  | ret val v hi hr he =>
    rw [hi] at hP
    exact .stop _ he (Reaches.back ⟨k, hrun⟩ ⟨a', .refl _, hP v hr⟩)
  | trap kd site hi he =>
    rw [hi] at hP
    exact .stop _ he (Reaches.back ⟨k, hrun⟩ (trap_end G R.at_ hP R.code))
  | jump tgt args e' j hi ha hj hjr =>
    cases R.jump tgt args hi e' ha with
    | dead h => exact (h.no_end hj hnw hjr).elim
    | ret v hs hx =>
      obtain ⟨t, ht, hst⟩ := hs
      obtain ⟨_, _, hj'⟩ := ht.ends hj hjr
      exact .stop _ (A64Leaf.irEndsInitN_step_fin hj' hst) (Reaches.back ⟨k, hrun⟩ ⟨a', .refl _, hx⟩)
    | trap kd site hs hx =>
      obtain ⟨t, ht, hst⟩ := hs
      obtain ⟨_, _, hj'⟩ := ht.ends hj hjr
      exact .stop _ (A64Leaf.irEndsInitN_step_fin hj' hst) (Reaches.back ⟨k, hrun⟩ (trap_end G R.at_ hx R.code))
    | cut cs' e'' hin hth hcr =>
      obtain ⟨j', hj', hjr'⟩ := hth.ends hj hjr
      rcases R.goes with ⟨hk, rfl⟩ | rfl
      · exact .jump cs' _ a' k j' hin hj' hk hrun hcr hjr'
      · obtain ⟨h1, h2⟩ := List.mem_filter.mp hin
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        exact .fall cs' _ a' k j' h1 hj' h2.2 hrun hcr hjr'

theorem block_step (G : Goals) {X : Ctx} (hX : LeafOk X) (hB : ∀ cs ∈ X.cuts, BlockOk X cs) {cs : CutSpec} (hcs : cs ∈ X.cuts)
    {s : Ir.State} {a : X64.State} (hcut : CutRelX64 X.T X.L X.c X.f cs X.a0 s a) {n : RunLen} {E : Ir.End → Prop}
    (hnw : ∀ w, ¬ E (.wrong w)) (hend : IrEndsInitN X.W X.M n s E) : ∃ k, 0 < k ∧ BlockRes X n E k a := by
  suffices H : ∀ (d : Nat) (cs : CutSpec), X.blocks.size - cs.blk = d → cs ∈ X.cuts → ∀ (s : Ir.State) (a : X64.State)
      (n : RunLen), CutRelX64 X.T X.L X.c X.f cs X.a0 s a → IrEndsInitN X.W X.M n s E →
      ∃ k, 0 < k ∧ BlockRes X n E k a from H _ cs rfl hcs s a n hcut hend
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro cs hd hcs s a n hcut hend
    cases block_go G hX hcs (hB cs hcs) hcut hnw hend with
    | stop out he h => exact ⟨1, Nat.one_pos, .stop out he h⟩
    | jump cs' s' a' k j hin hj hk hrun hcr hr => exact ⟨k, hk, .jump cs' s' a' j hin hj hrun hcr hr⟩
    | fall cs' s' a' k j hin hj hlt hrun hcr hr =>
      obtain ⟨P⟩ := block_parts (hB cs' hin)
      have hsz := (Array.getElem?_eq_some_iff.mp P.block).1
      obtain ⟨l, hl, hres⟩ := ih _ (hd ▸ Nat.sub_lt_sub_left (Nat.lt_trans hlt hsz) hlt) cs' rfl hin s' a' j hcr hr
      cases hres with
      | stop out he h => exact ⟨1, Nat.one_pos, .stop out he (Reaches.back ⟨k, hrun⟩ h)⟩
      | jump cs'' s'' a'' j' hin' hj' hrun' hcr' hr' =>
        exact ⟨k + l, by omega, .jump cs'' s'' a'' j' hin' (len_trans hj' hj) (hrun.trans hrun') hcr' hr'⟩

theorem run_ends (G : Goals) {X : Ctx} (hX : LeafOk X) (hB : ∀ cs ∈ X.cuts, BlockOk X cs) {E : Ir.End → Prop} (hnw : ∀ w, ¬ E (.wrong w)) :
    ∀ (n : Nat) (cs : CutSpec), cs ∈ X.cuts → ∀ (s : Ir.State) (a : X64.State),
      CutRelX64 X.T X.L X.c X.f cs X.a0 s a → IrEndsInitN X.W X.M (.fin n) s E →
      ∃ out, E out ∧ Reached X a out := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro cs hcs s a hcut hend
    obtain ⟨k, _, hr⟩ := block_step G hX hB hcs hcut hnw hend
    cases hr with
    | stop out he h => exact ⟨out, he, h⟩
    | jump cs' s' a' j hcs' hj hst hcut' hend' =>
      obtain ⟨j, rfl, hj⟩ := RunLen.lt_fin hj
      obtain ⟨out, he, h⟩ := ih j hj cs' hcs' s' a' hcut' hend'
      exact ⟨out, he, Reaches.back ⟨k, hst⟩ h⟩

theorem run_forever (G : Goals) {X : Ctx} (hX : LeafOk X) (hB : ∀ cs ∈ X.cuts, BlockOk X cs) {cs : CutSpec} (hcs : cs ∈ X.cuts)
    {s : Ir.State} {a : X64.State} (hcut : CutRelX64 X.T X.L X.c X.f cs X.a0 s a)
    (hrun : IrForeverInit X.W X.M s) : ForeverStop X.Stop a := by
  refine forever_of_blocks (P := fun a => ∃ cs ∈ X.cuts, ∃ s, CutRelX64 X.T X.L X.c X.f cs X.a0 s a ∧
    IrForeverInit X.W X.M s) ?_ ⟨cs, hcs, s, hcut, hrun⟩
  intro a ⟨cs, hcs, s, hcut, hrun⟩
  obtain ⟨k, hk, hr⟩ := block_step G hX hB hcs hcut (E := fun _ => False) (n := .inf) (fun _ h => h) hrun
  cases hr with
  | stop _ he _ => exact he.elim
  | jump cs' s' a' j hcs' hj hst hcut' hend' =>
    cases RunLen.lt_inf hj
    exact ⟨k, a', hk, hst, cs', hcs', s', hcut', hend'⟩

def EndReached (X : Ctx) (s : Ir.State) (a : X64.State) : Prop :=
  ∃ e, Ir.Ends X.W X.M s [] e ∧ (∀ w, e ≠ .wrong w) ∧ Reached X a e

theorem run_machine (G : Goals) {X : Ctx} (hX : LeafOk X) (hB : ∀ cs ∈ X.cuts, BlockOk X cs) {cs : CutSpec} (hcs : cs ∈ X.cuts)
    {s : Ir.State} {a : X64.State} (hcut : CutRelX64 X.T X.L X.c X.f cs X.a0 s a) :
    GoesWrong X.W X.M s ∨ EndReached X s a ∨ (Ir.Forever X.W X.M s ∧ ForeverStop X.Stop a) := by
  let D : Ir.State → X64.State → Prop := fun s a => GoesWrong X.W X.M s ∨ EndReached X s a
  let Q : Ir.State → X64.State → Prop := fun s a => ¬ D s a ∧ ∃ cs ∈ X.cuts, CutRelX64 X.T X.L X.c X.f cs X.a0 s a
  have next : ∀ s a, Q s a → ∃ s' a' k, Ir.Plus X.W X.M s s' ∧ 0 < k ∧ StepsUntil X.Stop k a a' ∧ Q s' a' := by
    intro s a ⟨hn, cs, hcs, hcut⟩
    obtain ⟨k, hk, hr⟩ := block_step G hX hB hcs hcut (E := fun e => Ir.Ends X.W X.M s [] e) (n := .after s 0)
      (fun w h => hn (.inl ⟨w, h⟩)) ⟨.here, fun _ h => h⟩
    cases hr with
    | stop out he h =>
      exact (hn (.inr ⟨out, he, fun w hw => hn (.inl ⟨w, hw ▸ he⟩), h⟩)).elim
    | jump cs' s' a' j hcs' hj hst hcut' hend' =>
      obtain ⟨i, rfl, hi⟩ := RunLen.lt_after hj
      have hp := hend'.1.plus hi
      refine ⟨s', a', k, hp, hk, hst, ?_, cs', hcs', hcut'⟩
      rintro (⟨w, hw⟩ | ⟨e, he, hnw, hr⟩)
      · exact hn (.inl ⟨w, hw.pre hp.runs⟩)
      · exact hn (.inr ⟨e, he.pre hp.runs, hnw, Reaches.back ⟨k, hst⟩ hr⟩)
  by_cases hd : D s a
  · rcases hd with h | h
    · exact .inl h
    · exact .inr (.inl h)
  have hq : Q s a := ⟨hd, cs, hcs, hcut⟩
  refine .inr (.inr ⟨?_, ?_⟩)
  · exact Ir.forever_of (P := fun s => ∃ a, Q s a) (fun s ⟨a, h⟩ => by
      obtain ⟨s', a', _, hp, _, _, h'⟩ := next s a h
      exact ⟨s', hp, a', h'⟩) ⟨a, hq⟩
  · exact forever_of_blocks (P := fun a => ∃ s, Q s a) (fun a ⟨s, h⟩ => by
      obtain ⟨s', a', k, _, hk, hst, h'⟩ := next s a h
      exact ⟨k, a', hk, hst, s', h'⟩) ⟨s, hq⟩

theorem leaf_opens {rr : X64.Reg} {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {c : Code}
    {hint : A64Leaf.FnHint} {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    (hfr : FrameIsHint)
    (h : checkClosedAtX64 rr cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) :
    ∃ cuts blocks, LeafOk ⟨cfg, W, M, f, c, hint, tenv, L, a0, cuts, blocks, rr, true⟩ ∧
      ∀ cs ∈ cuts, BlockOk ⟨cfg, W, M, f, c, hint, tenv, L, a0, cuts, blocks, rr, true⟩ cs := by
  unfold checkClosedAtX64 at h
  split at h
  · cases h
  · rename_i fr cuts hrc
    split at h
    · cases h
    · rename_i blocks hbody
      split at h
      · cases h
      · rename_i hops
        have : fr = L.frame := (hfr M c hint tenv f fr cuts 0 hrc).1.trans hL.symm
        subst this
        have hi : L.frame.inn = 0 := by rw [hL]; rfl
        exact ⟨cuts, blocks, ⟨hbody, hops, by show resolveCuts M c hint tenv f L.frame.inn = _; rw [hi]; exact hrc, hE.layout, fun _ => hE.retOut, hE.sp⟩, eachOk_ok h⟩

theorem Reaches.closed {W : Ir.World} {M M' : Ir.Module} {f : Ir.FnId} (C : Leaf.Live.Closed W M M' f) {L : Layout}
    {c : Code} {tenv : TrapEnv} {a0 a : X64.State} {out : Ir.End} (h : Reaches M' f L c tenv a0 a out) :
    Reaches M f L c tenv a0 a out := by
  cases out with
  | ret v m => obtain ⟨b, hb, he⟩ := h; exact ⟨b, hb, closed_exit C he⟩
  | trap k site m => exact h
  | wrong w => trivial

theorem leaf_open (G : Goals) {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {c : Code}
    {hint : A64Leaf.FnHint} {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    (hck : checkLeafX64 cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) :
    ∃ M' cuts blocks, Leaf.Live.Closed W M M' f ∧
      LeafOk ⟨cfg, W, M', f, c, hint, tenv, L, a0, cuts, blocks, X64.Reg.rax, true⟩ ∧
      (∀ cs ∈ cuts, BlockOk ⟨cfg, W, M', f, c, hint, tenv, L, a0, cuts, blocks, X64.Reg.rax, true⟩ cs) ∧
      ∃ cs ∈ cuts, CutRelX64 M'.tab.types L c f cs a0 (initLeafIrState M' f args m0) a0 := by
  obtain ⟨_, M', hM, hck'⟩ := accepted_parts hck
  have C := G.close W M M' f hM
  have hE' := closed_entry C hE
  obtain ⟨cuts, blocks, hX, hB⟩ := leaf_opens (W := W) G.cut.frame hck' hL hE'
  exact ⟨M', cuts, blocks, C, hX, hB, G.cut.entry _ args m0 hX hE'⟩

theorem leaf_sound_of (G : Goals) : LeafSoundX64 := by
  intro cfg W M f c hint tenv L args m0 a0 out hck hL hE hend
  by_cases hnw : ∀ w, out ≠ .wrong w
  · obtain ⟨M', cuts, blocks, C, hX, hB, cs, hcs, hcut⟩ := leaf_open G (W := W) hck hL hE
    obtain ⟨n, hn⟩ := A64Leaf.irEndsInit_to_N (C.ends args m0 out hend)
    obtain ⟨_, rfl, hr⟩ := run_ends G hX hB (fun w h => hnw w h.symm) n cs hcs _ _ hcut hn
    exact Reaches.closed C (reachesAt_rax hr.at_)
  · cases out with
    | wrong w => trivial
    | ret v m => exact absurd (fun w h => nomatch h) hnw
    | trap k site m => exact absurd (fun w h => nomatch h) hnw

theorem leaf_forever_of (G : Goals) : LeafForeverX64 := by
  intro cfg W M f c hint tenv L args m0 a0 hck hL hE hrun
  obtain ⟨M', cuts, blocks, C, hX, hB, cs, hcs, hcut⟩ := leaf_open G (W := W) hck hL hE
  exact run_forever G hX hB hcs hcut (C.forever args m0 hrun)

theorem closedAt_sound (G : Goals) {rr : X64.Reg} {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {f : Ir.FnId}
    {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    {out : Ir.End} (hck : checkClosedAtX64 rr cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) (hend : IrEndsInit W M (initLeafIrState M f args m0) out) :
    ReachesAt rr M f L c tenv a0 a0 out := by
  by_cases hnw : ∀ w, out ≠ .wrong w
  · obtain ⟨cuts, blocks, hX, hB⟩ := leaf_opens (W := W) G.cut.frame hck hL hE
    obtain ⟨cs, hcs, hcut⟩ := G.cut.entry _ args m0 hX hE
    obtain ⟨n, hn⟩ := A64Leaf.irEndsInit_to_N hend
    obtain ⟨_, rfl, hr⟩ := run_ends G hX hB (fun w h => hnw w h.symm) n cs hcs _ _ hcut hn
    exact hr.at_
  · cases out with
    | wrong w => trivial
    | ret v m => exact absurd (fun w h => nomatch h) hnw
    | trap k site m => exact absurd (fun w h => nomatch h) hnw

theorem closedAt_forever (G : Goals) {rr : X64.Reg} {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {f : Ir.FnId}
    {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    (hck : checkClosedAtX64 rr cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) (hrun : IrForeverInit W M (initLeafIrState M f args m0)) :
    ForeverStop (leafStop c tenv (retAddr L a0)) a0 := by
  obtain ⟨cuts, blocks, hX, hB⟩ := leaf_opens (W := W) G.cut.frame hck hL hE
  obtain ⟨cs, hcs, hcut⟩ := G.cut.entry _ args m0 hX hE
  exact run_forever G hX hB hcs hcut hrun

inductive MachineRun (W : Ir.World) (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv)
    (a0 : X64.State) (s : Ir.State) : Prop where
  | wrong : GoesWrong W M s → MachineRun W M f L c tenv a0 s
  | ends (e : Ir.End) : Ir.Ends W M s [] e → (∀ w, e ≠ .wrong w) → Reaches M f L c tenv a0 a0 e →
      MachineRun W M f L c tenv a0 s
  | forever : Ir.Forever W M s → ForeverStop (leafStop c tenv (retAddr L a0)) a0 → MachineRun W M f L c tenv a0 s

theorem machine_run_of (G : Goals) {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {c : Code}
    {hint : A64Leaf.FnHint} {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    (hck : checkLeafX64 cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) : MachineRun W M f L c tenv a0 (initLeafIrState M f args m0) := by
  obtain ⟨M', cuts, blocks, C, hX, hB, cs, hcs, hcut⟩ := leaf_open G (W := W) hck hL hE
  rcases run_machine G hX hB hcs hcut with ⟨w, h⟩ | ⟨e, h, hnw, hr⟩ | ⟨h, hr⟩
  · exact .wrong ⟨w, C.back args m0 _ h⟩
  · exact .ends e (C.back args m0 _ h) hnw (Reaches.closed C (reachesAt_rax hr.at_))
  · exact .forever (C.backForever args m0 h) hr

theorem ir_forever_goal : IrForeverGoal := by
  intro X blk b nn e m env ρ0 outs hX hb hrun henv hle hnn hmem hthr hend
  obtain ⟨io, hio, ρ, m', hv, h0, hc, hF, hout⟩ := ir_block (E := fun _ => False) (n := .inf) hX.layout (Cut.resolved hX.cuts).target hX.body
    hX.ops hb (fun _ h => h) hrun henv hle hnn hmem hthr hend
  cases hout with
  | ret _ _ _ _ he => exact he.elim
  | trap _ _ _ he => exact he.elim
  | jump tgt args e' j hi ha hj hr =>
    cases RunLen.lt_inf hj
    exact ⟨io, hio, ρ, m', tgt, args, e', hv, h0, hc, hF, hi, ha, hr⟩

theorem goals_of (hdec : DecodeGoal) (halu : AluGoal) (hshift : ShiftGoal) (hmem : MemGoal)
    (hpaths : DecodeGoal → AluGoal → ShiftGoal → MemGoal → PathsGoal)
    (hpair : MemGoal → PairGoal) (hjump : MemGoal → JumpEnds) (hcut : MemGoal → CutGoal) : Goals :=
  ⟨hjump hmem, hmem, hpaths hdec halu hshift hmem, hpair hmem, hcut hmem, close_goal⟩

end X64Leaf.Sim
