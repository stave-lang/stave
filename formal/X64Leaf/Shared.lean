import X64Leaf.Rel
import A64Leaf.BlockSound

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (Code CheckConfig SymExpr SymEnv IrSymOutcome evalSymExpr evalSymCond MemIrStepOk IrWritesCodeDisj
  IrReadsFrameDisj IrEnvFindRel IrEnvMemLe NonNegVarsOk IrEndsInitN RunLen IrSymRunRes ValRep runIrInsts
  checkLeafBodyOps)

def armLayout (L : Layout) : A64Leaf.Layout :=
  { codeSpan := L.codeSpan
    frameSpan := L.frameSpan
    guardSpan := L.guardSpan
    entrySp := L.entrySp + 8#64
    frameMode := .leafFrame (16 + L.frame.locals) L.frame.holes
    thread := L.thread }

theorem frame_ok_locals {fr : Frame} (h : fr.ok = true) : fr.locals % 16 = 0 ∧ fr.locals ≤ 2 ^ 30 := by
  simp only [Frame.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩

theorem frame_ok_holes {fr : Frame} (h : fr.ok = true) {p : Nat × Nat} (hp : p ∈ fr.holes) : 16 ≤ p.1 ∧ p.1 + p.2 ≤ 16 + fr.locals := by
  simp only [Frame.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  exact h.1.2.1 p hp

theorem frame_ok_saved {fr : Frame} (h : fr.ok = true) {p : X64.Reg × Nat} (hp : p ∈ fr.saved) : fr.clear (Frame.slot p.2) 8 = true := by
  simp only [Frame.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  exact h.1.2.2 p hp

theorem frame_ok_inn {fr : Frame} (h : fr.ok = true) : fr.inn ≤ 2 ^ 20 := by
  simp only [Frame.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h.2.1

theorem frame_ok_one {fr : Frame} (h : fr.ok = true) : fr.holes = [] ∨ fr.inn = 0 := by
  simp only [Frame.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  exact h.2.2

theorem clear_high {fr : Frame} (h : fr.ok = true) {rel : Int} {n : Nat} (hr : -8 ≤ rel) : fr.clear rel n = true := by
  refine A64Leaf.Holes.apart_above (m := 16 + fr.locals) (fun p hp => (frame_ok_holes h hp).2) ?_
  simp only [Frame.low]
  omega

theorem clear_low {fr : Frame} (h : fr.ok = true) {rel : Int} {n : Nat} (hr : rel + (n : Int) ≤ fr.low + 16) (hl : fr.low ≤ rel) :
    fr.clear rel n = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  have := frame_ok_holes h hp
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

def ArgVals (T : Ir.Types) (ρ : SymEnv) (args : List (Ir.Vid × Ir.Ty × SymExpr)) (e : Ir.Env) : Prop :=
  ∀ p ∈ args, ∃ v, e[p.1]? = some v ∧ ValRep T p.2.1 v (evalSymExpr ρ p.2.2)

def RetVal (M : Ir.Module) (f : Ir.FnId) (ρ : SymEnv) (val : Option (Ir.Ty × SymExpr)) (v : Option Ir.Val) : Prop :=
  val.map Prod.fst = (M.head? f).bind Ir.Head.ret ∧
  match val, v with
  | none, none => True
  | some (t, e), some y => ValRep M.tab.types t y (evalSymExpr ρ e)
  | _, _ => False

structure IrFacts (L : Layout) (c : Code) (ρ : SymEnv) (io : IrSymOutcome) (m : Ir.Mem) : Prop where
  step : MemIrStepOk (armLayout L) ρ io.writes io.reads
  all : ∀ w ∈ io.writes, w.space = .irMem
  code : IrWritesCodeDisj c ρ io.writes
  reads : IrReadsFrameDisj (armLayout L) ρ io.reads
  ok : m.Ok
  disjoint : DisjointMem L m
  text : A64Leaf.CodeMatchesText c m
  agree : MemAgree m (ρ.memAt io.writes.length)
  thread : m.thread = L.thread

def initState (f : Ir.FnId) (blk : Ir.Bid) (e : Ir.Env) (m : Ir.Mem) : Ir.State :=
  ⟨[⟨f, blk, 0, e, [], .none⟩], m⟩

inductive IrEndOk (W : Ir.World) (M : Ir.Module) (f : Ir.FnId) (ρ : SymEnv) (n : RunLen) (io : IrSymOutcome)
    (m : Ir.Mem) (E : Ir.End → Prop) : Prop where
  | ret (val : Option (Ir.Ty × SymExpr)) (v : Option Ir.Val) :
      io.end_ = .ret val → RetVal M f ρ val v → E (.ret v m) → IrEndOk W M f ρ n io m E
  | trap (k : Ir.TrapKind) (site : Option Nat) :
      io.end_ = .trap k site → E (.trap k site m) → IrEndOk W M f ρ n io m E
  | jump (tgt : Ir.Bid) (args : List (Ir.Vid × Ir.Ty × SymExpr)) (e : Ir.Env) (k : RunLen) :
      io.end_ = .jump tgt args → ArgVals M.tab.types ρ args e → k < n →
      IrEndsInitN W M k (initState f tgt e m) E → IrEndOk W M f ρ n io m E

theorem home_fs {M : Ir.Module} (h : isLeafTarget M.tab.target = true) : A64Leaf.homeOf M = A64Leaf.threadVar := by
  unfold A64Leaf.homeOf
  cases hx : A64Leaf.inX28 M.tab.target with
  | false => rfl
  | true =>
    unfold A64Leaf.inX28 at hx
    rw [eq_of_beq hx] at h
    exact absurd h (by decide +kernel)

theorem ir_block {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid} {blocks : Array Ir.Block}
    {L : Layout} {c : Code} {b : Ir.Block} {nn : List Nat} {E : Ir.End → Prop} {n : RunLen} {e : Ir.Env} {m : Ir.Mem}
    {env : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ0 : SymEnv} {outs : List IrSymOutcome}
    (hL : L.Ok c) (ht : isLeafTarget M.tab.target = true) (hbody : M.body? f = some blocks) (hops : checkLeafBodyOps M blocks = .ok ())
    (hb : blocks[blk]? = some b) (hnw : ∀ w, ¬ E (.wrong w))
    (hrun : runIrInsts M f blk blocks nn b.insts.toList 0 env .tt [] [] 0 = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ0 e env) (hle : IrEnvMemLe 0 env) (hnn : NonNegVarsOk ρ0 nn)
    (hmem : MemRel L c m (ρ0.memAt 0)) (hthr : ρ0.vars A64Leaf.threadVar = L.thread)
    (hend : IrEndsInitN W M n (initState f blk e m) E) :
    ∃ io ∈ outs, ∃ ρ m', ρ.vars = ρ0.vars ∧ ρ.memAt 0 = ρ0.memAt 0 ∧ evalSymCond ρ io.cond = true ∧
      IrFacts L c ρ io m' ∧ IrEndOk W M f ρ n io m' E := by
  have hblocks : ∀ bi, blocks[bi]? = M.block? f bi := fun bi => by
    unfold Ir.Module.block?
    rw [hbody]; rfl
  obtain ⟨io, hio, hres⟩ := A64Leaf.runIrInsts_sound (L := armLayout L) (aTpl := A64.State.empty) ⟨hL.code, hL.codeFits⟩
    (A64Leaf.checkLeafBodyOps_block_props hops) hblocks hb hnw (home_fs ht) b.insts.toList 0 e m env ρ0 .tt [] [] 0 n outs
    List.drop_zero hrun henv hle hnn rfl ⟨.tt, trivial, fun _ => rfl⟩
    ⟨rfl, fun _ h => nomatch h⟩ (fun _ h => nomatch h)
    ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ hk => absurd hk (Nat.not_lt_zero _),
      fun _ hk => absurd hk (Nat.not_lt_zero _), (fun _ h => nomatch h), .of hthr (fun _ h => nomatch h)⟩
    (fun _ h => nomatch h) (fun _ h => nomatch h) hmem.ok ⟨hmem.thread, hmem.disjoint⟩ hmem.text hmem.agree hend
  refine ⟨io, hio, ?_⟩
  cases hres with
  | ret ρ val v m' hv _ hm hc hi ho hty hr hst hall hcd hrd _ hmO hd hcm hag =>
    refine ⟨ρ, m', hv, hm 0 (Nat.le_refl _), hc, ⟨hst, hall, hcd, hrd, hmO, hd.apart, hcm, hag, hd.thread⟩, ?_⟩
    refine .ret val v hi ⟨hty, ?_⟩ ho
    cases val <;> cases v <;> exact hr
  | jump ρ tgt args e' m' hv _ hm hc hi ha hru hst hall hcd hrd _ hmO hd hcm hag _ =>
    obtain ⟨k, hk, hkr⟩ := hru
    exact ⟨ρ, m', hv, hm 0 (Nat.le_refl _), hc, ⟨hst, hall, hcd, hrd, hmO, hd.apart, hcm, hag, hd.thread⟩,
      .jump tgt args e' k hi ha hk hkr⟩
  | trap ρ k site m' hv _ hm hc hi ho hst hall hcd hrd _ hmO hd hcm hag =>
    exact ⟨ρ, m', hv, hm 0 (Nat.le_refl _), hc, ⟨hst, hall, hcd, hrd, hmO, hd.apart, hcm, hag, hd.thread⟩, .trap k site hi ho⟩
  | wrong w ho => exact absurd ho (hnw w)

inductive Through (W : Ir.World) (M : Ir.Module) : Ir.State → Ir.State → Prop where
  | here (s : Ir.State) : Through W M s s
  | more {s s' s'' : Ir.State} :
      (∀ ch, Ir.step W.toFixed M ch s = .next s') → Through W M s' s'' → Through W M s s''

theorem pred_lt {k n : RunLen} (h : k < n) : k.pred < n := by
  cases k <;> cases n <;> first
    | exact (h : False).elim
    | exact (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) h : _ - 1 < _)
    | trivial
    | exact ⟨h.1, Nat.lt_succ_of_lt h.2⟩

theorem Through.ends {W : Ir.World} {M : Ir.Module} {s s' : Ir.State} (h : Through W M s s') {k n : RunLen}
    {E : Ir.End → Prop} (hk : k < n) (he : IrEndsInitN W M k s E) : ∃ j, j < n ∧ IrEndsInitN W M j s' E := by
  induction h generalizing k with
  | here => exact ⟨k, hk, he⟩
  | more hs _ ih =>
    obtain ⟨_, rfl, hr⟩ := A64Leaf.irEndsInitN_step_next he hs
    exact ih (pred_lt hk) hr

def Dead (W : Ir.World) (M : Ir.Module) (s : Ir.State) : Prop :=
  ∃ t w, Through W M s t ∧ ∀ ch, Ir.step W.toFixed M ch t = .fin (.wrong w)

theorem Dead.no_end {W : Ir.World} {M : Ir.Module} {s : Ir.State} (h : Dead W M s) {k n : RunLen}
    {E : Ir.End → Prop} (hk : k < n) (hnw : ∀ w, ¬ E (.wrong w)) (he : IrEndsInitN W M k s E) : False := by
  obtain ⟨t, w, ht, hs⟩ := h
  obtain ⟨j, _, hj⟩ := ht.ends hk he
  exact hnw w (A64Leaf.irEndsInitN_step_fin hj hs)

def IrForeverInit (W : Ir.World) (M : Ir.Module) (s : Ir.State) : Prop :=
  ∃ g : Nat → Ir.State, g 0 = s ∧ ∀ i, A64Leaf.IrStepInit W M (g i) (g (i + 1))

theorem Through.forever {W : Ir.World} {M : Ir.Module} {s s' : Ir.State} (h : Through W M s s')
    (hf : IrForeverInit W M s) : IrForeverInit W M s' := by
  induction h with
  | here => exact hf
  | more hs _ ih =>
    obtain ⟨g, h0, hg⟩ := hf
    refine ih ⟨fun i => g (i + 1), ?_, fun i => hg (i + 1)⟩
    obtain ⟨_, ch, hst⟩ := hg 0
    rw [h0, hs ch] at hst
    exact (Ir.Out.next.inj hst).symm

end X64Leaf
