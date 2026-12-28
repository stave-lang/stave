import X64Leaf.Sim.Accept
import A64Leaf.WholeDefs

set_option autoImplicit false

namespace X64Leaf.Sim.Flow

open X64 (MemFn Exec)
open A64Leaf (Code TrapEnv SymExpr SymCond SymEnv SymWrite SymRead evalSymExpr evalSymCond simpAnd simpNot
  normCond unsat eval_normCond eval_simpAnd eval_simpNot unsat_sound CanonIntsOk trapKindCode trapKindOfCode)

theorem code_read {c : Code} {g : MemFn} (h : CodeLoaded c g) {a : BitVec 64} {b : BitVec 8}
    (hr : c.readU8 a = some b) : g a = some b := by
  have hr' := hr
  unfold Code.readU8 at hr'
  split at hr'
  · rename_i hb
    have he : c.base + BitVec.ofNat 64 (a.toNat - c.base.toNat) = a := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := a.isLt
      omega
    have h1 := h _ hb.2
    rw [he] at h1
    rw [h1, hr]
  · cases hr'

theorem read_inBounds {c : Code} (hf : c.base.toNat + c.bytes.size ≤ 2 ^ 64) {a : BitVec 64} {b : BitVec 8}
    (hr : c.readU8 a = some b) : c.inBounds a 1 = true := by
  unfold Code.readU8 at hr
  split at hr
  · rename_i hb
    simp only [Code.inBounds, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · cases hr

theorem fetch_more {c : Code} {g : MemFn} (hg : CodeLoaded c g) :
    ∀ (n : Nat) (a : BitVec 64), ∃ more, X64.fetch g a n = X64.fetch c.readU8 a n ++ more := by
  intro n
  induction n with
  | zero => intro a; exact ⟨[], rfl⟩
  | succ n ih =>
    intro a
    cases h : c.readU8 a with
    | none => exact ⟨X64.fetch g a (n + 1), by simp [X64.fetch, h]⟩
    | some b =>
      obtain ⟨more, hm⟩ := ih (a + 1#64)
      exact ⟨more, by simp [X64.fetch, h, code_read hg h, hm]⟩

theorem decoded_read (hd : DecodeGoal) {c : Code} {pc : BitVec 64} {i : X64.Instr} {n : Nat}
    (h : decodeAt c pc = some (i, n)) : ∃ b, c.readU8 pc = some b := by
  have hl := hd _ [] i n h
  cases hr : c.readU8 pc with
  | some b => exact ⟨b, rfl⟩
  | none =>
    have : X64.fetch c.readU8 pc X64.maxLen = [] := by simp [X64.fetch, X64.maxLen, hr]
    rw [this] at hl
    simp at hl
    omega

def outOf (a : X64.State) (bytes : List (BitVec 8)) : Exec X64.State → X64.StepOut
  | .ok s => .next s
  | .error (.fault k) => .fault k a
  | .error .unmodeled => .unmodeled bytes a

theorem step_exec (hd : DecodeGoal) {c : Code} {a : X64.State} (hc : CodeLoaded c a.mem) {i : X64.Instr} {n : Nat}
    (h : decodeAt c a.rip = some (i, n)) :
    X64.step a = outOf a (X64.fetch a.mem a.rip X64.maxLen) (X64.execInstr a (a.rip + BitVec.ofNat 64 n) i) := by
  obtain ⟨more, hm⟩ := fetch_more hc X64.maxLen a.rip
  obtain ⟨b, hb⟩ := decoded_read hd h
  have hdec : X64.decode (X64.fetch a.mem a.rip X64.maxLen) = some (i, n) := by
    rw [hm]; exact (hd _ more i n h).2.2.2
  have hne : (X64.fetch a.mem a.rip X64.maxLen).isEmpty = false := by
    simp [X64.fetch, X64.maxLen, code_read hc hb]
  unfold X64.step
  simp only [hne, hdec]
  cases X64.execInstr a (a.rip + BitVec.ofNat 64 n) i with
  | ok s => rfl
  | error e => cases e <;> rfl

theorem step_ok (hd : DecodeGoal) {c : Code} {a a' : X64.State} (hc : CodeLoaded c a.mem) {i : X64.Instr} {n : Nat}
    (h : decodeAt c a.rip = some (i, n)) (he : X64.execInstr a (a.rip + BitVec.ofNat 64 n) i = .ok a') :
    X64.step a = .next a' := by
  rw [step_exec hd hc h, he]; rfl

theorem writesOk_suffix {X : Ctx} {ρ : SymEnv} {ws ws' : List SymWrite} (h : ws <:+ ws') (hw : WritesOk X ρ ws') :
    WritesOk X ρ ws := by
  obtain ⟨pre, rfl⟩ := h
  induction pre with
  | nil => exact hw
  | cons w pre ih => exact ih hw.1

structure Grows (ss ss' : SymState) : Prop where
  writes : ss.writes <:+ ss'.writes
  reads : ss.reads <:+ ss'.reads

theorem Grows.refl (ss : SymState) : Grows ss ss := ⟨List.suffix_refl _, List.suffix_refl _⟩

theorem Grows.log {X : Ctx} {ρ : SymEnv} {ss ss' : SymState} (h : Grows ss ss') (hl : LogOk X ρ ss') : LogOk X ρ ss :=
  ⟨writesOk_suffix h.writes hl.writes, fun r hr => hl.reads r (h.reads.subset hr)⟩

theorem step_next_flow {fr : Frame} {ss s' : SymState} {next : BitVec 64} {i : X64.FlowInstr}
    (h : symFlow fr ss next i = .ok (.next s')) : (i = .nop ∨ i = .endbr64) ∧ s' = ss.go next := by
  cases i <;> simp only [symFlow, symRet] at h
  case nop => cases h; exact ⟨.inl rfl, rfl⟩
  case endbr64 => cases h; exact ⟨.inr rfl, rfl⟩
  all_goals first
    | cases h
    | (split at h <;> first | cases h | (split at h <;> cases h))

theorem next_of_map {r : Except Refusal SymState} {s' : SymState} (h : r.map SymStep.next = .ok (.next s')) :
    r = .ok s' := by
  cases r with
  | error e => cases h
  | ok s => cases h; rfl

theorem not_map {r : Except Refusal SymState} {o : SymStep} (h : r.map SymStep.next = .ok o) :
    ∃ s, o = .next s := by
  cases r with
  | error e => cases h
  | ok s => cases h; exact ⟨s, rfl⟩

structure Families : Prop where
  decode : DecodeGoal
  alu : AluGoal
  shift : ShiftGoal
  mem : MemGoal

theorem step_next_sym (F : Families) {fr : Frame} {ss s' : SymState} {next : BitVec 64} {i : X64.Instr}
    (h : symStep fr ss next i = .ok (.next s')) : SymNext ss s' next := by
  cases i with
  | alu i => exact F.alu.1 fr ss s' next i (next_of_map h)
  | shift i => exact F.shift.1 fr ss s' next i (next_of_map h)
  | mem i => exact F.mem.sym fr ss s' next i (next_of_map h)
  | flow i =>
    obtain ⟨_, rfl⟩ := step_next_flow (fr := fr) h
    exact ⟨rfl, rfl, rfl, rfl, List.suffix_refl _, List.suffix_refl _⟩

theorem step_jump_sym {fr : Frame} {ss s' : SymState} {next t : BitVec 64} {i : X64.Instr}
    (h : symStep fr ss next i = .ok (.jump t s')) : ∃ rel, i = .flow (.jmp rel) ∧ t = next + rel ∧ s' = ss.go t := by
  cases i with
  | alu i => obtain ⟨_, h⟩ := not_map (r := symAlu fr ss next i) h; cases h
  | shift i => obtain ⟨_, h⟩ := not_map (r := symShift fr ss next i) h; cases h
  | mem i => obtain ⟨_, h⟩ := not_map (r := symMem fr ss next i) h; cases h
  | flow i =>
    cases i <;> simp only [symStep, symFlow, symRet] at h
    case jmp rel => cases h; exact ⟨rel, rfl, rfl, rfl⟩
    all_goals first
      | cases h
      | (split at h <;> first | cases h | (split at h <;> cases h))

theorem step_branch_sym {fr : Frame} {ss s' : SymState} {next t f : BitVec 64} {e : SymCond} {i : X64.Instr}
    (h : symStep fr ss next i = .ok (.branch e t f s')) :
    ∃ c rel, i = .flow (.jcc c rel) ∧ symCond ss c = .ok e ∧ t = next + rel ∧ f = next ∧ s' = ss.go next := by
  cases i with
  | alu i => obtain ⟨_, h⟩ := not_map (r := symAlu fr ss next i) h; cases h
  | shift i => obtain ⟨_, h⟩ := not_map (r := symShift fr ss next i) h; cases h
  | mem i => obtain ⟨_, h⟩ := not_map (r := symMem fr ss next i) h; cases h
  | flow i =>
    cases i <;> simp only [symStep, symFlow, symRet] at h
    case jcc c rel =>
      split at h
      · rename_i e' he; cases h; exact ⟨c, rel, rfl, he, rfl, rfl, rfl⟩
      · cases h
    all_goals first
      | cases h
      | (split at h <;> first | cases h | (split at h <;> cases h))

theorem step_ret_sym {fr : Frame} {ss s' : SymState} {next : BitVec 64} {i : X64.Instr}
    (h : symStep fr ss next i = .ok (.ret s')) :
    i = .flow .ret ∧ frameOff (ss.regs X64.Reg.rsp) = some 0 ∧ readFrame ss.writes 0 .q = some (.var retVar) ∧
      s' = (ss.setReg X64.Reg.rsp (.bin .add .x (.var entryVar) (.const 8#64))).go next := by
  cases i with
  | alu i => obtain ⟨_, h⟩ := not_map (r := symAlu fr ss next i) h; cases h
  | shift i => obtain ⟨_, h⟩ := not_map (r := symShift fr ss next i) h; cases h
  | mem i => obtain ⟨_, h⟩ := not_map (r := symMem fr ss next i) h; cases h
  | flow i =>
    cases i <;> simp only [symStep, symFlow, symRet] at h
    case ret =>
      split at h
      · rename_i h1
        split at h
        · rename_i h2; cases h; exact ⟨rfl, h1, h2, rfl⟩
        · cases h
      · cases h
    all_goals first
      | cases h
      | (split at h <;> cases h)

def sideCond (ss : SymState) (cond : SymCond) (b : Bool) : SymCond :=
  normCond (simpAnd ss.path (if b then cond else simpNot cond))

theorem eval_sideCond (ρ : SymEnv) (ss : SymState) (cond : SymCond) (b : Bool) :
    evalSymCond ρ (sideCond ss cond b) = (evalSymCond ρ ss.path && (evalSymCond ρ cond == b)) := by
  unfold sideCond
  rw [eval_normCond, eval_simpAnd]
  cases b <;> simp [eval_simpNot]

def sideRun (c : Code) (tenv : TrapEnv) (fr : Frame) (cuts : List CutSpec) (blk : Ir.Bid) (fuel : Nat)
    (ss s' : SymState) (p : SymCond) (pc : BitVec 64) : Except Refusal (List Outcome) :=
  if unsat p then .ok []
  else if c.inBounds pc 1 then runX64Paths c tenv fr cuts blk fuel { s' with pc := pc, path := p } false
  else .error (.code ss.pc "target" "branch out of the function")

inductive Path (c : Code) (tenv : TrapEnv) (fr : Frame) (cuts : List CutSpec) : SymState → Outcome → Prop where
  | stub {ss : SymState} {stub : TrapStub} (hs : decodeTrapStub c tenv ss.pc = some stub) :
      Path c tenv fr cuts ss ⟨ss.path, ss, .atStub ss.pc stub⟩
  | cut {ss : SymState} {cs : CutSpec} (hc : cs ∈ cuts) (hp : cs.pc = ss.pc) :
      Path c tenv fr cuts ss ⟨ss.path, ss, .atCut cs⟩
  | next {ss s' : SymState} {i : X64.Instr} {n : Nat} {ao : Outcome} (hs : decodeTrapStub c tenv ss.pc = none)
      (hd : decodeAt c ss.pc = some (i, n)) (he : symStep fr ss (ss.pc + BitVec.ofNat 64 n) i = .ok (.next s'))
      (hr : Path c tenv fr cuts s' ao) : Path c tenv fr cuts ss ao
  | jump {ss s' : SymState} {i : X64.Instr} {n : Nat} {t : BitVec 64} {ao : Outcome}
      (hs : decodeTrapStub c tenv ss.pc = none)
      (hd : decodeAt c ss.pc = some (i, n)) (he : symStep fr ss (ss.pc + BitVec.ofNat 64 n) i = .ok (.jump t s'))
      (hr : Path c tenv fr cuts { s' with pc := t } ao) : Path c tenv fr cuts ss ao
  | ret {ss s' : SymState} {i : X64.Instr} {n : Nat} (hs : decodeTrapStub c tenv ss.pc = none)
      (hd : decodeAt c ss.pc = some (i, n)) (he : symStep fr ss (ss.pc + BitVec.ofNat 64 n) i = .ok (.ret s')) :
      Path c tenv fr cuts ss ⟨ss.path, s', .ret⟩
  | branch {ss s' : SymState} {i : X64.Instr} {n : Nat} {t f : BitVec 64} {cond : SymCond} {ao : Outcome} (b : Bool)
      (hs : decodeTrapStub c tenv ss.pc = none) (hd : decodeAt c ss.pc = some (i, n))
      (he : symStep fr ss (ss.pc + BitVec.ofNat 64 n) i = .ok (.branch cond t f s'))
      (hr : Path c tenv fr cuts { s' with pc := if b then t else f, path := sideCond ss cond b } ao) :
      Path c tenv fr cuts ss ao

inductive RunCase (c : Code) (tenv : TrapEnv) (fr : Frame) (cuts : List CutSpec) (blk : Ir.Bid) (fuel : Nat)
    (ss : SymState) (outs : List Outcome) : Prop where
  | stub {stub : TrapStub} (hs : decodeTrapStub c tenv ss.pc = some stub)
      (ho : outs = [⟨ss.path, ss, .atStub ss.pc stub⟩])
  | cut {cs : CutSpec} (hc : cs ∈ cuts) (hp : cs.pc = ss.pc) (ho : outs = [⟨ss.path, ss, .atCut cs⟩])
  | next {s' : SymState} {i : X64.Instr} {n : Nat} (hs : decodeTrapStub c tenv ss.pc = none)
      (hd : decodeAt c ss.pc = some (i, n)) (he : symStep fr ss (ss.pc + BitVec.ofNat 64 n) i = .ok (.next s'))
      (hr : runX64Paths c tenv fr cuts blk fuel s' false = .ok outs)
  | jump {s' : SymState} {i : X64.Instr} {n : Nat} {t : BitVec 64} (hs : decodeTrapStub c tenv ss.pc = none)
      (hd : decodeAt c ss.pc = some (i, n)) (he : symStep fr ss (ss.pc + BitVec.ofNat 64 n) i = .ok (.jump t s'))
      (hr : runX64Paths c tenv fr cuts blk fuel { s' with pc := t } false = .ok outs)
  | ret {s' : SymState} {i : X64.Instr} {n : Nat} (hs : decodeTrapStub c tenv ss.pc = none)
      (hd : decodeAt c ss.pc = some (i, n)) (he : symStep fr ss (ss.pc + BitVec.ofNat 64 n) i = .ok (.ret s'))
      (ho : outs = [⟨ss.path, s', .ret⟩])
  | branch {s' : SymState} {i : X64.Instr} {n : Nat} {t f : BitVec 64} {cond : SymCond} {xs ys : List Outcome}
      (hs : decodeTrapStub c tenv ss.pc = none) (hd : decodeAt c ss.pc = some (i, n))
      (he : symStep fr ss (ss.pc + BitVec.ofNat 64 n) i = .ok (.branch cond t f s'))
      (hx : sideRun c tenv fr cuts blk fuel ss s' (sideCond ss cond true) t = .ok xs)
      (hy : sideRun c tenv fr cuts blk fuel ss s' (sideCond ss cond false) f = .ok ys)
      (ho : outs = xs ++ ys)

theorem run_case {c : Code} {tenv : TrapEnv} {fr : Frame} {cuts : List CutSpec} {blk : Ir.Bid} {fuel : Nat}
    {ss : SymState} {first : Bool} {outs : List Outcome}
    (h : runX64Paths c tenv fr cuts blk (fuel + 1) ss first = .ok outs) :
    RunCase c tenv fr cuts blk fuel ss outs := by
  unfold runX64Paths at h
  split at h
  · rename_i stub hs
    split at h
    · cases h
    · cases h; exact .stub hs rfl
  · rename_i hs
    split at h
    · rename_i cs hc
      cases first with
      | true => cases hc
      | false =>
        cases h
        replace hc : cuts.find? (fun cs => cs.pc == ss.pc) = some cs := hc
        have hp := List.find?_some hc
        exact .cut (List.mem_of_find?_eq_some hc) (eq_of_beq hp) rfl
    · split at h
      · cases h
      · rename_i i n hd
        split at h
        · cases h
        · rename_i s' he
          split at h
          · exact .next hs hd he h
          · cases h
        · rename_i t s' he
          split at h
          · exact .jump hs hd he h
          · cases h
        · rename_i s' he; cases h; exact .ret hs hd he rfl
        · rename_i cond t f s' he
          dsimp only at h
          split at h
          · rename_i xs ys hx hy; cases h; exact .branch hs hd he hx hy rfl
          · cases h
          · cases h

theorem run_path {c : Code} {tenv : TrapEnv} {fr : Frame} {cuts : List CutSpec} {blk : Ir.Bid} :
    ∀ (fuel : Nat) (ss : SymState) (first : Bool) (outs : List Outcome),
      runX64Paths c tenv fr cuts blk fuel ss first = .ok outs → ∀ ao ∈ outs, Path c tenv fr cuts ss ao := by
  intro fuel
  induction fuel with
  | zero => intro ss first outs h; unfold runX64Paths at h; cases h
  | succ fuel ih =>
    intro ss first outs h ao hao
    cases run_case h with
    | stub hs ho => subst ho; cases List.mem_singleton.mp hao; exact .stub hs
    | cut hc hp ho => subst ho; cases List.mem_singleton.mp hao; exact .cut hc hp
    | next hs hd he hr => exact .next hs hd he (ih _ _ _ hr ao hao)
    | jump hs hd he hr => exact .jump hs hd he (ih _ _ _ hr ao hao)
    | ret hs hd he ho => subst ho; cases List.mem_singleton.mp hao; exact .ret hs hd he
    | branch hs hd he hx hy ho =>
      subst ho
      rcases List.mem_append.mp hao with hao | hao
      · unfold sideRun at hx
        split at hx
        · cases hx; cases hao
        · split at hx
          · exact .branch true hs hd he (ih _ _ _ hx ao hao)
          · cases hx
      · unfold sideRun at hy
        split at hy
        · cases hy; cases hao
        · split at hy
          · exact .branch false hs hd he (ih _ _ _ hy ao hao)
          · cases hy

theorem paths_exist (F : Families) : PathsExist := by
  intro c tenv fr cuts blk fuel
  induction fuel with
  | zero => intro ss first outs ρ h; unfold runX64Paths at h; cases h
  | succ fuel ih =>
    intro ss first outs ρ h hp
    cases run_case h with
    | stub hs ho => subst ho; exact ⟨_, List.mem_singleton.mpr rfl, hp⟩
    | cut hc hpc ho => subst ho; exact ⟨_, List.mem_singleton.mpr rfl, hp⟩
    | next hs hd he hr => exact ih _ _ _ ρ hr (by rw [(step_next_sym F he).path]; exact hp)
    | jump hs hd he hr =>
      obtain ⟨_, _, _, rfl⟩ := step_jump_sym he
      exact ih _ _ _ ρ hr hp
    | ret hs hd he ho => subst ho; exact ⟨_, List.mem_singleton.mpr rfl, hp⟩
    | @branch s' i n t f cond xs ys hs hd he hx hy ho =>
      subst ho
      have side (b : Bool) (pc : BitVec 64) (zs : List Outcome) (hb : evalSymCond ρ cond = b)
          (hz : sideRun c tenv fr cuts blk fuel ss s' (sideCond ss cond b) pc = .ok zs) :
          ∃ ao ∈ zs, evalSymCond ρ ao.cond = true := by
        have ht : evalSymCond ρ (sideCond ss cond b) = true := by rw [eval_sideCond, hp, hb]; simp
        unfold sideRun at hz
        split at hz
        · rename_i hu; rw [unsat_sound _ hu ρ] at ht; cases ht
        · split at hz
          · exact ih _ _ _ ρ hz ht
          · cases hz
      cases hc : evalSymCond ρ cond with
      | true =>
        obtain ⟨ao, hao, h1⟩ := side true t xs hc hx
        exact ⟨ao, List.mem_append_left _ hao, h1⟩
      | false =>
        obtain ⟨ao, hao, h1⟩ := side false f ys hc hy
        exact ⟨ao, List.mem_append_right _ hao, h1⟩

theorem path_grows (F : Families) {c : Code} {tenv : TrapEnv} {fr : Frame} {cuts : List CutSpec} {ss : SymState}
    {ao : Outcome} (h : Path c tenv fr cuts ss ao) :
    Grows ss ao.state ∧ ∀ ρ, evalSymCond ρ ao.cond = true → evalSymCond ρ ss.path = true := by
  induction h with
  | stub hs => exact ⟨.refl _, fun _ h => h⟩
  | cut hc hp => exact ⟨.refl _, fun _ h => h⟩
  | next hs hd he hr ih =>
    have hn := step_next_sym F he
    exact ⟨⟨hn.writes.trans ih.1.writes, hn.reads.trans ih.1.reads⟩, fun ρ h => hn.path ▸ ih.2 ρ h⟩
  | jump hs hd he hr ih =>
    obtain ⟨_, _, _, rfl⟩ := step_jump_sym he
    exact ⟨⟨ih.1.writes, ih.1.reads⟩, ih.2⟩
  | ret hs hd he =>
    obtain ⟨_, _, _, rfl⟩ := step_ret_sym he
    exact ⟨⟨List.suffix_refl _, List.suffix_refl _⟩, fun _ h => h⟩
  | branch b hs hd he hr ih =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step_branch_sym he
    refine ⟨⟨ih.1.writes, ih.1.reads⟩, fun ρ h => ?_⟩
    have h1 := ih.2 ρ h
    simp only [eval_sideCond, Bool.and_eq_true] at h1
    exact h1.1

theorem code_of (F : Families) {X : Ctx} {ρ : SymEnv} {base : MemFn} (hE : BlockEnv X ρ base) {ss : SymState}
    {a : X64.State} (hm : MachRel ρ base ss a) (hl : LogOk X ρ ss) : CodeLoaded X.c a.mem := by
  rw [hm.mem]; exact (F.mem.keep X ρ base ss.writes hE hl.writes).code

theorem not_stop (hd : DecodeGoal) {X : Ctx} (hL : X.L.Ok X.c) (ho : X.lone = true → X.c.inBounds X.ret 1 = false) {a : X64.State}
    {i : X64.Instr} {n : Nat} (hs : decodeTrapStub X.c X.tenv a.rip = none)
    (h : decodeAt X.c a.rip = some (i, n)) : ¬ X.Stop a := by
  intro hstop
  unfold Ctx.Stop at hstop
  cases hl : X.lone
  · rw [hl] at hstop
    have hstop : (decodeTrapStub X.c X.tenv a.rip).isSome = true := hstop
    rw [hs] at hstop
    cases hstop
  rw [hl] at hstop
  have ho := ho hl
  rcases hstop with h1 | h1
  · obtain ⟨b, hb⟩ := decoded_read hd h
    have hf := hL.codeFits
    rw [hL.code] at hf
    simp only [A64Leaf.Span.fits64, decide_eq_true_eq] at hf
    have h2 := read_inBounds hf hb
    rw [h1, ho] at h2
    cases h2
  · rw [hs] at h1; cases h1

theorem next_real (F : Families) {X : Ctx} {ρ : SymEnv} {base : MemFn} (hE : BlockEnv X ρ base) {ss s' : SymState}
    {a : X64.State} {next : BitVec 64} {i : X64.Instr} (he : symStep X.fr ss next i = .ok (.next s'))
    (hl : LogOk X ρ s') (hp : evalSymCond ρ ss.path = true) (hci : CanonIntsOk ρ ss.ci)
    (hm : MachRel ρ base ss a) : ∃ a', X64.execInstr a next i = .ok a' ∧ MachRel ρ base s' a' := by
  cases i with
  | alu i => exact F.alu.2.1 X ρ base ss s' a next i hE (next_of_map he) hl hp hci hm
  | shift i => exact F.shift.2 X ρ base ss s' a next i hE (next_of_map he) hl hp hci hm
  | mem i => exact F.mem.real X ρ base ss s' a next i hE (next_of_map he) hl hp hci hm
  | flow i =>
    obtain ⟨hi, rfl⟩ := step_next_flow (fr := X.fr) he
    refine ⟨a.go next, ?_, ⟨rfl, hm.regs, hm.xmm, hm.flags, hm.mem, hm.memId, hm.junk, hm.fs⟩⟩
    rcases hi with rfl | rfl <;> rfl

theorem at_zero (L : Layout) : L.at 0 = L.entrySp := by simp [Layout.at]

theorem ret_real (F : Families) {X : Ctx} {ρ : SymEnv} {base : MemFn} (hE : BlockEnv X ρ base) {ss : SymState}
    {a : X64.State} (next next' : BitVec 64) (hl : LogOk X ρ ss) (hm : MachRel ρ base ss a)
    (hsp : frameOff (ss.regs X64.Reg.rsp) = some 0) (hret : readFrame ss.writes 0 .q = some (.var retVar)) :
    ∃ a', X64.execInstr a next (.flow .ret) = .ok a' ∧ a'.rip = X.ret ∧
      MachRel ρ base { (ss.setReg X64.Reg.rsp (.bin .add .x (.var entryVar) (.const 8#64))).go next' with pc := X.ret } a' := by
  have h1 : a.gprs X64.Reg.rsp = X.L.entrySp := by
    rw [hm.regs, A64Leaf.isConstSpDelta_eval_eq hsp, hE.entry]; simp
  have h2 : X64.load a.mem .q X.L.entrySp = some X.ret := by
    have := F.mem.known X ρ base ss a 0 .q _ hE hl hm hret
    rw [at_zero] at this
    rw [this, ← hE.ret]; rfl
  refine ⟨(a.setReg X64.Reg.rsp (X.L.entrySp + 8#64)).go X.ret, ?_, rfl, ⟨rfl, ?_, hm.xmm, hm.flags, hm.mem, hm.memId, hm.junk, hm.fs⟩⟩
  · simp only [X64.execInstr, X64.execFlow, X64.execRet, X64.State.readMem, h1, h2]; rfl
  · intro r
    by_cases hr : r = X64.Reg.rsp
    · simp [X64.State.setReg, X64.State.go, SymState.setReg, SymState.go, hr, evalSymExpr, A64Leaf.evalSymBin,
        A64.State.maskWidth, hE.entry]
    · simp only [X64.State.setReg, X64.State.go, SymState.setReg, SymState.go, ite_eq_right hr]
      exact hm.regs r

theorem path_real (F : Families) {X : Ctx} {ρ : SymEnv} {base : MemFn} (hE : BlockEnv X ρ base)
    {cuts : List CutSpec} {ss : SymState} {ao : Outcome} (h : Path X.c X.tenv X.fr cuts ss ao) :
    ∀ a : X64.State, CanonIntsOk ρ ss.ci → MachRel ρ base ss a → evalSymCond ρ ao.cond = true →
      LogOk X ρ ao.state → ∃ n a', StepsUntil X.Stop n a a' ∧ MachRel ρ base (Outcome.last X ao) a' ∧
        ss.steps + n = ao.state.steps ∧ EndAt X cuts ao.end_ a' := by
  induction h with
  | stub hs => intro a _ hm _ _; exact ⟨0, a, .zero, hm, rfl, hm.pc, hs⟩
  | cut hc hp => intro a _ hm _ _; exact ⟨0, a, .zero, hm, rfl, hc, hm.pc.trans hp.symm⟩
  | @next ss s' i n ao hs hd he hr ih =>
    intro a hci hm hc hl
    have hg := path_grows F hr
    have hn := step_next_sym F he
    have hl' : LogOk X ρ s' := hg.1.log hl
    have hp : evalSymCond ρ ss.path = true := hn.path ▸ hg.2 ρ hc
    have hcode := code_of F hE hm (Grows.log ⟨hn.writes, hn.reads⟩ hl')
    rw [← hm.pc] at hs hd he
    obtain ⟨a1, hx, hm1⟩ := next_real F hE he hl' hp hci hm
    obtain ⟨k, a', hrun, hm', hst, hend⟩ := ih a1 (hn.ci ▸ hci) hm1 hc hl
    exact ⟨k + 1, a', .succ (not_stop F.decode hE.layout hE.retOut hs hd) (step_ok F.decode hcode hd hx) hrun, hm',
      by have := hn.steps; omega, hend⟩
  | @jump ss s' i n t ao hs hd he hr ih =>
    intro a hci hm hc hl
    have hg := path_grows F hr
    obtain ⟨rel, rfl, ht, rfl⟩ := step_jump_sym he
    have hcode := code_of F hE hm (Grows.log ⟨hg.1.writes, hg.1.reads⟩ hl)
    rw [← hm.pc] at hs hd ht
    have hx : X64.execInstr a (a.rip + BitVec.ofNat 64 n) (.flow (.jmp rel)) = .ok (a.go t) := by rw [ht]; rfl
    obtain ⟨k, a', hrun, hm', hst, hend⟩ :=
      ih (a.go t) hci ⟨rfl, hm.regs, hm.xmm, hm.flags, hm.mem, hm.memId, hm.junk, hm.fs⟩ hc hl
    exact ⟨k + 1, a', .succ (not_stop F.decode hE.layout hE.retOut hs hd) (step_ok F.decode hcode hd hx) hrun, hm',
      by simp only [SymState.go] at hst; omega, hend⟩
  | @ret ss s' i n hs hd he =>
    intro a hci hm hc hl
    obtain ⟨rfl, hsp, hret, rfl⟩ := step_ret_sym he
    have hl' : LogOk X ρ ss := ⟨hl.writes, hl.reads⟩
    have hcode := code_of F hE hm hl'
    rw [← hm.pc] at hs hd
    obtain ⟨a', hx, hrip, hm'⟩ := ret_real F hE (a.rip + BitVec.ofNat 64 n) (ss.pc + BitVec.ofNat 64 n) hl' hm hsp hret
    exact ⟨1, a', .succ (not_stop F.decode hE.layout hE.retOut hs hd) (step_ok F.decode hcode hd hx) .zero, hm',
      rfl, hrip⟩
  | @branch ss s' i n t f cond ao b hs hd he hr ih =>
    intro a hci hm hc hl
    have hg := path_grows F hr
    have hside := hg.2 ρ hc
    simp only [eval_sideCond, Bool.and_eq_true, beq_iff_eq] at hside
    obtain ⟨cc, rel, rfl, hcc, ht, hf, rfl⟩ := step_branch_sym he
    have hcode := code_of F hE hm (Grows.log ⟨hg.1.writes, hg.1.reads⟩ hl)
    rw [← hm.pc] at hs hd ht hf
    have hx : X64.execInstr a (a.rip + BitVec.ofNat 64 n) (.flow (.jcc cc rel)) = .ok (a.go (if b then t else f)) := by
      simp only [X64.execInstr, X64.execFlow, symCond_holds hcc hm.flags hci, hside.2, ht, hf]
    obtain ⟨k, a', hrun, hm', hst, hend⟩ :=
      ih (a.go (if b then t else f)) hci ⟨rfl, hm.regs, hm.xmm, hm.flags, hm.mem, hm.memId, hm.junk, hm.fs⟩ hc hl
    exact ⟨k + 1, a', .succ (not_stop F.decode hE.layout hE.retOut hs hd) (step_ok F.decode hcode hd hx) hrun, hm',
      by simp only [SymState.go] at hst; omega, hend⟩

theorem paths_real (F : Families) : PathsReal := by
  intro X ρ base a cuts blk fuel ss first outs hE hrun hci hm ao hao hc hl
  exact path_real F hE (run_path fuel ss first outs hrun ao hao) a hci hm hc hl

theorem stubSet_inv {c : Code} {pc pc1 : BitVec 64} {r : X64.Reg} {k : BitVec 32}
    (h : stubSet c pc r = some (k, pc1)) :
    ∃ v n, decodeAt c pc = some (.alu (.mov .d (.reg r) (.imm v)), n) ∧ k = v.setWidth 32 ∧
      pc1 = pc + BitVec.ofNat 64 n := by
  unfold stubSet at h
  split at h
  · rename_i r' v n hd
    split at h
    · rename_i hr; subst hr; cases h; exact ⟨v, n, hd, rfl, rfl⟩
    · cases h
  · cases h

def setTo (a : X64.State) (r : X64.Reg) (k : BitVec 32) (pc : BitVec 64) : X64.State :=
  (a.setReg r (k.setWidth 64)).go pc

theorem stubSet_step (hd : DecodeGoal) (hmov : MovImm) {c : Code} {a : X64.State} (hc : CodeLoaded c a.mem)
    {pc1 : BitVec 64} {r : X64.Reg} {k : BitVec 32} (h : stubSet c a.rip r = some (k, pc1)) :
    X64.step a = .next (setTo a r k pc1) := by
  obtain ⟨v, n, hdec, rfl, rfl⟩ := stubSet_inv h
  exact step_ok hd hc hdec (hmov a _ r v)

theorem kind_code {n : Nat} {k : Ir.TrapKind} (h : trapKindOfCode n = some k) : trapKindCode k = n := by
  unfold trapKindOfCode at h
  split at h <;> cases h <;> rfl

theorem stubs_run (hd : DecodeGoal) (hmov : MovImm) : StubsRun := by
  intro X a stub hc hs hmap
  have hs0 := hs
  unfold decodeTrapStub at hs
  split at hs
  · rename_i n hdec
    cases hs
    have hstep : X64.step a = .fault .ud2 a := by rw [step_exec hd hc hdec]; rfl
    exact ⟨.ud2 a, by simp only [runTrapStub, hs0, hstep], rfl, rfl⟩
  · split at hs
    · cases hs
    · rename_i h hh
      split at hs
      · cases hs
      · split at hs
        · cases hs
        · rename_i k pc1 h1
          split at hs
          · cases hs
          · rename_i site pc2 h2
            split at hs
            · rename_i rel n hcall
              split at hs
              · rename_i htgt
                obtain ⟨kind, hk, rfl⟩ := Option.map_eq_some_iff.mp hs
                have s1 := stubSet_step hd hmov hc h1
                have s2 : X64.step (setTo a X64.Reg.rdi k pc1) =
                    .next (setTo (setTo a X64.Reg.rdi k pc1) X64.Reg.rsi site pc2) :=
                  stubSet_step hd hmov (a := setTo a X64.Reg.rdi k pc1) hc h2
                let a2 := setTo (setTo a X64.Reg.rdi k pc1) X64.Reg.rsi site pc2
                let sp := a.gprs X64.Reg.rsp - 8#64
                let a3 : X64.State :=
                  (({ a2 with mem := X64.storeRaw a.mem .q sp (pc2 + BitVec.ofNat 64 n) } : X64.State).setReg
                    X64.Reg.rsp sp).go h
                have hx : X64.execInstr a2 (a2.rip + BitVec.ofNat 64 n) (.flow (.call rel)) = .ok a3 := by
                  have hsp : a2.gprs X64.Reg.rsp - 8#64 = sp := rfl
                  have hm2 : X64.mapped a2.mem sp X64.Width.q.bytes = true := hmap
                  simp only [X64.execInstr, X64.execFlow, X64.execCall, X64.State.writeMem, hsp, hm2]
                  show Except.ok _ = Except.ok _
                  have : a2.rip + BitVec.ofNat 64 n + rel = h := htgt
                  rw [this]; rfl
                have s3 : X64.step a2 = .next a3 := step_ok hd (a := a2) hc hcall hx
                refine ⟨.call a3, ?_, ⟨hh, rfl, site.isLt, ?_, ?_, rfl, ?_, ⟨_, rfl⟩, rfl⟩⟩
                · have hr : runSteps 3 a = some a3 := by
                    simp only [runSteps, s1, s2]
                    rw [show X64.step (setTo (setTo a X64.Reg.rdi k pc1) X64.Reg.rsi site pc2) = .next a3 from s3]
                  simp only [runTrapStub, hs0, hr]
                  exact ite_eq_left rfl
                · rw [kind_code hk]
                  show k.setWidth 64 = _
                  exact BitVec.eq_of_toNat_eq (by simp)
                · show site.setWidth 64 = _
                  exact BitVec.eq_of_toNat_eq (by simp)
                · intro r hr
                  simp only [calleeSaved, savable, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              · cases hs
            · cases hs

def flowSome : List X64.FlowInstr :=
  [.jmp 0xf#64, .jmp (-20#64), .nop, .endbr64, .jcc .o 5#64, .jcc .no 5#64, .jcc .b (-5#64), .jcc .ae 5#64, .jcc .e 5#64,
    .jcc .ne 5#64, .jcc .be 5#64, .jcc .a 5#64, .jcc .s 5#64, .jcc .ns 5#64, .jcc .p 5#64, .jcc .np 5#64, .jcc .l 5#64,
    .jcc .ge 5#64, .jcc .le 5#64, .jcc .g 5#64]

theorem flow_accepts : ∀ i ∈ flowSome, (symFlow frame0 bodyState 0x1004#64 i).toOption.isSome = true := by
  decide +kernel

theorem ret_accepts : (symFlow frame0 entryState 0x1004#64 .ret).toOption.isSome = true := by
  decide +kernel

end X64Leaf.Sim.Flow

namespace X64Leaf.Sim

open Flow in
theorem paths_goal (hd : DecodeGoal) (ha : AluGoal) (hs : ShiftGoal) (hm : MemGoal) : PathsGoal :=
  have F : Families := ⟨hd, ha, hs, hm⟩
  ⟨paths_exist F, paths_real F, stubs_run hd ha.2.2⟩

end X64Leaf.Sim
