import X64Leaf.Check
import X64Leaf.Shared

set_option autoImplicit false

namespace X64Leaf.Sim

open X64 (MemFn Exec)
open A64Leaf (Code TrapEnv CheckConfig SymExpr SymCond SymEnv SymWrite SymRead SymWriteIr IrSymOutcome
  evalSymExpr evalSymCond applyMemWrite MemIrStepOk IrWritesCodeDisj IrReadsFrameDisj IrEnvFindRel
  IrEnvMemLe NonNegVarsOk CanonIntsOk IrStepInit IrEndsInit IrEndsInitN initLeafIrState ValRep trapKindCode
  runIrInsts checkLeafBodyOps)

structure Ctx where
  cfg : CheckConfig
  W : Ir.World
  M : Ir.Module
  f : Ir.FnId
  c : Code
  hint : A64Leaf.FnHint
  tenv : TrapEnv
  L : Layout
  a0 : X64.State
  cuts : List CutSpec
  blocks : Array Ir.Block
  rr : X64.Reg
  lone : Bool

namespace Ctx

abbrev T (X : Ctx) : Ir.Types := X.M.tab.types

abbrev fr (X : Ctx) : Frame := X.L.frame

def ret (X : Ctx) : BitVec 64 := retAddr X.L X.a0

def Stop (X : Ctx) : X64.State → Prop :=
  match X.lone with
  | true => leafStop X.c X.tenv X.ret
  | false => fun s => (decodeTrapStub X.c X.tenv s.rip).isSome = true

end Ctx

structure LeafOk (X : Ctx) : Prop where
  body : X.M.body? X.f = some X.blocks
  ops : checkLeafBodyOps X.M X.blocks = .ok ()
  cuts : resolveCuts X.M X.c X.hint X.tenv X.f X.L.frame.inn = .ok (X.L.frame, X.cuts)
  layout : X.L.Ok X.c
  retOut : X.lone = true → X.c.inBounds X.ret 1 = false
  sp : X.a0.gprs X64.Reg.rsp = X.L.entrySp

def BlockOk (X : Ctx) (cs : CutSpec) : Prop :=
  checkBlock X.rr X.cfg X.M X.f X.c X.tenv X.L.frame X.cuts X.blocks cs = .ok ()

def irCount (ws : List SymWrite) : Nat := (SymWriteIr ws).length

def applySymWrites (ρ : SymEnv) (base : MemFn) : List SymWrite → MemFn
  | [] => base
  | w :: ws => applyMemWrite (applySymWrites ρ base ws) w.mw (evalSymExpr ρ w.addr) (evalSymExpr ρ w.val)

structure Reachable (X : Ctx) (g : MemFn) (addr : BitVec 64) (n : Nat) : Prop where
  mapped : ∀ j : Nat, j < n → ∃ b : BitVec 8, g (addr + BitVec.ofNat 64 j) = some b
  frame : ∀ j : Nat, j < n → X.L.frameSpan.contains (addr + BitVec.ofNat 64 j) 1 = false

structure IrWriteOk (X : Ctx) (ρ : SymEnv) (w : SymWrite) (k : Nat) : Prop where
  next : ρ.memAt (k + 1) = applyMemWrite (ρ.memAt k) w.mw (evalSymExpr ρ w.addr) (evalSymExpr ρ w.val)
  reach : Reachable X (ρ.memAt k) (evalSymExpr ρ w.addr) w.mw.bytes
  code : ∀ j : Nat, j < w.mw.bytes → ∀ i : Nat, i < X.c.size →
    X.c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ w.addr + BitVec.ofNat 64 j

def WritesOk (X : Ctx) (ρ : SymEnv) : List SymWrite → Prop
  | [] => True
  | w :: ws => WritesOk X ρ ws ∧
      match w.space with
      | .irMem => IrWriteOk X ρ w (irCount ws)
      | .frame => X.L.frameSpan.contains (evalSymExpr ρ w.addr) w.mw.bytes = true

def ReadsOk (X : Ctx) (ρ : SymEnv) (rs : List SymRead) : Prop :=
  ∀ r ∈ rs, Reachable X (ρ.memAt r.memId) (evalSymExpr ρ r.addr) r.mw.bytes

structure LogOk (X : Ctx) (ρ : SymEnv) (ss : SymState) : Prop where
  writes : WritesOk X ρ ss.writes
  reads : ReadsOk X ρ ss.reads

structure BlockEnv (X : Ctx) (ρ : SymEnv) (base : MemFn) : Prop where
  layout : X.L.Ok X.c
  retOut : X.lone = true → X.c.inBounds X.ret 1 = false
  entry : ρ.vars entryVar = X.L.entrySp
  ret : ρ.vars retVar = X.ret
  orig : ∀ r ∈ calleeSaved, ρ.vars (origVar r) = X.a0.gprs r
  zero : ρ.memAt 0 = base
  code : CodeLoaded X.c base
  frame : FrameMapped X.L base
  thread : ρ.vars A64Leaf.threadVar = X.L.thread

structure MachRel (ρ : SymEnv) (base : MemFn) (ss : SymState) (a : X64.State) : Prop where
  pc : a.rip = ss.pc
  regs : ∀ r, a.gprs r = evalSymExpr ρ (ss.regs r)
  xmm : ∀ r, a.xmm r = X64.joinX (evalSymExpr ρ (ss.xmm r).2) (evalSymExpr ρ (ss.xmm r).1)
  flags : FlagsRel ρ ss.flags a.flags
  mem : a.mem = applySymWrites ρ base ss.writes
  memId : ss.memId = irCount ss.writes
  junk : ∀ n, ss.draws + n < junkMax → a.junk n = ρ.vars (junkVar (ss.draws + n))
  fs : a.fs = ρ.vars A64Leaf.threadVar

structure SymNext (ss ss' : SymState) (next : BitVec 64) : Prop where
  pc : ss'.pc = next
  path : ss'.path = ss.path
  steps : ss'.steps = ss.steps + 1
  ci : ss'.ci = ss.ci
  writes : ss.writes <:+ ss'.writes
  reads : ss.reads <:+ ss'.reads

def FamilySym {ι : Type} (sym : Frame → SymState → BitVec 64 → ι → Except Refusal SymState) : Prop :=
  ∀ (fr : Frame) (ss ss' : SymState) (next : BitVec 64) (i : ι),
    sym fr ss next i = .ok ss' → SymNext ss ss' next

def FamilyReal {ι : Type} (sym : Frame → SymState → BitVec 64 → ι → Except Refusal SymState)
    (exec : X64.State → BitVec 64 → ι → Exec X64.State) : Prop :=
  ∀ (X : Ctx) (ρ : SymEnv) (base : MemFn) (ss ss' : SymState) (a : X64.State) (next : BitVec 64) (i : ι),
    BlockEnv X ρ base → sym X.fr ss next i = .ok ss' → LogOk X ρ ss' →
    evalSymCond ρ ss.path = true → CanonIntsOk ρ ss.ci → MachRel ρ base ss a →
    ∃ a', exec a next i = .ok a' ∧ MachRel ρ base ss' a'

def DecodeGoal : Prop :=
  ∀ (bs more : List (BitVec 8)) (i : X64.Instr) (n : Nat), X64.decode bs = some (i, n) →
    1 ≤ n ∧ n ≤ X64.maxLen ∧ n ≤ bs.length ∧ X64.decode (bs ++ more) = some (i, n)

def MovImm : Prop :=
  ∀ (s : X64.State) (next : BitVec 64) (r : X64.Reg) (v : BitVec 64),
    X64.execAlu s next (.mov .d (.reg r) (.imm v)) = .ok ((s.writeReg r .d v).go next)

def AluGoal : Prop := FamilySym symAlu ∧ FamilyReal symAlu X64.execAlu ∧ MovImm

def ShiftGoal : Prop := FamilySym symShift ∧ FamilyReal symShift X64.execShift

structure ReadsMore (ss ss' : SymState) : Prop where
  same : ∃ rs, ss' = { ss with reads := rs ++ ss.reads }

structure WritesMore (ss ss' : SymState) : Prop where
  pc : ss'.pc = ss.pc
  path : ss'.path = ss.path
  steps : ss'.steps = ss.steps
  ci : ss'.ci = ss.ci
  flags : ss'.flags = ss.flags
  reads : ss'.reads = ss.reads
  writes : ss.writes <:+ ss'.writes

def extV (signed : Bool) (wd : X64.Width) (v : BitVec 64) : BitVec 64 :=
  if signed then X64.sext wd v else X64.trunc wd v

def OpdSym : Prop :=
  (∀ (fr : Frame) (ss ss' : SymState) (next : BitVec 64) (wd : X64.Width) (signed : Bool) (o : X64.Opd)
    (e : SymExpr), symReadOpd fr ss next wd signed o = .ok (e, ss') → ReadsMore ss ss') ∧
  (∀ (fr : Frame) (ss ss' : SymState) (next : BitVec 64) (wd : X64.Width) (o : X64.Opd) (e : SymExpr),
    symWriteOpd fr ss next wd o e = .ok ss' → WritesMore ss ss')

def OpdRead : Prop :=
  ∀ (X : Ctx) (ρ : SymEnv) (base : MemFn) (ss ss' : SymState) (a : X64.State) (next : BitVec 64)
    (wd : X64.Width) (signed : Bool) (o : X64.Opd) (e : SymExpr),
    BlockEnv X ρ base → symReadOpd X.fr ss next wd signed o = .ok (e, ss') → LogOk X ρ ss' →
    MachRel ρ base ss a →
    ∃ v, a.readOpd next wd o = .ok v ∧ evalSymExpr ρ e = extV signed wd v

def OpdWrite : Prop :=
  ∀ (X : Ctx) (ρ : SymEnv) (base : MemFn) (ss ss' : SymState) (a : X64.State) (next : BitVec 64)
    (wd : X64.Width) (o : X64.Opd) (e : SymExpr) (v : BitVec 64),
    BlockEnv X ρ base → symWriteOpd X.fr ss next wd o e = .ok ss' → LogOk X ρ ss' →
    MachRel ρ base ss a → X64.trunc wd (evalSymExpr ρ e) = X64.trunc wd v →
    ∃ a', a.writeOpd next wd o v = .ok a' ∧ MachRel ρ base ss' a' ∧ a'.rip = a.rip ∧ a'.flags = a.flags

def FrameKnown : Prop :=
  ∀ (X : Ctx) (ρ : SymEnv) (base : MemFn) (ss : SymState) (a : X64.State) (rel : Int) (wd : X64.Width)
    (e : SymExpr),
    BlockEnv X ρ base → LogOk X ρ ss → MachRel ρ base ss a → readFrame ss.writes rel wd = some e →
    X64.load a.mem wd (X.L.at rel) = some (evalSymExpr ρ e)

structure MemKept (X : Ctx) (ρ : SymEnv) (ws : List SymWrite) (g : MemFn) : Prop where
  code : CodeLoaded X.c g
  frame : FrameMapped X.L g
  off : ∀ x, X.L.frameSpan.contains x 1 = false → g x = ρ.memAt (irCount ws) x

def KeepMem : Prop :=
  ∀ (X : Ctx) (ρ : SymEnv) (base : MemFn) (ws : List SymWrite),
    BlockEnv X ρ base → WritesOk X ρ ws → MemKept X ρ ws (applySymWrites ρ base ws)

structure MemGoal : Prop where
  opdSym : OpdSym
  opdRead : OpdRead
  opdWrite : OpdWrite
  sym : FamilySym symMem
  real : FamilyReal symMem X64.execMem
  known : FrameKnown
  keep : KeepMem

def PathsExist : Prop :=
  ∀ (c : Code) (tenv : TrapEnv) (fr : Frame) (cuts : List CutSpec) (blk : Ir.Bid) (fuel : Nat)
    (ss : SymState) (first : Bool) (outs : List Outcome) (ρ : SymEnv),
    runX64Paths c tenv fr cuts blk fuel ss first = .ok outs → evalSymCond ρ ss.path = true →
    ∃ ao ∈ outs, evalSymCond ρ ao.cond = true

def Outcome.last (X : Ctx) (ao : Outcome) : SymState :=
  match ao.end_ with
  | .ret => { ao.state with pc := X.ret }
  | _ => ao.state

def EndAt (X : Ctx) (cuts : List CutSpec) (e : OutcomeEnd) (a : X64.State) : Prop :=
  match e with
  | .atCut cs => cs ∈ cuts ∧ a.rip = cs.pc
  | .atStub pc stub => a.rip = pc ∧ decodeTrapStub X.c X.tenv pc = some stub
  | .ret => a.rip = X.ret

def PathsReal : Prop :=
  ∀ (X : Ctx) (ρ : SymEnv) (base : MemFn) (a : X64.State) (cuts : List CutSpec) (blk : Ir.Bid)
    (fuel : Nat) (ss : SymState) (first : Bool) (outs : List Outcome),
    BlockEnv X ρ base → runX64Paths X.c X.tenv X.fr cuts blk fuel ss first = .ok outs →
    CanonIntsOk ρ ss.ci → MachRel ρ base ss a →
    ∀ ao ∈ outs, evalSymCond ρ ao.cond = true → LogOk X ρ ao.state →
      ∃ n a', StepsUntil X.Stop n a a' ∧ MachRel ρ base (Outcome.last X ao) a' ∧
        ss.steps + n = ao.state.steps ∧ EndAt X cuts ao.end_ a'

structure CallMade (X : Ctx) (a a' : X64.State) (h : BitVec 64) (k : Ir.TrapKind) (n : Nat) : Prop where
  handler : X.tenv.handlerPc = some h
  pc : a'.rip = h
  small : n < 2 ^ 32
  rdi : a'.gprs X64.Reg.rdi = BitVec.ofNat 64 (trapKindCode k)
  rsi : a'.gprs X64.Reg.rsi = BitVec.ofNat 64 n
  rsp : a'.gprs X64.Reg.rsp = a.gprs X64.Reg.rsp - 8#64
  regs : ∀ r ∈ calleeSaved, a'.gprs r = a.gprs r
  mem : ∃ back, a'.mem = X64.storeRaw a.mem .q (a.gprs X64.Reg.rsp - 8#64) back
  fs : a'.fs = a.fs

def StubEnd (X : Ctx) (a : X64.State) (stub : TrapStub) (t : Term) : Prop :=
  match stub, t with
  | .ud2 info, .ud2 a' => a' = a ∧ X.tenv.siteAt a.rip = info
  | .call h k n, .call a' => CallMade X a a' h k n
  | _, _ => False

def StubsRun : Prop :=
  ∀ (X : Ctx) (a : X64.State) (stub : TrapStub),
    CodeLoaded X.c a.mem → decodeTrapStub X.c X.tenv a.rip = some stub →
    X64.mapped a.mem (a.gprs X64.Reg.rsp - 8#64) 8 = true →
    ∃ t, runTrapStub X.c X.tenv a = some t ∧ StubEnd X a stub t

structure PathsGoal : Prop where
  exist : PathsExist
  real : PathsReal
  stubs : StubsRun

def PairLogs : Prop :=
  ∀ (X : Ctx) (cuts : List CutSpec) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid) (ao : Outcome) (io : IrSymOutcome)
    (ρ : SymEnv) (m' : Ir.Mem),
    LeafOk X → checkMatchPair X.rr X.M X.f X.fr cuts ci blk ao io = .ok () →
    evalSymCond ρ ao.cond = true → evalSymCond ρ io.cond = true →
    io.end_ ≠ .unreachable → CanonIntsOk ρ ci → ρ.vars entryVar = X.L.entrySp → IrFacts X.L X.c ρ io m' →
    LogOk X ρ ao.state

def TrapHere (X : Ctx) (ae : OutcomeEnd) (k : Ir.TrapKind) (site : Option Nat) (m' : Ir.Mem) (a' : X64.State) : Prop :=
  ∃ pc stub, ae = .atStub pc stub ∧ X64.mapped a'.mem (a'.gprs X64.Reg.rsp - 8#64) 8 = true ∧
    ∀ t, StubEnd X a' stub t → TrapRelX64 X.tenv X.L X.c X.a0 k site m' t

def StopsWith (W : Ir.World) (M : Ir.Module) (s : Ir.State) (e : Ir.End) : Prop :=
  ∃ t, Through W M s t ∧ ∀ ch, Ir.step W.toFixed M ch t = .fin e

inductive JumpTo (X : Ctx) (cuts : List CutSpec) (ae : OutcomeEnd) (s : Ir.State) (m' : Ir.Mem) (a' : X64.State) :
    Prop where
  | cut (cs : CutSpec) (e : Ir.Env) : cs ∈ cuts → Through X.W X.M s (initState X.f cs.blk e m') →
      CutRelX64 X.T X.L X.c X.f cs X.a0 (initState X.f cs.blk e m') a' → JumpTo X cuts ae s m' a'
  | ret (v : Option Ir.Val) : StopsWith X.W X.M s (.ret v m') → ExitAtX64 X.rr X.M X.f X.L X.c X.a0 v m' a' →
      JumpTo X cuts ae s m' a'
  | trap (k : Ir.TrapKind) (site : Option Nat) : StopsWith X.W X.M s (.trap k site m') → TrapHere X ae k site m' a' →
      JumpTo X cuts ae s m' a'
  | dead : Dead X.W X.M s → JumpTo X cuts ae s m' a'

def PairEnd (X : Ctx) (ρ : SymEnv) (ae : OutcomeEnd) (ie : A64Leaf.IrSymEnd) (m' : Ir.Mem)
    (a' : X64.State) : Prop :=
  match ie with
  | .ret val => ∀ v, RetVal X.M X.f ρ val v → ExitAtX64 X.rr X.M X.f X.L X.c X.a0 v m' a'
  | .jump _ _ => True
  | .trap k site => TrapHere X ae k site m' a'
  | .unreachable => True

def PairEnds : Prop :=
  ∀ (X : Ctx) (cuts : List CutSpec) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid) (ao : Outcome) (io : IrSymOutcome)
    (ρ : SymEnv) (base : MemFn) (m' : Ir.Mem) (a' : X64.State),
    LeafOk X → checkMatchPair X.rr X.M X.f X.fr cuts ci blk ao io = .ok () →
    evalSymCond ρ ao.cond = true → evalSymCond ρ io.cond = true →
    CanonIntsOk ρ ci → BlockEnv X ρ base → IrFacts X.L X.c ρ io m' → LogOk X ρ ao.state →
    MachRel ρ base (Outcome.last X ao) a' → EndAt X X.cuts ao.end_ a' →
    PairEnd X ρ ao.end_ io.end_ m' a'

structure PairGoal : Prop where
  logs : PairLogs
  ends : PairEnds

def EntryCut : Prop :=
  ∀ (X : Ctx) (args : List Ir.Val) (m0 : Ir.Mem),
    LeafOk X → EntryRelX64 X.M X.f X.L X.c args m0 X.a0 →
    ∃ cs ∈ X.cuts, CutRelX64 X.T X.L X.c X.f cs X.a0 (initLeafIrState X.M X.f args m0) X.a0

structure StartRel (X : Ctx) (ρ : SymEnv) (st : BlockStart) (s : Ir.State) (a : X64.State) : Prop where
  env : BlockEnv X ρ a.mem
  mach : MachRel ρ a.mem st.ss a
  ir : ∀ fr ∈ s.frames, IrEnvFindRel X.T ρ fr.env st.env
  nonNeg : NonNegVarsOk ρ st.nn
  canon : CanonIntsOk ρ st.ci
  path : evalSymCond ρ st.ss.path = true

structure StartOk (X : Ctx) (st : BlockStart) (s : Ir.State) (a : X64.State) (vars : Nat → BitVec 64) : Prop where
  ci : st.ss.ci = st.ci
  steps : st.ss.steps = 0
  irWrites : SymWriteIr st.ss.writes = []
  reads : st.ss.reads = []
  envLe : IrEnvMemLe 0 st.env
  rel : ∀ ρ : SymEnv, ρ.vars = vars → ρ.memAt 0 = a.mem → StartRel X ρ st s a

def BlockStarts : Prop :=
  ∀ (X : Ctx) (cs : CutSpec) (s : Ir.State) (a : X64.State) (st : BlockStart),
    LeafOk X → cs ∈ X.cuts → CutRelX64 X.T X.L X.c X.f cs X.a0 s a →
    startBlock X.M X.fr cs = .ok st → ∃ vars, StartOk X st s a vars

def FrameIsHint : Prop :=
  ∀ (M : Ir.Module) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) (fr : Frame)
    (cuts : List CutSpec) (inn : Nat), resolveCuts M c hint tenv f inn = .ok (fr, cuts) →
    fr = { frameOfHint hint with inn := inn } ∧ fr.ok = true ∧ isLeafTarget M.tab.target = true ∧ c.base.toNat % 16 = 0 ∧
      (4096 ≤ fr.locals → fr.climbed c = true)

structure CutGoal : Prop where
  frame : FrameIsHint
  entry : EntryCut
  starts : BlockStarts

def IrForeverGoal : Prop :=
  ∀ (X : Ctx) (blk : Ir.Bid) (b : Ir.Block) (nn : List Nat) (e : Ir.Env) (m : Ir.Mem)
    (env : List (Ir.Vid × Ir.Ty × SymExpr)) (ρ0 : SymEnv) (outs : List IrSymOutcome),
    LeafOk X → X.blocks[blk]? = some b →
    runIrInsts X.M X.f blk X.blocks nn b.insts.toList 0 env .tt [] [] 0 = .ok outs →
    IrEnvFindRel X.T ρ0 e env → IrEnvMemLe 0 env → NonNegVarsOk ρ0 nn →
    MemRel X.L X.c m (ρ0.memAt 0) → ρ0.vars A64Leaf.threadVar = X.L.thread → IrForeverInit X.W X.M (initState X.f blk e m) →
    ∃ io ∈ outs, ∃ ρ m' tgt args e', ρ.vars = ρ0.vars ∧ ρ.memAt 0 = ρ0.memAt 0 ∧
      evalSymCond ρ io.cond = true ∧ IrFacts X.L X.c ρ io m' ∧ io.end_ = .jump tgt args ∧
      ArgVals X.T ρ args e' ∧ IrForeverInit X.W X.M (initState X.f tgt e' m')

def ReachRet (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv)
    (a0 a : X64.State) (v : Option Ir.Val) (m : Ir.Mem) : Prop :=
  ∃ a', ReachStop (leafStop c tenv (retAddr L a0)) a a' ∧ ExitRelX64 M f L c a0 v m a'

def ReachTrap (L : Layout) (c : Code) (tenv : TrapEnv) (a0 a : X64.State) (k : Ir.TrapKind)
    (site : Option Nat) (m : Ir.Mem) : Prop :=
  ∃ a' t, ReachStop (leafStop c tenv (retAddr L a0)) a a' ∧
    runTrapStub c tenv a' = some t ∧ TrapRelX64 tenv L c a0 k site m t

def Reaches (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv)
    (a0 a : X64.State) : Ir.End → Prop
  | .ret v m => ReachRet M f L c tenv a0 a v m
  | .trap k site m => ReachTrap L c tenv a0 a k site m
  | .wrong _ => True

def ReachesAt (rr : X64.Reg) (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv)
    (a0 a : X64.State) : Ir.End → Prop
  | .ret v m => ∃ a', ReachStop (leafStop c tenv (retAddr L a0)) a a' ∧ ExitAtX64 rr M f L c a0 v m a'
  | .trap k site m => ReachTrap L c tenv a0 a k site m
  | .wrong _ => True

def Reached (X : Ctx) (a : X64.State) : Ir.End → Prop
  | .ret v m => ∃ a', ReachStop X.Stop a a' ∧ ExitAtX64 X.rr X.M X.f X.L X.c X.a0 v m a'
  | .trap k site m => ∃ a' t, ReachStop X.Stop a a' ∧ runTrapStub X.c X.tenv a' = some t ∧
      TrapRelX64 X.tenv X.L X.c X.a0 k site m t
  | .wrong _ => True

theorem Reached.at_ {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {c : Code} {hint : A64Leaf.FnHint}
    {tenv : TrapEnv} {L : Layout} {a0 a : X64.State} {cuts : List CutSpec} {blocks : Array Ir.Block} {rr : X64.Reg}
    {e : Ir.End} (h : Reached ⟨cfg, W, M, f, c, hint, tenv, L, a0, cuts, blocks, rr, true⟩ a e) :
    ReachesAt rr M f L c tenv a0 a e := by
  cases e with
  | ret v m => exact h
  | trap k site m => exact h
  | wrong w => trivial

theorem reachesAt_rax {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {tenv : TrapEnv} {a0 a : X64.State}
    {e : Ir.End} (h : ReachesAt X64.Reg.rax M f L c tenv a0 a e) : Reaches M f L c tenv a0 a e := by
  cases e with
  | ret v m => obtain ⟨a', h1, h2⟩ := h; exact ⟨a', h1, exitAt_rax.mp h2⟩
  | trap k site m => exact h
  | wrong w => trivial

def LeafSoundX64 : Prop :=
  ∀ (cfg : CheckConfig) (W : Ir.World) (M : Ir.Module) (f : Ir.FnId) (c : Code) (hint : A64Leaf.FnHint)
    (tenv : TrapEnv) (L : Layout) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : X64.State) (out : Ir.End),
    checkLeafX64 cfg M c hint tenv f = .ok () → L.frame = frameOfHint hint →
    EntryRelX64 M f L c args m0 a0 → IrEndsInit W M (initLeafIrState M f args m0) out →
    Reaches M f L c tenv a0 a0 out

def LeafForeverX64 : Prop :=
  ∀ (cfg : CheckConfig) (W : Ir.World) (M : Ir.Module) (f : Ir.FnId) (c : Code) (hint : A64Leaf.FnHint)
    (tenv : TrapEnv) (L : Layout) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : X64.State),
    checkLeafX64 cfg M c hint tenv f = .ok () → L.frame = frameOfHint hint →
    EntryRelX64 M f L c args m0 a0 → IrForeverInit W M (initLeafIrState M f args m0) →
    ForeverStop (leafStop c tenv (retAddr L a0)) a0

def GoesWrong (W : Ir.World) (M : Ir.Module) (s : Ir.State) : Prop :=
  ∃ w, Ir.Ends W M s [] (.wrong w)

structure SourceMatched (W : Ir.World) (I M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code)
    (tenv : TrapEnv) (a0 : X64.State) (s t : Ir.State) : Prop where
  ends : ∀ e, IrEndsInit W M t e →
    GoesWrong W I s ∨ ∃ e', Ir.Ends W I s [] e' ∧ e'.Less e ∧ Reaches M f L c tenv a0 a0 e
  forever : IrForeverInit W M t →
    GoesWrong W I s ∨ (Ir.Forever W I s ∧ ForeverStop (leafStop c tenv (retAddr L a0)) a0)

def LeafSoundSourceX64 : Prop :=
  ∀ (cfg : CheckConfig) (W : Ir.World) (I M : Ir.Module) (f : Ir.FnId) (c : Code) (hint : A64Leaf.FnHint)
    (tenv : TrapEnv) (L : Layout) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : X64.State),
    Ir.Refines W I M → checkLeafX64 cfg M c hint tenv f = .ok () → L.frame = frameOfHint hint →
    Ir.ArgsOk I f args → EntryRelX64 M f L c args m0 a0 →
    ∃ ch s, Ir.start I ch f args m0 = some s ∧
      SourceMatched W I M f L c tenv a0 s (initLeafIrState M f args m0)

def LeafEndsSourceX64 : Prop :=
  ∀ (cfg : CheckConfig) (W : Ir.World) (I M : Ir.Module) (f : Ir.FnId) (c : Code) (hint : A64Leaf.FnHint)
    (tenv : TrapEnv) (L : Layout) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : X64.State),
    Ir.Refines W I M → checkLeafX64 cfg M c hint tenv f = .ok () → L.frame = frameOfHint hint →
    Ir.ArgsOk I f args → EntryRelX64 M f L c args m0 a0 →
    ∃ ch s, Ir.start I ch f args m0 = some s ∧
      ∀ e, IrEndsInit W M (initLeafIrState M f args m0) e →
        GoesWrong W I s ∨ ∃ e', Ir.Ends W I s [] e' ∧ e'.Less e ∧ Reaches M f L c tenv a0 a0 e

end X64Leaf.Sim
