import A64Leaf.Pair

set_option autoImplicit false

namespace A64Leaf

def homeKept (M : Ir.Module) (cs : CutSpec) : Bool := !inX28 M.tab.target || (slotOf cs.saved 28).isNone

def checkBlock (cfg : CheckConfig) (M : Ir.Module) (f : Ir.FnId) (c : Code) (tenv : TrapEnv)
    (fm : FrameMode) (cuts : List CutSpec) (blocks : Array Ir.Block) (afterFramePc : BitVec 64)
    (b0HasSetup : Bool) (tbl : Known) (cs : CutSpec) : Except Refusal Unit := do
  let b ← match blocks[cs.blk]? with
    | some blk => .ok blk
    | none => .error (.badBlockHint cs.blk "block index out of range")
  let spVarId : Nat := 10000
  let fpVarId : Nat := 10001
  if !(savedOk fm spVarId fpVarId cs && homeKept M cs) then
    .error (.badPrologue cs.pc "saved registers without a slot of their own")
  let lrCurVarId : Nat := 10002
  let baseReg (i : Fin 31) : SymExpr := .var (20000 + i.val)
  let mut regs : Fin 31 → SymExpr := baseReg
  let mut irEnv : List (Ir.Vid × Ir.Ty × SymExpr) := []
  let mut nonNegVars : List Nat := []
  let mut canonInts : List (Nat × Bool × Nat) := []
  let mut nextVar : Nat := 40000
  for bind in cs.bindings do
    let (ve, vidOpt) : SymExpr × Option Nat := match bind.place with
      | .reg r =>
        if h : r.toNat < 31 then (baseReg ⟨r.toNat, h⟩, some (20000 + r.toNat))
        else (.var nextVar, some nextVar)
      | .const v => (.const v, none)
      | .addr off total => (slotExpr spVarId off total, none)
      | .slotSp _ _ => (.var nextVar, some nextVar)
    match vidOpt, bind.mode, M.tab.types.key bind.ty with
    | some nid, .canon, .int false bw =>
      if bw.bits < 64 then
        nonNegVars := nid :: nonNegVars
        canonInts := (nid, false, bw.bits) :: canonInts
    | some nid, .canon, .int true bw =>
      if bw.bits < 64 then
        canonInts := (nid, true, bw.bits) :: canonInts
    | some nid, .canon, .bool =>
      nonNegVars := nid :: nonNegVars
      canonInts := (nid, false, 1) :: canonInts
    | some nid, .canon, .char =>
      nonNegVars := nid :: nonNegVars
      canonInts := (nid, false, 32) :: canonInts
    | _, _, _ => pure ()
    let canonVe : SymExpr := match bind.mode, M.tab.types.key bind.ty with
      | .lowBits, .int true bw => if bw.bits < 64 then .un (.sext bw.bits) .x ve else ve
      | .lowBits, .int false bw => if bw.bits < 64 then .un (.zext bw.bits) .x ve else ve
      | .lowBits, .bool => .un (.zext 1) .x ve
      | .lowBits, .char => .un (.zext 32) .x ve
      | _, _ => ve
    nextVar := nextVar + 1
    irEnv := (bind.vid, bind.ty, canonVe) :: irEnv
  let initSpExpr : SymExpr := match fm with
    | .frameless => .var spVarId
    | .leafFrame locals hls => symAddrOffset (.var spVarId) (BitVec.ofInt 64 (-(16 + locals : Nat)))
  match fm with
  | .leafFrame _ _ =>
    regs := fun i =>
      if i.val == 29 then .var fpVarId
      else if i.val == 30 then .var lrCurVarId
      else regs i
  | .frameless => pure ()
  let ssInit : SymState := {
    regs := regs
    sp := initSpExpr
    pc := cs.pc
    flags := { n := .cmp .ne .x (.var 30000) (.const 0#64)
               z := .cmp .ne .x (.var 30001) (.const 0#64)
               c := .cmp .ne .x (.var 30002) (.const 0#64)
               v := .cmp .ne .x (.var 30003) (.const 0#64) }
    memId := 0
    writes := startWrites fm spVarId fpVarId cs
    reads := []
    path := .tt
    steps := 0
  }
  let ss0 ← match cs.blk == 0, fm with
    | true, .leafFrame _ _ =>
      if afterFramePc == cs.pc then .ok ssInit
      else
        let sPre := { ssInit with pc := afterFramePc }
        let sPost ← runPrologueSpills c fm spVarId fpVarId baseReg cs.pc 16 sPre
        .ok { sPost with steps := 0, reads := [] }
    | _, _ => .ok ssInit
  let irOuts ← runIrPaths M f cuts blocks nonNegVars cs.blk b.insts.toList irEnv
  let a64Outs ← runA64Paths cfg c tenv fm spVarId fpVarId (entryReg cs.saved) cuts cs.blk cfg.maxBlockSteps
    { ss0 with path := Facts.startPath irEnv (factsAt tbl cs.blk), regs := withHeld (heldAt tbl cs.blk) ss0.regs } true
  if a64Outs.isEmpty then
    .error (.symMismatch cs.blk "no reachable a64 paths")
  for ao in a64Outs do
    for io in irOuts do
      checkPair M fm (entryReg cs.saved) tbl canonInts cs.blk b0HasSetup ao io

def checkClosedAt (rr : A64.Reg) (cfg : CheckConfig) (M : Ir.Module) (c : Code)
    (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) : Except Refusal Unit := do
  let (fm, cuts) ← resolveCuts M c hint tenv f
  let blocks ← match M.body? f with
    | some bs => .ok bs
    | none => .error (.missingBody f)
  checkLeafBodyOps M blocks
  let entryCut ← match cuts.head? with
    | some cs => .ok cs
    | none => .error (.badBlockHint 0 "missing entry cut")
  let afterFramePc ← checkPrologue c fm entryCut
  let b0HasSetup := fm != .frameless && hasNonNopSetup c entryCut.pc 16 afterFramePc
  let tbl : Known :=
    { facts := X64Leaf.Cuts.factsOf M hint f blocks
      held := if hint.facts then Held.infer cfg c tenv fm cuts afterFramePc else []
      ret := rr }
  for cs in cuts do
    checkBlock cfg M f c tenv fm cuts blocks afterFramePc b0HasSetup tbl cs

def checkClosed (cfg : CheckConfig) (M : Ir.Module) (c : Code)
    (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) : Except Refusal Unit := checkClosedAt 0#5 cfg M c hint tenv f

end A64Leaf
