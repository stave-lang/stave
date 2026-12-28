import X64Leaf.Cut

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (IrSymOutcome SymExpr SymCond SymWrite SymRead simpConst simpNot simpAnd writeListsEq readsCovered
  exprsMatch keyEq goJumpArgs irOpndSym argMatchesTy)

namespace Pairs

open Cuts

def writeInFrame (fr : Frame) (w : SymWrite) : Bool :=
  match w.space with
  | .irMem => true
  | .frame =>
    match frameOff w.addr with
    | some rel => decide (fr.low ≤ rel) && decide (rel + (w.mw.bytes : Int) ≤ fr.high) && fr.clear rel w.mw.bytes
    | none => false

def isVar (e : SymExpr) (v : Nat) : Bool := simpConst e == .var v

def slotHolds (ss : SymState) (rel : Int) (v : Nat) : Bool :=
  match readFrame ss.writes rel .q with
  | some e => isVar e v
  | none => false

def savedOk (fr : Frame) (ss : SymState) : Bool :=
  slotHolds ss 0 retVar && slotHolds ss (-8) (origVar X64.Reg.rbp) &&
  frameOff (ss.regs X64.Reg.rbp) == some (-8) &&
  fr.saved.all (fun p => slotHolds ss (Frame.slot p.2) (origVar p.1)) &&
  savable.all (fun r => decide (r ∈ fr.saved.map Prod.fst) || isVar (ss.regs r) (origVar r))

def inBody (fr : Frame) (ss : SymState) : Bool := frameOff (ss.regs X64.Reg.rsp) == some fr.bodySp

def sameE (T : Ir.Types) (ci : List (Nat × Bool × Nat)) (ty : Ir.Ty) (mode : A64Leaf.RepMode)
    (irE a : SymExpr) : Bool :=
  exprsMatch T ci ty mode irE a || exprsMatch T ci ty mode (plainE ci irE) (plainE ci a) ||
    exprsMatch T ci ty mode (plusE ci irE) (plusE ci a) ||
    (decide (mode = .lowBits) && Half.sameLow T ty (plainE ci irE) (plainE ci a))

def pickE (ci : List (Nat × Bool × Nat)) (path : SymCond) : SymExpr → SymExpr
  | .ite c t f =>
    if apart ci path c then pickE ci path f
    else if apart ci path (simpNot c) then pickE ci path t
    else .ite c (pickE ci path t) (pickE ci path f)
  | .bin op wd a b => .bin op wd (pickE ci path a) (pickE ci path b)
  | .un op wd a => .un op wd (pickE ci path a)
  | .extr wd a b lsb => .extr wd (pickE ci path a) (pickE ci path b) lsb
  | .load mid mw s wd a => .load mid mw s wd (pickE ci path a)
  | .const v => .const v
  | .var id => .var id

def roofE (ci : List (Nat × Bool × Nat)) (e : SymExpr) : Int := Range.hi ci [] 3 (Range.keyOf ci false .x e)

def slimE (ci : List (Nat × Bool × Nat)) : SymExpr → SymExpr
  | .bin .add .x a b =>
    if roofE ci (slimE ci a) + roofE ci (slimE ci b) < 2 ^ 32 then .bin .add .w (slimE ci a) (slimE ci b)
    else .bin .add .x (slimE ci a) (slimE ci b)
  | .bin op wd a b => .bin op wd (slimE ci a) (slimE ci b)
  | .un (.zext k) .x a => if roofE ci (slimE ci a) < (2 ^ k : Nat) then slimE ci a else .un (.zext k) .x (slimE ci a)
  | .un op wd a => .un op wd (slimE ci a)
  | .extr wd a b lsb => .extr wd (slimE ci a) (slimE ci b) lsb
  | .ite c t f => .ite c (slimE ci t) (slimE ci f)
  | .load mid mw s wd a => .load mid mw s wd (slimE ci a)
  | .const v => .const v
  | .var id => .var id

def sameP (T : Ir.Types) (ci : List (Nat × Bool × Nat)) (path : SymCond) (ty : Ir.Ty) (mode : A64Leaf.RepMode)
    (irE a : SymExpr) : Bool :=
  sameE T ci ty mode irE a || sameE T ci ty mode (pickE ci path irE) (pickE ci path a) ||
    sameE T ci ty mode (slimE ci (pickE ci path irE)) (slimE ci (pickE ci path a))

def symPlace (ss : SymState) : CutPlace → Option SymExpr
  | .reg r => some (ss.regs r)
  | .slot below wd => readFrame ss.writes (Frame.slot below) wd
  | .const v => some (.const v)
  | .addr rel => some (slotE rel)
  | .arg off wd => readFrame ss.writes (Frame.arg off) wd

def bindOk (T : Ir.Types) (ci : List (Nat × Bool × Nat)) (path : SymCond) (ss : SymState)
    (args : List (Ir.Vid × Ir.Ty × SymExpr)) (b : CutBinding) : Bool :=
  match args.find? (fun p => p.1 == b.vid), symPlace ss b.place with
  | some p, some a => keyEq T (T.key p.2.1) (T.key b.ty) && sameP T ci path p.2.1 b.mode p.2.2 a
  | _, _ => false

inductive Landing where
  | block (cs : CutSpec) (args : List (Ir.Vid × Ir.Ty × SymExpr))
  | ret (val : Option (Ir.Ty × SymExpr))
  | trap (k : Ir.TrapKind) (site : Option Nat)
  | dead

def endVal (M : Ir.Module) (f : Ir.FnId) (args : List (Ir.Vid × Ir.Ty × SymExpr)) (o : Option Ir.Opnd) :
    Option Landing :=
  match o, (M.head? f).bind (·.ret) with
  | none, none => some (.ret none)
  | some o, some rty =>
    match irOpndSym M args o with
    | some arg => if argMatchesTy M.tab.types rty arg then some (.ret (some (rty, simpConst arg.expr))) else none
    | none => none
  | _, _ => none

def walk (M : Ir.Module) (f : Ir.FnId) (goals : List CutSpec) :
    Nat → Ir.Bid → List (Ir.Vid × Ir.Ty × SymExpr) → Option Landing
  | 0, _, _ => none
  | n + 1, blk, args =>
    match goals.find? (fun cs => cs.blk == blk) with
    | some cs => some (.block cs args)
    | none =>
      match M.block? f blk with
      | none => none
      | some b =>
        match b.insts.toList with
        | i :: _ =>
          match i.op with
          | .panic k => some (.trap k i.site)
          | _ => none
        | [] =>
          match b.term with
          | .unreachable => some .dead
          | .ret o => endVal M f args o
          | .br t =>
            match M.block? f t.blk with
            | none => none
            | some tb =>
              if tb.params.length = t.args.length ∧ (tb.params.map (·.1)).Nodup then
                match goJumpArgs M blk b.term args (tb.params.zip t.args) with
                | .ok xs => walk M f goals n t.blk xs
                | .error _ => none
              else none
          | _ => none

def goalsOf (cuts : List CutSpec) : OutcomeEnd → List CutSpec
  | .atCut cs => cuts.filter (fun c => c.pc == cs.pc && c.blk != 0)
  | _ => []

def checkLogs (fr : Frame) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid) (ao : Outcome)
    (io : IrSymOutcome) : Except Refusal Unit :=
  if !writeListsEq (ao.state.writes.map (plainWrite ci)) (io.writes.map (plainWrite ci)) then
    .error (.block blk "writes" "memory writes differ")
  else if !readsCovered (ao.state.reads.map (plainRead ci)) (io.reads.map (plainRead ci)) then
    .error (.block blk "reads" "a machine load without an IR load")
  else if !ao.state.writes.all (writeInFrame fr) then .error (.block blk "frame" "write outside the frame")
  else .ok ()

def implied (ci : List (Nat × Bool × Nat)) (path : SymCond) (args : List (Ir.Vid × Ir.Ty × SymExpr))
    (φ : SymCond) : Bool :=
  match A64Leaf.Facts.overC args φ with
  | some ψ => apart ci path (simpNot ψ)
  | none => false

def checkCut (T : Ir.Types) (fr : Frame) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid) (ss : SymState)
    (path : SymCond) (cs : CutSpec) (args : List (Ir.Vid × Ir.Ty × SymExpr)) : Except Refusal Unit :=
  if !inBody fr ss then .error (.block blk "sp" "stack pointer at a cut")
  else if !savedOk fr ss then .error (.block blk "saved" "saved registers at a cut")
  else
    match cs.bindings.find? (fun b => !bindOk T ci path ss args b) with
    | none =>
      if cs.facts.all (implied ci path args) then .ok () else .error (.block blk "fact" s!"at block {cs.blk}")
    | some b => .error (.block blk "binding" s!"value {b.vid} at block {cs.blk}")

def checkRet (rr : X64.Reg) (M : Ir.Module) (f : Ir.FnId) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid) (ss : SymState) (path : SymCond)
    (val : Option (Ir.Ty × SymExpr)) : Except Refusal Unit :=
  if (M.head? f).isNone then .error (.ir (.missingFn f))
  else if frameOff (ss.regs X64.Reg.rsp) != some 8 then .error (.block blk "sp" "stack pointer at ret")
  else if !calleeSaved.all (fun r => isVar (ss.regs r) (origVar r)) then
    .error (.block blk "saved" "saved registers at ret")
  else
    match val with
    | none => .ok ()
    | some (t, e) =>
      if sameP M.tab.types ci path t .canon e (ss.regs rr) then .ok ()
      else .error (.block blk "result" "the result register differs")

def checkTrap (fr : Frame) (blk : Ir.Bid) (ss : SymState) (stub : TrapStub) (k : Ir.TrapKind)
    (site : Option Nat) : Except Refusal Unit :=
  if !inBody fr ss then .error (.block blk "sp" "stack pointer at a trap")
  else
    match stub with
    | .ud2 info => if info = some (k, site) then .ok () else .error (.block blk "trap" "ud2 with another site")
    | .call _ k' n =>
      if k' = k ∧ site = some n ∧ n < 2 ^ 32 then
        if savedOk fr ss then .ok () else .error (.block blk "saved" "saved registers at a trap")
      else .error (.block blk "trap" "another kind or site")

def checkEnds (rr : X64.Reg) (M : Ir.Module) (f : Ir.FnId) (fr : Frame) (cuts : List CutSpec) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid)
    (ao : Outcome) (io : IrSymOutcome) : Except Refusal Unit :=
  match io.end_ with
  | .unreachable => .ok ()
  | .ret val =>
    match ao.end_ with
    | .ret => checkRet rr M f ci blk ao.state (simpAnd ao.cond io.cond) val
    | _ => .error (.block blk "end" "IR returns, machine does not")
  | .trap k site =>
    match ao.end_ with
    | .atStub _ stub => checkTrap fr blk ao.state stub k site
    | _ => .error (.block blk "end" "IR traps, machine does not")
  | .jump tgt args =>
    match walk M f (goalsOf cuts ao.end_) 64 tgt args with
    | some .dead => .ok ()
    | some (.block cs args') => checkCut M.tab.types fr ci blk ao.state (simpAnd ao.cond io.cond) cs args'
    | some (.ret val) =>
      match ao.end_ with
      | .ret => checkRet rr M f ci blk ao.state (simpAnd ao.cond io.cond) val
      | _ => .error (.block blk "end" s!"IR jumps to block {tgt} and returns, machine does not")
    | some (.trap k site) =>
      match ao.end_ with
      | .atStub _ stub => checkTrap fr blk ao.state stub k site
      | _ => .error (.block blk "end" s!"IR jumps to block {tgt} and traps, machine does not")
    | none => .error (.block blk "end" s!"IR jump to block {tgt} is not where the machine goes")

end Pairs

open Pairs in
def checkMatchPair (rr : X64.Reg) (M : Ir.Module) (f : Ir.FnId) (fr : Frame) (cuts : List CutSpec) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid)
    (ao : Outcome) (io : IrSymOutcome) : Except Refusal Unit :=
  if apart ci ao.cond io.cond then .ok ()
  else if io.end_ = .unreachable then .ok ()
  else
    match checkLogs fr ci blk ao io with
    | .error e => .error e
    | .ok () => checkEnds rr M f fr cuts ci blk ao io

end X64Leaf
