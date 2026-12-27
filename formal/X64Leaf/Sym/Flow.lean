import X64Leaf.Sym.Alu
import X64Leaf.Sym.Shift

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (Code TrapEnv CheckConfig SymExpr SymCond simpAnd simpNot normCond unsat)

inductive SymStep where
  | next (ss : SymState)
  | jump (target : BitVec 64) (ss : SymState)
  | branch (cond : SymCond) (taken fall : BitVec 64) (ss : SymState)
  | ret (ss : SymState)

def symRet (ss : SymState) (next : BitVec 64) : Except Refusal SymStep :=
  if frameOff (ss.regs X64.Reg.rsp) = some 0 then
    if readFrame ss.writes 0 .q = some (.var retVar) then
      .ok (.ret ((ss.setReg X64.Reg.rsp (.bin .add .x (.var entryVar) (.const 8#64))).go next))
    else .error (.code ss.pc "ret" "return address not known")
  else .error (.code ss.pc "ret" "stack pointer not at the return address")

def symFlow (_fr : Frame) (ss : SymState) (next : BitVec 64) (i : X64.FlowInstr) :
    Except Refusal SymStep :=
  match i with
  | .jmp rel => .ok (.jump (next + rel) (ss.go (next + rel)))
  | .jcc c rel =>
    match symCond ss c with
    | .ok e => .ok (.branch e (next + rel) next (ss.go next))
    | .error r => .error r
  | .ret => symRet ss next
  | .nop => .ok (.next (ss.go next))
  | .endbr64 => .ok (.next (ss.go next))
  | .call _ => .error (.code ss.pc "instr" "call")
  | .ud2 => .error (.code ss.pc "instr" "ud2")
  | .int3 => .error (.code ss.pc "instr" "int3")

def symStep (fr : Frame) (ss : SymState) (next : BitVec 64) : X64.Instr → Except Refusal SymStep
  | .alu i => (symAlu fr ss next i).map .next
  | .shift i => (symShift fr ss next i).map .next
  | .mem i => (symMem fr ss next i).map .next
  | .flow i => symFlow fr ss next i

inductive OutcomeEnd where
  | atCut (cs : CutSpec)
  | ret
  | atStub (pc : BitVec 64) (stub : TrapStub)
  deriving DecidableEq, Repr

structure Outcome where
  cond : SymCond
  state : SymState
  end_ : OutcomeEnd

def spMoveOk (ss s' : SymState) : Bool :=
  match frameOff (ss.regs X64.Reg.rsp), frameOff (s'.regs X64.Reg.rsp) with
  | _, none => true
  | none, some _ => false
  | some a, some b =>
    decide (a ≤ b) || ss.writes.all (fun w =>
      match w.space with
      | .irMem => true
      | .frame =>
        match frameOff w.addr with
        | some rel => decide (a - 128 ≤ rel)
        | none => false)

def runX64Paths (c : Code) (tenv : TrapEnv) (fr : Frame) (cuts : List CutSpec) (blk : Ir.Bid) :
    Nat → SymState → Bool → Except Refusal (List Outcome)
  | 0, ss, _ => .error (.code ss.pc "steps" "step limit")
  | fuel + 1, ss, first =>
    match decodeTrapStub c tenv ss.pc with
    | some stub =>
      if ss.steps = 0 then .error (.code ss.pc "trap" "cut at a trap stub")
      else .ok [{ cond := ss.path, state := ss, end_ := .atStub ss.pc stub }]
    | none =>
      match (if first then none else cuts.find? (fun cs => cs.pc == ss.pc)) with
      | some cs => .ok [{ cond := ss.path, state := ss, end_ := .atCut cs }]
      | none =>
        match decodeAt c ss.pc with
        | none => .error (.code ss.pc "decode" "not decoded")
        | some (i, n) =>
          match symStep fr ss (ss.pc + BitVec.ofNat 64 n) i with
          | .error e => .error e
          | .ok (.next s') =>
            if spMoveOk ss s' then runX64Paths c tenv fr cuts blk fuel s' false
            else .error (.code ss.pc "frame" "stack pointer lowered over released slots")
          | .ok (.jump target s') =>
            if c.inBounds target 1 then runX64Paths c tenv fr cuts blk fuel { s' with pc := target } false
            else .error (.code ss.pc "target" "jump out of the function")
          | .ok (.ret s') => .ok [{ cond := ss.path, state := s', end_ := .ret }]
          | .ok (.branch cond taken fall s') =>
            let tc := normCond (simpAnd ss.path cond)
            let fc := normCond (simpAnd ss.path (simpNot cond))
            let side (p : SymCond) (pc : BitVec 64) : Except Refusal (List Outcome) :=
              if unsat p then .ok []
              else if c.inBounds pc 1 then runX64Paths c tenv fr cuts blk fuel { s' with pc := pc, path := p } false
              else .error (.code ss.pc "target" "branch out of the function")
            match side tc taken, side fc fall with
            | .ok xs, .ok ys => .ok (xs ++ ys)
            | .error e, _ => .error e
            | _, .error e => .error e

end X64Leaf
