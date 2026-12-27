import X64Leaf.Sim.Goal
import X64Leaf.Witness

set_option autoImplicit false

namespace X64Leaf.Sim

open X64 (Instr AluInstr ShiftInstr MemInstr FlowInstr Reg Opd Addr Width)
open A64Leaf (Code SymExpr SymCond SymWrite SymEnv evalSymCond)

def listFrom (c : Code) : Nat → BitVec 64 → List (Instr × Nat)
  | 0, _ => []
  | k + 1, pc =>
    match decodeAt c pc with
    | some (i, n) => (i, n) :: listFrom c k (pc + BitVec.ofNat 64 n)
    | none => []

def rbpSlot (disp : BitVec 64) : Opd := .mem ⟨.reg 5, none, disp⟩

def listing : List (Instr × Nat) := [
  (.mem (.push (.reg 5)), 1),
  (.alu (.mov .q (.reg 5) (.reg 4)), 3),
  (.alu (.bin .sub .q (.reg 4) (.imm 0x20#64)), 4),
  (.alu (.mov .q (rbpSlot (-8#64)) (.reg 3)), 4),
  (.alu (.mov .q (rbpSlot (-24#64)) (.reg 7)), 4),
  (.alu (.mov .q (rbpSlot (-16#64)) (.reg 6)), 4),
  (.alu (.mov .q (.reg 3) (rbpSlot (-24#64))), 4),
  (.alu (.mov .q (.reg 8) (rbpSlot (-16#64))), 4),
  (.alu (.bin .xor .d (.reg 9) (.reg 9)), 3),
  (.flow (.jmp 0xf#64), 2),
  (.alu (.movzx .d .b 6 (.mem ⟨.reg 3, some (9, 0), 0#64⟩)), 5),
  (.alu (.bin .cmp .q (.reg 6) (.imm 0x3d#64)), 4),
  (.flow (.jcc .e 0xb#64), 2),
  (.alu (.bin .add .q (.reg 9) (.imm 1#64)), 4),
  (.alu (.bin .cmp .q (.reg 9) (.reg 8)), 3),
  (.flow (.jcc .b (-20#64)), 2),
  (.flow (.jmp 0xf#64), 2),
  (.alu (.bin .add .q (.reg 9) (.imm 1#64)), 4),
  (.flow (.jcc .b 0x11#64), 2),
  (.alu (.mov .q (.reg 0) (.reg 9)), 3),
  (.alu (.mov .q (.reg 3) (rbpSlot (-8#64))), 4),
  (.mem .leave, 1),
  (.flow .ret, 1),
  (.alu (.bin .xor .d (.reg 0) (.reg 0)), 2),
  (.alu (.mov .q (.reg 3) (rbpSlot (-8#64))), 4),
  (.mem .leave, 1),
  (.flow .ret, 1),
  (.alu (.mov .d (.reg 7) (.imm 1#64)), 5),
  (.alu (.mov .d (.reg 6) (.imm 0x1e061#64)), 5),
  (.flow (.call 0xffffffffff9d42c3#64), 5),
  (.flow .ud2, 2)]

def DecodeAccept : Prop := listFrom Witness.code 40 Witness.code.base = listing

def frame0 : Frame := { locals := 32, saved := [(X64.Reg.rbx, 8)] }

def entryAt (d : BitVec 64) : SymExpr := .bin .add .x (.var entryVar) (.const d)

def frameWrite (d : BitVec 64) (v : SymExpr) : SymWrite := ⟨0, .frame, entryAt d, .x, v⟩

def bodyState : SymState where
  regs := fun r =>
    if r = X64.Reg.rsp then entryAt (-40#64) else if r = X64.Reg.rbp then entryAt (-8#64) else .var (regVar r)
  xmm := fun r => (.var (xmmVar r false), .var (xmmVar r true))
  pc := 0x1000#64
  flags := ⟨some .tt, some .tt, some .tt, some .tt, some .tt, some .tt⟩
  memId := 0
  writes := [
    frameWrite (-24#64) (.const 7#64),
    frameWrite (-32#64) (.const 9#64),
    frameWrite (-16#64) (.var (origVar X64.Reg.rbx)),
    frameWrite (-8#64) (.var (origVar X64.Reg.rbp)),
    frameWrite 0#64 (.var retVar)]
  reads := []
  path := .tt
  steps := 1
  ci := []

def entryState : SymState :=
  { bodyState with
    regs := fun r =>
      if r = X64.Reg.rsp then .var entryVar else if r ∈ calleeSaved then .var (origVar r) else .var (regVar r)
    writes := [frameWrite 0#64 (.var retVar)] }

def Accepts {ι : Type} (sym : Frame → SymState → BitVec 64 → ι → Except Refusal SymState) (ss : SymState)
    (is : List ι) : Prop := ∀ i ∈ is, (sym frame0 ss 0x1004#64 i).toOption.isSome = true

def irAt : Opd := .mem ⟨.reg 3, some (9, 0), 0#64⟩

def aluSome : List AluInstr := [
  .mov .q (.reg 5) (.reg 4), .mov .d (.reg 7) (.imm 1#64), .mov .q (rbpSlot (-24#64)) (.reg 7),
  .mov .q (.reg 3) (rbpSlot (-24#64)), .mov .q irAt (.reg 0), .mov .d (.reg 0) irAt,
  .movzx .d .b 6 irAt, .movzx .d .b 0 (.reg 0), .movsx .q .d 0 (.reg 1), .lea .q 0 ⟨.reg 3, some (9, 3), 8#64⟩,
  .bin .add .q (.reg 9) (.imm 1#64), .bin .sub .d (.reg 0) (.reg 1), .bin .xor .d (.reg 9) (.reg 9),
  .bin .and .q (.reg 0) (.reg 1), .bin .or .q (.reg 0) (.reg 1), .bin .cmp .q (.reg 6) (.imm 0x3d#64),
  .bin .cmp .d (.reg 6) (.reg 7), .bin .test .q (.reg 6) (.reg 6), .un .neg .q (.reg 0), .un .not .q (.reg 0),
  .setcc .e (.reg 0), .cmovcc .b .q 0 (.reg 1)]

def shiftSome : List ShiftInstr := [
  .sh .shl .q (.reg 0) (.imm 3#8), .sh .shr .d (.reg 0) (.imm 31#8), .sh .sar .q (.reg 0) .cl,
  .imul .q 0 (.reg 0) (.reg 1), .mulA false .q (.reg 1), .signA .q]

def memSome : List MemInstr := [.push (.reg 0), .pop (.reg 0), .leave]

def divPath : SymState :=
  { bodyState with
    regs := fun r => if r = X64.Reg.rdx then .const 0#64 else bodyState.regs r
    path := .not (.cmp .eq .x (.var (regVar X64.Reg.rcx)) (.const 0#64))
    ci := [(regVar X64.Reg.rcx, false, 32), (regVar X64.Reg.rax, false, 32)] }

structure AcceptGoal : Prop where
  decode : DecodeAccept
  alu : Accepts symAlu bodyState aluSome
  shift : Accepts symShift bodyState shiftSome
  div : Accepts symShift divPath [.divA false .d (.reg 1), .divA false .q (.reg 1)]
  mem : Accepts symMem bodyState memSome
  prologue : Accepts symMem entryState [.push (.reg 5)]
  boolRead : ∀ (next : BitVec 64) (ss : SymState) (e : SymExpr) (c : SymCond),
    A64Leaf.simpConst (.ite c (.const 1#64) (.const 0#64)) = .ite c (.const 1#64) (.const 0#64) →
    symReadOpd frame0 (bodyState.writeReg 0 .b (.ite c (.const 1#64) (.const 0#64))) next .b false (.reg 0) =
      .ok (e, ss) → e = .ite c (.const 1#64) (.const 0#64)

end X64Leaf.Sim
