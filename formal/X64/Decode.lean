import X64.Syntax

set_option autoImplicit false

namespace X64

abbrev Dec (α : Type) := StateT (List (BitVec 8)) Option α

namespace Dec

def fail {α : Type} : Dec α := fun _ => none

def byte : Dec (BitVec 8)
  | [] => none
  | b :: rest => some (b, rest)

def le : Nat → Dec Nat
  | 0 => pure 0
  | n + 1 => do
    let b ← byte
    let v ← le n
    pure (b.toNat + 256 * v)

def imm (n : Nat) : Dec (BitVec 64) := do
  let v ← le n
  pure ((BitVec.ofNat (8 * n) v).signExtend 64)

end Dec

open Dec (fail byte imm)

structure Pre where
  opsz : Bool := false
  rep : Bool := false
  pad : Bool := false
  rex : Option (BitVec 8) := none
  deriving DecidableEq, Repr, Inhabited

namespace Pre

def bit (p : Pre) (i : Nat) : Bool := (p.rex.getD 0#8).getLsbD i

def w (p : Pre) : Bool := p.bit 3

def ext (p : Pre) (i n : Nat) : Reg := Fin.ofNat 16 (if p.bit i then n + 8 else n)

def width (p : Pre) : Width := if p.w then .q else if p.opsz then .w else .d

def bare (p : Pre) : Bool := !p.opsz && !p.rep && !p.pad && p.rex.isNone

end Pre

def prefixes (p : Pre) : Dec (Pre × BitVec 8)
  | [] => none
  | b :: rest =>
    if b = 0x66#8 then prefixes { p with opsz := true, pad := p.pad || p.opsz } rest
    else if b = 0x2e#8 then prefixes { p with pad := true } rest
    else if b = 0xf3#8 then
      if p.rep then none else prefixes { p with rep := true } rest
    else if b.toNat / 16 = 4 then
      match rest with
      | [] => none
      | op :: rest => some (({ p with rex := some b }, op), rest)
    else some ((p, b), rest)

inductive RMOpd where
  | reg (r : Reg)
  | mem (a : Addr)
  deriving DecidableEq, Repr

structure RM where
  reg : Reg
  low : Bool
  rm : RMOpd
  deriving DecidableEq, Repr

def sib (p : Pre) (mod : Nat) : Dec Addr := do
  let s ← byte
  let ix := p.ext 1 (s.toNat / 8 % 8)
  let index := if ix = Reg.rsp then none else some (ix, Fin.ofNat 4 (s.toNat / 64))
  if s.toNat % 8 = 5 ∧ mod = 0 then do
    let d ← imm 4
    pure ⟨.none, index, d⟩
  else do
    let d ← imm (if mod = 0 then 0 else if mod = 1 then 1 else 4)
    pure ⟨.reg (p.ext 0 (s.toNat % 8)), index, d⟩

def ea (p : Pre) (mod rm : Nat) : Dec Addr :=
  if rm = 4 then sib p mod
  else if rm = 5 ∧ mod = 0 then do
    let d ← imm 4
    pure ⟨.rip, none, d⟩
  else do
    let d ← imm (if mod = 0 then 0 else if mod = 1 then 1 else 4)
    pure ⟨.reg (p.ext 0 rm), none, d⟩

def modrm (p : Pre) : Dec RM := do
  let m ← byte
  let reg := p.ext 2 (m.toNat / 8 % 8)
  if m.toNat / 64 = 3 then
    pure ⟨reg, p.rex.isNone, .reg (p.ext 0 (m.toNat % 8))⟩
  else do
    let a ← ea p (m.toNat / 64) (m.toNat % 8)
    pure ⟨reg, p.rex.isNone, .mem a⟩

def regOpd (noRex : Bool) (wd : Width) (r : Reg) : Opd :=
  if wd = .b ∧ noRex = true ∧ 4 ≤ r.val then .high (Fin.ofNat 4 (r.val - 4)) else .reg r

def RM.opd (m : RM) (wd : Width) : Opd :=
  match m.rm with
  | .reg r => regOpd m.low wd r
  | .mem a => .mem a

def RM.gpr (m : RM) (wd : Width) : Opd := regOpd m.low wd m.reg

def RM.op (m : RM) : Nat := m.reg.val % 8

def aluOp : Nat → AluOp
  | 0 => .add
  | 1 => .or
  | 2 => .adc
  | 3 => .sbb
  | 4 => .and
  | 5 => .sub
  | 6 => .xor
  | _ => .cmp

def shiftOp : Nat → Option ShiftOp
  | 0 => some .rol
  | 1 => some .ror
  | 4 => some .shl
  | 5 => some .shr
  | 7 => some .sar
  | _ => none

def immLen (wd : Width) : Nat := min wd.bytes 4

def alu (i : AluInstr) : Dec Instr := pure (.alu i)

def shift (i : ShiftInstr) : Dec Instr := pure (.shift i)

def mem (i : MemInstr) : Dec Instr := pure (.mem i)

def flow (i : FlowInstr) : Dec Instr := pure (.flow i)

def group0 (wd : Width) (b : Nat) (p : Pre) : Dec Instr :=
  if b % 8 < 2 then do
    let m ← modrm p
    alu (.bin (aluOp (b / 8)) wd (m.opd wd) (m.gpr wd))
  else if b % 8 < 4 then do
    let m ← modrm p
    alu (.bin (aluOp (b / 8)) wd (m.gpr wd) (m.opd wd))
  else if b % 8 < 6 then do
    let v ← imm (immLen wd)
    alu (.bin (aluOp (b / 8)) wd (.reg .rax) (.imm v))
  else fail

def shiftGroup (wd : Width) (m : RM) (n : Count) : Dec Instr :=
  match shiftOp m.op with
  | some op => shift (.sh op wd (m.opd wd) n)
  | none => fail

def group3 (wd : Width) (m : RM) : Dec Instr :=
  match m.op with
  | 0 => do
    let v ← imm (immLen wd)
    alu (.bin .test wd (m.opd wd) (.imm v))
  | 2 => alu (.un .not wd (m.opd wd))
  | 3 => alu (.un .neg wd (m.opd wd))
  | 4 => shift (.mulA false wd (m.opd wd))
  | 5 => shift (.mulA true wd (m.opd wd))
  | 6 => shift (.divA false wd (m.opd wd))
  | 7 => shift (.divA true wd (m.opd wd))
  | _ => fail

def group5 (wd : Width) (b : Nat) (p : Pre) (m : RM) : Dec Instr :=
  match m.op with
  | 0 => alu (.un .inc wd (m.opd wd))
  | 1 => alu (.un .dec wd (m.opd wd))
  | 6 => if b = 0xff ∧ p.opsz = false then mem (.push (m.opd .q)) else fail
  | _ => fail

def oneRM (wd : Width) (b : Nat) (p : Pre) : Dec Instr := do
  let m ← modrm p
  if b = 0x80 ∨ b = 0x83 then do
    let v ← imm 1
    alu (.bin (aluOp m.op) wd (m.opd wd) (.imm v))
  else if b = 0x81 then do
    let v ← imm (immLen wd)
    alu (.bin (aluOp m.op) wd (m.opd wd) (.imm v))
  else if b = 0x84 ∨ b = 0x85 then alu (.bin .test wd (m.opd wd) (m.gpr wd))
  else if b = 0x86 ∨ b = 0x87 then alu (.xchg wd (m.opd wd) (m.gpr wd))
  else if b = 0x88 ∨ b = 0x89 then alu (.mov wd (m.opd wd) (m.gpr wd))
  else if b = 0x8a ∨ b = 0x8b then alu (.mov wd (m.gpr wd) (m.opd wd))
  else if b = 0x8d then
    match m.rm with
    | .mem a => alu (.lea wd m.reg a)
    | .reg _ => fail
  else if b = 0x8f then
    if m.op = 0 ∧ p.opsz = false then mem (.pop (m.opd .q)) else fail
  else if b = 0x63 then
    if p.w then alu (.movsx .q .d m.reg (m.opd .d)) else fail
  else if b = 0x69 then do
    let v ← imm (immLen wd)
    shift (.imul wd m.reg (m.opd wd) (.imm v))
  else if b = 0x6b then do
    let v ← imm 1
    shift (.imul wd m.reg (m.opd wd) (.imm v))
  else if b = 0xc0 ∨ b = 0xc1 then do
    let n ← byte
    shiftGroup wd m (.imm n)
  else if b = 0xd0 ∨ b = 0xd1 then shiftGroup wd m (.imm 1#8)
  else if b = 0xd2 ∨ b = 0xd3 then shiftGroup wd m .cl
  else if b = 0xc6 ∨ b = 0xc7 then
    if m.op = 0 then do
      let v ← imm (immLen wd)
      alu (.mov wd (m.opd wd) (.imm v))
    else fail
  else if b = 0xf6 ∨ b = 0xf7 then group3 wd m
  else if b = 0xfe ∨ b = 0xff then group5 wd b p m
  else fail

def near (b : Nat) : Dec Instr :=
  if b / 16 = 7 then do
    let d ← imm 1
    flow (.jcc (.ofBits (BitVec.ofNat 4 b)) d)
  else if b = 0x68 then do
    let v ← imm 4
    mem (.push (.imm v))
  else if b = 0x6a then do
    let v ← imm 1
    mem (.push (.imm v))
  else if b = 0xc3 then flow .ret
  else if b = 0xc9 then mem .leave
  else if b = 0xcc then flow .int3
  else if b = 0xe8 then do
    let d ← imm 4
    flow (.call d)
  else if b = 0xe9 then do
    let d ← imm 4
    flow (.jmp d)
  else if b = 0xeb then do
    let d ← imm 1
    flow (.jmp d)
  else fail

def isNear (b : Nat) : Bool :=
  b / 16 == 7 || b == 0x68 || b == 0x6a || b == 0xc3 || b == 0xc9 || b == 0xcc || b == 0xe8 || b == 0xe9 || b == 0xeb

def oneByte (p : Pre) (b : Nat) : Dec Instr :=
  let wd := if b % 2 = 0 then .b else p.width
  let r := p.ext 0 (b % 8)
  if isNear b then
    if p.opsz then fail else near b
  else if b / 16 = 5 then
    if p.opsz then fail
    else if b % 16 < 8 then mem (.push (.reg r))
    else mem (.pop (.reg r))
  else if p.opsz = true ∧ p.w = true then fail
  else if b < 0x40 then group0 wd b p
  else if b / 8 = 0x90 / 8 then
    if b = 0x90 ∧ p.bit 0 = false then flow .nop
    else alu (.xchg p.width (.reg r) (.reg .rax))
  else if b = 0x99 then shift (.signA p.width)
  else if b = 0xa8 ∨ b = 0xa9 then do
    let v ← imm (immLen wd)
    alu (.bin .test wd (.reg .rax) (.imm v))
  else if b / 8 = 0xb0 / 8 then do
    let v ← imm 1
    alu (.mov .b (regOpd p.rex.isNone .b r) (.imm v))
  else if b / 8 = 0xb8 / 8 then do
    let v ← imm p.width.bytes
    alu (.mov p.width (.reg r) (.imm v))
  else if b = 0x63 ∨ b = 0x69 ∨ b = 0x6b ∨ b = 0x8d then oneRM p.width b p
  else oneRM wd b p

def scanOp (rep : Bool) (b : Nat) : Option ScanOp :=
  if b = 0xb8 then if rep then some .popcnt else none
  else if b = 0xbc then some (if rep then .tzcnt else .bsf)
  else if b = 0xbd then some (if rep then .lzcnt else .bsr)
  else none

def twoRep (p : Pre) (b : Nat) : Dec Instr :=
  if b = 0x1e then do
    let c ← byte
    if c = 0xfa#8 ∧ p.opsz = false ∧ p.rex = none then flow .endbr64 else fail
  else if p.opsz then fail
  else if b = 0x6f then do
    let m ← modrm p
    match m.rm with
    | .reg r => mem (.xmov m.reg r)
    | .mem a => mem (.xload false m.reg a)
  else if b = 0x7f then do
    let m ← modrm p
    match m.rm with
    | .reg r => mem (.xmov r m.reg)
    | .mem a => mem (.xstore false a m.reg)
  else if b = 0x7e then do
    let m ← modrm p
    match m.rm with
    | .reg r => mem (.xmovLow m.reg r)
    | .mem a => mem (.toX .q m.reg (.mem a))
  else fail

def twoOpsz (p : Pre) (b : Nat) : Dec Instr :=
  let wd := if p.w then Width.q else .d
  if b = 0x6e then do
    let m ← modrm p
    mem (.toX wd m.reg (m.opd wd))
  else if b = 0x7e then do
    let m ← modrm p
    mem (.ofX wd (m.opd wd) m.reg)
  else if b = 0xd6 then do
    let m ← modrm p
    match m.rm with
    | .reg r => mem (.xmovLow r m.reg)
    | .mem a => mem (.ofX .q (.mem a) m.reg)
  else if b = 0xef then do
    let m ← modrm p
    match m.rm with
    | .reg r => mem (.pxor m.reg (.reg r))
    | .mem a => mem (.pxor m.reg (.mem a))
  else if b = 0x6f then do
    let m ← modrm p
    match m.rm with
    | .reg r => mem (.xmov m.reg r)
    | .mem a => mem (.xload true m.reg a)
  else if b = 0x7f then do
    let m ← modrm p
    match m.rm with
    | .reg r => mem (.xmov r m.reg)
    | .mem a => mem (.xstore true a m.reg)
  else fail

def isOpsz (b : Nat) : Bool :=
  b == 0x6e || b == 0x7e || b == 0xd6 || b == 0xef || b == 0x6f || b == 0x7f

def twoPlain (p : Pre) (b : Nat) : Dec Instr :=
  if b = 0x0b then
    if p.rex = none then flow .ud2 else fail
  else if b / 16 = 8 then do
    let d ← imm 4
    flow (.jcc (.ofBits (BitVec.ofNat 4 b)) d)
  else if b / 8 = 0xc8 / 8 then shift (.bswap p.width (p.ext 0 (b % 8)))
  else if b / 16 = 9 then do
    let m ← modrm p
    alu (.setcc (.ofBits (BitVec.ofNat 4 b)) (m.opd .b))
  else if b = 0x28 then do
    let m ← modrm p
    match m.rm with
    | .reg r => mem (.xmov m.reg r)
    | .mem a => mem (.xload true m.reg a)
  else if b = 0x29 then do
    let m ← modrm p
    match m.rm with
    | .reg r => mem (.xmov r m.reg)
    | .mem a => mem (.xstore true a m.reg)
  else if b = 0xb7 then do
    let m ← modrm p
    alu (.movzx p.width .w m.reg (m.opd .w))
  else if b = 0xbf then do
    let m ← modrm p
    alu (.movsx p.width .w m.reg (m.opd .w))
  else fail

def isPlain (b : Nat) : Bool :=
  b == 0x0b || b / 16 == 8 || b / 8 == 0xc8 / 8 || b / 16 == 9 || b == 0x28 || b == 0x29 || b == 0xb7 || b == 0xbf

def twoSized (p : Pre) (b : Nat) : Dec Instr := do
  let m ← modrm p
  if b / 16 = 4 then alu (.cmovcc (.ofBits (BitVec.ofNat 4 b)) p.width m.reg (m.opd p.width))
  else if b = 0xb6 then alu (.movzx p.width .b m.reg (m.opd .b))
  else if b = 0xbe then alu (.movsx p.width .b m.reg (m.opd .b))
  else if b = 0xaf then shift (.imul p.width m.reg (.reg m.reg) (m.opd p.width))
  else if b = 0xa4 then do
    let n ← byte
    shift (.shld p.width (m.opd p.width) m.reg (.imm n))
  else if b = 0xa5 then shift (.shld p.width (m.opd p.width) m.reg .cl)
  else if b = 0xac then do
    let n ← byte
    shift (.shrd p.width (m.opd p.width) m.reg (.imm n))
  else if b = 0xad then shift (.shrd p.width (m.opd p.width) m.reg .cl)
  else fail

def twoByte (p : Pre) (b : Nat) : Dec Instr :=
  if b = 0x1f then
    if p.rep then fail
    else do
      let m ← modrm p
      if m.op = 0 then flow .nop else fail
  else if p.pad then fail
  else if b = 0xb8 ∨ b = 0xbc ∨ b = 0xbd then
    if p.opsz = true ∧ p.w = true then fail
    else do
      let m ← modrm p
      match scanOp p.rep b with
      | some op => shift (.scan op p.width m.reg (m.opd p.width))
      | none => fail
  else if p.rep then twoRep p b
  else if isPlain b then
    if p.opsz then fail else twoPlain p b
  else if isOpsz b then
    if p.opsz then twoOpsz p b else fail
  else if p.opsz = true ∧ p.w = true then fail
  else twoSized p b

def vex : Dec Instr := do
  let a ← byte
  let c ← byte
  let op ← byte
  let p : Pre := { rex := some ((0x40#8 ||| (if a.getLsbD 7 then 0#8 else 4#8)) |||
    ((if a.getLsbD 6 then 0#8 else 2#8) ||| (if a.getLsbD 5 then 0#8 else 1#8))) }
  let wd := if c.getLsbD 7 then Width.q else .d
  let v : Reg := Fin.ofNat 16 (15 - c.toNat / 8 % 16)
  if c.getLsbD 2 then fail
  else do
    let m ← modrm p
    let o := m.opd wd
    match a.toNat % 32, c.toNat % 4, op.toNat with
    | 2, 0, 0xf2 => shift (.andn wd m.reg v o)
    | 2, 0, 0xf7 => shift (.bextr wd m.reg o v)
    | 2, 1, 0xf7 => shift (.shx .shl wd m.reg o v)
    | 2, 2, 0xf7 => shift (.shx .sar wd m.reg o v)
    | 2, 3, 0xf7 => shift (.shx .shr wd m.reg o v)
    | 2, 3, 0xf6 => shift (.mulx wd m.reg v o)
    | 3, 3, 0xf0 =>
      if v = Reg.rax then do
        let n ← byte
        shift (.rorx wd m.reg o n)
      else fail
    | _, _, _ => fail

def fs : Dec Instr := do
  let r ← byte
  let op ← byte
  let m ← byte
  let s ← byte
  let d ← imm 4
  let p : Pre := { rex := some r }
  if (r = 0x48#8 ∨ r = 0x4c#8) ∧ op = 0x8b#8 ∧ m.toNat / 64 = 0 ∧ m.toNat % 8 = 4 ∧ s = 0x25#8 then
    mem (.fsLoad (p.ext 2 (m.toNat / 8 % 8)) d)
  else fail

def instr : Dec Instr := do
  let (p, b) ← prefixes {}
  if b = 0x0f#8 then do
    let c ← byte
    twoByte p c.toNat
  else if b = 0x90#8 ∧ p.rep = false ∧ p.bit 0 = false then flow .nop
  else if p.rep ∨ p.pad then fail
  else if b = 0xc4#8 then
    if p.bare then vex else fail
  else if b = 0x64#8 then
    if p.bare then fs else fail
  else oneByte p b.toNat

def decode (bytes : List (BitVec 8)) : Option (Instr × Nat) :=
  match instr (bytes.take 15) with
  | some (i, rest) => some (i, (bytes.take 15).length - rest.length)
  | none => none

end X64
