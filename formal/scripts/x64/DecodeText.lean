import X64.Decode

open X64

def hexVal (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

def bytesOf : List Char → List (BitVec 8)
  | a :: b :: rest => BitVec.ofNat 8 (hexVal a * 16 + hexVal b) :: bytesOf rest
  | _ => []

def hx (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def low8 : Array String := #["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"]

def regText (wd : Width) (r : Reg) : String :=
  let n := r.val
  if n < 8 then
    let s := low8[n]!
    match wd with
    | .q => "r" ++ s
    | .d => "e" ++ s
    | .w => s
    | .b => if n < 4 then (s.take 1).toString ++ "l" else s ++ "l"
  else
    "r" ++ toString n ++ (match wd with | .q => "" | .d => "d" | .w => "w" | .b => "b")

def xmm (r : XReg) : String := "xmm" ++ toString r.val

def addrText (a : Addr) : String :=
  let b := match a.base with
    | .none => ""
    | .reg r => regText .q r
    | .rip => "rip"
  let i := match a.index with
    | none => ""
    | some (r, k) => (if b.isEmpty then "" else "+") ++ regText .q r ++ "*" ++ toString (2 ^ k.val)
  let v := if a.base = .rip then (a.disp.toNat : Int) else a.disp.toInt
  if b.isEmpty && i.isEmpty then "[" ++ hx a.disp.toNat ++ "]"
  else if b.isEmpty then
    "[" ++ i ++ (if v < 0 then "-" ++ hx v.natAbs else if v = 0 then "" else "+" ++ hx v.natAbs) ++ "]"
  else "[" ++ b ++ i ++ (if v < 0 then "-" ++ hx v.natAbs else if v = 0 then "" else "+" ++ hx v.natAbs) ++ "]"

def ptr : Width → String
  | .b => "BYTE PTR "
  | .w => "WORD PTR "
  | .d => "DWORD PTR "
  | .q => "QWORD PTR "

def opdText (wd : Width) : Opd → String
  | .reg r => regText wd r
  | .high r => (low8[r.val]!.take 1).toString ++ "h"
  | .mem a => ptr wd ++ addrText a
  | .imm v => hx (v.toNat % 2 ^ wd.bits)

def condText : Cond → String
  | .o => "o"
  | .no => "no"
  | .b => "b"
  | .ae => "ae"
  | .e => "e"
  | .ne => "ne"
  | .be => "be"
  | .a => "a"
  | .s => "s"
  | .ns => "ns"
  | .p => "p"
  | .np => "np"
  | .l => "l"
  | .ge => "ge"
  | .le => "le"
  | .g => "g"

def aluText : AluOp → String
  | .add => "add"
  | .sub => "sub"
  | .and => "and"
  | .or => "or"
  | .xor => "xor"
  | .cmp => "cmp"
  | .test => "test"
  | .adc => "adc"
  | .sbb => "sbb"

def unText : UnOp → String
  | .not => "not"
  | .neg => "neg"
  | .inc => "inc"
  | .dec => "dec"

def shText : ShiftOp → String
  | .shl => "shl"
  | .shr => "shr"
  | .sar => "sar"
  | .rol => "rol"
  | .ror => "ror"

def scanText : ScanOp → String
  | .bsf => "bsf"
  | .bsr => "bsr"
  | .tzcnt => "tzcnt"
  | .lzcnt => "lzcnt"
  | .popcnt => "popcnt"

def cntText : Count → String
  | .imm n => hx n.toNat
  | .cl => "cl"

def ins (name : String) (ops : List String) : String := name ++ " " ++ ",".intercalate ops

def aluInstr : AluInstr → String
  | .mov wd d s => ins "mov" [opdText wd d, opdText wd s]
  | .movzx dw sw d s => ins "movzx" [regText dw d, opdText sw s]
  | .movsx dw sw d s => ins (if sw = .d then "movsxd" else "movsx") [regText dw d, opdText sw s]
  | .lea wd d a => ins "lea" [regText wd d, addrText a]
  | .bin op wd d s => ins (aluText op) [opdText wd d, opdText wd s]
  | .un op wd d => ins (unText op) [opdText wd d]
  | .setcc c d => ins ("set" ++ condText c) [opdText .b d]
  | .cmovcc c wd d s => ins ("cmov" ++ condText c) [regText wd d, opdText wd s]
  | .xchg wd d s => ins "xchg" [opdText wd d, opdText wd s]

def shiftInstr : ShiftInstr → String
  | .sh op wd d n => ins (shText op) [opdText wd d, cntText n]
  | .shld wd d s n => ins "shld" [opdText wd d, regText wd s, cntText n]
  | .shrd wd d s n => ins "shrd" [opdText wd d, regText wd s, cntText n]
  | .mulA sg wd s => ins (if sg then "imul" else "mul") [opdText wd s]
  | .imul wd d a (.imm v) => ins "imul" [regText wd d, opdText wd a, opdText wd (.imm v)]
  | .imul wd d a b => if a = .reg d then ins "imul" [regText wd d, opdText wd b] else "imul ?"
  | .divA sg wd s => ins (if sg then "idiv" else "div") [opdText wd s]
  | .signA wd => ins (match wd with | .q => "cqo" | .d => "cdq" | .w => "cwd" | .b => "?") []
  | .scan op wd d s => ins (scanText op) [regText wd d, opdText wd s]
  | .bswap wd r => ins "bswap" [regText wd r]
  | .andn wd d a b => ins "andn" [regText wd d, regText wd a, opdText wd b]
  | .bextr wd d s c => ins "bextr" [regText wd d, opdText wd s, regText wd c]
  | .shx op wd d s n => ins (shText op ++ "x") [regText wd d, opdText wd s, regText wd n]
  | .rorx wd d s n => ins "rorx" [regText wd d, opdText wd s, hx n.toNat]
  | .mulx wd h l s => ins "mulx" [regText wd h, regText wd l, opdText wd s]

def memInstr : MemInstr → String
  | .push s => ins "push" [opdText .q s]
  | .pop d => ins "pop" [opdText .q d]
  | .leave => "leave "
  | .xload al d a => ins (if al then "movdqa" else "movdqu") [xmm d, "XMMWORD PTR " ++ addrText a]
  | .xstore al a s => ins (if al then "movdqa" else "movdqu") ["XMMWORD PTR " ++ addrText a, xmm s]
  | .xmov d s => ins "movdqa" [xmm d, xmm s]
  | .pxor d (.reg s) => ins "pxor" [xmm d, xmm s]
  | .pxor d (.mem a) => ins "pxor" [xmm d, "XMMWORD PTR " ++ addrText a]
  | .toX wd d s => ins (if wd = .q then "movq" else "movd") [xmm d, opdText wd s]
  | .ofX wd d s => ins (if wd = .q then "movq" else "movd") [opdText wd d, xmm s]
  | .xmovLow d s => ins "movq" [xmm d, xmm s]
  | .fsLoad d v => ins "mov" [regText .q d, "QWORD PTR fs:" ++ hx v.toNat]

def flowInstr (next : BitVec 64) : FlowInstr → String
  | .jmp rel => ins "jmp" [hx (next + rel).toNat]
  | .jcc c rel => ins ("j" ++ condText c) [hx (next + rel).toNat]
  | .call rel => ins "call" [hx (next + rel).toNat]
  | .ret => "ret "
  | .ud2 => "ud2 "
  | .int3 => "int3 "
  | .nop => "nop "
  | .endbr64 => "endbr64 "

def line (addr : BitVec 64) (bs : List (BitVec 8)) : String :=
  match decode bs with
  | none => "none"
  | some (i, n) =>
    let t := match i with
      | .alu i => aluInstr i
      | .shift i => shiftInstr i
      | .mem i => memInstr i
      | .flow i => flowInstr (addr + BitVec.ofNat 64 n) i
    toString n ++ " " ++ t

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let l ← stdin.getLine
    if l.isEmpty then break
    match l.trimAscii.toString.splitOn " " with
    | [a, b] =>
      let addr := a.toList.foldl (fun acc c => acc * 16 + hexVal c) 0
      stdout.putStrLn (line (BitVec.ofNat 64 addr) (bytesOf b.toList))
    | _ => stdout.putStrLn "bad line"
