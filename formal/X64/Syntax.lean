set_option autoImplicit false

namespace X64

abbrev Reg := Fin 16

abbrev XReg := Fin 16

namespace Reg

def rax : Reg := 0
def rcx : Reg := 1
def rdx : Reg := 2
def rbx : Reg := 3
def rsp : Reg := 4
def rbp : Reg := 5
def rsi : Reg := 6
def rdi : Reg := 7
def r8 : Reg := 8
def r9 : Reg := 9
def r10 : Reg := 10
def r11 : Reg := 11
def r12 : Reg := 12
def r13 : Reg := 13
def r14 : Reg := 14
def r15 : Reg := 15

def ofBits (b : BitVec 4) : Reg := ⟨b.toNat, by have := b.isLt; omega⟩

def name (r : Reg) : String :=
  match r.val with
  | 0 => "rax"
  | 1 => "rcx"
  | 2 => "rdx"
  | 3 => "rbx"
  | 4 => "rsp"
  | 5 => "rbp"
  | 6 => "rsi"
  | 7 => "rdi"
  | n => "r" ++ toString n

def ofName (s : String) : Option Reg :=
  (List.finRange 16).find? (fun r => Reg.name r == s)

end Reg

inductive Width where
  | b
  | w
  | d
  | q
  deriving DecidableEq, Repr, Inhabited

def Width.bytes : Width → Nat
  | .b => 1
  | .w => 2
  | .d => 4
  | .q => 8

def Width.bits : Width → Nat
  | .b => 8
  | .w => 16
  | .d => 32
  | .q => 64

inductive Cond where
  | o
  | no
  | b
  | ae
  | e
  | ne
  | be
  | a
  | s
  | ns
  | p
  | np
  | l
  | ge
  | le
  | g
  deriving DecidableEq, Repr, Inhabited

def Cond.ofBits (c : BitVec 4) : Cond :=
  match c.toNat with
  | 0 => .o
  | 1 => .no
  | 2 => .b
  | 3 => .ae
  | 4 => .e
  | 5 => .ne
  | 6 => .be
  | 7 => .a
  | 8 => .s
  | 9 => .ns
  | 10 => .p
  | 11 => .np
  | 12 => .l
  | 13 => .ge
  | 14 => .le
  | _ => .g

inductive Base where
  | none
  | reg (r : Reg)
  | rip
  deriving DecidableEq, Repr, Inhabited

structure Addr where
  base : Base
  index : Option (Reg × Fin 4)
  disp : BitVec 64
  deriving DecidableEq, Repr, Inhabited

inductive Opd where
  | reg (r : Reg)
  | high (r : Fin 4)
  | mem (a : Addr)
  | imm (v : BitVec 64)
  deriving DecidableEq, Repr, Inhabited

inductive XOpd where
  | reg (r : XReg)
  | mem (a : Addr)
  deriving DecidableEq, Repr, Inhabited

inductive AluOp where
  | add
  | sub
  | and
  | or
  | xor
  | cmp
  | test
  | adc
  | sbb
  deriving DecidableEq, Repr, Inhabited

inductive UnOp where
  | not
  | neg
  | inc
  | dec
  deriving DecidableEq, Repr, Inhabited

inductive AluInstr where
  | mov (wd : Width) (dst src : Opd)
  | movzx (dw sw : Width) (dst : Reg) (src : Opd)
  | movsx (dw sw : Width) (dst : Reg) (src : Opd)
  | lea (wd : Width) (dst : Reg) (a : Addr)
  | bin (op : AluOp) (wd : Width) (dst src : Opd)
  | un (op : UnOp) (wd : Width) (dst : Opd)
  | setcc (c : Cond) (dst : Opd)
  | cmovcc (c : Cond) (wd : Width) (dst : Reg) (src : Opd)
  | xchg (wd : Width) (dst : Opd) (src : Opd)
  deriving DecidableEq, Repr

inductive ShiftOp where
  | shl
  | shr
  | sar
  | rol
  | ror
  deriving DecidableEq, Repr, Inhabited

inductive Count where
  | imm (n : BitVec 8)
  | cl
  deriving DecidableEq, Repr, Inhabited

inductive ScanOp where
  | bsf
  | bsr
  | tzcnt
  | lzcnt
  | popcnt
  deriving DecidableEq, Repr, Inhabited

inductive ShiftInstr where
  | sh (op : ShiftOp) (wd : Width) (dst : Opd) (n : Count)
  | shld (wd : Width) (dst : Opd) (src : Reg) (n : Count)
  | shrd (wd : Width) (dst : Opd) (src : Reg) (n : Count)
  | mulA (signed : Bool) (wd : Width) (src : Opd)
  | imul (wd : Width) (dst : Reg) (a b : Opd)
  | divA (signed : Bool) (wd : Width) (src : Opd)
  | signA (wd : Width)
  | scan (op : ScanOp) (wd : Width) (dst : Reg) (src : Opd)
  | bswap (wd : Width) (r : Reg)
  | andn (wd : Width) (dst a : Reg) (b : Opd)
  | bextr (wd : Width) (dst : Reg) (src : Opd) (ctl : Reg)
  | shx (op : ShiftOp) (wd : Width) (dst : Reg) (src : Opd) (n : Reg)
  | rorx (wd : Width) (dst : Reg) (src : Opd) (n : BitVec 8)
  | mulx (wd : Width) (hi lo : Reg) (src : Opd)
  deriving DecidableEq, Repr

inductive MemInstr where
  | push (src : Opd)
  | pop (dst : Opd)
  | leave
  | xload (aligned : Bool) (dst : XReg) (src : Addr)
  | xstore (aligned : Bool) (dst : Addr) (src : XReg)
  | xmov (dst src : XReg)
  | pxor (dst : XReg) (src : XOpd)
  | toX (wd : Width) (dst : XReg) (src : Opd)
  | ofX (wd : Width) (dst : Opd) (src : XReg)
  | xmovLow (dst src : XReg)
  | fsLoad (dst : Reg) (disp : BitVec 64)
  deriving DecidableEq, Repr

inductive FlowInstr where
  | jmp (rel : BitVec 64)
  | jcc (c : Cond) (rel : BitVec 64)
  | call (rel : BitVec 64)
  | ret
  | ud2
  | int3
  | nop
  | endbr64
  deriving DecidableEq, Repr

inductive Instr where
  | alu (i : AluInstr)
  | shift (i : ShiftInstr)
  | mem (i : MemInstr)
  | flow (i : FlowInstr)
  deriving DecidableEq, Repr

end X64
