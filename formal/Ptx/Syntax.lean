namespace Ptx

inductive Cls where
  | pred | b16 | b32 | b64 | f32 | f64
  deriving DecidableEq, Repr, Inhabited

namespace Cls

def bits : Cls → Nat
  | .pred => 1
  | .b16 => 16
  | .b32 | .f32 => 32
  | .b64 | .f64 => 64

end Cls

structure Reg where
  cls : Cls
  id : Nat
  deriving DecidableEq, Repr, Inhabited

inductive Ty where
  | pred
  | b8 | b16 | b32 | b64
  | u8 | u16 | u32 | u64
  | s8 | s16 | s32 | s64
  | f32 | f64
  deriving DecidableEq, Repr, Inhabited

namespace Ty

def bits : Ty → Nat
  | .pred => 1
  | .b8 | .u8 | .s8 => 8
  | .b16 | .u16 | .s16 => 16
  | .b32 | .u32 | .s32 | .f32 => 32
  | .b64 | .u64 | .s64 | .f64 => 64

def bytes (t : Ty) : Nat := (t.bits + 7) / 8

def signed : Ty → Bool
  | .s8 | .s16 | .s32 | .s64 => true
  | _ => false

def float : Ty → Bool
  | .f32 | .f64 => true
  | _ => false

end Ty

inductive Space where
  | glob | shared | loc | param | const
  deriving DecidableEq, Repr, Inhabited

inductive SReg where
  | tidX | tidY | tidZ
  | ntidX | ntidY | ntidZ
  | ctaidX | ctaidY | ctaidZ
  | nctaidX | nctaidY | nctaidZ
  | laneid | smid
  | globaltimer | clock64
  deriving DecidableEq, Repr, Inhabited

namespace SReg

def cls : SReg → Cls
  | .globaltimer | .clock64 => .b64
  | _ => .b32

def volatile : SReg → Bool
  | .globaltimer | .clock64 | .smid => true
  | _ => false

end SReg

inductive Imm where
  | dec (v : Int)
  | hex (digits : Nat) (v : Nat)
  | f32 (b : BitVec 32)
  | f64 (b : BitVec 64)
  deriving DecidableEq, Repr, Inhabited

inductive Opnd where
  | reg (r : Reg)
  | imm (i : Imm)
  | sreg (s : SReg)
  | sym (name : String)
  deriving DecidableEq, Repr, Inhabited

inductive Base where
  | reg (r : Reg)
  | sym (name : String)
  deriving DecidableEq, Repr, Inhabited

structure Addr where
  base : Base
  off : Nat := 0
  deriving DecidableEq, Repr, Inhabited

inductive Scope where
  | gpu | sys
  deriving DecidableEq, Repr, Inhabited

inductive Sem where
  | relaxed | acquire | release | acqRel | sc
  deriving DecidableEq, Repr, Inhabited

structure Order where
  sem : Sem
  scope : Scope
  deriving DecidableEq, Repr, Inhabited

inductive Un where
  | neg | abs | not | popc | clz | brev | sqrtRn
  deriving DecidableEq, Repr, Inhabited

inductive Bin where
  | add | sub | mulLo | mulHi | mulWide | div | rem | min | max
  | and | or | xor | shl | shr
  | addRn | subRn | mulRn | divRn
  deriving DecidableEq, Repr, Inhabited

inductive Tern where
  | madLo | fmaRn | shfL | shfR | prmt
  deriving DecidableEq, Repr, Inhabited

inductive Cmp where
  | eq | ne | lt | le | gt | ge | neu | nan
  deriving DecidableEq, Repr, Inhabited

inductive Rnd where
  | rn | rni | rzi | rmi | rpi
  deriving DecidableEq, Repr, Inhabited

inductive AtomOp where
  | add | and | or | min | max | exch | cas
  deriving DecidableEq, Repr, Inhabited

inductive Callee where
  | direct (name : String)
  | indirect (r : Reg) (proto : String)
  deriving DecidableEq, Repr, Inhabited

inductive Instr where
  | mov (t : Ty) (d : Reg) (a : Opnd)
  | pack (d lo hi : Reg)
  | unpack (lo hi a : Reg)
  | un (op : Un) (t : Ty) (d : Reg) (a : Opnd)
  | bin (op : Bin) (t : Ty) (d : Reg) (a b : Opnd)
  | tern (op : Tern) (t : Ty) (d : Reg) (a b c : Opnd)
  | cvt (rnd : Option Rnd) (dt st : Ty) (d : Reg) (a : Opnd)
  | setp (c : Cmp) (t : Ty) (p : Reg) (a b : Opnd)
  | selp (t : Ty) (d : Reg) (a b : Opnd) (p : Reg)
  | ld (ord : Option Order) (sp : Space) (t : Ty) (ds : List Reg) (a : Addr)
  | st (ord : Option Order) (sp : Space) (t : Ty) (a : Addr) (vs : List Opnd)
  | cvta (sp : Space) (d : Reg) (a : Opnd)
  | cvtaTo (sp : Space) (d : Reg) (a : Opnd)
  | isspacep (sp : Space) (p a : Reg)
  | bra (label : String)
  | exit
  | ret
  | call (ret : Option String) (callee : Callee) (args : List String)
  | barSync (id : Opnd) (count : Option Opnd)
  | barWarpSync (mask : Opnd)
  | fence (ord : Order)
  | atom (ord : Option Order) (sp : Space) (op : AtomOp) (t : Ty) (d : Reg) (a : Addr)
      (b : Opnd) (c : Option Opnd)
  | shflIdx (d a : Reg) (lane clamp mask : Opnd)
  | voteBallot (d p : Reg) (mask : Opnd)
  | matchAny (d a : Reg) (mask : Opnd)
  | activemask (d : Reg)
  | nanosleep (a : Opnd)
  | stacksave (d : Reg)
  | other (text : String)
  deriving DecidableEq, Repr, Inhabited

structure Guard where
  neg : Bool
  p : Reg
  deriving DecidableEq, Repr, Inhabited

structure ParamDecl where
  align : Option Nat := none
  ty : Ty
  name : String
  len : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

namespace ParamDecl

def bytes (p : ParamDecl) : Nat := p.ty.bytes * p.len.getD 1

end ParamDecl

inductive Init where
  | word (v : Nat)
  | generic (name : String) (add : Nat)
  deriving DecidableEq, Repr, Inhabited

structure VarDecl where
  space : Space
  align : Option Nat := none
  ty : Ty
  name : String
  len : Option Nat := none
  init : List Init := []
  deriving DecidableEq, Repr, Inhabited

namespace VarDecl

def bytes (v : VarDecl) : Nat := v.ty.bytes * v.len.getD 1

end VarDecl

inductive Stmt where
  | label (name : String)
  | instr (guard : Option Guard) (i : Instr)
  | openScope
  | closeScope
  | param (p : ParamDecl)
  | proto (label : String) (rets params : List ParamDecl)
  deriving DecidableEq, Repr, Inhabited

inductive Kind where
  | entry | func
  deriving DecidableEq, Repr, Inhabited

structure Head where
  kind : Kind
  visible : Bool
  name : String
  rets : List ParamDecl
  params : List ParamDecl
  deriving DecidableEq, Repr, Inhabited

structure Func where
  head : Head
  regs : List (Cls × Nat)
  vars : List VarDecl
  body : Array Stmt
  deriving DecidableEq, Repr, Inhabited

inductive Item where
  | var (v : VarDecl)
  | declare (h : Head)
  | define (f : Func)
  deriving DecidableEq, Repr, Inhabited

structure Module where
  major : Nat
  minor : Nat
  target : String
  addressSize : Nat
  items : List Item
  deriving DecidableEq, Repr, Inhabited

namespace Func

def fetch (f : Func) (pc : Nat) : Option Stmt := f.body[pc]?

def target (f : Func) (name : String) : Option Nat :=
  f.body.findIdx? fun s => s == .label name

def declares (f : Func) (r : Reg) : Bool :=
  f.regs.any fun (c, n) => c == r.cls && decide (r.id < n)

end Func

namespace Module

def funcs (m : Module) : List Func :=
  m.items.filterMap fun i => match i with
    | .define f => some f
    | _ => none

def func? (m : Module) (name : String) : Option Func :=
  m.funcs.find? fun f => f.head.name == name

def vars (m : Module) : List VarDecl :=
  m.items.filterMap fun i => match i with
    | .var v => some v
    | _ => none

def entry? (m : Module) : Option Func :=
  m.funcs.find? fun f => f.head.kind == .entry

end Module

end Ptx
