import A64.Syntax

namespace A64

structure Nzcv where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr, Inhabited

namespace Nzcv

def zero : Nzcv := { n := false, z := false, c := false, v := false }

def ofBitVec (b : BitVec 4) : Nzcv :=
  { n := b.getLsbD 3
    z := b.getLsbD 2
    c := b.getLsbD 1
    v := b.getLsbD 0 }

def toBitVec (f : Nzcv) : BitVec 4 :=
  (if f.n then 8#4 else 0#4) |||
  (if f.z then 4#4 else 0#4) |||
  (if f.c then 2#4 else 0#4) |||
  (if f.v then 1#4 else 0#4)

def condHolds (c : Cond) (f : Nzcv) : Bool :=
  match c with
  | .eq => f.z
  | .ne => !f.z
  | .hs => f.c
  | .lo => !f.c
  | .mi => f.n
  | .pl => !f.n
  | .vs => f.v
  | .vc => !f.v
  | .hi => f.c && !f.z
  | .ls => !f.c || f.z
  | .ge => f.n == f.v
  | .lt => f.n != f.v
  | .gt => !f.z && (f.n == f.v)
  | .le => f.z || (f.n != f.v)
  | .al => true
  | .nv => true

end Nzcv

structure Unsaid where
  word : BitVec 32 → (Fin 31 → BitVec 64) → (Fin 32 → BitVec 128) → Nzcv → BitVec 128 := fun _ _ _ _ => 0#128
  fails : BitVec 64 → BitVec 64 → (Fin 31 → BitVec 64) → (Fin 32 → BitVec 128) → Nzcv → (BitVec 64 → Option (BitVec 8)) → (SysReg → BitVec 64) → Bool :=
    fun _ _ _ _ _ _ _ => false

structure State where
  gprs : Fin 31 → BitVec 64
  sp : BitVec 64
  pc : BitVec 64
  nzcv : Nzcv
  mem : BitVec 64 → Option (BitVec 8)
  sysregs : SysReg → BitVec 64
  vregs : Fin 32 → BitVec 128 := fun _ => 0#128
  unsaid : Unsaid := {}

namespace State

def empty : State :=
  { gprs := fun _ => 0#64
    sp := 0#64
    pc := 0#64
    nzcv := Nzcv.zero
    mem := fun _ => none
    sysregs := fun _ => 0#64 }

def maskWidth (wd : Width) (v : BitVec 64) : BitVec 64 :=
  match wd with
  | .w => (v.setWidth 32).setWidth 64
  | .x => v

def readGpr (s : State) (r : Reg) (wd : Width) : BitVec 64 :=
  if h : r.toNat < 31 then
    maskWidth wd (s.gprs ⟨r.toNat, h⟩)
  else
    0#64

def writeGpr (s : State) (r : Reg) (wd : Width) (v : BitVec 64) : State :=
  if r.toNat < 31 then
    let nv := maskWidth wd v
    { s with gprs := fun i => if i.val = r.toNat then nv else s.gprs i }
  else
    s

def readGprSp (s : State) (r : Reg) (wd : Width) : BitVec 64 :=
  if h : r.toNat < 31 then
    maskWidth wd (s.gprs ⟨r.toNat, h⟩)
  else
    maskWidth wd s.sp

def writeGprSp (s : State) (r : Reg) (wd : Width) (v : BitVec 64) : State :=
  let nv := maskWidth wd v
  if r.toNat < 31 then
    { s with gprs := fun i => if i.val = r.toNat then nv else s.gprs i }
  else
    { s with sp := nv }

def setPc (s : State) (npc : BitVec 64) : State :=
  { s with pc := npc }

def setNzcv (s : State) (f : Nzcv) : State :=
  { s with nzcv := f }

def readU8 (s : State) (addr : BitVec 64) : Option (BitVec 8) :=
  s.mem addr

def readU16 (s : State) (addr : BitVec 64) : Option (BitVec 16) := do
  let b0 ← s.mem addr
  let b1 ← s.mem (addr + 1#64)
  pure ((b1.setWidth 16 <<< 8) ||| b0.setWidth 16)

def readU32 (s : State) (addr : BitVec 64) : Option (BitVec 32) := do
  let b0 ← s.mem addr
  let b1 ← s.mem (addr + 1#64)
  let b2 ← s.mem (addr + 2#64)
  let b3 ← s.mem (addr + 3#64)
  pure ((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) |||
        (b1.setWidth 32 <<< 8)  ||| b0.setWidth 32)

def readU64 (s : State) (addr : BitVec 64) : Option (BitVec 64) := do
  let lo ← s.readU32 addr
  let hi ← s.readU32 (addr + 4#64)
  pure ((hi.setWidth 64 <<< 32) ||| lo.setWidth 64)

def writeByte (s : State) (addr : BitVec 64) (b : BitVec 8) : State :=
  { s with mem := fun a => if a = addr then some b else s.mem a }

def writeU8 (s : State) (addr : BitVec 64) (v : BitVec 8) : State :=
  s.writeByte addr v

def writeU16 (s : State) (addr : BitVec 64) (v : BitVec 16) : State :=
  let s := s.writeByte addr (v.setWidth 8)
  s.writeByte (addr + 1#64) ((v >>> 8).setWidth 8)

def writeU32 (s : State) (addr : BitVec 64) (v : BitVec 32) : State :=
  let s := s.writeByte addr (v.setWidth 8)
  let s := s.writeByte (addr + 1#64) ((v >>> 8).setWidth 8)
  let s := s.writeByte (addr + 2#64) ((v >>> 16).setWidth 8)
  s.writeByte (addr + 3#64) ((v >>> 24).setWidth 8)

def writeU64 (s : State) (addr : BitVec 64) (v : BitVec 64) : State :=
  let s := s.writeU32 addr (v.setWidth 32)
  s.writeU32 (addr + 4#64) ((v >>> 32).setWidth 32)

def readSysReg (s : State) (sr : SysReg) : BitVec 64 :=
  match sr with
  | .nzcv => (s.nzcv.toBitVec.setWidth 64) <<< 28
  | _     => s.sysregs sr

def writeSysReg (s : State) (sr : SysReg) (v : BitVec 64) : State :=
  match sr with
  | .nzcv => s.setNzcv (Nzcv.ofBitVec ((v >>> 28).setWidth 4))
  | _     => { s with sysregs := fun r => if r == sr then v else s.sysregs r }

end State

inductive FaultKind where
  | pcAlign
  | spAlign
  | memAlign (addr : BitVec 64)
  | memUnmapped (addr : BitVec 64)
  | illegalInsn (word : BitVec 32)
  | udf (imm : BitVec 16)
  deriving DecidableEq, Repr

inductive TrapInfo where
  | svc (imm : BitVec 16)
  | hvc (imm : BitVec 16)
  | smc (imm : BitVec 16)
  | brk (imm : BitVec 16)
  deriving DecidableEq, Repr

inductive AtomicOp where
  | load
  | store
  | ldaxr
  | stlxr
  | ldadd
  | ldclr
  | ldeor
  | ldset
  | swp
  | cas
  deriving DecidableEq, Repr

inductive OutsideQ where
  | barrier (kind : BarrierKind)
  | clrex (imm : BitVec 4)
  | atomic (op : AtomicOp) (width : MemWidth) (order : MemOrder)
      (addr : BitVec 64) (val : BitVec 64) (cmp : BitVec 64)
      (rt : Reg) (rs : Reg) (rn : Reg)
  | sysRead (reg : SysReg) (rt : Reg)
  | sysWrite (reg : SysReg) (rt : Reg) (val : BitVec 64)
  | pstateWrite (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3)
  | cacheOp (kind : CacheOpKind) (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (val : BitVec 64)
  | tlbOp (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (val : BitVec 64)
  | prefetch (op : BitVec 5) (addr : BitVec 64)
  | hint (kind : HintKind)
  | pac (kind : PacKind)
  | eret
  deriving DecidableEq, Repr

inductive OutsideA where
  | ok
  | val (v : BitVec 64)
  | pair (v : BitVec 64) (status : BitVec 32)
  | fault (kind : FaultKind)
  deriving DecidableEq, Repr

inductive StepOut where
  | next (state : State)
  | ask (query : OutsideQ) (state : State)
  | trap (info : TrapInfo) (state : State)
  | fault (kind : FaultKind) (state : State)
  | unmodeled (word : BitVec 32) (state : State)

namespace StepOut

def isNext : StepOut → Bool
  | .next _ => true
  | _       => false

def isAsk : StepOut → Bool
  | .ask _ _ => true
  | _        => false

def isFault : StepOut → Bool
  | .fault _ _ => true
  | _          => false

def isTrap : StepOut → Bool
  | .trap _ _ => true
  | _         => false

def isUnmodeled : StepOut → Bool
  | .unmodeled _ _ => true
  | _              => false

end StepOut

end A64
