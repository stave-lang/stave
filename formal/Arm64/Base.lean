namespace Arm64

abbrev GprIdx := BitVec 5
abbrev VecIdx := BitVec 5
abbrev PredIdx := BitVec 4

inductive ExceptionLevel where
  | el0
  | el1
  | el2
  | el3
  deriving DecidableEq, Repr

namespace ExceptionLevel

def toNat : ExceptionLevel → Nat
  | .el0 => 0
  | .el1 => 1
  | .el2 => 2
  | .el3 => 3

def toBits : ExceptionLevel → BitVec 2
  | .el0 => 0#2
  | .el1 => 1#2
  | .el2 => 2#2
  | .el3 => 3#2

def fromBits (b : BitVec 2) : ExceptionLevel :=
  match b.toNat with
  | 0 => .el0
  | 1 => .el1
  | 2 => .el2
  | _ => .el3

def le (a b : ExceptionLevel) : Bool := a.toNat ≤ b.toNat

def lt (a b : ExceptionLevel) : Bool := a.toNat < b.toNat

end ExceptionLevel

structure Nzcv where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

namespace Nzcv

def zero : Nzcv := { n := false, z := false, c := false, v := false }

def toBitVec4 (f : Nzcv) : BitVec 4 :=
  (if f.n then 8#4 else 0#4) |||
  (if f.z then 4#4 else 0#4) |||
  (if f.c then 2#4 else 0#4) |||
  (if f.v then 1#4 else 0#4)

def fromBitVec4 (b : BitVec 4) : Nzcv :=
  { n := b.getLsbD 3
    z := b.getLsbD 2
    c := b.getLsbD 1
    v := b.getLsbD 0 }

end Nzcv

inductive Cond where
  | eq
  | ne
  | cs
  | cc
  | mi
  | pl
  | vs
  | vc
  | hi
  | ls
  | ge
  | lt
  | gt
  | le
  | al
  | nv
  deriving DecidableEq, Repr

namespace Cond

def toBits : Cond → BitVec 4
  | .eq => 0x0#4
  | .ne => 0x1#4
  | .cs => 0x2#4
  | .cc => 0x3#4
  | .mi => 0x4#4
  | .pl => 0x5#4
  | .vs => 0x6#4
  | .vc => 0x7#4
  | .hi => 0x8#4
  | .ls => 0x9#4
  | .ge => 0xa#4
  | .lt => 0xb#4
  | .gt => 0xc#4
  | .le => 0xd#4
  | .al => 0xe#4
  | .nv => 0xf#4

def fromBits (b : BitVec 4) : Cond :=
  match b.toNat with
  | 0  => .eq
  | 1  => .ne
  | 2  => .cs
  | 3  => .cc
  | 4  => .mi
  | 5  => .pl
  | 6  => .vs
  | 7  => .vc
  | 8  => .hi
  | 9  => .ls
  | 10 => .ge
  | 11 => .lt
  | 12 => .gt
  | 13 => .le
  | 14 => .al
  | _  => .nv

def conditionHolds (cond : Cond) (flags : Nzcv) : Bool :=
  match cond with
  | .eq => flags.z
  | .ne => !flags.z
  | .cs => flags.c
  | .cc => !flags.c
  | .mi => flags.n
  | .pl => !flags.n
  | .vs => flags.v
  | .vc => !flags.v
  | .hi => flags.c && !flags.z
  | .ls => !(flags.c && !flags.z)
  | .ge => flags.n == flags.v
  | .lt => flags.n != flags.v
  | .gt => !flags.z && (flags.n == flags.v)
  | .le => flags.z || (flags.n != flags.v)
  | .al => true
  | .nv => true

end Cond

def addWithCarry64 (x y : BitVec 64) (carryIn : Bool) : BitVec 64 × Nzcv :=
  let cNat : Nat := if carryIn then 1 else 0
  let unsignedSum : Nat := x.toNat + y.toNat + cNat
  let signedSum : Int := x.toInt + y.toInt + (cNat : Int)
  let result : BitVec 64 := BitVec.ofNat 64 unsignedSum
  let n : Bool := result.msb
  let z : Bool := result == 0#64
  let c : Bool := result.toNat != unsignedSum
  let v : Bool := result.toInt != signedSum
  (result, { n := n, z := z, c := c, v := v })

def addWithCarry32 (x y : BitVec 32) (carryIn : Bool) : BitVec 32 × Nzcv :=
  let cNat : Nat := if carryIn then 1 else 0
  let unsignedSum : Nat := x.toNat + y.toNat + cNat
  let signedSum : Int := x.toInt + y.toInt + (cNat : Int)
  let result : BitVec 32 := BitVec.ofNat 32 unsignedSum
  let n : Bool := result.msb
  let z : Bool := result == 0#32
  let c : Bool := result.toNat != unsignedSum
  let v : Bool := result.toInt != signedSum
  (result, { n := n, z := z, c := c, v := v })

structure PState where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  el : ExceptionLevel
  spSel : Bool
  d : Bool
  a : Bool
  i : Bool
  f : Bool
  pan : Bool
  uao : Bool
  dit : Bool
  tco : Bool
  ssbs : Bool
  il : Bool
  ss : Bool
  btype : BitVec 2
  deriving DecidableEq, Repr

namespace PState

def default : PState :=
  { n := false
    z := false
    c := false
    v := false
    el := .el1
    spSel := true
    d := true
    a := true
    i := true
    f := true
    pan := false
    uao := false
    dit := false
    tco := false
    ssbs := false
    il := false
    ss := false
    btype := 0#2 }

end PState

inductive ShiftType where
  | lsl
  | lsr
  | asr
  | ror
  deriving DecidableEq, Repr

namespace ShiftType

def encode : ShiftType → BitVec 2
  | .lsl => 0#2
  | .lsr => 1#2
  | .asr => 2#2
  | .ror => 3#2

def decode (b : BitVec 2) : ShiftType :=
  match b.toNat with
  | 0 => .lsl
  | 1 => .lsr
  | 2 => .asr
  | _ => .ror

def shift64 (st : ShiftType) (x : BitVec 64) (amount : Nat) : BitVec 64 :=
  match st with
  | .lsl => x <<< amount
  | .lsr => BitVec.ushiftRight x amount
  | .asr => BitVec.sshiftRight x amount
  | .ror => BitVec.rotateRight x amount

def shift32 (st : ShiftType) (x : BitVec 32) (amount : Nat) : BitVec 32 :=
  match st with
  | .lsl => x <<< amount
  | .lsr => BitVec.ushiftRight x amount
  | .asr => BitVec.sshiftRight x amount
  | .ror => BitVec.rotateRight x amount

end ShiftType

inductive ExtendType where
  | uxtb
  | uxth
  | uxtw
  | uxtx
  | sxtb
  | sxth
  | sxtw
  | sxtx
  deriving DecidableEq, Repr

namespace ExtendType

def encode : ExtendType → BitVec 3
  | .uxtb => 0#3
  | .uxth => 1#3
  | .uxtw => 2#3
  | .uxtx => 3#3
  | .sxtb => 4#3
  | .sxth => 5#3
  | .sxtw => 6#3
  | .sxtx => 7#3

def decode (b : BitVec 3) : ExtendType :=
  match b.toNat with
  | 0 => .uxtb
  | 1 => .uxth
  | 2 => .uxtw
  | 3 => .uxtx
  | 4 => .sxtb
  | 5 => .sxth
  | 6 => .sxtw
  | _ => .sxtx

def extendReg64 (val : BitVec 64) (et : ExtendType) (shift : Nat) : BitVec 64 :=
  let extended : BitVec 64 :=
    match et with
    | .uxtb => BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 val)
    | .uxth => BitVec.zeroExtend 64 (BitVec.extractLsb' 0 16 val)
    | .uxtw => BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 val)
    | .uxtx => val
    | .sxtb => BitVec.signExtend 64 (BitVec.extractLsb' 0 8 val)
    | .sxth => BitVec.signExtend 64 (BitVec.extractLsb' 0 16 val)
    | .sxtw => BitVec.signExtend 64 (BitVec.extractLsb' 0 32 val)
    | .sxtx => val
  extended <<< shift

def extendReg32 (val : BitVec 32) (et : ExtendType) (shift : Nat) : BitVec 32 :=
  let extended : BitVec 32 :=
    match et with
    | .uxtb => BitVec.zeroExtend 32 (BitVec.extractLsb' 0 8 val)
    | .uxth => BitVec.zeroExtend 32 (BitVec.extractLsb' 0 16 val)
    | .uxtw => val
    | .uxtx => val
    | .sxtb => BitVec.signExtend 32 (BitVec.extractLsb' 0 8 val)
    | .sxth => BitVec.signExtend 32 (BitVec.extractLsb' 0 16 val)
    | .sxtw => val
    | .sxtx => val
  extended <<< shift

end ExtendType

inductive ShareDomain where
  | nsh
  | osh
  | ish
  | sy
  deriving DecidableEq, Repr

inductive BarrierKind where
  | ld
  | st
  | full
  deriving DecidableEq, Repr

inductive MemAttr where
  | normalWB
  | normalWT
  | normalNC
  | deviceNGnRnE
  | deviceNGnRE
  | deviceNGRE
  | deviceGRE
  deriving DecidableEq, Repr

inductive ExceptionClass where
  | ecUnknown
  | ecFpSimd
  | ecBti
  | ecIllegalExec
  | ecSvc64
  | ecHvc64
  | ecSmc64
  | ecSysReg
  | ecSve
  | ecPAuth
  | ecIabtLower
  | ecIabtSame
  | ecPcAlign
  | ecDabtLower
  | ecDabtSame
  | ecSpAlign
  | ecBrk64
  | raw (code : BitVec 6)
  deriving DecidableEq, Repr

namespace ExceptionClass

def toBits : ExceptionClass → BitVec 6
  | .ecUnknown     => 0x00#6
  | .ecFpSimd      => 0x07#6
  | .ecBti         => 0x0d#6
  | .ecIllegalExec => 0x0e#6
  | .ecSvc64       => 0x15#6
  | .ecHvc64       => 0x16#6
  | .ecSmc64       => 0x17#6
  | .ecSysReg      => 0x18#6
  | .ecSve         => 0x19#6
  | .ecPAuth       => 0x1c#6
  | .ecIabtLower   => 0x20#6
  | .ecIabtSame    => 0x21#6
  | .ecPcAlign     => 0x22#6
  | .ecDabtLower   => 0x24#6
  | .ecDabtSame    => 0x25#6
  | .ecSpAlign     => 0x26#6
  | .ecBrk64       => 0x3c#6
  | .raw code      => code

def fromBits (code : BitVec 6) : ExceptionClass :=
  match code.toNat with
  | 0x00 => .ecUnknown
  | 0x07 => .ecFpSimd
  | 0x0d => .ecBti
  | 0x0e => .ecIllegalExec
  | 0x15 => .ecSvc64
  | 0x16 => .ecHvc64
  | 0x17 => .ecSmc64
  | 0x18 => .ecSysReg
  | 0x19 => .ecSve
  | 0x1c => .ecPAuth
  | 0x20 => .ecIabtLower
  | 0x21 => .ecIabtSame
  | 0x22 => .ecPcAlign
  | 0x24 => .ecDabtLower
  | 0x25 => .ecDabtSame
  | 0x26 => .ecSpAlign
  | 0x3c => .ecBrk64
  | _    => .raw code

end ExceptionClass

structure Fault where
  ec : ExceptionClass
  iss : BitVec 25
  far : BitVec 64
  elr : BitVec 64
  deriving DecidableEq, Repr

def mkFault (ec : ExceptionClass) (iss : BitVec 25) (far : BitVec 64) (elr : BitVec 64) : Fault :=
  { ec := ec, iss := iss, far := far, elr := elr }

structure SysRegId where
  op0 : BitVec 2
  op1 : BitVec 3
  crn : BitVec 4
  crm : BitVec 4
  op2 : BitVec 3
  deriving DecidableEq, Repr

namespace SysRegId

def toBits15 (s : SysRegId) : BitVec 15 :=
  let o0 : BitVec 1 := BitVec.extractLsb' 0 1 (s.op0 - 2#2)
  o0 ++ s.op1 ++ s.crn ++ s.crm ++ s.op2

def fromBits15 (b : BitVec 15) : SysRegId :=
  { op0 := 2#2 + BitVec.zeroExtend 2 (BitVec.extractLsb' 14 1 b)
    op1 := BitVec.extractLsb' 11 3 b
    crn := BitVec.extractLsb' 7 4 b
    crm := BitVec.extractLsb' 3 4 b
    op2 := BitVec.extractLsb' 0 3 b }

def toInstrBits (s : SysRegId) : BitVec 15 := s.toBits15

def fromInstrBits (b : BitVec 15) : SysRegId := fromBits15 b

def ofNats (op0 op1 crn crm op2 : Nat) : SysRegId :=
  { op0 := BitVec.ofNat 2 op0
    op1 := BitVec.ofNat 3 op1
    crn := BitVec.ofNat 4 crn
    crm := BitVec.ofNat 4 crm
    op2 := BitVec.ofNat 3 op2 }

def SCTLR_EL1       : SysRegId := ofNats 3 0 1 0 0
def SCTLR_EL2       : SysRegId := ofNats 3 4 1 0 0
def TCR_EL1         : SysRegId := ofNats 3 0 2 0 2
def TCR_EL2         : SysRegId := ofNats 3 4 2 0 2
def TTBR0_EL1       : SysRegId := ofNats 3 0 2 0 0
def TTBR1_EL1       : SysRegId := ofNats 3 0 2 0 1
def TTBR0_EL2       : SysRegId := ofNats 3 4 2 0 0
def TTBR1_EL2       : SysRegId := ofNats 3 4 2 0 1
def VTTBR_EL2       : SysRegId := ofNats 3 4 2 1 0
def VTCR_EL2        : SysRegId := ofNats 3 4 2 1 2
def MAIR_EL1        : SysRegId := ofNats 3 0 10 2 0
def MAIR_EL2        : SysRegId := ofNats 3 4 10 2 0
def VBAR_EL1        : SysRegId := ofNats 3 0 12 0 0
def VBAR_EL2        : SysRegId := ofNats 3 4 12 0 0
def ESR_EL1         : SysRegId := ofNats 3 0 5 2 0
def ESR_EL2         : SysRegId := ofNats 3 4 5 2 0
def FAR_EL1         : SysRegId := ofNats 3 0 6 0 0
def FAR_EL2         : SysRegId := ofNats 3 4 6 0 0
def ELR_EL1         : SysRegId := ofNats 3 0 4 0 1
def ELR_EL2         : SysRegId := ofNats 3 4 4 0 1
def SPSR_EL1        : SysRegId := ofNats 3 0 4 0 0
def SPSR_EL2        : SysRegId := ofNats 3 4 4 0 0
def SP_EL0          : SysRegId := ofNats 3 0 4 1 0
def SP_EL1          : SysRegId := ofNats 3 4 4 1 0
def CurrentEL       : SysRegId := ofNats 3 0 4 2 2
def DAIF            : SysRegId := ofNats 3 3 4 2 1
def NZCV            : SysRegId := ofNats 3 3 4 2 0
def SPSel           : SysRegId := ofNats 3 0 4 2 0
def PAN             : SysRegId := ofNats 3 0 4 2 3
def UAO             : SysRegId := ofNats 3 0 4 2 4
def DIT             : SysRegId := ofNats 3 3 4 2 5
def TCO             : SysRegId := ofNats 3 3 4 2 7
def SSBS            : SysRegId := ofNats 3 3 4 2 6
def TPIDR_EL0       : SysRegId := ofNats 3 3 13 0 2
def TPIDRRO_EL0     : SysRegId := ofNats 3 3 13 0 3
def TPIDR_EL1       : SysRegId := ofNats 3 0 13 0 4
def CPACR_EL1       : SysRegId := ofNats 3 0 1 0 2
def HCR_EL2         : SysRegId := ofNats 3 4 1 1 0
def SCR_EL3         : SysRegId := ofNats 3 6 1 1 0
def CONTEXTIDR_EL1  : SysRegId := ofNats 3 0 13 0 1
def CNTFRQ_EL0      : SysRegId := ofNats 3 3 14 0 0
def CNTPCT_EL0      : SysRegId := ofNats 3 3 14 0 1
def CNTVCT_EL0      : SysRegId := ofNats 3 3 14 0 2
def CNTHCTL_EL2     : SysRegId := ofNats 3 4 14 1 0
def CNTVOFF_EL2     : SysRegId := ofNats 3 4 14 0 3
def CNTKCTL_EL1     : SysRegId := ofNats 3 0 14 1 0
def CNTP_TVAL_EL0   : SysRegId := ofNats 3 3 14 2 0
def CNTP_CTL_EL0    : SysRegId := ofNats 3 3 14 2 1
def CNTP_CVAL_EL0   : SysRegId := ofNats 3 3 14 2 2
def CNTV_TVAL_EL0   : SysRegId := ofNats 3 3 14 3 0
def CNTV_CTL_EL0    : SysRegId := ofNats 3 3 14 3 1
def CNTV_CVAL_EL0   : SysRegId := ofNats 3 3 14 3 2
def ICC_PMR_EL1     : SysRegId := ofNats 3 0 4 6 0
def ICC_IAR1_EL1    : SysRegId := ofNats 3 0 12 12 0
def ICC_EOIR1_EL1   : SysRegId := ofNats 3 0 12 12 1
def ICC_DIR_EL1     : SysRegId := ofNats 3 0 12 11 1
def ICC_RPR_EL1     : SysRegId := ofNats 3 0 12 11 3
def ICC_BPR1_EL1    : SysRegId := ofNats 3 0 12 12 3
def ICC_CTLR_EL1    : SysRegId := ofNats 3 0 12 12 4
def ICC_SRE_EL1     : SysRegId := ofNats 3 0 12 12 5
def ICC_IGRPEN1_EL1 : SysRegId := ofNats 3 0 12 12 7
def ICC_SGI1R_EL1   : SysRegId := ofNats 3 0 12 11 5
def CTR_EL0         : SysRegId := ofNats 3 3 0 0 1
def DCZID_EL0       : SysRegId := ofNats 3 3 0 0 7
def PAR_EL1         : SysRegId := ofNats 3 0 7 4 0
def MIDR_EL1        : SysRegId := ofNats 3 0 0 0 0
def MPIDR_EL1       : SysRegId := ofNats 3 0 0 0 5
def FPCR            : SysRegId := ofNats 3 3 4 4 0
def FPSR            : SysRegId := ofNats 3 3 4 4 1
def ID_AA64PFR0_EL1 : SysRegId := ofNats 3 0 0 4 0
def ID_AA64PFR1_EL1 : SysRegId := ofNats 3 0 0 4 1
def ID_AA64ISAR0_EL1 : SysRegId := ofNats 3 0 0 6 0
def ID_AA64ISAR1_EL1 : SysRegId := ofNats 3 0 0 6 1
def ID_AA64MMFR0_EL1 : SysRegId := ofNats 3 0 0 7 0
def ID_AA64MMFR1_EL1 : SysRegId := ofNats 3 0 0 7 1
def APIAKeyLo_EL1   : SysRegId := ofNats 3 0 2 1 0
def APIAKeyHi_EL1   : SysRegId := ofNats 3 0 2 1 1
def APIBKeyLo_EL1   : SysRegId := ofNats 3 0 2 1 2
def APIBKeyHi_EL1   : SysRegId := ofNats 3 0 2 1 3
def APDAKeyLo_EL1   : SysRegId := ofNats 3 0 2 2 0
def APDAKeyHi_EL1   : SysRegId := ofNats 3 0 2 2 1
def APDBKeyLo_EL1   : SysRegId := ofNats 3 0 2 2 2
def APDBKeyHi_EL1   : SysRegId := ofNats 3 0 2 2 3
def APGAKeyLo_EL1   : SysRegId := ofNats 3 0 2 3 0
def APGAKeyHi_EL1   : SysRegId := ofNats 3 0 2 3 1
def PMCCNTR_EL0     : SysRegId := ofNats 3 3 9 13 0
def PMCR_EL0        : SysRegId := ofNats 3 3 9 12 0

def minEL (s : SysRegId) : ExceptionLevel :=
  if s == NZCV || s == DIT || s == TCO || s == SSBS || s == FPCR || s == FPSR ||
     s == CTR_EL0 || s == DCZID_EL0 || s == TPIDR_EL0 || s == TPIDRRO_EL0 ||
     s == CNTFRQ_EL0 || s == CNTPCT_EL0 || s == CNTVCT_EL0 ||
     s == CNTP_TVAL_EL0 || s == CNTP_CTL_EL0 || s == CNTP_CVAL_EL0 ||
     s == CNTV_TVAL_EL0 || s == CNTV_CTL_EL0 || s == CNTV_CVAL_EL0 then
    .el0
  else if s.op0 == 3#2 && (s.op1 == 4#3 || s.op1 == 5#3) then
    .el2
  else if s.op0 == 3#2 && s.op1 == 6#3 then
    .el3
  else
    .el1

end SysRegId

def highestSetBitAux (x : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => if x.testBit k then some k else highestSetBitAux x k

def highestSetBit {n : Nat} (x : BitVec n) : Option Nat :=
  highestSetBitAux x.toNat n

def onesNat (k : Nat) : Nat := (1 <<< k) - 1

def rotateRightNat (val width r : Nat) : Nat :=
  let mask := onesNat width
  let v := val &&& mask
  let s := r % width
  if s == 0 then v
  else ((v >>> s) ||| (v <<< (width - s))) &&& mask

def replicateNatAux (pat width : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => replicateNatAux pat width k ((acc <<< width) ||| pat)

def replicateTo64 (pat width : Nat) : BitVec 64 :=
  if width == 0 then 0#64
  else
    let count := 64 / width
    BitVec.ofNat 64 (replicateNatAux (pat &&& onesNat width) width count 0)

def decodeBitMasks (m : Nat) (immN : BitVec 1) (imms : BitVec 6) (immr : BitVec 6)
    (immediate : Bool) : Option (BitVec 64 × BitVec 64) :=
  if m == 32 && immN == 1#1 then none
  else
    let combined : BitVec 7 := immN ++ (~~~imms)
    match highestSetBit combined with
    | none => none
    | some len =>
      if len < 1 then none
      else
        let levels := onesNat len
        let s := imms.toNat &&& levels
        let r := immr.toNat &&& levels
        if immediate && (s == levels) then none
        else
          let esize := 1 <<< len
          let diff := (s + esize - r) &&& levels
          let welem := onesNat (s + 1)
          let telem := onesNat (diff + 1)
          let wrot := rotateRightNat welem esize r
          let maskM := BitVec.ofNat 64 (onesNat m)
          let wmask := replicateTo64 wrot esize &&& maskM
          let tmask := replicateTo64 telem esize &&& maskM
          some (wmask, tmask)

structure ExclusiveMonitor where
  valid : Bool
  addr : BitVec 64
  sizeBytes : Nat
  deriving DecidableEq, Repr

namespace ExclusiveMonitor

def clear : ExclusiveMonitor := { valid := false, addr := 0#64, sizeBytes := 0 }

end ExclusiveMonitor

structure MemMap where
  readByte : BitVec 64 → BitVec 8

namespace MemMap

def empty : MemMap := { readByte := fun _ => 0#8 }

def writeByte (m : MemMap) (addr : BitVec 64) (val : BitVec 8) : MemMap :=
  { readByte := fun a => if a == addr then val else m.readByte a }

def readBytes (m : MemMap) (addr : BitVec 64) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => m.readByte addr :: m.readBytes (addr + 1#64) n

def writeBytes (m : MemMap) (addr : BitVec 64) : List (BitVec 8) → MemMap
  | [] => m
  | b :: bs => (m.writeByte addr b).writeBytes (addr + 1#64) bs

def readLe16 (m : MemMap) (addr : BitVec 64) : BitVec 16 :=
  m.readByte (addr + 1#64) ++ m.readByte addr

def readLe32 (m : MemMap) (addr : BitVec 64) : BitVec 32 :=
  m.readByte (addr + 3#64) ++ m.readByte (addr + 2#64) ++
  m.readByte (addr + 1#64) ++ m.readByte addr

def readLe64 (m : MemMap) (addr : BitVec 64) : BitVec 64 :=
  m.readByte (addr + 7#64) ++ m.readByte (addr + 6#64) ++
  m.readByte (addr + 5#64) ++ m.readByte (addr + 4#64) ++
  m.readByte (addr + 3#64) ++ m.readByte (addr + 2#64) ++
  m.readByte (addr + 1#64) ++ m.readByte addr

def writeLe16 (m : MemMap) (addr : BitVec 64) (val : BitVec 16) : MemMap :=
  let m0 := m.writeByte addr (BitVec.extractLsb' 0 8 val)
  m0.writeByte (addr + 1#64) (BitVec.extractLsb' 8 8 val)

def writeLe32 (m : MemMap) (addr : BitVec 64) (val : BitVec 32) : MemMap :=
  let m0 := m.writeByte addr (BitVec.extractLsb' 0 8 val)
  let m1 := m0.writeByte (addr + 1#64) (BitVec.extractLsb' 8 8 val)
  let m2 := m1.writeByte (addr + 2#64) (BitVec.extractLsb' 16 8 val)
  m2.writeByte (addr + 3#64) (BitVec.extractLsb' 24 8 val)

def writeLe64 (m : MemMap) (addr : BitVec 64) (val : BitVec 64) : MemMap :=
  let m0 := m.writeByte addr (BitVec.extractLsb' 0 8 val)
  let m1 := m0.writeByte (addr + 1#64) (BitVec.extractLsb' 8 8 val)
  let m2 := m1.writeByte (addr + 2#64) (BitVec.extractLsb' 16 8 val)
  let m3 := m2.writeByte (addr + 3#64) (BitVec.extractLsb' 24 8 val)
  let m4 := m3.writeByte (addr + 4#64) (BitVec.extractLsb' 32 8 val)
  let m5 := m4.writeByte (addr + 5#64) (BitVec.extractLsb' 40 8 val)
  let m6 := m5.writeByte (addr + 6#64) (BitVec.extractLsb' 48 8 val)
  m6.writeByte (addr + 7#64) (BitVec.extractLsb' 56 8 val)

end MemMap

structure ArchState where
  gprs : Fin 31 → BitVec 64
  spEL0 : BitVec 64
  spEL1 : BitVec 64
  spEL2 : BitVec 64
  spEL3 : BitVec 64
  pc : BitVec 64
  pstate : PState
  vregs : Fin 32 → BitVec 128
  zregs : Fin 32 → BitVec 2048
  sveVlBytes : Nat := 16
  pregs : Fin 16 → BitVec 256
  ffr : BitVec 256
  fpcr : BitVec 32
  fpsr : BitVec 32
  sysregs : SysRegId → BitVec 64
  excl : ExclusiveMonitor
  mem : MemMap
  halted : Bool
  waiting : Bool

namespace ArchState

def init : ArchState :=
  { gprs := fun _ => 0#64
    spEL0 := 0#64
    spEL1 := 0#64
    spEL2 := 0#64
    spEL3 := 0#64
    pc := 0#64
    pstate := PState.default
    vregs := fun _ => 0#128
    zregs := fun _ => 0#2048
    sveVlBytes := 16
    pregs := fun _ => 0#256
    ffr := 0#256
    fpcr := 0#32
    fpsr := 0#32
    sysregs := fun _ => 0#64
    excl := ExclusiveMonitor.clear
    mem := MemMap.empty
    halted := false
    waiting := false }

end ArchState

def readGpr64 (s : ArchState) (idx : GprIdx) : BitVec 64 :=
  if h : idx.toNat < 31 then s.gprs ⟨idx.toNat, h⟩ else 0#64

def readGpr32 (s : ArchState) (idx : GprIdx) : BitVec 32 :=
  BitVec.extractLsb' 0 32 (readGpr64 s idx)

def readSp (s : ArchState) : BitVec 64 :=
  if !s.pstate.spSel then s.spEL0
  else
    match s.pstate.el with
    | .el0 => s.spEL0
    | .el1 => s.spEL1
    | .el2 => s.spEL2
    | .el3 => s.spEL3

def currentSp (s : ArchState) : BitVec 64 := readSp s

def writeSp (s : ArchState) (val : BitVec 64) : ArchState :=
  if !s.pstate.spSel then { s with spEL0 := val }
  else
    match s.pstate.el with
    | .el0 => { s with spEL0 := val }
    | .el1 => { s with spEL1 := val }
    | .el2 => { s with spEL2 := val }
    | .el3 => { s with spEL3 := val }

def setCurrentSp (s : ArchState) (val : BitVec 64) : ArchState := writeSp s val

def readGprOrSp64 (s : ArchState) (idx : GprIdx) : BitVec 64 :=
  if h : idx.toNat < 31 then s.gprs ⟨idx.toNat, h⟩ else readSp s

def readGprOrSp32 (s : ArchState) (idx : GprIdx) : BitVec 32 :=
  BitVec.extractLsb' 0 32 (readGprOrSp64 s idx)

def writeGpr64 (s : ArchState) (idx : GprIdx) (val : BitVec 64) : ArchState :=
  if h : idx.toNat < 31 then
    let target : Fin 31 := ⟨idx.toNat, h⟩
    { s with gprs := fun i => if i == target then val else s.gprs i }
  else s

def writeGpr32 (s : ArchState) (idx : GprIdx) (val : BitVec 32) : ArchState :=
  writeGpr64 s idx (BitVec.zeroExtend 64 val)

def writeGprOrSp64 (s : ArchState) (idx : GprIdx) (val : BitVec 64) : ArchState :=
  if h : idx.toNat < 31 then
    let target : Fin 31 := ⟨idx.toNat, h⟩
    { s with gprs := fun i => if i == target then val else s.gprs i }
  else writeSp s val

def writeGprOrSp32 (s : ArchState) (idx : GprIdx) (val : BitVec 32) : ArchState :=
  writeGprOrSp64 s idx (BitVec.zeroExtend 64 val)

def readVreg (s : ArchState) (idx : VecIdx) : BitVec 128 :=
  s.vregs ⟨idx.toNat, idx.isLt⟩

def writeVreg (s : ArchState) (idx : VecIdx) (val : BitVec 128) : ArchState :=
  let target : Fin 32 := ⟨idx.toNat, idx.isLt⟩
  { s with
    vregs := fun i => if i == target then val else s.vregs i
    zregs := fun i => if i == target then BitVec.zeroExtend 2048 val else s.zregs i }

def getNzcv (s : ArchState) : Nzcv :=
  { n := s.pstate.n, z := s.pstate.z, c := s.pstate.c, v := s.pstate.v }

def setNzcv (s : ArchState) (flags : Nzcv) : ArchState :=
  { s with pstate := { s.pstate with n := flags.n, z := flags.z, c := flags.c, v := flags.v } }

def readSysReg (s : ArchState) (id : SysRegId) : BitVec 64 :=
  s.sysregs id

def writeSysReg (s : ArchState) (id : SysRegId) (val : BitVec 64) : ArchState :=
  { s with sysregs := fun k => if k == id then val else s.sysregs k }

def getPStateBits (p : PState) : BitVec 64 :=
  (if p.n then (1#64 <<< 31) else 0#64) |||
  (if p.z then (1#64 <<< 30) else 0#64) |||
  (if p.c then (1#64 <<< 29) else 0#64) |||
  (if p.v then (1#64 <<< 28) else 0#64) |||
  (if p.tco then (1#64 <<< 25) else 0#64) |||
  (if p.dit then (1#64 <<< 24) else 0#64) |||
  (if p.uao then (1#64 <<< 23) else 0#64) |||
  (if p.pan then (1#64 <<< 22) else 0#64) |||
  (if p.ss then (1#64 <<< 21) else 0#64) |||
  (if p.il then (1#64 <<< 20) else 0#64) |||
  (if p.ssbs then (1#64 <<< 12) else 0#64) |||
  (BitVec.zeroExtend 64 p.btype <<< 10) |||
  (if p.d then (1#64 <<< 9) else 0#64) |||
  (if p.a then (1#64 <<< 8) else 0#64) |||
  (if p.i then (1#64 <<< 7) else 0#64) |||
  (if p.f then (1#64 <<< 6) else 0#64) |||
  (BitVec.zeroExtend 64 p.el.toBits <<< 2) |||
  (if p.spSel then 1#64 else 0#64)

def setPStateBits (bits : BitVec 64) : PState :=
  { n := bits.getLsbD 31
    z := bits.getLsbD 30
    c := bits.getLsbD 29
    v := bits.getLsbD 28
    tco := bits.getLsbD 25
    dit := bits.getLsbD 24
    uao := bits.getLsbD 23
    pan := bits.getLsbD 22
    ss := bits.getLsbD 21
    il := bits.getLsbD 20
    ssbs := bits.getLsbD 12
    btype := BitVec.extractLsb' 10 2 bits
    d := bits.getLsbD 9
    a := bits.getLsbD 8
    i := bits.getLsbD 7
    f := bits.getLsbD 6
    el := ExceptionLevel.fromBits (BitVec.extractLsb' 2 2 bits)
    spSel := bits.getLsbD 0 }

theorem readGpr64_xzr (s : ArchState) :
    readGpr64 s 31#5 = 0#64 := by
  simp [readGpr64]

theorem writeGpr64_xzr_noop (s : ArchState) (val : BitVec 64) :
    writeGpr64 s 31#5 val = s := by
  simp [writeGpr64]

theorem writeGpr32_zero_extends (s : ArchState) (idx : GprIdx) (val : BitVec 32)
    (h : idx.toNat < 31) :
    BitVec.extractLsb' 32 32 (readGpr64 (writeGpr32 s idx val) idx) = 0#32 := by
  simp [writeGpr32, writeGpr64, readGpr64, h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, hi]

theorem readGpr64_write_same (s : ArchState) (idx : GprIdx) (val : BitVec 64)
    (h : idx.toNat < 31) :
    readGpr64 (writeGpr64 s idx val) idx = val := by
  simp [readGpr64, writeGpr64, h]

theorem readGpr64_write_other (s : ArchState) (i j : GprIdx) (val : BitVec 64)
    (hne : i ≠ j) :
    readGpr64 (writeGpr64 s i val) j = readGpr64 s j := by
  by_cases hi : i.toNat < 31
  · by_cases hj : j.toNat < 31
    · have hnat : j.toNat ≠ i.toNat := fun heq => hne (BitVec.eq_of_toNat_eq heq.symm)
      simp [readGpr64, writeGpr64, hi, hj, Fin.ext_iff, hnat]
    · simp [readGpr64, hj]
  · simp [writeGpr64, hi]

theorem writeGprOrSp64_sp_preserves_gpr (s : ArchState) (val : BitVec 64) (idx : GprIdx) :
    readGpr64 (writeGprOrSp64 s 31#5 val) idx = readGpr64 s idx := by
  by_cases hsp : s.pstate.spSel
  · cases hel : s.pstate.el <;> simp [writeGprOrSp64, writeSp, readGpr64, hsp, hel]
  · simp [writeGprOrSp64, writeSp, readGpr64, hsp]

theorem conditionHolds_al (flags : Nzcv) :
    Cond.conditionHolds .al flags = true := rfl

theorem conditionHolds_nv (flags : Nzcv) :
    Cond.conditionHolds .nv flags = true := rfl

theorem conditionHolds_inv_pair (c : Cond) (flags : Nzcv)
    (h1 : c ≠ .al) (h2 : c ≠ .nv) :
    Cond.conditionHolds (Cond.fromBits (c.toBits ^^^ 1#4)) flags =
      !(Cond.conditionHolds c flags) := by
  cases c with
  | al => exact absurd rfl h1
  | nv => exact absurd rfl h2
  | eq => simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
  | ne => simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
  | cs => simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
  | cc => simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
  | mi => simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
  | pl => simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
  | vs => simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
  | vc => simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
  | hi => simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
  | ls => simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
  | ge =>
    simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
    cases flags.n <;> cases flags.v <;> rfl
  | lt =>
    simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
    cases flags.n <;> cases flags.v <;> rfl
  | gt =>
    simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
    cases flags.n <;> cases flags.z <;> cases flags.v <;> rfl
  | le =>
    simp [Cond.toBits, Cond.fromBits, Cond.conditionHolds]
    cases flags.n <;> cases flags.z <;> cases flags.v <;> rfl

theorem addWithCarry64_sub_eq_carry_one (x y : BitVec 64) :
    (addWithCarry64 x (~~~y) true).1 = x - y := by
  simp [addWithCarry64]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  simp [BitVec.toNat_ofNat, BitVec.toNat_sub]
  omega

theorem addWithCarry64_zero_add (x : BitVec 64) :
    (addWithCarry64 x 0#64 false).1 = x := by
  simp [addWithCarry64]

theorem highestSetBitAux_lt (x : Nat) : ∀ (n k : Nat),
    highestSetBitAux x n = some k → k < n
  | 0, k, h => by simp [highestSetBitAux] at h
  | n + 1, k, h => by
    simp only [highestSetBitAux] at h
    split at h
    · injection h with hk
      omega
    · exact Nat.lt_trans (highestSetBitAux_lt x n k h) (Nat.lt_succ_self n)

theorem highestSetBit_lt {n : Nat} (x : BitVec n) (k : Nat)
    (h : highestSetBit x = some k) : k < n :=
  highestSetBitAux_lt x.toNat n k h

theorem decodeBitMasks_rejects_all_ones (immr : BitVec 6) :
    decodeBitMasks 64 1#1 0x3f#6 immr true = none := by
  rfl

theorem decodeBitMasks_rejects_32bit_N1 (imms immr : BitVec 6) (imm : Bool) :
    decodeBitMasks 32 1#1 imms immr imm = none := by
  simp [decodeBitMasks]

theorem sysRegId_roundtrip (s : SysRegId) (h : s.op0 = 2#2 ∨ s.op0 = 3#2) :
    SysRegId.fromBits15 s.toBits15 = s := by
  have helper : ∀ (o0 : BitVec 1) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3),
      let b := o0 ++ op1 ++ crn ++ crm ++ op2
      BitVec.extractLsb' 14 1 b = o0 ∧
      BitVec.extractLsb' 11 3 b = op1 ∧
      BitVec.extractLsb' 7 4 b = crn ∧
      BitVec.extractLsb' 3 4 b = crm ∧
      BitVec.extractLsb' 0 3 b = op2 := by
    intro o0 op1 crn crm op2
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h0 : i = 0 := by omega
      subst h0
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show decide (0 < 1) = true from rfl, Bool.true_and]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show decide (i < 3) = true from by simp; omega, Bool.true_and]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [show 11 + i - 3 - 4 - 4 = i by omega]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show decide (i < 4) = true from by simp; omega, Bool.true_and]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [show 7 + i - 3 - 4 = i by omega]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show decide (i < 4) = true from by simp; omega, Bool.true_and]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [show 3 + i - 3 = i by omega]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show decide (i < 3) = true from by simp; omega, Bool.true_and]
      rw [ite_eq_left (by omega)]
      simp only [Nat.zero_add]
  cases s with
  | mk op0 op1 crn crm op2 =>
    dsimp only at h
    rcases h with rfl | rfl
    · obtain ⟨h0, h1, h2, h3, h4⟩ := helper 0#1 op1 crn crm op2
      simp only [SysRegId.toBits15, SysRegId.fromBits15, SysRegId.mk.injEq]
      have ho : BitVec.extractLsb' 0 1 (2#2 - 2#2) = 0#1 := rfl
      rw [ho]
      exact ⟨by rw [h0]; rfl, h1, h2, h3, h4⟩
    · obtain ⟨h0, h1, h2, h3, h4⟩ := helper 1#1 op1 crn crm op2
      simp only [SysRegId.toBits15, SysRegId.fromBits15, SysRegId.mk.injEq]
      have ho : BitVec.extractLsb' 0 1 (3#2 - 2#2) = 1#1 := rfl
      rw [ho]
      exact ⟨by rw [h0]; rfl, h1, h2, h3, h4⟩

theorem mem_readByte_writeByte_same (m : MemMap) (a : BitVec 64) (v : BitVec 8) :
    (m.writeByte a v).readByte a = v := by
  simp [MemMap.writeByte]

theorem mem_readByte_writeByte_other (m : MemMap) (a b : BitVec 64) (v : BitVec 8)
    (h : b ≠ a) :
    (m.writeByte a v).readByte b = m.readByte b := by
  simp [MemMap.writeByte, h]

theorem mem_readLe64_writeLe64 (m : MemMap) (addr : BitVec 64) (val : BitVec 64) :
    (m.writeLe64 addr val).readLe64 addr = val := by
  have hne : ∀ (j k : Nat), j < 8 → k < 8 → j ≠ k →
      (addr + BitVec.ofNat 64 j == addr + BitVec.ofNat 64 k) = false := by
    intro j k hj hk hjk
    rw [beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    omega
  have hne0 : ∀ (k : Nat), 0 < k → k < 8 →
      (addr == addr + BitVec.ofNat 64 k) = false := by
    intro k hk hlt
    rw [beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    omega
  simp only [MemMap.readLe64, MemMap.writeLe64, MemMap.writeByte]
  have h1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
  have h2 : (2#64 : BitVec 64) = BitVec.ofNat 64 2 := rfl
  have h3 : (3#64 : BitVec 64) = BitVec.ofNat 64 3 := rfl
  have h4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
  have h5 : (5#64 : BitVec 64) = BitVec.ofNat 64 5 := rfl
  have h6 : (6#64 : BitVec 64) = BitVec.ofNat 64 6 := rfl
  have h7 : (7#64 : BitVec 64) = BitVec.ofNat 64 7 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7]
  simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
    hne0 1 (by omega) (by omega),
    hne0 2 (by omega) (by omega),
    hne0 3 (by omega) (by omega),
    hne0 4 (by omega) (by omega),
    hne0 5 (by omega) (by omega),
    hne0 6 (by omega) (by omega),
    hne0 7 (by omega) (by omega),
    hne 1 2 (by omega) (by omega) (by omega),
    hne 1 3 (by omega) (by omega) (by omega),
    hne 1 4 (by omega) (by omega) (by omega),
    hne 1 5 (by omega) (by omega) (by omega),
    hne 1 6 (by omega) (by omega) (by omega),
    hne 1 7 (by omega) (by omega) (by omega),
    hne 2 3 (by omega) (by omega) (by omega),
    hne 2 4 (by omega) (by omega) (by omega),
    hne 2 5 (by omega) (by omega) (by omega),
    hne 2 6 (by omega) (by omega) (by omega),
    hne 2 7 (by omega) (by omega) (by omega),
    hne 3 4 (by omega) (by omega) (by omega),
    hne 3 5 (by omega) (by omega) (by omega),
    hne 3 6 (by omega) (by omega) (by omega),
    hne 3 7 (by omega) (by omega) (by omega),
    hne 4 5 (by omega) (by omega) (by omega),
    hne 4 6 (by omega) (by omega) (by omega),
    hne 4 7 (by omega) (by omega) (by omega),
    hne 5 6 (by omega) (by omega) (by omega),
    hne 5 7 (by omega) (by omega) (by omega),
    hne 6 7 (by omega) (by omega) (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · rw [ite_eq_left h8, show decide (i < 8) = true from by simp; omega, Bool.true_and]
    simp only [Nat.zero_add]
  · rw [ite_eq_right h8]
    by_cases h16 : i < 16
    · rw [ite_eq_left (by omega), show decide (i - 8 < 8) = true from by simp; omega, Bool.true_and]
      congr 1; omega
    · rw [ite_eq_right (by omega)]
      by_cases h24 : i < 24
      · rw [ite_eq_left (by omega), show decide (i - 8 - 8 < 8) = true from by simp; omega, Bool.true_and]
        congr 1; omega
      · rw [ite_eq_right (by omega)]
        by_cases h32 : i < 32
        · rw [ite_eq_left (by omega), show decide (i - 8 - 8 - 8 < 8) = true from by simp; omega, Bool.true_and]
          congr 1; omega
        · rw [ite_eq_right (by omega)]
          by_cases h40 : i < 40
          · rw [ite_eq_left (by omega), show decide (i - 8 - 8 - 8 - 8 < 8) = true from by simp; omega, Bool.true_and]
            congr 1; omega
          · rw [ite_eq_right (by omega)]
            by_cases h48 : i < 48
            · rw [ite_eq_left (by omega), show decide (i - 8 - 8 - 8 - 8 - 8 < 8) = true from by simp; omega, Bool.true_and]
              congr 1; omega
            · rw [ite_eq_right (by omega)]
              by_cases h56 : i < 56
              · rw [ite_eq_left (by omega), show decide (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) = true from by simp; omega, Bool.true_and]
                congr 1; omega
              · rw [ite_eq_right (by omega), show decide (i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8) = true from by simp; omega, Bool.true_and]
                congr 1; omega

theorem nzcv_roundtrip (f : Nzcv) :
    Nzcv.fromBitVec4 f.toBitVec4 = f := by
  cases f with
  | mk n z c v =>
    cases n <;> cases z <;> cases c <;> cases v <;> rfl

theorem cond_roundtrip (c : Cond) :
    Cond.fromBits c.toBits = c := by
  cases c <;> rfl

theorem shiftType_roundtrip (st : ShiftType) :
    ShiftType.decode st.encode = st := by
  cases st <;> rfl

theorem extendType_roundtrip (et : ExtendType) :
    ExtendType.decode et.encode = et := by
  cases et <;> rfl

theorem exceptionLevel_roundtrip (el : ExceptionLevel) :
    ExceptionLevel.fromBits el.toBits = el := by
  cases el <;> rfl

theorem exceptionClass_toBits_fromBits (b : BitVec 6) :
    (ExceptionClass.fromBits b).toBits = b := by
  unfold ExceptionClass.fromBits
  split <;> first | rfl | (apply BitVec.eq_of_toNat_eq; simpa [ExceptionClass.toBits] using (Eq.symm ‹_›))

end Arm64
