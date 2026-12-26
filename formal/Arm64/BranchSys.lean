import Arm64.Base

namespace Arm64

inductive BtiKind where
  | none
  | c
  | j
  | jc
  deriving DecidableEq, Repr

namespace BtiKind

def toBits : BtiKind → BitVec 2
  | .none => 0#2
  | .c => 1#2
  | .j => 2#2
  | .jc => 3#2

def fromBits (b : BitVec 2) : BtiKind :=
  match b.toNat with
  | 0 => .none
  | 1 => .c
  | 2 => .j
  | _ => .jc

end BtiKind

inductive PStateField where
  | daifSet
  | daifClr
  | spSel
  | pan
  | uao
  | dit
  | ssbs
  | tco
  deriving DecidableEq, Repr

namespace PStateField

def minEL : PStateField → ExceptionLevel
  | .daifSet => .el1
  | .daifClr => .el1
  | .spSel => .el1
  | .pan => .el1
  | .uao => .el1
  | .dit => .el0
  | .ssbs => .el0
  | .tco => .el0

def toOp1Op2 : PStateField → BitVec 3 × BitVec 3
  | .daifSet => (3#3, 6#3)
  | .daifClr => (3#3, 7#3)
  | .spSel => (0#3, 5#3)
  | .pan => (0#3, 4#3)
  | .uao => (0#3, 3#3)
  | .dit => (3#3, 2#3)
  | .ssbs => (3#3, 1#3)
  | .tco => (3#3, 4#3)

def fromOp1Op2 (op1 op2 : BitVec 3) : Option PStateField :=
  match op1.toNat, op2.toNat with
  | 3, 6 => some .daifSet
  | 3, 7 => some .daifClr
  | 0, 5 => some .spSel
  | 0, 4 => some .pan
  | 0, 3 => some .uao
  | 3, 2 => some .dit
  | 3, 1 => some .ssbs
  | 3, 4 => some .tco
  | _, _ => none

end PStateField

inductive PacKey where
  | ia
  | ib
  | da
  | db
  deriving DecidableEq, Repr

inductive SysOp where
  | tlbi (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (rt : GprIdx)
  | dc (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (rt : GprIdx)
  | ic (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (rt : GprIdx)
  | at (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (rt : GprIdx)
  deriving DecidableEq, Repr

inductive SysEvent where
  | barrier (isDsb : Bool) (domain : ShareDomain) (kind : BarrierKind)
  | instSyncBarrier
  | specBarrier
  | csdbBarrier
  | ssbbBarrier
  | pssbbBarrier
  | clearBranchHistory
  | tlbiOp (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (val : BitVec 64)
  | dcOp (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (addr : BitVec 64)
  | icOp (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (addr : BitVec 64)
  | atOp (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (va : BitVec 64)
  | hintYield
  | hintWfe
  | hintWfi
  | hintSev
  | hintSevl
  deriving DecidableEq, Repr

inductive BranchSysInst where
  | b (imm26 : BitVec 26)
  | bl (imm26 : BitVec 26)
  | cbz (is64 : Bool) (imm19 : BitVec 19) (rt : GprIdx)
  | cbnz (is64 : Bool) (imm19 : BitVec 19) (rt : GprIdx)
  | tbz (bit : BitVec 6) (imm14 : BitVec 14) (rt : GprIdx)
  | tbnz (bit : BitVec 6) (imm14 : BitVec 14) (rt : GprIdx)
  | bCond (cond : Cond) (imm19 : BitVec 19)
  | br (rn : GprIdx)
  | blr (rn : GprIdx)
  | ret (rn : GprIdx)
  | braa (rn : GprIdx) (rm : GprIdx)
  | brab (rn : GprIdx) (rm : GprIdx)
  | blraa (rn : GprIdx) (rm : GprIdx)
  | blrab (rn : GprIdx) (rm : GprIdx)
  | retaa
  | retab
  | svc (imm16 : BitVec 16)
  | hvc (imm16 : BitVec 16)
  | smc (imm16 : BitVec 16)
  | brk (imm16 : BitVec 16)
  | hlt (imm16 : BitVec 16)
  | eret
  | eretaa
  | eretab
  | pacia (rd : GprIdx) (rn : GprIdx)
  | pacib (rd : GprIdx) (rn : GprIdx)
  | pacda (rd : GprIdx) (rn : GprIdx)
  | pacdb (rd : GprIdx) (rn : GprIdx)
  | paciza (rd : GprIdx)
  | pacizb (rd : GprIdx)
  | paciasp
  | pacibsp
  | autia (rd : GprIdx) (rn : GprIdx)
  | autib (rd : GprIdx) (rn : GprIdx)
  | autda (rd : GprIdx) (rn : GprIdx)
  | autdb (rd : GprIdx) (rn : GprIdx)
  | autiza (rd : GprIdx)
  | autizb (rd : GprIdx)
  | autiasp
  | autibsp
  | xpaci (rd : GprIdx)
  | xpacd (rd : GprIdx)
  | bti (kind : BtiKind)
  | mrs (rt : GprIdx) (reg : SysRegId)
  | msrReg (reg : SysRegId) (rt : GprIdx)
  | msrImm (field : PStateField) (imm4 : BitVec 4)
  | dmb (domain : ShareDomain) (kind : BarrierKind)
  | dsb (domain : ShareDomain) (kind : BarrierKind)
  | isb
  | sb
  | csdb
  | ssbb
  | pssbb
  | clrbhb
  | nop
  | yieldHint
  | wfe
  | wfi
  | sev
  | sevl
  | sys (op : SysOp)
  deriving DecidableEq, Repr

def elrEl3Id : SysRegId := SysRegId.ofNats 3 6 4 0 1
def spsrEl3Id : SysRegId := SysRegId.ofNats 3 6 4 0 0
def spEl2Id : SysRegId := SysRegId.ofNats 3 6 4 1 0

def isReadOnlySysReg (reg : SysRegId) : Bool :=
  reg == SysRegId.CurrentEL ||
  reg == SysRegId.MIDR_EL1 ||
  reg == SysRegId.MPIDR_EL1 ||
  reg == SysRegId.CTR_EL0 ||
  reg == SysRegId.DCZID_EL0 ||
  reg == SysRegId.ID_AA64PFR0_EL1 ||
  reg == SysRegId.ID_AA64PFR1_EL1 ||
  reg == SysRegId.ID_AA64ISAR0_EL1 ||
  reg == SysRegId.ID_AA64ISAR1_EL1 ||
  reg == SysRegId.ID_AA64MMFR0_EL1 ||
  reg == SysRegId.ID_AA64MMFR1_EL1 ||
  reg == SysRegId.CNTPCT_EL0 ||
  reg == SysRegId.CNTVCT_EL0 ||
  reg == SysRegId.ICC_IAR1_EL1 ||
  reg == SysRegId.ICC_RPR_EL1

def isWriteOnlySysReg (reg : SysRegId) : Bool :=
  reg == SysRegId.ICC_SGI1R_EL1 ||
  reg == SysRegId.ICC_EOIR1_EL1 ||
  reg == SysRegId.ICC_DIR_EL1

def canWriteSysRegAtEl (el : ExceptionLevel) (reg : SysRegId) : Bool :=
  if isReadOnlySysReg reg then false
  else if reg == SysRegId.TPIDRRO_EL0 && el == .el0 then false
  else if reg == SysRegId.CNTFRQ_EL0 && el != .el3 then false
  else true

def isAllocatedSysReg (reg : SysRegId) : Bool :=
  reg == SysRegId.SCTLR_EL1 ||
  reg == SysRegId.SCTLR_EL2 ||
  reg == SysRegId.ofNats 3 6 1 0 0 ||
  reg == SysRegId.TCR_EL1 ||
  reg == SysRegId.TCR_EL2 ||
  reg == SysRegId.ofNats 3 6 2 0 2 ||
  reg == SysRegId.TTBR0_EL1 ||
  reg == SysRegId.TTBR1_EL1 ||
  reg == SysRegId.TTBR0_EL2 ||
  reg == SysRegId.TTBR1_EL2 ||
  reg == SysRegId.ofNats 3 6 2 0 0 ||
  reg == SysRegId.VTTBR_EL2 ||
  reg == SysRegId.VTCR_EL2 ||
  reg == SysRegId.MAIR_EL1 ||
  reg == SysRegId.MAIR_EL2 ||
  reg == SysRegId.ofNats 3 6 10 2 0 ||
  reg == SysRegId.VBAR_EL1 ||
  reg == SysRegId.VBAR_EL2 ||
  reg == SysRegId.ofNats 3 6 12 0 0 ||
  reg == SysRegId.ESR_EL1 ||
  reg == SysRegId.ESR_EL2 ||
  reg == SysRegId.ofNats 3 6 5 2 0 ||
  reg == SysRegId.FAR_EL1 ||
  reg == SysRegId.FAR_EL2 ||
  reg == SysRegId.ofNats 3 6 6 0 0 ||
  reg == SysRegId.ELR_EL1 ||
  reg == SysRegId.ELR_EL2 ||
  reg == elrEl3Id ||
  reg == SysRegId.SPSR_EL1 ||
  reg == SysRegId.SPSR_EL2 ||
  reg == spsrEl3Id ||
  reg == SysRegId.SP_EL0 ||
  reg == SysRegId.SP_EL1 ||
  reg == spEl2Id ||
  reg == SysRegId.CurrentEL ||
  reg == SysRegId.DAIF ||
  reg == SysRegId.NZCV ||
  reg == SysRegId.SPSel ||
  reg == SysRegId.PAN ||
  reg == SysRegId.UAO ||
  reg == SysRegId.DIT ||
  reg == SysRegId.TCO ||
  reg == SysRegId.SSBS ||
  reg == SysRegId.TPIDR_EL0 ||
  reg == SysRegId.TPIDRRO_EL0 ||
  reg == SysRegId.TPIDR_EL1 ||
  reg == SysRegId.CPACR_EL1 ||
  reg == SysRegId.HCR_EL2 ||
  reg == SysRegId.SCR_EL3 ||
  reg == SysRegId.CONTEXTIDR_EL1 ||
  reg == SysRegId.PAR_EL1 ||
  reg == SysRegId.CNTFRQ_EL0 ||
  reg == SysRegId.CNTPCT_EL0 ||
  reg == SysRegId.CNTVCT_EL0 ||
  reg == SysRegId.CNTHCTL_EL2 ||
  reg == SysRegId.CNTVOFF_EL2 ||
  reg == SysRegId.CNTKCTL_EL1 ||
  reg == SysRegId.CNTP_TVAL_EL0 ||
  reg == SysRegId.CNTP_CTL_EL0 ||
  reg == SysRegId.CNTP_CVAL_EL0 ||
  reg == SysRegId.CNTV_TVAL_EL0 ||
  reg == SysRegId.CNTV_CTL_EL0 ||
  reg == SysRegId.CNTV_CVAL_EL0 ||
  reg == SysRegId.ICC_PMR_EL1 ||
  reg == SysRegId.ICC_IAR1_EL1 ||
  reg == SysRegId.ICC_EOIR1_EL1 ||
  reg == SysRegId.ICC_DIR_EL1 ||
  reg == SysRegId.ICC_RPR_EL1 ||
  reg == SysRegId.ICC_BPR1_EL1 ||
  reg == SysRegId.ICC_CTLR_EL1 ||
  reg == SysRegId.ICC_SRE_EL1 ||
  reg == SysRegId.ICC_IGRPEN1_EL1 ||
  reg == SysRegId.ICC_SGI1R_EL1 ||
  reg == SysRegId.CTR_EL0 ||
  reg == SysRegId.DCZID_EL0 ||
  reg == SysRegId.MIDR_EL1 ||
  reg == SysRegId.MPIDR_EL1 ||
  reg == SysRegId.FPCR ||
  reg == SysRegId.FPSR ||
  reg == SysRegId.ID_AA64PFR0_EL1 ||
  reg == SysRegId.ID_AA64PFR1_EL1 ||
  reg == SysRegId.ID_AA64ISAR0_EL1 ||
  reg == SysRegId.ID_AA64ISAR1_EL1 ||
  reg == SysRegId.ID_AA64MMFR0_EL1 ||
  reg == SysRegId.ID_AA64MMFR1_EL1 ||
  reg == SysRegId.APIAKeyLo_EL1 ||
  reg == SysRegId.APIAKeyHi_EL1 ||
  reg == SysRegId.APIBKeyLo_EL1 ||
  reg == SysRegId.APIBKeyHi_EL1 ||
  reg == SysRegId.APDAKeyLo_EL1 ||
  reg == SysRegId.APDAKeyHi_EL1 ||
  reg == SysRegId.APDBKeyLo_EL1 ||
  reg == SysRegId.APDBKeyHi_EL1 ||
  reg == SysRegId.APGAKeyLo_EL1 ||
  reg == SysRegId.APGAKeyHi_EL1 ||
  reg == SysRegId.PMCCNTR_EL0 ||
  reg == SysRegId.PMCR_EL0

def domainToBits : ShareDomain → BitVec 2
  | .osh => 0#2
  | .nsh => 1#2
  | .ish => 2#2
  | .sy => 3#2

def domainFromBits (b : BitVec 2) : ShareDomain :=
  match b.toNat with
  | 0 => .osh
  | 1 => .nsh
  | 2 => .ish
  | _ => .sy

def barrierKindToBits : BarrierKind → BitVec 2
  | .ld => 1#2
  | .st => 2#2
  | .full => 3#2

def barrierKindFromBits (b : BitVec 2) : Option BarrierKind :=
  match b.toNat with
  | 1 => some .ld
  | 2 => some .st
  | 3 => some .full
  | _ => none

def encodeBarrierCrm (domain : ShareDomain) (kind : BarrierKind) : BitVec 4 :=
  domainToBits domain ++ barrierKindToBits kind

def decodeBarrierCrm (crm : BitVec 4) : Option (ShareDomain × BarrierKind) :=
  let dom := domainFromBits (BitVec.extractLsb' 2 2 crm)
  match barrierKindFromBits (BitVec.extractLsb' 0 2 crm) with
  | some k => some (dom, k)
  | none => none

def btiCompatible (kind : BtiKind) (btype : BitVec 2) : Bool :=
  match kind with
  | .none => btype == 0#2
  | .c => btype == 0#2 || btype == 1#2 || btype == 2#2
  | .j => btype == 0#2 || btype == 1#2 || btype == 3#2
  | .jc => true

def brTargetBtype (rn : GprIdx) : BitVec 2 :=
  if rn == 16#5 || rn == 17#5 then 1#2 else 3#2

def stripPac (ptr : BitVec 64) : BitVec 64 :=
  let fill : BitVec 16 := if ptr.getLsbD 55 then 0xffff#16 else 0x0000#16
  fill ++ BitVec.extractLsb' 0 48 ptr

def pacMix (x : BitVec 64) : BitVec 64 :=
  let y := x ^^^ (x >>> 17)
  let z := y * 0xbf58476d1ce4e5b9#64
  let w := z ^^^ (z >>> 31)
  w * 0x94d049bb133111eb#64

def computePacTag (keyLo keyHi modifier ptr : BitVec 64) : BitVec 16 :=
  let s := stripPac ptr
  let h0 := pacMix (keyLo ^^^ s)
  let h1 := pacMix (keyHi ^^^ modifier ^^^ h0)
  let h2 := h1 ^^^ (h1 >>> 16) ^^^ (h1 >>> 32) ^^^ (h1 >>> 48)
  let sel : BitVec 1 := if s.getLsbD 55 then 1#1 else 0#1
  BitVec.extractLsb' 8 8 h2 ++ sel ++ BitVec.extractLsb' 0 7 h2

def pacErrCode : PacKey → BitVec 2
  | .ia => 1#2
  | .da => 1#2
  | .ib => 2#2
  | .db => 2#2

def corruptPac (key : PacKey) (stripped : BitVec 64) : BitVec 64 :=
  let err := pacErrCode key
  let hi := BitVec.extractLsb' 55 9 stripped
  let lo := BitVec.extractLsb' 0 53 stripped
  hi ++ err ++ lo

def signPac (keyLo keyHi modifier ptr : BitVec 64) : BitVec 64 :=
  let stripped := stripPac ptr
  let tag := computePacTag keyLo keyHi modifier stripped
  tag ++ BitVec.extractLsb' 0 48 stripped

def authPac (key : PacKey) (keyLo keyHi modifier ptr : BitVec 64) : BitVec 64 :=
  let stripped := stripPac ptr
  let expected := computePacTag keyLo keyHi modifier stripped
  let actual := BitVec.extractLsb' 48 16 ptr
  if actual == expected then stripped else corruptPac key stripped

def pacKeyRegs : PacKey → SysRegId × SysRegId
  | .ia => (SysRegId.APIAKeyLo_EL1, SysRegId.APIAKeyHi_EL1)
  | .ib => (SysRegId.APIBKeyLo_EL1, SysRegId.APIBKeyHi_EL1)
  | .da => (SysRegId.APDAKeyLo_EL1, SysRegId.APDAKeyHi_EL1)
  | .db => (SysRegId.APDBKeyLo_EL1, SysRegId.APDBKeyHi_EL1)

def readPacKey (s : ArchState) (key : PacKey) : BitVec 64 × BitVec 64 :=
  let (loId, hiId) := pacKeyRegs key
  (readSysReg s loId, readSysReg s hiId)

def signWithStateKey (s : ArchState) (key : PacKey) (modifier ptr : BitVec 64) : BitVec 64 :=
  let (lo, hi) := readPacKey s key
  signPac lo hi modifier ptr

def authWithStateKey (s : ArchState) (key : PacKey) (modifier ptr : BitVec 64) : BitVec 64 :=
  let (lo, hi) := readPacKey s key
  authPac key lo hi modifier ptr

def checkIllegalState (s : ArchState) : Except Fault Unit :=
  if s.pstate.il then
    Except.error (mkFault .ecIllegalExec 0#25 s.pc s.pc)
  else
    Except.ok ()

def sysRegIss (isRead : Bool) (reg : SysRegId) (rt : GprIdx) : BitVec 25 :=
  let o0 : BitVec 2 := reg.op0
  let dir : BitVec 1 := if isRead then 1#1 else 0#1
  0#3 ++ o0 ++ reg.op2 ++ reg.op1 ++ reg.crn ++ rt ++ reg.crm ++ dir

def isValidDcCrm (crm : BitVec 4) : Bool :=
  crm != 1#4 && crm != 5#4 && crm != 8#4 && crm != 9#4

def isValidDcOp (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) : Bool :=
  match op1.toNat, crm.toNat, op2.toNat with
  | 3, 4, 1 => true
  | 0, 6, 1 | 0, 6, 2 => true
  | 0, 10, 2 | 3, 10, 1 => true
  | 3, 11, 1 => true
  | 3, 12, 1 => true
  | 3, 13, 1 => true
  | 0, 14, 2 | 3, 14, 1 => true
  | _, _, _ => false

def isValidTlbiOp (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) : Bool :=
  match op1.toNat, crm.toNat, op2.toNat with
  | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 1, 3 | 0, 1, 5 | 0, 1, 7 => true
  | 0, 2, 1 | 0, 2, 3 | 0, 2, 5 | 0, 2, 7 => true
  | 0, 3, 0 | 0, 3, 1 | 0, 3, 2 | 0, 3, 3 | 0, 3, 5 | 0, 3, 7 => true
  | 0, 5, 1 | 0, 5, 3 | 0, 5, 5 | 0, 5, 7 => true
  | 0, 6, 1 | 0, 6, 3 | 0, 6, 5 | 0, 6, 7 => true
  | 0, 7, 0 | 0, 7, 1 | 0, 7, 2 | 0, 7, 3 | 0, 7, 5 | 0, 7, 7 => true
  | 4, 0, 1 | 4, 0, 5 => true
  | 4, 1, 0 | 4, 1, 1 | 4, 1, 4 | 4, 1, 5 | 4, 1, 6 => true
  | 4, 2, 1 | 4, 2, 5 => true
  | 4, 3, 0 | 4, 3, 1 | 4, 3, 4 | 4, 3, 5 | 4, 3, 6 => true
  | 4, 4, 1 | 4, 4, 5 => true
  | 4, 5, 1 | 4, 5, 5 => true
  | 4, 6, 1 | 4, 6, 5 => true
  | 4, 7, 0 | 4, 7, 1 | 4, 7, 4 | 4, 7, 5 | 4, 7, 6 => true
  | 6, 1, 0 | 6, 1, 1 | 6, 1, 5 => true
  | 6, 2, 1 | 6, 2, 5 => true
  | 6, 3, 0 | 6, 3, 1 | 6, 3, 5 => true
  | 6, 5, 1 | 6, 5, 5 => true
  | 6, 6, 1 | 6, 6, 5 => true
  | 6, 7, 0 | 6, 7, 1 | 6, 7, 5 => true
  | _, _, _ => false

def isValidIcOp (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) : Bool :=
  match op1.toNat, crm.toNat, op2.toNat with
  | 0, 1, 0 | 0, 5, 0 | 3, 5, 1 => true
  | _, _, _ => false

def isValidAtOp (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) : Bool :=
  match op1.toNat, crm.toNat, op2.toNat with
  | 0, 8, 0 | 0, 8, 1 | 0, 8, 2 | 0, 8, 3 => true
  | 0, 9, 0 | 0, 9, 1 => true
  | 4, 8, 0 | 4, 8, 1 | 4, 8, 4 | 4, 8, 5 | 4, 8, 6 | 4, 8, 7 => true
  | 6, 8, 0 | 6, 8, 1 => true
  | _, _, _ => false

def encodeBranchSys : BranchSysInst → Option (BitVec 32)
  | .b imm26 => some (0x14000000#32 ||| BitVec.zeroExtend 32 imm26)
  | .bl imm26 => some (0x94000000#32 ||| BitVec.zeroExtend 32 imm26)
  | .cbz is64 imm19 rt =>
    let sf : BitVec 32 := if is64 then 0x80000000#32 else 0#32
    some (sf ||| 0x34000000#32 ||| (BitVec.zeroExtend 32 imm19 <<< 5) ||| BitVec.zeroExtend 32 rt)
  | .cbnz is64 imm19 rt =>
    let sf : BitVec 32 := if is64 then 0x80000000#32 else 0#32
    some (sf ||| 0x35000000#32 ||| (BitVec.zeroExtend 32 imm19 <<< 5) ||| BitVec.zeroExtend 32 rt)
  | .tbz bit imm14 rt =>
    let b5 : BitVec 32 := if bit.getLsbD 5 then 0x80000000#32 else 0#32
    let b40 : BitVec 32 := BitVec.zeroExtend 32 (BitVec.extractLsb' 0 5 bit)
    some (b5 ||| 0x36000000#32 ||| (b40 <<< 19) ||| (BitVec.zeroExtend 32 imm14 <<< 5) ||| BitVec.zeroExtend 32 rt)
  | .tbnz bit imm14 rt =>
    let b5 : BitVec 32 := if bit.getLsbD 5 then 0x80000000#32 else 0#32
    let b40 : BitVec 32 := BitVec.zeroExtend 32 (BitVec.extractLsb' 0 5 bit)
    some (b5 ||| 0x37000000#32 ||| (b40 <<< 19) ||| (BitVec.zeroExtend 32 imm14 <<< 5) ||| BitVec.zeroExtend 32 rt)
  | .bCond cond imm19 =>
    some (0x54000000#32 ||| (BitVec.zeroExtend 32 imm19 <<< 5) ||| BitVec.zeroExtend 32 cond.toBits)
  | .br rn => some (0xd61f0000#32 ||| (BitVec.zeroExtend 32 rn <<< 5))
  | .blr rn => some (0xd63f0000#32 ||| (BitVec.zeroExtend 32 rn <<< 5))
  | .ret rn => some (0xd65f0000#32 ||| (BitVec.zeroExtend 32 rn <<< 5))
  | .braa rn rm => some (0xd71f0800#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rm)
  | .brab rn rm => some (0xd71f0c00#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rm)
  | .blraa rn rm => some (0xd73f0800#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rm)
  | .blrab rn rm => some (0xd73f0c00#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rm)
  | .retaa => some 0xd65f0bff#32
  | .retab => some 0xd65f0fff#32
  | .svc imm16 => some (0xd4000001#32 ||| (BitVec.zeroExtend 32 imm16 <<< 5))
  | .hvc imm16 => some (0xd4000002#32 ||| (BitVec.zeroExtend 32 imm16 <<< 5))
  | .smc imm16 => some (0xd4000003#32 ||| (BitVec.zeroExtend 32 imm16 <<< 5))
  | .brk imm16 => some (0xd4200000#32 ||| (BitVec.zeroExtend 32 imm16 <<< 5))
  | .hlt imm16 => some (0xd4400000#32 ||| (BitVec.zeroExtend 32 imm16 <<< 5))
  | .eret => some 0xd69f03e0#32
  | .eretaa => some 0xd69f0bff#32
  | .eretab => some 0xd69f0fff#32
  | .pacia rd rn => some (0xdac10000#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd)
  | .pacib rd rn => some (0xdac10400#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd)
  | .pacda rd rn => some (0xdac10800#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd)
  | .pacdb rd rn => some (0xdac10c00#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd)
  | .paciza rd => some (0xdac123e0#32 ||| BitVec.zeroExtend 32 rd)
  | .pacizb rd => some (0xdac127e0#32 ||| BitVec.zeroExtend 32 rd)
  | .paciasp => some 0xd503233f#32
  | .pacibsp => some 0xd503237f#32
  | .autia rd rn => some (0xdac11000#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd)
  | .autib rd rn => some (0xdac11400#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd)
  | .autda rd rn => some (0xdac11800#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd)
  | .autdb rd rn => some (0xdac11c00#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd)
  | .autiza rd => some (0xdac133e0#32 ||| BitVec.zeroExtend 32 rd)
  | .autizb rd => some (0xdac137e0#32 ||| BitVec.zeroExtend 32 rd)
  | .autiasp => some 0xd50323bf#32
  | .autibsp => some 0xd50323ff#32
  | .xpaci rd => some (0xdac143e0#32 ||| BitVec.zeroExtend 32 rd)
  | .xpacd rd => some (0xdac147e0#32 ||| BitVec.zeroExtend 32 rd)
  | .bti kind => some (0xd503241f#32 ||| (BitVec.zeroExtend 32 kind.toBits <<< 6))
  | .mrs rt reg =>
    if reg.op0 == 2#2 || reg.op0 == 3#2 then
      some (0xd5300000#32 ||| (BitVec.zeroExtend 32 reg.toBits15 <<< 5) ||| BitVec.zeroExtend 32 rt)
    else none
  | .msrReg reg rt =>
    if reg.op0 == 2#2 || reg.op0 == 3#2 then
      some (0xd5100000#32 ||| (BitVec.zeroExtend 32 reg.toBits15 <<< 5) ||| BitVec.zeroExtend 32 rt)
    else none
  | .msrImm field imm4 =>
    let (op1, op2) := field.toOp1Op2
    some (0xd500401f#32 ||| (BitVec.zeroExtend 32 op1 <<< 16) ||| (BitVec.zeroExtend 32 imm4 <<< 8) ||| (BitVec.zeroExtend 32 op2 <<< 5))
  | .dmb domain kind =>
    some (0xd50330bf#32 ||| (BitVec.zeroExtend 32 (encodeBarrierCrm domain kind) <<< 8))
  | .dsb domain kind =>
    some (0xd503309f#32 ||| (BitVec.zeroExtend 32 (encodeBarrierCrm domain kind) <<< 8))
  | .isb => some 0xd5033fdf#32
  | .sb => some 0xd50330ff#32
  | .csdb => some 0xd503229f#32
  | .ssbb => some 0xd503309f#32
  | .pssbb => some 0xd503349f#32
  | .clrbhb => some 0xd50322df#32
  | .nop => some 0xd503201f#32
  | .yieldHint => some 0xd503203f#32
  | .wfe => some 0xd503205f#32
  | .wfi => some 0xd503207f#32
  | .sev => some 0xd503209f#32
  | .sevl => some 0xd50320bf#32
  | .sys (.tlbi op1 crm op2 rt) =>
    if isValidTlbiOp op1 crm op2 then
      some (0xd5088000#32 ||| (BitVec.zeroExtend 32 op1 <<< 16) ||| (BitVec.zeroExtend 32 crm <<< 8) ||| (BitVec.zeroExtend 32 op2 <<< 5) ||| BitVec.zeroExtend 32 rt)
    else none
  | .sys (.dc op1 crm op2 rt) =>
    if isValidDcOp op1 crm op2 then
      some (0xd5087000#32 ||| (BitVec.zeroExtend 32 op1 <<< 16) ||| (BitVec.zeroExtend 32 crm <<< 8) ||| (BitVec.zeroExtend 32 op2 <<< 5) ||| BitVec.zeroExtend 32 rt)
    else none
  | .sys (.ic op1 crm op2 rt) =>
    if isValidIcOp op1 crm op2 then
      some (0xd5087000#32 ||| (BitVec.zeroExtend 32 op1 <<< 16) ||| (BitVec.zeroExtend 32 crm <<< 8) ||| (BitVec.zeroExtend 32 op2 <<< 5) ||| BitVec.zeroExtend 32 rt)
    else none
  | .sys (.at op1 crm op2 rt) =>
    if isValidAtOp op1 crm op2 then
      some (0xd5087000#32 ||| (BitVec.zeroExtend 32 op1 <<< 16) ||| (BitVec.zeroExtend 32 crm <<< 8) ||| (BitVec.zeroExtend 32 op2 <<< 5) ||| BitVec.zeroExtend 32 rt)
    else none

def decodeSysGroup (w : BitVec 32) : Option BranchSysInst :=
  if w == 0xd503201f#32 then some .nop
  else if w == 0xd503203f#32 then some .yieldHint
  else if w == 0xd503205f#32 then some .wfe
  else if w == 0xd503207f#32 then some .wfi
  else if w == 0xd503209f#32 then some .sev
  else if w == 0xd50320bf#32 then some .sevl
  else if w == 0xd503229f#32 then some .csdb
  else if w == 0xd50322df#32 then some .clrbhb
  else if w == 0xd503233f#32 then some .paciasp
  else if w == 0xd503237f#32 then some .pacibsp
  else if w == 0xd50323bf#32 then some .autiasp
  else if w == 0xd50323ff#32 then some .autibsp
  else if w == 0xd503241f#32 then some (.bti .none)
  else if w == 0xd503245f#32 then some (.bti .c)
  else if w == 0xd503249f#32 then some (.bti .j)
  else if w == 0xd50324df#32 then some (.bti .jc)
  else if w == 0xd5033fdf#32 then some .isb
  else if w == 0xd50330ff#32 then some .sb
  else if w == 0xd503309f#32 then some .ssbb
  else if w == 0xd503349f#32 then some .pssbb
  else if (w &&& 0xfffff0ff#32) == 0xd50330bf#32 then
    match decodeBarrierCrm (BitVec.extractLsb' 8 4 w) with
    | some (dom, kind) => some (.dmb dom kind)
    | none => none
  else if (w &&& 0xfffff0ff#32) == 0xd503309f#32 then
    match decodeBarrierCrm (BitVec.extractLsb' 8 4 w) with
    | some (dom, kind) => some (.dsb dom kind)
    | none => none
  else if (w &&& 0xfff8f01f#32) == 0xd500401f#32 then
    let op1 := BitVec.extractLsb' 16 3 w
    let crm := BitVec.extractLsb' 8 4 w
    let op2 := BitVec.extractLsb' 5 3 w
    match PStateField.fromOp1Op2 op1 op2 with
    | some field => some (.msrImm field crm)
    | none => none
  else if (w &&& 0xfff00000#32) == 0xd5300000#32 then
    let sys := SysRegId.fromBits15 (BitVec.extractLsb' 5 15 w)
    let rt := BitVec.extractLsb' 0 5 w
    some (.mrs rt sys)
  else if (w &&& 0xfff00000#32) == 0xd5100000#32 then
    let sys := SysRegId.fromBits15 (BitVec.extractLsb' 5 15 w)
    let rt := BitVec.extractLsb' 0 5 w
    some (.msrReg sys rt)
  else if (w &&& 0xfff80000#32) == 0xd5080000#32 then
    let op1 := BitVec.extractLsb' 16 3 w
    let crn := BitVec.extractLsb' 12 4 w
    let crm := BitVec.extractLsb' 8 4 w
    let op2 := BitVec.extractLsb' 5 3 w
    let rt := BitVec.extractLsb' 0 5 w
    if crn == 8#4 then
      if isValidTlbiOp op1 crm op2 then some (.sys (.tlbi op1 crm op2 rt)) else none
    else if crn == 7#4 then
      if isValidIcOp op1 crm op2 then some (.sys (.ic op1 crm op2 rt))
      else if isValidAtOp op1 crm op2 then some (.sys (.at op1 crm op2 rt))
      else if isValidDcOp op1 crm op2 then some (.sys (.dc op1 crm op2 rt))
      else none
    else none
  else none

def decodePacGroup (w : BitVec 32) : Option BranchSysInst :=
  if (w &&& 0xfffffc00#32) == 0xdac10000#32 then
    some (.pacia (BitVec.extractLsb' 0 5 w) (BitVec.extractLsb' 5 5 w))
  else if (w &&& 0xfffffc00#32) == 0xdac10400#32 then
    some (.pacib (BitVec.extractLsb' 0 5 w) (BitVec.extractLsb' 5 5 w))
  else if (w &&& 0xfffffc00#32) == 0xdac10800#32 then
    some (.pacda (BitVec.extractLsb' 0 5 w) (BitVec.extractLsb' 5 5 w))
  else if (w &&& 0xfffffc00#32) == 0xdac10c00#32 then
    some (.pacdb (BitVec.extractLsb' 0 5 w) (BitVec.extractLsb' 5 5 w))
  else if (w &&& 0xfffffc00#32) == 0xdac11000#32 then
    some (.autia (BitVec.extractLsb' 0 5 w) (BitVec.extractLsb' 5 5 w))
  else if (w &&& 0xfffffc00#32) == 0xdac11400#32 then
    some (.autib (BitVec.extractLsb' 0 5 w) (BitVec.extractLsb' 5 5 w))
  else if (w &&& 0xfffffc00#32) == 0xdac11800#32 then
    some (.autda (BitVec.extractLsb' 0 5 w) (BitVec.extractLsb' 5 5 w))
  else if (w &&& 0xfffffc00#32) == 0xdac11c00#32 then
    some (.autdb (BitVec.extractLsb' 0 5 w) (BitVec.extractLsb' 5 5 w))
  else if (w &&& 0xffffffe0#32) == 0xdac123e0#32 then
    some (.paciza (BitVec.extractLsb' 0 5 w))
  else if (w &&& 0xffffffe0#32) == 0xdac127e0#32 then
    some (.pacizb (BitVec.extractLsb' 0 5 w))
  else if (w &&& 0xffffffe0#32) == 0xdac133e0#32 then
    some (.autiza (BitVec.extractLsb' 0 5 w))
  else if (w &&& 0xffffffe0#32) == 0xdac137e0#32 then
    some (.autizb (BitVec.extractLsb' 0 5 w))
  else if (w &&& 0xffffffe0#32) == 0xdac143e0#32 then
    some (.xpaci (BitVec.extractLsb' 0 5 w))
  else if (w &&& 0xffffffe0#32) == 0xdac147e0#32 then
    some (.xpacd (BitVec.extractLsb' 0 5 w))
  else none

def decodeBranchRegGroup (w : BitVec 32) : Option BranchSysInst :=
  if w == 0xd65f0bff#32 then some .retaa
  else if w == 0xd65f0fff#32 then some .retab
  else if w == 0xd69f03e0#32 then some .eret
  else if w == 0xd69f0bff#32 then some .eretaa
  else if w == 0xd69f0fff#32 then some .eretab
  else if (w &&& 0xfffffc1f#32) == 0xd61f0000#32 then
    some (.br (BitVec.extractLsb' 5 5 w))
  else if (w &&& 0xfffffc1f#32) == 0xd63f0000#32 then
    some (.blr (BitVec.extractLsb' 5 5 w))
  else if (w &&& 0xfffffc1f#32) == 0xd65f0000#32 then
    some (.ret (BitVec.extractLsb' 5 5 w))
  else if (w &&& 0xfffffc00#32) == 0xd71f0800#32 then
    some (.braa (BitVec.extractLsb' 5 5 w) (BitVec.extractLsb' 0 5 w))
  else if (w &&& 0xfffffc00#32) == 0xd71f0c00#32 then
    some (.brab (BitVec.extractLsb' 5 5 w) (BitVec.extractLsb' 0 5 w))
  else if (w &&& 0xfffffc00#32) == 0xd73f0800#32 then
    some (.blraa (BitVec.extractLsb' 5 5 w) (BitVec.extractLsb' 0 5 w))
  else if (w &&& 0xfffffc00#32) == 0xd73f0c00#32 then
    some (.blrab (BitVec.extractLsb' 5 5 w) (BitVec.extractLsb' 0 5 w))
  else none

def decodeExcGroup (w : BitVec 32) : Option BranchSysInst :=
  if (w &&& 0xffe0001f#32) == 0xd4000001#32 then
    some (.svc (BitVec.extractLsb' 5 16 w))
  else if (w &&& 0xffe0001f#32) == 0xd4000002#32 then
    some (.hvc (BitVec.extractLsb' 5 16 w))
  else if (w &&& 0xffe0001f#32) == 0xd4000003#32 then
    some (.smc (BitVec.extractLsb' 5 16 w))
  else if (w &&& 0xffe0001f#32) == 0xd4200000#32 then
    some (.brk (BitVec.extractLsb' 5 16 w))
  else if (w &&& 0xffe0001f#32) == 0xd4400000#32 then
    some (.hlt (BitVec.extractLsb' 5 16 w))
  else none

def decodeBranchSys (w : BitVec 32) : Option BranchSysInst :=
  match (BitVec.extractLsb' 24 8 w).toNat with
  | 0xd5 => decodeSysGroup w
  | 0xda => decodePacGroup w
  | 0xd6 => decodeBranchRegGroup w
  | 0xd7 => decodeBranchRegGroup w
  | 0xd4 => decodeExcGroup w
  | 0x14 | 0x15 | 0x16 | 0x17 => some (.b (BitVec.extractLsb' 0 26 w))
  | 0x94 | 0x95 | 0x96 | 0x97 => some (.bl (BitVec.extractLsb' 0 26 w))
  | 0x34 | 0xb4 => some (.cbz (w.getLsbD 31) (BitVec.extractLsb' 5 19 w) (BitVec.extractLsb' 0 5 w))
  | 0x35 | 0xb5 => some (.cbnz (w.getLsbD 31) (BitVec.extractLsb' 5 19 w) (BitVec.extractLsb' 0 5 w))
  | 0x36 | 0xb6 =>
    let b5 : BitVec 1 := BitVec.extractLsb' 31 1 w
    let b40 : BitVec 5 := BitVec.extractLsb' 19 5 w
    some (.tbz (b5 ++ b40) (BitVec.extractLsb' 5 14 w) (BitVec.extractLsb' 0 5 w))
  | 0x37 | 0xb7 =>
    let b5 : BitVec 1 := BitVec.extractLsb' 31 1 w
    let b40 : BitVec 5 := BitVec.extractLsb' 19 5 w
    some (.tbnz (b5 ++ b40) (BitVec.extractLsb' 5 14 w) (BitVec.extractLsb' 0 5 w))
  | 0x54 =>
    if w.getLsbD 4 == false then
      some (.bCond (Cond.fromBits (BitVec.extractLsb' 0 4 w)) (BitVec.extractLsb' 5 19 w))
    else none
  | _ => none

def readSysRegArch (s : ArchState) (reg : SysRegId) : BitVec 64 :=
  if reg == SysRegId.CurrentEL then
    BitVec.zeroExtend 64 s.pstate.el.toBits <<< 2
  else if reg == SysRegId.DAIF then
    (if s.pstate.d then 1#64 <<< 9 else 0#64) |||
    (if s.pstate.a then 1#64 <<< 8 else 0#64) |||
    (if s.pstate.i then 1#64 <<< 7 else 0#64) |||
    (if s.pstate.f then 1#64 <<< 6 else 0#64)
  else if reg == SysRegId.NZCV then
    BitVec.zeroExtend 64 (getNzcv s).toBitVec4 <<< 28
  else if reg == SysRegId.SPSel then
    if s.pstate.spSel then 1#64 else 0#64
  else if reg == SysRegId.PAN then
    if s.pstate.pan then 1#64 <<< 22 else 0#64
  else if reg == SysRegId.UAO then
    if s.pstate.uao then 1#64 <<< 23 else 0#64
  else if reg == SysRegId.DIT then
    if s.pstate.dit then 1#64 <<< 24 else 0#64
  else if reg == SysRegId.TCO then
    if s.pstate.tco then 1#64 <<< 25 else 0#64
  else if reg == SysRegId.SSBS then
    if s.pstate.ssbs then 1#64 <<< 12 else 0#64
  else if reg == SysRegId.SP_EL0 then
    s.spEL0
  else if reg == SysRegId.SP_EL1 then
    s.spEL1
  else if reg == spEl2Id then
    s.spEL2
  else if reg == SysRegId.FPCR then
    BitVec.zeroExtend 64 s.fpcr
  else if reg == SysRegId.FPSR then
    BitVec.zeroExtend 64 s.fpsr
  else
    readSysReg s reg

def writeSysRegArch (s : ArchState) (reg : SysRegId) (val : BitVec 64) : ArchState :=
  if isReadOnlySysReg reg then
    s
  else if reg == SysRegId.DAIF then
    { s with pstate := { s.pstate with
        d := val.getLsbD 9
        a := val.getLsbD 8
        i := val.getLsbD 7
        f := val.getLsbD 6 } }
  else if reg == SysRegId.NZCV then
    setNzcv s (Nzcv.fromBitVec4 (BitVec.extractLsb' 28 4 val))
  else if reg == SysRegId.SPSel then
    { s with pstate := { s.pstate with spSel := val.getLsbD 0 } }
  else if reg == SysRegId.PAN then
    { s with pstate := { s.pstate with pan := val.getLsbD 22 } }
  else if reg == SysRegId.UAO then
    { s with pstate := { s.pstate with uao := val.getLsbD 23 } }
  else if reg == SysRegId.DIT then
    { s with pstate := { s.pstate with dit := val.getLsbD 24 } }
  else if reg == SysRegId.TCO then
    { s with pstate := { s.pstate with tco := val.getLsbD 25 } }
  else if reg == SysRegId.SSBS then
    { s with pstate := { s.pstate with ssbs := val.getLsbD 12 } }
  else if reg == SysRegId.SP_EL0 then
    { s with spEL0 := val }
  else if reg == SysRegId.SP_EL1 then
    { s with spEL1 := val }
  else if reg == spEl2Id then
    { s with spEL2 := val }
  else if reg == SysRegId.FPCR then
    { s with fpcr := BitVec.extractLsb' 0 32 val }
  else if reg == SysRegId.FPSR then
    { s with fpsr := BitVec.extractLsb' 0 32 val }
  else
    writeSysReg s reg val

def applyMsrImm (p : PState) (field : PStateField) (imm4 : BitVec 4) : PState :=
  match field with
  | .daifSet =>
    { p with
      d := p.d || imm4.getLsbD 3
      a := p.a || imm4.getLsbD 2
      i := p.i || imm4.getLsbD 1
      f := p.f || imm4.getLsbD 0 }
  | .daifClr =>
    { p with
      d := p.d && !(imm4.getLsbD 3)
      a := p.a && !(imm4.getLsbD 2)
      i := p.i && !(imm4.getLsbD 1)
      f := p.f && !(imm4.getLsbD 0) }
  | .spSel => { p with spSel := imm4.getLsbD 0 }
  | .pan => { p with pan := imm4.getLsbD 0 }
  | .uao => { p with uao := imm4.getLsbD 0 }
  | .dit => { p with dit := imm4.getLsbD 0 }
  | .ssbs => { p with ssbs := imm4.getLsbD 0 }
  | .tco => { p with tco := imm4.getLsbD 0 }

def sysOpMinEL : SysOp → ExceptionLevel
  | .tlbi op1 _ _ _ =>
    if op1 == 4#3 then .el2 else if op1 == 6#3 then .el3 else .el1
  | .at op1 _ _ _ =>
    if op1 == 4#3 then .el2 else if op1 == 6#3 then .el3 else .el1
  | .dc op1 _ _ _ =>
    if op1 == 3#3 then .el0 else if op1 == 4#3 then .el2 else if op1 == 6#3 then .el3 else .el1
  | .ic op1 _ _ _ =>
    if op1 == 3#3 then .el0 else if op1 == 4#3 then .el2 else if op1 == 6#3 then .el3 else .el1

def sysOpToEvent (s : ArchState) : SysOp → SysEvent
  | .tlbi op1 crm op2 rt => .tlbiOp op1 crm op2 (readGpr64 s rt)
  | .dc op1 crm op2 rt => .dcOp op1 crm op2 (readGpr64 s rt)
  | .ic op1 crm op2 rt => .icOp op1 crm op2 (readGpr64 s rt)
  | .at op1 crm op2 rt => .atOp op1 crm op2 (readGpr64 s rt)

def execEret (s : ArchState) (pacKey : Option PacKey) :
    Except Fault (ArchState × Option SysEvent) :=
  match s.pstate.el with
  | .el0 => Except.error (mkFault .ecUnknown 0#25 0#64 s.pc)
  | curEl =>
    let (elr, spsr) :=
      match curEl with
      | .el1 => (readSysReg s SysRegId.ELR_EL1, readSysReg s SysRegId.SPSR_EL1)
      | .el2 => (readSysReg s SysRegId.ELR_EL2, readSysReg s SysRegId.SPSR_EL2)
      | .el3 => (readSysReg s elrEl3Id, readSysReg s spsrEl3Id)
      | .el0 => (0#64, 0#64)
    let targetPc :=
      match pacKey with
      | some k => authWithStateKey s k (readSp s) elr
      | none => elr
    let nextPState := setPStateBits spsr
    let illegal :=
      spsr.getLsbD 4 ||
      spsr.getLsbD 1 ||
      (nextPState.el.toNat > curEl.toNat) ||
      (nextPState.el == .el0 && nextPState.spSel)
    if illegal then
      Except.ok ({ s with
        pc := targetPc
        pstate := { nextPState with
          el := s.pstate.el
          spSel := s.pstate.spSel
          il := true }
        excl := ExclusiveMonitor.clear
        waiting := false }, none)
    else
      Except.ok ({ s with
        pc := targetPc
        pstate := nextPState
        excl := ExclusiveMonitor.clear
        waiting := false }, none)

def execBranchSys (inst : BranchSysInst) (s : ArchState) :
    Except Fault (ArchState × Option SysEvent) :=
  match checkIllegalState s with
  | Except.error f => Except.error f
  | Except.ok () =>
    let pc4 := s.pc + 4#64
    match inst with
    | .b imm26 =>
      let off := BitVec.signExtend 64 imm26 <<< 2
      Except.ok ({ s with pc := s.pc + off }, none)
    | .bl imm26 =>
      let off := BitVec.signExtend 64 imm26 <<< 2
      let s1 := writeGpr64 s 30#5 pc4
      Except.ok ({ s1 with pc := s.pc + off }, none)
    | .cbz is64 imm19 rt =>
      let taken :=
        if is64 then readGpr64 s rt == 0#64 else readGpr32 s rt == 0#32
      let off := BitVec.signExtend 64 imm19 <<< 2
      Except.ok ({ s with pc := if taken then s.pc + off else pc4 }, none)
    | .cbnz is64 imm19 rt =>
      let taken :=
        if is64 then readGpr64 s rt != 0#64 else readGpr32 s rt != 0#32
      let off := BitVec.signExtend 64 imm19 <<< 2
      Except.ok ({ s with pc := if taken then s.pc + off else pc4 }, none)
    | .tbz bit imm14 rt =>
      let taken := !((readGpr64 s rt).getLsbD bit.toNat)
      let off := BitVec.signExtend 64 imm14 <<< 2
      Except.ok ({ s with pc := if taken then s.pc + off else pc4 }, none)
    | .tbnz bit imm14 rt =>
      let taken := (readGpr64 s rt).getLsbD bit.toNat
      let off := BitVec.signExtend 64 imm14 <<< 2
      Except.ok ({ s with pc := if taken then s.pc + off else pc4 }, none)
    | .bCond cond imm19 =>
      let taken := Cond.conditionHolds cond (getNzcv s)
      let off := BitVec.signExtend 64 imm19 <<< 2
      Except.ok ({ s with pc := if taken then s.pc + off else pc4 }, none)
    | .br rn =>
      let target := readGpr64 s rn
      Except.ok ({ s with pc := target, pstate := { s.pstate with btype := brTargetBtype rn } }, none)
    | .blr rn =>
      let target := readGpr64 s rn
      let s1 := writeGpr64 s 30#5 pc4
      Except.ok ({ s1 with pc := target, pstate := { s1.pstate with btype := 2#2 } }, none)
    | .ret rn =>
      let target := readGpr64 s rn
      Except.ok ({ s with pc := target, pstate := { s.pstate with btype := 0#2 } }, none)
    | .braa rn rm =>
      let target := authWithStateKey s .ia (readGprOrSp64 s rm) (readGpr64 s rn)
      Except.ok ({ s with pc := target, pstate := { s.pstate with btype := brTargetBtype rn } }, none)
    | .brab rn rm =>
      let target := authWithStateKey s .ib (readGprOrSp64 s rm) (readGpr64 s rn)
      Except.ok ({ s with pc := target, pstate := { s.pstate with btype := brTargetBtype rn } }, none)
    | .blraa rn rm =>
      let target := authWithStateKey s .ia (readGprOrSp64 s rm) (readGpr64 s rn)
      let s1 := writeGpr64 s 30#5 pc4
      Except.ok ({ s1 with pc := target, pstate := { s1.pstate with btype := 2#2 } }, none)
    | .blrab rn rm =>
      let target := authWithStateKey s .ib (readGprOrSp64 s rm) (readGpr64 s rn)
      let s1 := writeGpr64 s 30#5 pc4
      Except.ok ({ s1 with pc := target, pstate := { s1.pstate with btype := 2#2 } }, none)
    | .retaa =>
      let target := authWithStateKey s .ia (readSp s) (readGpr64 s 30#5)
      Except.ok ({ s with pc := target, pstate := { s.pstate with btype := 0#2 } }, none)
    | .retab =>
      let target := authWithStateKey s .ib (readSp s) (readGpr64 s 30#5)
      Except.ok ({ s with pc := target, pstate := { s.pstate with btype := 0#2 } }, none)
    | .svc imm16 =>
      Except.error (mkFault .ecSvc64 (BitVec.zeroExtend 25 imm16) 0#64 pc4)
    | .hvc imm16 =>
      Except.error (mkFault .ecHvc64 (BitVec.zeroExtend 25 imm16) 0#64 pc4)
    | .smc imm16 =>
      Except.error (mkFault .ecSmc64 (BitVec.zeroExtend 25 imm16) 0#64 pc4)
    | .brk imm16 =>
      Except.error (mkFault .ecBrk64 (BitVec.zeroExtend 25 imm16) 0#64 s.pc)
    | .hlt imm16 =>
      Except.error (mkFault .ecUnknown (BitVec.zeroExtend 25 imm16) 0#64 s.pc)
    | .eret => execEret s none
    | .eretaa => execEret s (some .ia)
    | .eretab => execEret s (some .ib)
    | .pacia rd rn =>
      let res := signWithStateKey s .ia (readGprOrSp64 s rn) (readGpr64 s rd)
      Except.ok ({ writeGpr64 s rd res with pc := pc4 }, none)
    | .pacib rd rn =>
      let res := signWithStateKey s .ib (readGprOrSp64 s rn) (readGpr64 s rd)
      Except.ok ({ writeGpr64 s rd res with pc := pc4 }, none)
    | .pacda rd rn =>
      let res := signWithStateKey s .da (readGprOrSp64 s rn) (readGpr64 s rd)
      Except.ok ({ writeGpr64 s rd res with pc := pc4 }, none)
    | .pacdb rd rn =>
      let res := signWithStateKey s .db (readGprOrSp64 s rn) (readGpr64 s rd)
      Except.ok ({ writeGpr64 s rd res with pc := pc4 }, none)
    | .paciza rd =>
      let res := signWithStateKey s .ia 0#64 (readGpr64 s rd)
      Except.ok ({ writeGpr64 s rd res with pc := pc4 }, none)
    | .pacizb rd =>
      let res := signWithStateKey s .ib 0#64 (readGpr64 s rd)
      Except.ok ({ writeGpr64 s rd res with pc := pc4 }, none)
    | .paciasp =>
      let res := signWithStateKey s .ia (readSp s) (readGpr64 s 30#5)
      Except.ok ({ writeGpr64 s 30#5 res with pc := pc4 }, none)
    | .pacibsp =>
      let res := signWithStateKey s .ib (readSp s) (readGpr64 s 30#5)
      Except.ok ({ writeGpr64 s 30#5 res with pc := pc4 }, none)
    | .autia rd rn =>
      let res := authWithStateKey s .ia (readGprOrSp64 s rn) (readGpr64 s rd)
      Except.ok ({ writeGpr64 s rd res with pc := pc4 }, none)
    | .autib rd rn =>
      let res := authWithStateKey s .ib (readGprOrSp64 s rn) (readGpr64 s rd)
      Except.ok ({ writeGpr64 s rd res with pc := pc4 }, none)
    | .autda rd rn =>
      let res := authWithStateKey s .da (readGprOrSp64 s rn) (readGpr64 s rd)
      Except.ok ({ writeGpr64 s rd res with pc := pc4 }, none)
    | .autdb rd rn =>
      let res := authWithStateKey s .db (readGprOrSp64 s rn) (readGpr64 s rd)
      Except.ok ({ writeGpr64 s rd res with pc := pc4 }, none)
    | .autiza rd =>
      let res := authWithStateKey s .ia 0#64 (readGpr64 s rd)
      Except.ok ({ writeGpr64 s rd res with pc := pc4 }, none)
    | .autizb rd =>
      let res := authWithStateKey s .ib 0#64 (readGpr64 s rd)
      Except.ok ({ writeGpr64 s rd res with pc := pc4 }, none)
    | .autiasp =>
      let res := authWithStateKey s .ia (readSp s) (readGpr64 s 30#5)
      Except.ok ({ writeGpr64 s 30#5 res with pc := pc4 }, none)
    | .autibsp =>
      let res := authWithStateKey s .ib (readSp s) (readGpr64 s 30#5)
      Except.ok ({ writeGpr64 s 30#5 res with pc := pc4 }, none)
    | .xpaci rd =>
      Except.ok ({ writeGpr64 s rd (stripPac (readGpr64 s rd)) with pc := pc4 }, none)
    | .xpacd rd =>
      Except.ok ({ writeGpr64 s rd (stripPac (readGpr64 s rd)) with pc := pc4 }, none)
    | .bti kind =>
      if btiCompatible kind s.pstate.btype then
        Except.ok ({ s with pc := pc4, pstate := { s.pstate with btype := 0#2 } }, none)
      else
        Except.error (mkFault .ecBti (BitVec.zeroExtend 25 s.pstate.btype) s.pc s.pc)
    | .mrs rt reg =>
      if s.pstate.el.toNat < reg.minEL.toNat then
        Except.error (mkFault .ecSysReg (sysRegIss true reg rt) 0#64 s.pc)
      else if !isAllocatedSysReg reg || isWriteOnlySysReg reg then
        Except.error (mkFault .ecSysReg (sysRegIss true reg rt) 0#64 s.pc)
      else
        let val := readSysRegArch s reg
        Except.ok ({ writeGpr64 s rt val with pc := pc4 }, none)
    | .msrReg reg rt =>
      if s.pstate.el.toNat < reg.minEL.toNat then
        Except.error (mkFault .ecSysReg (sysRegIss false reg rt) 0#64 s.pc)
      else if !isAllocatedSysReg reg || !canWriteSysRegAtEl s.pstate.el reg then
        Except.error (mkFault .ecSysReg (sysRegIss false reg rt) 0#64 s.pc)
      else
        let val := readGpr64 s rt
        Except.ok ({ writeSysRegArch s reg val with pc := pc4 }, none)
    | .msrImm field imm4 =>
      let uma := (readSysReg s SysRegId.SCTLR_EL1).getLsbD 9
      let allowed :=
        s.pstate.el.toNat ≥ field.minEL.toNat ||
        (uma && (field == .daifSet || field == .daifClr))
      if allowed then
        Except.ok ({ s with pc := pc4, pstate := applyMsrImm s.pstate field imm4 }, none)
      else
        let (op1, op2) := field.toOp1Op2
        let iss := sysRegIss false { op0 := 0#2, op1 := op1, crn := 4#4, crm := imm4, op2 := op2 } 31#5
        Except.error (mkFault .ecSysReg iss 0#64 s.pc)
    | .dmb domain kind =>
      Except.ok ({ s with pc := pc4 }, some (.barrier false domain kind))
    | .dsb domain kind =>
      Except.ok ({ s with pc := pc4 }, some (.barrier true domain kind))
    | .isb =>
      Except.ok ({ s with pc := pc4 }, some .instSyncBarrier)
    | .sb =>
      Except.ok ({ s with pc := pc4 }, some .specBarrier)
    | .csdb =>
      Except.ok ({ s with pc := pc4 }, some .csdbBarrier)
    | .ssbb =>
      Except.ok ({ s with pc := pc4 }, some .ssbbBarrier)
    | .pssbb =>
      Except.ok ({ s with pc := pc4 }, some .pssbbBarrier)
    | .clrbhb =>
      Except.ok ({ s with pc := pc4 }, some .clearBranchHistory)
    | .nop =>
      Except.ok ({ s with pc := pc4 }, none)
    | .yieldHint =>
      Except.ok ({ s with pc := pc4 }, some .hintYield)
    | .wfe =>
      Except.ok ({ s with pc := pc4, waiting := true }, some .hintWfe)
    | .wfi =>
      Except.ok ({ s with pc := pc4, waiting := true }, some .hintWfi)
    | .sev =>
      Except.ok ({ s with pc := pc4 }, some .hintSev)
    | .sevl =>
      Except.ok ({ s with pc := pc4 }, some .hintSevl)
    | .sys op =>
      if s.pstate.el.toNat ≥ (sysOpMinEL op).toNat then
        Except.ok ({ s with pc := pc4 }, some (sysOpToEvent s op))
      else
        Except.error (mkFault .ecSysReg 0#25 0#64 s.pc)

private theorem bv32_eq_of_and_ne {w m p c : BitVec 32}
    (h1 : w &&& m = p) (h2 : (c &&& m) ≠ p) : (w == c) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  apply h2
  rw [← heq, h1]

private theorem bv32_mask_ne {w m1 p1 m2 p2 : BitVec 32}
    (h1 : w &&& m1 = p1) (h2 : (p1 &&& m2) ≠ (p2 &&& m1)) :
    ((w &&& m2) == p2) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  apply h2
  have := congrArg (fun x => x &&& m1) heq
  rw [BitVec.and_assoc, BitVec.and_comm m2 m1, ← BitVec.and_assoc, h1] at this
  exact this

private theorem bv_getLsbD_ge {n : Nat} (x : BitVec n) (i : Nat) (h : n ≤ i) :
    x.getLsbD i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))

private theorem bv1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have h : b.toNat < 2 := b.isLt
  by_cases h0 : b.toNat = 0
  · left; apply BitVec.eq_of_toNat_eq; exact h0
  · right; apply BitVec.eq_of_toNat_eq; simp [show b.toNat = 1 by omega]

private theorem bv2_cases (b : BitVec 2) :
    b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by
  have h : b.toNat < 4 := b.isLt
  by_cases h0 : b.toNat = 0
  · left; apply BitVec.eq_of_toNat_eq; exact h0
  · by_cases h1 : b.toNat = 1
    · right; left; apply BitVec.eq_of_toNat_eq; exact h1
    · by_cases h2 : b.toNat = 2
      · right; right; left; apply BitVec.eq_of_toNat_eq; exact h2
      · right; right; right; apply BitVec.eq_of_toNat_eq; simp [show b.toNat = 3 by omega]

private theorem bv32_mask_eq_of_bits (w mask pat : BitVec 32)
    (h : ∀ k : Nat, k < 32 → (w.getLsbD k && mask.getLsbD k) = pat.getLsbD k) :
    w &&& mask = pat := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simpa [BitVec.getLsbD_and] using h k hk

private theorem extract_zero_ext_26 (imm : BitVec 26) (op : BitVec 32)
    (hop : ∀ k : Fin 26, op.getLsbD k.val = false) :
    BitVec.extractLsb' 0 26 (op ||| BitVec.zeroExtend 32 imm) = imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hz : op.getLsbD i = false := hop ⟨i, hi⟩
  have h32 : i < 32 := by omega
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    show decide (i < 26) = true from by simp [hi], Bool.true_and, Nat.zero_add,
    show decide (i < 32) = true from by simp [h32]]
  rw [hz, Bool.false_or]

private theorem top8_b (imm : BitVec 26) :
    (BitVec.extractLsb' 24 8 (0x14000000#32 ||| BitVec.zeroExtend 32 imm)).toNat = 0x14 ∨
    (BitVec.extractLsb' 24 8 (0x14000000#32 ||| BitVec.zeroExtend 32 imm)).toNat = 0x15 ∨
    (BitVec.extractLsb' 24 8 (0x14000000#32 ||| BitVec.zeroExtend 32 imm)).toNat = 0x16 ∨
    (BitVec.extractLsb' 24 8 (0x14000000#32 ||| BitVec.zeroExtend 32 imm)).toNat = 0x17 := by
  have heq : BitVec.extractLsb' 24 8 (0x14000000#32 ||| BitVec.zeroExtend 32 imm) =
      0x14#8 ||| BitVec.zeroExtend 8 (BitVec.extractLsb' 24 2 imm) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hconst : ∀ k : Fin 8, (0x14000000#32 : BitVec 32).getLsbD (24 + k.val) = (0x14#8 : BitVec 8).getLsbD k.val := by decide
    have hc := hconst ⟨i, hi⟩
    have h32 : 24 + i < 32 := by omega
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      show decide (i < 8) = true from by simp [hi], Bool.true_and,
      show decide (24 + i < 32) = true from by simp [h32]]
    rw [hc]
    by_cases h2 : i < 2
    · simp [h2]
    · simp [h2, bv_getLsbD_ge imm (24 + i) (by omega)]
  rw [heq]
  rcases bv2_cases (BitVec.extractLsb' 24 2 imm) with h | h | h | h <;> rw [h] <;> decide

private theorem top8_bl (imm : BitVec 26) :
    (BitVec.extractLsb' 24 8 (0x94000000#32 ||| BitVec.zeroExtend 32 imm)).toNat = 0x94 ∨
    (BitVec.extractLsb' 24 8 (0x94000000#32 ||| BitVec.zeroExtend 32 imm)).toNat = 0x95 ∨
    (BitVec.extractLsb' 24 8 (0x94000000#32 ||| BitVec.zeroExtend 32 imm)).toNat = 0x96 ∨
    (BitVec.extractLsb' 24 8 (0x94000000#32 ||| BitVec.zeroExtend 32 imm)).toNat = 0x97 := by
  have heq : BitVec.extractLsb' 24 8 (0x94000000#32 ||| BitVec.zeroExtend 32 imm) =
      0x94#8 ||| BitVec.zeroExtend 8 (BitVec.extractLsb' 24 2 imm) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hconst : ∀ k : Fin 8, (0x94000000#32 : BitVec 32).getLsbD (24 + k.val) = (0x94#8 : BitVec 8).getLsbD k.val := by decide
    have hc := hconst ⟨i, hi⟩
    have h32 : 24 + i < 32 := by omega
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      show decide (i < 8) = true from by simp [hi], Bool.true_and,
      show decide (24 + i < 32) = true from by simp [h32]]
    rw [hc]
    by_cases h2 : i < 2
    · simp [h2]
    · simp [h2, bv_getLsbD_ge imm (24 + i) (by omega)]
  rw [heq]
  rcases bv2_cases (BitVec.extractLsb' 24 2 imm) with h | h | h | h <;> rw [h] <;> decide

theorem el0_mrs_el1_sysreg_faults (s : ArchState) (rt : GprIdx) (reg : SysRegId)
    (hil : s.pstate.il = false)
    (hel : s.pstate.el = .el0)
    (hmin : reg.minEL = .el1) :
    execBranchSys (.mrs rt reg) s =
      Except.error (mkFault .ecSysReg (sysRegIss true reg rt) 0#64 s.pc) := by
  simp [execBranchSys, checkIllegalState, hil, hel, hmin, ExceptionLevel.toNat]

theorem el0_msr_el1_sysreg_faults (s : ArchState) (rt : GprIdx) (reg : SysRegId)
    (hil : s.pstate.il = false)
    (hel : s.pstate.el = .el0)
    (hmin : reg.minEL = .el1) :
    execBranchSys (.msrReg reg rt) s =
      Except.error (mkFault .ecSysReg (sysRegIss false reg rt) 0#64 s.pc) := by
  simp [execBranchSys, checkIllegalState, hil, hel, hmin, ExceptionLevel.toNat]

theorem el1_mrs_el2_sysreg_faults (s : ArchState) (rt : GprIdx) (reg : SysRegId)
    (hil : s.pstate.il = false)
    (hel : s.pstate.el = .el1)
    (hmin : reg.minEL = .el2) :
    execBranchSys (.mrs rt reg) s =
      Except.error (mkFault .ecSysReg (sysRegIss true reg rt) 0#64 s.pc) := by
  simp [execBranchSys, checkIllegalState, hil, hel, hmin, ExceptionLevel.toNat]

theorem eret_never_escalates_el (s s' : ArchState) (ev : Option SysEvent)
    (pacKey : Option PacKey)
    (h : execEret s pacKey = Except.ok (s', ev)) :
    s'.pstate.el.toNat ≤ s.pstate.el.toNat := by
  unfold execEret at h
  cases hel : s.pstate.el with
  | el0 => simp [hel] at h
  | el1 =>
    simp [hel] at h
    split at h
    · cases h; simp
    · rename_i hok
      cases h
      have hnot : ¬((setPStateBits (readSysReg s SysRegId.SPSR_EL1)).el.toNat > ExceptionLevel.el1.toNat) := by
        intro hgt
        simp [hgt] at hok
      exact Nat.le_of_not_lt hnot
  | el2 =>
    simp [hel] at h
    split at h
    · cases h; simp
    · rename_i hok
      cases h
      have hnot : ¬((setPStateBits (readSysReg s SysRegId.SPSR_EL2)).el.toNat > ExceptionLevel.el2.toNat) := by
        intro hgt
        simp [hgt] at hok
      exact Nat.le_of_not_lt hnot
  | el3 =>
    simp [hel] at h
    split at h
    · cases h; simp
    · rename_i hok
      cases h
      have hnot : ¬((setPStateBits (readSysReg s spsrEl3Id)).el.toNat > ExceptionLevel.el3.toNat) := by
        intro hgt
        simp [hgt] at hok
      exact Nat.le_of_not_lt hnot

theorem eret_illegal_target_sets_il (s : ArchState)
    (hil : s.pstate.il = false)
    (hel : s.pstate.el = .el1)
    (htgt : (setPStateBits (readSysReg s SysRegId.SPSR_EL1)).el.toNat > ExceptionLevel.el1.toNat) :
    ∃ s', execBranchSys .eret s = Except.ok (s', none) ∧
      s'.pstate.il = true ∧ s'.pstate.el = .el1 := by
  refine ⟨{ s with
    pc := readSysReg s SysRegId.ELR_EL1
    pstate := { setPStateBits (readSysReg s SysRegId.SPSR_EL1) with
      el := s.pstate.el
      spSel := s.pstate.spSel
      il := true }
    excl := ExclusiveMonitor.clear
    waiting := false }, ?_, rfl, hel⟩
  simp [execBranchSys, checkIllegalState, hil, execEret, hel, htgt]

theorem bl_saves_return_addr (s : ArchState) (imm26 : BitVec 26)
    (hil : s.pstate.il = false) :
    ∃ s', execBranchSys (.bl imm26) s = Except.ok (s', none) ∧
      readGpr64 s' 30#5 = s.pc + 4#64 ∧
      s'.pc = s.pc + (BitVec.signExtend 64 imm26 <<< 2) := by
  refine ⟨{ writeGpr64 s 30#5 (s.pc + 4#64) with
    pc := s.pc + (BitVec.signExtend 64 imm26 <<< 2) }, ?_, ?_, rfl⟩
  · simp [execBranchSys, checkIllegalState, hil]
  · change readGpr64 (writeGpr64 s 30#5 (s.pc + 4#64)) 30#5 = s.pc + 4#64
    exact readGpr64_write_same s 30#5 (s.pc + 4#64) (by decide)

theorem b_updates_pc (s : ArchState) (imm26 : BitVec 26)
    (hil : s.pstate.il = false) :
    execBranchSys (.b imm26) s =
      Except.ok ({ s with pc := s.pc + (BitVec.signExtend 64 imm26 <<< 2) }, none) := by
  simp [execBranchSys, checkIllegalState, hil]

theorem bti_j_rejects_blr (s : ArchState)
    (hil : s.pstate.il = false)
    (hbtype : s.pstate.btype = 2#2) :
    execBranchSys (.bti .j) s =
      Except.error (mkFault .ecBti 2#25 s.pc s.pc) := by
  simp [execBranchSys, checkIllegalState, hil, hbtype, btiCompatible]

theorem bti_c_accepts_blr (s : ArchState)
    (hil : s.pstate.il = false)
    (hbtype : s.pstate.btype = 2#2) :
    execBranchSys (.bti .c) s =
      Except.ok ({ s with pc := s.pc + 4#64, pstate := { s.pstate with btype := 0#2 } }, none) := by
  simp [execBranchSys, checkIllegalState, hil, hbtype, btiCompatible]

theorem bti_c_accepts_br_x16 (s : ArchState)
    (hil : s.pstate.il = false) :
    ∃ s1 s2,
      execBranchSys (.br 16#5) s = Except.ok (s1, none) ∧
      execBranchSys (.bti .c) s1 = Except.ok (s2, none) ∧
      s1.pstate.btype = 1#2 ∧
      s2.pstate.btype = 0#2 := by
  let s1 : ArchState := { s with pc := readGpr64 s 16#5, pstate := { s.pstate with btype := 1#2 } }
  let s2 : ArchState := { s1 with pc := s1.pc + 4#64, pstate := { s1.pstate with btype := 0#2 } }
  refine ⟨s1, s2, ?_, ?_, rfl, rfl⟩
  · simp [execBranchSys, checkIllegalState, hil, brTargetBtype, s1]
  · simp [execBranchSys, checkIllegalState, hil, btiCompatible, s1, s2]

theorem bti_c_rejects_br_x8 (s : ArchState)
    (hil : s.pstate.il = false) :
    ∃ s1,
      execBranchSys (.br 8#5) s = Except.ok (s1, none) ∧
      s1.pstate.btype = 3#2 ∧
      execBranchSys (.bti .c) s1 = Except.error (mkFault .ecBti 3#25 s1.pc s1.pc) := by
  let s1 : ArchState := { s with pc := readGpr64 s 8#5, pstate := { s.pstate with btype := 3#2 } }
  refine ⟨s1, ?_, rfl, ?_⟩
  · simp [execBranchSys, checkIllegalState, hil, brTargetBtype, s1]
  · simp [execBranchSys, checkIllegalState, hil, btiCompatible, s1]

theorem bti_jc_accepts_all (btype : BitVec 2) :
    btiCompatible .jc btype = true := rfl

theorem bti_none_rejects_nonzero (btype : BitVec 2) (h : btype ≠ 0#2) :
    btiCompatible .none btype = false := by
  simp [btiCompatible, h]

theorem br_ret_clears_btype (s : ArchState) (rn : GprIdx)
    (hil : s.pstate.il = false) :
    execBranchSys (.ret rn) s =
      Except.ok ({ s with pc := readGpr64 s rn, pstate := { s.pstate with btype := 0#2 } }, none) := by
  simp [execBranchSys, checkIllegalState, hil]

theorem stripPac_signPac (keyLo keyHi modifier ptr : BitVec 64) :
    stripPac (signPac keyLo keyHi modifier ptr) = stripPac ptr := by
  have hbit55 : (signPac keyLo keyHi modifier ptr).getLsbD 55 = ptr.getLsbD 55 := by
    have hsp : ∀ p : BitVec 64, (stripPac p).getLsbD 55 = p.getLsbD 55 := by
      intro p
      unfold stripPac
      cases hb : p.getLsbD 55
      · rw [ite_eq_right (by decide), BitVec.getLsbD_append, ite_eq_right (by omega)]; decide
      · rw [ite_eq_left rfl, BitVec.getLsbD_append, ite_eq_right (by omega)]; decide
    unfold signPac computePacTag
    simp only [BitVec.getLsbD_append, show ¬(55 < 48) by omega, ↓reduceIte,
      show 55 - 48 = 7 by omega, show ¬(7 < 7) by omega, show 7 - 7 = 0 by omega,
      show (0 : Nat) < 1 by omega]
    have hss : (stripPac (stripPac ptr)).getLsbD 55 = ptr.getLsbD 55 := by
      rw [hsp, hsp]
    change (if (stripPac (stripPac ptr)).getLsbD 55 then 1#1 else 0#1).getLsbD 0 = ptr.getLsbD 55
    rw [hss]
    cases ptr.getLsbD 55 <;> decide
  have hlo : BitVec.extractLsb' 0 48 (signPac keyLo keyHi modifier ptr) =
      BitVec.extractLsb' 0 48 ptr := by
    unfold signPac stripPac
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show decide (i < 48) = true from by simp [hi], Bool.true_and, Nat.zero_add]
    rw [ite_eq_left hi, ite_eq_left hi]
  unfold stripPac
  rw [hbit55, hlo]

theorem pac_auth_roundtrip_ia (keyLo keyHi modifier ptr : BitVec 64) :
    authPac .ia keyLo keyHi modifier (signPac keyLo keyHi modifier ptr) = stripPac ptr := by
  unfold authPac
  rw [stripPac_signPac]
  have htag : BitVec.extractLsb' 48 16 (signPac keyLo keyHi modifier ptr) =
      computePacTag keyLo keyHi modifier (stripPac ptr) := by
    unfold signPac
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show decide (i < 16) = true from by simp [hi], Bool.true_and]
    rw [ite_eq_right (by omega)]
    congr 1
    omega
  rw [htag]
  simp

theorem pac_auth_roundtrip_ib (keyLo keyHi modifier ptr : BitVec 64) :
    authPac .ib keyLo keyHi modifier (signPac keyLo keyHi modifier ptr) = stripPac ptr := by
  unfold authPac
  rw [stripPac_signPac]
  have htag : BitVec.extractLsb' 48 16 (signPac keyLo keyHi modifier ptr) =
      computePacTag keyLo keyHi modifier (stripPac ptr) := by
    unfold signPac
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show decide (i < 16) = true from by simp [hi], Bool.true_and]
    rw [ite_eq_right (by omega)]
    congr 1
    omega
  rw [htag]
  simp

theorem corruptPac_ne_stripPac (key : PacKey) (ptr : BitVec 64) :
    corruptPac key (stripPac ptr) ≠ stripPac ptr := by
  intro heq
  have hslice := congrArg (fun x : BitVec 64 => BitVec.extractLsb' 53 2 x) heq
  have hcor : BitVec.extractLsb' 53 2 (corruptPac key (stripPac ptr)) = pacErrCode key := by
    unfold corruptPac
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(53 + i < 53) by omega, ↓reduceIte,
      show 53 + i - 53 = i by omega, hi, decide_true, Bool.true_and]
  have hstr : BitVec.extractLsb' 53 2 (stripPac ptr) =
      if ptr.getLsbD 55 then 3#2 else 0#2 := by
    unfold stripPac
    cases hb : ptr.getLsbD 55
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
        hi, decide_true, Bool.true_and,
        show ¬(53 + i < 48) by omega, ↓reduceIte, Bool.false_eq_true]
      have hc : i = 0 ∨ i = 1 := by omega
      rcases hc with rfl | rfl <;> decide
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
        hi, decide_true, Bool.true_and,
        show ¬(53 + i < 48) by omega, ↓reduceIte]
      have hc : i = 0 ∨ i = 1 := by omega
      rcases hc with rfl | rfl <;> decide
  rw [hcor, hstr] at hslice
  cases key <;> cases h : ptr.getLsbD 55 <;>
    simp only [pacErrCode, h, Bool.false_eq_true, ↓reduceIte] at hslice <;>
    cases hslice

theorem pac_wrong_key_corrupts (key : PacKey)
    (k1Lo k1Hi k2Lo k2Hi modifier ptr : BitVec 64)
    (hdiff : computePacTag k1Lo k1Hi modifier (stripPac ptr) ≠
      computePacTag k2Lo k2Hi modifier (stripPac ptr)) :
    authPac key k2Lo k2Hi modifier (signPac k1Lo k1Hi modifier ptr) =
      corruptPac key (stripPac ptr) ∧
    authPac key k2Lo k2Hi modifier (signPac k1Lo k1Hi modifier ptr) ≠ stripPac ptr := by
  have htag : BitVec.extractLsb' 48 16 (signPac k1Lo k1Hi modifier ptr) =
      computePacTag k1Lo k1Hi modifier (stripPac ptr) := by
    unfold signPac
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show decide (i < 16) = true from by simp [hi], Bool.true_and]
    rw [ite_eq_right (by omega)]
    congr 1
    omega
  have hres : authPac key k2Lo k2Hi modifier (signPac k1Lo k1Hi modifier ptr) =
      corruptPac key (stripPac ptr) := by
    unfold authPac
    rw [stripPac_signPac, htag]
    have hbeq : (computePacTag k1Lo k1Hi modifier (stripPac ptr) ==
        computePacTag k2Lo k2Hi modifier (stripPac ptr)) = false := by
      rw [beq_eq_false_iff_ne]
      exact hdiff
    simp [hbeq]
  exact ⟨hres, by rw [hres]; exact corruptPac_ne_stripPac key ptr⟩

theorem pac_wrong_key_corrupts_concrete :
    authPac .ia 0x2222222222222222#64 0#64 0#64
      (signPac 0x1111111111111111#64 0#64 0#64 0x0000000000401000#64) ≠
      0x0000000000401000#64 := by
  decide

theorem xpaci_strips_tag (s : ArchState) (rd : GprIdx)
    (hil : s.pstate.il = false) :
    execBranchSys (.xpaci rd) s =
      Except.ok ({ writeGpr64 s rd (stripPac (readGpr64 s rd)) with pc := s.pc + 4#64 }, none) := by
  simp [execBranchSys, checkIllegalState, hil]

private theorem tbz_word_fields (b5 : BitVec 1) (b40 : BitVec 5) (imm14 : BitVec 14) (rt : GprIdx) :
    let w := (if b5 == 1#1 then 0x80000000#32 else 0#32) ||| 0x36000000#32 |||
      (BitVec.zeroExtend 32 b40 <<< 19) ||| (BitVec.zeroExtend 32 imm14 <<< 5) |||
      BitVec.zeroExtend 32 rt
    ((BitVec.extractLsb' 24 8 w).toNat = 0x36 ∨ (BitVec.extractLsb' 24 8 w).toNat = 0xb6) ∧
    BitVec.extractLsb' 31 1 w = b5 ∧
    BitVec.extractLsb' 19 5 w = b40 ∧
    BitVec.extractLsb' 5 14 w = imm14 ∧
    BitVec.extractLsb' 0 5 w = rt := by
  dsimp only
  let w := (if b5 == 1#1 then 0x80000000#32 else 0#32) ||| 0x36000000#32 |||
    (BitVec.zeroExtend 32 b40 <<< 19) ||| (BitVec.zeroExtend 32 imm14 <<< 5) |||
    BitVec.zeroExtend 32 rt
  change ((BitVec.extractLsb' 24 8 w).toNat = 0x36 ∨ (BitVec.extractLsb' 24 8 w).toNat = 0xb6) ∧
    BitVec.extractLsb' 31 1 w = b5 ∧
    BitVec.extractLsb' 19 5 w = b40 ∧
    BitVec.extractLsb' 5 14 w = imm14 ∧
    BitVec.extractLsb' 0 5 w = rt
  have htop_const : ∀ k : Fin 8, (0x36000000#32 : BitVec 32).getLsbD (24 + k.val) = (0x36#8 : BitVec 8).getLsbD k.val := by decide
  have htop_const1 : ∀ k : Fin 8, (0xb6000000#32 : BitVec 32).getLsbD (24 + k.val) = (0xb6#8 : BitVec 8).getLsbD k.val := by decide
  have hz_b40 : ∀ k : Fin 5, (0x36000000#32 : BitVec 32).getLsbD (19 + k.val) = false ∧ (0xb6000000#32 : BitVec 32).getLsbD (19 + k.val) = false := by decide
  have hz_imm : ∀ k : Fin 14, (0x36000000#32 : BitVec 32).getLsbD (5 + k.val) = false ∧ (0xb6000000#32 : BitVec 32).getLsbD (5 + k.val) = false := by decide
  have hz_rt : ∀ k : Fin 5, (0x36000000#32 : BitVec 32).getLsbD k.val = false ∧ (0xb6000000#32 : BitVec 32).getLsbD k.val = false := by decide
  have hor0 : ((if b5 == 1#1 then 0x80000000#32 else 0#32) ||| 0x36000000#32) =
      if b5 == 1#1 then 0xb6000000#32 else 0x36000000#32 := by
    rcases bv1_cases b5 with h | h <;> rw [h] <;> decide
  have hw_eq : w = (if b5 == 1#1 then 0xb6000000#32 else 0x36000000#32) |||
      (BitVec.zeroExtend 32 b40 <<< 19) ||| (BitVec.zeroExtend 32 imm14 <<< 5) |||
      BitVec.zeroExtend 32 rt := by
    show ((if b5 == 1#1 then 0x80000000#32 else 0#32) ||| 0x36000000#32) ||| _ ||| _ ||| _ = _
    rw [hor0]
  have htop : (BitVec.extractLsb' 24 8 w).toNat = 0x36 ∨ (BitVec.extractLsb' 24 8 w).toNat = 0xb6 := by
    rcases bv1_cases b5 with hb | hb
    · left
      have he : BitVec.extractLsb' 24 8 w = 0x36#8 := by
        rw [hw_eq, hb]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth, show decide (i < 8) = true from by simp [hi], Bool.true_and,
          show decide (24 + i < 32) = true from by simp; omega,
          show decide (24 + i < 19) = false from by simp; omega,
          show decide (24 + i < 5) = false from by simp; omega,
          show (0#1 == 1#1) = false from rfl,
          bv_getLsbD_ge b40 (24 + i - 19) (by omega),
          bv_getLsbD_ge imm14 (24 + i - 5) (by omega),
          bv_getLsbD_ge rt (24 + i) (by omega)]
        simpa using htop_const ⟨i, hi⟩
      rw [he]; rfl
    · right
      have he : BitVec.extractLsb' 24 8 w = 0xb6#8 := by
        rw [hw_eq, hb]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth, show decide (i < 8) = true from by simp [hi], Bool.true_and,
          show decide (24 + i < 32) = true from by simp; omega,
          show decide (24 + i < 19) = false from by simp; omega,
          show decide (24 + i < 5) = false from by simp; omega,
          show (1#1 == 1#1) = true from rfl,
          bv_getLsbD_ge b40 (24 + i - 19) (by omega),
          bv_getLsbD_ge imm14 (24 + i - 5) (by omega),
          bv_getLsbD_ge rt (24 + i) (by omega)]
        simpa using htop_const1 ⟨i, hi⟩
      rw [he]; rfl
  have hb5 : BitVec.extractLsb' 31 1 w = b5 := by
    rw [hw_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h0 : i = 0 := by omega
    subst h0
    rcases bv1_cases b5 with hb | hb <;> rw [hb] <;> simp
  have hb40 : BitVec.extractLsb' 19 5 w = b40 := by
    rw [hw_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hz := hz_b40 ⟨i, hi⟩
    rcases bv1_cases b5 with hb | hb <;> rw [hb] <;>
      (simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, show decide (i < 5) = true from by simp [hi], Bool.true_and,
        show decide (19 + i < 32) = true from by simp; omega,
        show decide (19 + i < 19) = false from by simp,
        show decide (19 + i < 5) = false from by simp; omega,
        bv_getLsbD_ge imm14 (19 + i - 5) (by omega),
        bv_getLsbD_ge rt (19 + i) (by omega)]
       simp [hz.1, hz.2, show i < 32 by omega])
  have himm : BitVec.extractLsb' 5 14 w = imm14 := by
    rw [hw_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hz := hz_imm ⟨i, hi⟩
    rcases bv1_cases b5 with hb | hb <;> rw [hb] <;>
      (simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, show decide (i < 14) = true from by simp [hi], Bool.true_and,
        show decide (5 + i < 32) = true from by simp; omega,
        show decide (5 + i < 19) = true from by simp; omega,
        show decide (5 + i < 5) = false from by simp,
        bv_getLsbD_ge rt (5 + i) (by omega)]
       simp [hz.1, hz.2, show i < 32 by omega])
  have hrt : BitVec.extractLsb' 0 5 w = rt := by
    rw [hw_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hz := hz_rt ⟨i, hi⟩
    rcases bv1_cases b5 with hb | hb <;> rw [hb] <;>
      (simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, show decide (i < 5) = true from by simp [hi], Bool.true_and,
        show decide (i < 32) = true from by simp; omega,
        show decide (i < 19) = true from by simp; omega,
        Nat.zero_add]
       simp [hz.1, hz.2])
  exact ⟨htop, hb5, hb40, himm, hrt⟩

theorem tbz_bit_index_extract (b5 : BitVec 1) (b40 : BitVec 5) (imm14 : BitVec 14) (rt : GprIdx) :
    let w := (if b5 == 1#1 then 0x80000000#32 else 0#32) ||| 0x36000000#32 |||
      (BitVec.zeroExtend 32 b40 <<< 19) ||| (BitVec.zeroExtend 32 imm14 <<< 5) |||
      BitVec.zeroExtend 32 rt
    decodeBranchSys w = some (.tbz (b5 ++ b40) imm14 rt) := by
  dsimp only
  obtain ⟨htop, hb5, hb40, himm, hrt⟩ := tbz_word_fields b5 b40 imm14 rt
  unfold decodeBranchSys
  rcases htop with ht | ht <;> (rw [ht]; show some _ = some _; rw [hb5, hb40, himm, hrt])

theorem svc_raises_ecSvc64 (s : ArchState) (imm16 : BitVec 16)
    (hil : s.pstate.il = false) :
    execBranchSys (.svc imm16) s =
      Except.error (mkFault .ecSvc64 (BitVec.zeroExtend 25 imm16) 0#64 (s.pc + 4#64)) := by
  simp [execBranchSys, checkIllegalState, hil]

theorem hvc_raises_ecHvc64 (s : ArchState) (imm16 : BitVec 16)
    (hil : s.pstate.il = false) :
    execBranchSys (.hvc imm16) s =
      Except.error (mkFault .ecHvc64 (BitVec.zeroExtend 25 imm16) 0#64 (s.pc + 4#64)) := by
  simp [execBranchSys, checkIllegalState, hil]

theorem smc_raises_ecSmc64 (s : ArchState) (imm16 : BitVec 16)
    (hil : s.pstate.il = false) :
    execBranchSys (.smc imm16) s =
      Except.error (mkFault .ecSmc64 (BitVec.zeroExtend 25 imm16) 0#64 (s.pc + 4#64)) := by
  simp [execBranchSys, checkIllegalState, hil]

theorem brk_raises_ecBrk64 (s : ArchState) (imm16 : BitVec 16)
    (hil : s.pstate.il = false) :
    execBranchSys (.brk imm16) s =
      Except.error (mkFault .ecBrk64 (BitVec.zeroExtend 25 imm16) 0#64 s.pc) := by
  simp [execBranchSys, checkIllegalState, hil]

theorem hlt_raises_imm16_iss (s : ArchState) (imm16 : BitVec 16)
    (hil : s.pstate.il = false) :
    execBranchSys (.hlt imm16) s =
      Except.error (mkFault .ecUnknown (BitVec.zeroExtend 25 imm16) 0#64 s.pc) := by
  simp [execBranchSys, checkIllegalState, hil]

theorem illegal_state_faults (inst : BranchSysInst) (s : ArchState)
    (hil : s.pstate.il = true) :
    execBranchSys inst s = Except.error (mkFault .ecIllegalExec 0#25 s.pc s.pc) := by
  simp [execBranchSys, checkIllegalState, hil]

theorem decode_encode_nop : decodeBranchSys 0xd503201f#32 = some .nop ∧ encodeBranchSys .nop = some 0xd503201f#32 := by decide
theorem decode_encode_paciasp : decodeBranchSys 0xd503233f#32 = some .paciasp ∧ encodeBranchSys .paciasp = some 0xd503233f#32 := by decide
theorem decode_encode_retab : decodeBranchSys 0xd65f0fff#32 = some .retab ∧ encodeBranchSys .retab = some 0xd65f0fff#32 := by decide
theorem decode_encode_bti_c : decodeBranchSys 0xd503245f#32 = some (.bti .c) ∧ encodeBranchSys (.bti .c) = some 0xd503245f#32 := by decide
theorem decode_encode_clrbhb : decodeBranchSys 0xd50322df#32 = some .clrbhb ∧ encodeBranchSys .clrbhb = some 0xd50322df#32 := by decide
theorem decode_encode_isb : decodeBranchSys 0xd5033fdf#32 = some .isb ∧ encodeBranchSys .isb = some 0xd5033fdf#32 := by decide
theorem decode_encode_sb : decodeBranchSys 0xd50330ff#32 = some .sb ∧ encodeBranchSys .sb = some 0xd50330ff#32 := by decide
theorem decode_encode_csdb : decodeBranchSys 0xd503229f#32 = some .csdb ∧ encodeBranchSys .csdb = some 0xd503229f#32 := by decide
theorem decode_encode_ssbb : decodeBranchSys 0xd503309f#32 = some .ssbb ∧ encodeBranchSys .ssbb = some 0xd503309f#32 := by decide
theorem decode_encode_pssbb : decodeBranchSys 0xd503349f#32 = some .pssbb ∧ encodeBranchSys .pssbb = some 0xd503349f#32 := by decide
theorem decode_encode_eret : decodeBranchSys 0xd69f03e0#32 = some .eret ∧ encodeBranchSys .eret = some 0xd69f03e0#32 := by decide
theorem decode_encode_eretaa : decodeBranchSys 0xd69f0bff#32 = some .eretaa ∧ encodeBranchSys .eretaa = some 0xd69f0bff#32 := by decide
theorem decode_encode_eretab : decodeBranchSys 0xd69f0fff#32 = some .eretab ∧ encodeBranchSys .eretab = some 0xd69f0fff#32 := by decide

theorem decode_encode_mrs_sctlr :
    encodeBranchSys (.mrs 0#5 SysRegId.SCTLR_EL1) = some 0xd5381000#32 ∧
    decodeBranchSys 0xd5381000#32 = some (.mrs 0#5 SysRegId.SCTLR_EL1) := by decide

theorem decode_encode_tlbi_vmalle1is :
    encodeBranchSys (.sys (.tlbi 0#3 3#4 0#3 31#5)) = some 0xd508831f#32 ∧
    decodeBranchSys 0xd508831f#32 = some (.sys (.tlbi 0#3 3#4 0#3 31#5)) := by decide

theorem decode_encode_dc_civac :
    encodeBranchSys (.sys (.dc 3#3 14#4 1#3 0#5)) = some 0xd50b7e20#32 ∧
    decodeBranchSys 0xd50b7e20#32 = some (.sys (.dc 3#3 14#4 1#3 0#5)) := by decide

theorem decode_encode_ic_ialluis :
    encodeBranchSys (.sys (.ic 0#3 1#4 0#3 31#5)) = some 0xd508711f#32 ∧
    decodeBranchSys 0xd508711f#32 = some (.sys (.ic 0#3 1#4 0#3 31#5)) := by decide

theorem decode_encode_at_s1e1r :
    encodeBranchSys (.sys (.at 0#3 8#4 0#3 0#5)) = some 0xd5087800#32 ∧
    decodeBranchSys 0xd5087800#32 = some (.sys (.at 0#3 8#4 0#3 0#5)) := by decide

theorem decode_encode_dmb (dom : ShareDomain) (kind : BarrierKind) :
    match encodeBranchSys (.dmb dom kind) with
    | some w => decodeBranchSys w = some (.dmb dom kind)
    | none => False := by
  cases dom <;> cases kind <;> simp only [encodeBranchSys, encodeBarrierCrm, domainToBits, barrierKindToBits] <;> decide

theorem decode_encode_dsb (dom : ShareDomain) (kind : BarrierKind) :
    match encodeBranchSys (.dsb dom kind) with
    | some w => decodeBranchSys w = some (.dsb dom kind)
    | none => False := by
  cases dom <;> cases kind <;> simp only [encodeBranchSys, encodeBarrierCrm, domainToBits, barrierKindToBits] <;> decide

theorem decode_encode_b (imm26 : BitVec 26) :
    decodeBranchSys (0x14000000#32 ||| BitVec.zeroExtend 32 imm26) = some (.b imm26) := by
  have hext := extract_zero_ext_26 imm26 0x14000000#32 (by decide)
  unfold decodeBranchSys
  rcases top8_b imm26 with h | h | h | h <;> simp [h, hext]

theorem decode_encode_bl (imm26 : BitVec 26) :
    decodeBranchSys (0x94000000#32 ||| BitVec.zeroExtend 32 imm26) = some (.bl imm26) := by
  have hext := extract_zero_ext_26 imm26 0x94000000#32 (by decide)
  unfold decodeBranchSys
  rcases top8_bl imm26 with h | h | h | h <;> simp [h, hext]

theorem decode_encode_svc (imm16 : BitVec 16) :
    decodeBranchSys (0xd4000001#32 ||| (BitVec.zeroExtend 32 imm16 <<< 5)) = some (.svc imm16) := by
  let w := 0xd4000001#32 ||| (BitVec.zeroExtend 32 imm16 <<< 5)
  change decodeBranchSys w = some (.svc imm16)
  have htop : (BitVec.extractLsb' 24 8 w).toNat = 0xd4 := by
    have hc : ∀ k : Fin 8, (0xd4000001#32 : BitVec 32).getLsbD (24 + k.val) = (0xd4#8 : BitVec 8).getLsbD k.val := by decide
    have : BitVec.extractLsb' 24 8 w = 0xd4#8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        show decide (i < 8) = true from by simp [hi], Bool.true_and,
        show decide (24 + i < 32) = true from by simp; omega,
        show decide (24 + i < 5) = false from by simp; omega,
        bv_getLsbD_ge imm16 (24 + i - 5) (by omega)]
      simpa using hc ⟨i, hi⟩
    rw [this]; rfl
  have hm_z : ∀ k : Fin 32, 5 ≤ k.val → k.val < 21 → (0xffe0001f#32 : BitVec 32).getLsbD k.val = false ∧ (0xd4000001#32 : BitVec 32).getLsbD k.val = false := by decide
  have hm_o : ∀ k : Fin 32, (k.val < 5 ∨ 21 ≤ k.val) → (0xffe0001f#32 : BitVec 32).getLsbD k.val = true := by decide
  have hmask : w &&& 0xffe0001f#32 = 0xd4000001#32 := by
    apply bv32_mask_eq_of_bits
    intro k hk
    by_cases h5 : k < 5
    · simp only [w, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        show decide (k < 5) = true from by simp [h5], show decide (k < 32) = true from by simp [hk]]
      have ho : (0xffe0001f#32 : BitVec 32).getLsbD k = true := hm_o ⟨k, hk⟩ (Or.inl h5)
      simp [ho]
    · by_cases h21 : k < 21
      · have hz := hm_z ⟨k, hk⟩ (by dsimp; omega) (by dsimp; omega)
        simp [hz.1, hz.2]
      · simp only [w, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
          show decide (k < 5) = false from by simp [h5],
          show decide (k < 32) = true from by simp [hk],
          bv_getLsbD_ge imm16 (k - 5) (by omega)]
        have ho : (0xffe0001f#32 : BitVec 32).getLsbD k = true := hm_o ⟨k, hk⟩ (Or.inr (by dsimp; omega))
        simp [ho]
  have hz_imm : ∀ k : Fin 16, (0xd4000001#32 : BitVec 32).getLsbD (5 + k.val) = false := by decide
  have himm : BitVec.extractLsb' 5 16 w = imm16 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show decide (i < 16) = true from by simp [hi], Bool.true_and,
      show decide (5 + i < 32) = true from by simp; omega,
      show decide (5 + i < 5) = false from by simp]
    have hz : (0xd4000001#32 : BitVec 32).getLsbD (5 + i) = false := hz_imm ⟨i, hi⟩
    simp [hz, show i < 32 by omega]
  unfold decodeBranchSys decodeExcGroup
  rw [htop]
  simp [hmask, himm]

theorem decode_encode_brk (imm16 : BitVec 16) :
    decodeBranchSys (0xd4200000#32 ||| (BitVec.zeroExtend 32 imm16 <<< 5)) = some (.brk imm16) := by
  let w := 0xd4200000#32 ||| (BitVec.zeroExtend 32 imm16 <<< 5)
  change decodeBranchSys w = some (.brk imm16)
  have htop : (BitVec.extractLsb' 24 8 w).toNat = 0xd4 := by
    have hc : ∀ k : Fin 8, (0xd4200000#32 : BitVec 32).getLsbD (24 + k.val) = (0xd4#8 : BitVec 8).getLsbD k.val := by decide
    have : BitVec.extractLsb' 24 8 w = 0xd4#8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        show decide (i < 8) = true from by simp [hi], Bool.true_and,
        show decide (24 + i < 32) = true from by simp; omega,
        show decide (24 + i < 5) = false from by simp; omega,
        bv_getLsbD_ge imm16 (24 + i - 5) (by omega)]
      simpa using hc ⟨i, hi⟩
    rw [this]; rfl
  have hm_z : ∀ k : Fin 32, 5 ≤ k.val → k.val < 21 → (0xffe0001f#32 : BitVec 32).getLsbD k.val = false ∧ (0xd4200000#32 : BitVec 32).getLsbD k.val = false := by decide
  have hm_o : ∀ k : Fin 32, (k.val < 5 ∨ 21 ≤ k.val) → (0xffe0001f#32 : BitVec 32).getLsbD k.val = true := by decide
  have hmask : w &&& 0xffe0001f#32 = 0xd4200000#32 := by
    apply bv32_mask_eq_of_bits
    intro k hk
    by_cases h5 : k < 5
    · simp only [w, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        show decide (k < 5) = true from by simp [h5], show decide (k < 32) = true from by simp [hk]]
      have ho : (0xffe0001f#32 : BitVec 32).getLsbD k = true := hm_o ⟨k, hk⟩ (Or.inl h5)
      simp [ho]
    · by_cases h21 : k < 21
      · have hz := hm_z ⟨k, hk⟩ (by dsimp; omega) (by dsimp; omega)
        simp [hz.1, hz.2]
      · simp only [w, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
          show decide (k < 5) = false from by simp [h5],
          show decide (k < 32) = true from by simp [hk],
          bv_getLsbD_ge imm16 (k - 5) (by omega)]
        have ho : (0xffe0001f#32 : BitVec 32).getLsbD k = true := hm_o ⟨k, hk⟩ (Or.inr (by dsimp; omega))
        simp [ho]
  have hz_imm : ∀ k : Fin 16, (0xd4200000#32 : BitVec 32).getLsbD (5 + k.val) = false := by decide
  have himm : BitVec.extractLsb' 5 16 w = imm16 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show decide (i < 16) = true from by simp [hi], Bool.true_and,
      show decide (5 + i < 32) = true from by simp; omega,
      show decide (5 + i < 5) = false from by simp]
    have hz : (0xd4200000#32 : BitVec 32).getLsbD (5 + i) = false := hz_imm ⟨i, hi⟩
    simp [hz, show i < 32 by omega]
  unfold decodeBranchSys decodeExcGroup
  rw [htop]
  simp [hmask, himm]

theorem decode_encode_bCond (cond : Cond) (imm19 : BitVec 19) :
    decodeBranchSys (0x54000000#32 ||| (BitVec.zeroExtend 32 imm19 <<< 5) ||| BitVec.zeroExtend 32 cond.toBits) =
      some (.bCond cond imm19) := by
  let w := 0x54000000#32 ||| (BitVec.zeroExtend 32 imm19 <<< 5) ||| BitVec.zeroExtend 32 cond.toBits
  change decodeBranchSys w = some (.bCond cond imm19)
  have htop : (BitVec.extractLsb' 24 8 w).toNat = 0x54 := by
    have hc : ∀ k : Fin 8, (0x54000000#32 : BitVec 32).getLsbD (24 + k.val) = (0x54#8 : BitVec 8).getLsbD k.val := by decide
    have : BitVec.extractLsb' 24 8 w = 0x54#8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        show decide (i < 8) = true from by simp [hi], Bool.true_and,
        show decide (24 + i < 32) = true from by simp; omega,
        show decide (24 + i < 5) = false from by simp; omega,
        bv_getLsbD_ge imm19 (24 + i - 5) (by omega),
        bv_getLsbD_ge cond.toBits (24 + i) (by omega)]
      simpa using hc ⟨i, hi⟩
    rw [this]; rfl
  have hb4 : w.getLsbD 4 = false := by
    simp [w]
  have hz_c : ∀ k : Fin 4, (0x54000000#32 : BitVec 32).getLsbD k.val = false := by decide
  have hcond : BitVec.extractLsb' 0 4 w = cond.toBits := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show decide (i < 4) = true from by simp [hi], Bool.true_and,
      show decide (i < 32) = true from by simp; omega,
      show decide (i < 5) = true from by simp; omega,
      Nat.zero_add]
    simp [hz_c ⟨i, hi⟩]
  have hz_i : ∀ k : Fin 19, (0x54000000#32 : BitVec 32).getLsbD (5 + k.val) = false := by decide
  have himm : BitVec.extractLsb' 5 19 w = imm19 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show decide (i < 19) = true from by simp [hi], Bool.true_and,
      show decide (5 + i < 32) = true from by simp; omega,
      show decide (5 + i < 5) = false from by simp,
      bv_getLsbD_ge cond.toBits (5 + i) (by omega)]
    have hz : (0x54000000#32 : BitVec 32).getLsbD (5 + i) = false := hz_i ⟨i, hi⟩
    simp [hz, show i < 32 by omega]
  have hc : Cond.fromBits cond.toBits = cond := cond_roundtrip cond
  unfold decodeBranchSys
  rw [htop]
  dsimp only
  rw [hb4, hcond, himm, hc]
  rfl

theorem decode_encode_br (rn : GprIdx) :
    decodeBranchSys (0xd61f0000#32 ||| (BitVec.zeroExtend 32 rn <<< 5)) = some (.br rn) := by
  let w := 0xd61f0000#32 ||| (BitVec.zeroExtend 32 rn <<< 5)
  change decodeBranchSys w = some (.br rn)
  have htop : (BitVec.extractLsb' 24 8 w).toNat = 0xd6 := by
    have hc : ∀ k : Fin 8, (0xd61f0000#32 : BitVec 32).getLsbD (24 + k.val) = (0xd6#8 : BitVec 8).getLsbD k.val := by decide
    have : BitVec.extractLsb' 24 8 w = 0xd6#8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        show decide (i < 8) = true from by simp [hi], Bool.true_and,
        show decide (24 + i < 32) = true from by simp; omega,
        show decide (24 + i < 5) = false from by simp; omega,
        bv_getLsbD_ge rn (24 + i - 5) (by omega)]
      simpa using hc ⟨i, hi⟩
    rw [this]; rfl
  have hm_z : ∀ k : Fin 32, 5 ≤ k.val → k.val < 10 → (0xfffffc1f#32 : BitVec 32).getLsbD k.val = false ∧ (0xd61f0000#32 : BitVec 32).getLsbD k.val = false := by decide
  have hm_o : ∀ k : Fin 32, (k.val < 5 ∨ 10 ≤ k.val) → (0xfffffc1f#32 : BitVec 32).getLsbD k.val = true := by decide
  have hmask : w &&& 0xfffffc1f#32 = 0xd61f0000#32 := by
    apply bv32_mask_eq_of_bits
    intro k hk
    by_cases h5 : k < 5
    · simp only [w, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        show decide (k < 5) = true from by simp [h5], show decide (k < 32) = true from by simp [hk]]
      have ho : (0xfffffc1f#32 : BitVec 32).getLsbD k = true := hm_o ⟨k, hk⟩ (Or.inl h5)
      simp [ho]
    · by_cases h10 : k < 10
      · have hz := hm_z ⟨k, hk⟩ (by dsimp; omega) (by dsimp; omega)
        simp [hz.1, hz.2]
      · simp only [w, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
          show decide (k < 5) = false from by simp [h5],
          show decide (k < 32) = true from by simp [hk],
          bv_getLsbD_ge rn (k - 5) (by omega)]
        have ho : (0xfffffc1f#32 : BitVec 32).getLsbD k = true := hm_o ⟨k, hk⟩ (Or.inr (by dsimp; omega))
        simp [ho]
  have hz_rn : ∀ k : Fin 5, (0xd61f0000#32 : BitVec 32).getLsbD (5 + k.val) = false := by decide
  have hrn : BitVec.extractLsb' 5 5 w = rn := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show decide (i < 5) = true from by simp [hi], Bool.true_and,
      show decide (5 + i < 32) = true from by simp; omega,
      show decide (5 + i < 5) = false from by simp]
    have hz : (0xd61f0000#32 : BitVec 32).getLsbD (5 + i) = false := hz_rn ⟨i, hi⟩
    simp [hz, show i < 32 by omega]
  unfold decodeBranchSys decodeBranchRegGroup
  rw [htop]
  simp [hmask, hrn,
    bv32_eq_of_and_ne hmask (by decide : (0xd65f0bff#32 &&& 0xfffffc1f#32) ≠ 0xd61f0000#32),
    bv32_eq_of_and_ne hmask (by decide : (0xd65f0fff#32 &&& 0xfffffc1f#32) ≠ 0xd61f0000#32),
    bv32_eq_of_and_ne hmask (by decide : (0xd69f03e0#32 &&& 0xfffffc1f#32) ≠ 0xd61f0000#32),
    bv32_eq_of_and_ne hmask (by decide : (0xd69f0bff#32 &&& 0xfffffc1f#32) ≠ 0xd61f0000#32),
    bv32_eq_of_and_ne hmask (by decide : (0xd69f0fff#32 &&& 0xfffffc1f#32) ≠ 0xd61f0000#32)]

theorem decode_encode_pacia (rd rn : GprIdx) :
    decodeBranchSys (0xdac10000#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd) =
      some (.pacia rd rn) := by
  let w := 0xdac10000#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd
  change decodeBranchSys w = some (.pacia rd rn)
  have htop : (BitVec.extractLsb' 24 8 w).toNat = 0xda := by
    have hc : ∀ k : Fin 8, (0xdac10000#32 : BitVec 32).getLsbD (24 + k.val) = (0xda#8 : BitVec 8).getLsbD k.val := by decide
    have : BitVec.extractLsb' 24 8 w = 0xda#8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        show decide (i < 8) = true from by simp [hi], Bool.true_and,
        show decide (24 + i < 32) = true from by simp; omega,
        show decide (24 + i < 5) = false from by simp; omega,
        bv_getLsbD_ge rn (24 + i - 5) (by omega),
        bv_getLsbD_ge rd (24 + i) (by omega)]
      simpa using hc ⟨i, hi⟩
    rw [this]; rfl
  have hm_z : ∀ k : Fin 32, k.val < 10 → (0xfffffc00#32 : BitVec 32).getLsbD k.val = false ∧ (0xdac10000#32 : BitVec 32).getLsbD k.val = false := by decide
  have hm_o : ∀ k : Fin 32, 10 ≤ k.val → (0xfffffc00#32 : BitVec 32).getLsbD k.val = true := by decide
  have hmask : w &&& 0xfffffc00#32 = 0xdac10000#32 := by
    apply bv32_mask_eq_of_bits
    intro k hk
    by_cases h10 : k < 10
    · have hz := hm_z ⟨k, hk⟩ h10
      simp [hz.1, hz.2]
    · simp only [w, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        show decide (k < 5) = false from by simp; omega,
        show decide (k < 32) = true from by simp [hk],
        bv_getLsbD_ge rn (k - 5) (by omega),
        bv_getLsbD_ge rd k (by omega)]
      have ho : (0xfffffc00#32 : BitVec 32).getLsbD k = true := hm_o ⟨k, hk⟩ (by dsimp; omega)
      simp [ho]
  have hz_rd : ∀ k : Fin 5, (0xdac10000#32 : BitVec 32).getLsbD k.val = false := by decide
  have hz_rn : ∀ k : Fin 5, (0xdac10000#32 : BitVec 32).getLsbD (5 + k.val) = false := by decide
  have hrd : BitVec.extractLsb' 0 5 w = rd := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show decide (i < 5) = true from by simp [hi], Bool.true_and,
      show decide (i < 32) = true from by simp; omega,
      Nat.zero_add]
    simp [hz_rd ⟨i, hi⟩]
  have hrn : BitVec.extractLsb' 5 5 w = rn := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show decide (i < 5) = true from by simp [hi], Bool.true_and,
      show decide (5 + i < 32) = true from by simp; omega,
      show decide (5 + i < 5) = false from by simp,
      bv_getLsbD_ge rd (5 + i) (by omega)]
    have hz : (0xdac10000#32 : BitVec 32).getLsbD (5 + i) = false := hz_rn ⟨i, hi⟩
    simp [hz, show i < 32 by omega]
  unfold decodeBranchSys decodePacGroup
  rw [htop]
  simp [hmask, hrd, hrn]

theorem btiKind_roundtrip (k : BtiKind) :
    BtiKind.fromBits k.toBits = k := by
  cases k <;> rfl

theorem barrierCrm_roundtrip (dom : ShareDomain) (kind : BarrierKind) :
    decodeBarrierCrm (encodeBarrierCrm dom kind) = some (dom, kind) := by
  cases dom <;> cases kind <;> decide

theorem pstateField_roundtrip (f : PStateField) :
    let (op1, op2) := f.toOp1Op2
    PStateField.fromOp1Op2 op1 op2 = some f := by
  cases f <;> decide

theorem decodeSysGroup_rejects_unallocated_dc_and_tlbi :
    decodeBranchSys 0xd50b7380#32 = none ∧
    decodeBranchSys 0xd50b73a0#32 = none ∧
    decodeBranchSys 0xd50b73e0#32 = none ∧
    decodeBranchSys 0xd5087000#32 = none ∧
    decodeBranchSys 0xd50f7fe0#32 = none ∧
    decodeBranchSys 0xd5088000#32 = none ∧
    decodeBranchSys 0xd50f8fe0#32 = none := by
  decide

theorem decodeSysGroup_accepts_valid_dc_and_tlbi :
    decodeBranchSys 0xd50b7420#32 = some (.sys (.dc 3#3 4#4 1#3 0#5)) ∧
    decodeBranchSys 0xd50b7a20#32 = some (.sys (.dc 3#3 10#4 1#3 0#5)) ∧
    decodeBranchSys 0xd50b7b20#32 = some (.sys (.dc 3#3 11#4 1#3 0#5)) ∧
    decodeBranchSys 0xd50b7e20#32 = some (.sys (.dc 3#3 14#4 1#3 0#5)) ∧
    decodeBranchSys 0xd508831f#32 = some (.sys (.tlbi 0#3 3#4 0#3 31#5)) ∧
    decodeBranchSys 0xd5088320#32 = some (.sys (.tlbi 0#3 3#4 1#3 0#5)) ∧
    decodeBranchSys 0xd50c831f#32 = some (.sys (.tlbi 4#3 3#4 0#3 31#5)) ∧
    decodeBranchSys 0xd50e831f#32 = some (.sys (.tlbi 6#3 3#4 0#3 31#5)) := by
  decide

theorem msr_currentEL_faults_and_noop (s : ArchState) (rt : GprIdx)
    (hil : s.pstate.il = false)
    (hel : s.pstate.el = .el1) :
    execBranchSys (.msrReg SysRegId.CurrentEL rt) s =
      Except.error (mkFault .ecSysReg (sysRegIss false SysRegId.CurrentEL rt) 0#64 s.pc) ∧
    writeSysRegArch s SysRegId.CurrentEL 0x0c#64 = s := by
  constructor
  · simp [execBranchSys, checkIllegalState, hil, hel, canWriteSysRegAtEl, isReadOnlySysReg]
  · simp [writeSysRegArch, isReadOnlySysReg]

theorem spEl2_read_write_roundtrip (s : ArchState) (val : BitVec 64) :
    readSysRegArch (writeSysRegArch s spEl2Id val) spEl2Id = val := by
  have hro : isReadOnlySysReg spEl2Id = false := by decide
  simp [writeSysRegArch, readSysRegArch, hro]
  simp [spEl2Id, SysRegId.ofNats,
    SysRegId.DAIF, SysRegId.NZCV, SysRegId.SPSel, SysRegId.PAN, SysRegId.UAO,
    SysRegId.DIT, SysRegId.TCO, SysRegId.SSBS, SysRegId.SP_EL0, SysRegId.SP_EL1,
    SysRegId.CurrentEL]

theorem eret_illegal_updates_non_el_sp_fields (s : ArchState)
    (hel : s.pstate.el = .el1)
    (hspsr : readSysReg s SysRegId.SPSR_EL1 = 0x208#64) :
    ∃ s', execEret s none = Except.ok (s', none) ∧
      s'.pstate.il = true ∧ s'.pstate.el = .el1 ∧
      s'.pstate.spSel = s.pstate.spSel ∧ s'.pstate.d = true := by
  refine ⟨{ s with
    pc := readSysReg s SysRegId.ELR_EL1
    pstate := { setPStateBits 0x208#64 with
      el := s.pstate.el
      spSel := s.pstate.spSel
      il := true }
    excl := ExclusiveMonitor.clear
    waiting := false }, ?_, rfl, hel, rfl, by change (setPStateBits 0x208#64).d = true; decide⟩
  have hgt : (setPStateBits 0x208#64).el.toNat > ExceptionLevel.el1.toNat := by decide
  simp [execEret, hel, hspsr, hgt]

end Arm64