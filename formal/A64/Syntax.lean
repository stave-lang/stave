namespace A64

abbrev Reg := BitVec 5

namespace Reg

def zr : Reg := 31#5
def sp : Reg := 31#5
def lr : Reg := 30#5
def fp : Reg := 29#5

end Reg

inductive Width where
  | w
  | x
  deriving DecidableEq, Repr, Inhabited

namespace Width

def bits : Width → Nat
  | .w => 32
  | .x => 64

def sf : Width → BitVec 1
  | .w => 0#1
  | .x => 1#1

def ofSf (b : BitVec 1) : Width :=
  if b == 0#1 then .w else .x

end Width

inductive Cond where
  | eq | ne | hs | lo | mi | pl | vs | vc
  | hi | ls | ge | lt | gt | le | al | nv
  deriving DecidableEq, Repr, Inhabited

namespace Cond

def code : Cond → BitVec 4
  | .eq => 0#4  | .ne => 1#4  | .hs => 2#4  | .lo => 3#4
  | .mi => 4#4  | .pl => 5#4  | .vs => 6#4  | .vc => 7#4
  | .hi => 8#4  | .ls => 9#4  | .ge => 10#4 | .lt => 11#4
  | .gt => 12#4 | .le => 13#4 | .al => 14#4 | .nv => 15#4

def ofCode (c : BitVec 4) : Cond :=
  match c.toNat with
  | 0  => .eq | 1  => .ne | 2  => .hs | 3  => .lo
  | 4  => .mi | 5  => .pl | 6  => .vs | 7  => .vc
  | 8  => .hi | 9  => .ls | 10 => .ge | 11 => .lt
  | 12 => .gt | 13 => .le | 14 => .al | _  => .nv

def negate (c : Cond) : Cond :=
  ofCode (c.code ^^^ 1#4)

end Cond

inductive ShiftKind where
  | lsl
  | lsr
  | asr
  | ror
  deriving DecidableEq, Repr, Inhabited

namespace ShiftKind

def code : ShiftKind → BitVec 2
  | .lsl => 0#2
  | .lsr => 1#2
  | .asr => 2#2
  | .ror => 3#2

def ofCode (c : BitVec 2) : ShiftKind :=
  match c.toNat with
  | 0 => .lsl
  | 1 => .lsr
  | 2 => .asr
  | _ => .ror

end ShiftKind

inductive ExtendKind where
  | uxtb
  | uxth
  | uxtw
  | uxtx
  | sxtb
  | sxth
  | sxtw
  | sxtx
  deriving DecidableEq, Repr, Inhabited

namespace ExtendKind

def code : ExtendKind → BitVec 3
  | .uxtb => 0#3
  | .uxth => 1#3
  | .uxtw => 2#3
  | .uxtx => 3#3
  | .sxtb => 4#3
  | .sxth => 5#3
  | .sxtw => 6#3
  | .sxtx => 7#3

def ofCode (c : BitVec 3) : ExtendKind :=
  match c.toNat with
  | 0 => .uxtb
  | 1 => .uxth
  | 2 => .uxtw
  | 3 => .uxtx
  | 4 => .sxtb
  | 5 => .sxth
  | 6 => .sxtw
  | _ => .sxtx

end ExtendKind

inductive AddSubOp where
  | add
  | adds
  | sub
  | subs
  deriving DecidableEq, Repr, Inhabited

namespace AddSubOp

def code : AddSubOp → BitVec 2
  | .add  => 0#2
  | .adds => 1#2
  | .sub  => 2#2
  | .subs => 3#2

def ofCode (c : BitVec 2) : AddSubOp :=
  match c.toNat with
  | 0 => .add
  | 1 => .adds
  | 2 => .sub
  | _ => .subs

def setsFlags : AddSubOp → Bool
  | .adds | .subs => true
  | .add  | .sub  => false

end AddSubOp

inductive LogicOp where
  | and_
  | orr
  | eor
  | ands
  | bic
  | orn
  | eon
  | bics
  deriving DecidableEq, Repr, Inhabited

namespace LogicOp

def bits : LogicOp → BitVec 2 × BitVec 1
  | .and_ => (0#2, 0#1)
  | .orr  => (1#2, 0#1)
  | .eor  => (2#2, 0#1)
  | .ands => (3#2, 0#1)
  | .bic  => (0#2, 1#1)
  | .orn  => (1#2, 1#1)
  | .eon  => (2#2, 1#1)
  | .bics => (3#2, 1#1)

def ofBits (opc : BitVec 2) (n : BitVec 1) : LogicOp :=
  match opc.toNat, n.toNat with
  | 0, 0 => .and_
  | 1, 0 => .orr
  | 2, 0 => .eor
  | 3, 0 => .ands
  | 0, _ => .bic
  | 1, _ => .orn
  | 2, _ => .eon
  | _, _ => .bics

def setsFlags : LogicOp → Bool
  | .ands | .bics => true
  | _             => false

end LogicOp

inductive MoveWideOp where
  | movn
  | movz
  | movk
  deriving DecidableEq, Repr, Inhabited

inductive BitfieldOp where
  | sbfm
  | bfm
  | ubfm
  deriving DecidableEq, Repr, Inhabited

inductive CondSelOp where
  | csel
  | csinc
  | csinv
  | csneg
  deriving DecidableEq, Repr, Inhabited

inductive BitOp where
  | rbit
  | rev16
  | rev32
  | rev64
  | clz
  deriving DecidableEq, Repr, Inhabited

inductive MemWidth where
  | b
  | h
  | w
  | x
  deriving DecidableEq, Repr, Inhabited

namespace MemWidth

def sizeCode : MemWidth → BitVec 2
  | .b => 0#2
  | .h => 1#2
  | .w => 2#2
  | .x => 3#2

def ofSizeCode (c : BitVec 2) : MemWidth :=
  match c.toNat with
  | 0 => .b
  | 1 => .h
  | 2 => .w
  | _ => .x

def scale : MemWidth → Nat
  | .b => 0
  | .h => 1
  | .w => 2
  | .x => 3

def bytes : MemWidth → Nat
  | .b => 1
  | .h => 2
  | .w => 4
  | .x => 8

def toWidth : MemWidth → Width
  | .x => .x
  | _  => .w

end MemWidth

inductive AddrMode where
  | unsignedOff (base : Reg) (imm12 : BitVec 12)
  | unscaledOff (base : Reg) (imm9 : BitVec 9)
  | preIdx (base : Reg) (imm9 : BitVec 9)
  | postIdx (base : Reg) (imm9 : BitVec 9)
  | regOff (base : Reg) (index : Reg) (ext : ExtendKind) (scaled : Bool)
  deriving DecidableEq, Repr, Inhabited

inductive PairAddrMode where
  | off (base : Reg) (imm7 : BitVec 7)
  | preIdx (base : Reg) (imm7 : BitVec 7)
  | postIdx (base : Reg) (imm7 : BitVec 7)
  deriving DecidableEq, Repr, Inhabited

inductive MemOrder where
  | none
  | acquire
  | release
  | acqRel
  deriving DecidableEq, Repr, Inhabited

inductive LseOp where
  | ldadd
  | ldclr
  | ldeor
  | ldset
  | swp
  deriving DecidableEq, Repr, Inhabited

inductive BarrierKind where
  | dmb (crm : BitVec 4)
  | dsb (crm : BitVec 4)
  | isb (crm : BitVec 4)
  | csdb
  | sb
  | ssbb
  | pssbb
  deriving DecidableEq, Repr, Inhabited

inductive HintKind where
  | nop
  | yield
  | wfe
  | wfi
  | sev
  | sevl
  deriving DecidableEq, Repr, Inhabited

inductive PacKind where
  | bti (target : BitVec 2)
  | paciasp
  | autiasp
  | xpaci (rd : Reg)
  deriving DecidableEq, Repr, Inhabited

inductive CacheOpKind where
  | dc
  | ic
  deriving DecidableEq, Repr, Inhabited

inductive SysReg where
  | tpidr_el0
  | tpidrro_el0
  | tpidr_el1
  | ctr_el0
  | dczid_el0
  | cntfrq_el0
  | cntpct_el0
  | cntvct_el0
  | cntkctl_el1
  | cntp_tval_el0
  | cntp_ctl_el0
  | cntp_cval_el0
  | cntv_tval_el0
  | cntv_ctl_el0
  | cntv_cval_el0
  | nzcv
  | daif
  | currentel
  | spsel
  | sp_el0
  | sp_el1
  | midr_el1
  | mpidr_el1
  | id_aa64pfr0_el1
  | id_aa64pfr1_el1
  | id_aa64mmfr0_el1
  | id_aa64mmfr1_el1
  | id_aa64isar0_el1
  | id_aa64isar1_el1
  | sctlr_el1
  | cpacr_el1
  | ttbr0_el1
  | ttbr1_el1
  | tcr_el1
  | mair_el1
  | vbar_el1
  | esr_el1
  | far_el1
  | elr_el1
  | spsr_el1
  | hcr_el2
  | elr_el2
  | spsr_el2
  | cnthctl_el2
  | cntvoff_el2
  | cptr_el2
  | mdcr_el2
  | hstr_el2
  | vmpidr_el2
  | vpidr_el2
  | icc_sre_el2
  | scr_el3
  | elr_el3
  | spsr_el3
  | cptr_el3
  | mdcr_el3
  | other (op0 : BitVec 1) (op1 : BitVec 3) (crn : BitVec 4) (crm : BitVec 4) (op2 : BitVec 3)
  deriving DecidableEq, Repr, Inhabited

namespace SysReg

def toEnc : SysReg → BitVec 1 × BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3
  | .tpidr_el0        => (1#1, 3#3, 13#4, 0#4, 2#3)
  | .tpidrro_el0      => (1#1, 3#3, 13#4, 0#4, 3#3)
  | .tpidr_el1        => (1#1, 0#3, 13#4, 0#4, 4#3)
  | .ctr_el0          => (1#1, 3#3, 0#4, 0#4, 1#3)
  | .dczid_el0        => (1#1, 3#3, 0#4, 0#4, 7#3)
  | .cntfrq_el0       => (1#1, 3#3, 14#4, 0#4, 0#3)
  | .cntpct_el0       => (1#1, 3#3, 14#4, 0#4, 1#3)
  | .cntvct_el0       => (1#1, 3#3, 14#4, 0#4, 2#3)
  | .cntkctl_el1      => (1#1, 0#3, 14#4, 1#4, 0#3)
  | .cntp_tval_el0    => (1#1, 3#3, 14#4, 2#4, 0#3)
  | .cntp_ctl_el0     => (1#1, 3#3, 14#4, 2#4, 1#3)
  | .cntp_cval_el0    => (1#1, 3#3, 14#4, 2#4, 2#3)
  | .cntv_tval_el0    => (1#1, 3#3, 14#4, 3#4, 0#3)
  | .cntv_ctl_el0     => (1#1, 3#3, 14#4, 3#4, 1#3)
  | .cntv_cval_el0    => (1#1, 3#3, 14#4, 3#4, 2#3)
  | .nzcv             => (1#1, 3#3, 4#4, 2#4, 0#3)
  | .daif             => (1#1, 3#3, 4#4, 2#4, 1#3)
  | .currentel        => (1#1, 0#3, 4#4, 2#4, 2#3)
  | .spsel            => (1#1, 0#3, 4#4, 2#4, 0#3)
  | .sp_el0           => (1#1, 0#3, 4#4, 1#4, 0#3)
  | .sp_el1           => (1#1, 4#3, 4#4, 1#4, 0#3)
  | .midr_el1         => (1#1, 0#3, 0#4, 0#4, 0#3)
  | .mpidr_el1        => (1#1, 0#3, 0#4, 0#4, 5#3)
  | .id_aa64pfr0_el1  => (1#1, 0#3, 0#4, 4#4, 0#3)
  | .id_aa64pfr1_el1  => (1#1, 0#3, 0#4, 4#4, 1#3)
  | .id_aa64mmfr0_el1 => (1#1, 0#3, 0#4, 7#4, 0#3)
  | .id_aa64mmfr1_el1 => (1#1, 0#3, 0#4, 7#4, 1#3)
  | .id_aa64isar0_el1 => (1#1, 0#3, 0#4, 6#4, 0#3)
  | .id_aa64isar1_el1 => (1#1, 0#3, 0#4, 6#4, 1#3)
  | .sctlr_el1        => (1#1, 0#3, 1#4, 0#4, 0#3)
  | .cpacr_el1        => (1#1, 0#3, 1#4, 0#4, 2#3)
  | .ttbr0_el1        => (1#1, 0#3, 2#4, 0#4, 0#3)
  | .ttbr1_el1        => (1#1, 0#3, 2#4, 0#4, 1#3)
  | .tcr_el1          => (1#1, 0#3, 2#4, 0#4, 2#3)
  | .mair_el1         => (1#1, 0#3, 10#4, 2#4, 0#3)
  | .vbar_el1         => (1#1, 0#3, 12#4, 0#4, 0#3)
  | .esr_el1          => (1#1, 0#3, 5#4, 2#4, 0#3)
  | .far_el1          => (1#1, 0#3, 6#4, 0#4, 0#3)
  | .elr_el1          => (1#1, 0#3, 4#4, 0#4, 1#3)
  | .spsr_el1         => (1#1, 0#3, 4#4, 0#4, 0#3)
  | .hcr_el2          => (1#1, 4#3, 1#4, 1#4, 0#3)
  | .elr_el2          => (1#1, 4#3, 4#4, 0#4, 1#3)
  | .spsr_el2         => (1#1, 4#3, 4#4, 0#4, 0#3)
  | .cnthctl_el2      => (1#1, 4#3, 14#4, 1#4, 0#3)
  | .cntvoff_el2      => (1#1, 4#3, 14#4, 0#4, 3#3)
  | .cptr_el2         => (1#1, 4#3, 1#4, 1#4, 2#3)
  | .mdcr_el2         => (1#1, 4#3, 1#4, 1#4, 1#3)
  | .hstr_el2         => (1#1, 4#3, 1#4, 1#4, 3#3)
  | .vmpidr_el2       => (1#1, 4#3, 0#4, 0#4, 5#3)
  | .vpidr_el2        => (1#1, 4#3, 0#4, 0#4, 0#3)
  | .icc_sre_el2      => (1#1, 4#3, 12#4, 9#4, 5#3)
  | .scr_el3          => (1#1, 6#3, 1#4, 1#4, 0#3)
  | .elr_el3          => (1#1, 6#3, 4#4, 0#4, 1#3)
  | .spsr_el3         => (1#1, 6#3, 4#4, 0#4, 0#3)
  | .cptr_el3         => (1#1, 6#3, 1#4, 1#4, 2#3)
  | .mdcr_el3         => (1#1, 6#3, 1#4, 3#4, 1#3)
  | .other op0 op1 crn crm op2 => (op0, op1, crn, crm, op2)

def ofEnc (op0 : BitVec 1) (op1 : BitVec 3) (crn : BitVec 4) (crm : BitVec 4) (op2 : BitVec 3) : SysReg :=
  match op0, op1, crn, crm, op2 with
  | 1#1, 3#3, 13#4, 0#4, 2#3 => .tpidr_el0
  | 1#1, 3#3, 13#4, 0#4, 3#3 => .tpidrro_el0
  | 1#1, 0#3, 13#4, 0#4, 4#3 => .tpidr_el1
  | 1#1, 3#3, 0#4, 0#4, 1#3  => .ctr_el0
  | 1#1, 3#3, 0#4, 0#4, 7#3  => .dczid_el0
  | 1#1, 3#3, 14#4, 0#4, 0#3 => .cntfrq_el0
  | 1#1, 3#3, 14#4, 0#4, 1#3 => .cntpct_el0
  | 1#1, 3#3, 14#4, 0#4, 2#3 => .cntvct_el0
  | 1#1, 0#3, 14#4, 1#4, 0#3 => .cntkctl_el1
  | 1#1, 3#3, 14#4, 2#4, 0#3 => .cntp_tval_el0
  | 1#1, 3#3, 14#4, 2#4, 1#3 => .cntp_ctl_el0
  | 1#1, 3#3, 14#4, 2#4, 2#3 => .cntp_cval_el0
  | 1#1, 3#3, 14#4, 3#4, 0#3 => .cntv_tval_el0
  | 1#1, 3#3, 14#4, 3#4, 1#3 => .cntv_ctl_el0
  | 1#1, 3#3, 14#4, 3#4, 2#3 => .cntv_cval_el0
  | 1#1, 3#3, 4#4, 2#4, 0#3  => .nzcv
  | 1#1, 3#3, 4#4, 2#4, 1#3  => .daif
  | 1#1, 0#3, 4#4, 2#4, 2#3  => .currentel
  | 1#1, 0#3, 4#4, 2#4, 0#3  => .spsel
  | 1#1, 0#3, 4#4, 1#4, 0#3  => .sp_el0
  | 1#1, 4#3, 4#4, 1#4, 0#3  => .sp_el1
  | 1#1, 0#3, 0#4, 0#4, 0#3  => .midr_el1
  | 1#1, 0#3, 0#4, 0#4, 5#3  => .mpidr_el1
  | 1#1, 0#3, 0#4, 4#4, 0#3  => .id_aa64pfr0_el1
  | 1#1, 0#3, 0#4, 4#4, 1#3  => .id_aa64pfr1_el1
  | 1#1, 0#3, 0#4, 7#4, 0#3  => .id_aa64mmfr0_el1
  | 1#1, 0#3, 0#4, 7#4, 1#3  => .id_aa64mmfr1_el1
  | 1#1, 0#3, 0#4, 6#4, 0#3  => .id_aa64isar0_el1
  | 1#1, 0#3, 0#4, 6#4, 1#3  => .id_aa64isar1_el1
  | 1#1, 0#3, 1#4, 0#4, 0#3  => .sctlr_el1
  | 1#1, 0#3, 1#4, 0#4, 2#3  => .cpacr_el1
  | 1#1, 0#3, 2#4, 0#4, 0#3  => .ttbr0_el1
  | 1#1, 0#3, 2#4, 0#4, 1#3  => .ttbr1_el1
  | 1#1, 0#3, 2#4, 0#4, 2#3  => .tcr_el1
  | 1#1, 0#3, 10#4, 2#4, 0#3 => .mair_el1
  | 1#1, 0#3, 12#4, 0#4, 0#3 => .vbar_el1
  | 1#1, 0#3, 5#4, 2#4, 0#3  => .esr_el1
  | 1#1, 0#3, 6#4, 0#4, 0#3  => .far_el1
  | 1#1, 0#3, 4#4, 0#4, 1#3  => .elr_el1
  | 1#1, 0#3, 4#4, 0#4, 0#3  => .spsr_el1
  | 1#1, 4#3, 1#4, 1#4, 0#3  => .hcr_el2
  | 1#1, 4#3, 4#4, 0#4, 1#3  => .elr_el2
  | 1#1, 4#3, 4#4, 0#4, 0#3  => .spsr_el2
  | 1#1, 4#3, 14#4, 1#4, 0#3 => .cnthctl_el2
  | 1#1, 4#3, 14#4, 0#4, 3#3 => .cntvoff_el2
  | 1#1, 4#3, 1#4, 1#4, 2#3  => .cptr_el2
  | 1#1, 4#3, 1#4, 1#4, 1#3  => .mdcr_el2
  | 1#1, 4#3, 1#4, 1#4, 3#3  => .hstr_el2
  | 1#1, 4#3, 0#4, 0#4, 5#3  => .vmpidr_el2
  | 1#1, 4#3, 0#4, 0#4, 0#3  => .vpidr_el2
  | 1#1, 4#3, 12#4, 9#4, 5#3 => .icc_sre_el2
  | 1#1, 6#3, 1#4, 1#4, 0#3  => .scr_el3
  | 1#1, 6#3, 4#4, 0#4, 1#3  => .elr_el3
  | 1#1, 6#3, 4#4, 0#4, 0#3  => .spsr_el3
  | 1#1, 6#3, 1#4, 1#4, 2#3  => .cptr_el3
  | 1#1, 6#3, 1#4, 3#4, 1#3  => .mdcr_el3
  | o0, o1, cn, cm, o2       => .other o0 o1 cn cm o2

def isCanonical : SysReg → Bool
  | .other o0 o1 cn cm o2 =>
    match ofEnc o0 o1 cn cm o2 with
    | .other _ _ _ _ _ => true
    | _                => false
  | _ => true

end SysReg

inductive Instr where
  | movWide (op : MoveWideOp) (wd : Width) (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2)
  | addSubImm (op : AddSubOp) (wd : Width) (rd : Reg) (rn : Reg) (imm12 : BitVec 12) (sh : Bool)
  | addSubReg (op : AddSubOp) (wd : Width) (rd : Reg) (rn : Reg) (rm : Reg) (shift : ShiftKind) (imm6 : BitVec 6)
  | addSubExt (op : AddSubOp) (wd : Width) (rd : Reg) (rn : Reg) (rm : Reg) (ext : ExtendKind) (imm3 : BitVec 3)
  | logicImm (op : LogicOp) (wd : Width) (rd : Reg) (rn : Reg) (n : BitVec 1) (immr : BitVec 6) (imms : BitVec 6)
  | logicReg (op : LogicOp) (wd : Width) (rd : Reg) (rn : Reg) (rm : Reg) (shift : ShiftKind) (imm6 : BitVec 6)
  | bitfield (op : BitfieldOp) (wd : Width) (rd : Reg) (rn : Reg) (n : BitVec 1) (immr : BitVec 6) (imms : BitVec 6)
  | extr (wd : Width) (rd : Reg) (rn : Reg) (rm : Reg) (n : BitVec 1) (imms : BitVec 6)
  | shiftReg (op : ShiftKind) (wd : Width) (rd : Reg) (rn : Reg) (rm : Reg)
  | madd (wd : Width) (rd : Reg) (rn : Reg) (rm : Reg) (ra : Reg)
  | msub (wd : Width) (rd : Reg) (rn : Reg) (rm : Reg) (ra : Reg)
  | smaddl (rd : Reg) (rn : Reg) (rm : Reg) (ra : Reg)
  | smsubl (rd : Reg) (rn : Reg) (rm : Reg) (ra : Reg)
  | umaddl (rd : Reg) (rn : Reg) (rm : Reg) (ra : Reg)
  | umsubl (rd : Reg) (rn : Reg) (rm : Reg) (ra : Reg)
  | smulh (rd : Reg) (rn : Reg) (rm : Reg)
  | umulh (rd : Reg) (rn : Reg) (rm : Reg)
  | udiv (wd : Width) (rd : Reg) (rn : Reg) (rm : Reg)
  | sdiv (wd : Width) (rd : Reg) (rn : Reg) (rm : Reg)
  | bitOp (op : BitOp) (wd : Width) (rd : Reg) (rn : Reg)
  | condSel (op : CondSelOp) (wd : Width) (rd : Reg) (rn : Reg) (rm : Reg) (cond : Cond)
  | condCmpReg (isSub : Bool) (wd : Width) (rn : Reg) (rm : Reg) (nzcv : BitVec 4) (cond : Cond)
  | condCmpImm (isSub : Bool) (wd : Width) (rn : Reg) (imm5 : BitVec 5) (nzcv : BitVec 4) (cond : Cond)
  | b (imm26 : BitVec 26)
  | bl (imm26 : BitVec 26)
  | bCond (cond : Cond) (imm19 : BitVec 19)
  | cbz (wd : Width) (rt : Reg) (imm19 : BitVec 19)
  | cbnz (wd : Width) (rt : Reg) (imm19 : BitVec 19)
  | tbz (rt : Reg) (bit : BitVec 6) (imm14 : BitVec 14)
  | tbnz (rt : Reg) (bit : BitVec 6) (imm14 : BitVec 14)
  | br (rn : Reg)
  | blr (rn : Reg)
  | ret (rn : Reg)
  | adr (rd : Reg) (imm21 : BitVec 21)
  | adrp (rd : Reg) (imm21 : BitVec 21)
  | ldrLit (wd : Width) (rt : Reg) (imm19 : BitVec 19)
  | ldrswLit (rt : Reg) (imm19 : BitVec 19)
  | ldr (mw : MemWidth) (rt : Reg) (addr : AddrMode)
  | ldrs (mw : MemWidth) (wd : Width) (rt : Reg) (addr : AddrMode)
  | str (mw : MemWidth) (rt : Reg) (addr : AddrMode)
  | ldp (wd : Width) (rt1 : Reg) (rt2 : Reg) (addr : PairAddrMode)
  | stp (wd : Width) (rt1 : Reg) (rt2 : Reg) (addr : PairAddrMode)
  | prfm (op : BitVec 5) (addr : AddrMode)
  | ldar (mw : MemWidth) (rt : Reg) (rn : Reg)
  | stlr (mw : MemWidth) (rt : Reg) (rn : Reg)
  | ldaxr (mw : MemWidth) (rt : Reg) (rn : Reg)
  | stlxr (mw : MemWidth) (rs : Reg) (rt : Reg) (rn : Reg)
  | clrex (imm4 : BitVec 4)
  | lse (op : LseOp) (mw : MemWidth) (order : MemOrder) (rs : Reg) (rt : Reg) (rn : Reg)
  | cas (mw : MemWidth) (order : MemOrder) (rs : Reg) (rt : Reg) (rn : Reg)
  | barrier (kind : BarrierKind)
  | hint (kind : HintKind)
  | pac (kind : PacKind)
  | mrs (rt : Reg) (reg : SysReg)
  | msr (reg : SysReg) (rt : Reg)
  | msrImm (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3)
  | cacheOp (kind : CacheOpKind) (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (rt : Reg)
  | tlbOp (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (rt : Reg)
  | svc (imm16 : BitVec 16)
  | hvc (imm16 : BitVec 16)
  | smc (imm16 : BitVec 16)
  | brk (imm16 : BitVec 16)
  | eret
  | udf (imm16 : BitVec 16)
  deriving DecidableEq, Repr

end A64
