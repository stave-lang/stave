import Arm64.Base

namespace Arm64

inductive AccessSize where
  | b8
  | h16
  | w32
  | x64
  deriving DecidableEq, Repr

namespace AccessSize

def toBits : AccessSize → BitVec 2
  | .b8 => 0#2
  | .h16 => 1#2
  | .w32 => 2#2
  | .x64 => 3#2

def fromBits (b : BitVec 2) : AccessSize :=
  match b.toNat with
  | 0 => .b8
  | 1 => .h16
  | 2 => .w32
  | _ => .x64

def bytes : AccessSize → Nat
  | .b8 => 1
  | .h16 => 2
  | .w32 => 4
  | .x64 => 8

def bits : AccessSize → Nat
  | .b8 => 8
  | .h16 => 16
  | .w32 => 32
  | .x64 => 64

def scale : AccessSize → Nat
  | .b8 => 0
  | .h16 => 1
  | .w32 => 2
  | .x64 => 3

end AccessSize

inductive FpAccessSize where
  | b8
  | h16
  | s32
  | d64
  | q128
  deriving DecidableEq, Repr

namespace FpAccessSize

def bytes : FpAccessSize → Nat
  | .b8 => 1
  | .h16 => 2
  | .s32 => 4
  | .d64 => 8
  | .q128 => 16

def scale : FpAccessSize → Nat
  | .b8 => 0
  | .h16 => 1
  | .s32 => 2
  | .d64 => 3
  | .q128 => 4

def toSizeOpc : FpAccessSize → BitVec 2 × BitVec 1
  | .b8 => (0#2, 0#1)
  | .h16 => (1#2, 0#1)
  | .s32 => (2#2, 0#1)
  | .d64 => (3#2, 0#1)
  | .q128 => (0#2, 1#1)

def fromSizeOpc (sz : BitVec 2) (opc1 : BitVec 1) : Option FpAccessSize :=
  if opc1 == 1#1 then
    if sz == 0#2 then some .q128 else none
  else
    match sz.toNat with
    | 0 => some .b8
    | 1 => some .h16
    | 2 => some .s32
    | _ => some .d64

end FpAccessSize

inductive MemOrdering where
  | relaxed
  | acq
  | rel
  | acqrel
  deriving DecidableEq, Repr

namespace MemOrdering

def isAcquire : MemOrdering → Bool
  | .acq | .acqrel => true
  | .relaxed | .rel => false

def isRelease : MemOrdering → Bool
  | .rel | .acqrel => true
  | .relaxed | .acq => false

def toAR : MemOrdering → BitVec 1 × BitVec 1
  | .relaxed => (0#1, 0#1)
  | .rel => (0#1, 1#1)
  | .acq => (1#1, 0#1)
  | .acqrel => (1#1, 1#1)

def fromAR (a r : BitVec 1) : MemOrdering :=
  match a.toNat, r.toNat with
  | 0, 0 => .relaxed
  | 0, _ => .rel
  | _, 0 => .acq
  | _, _ => .acqrel

end MemOrdering

inductive AtomicOp where
  | add
  | clr
  | eor
  | set
  | smax
  | smin
  | umax
  | umin
  deriving DecidableEq, Repr

namespace AtomicOp

def toBits : AtomicOp → BitVec 3
  | .add => 0#3
  | .clr => 1#3
  | .eor => 2#3
  | .set => 3#3
  | .smax => 4#3
  | .smin => 5#3
  | .umax => 6#3
  | .umin => 7#3

def fromBits (b : BitVec 3) : AtomicOp :=
  match b.toNat with
  | 0 => .add
  | 1 => .clr
  | 2 => .eor
  | 3 => .set
  | 4 => .smax
  | 5 => .smin
  | 6 => .umax
  | _ => .umin

end AtomicOp

inductive AddrMode where
  | uimm (imm12 : BitVec 12)
  | unscaled (imm9 : BitVec 9)
  | preIndex (imm9 : BitVec 9)
  | postIndex (imm9 : BitVec 9)
  | regOffset (rm : GprIdx) (ext : ExtendType) (shift : Bool)
  deriving DecidableEq, Repr

inductive PairAddrMode where
  | signedOffset (imm7 : BitVec 7)
  | preIndex (imm7 : BitVec 7)
  | postIndex (imm7 : BitVec 7)
  deriving DecidableEq, Repr

inductive PairWidth where
  | w32
  | x64
  | sw64
  deriving DecidableEq, Repr

namespace PairWidth

def elemBytes : PairWidth → Nat
  | .w32 => 4
  | .x64 => 8
  | .sw64 => 4

def scale : PairWidth → Nat
  | .w32 => 2
  | .x64 => 3
  | .sw64 => 2

def toOpc : PairWidth → BitVec 2
  | .w32 => 0#2
  | .sw64 => 1#2
  | .x64 => 2#2

def fromOpc (opc : BitVec 2) : Option PairWidth :=
  match opc.toNat with
  | 0 => some .w32
  | 1 => some .sw64
  | 2 => some .x64
  | _ => none

end PairWidth

inductive FpPairWidth where
  | s32
  | d64
  | q128
  deriving DecidableEq, Repr

namespace FpPairWidth

def elemBytes : FpPairWidth → Nat
  | .s32 => 4
  | .d64 => 8
  | .q128 => 16

def scale : FpPairWidth → Nat
  | .s32 => 2
  | .d64 => 3
  | .q128 => 4

def toOpc : FpPairWidth → BitVec 2
  | .s32 => 0#2
  | .d64 => 1#2
  | .q128 => 2#2

def fromOpc (opc : BitVec 2) : Option FpPairWidth :=
  match opc.toNat with
  | 0 => some .s32
  | 1 => some .d64
  | 2 => some .q128
  | _ => none

end FpPairWidth

inductive LiteralKind where
  | w32
  | x64
  | sw64
  | s32
  | d64
  | q128
  | prfm
  deriving DecidableEq, Repr

inductive LoadStoreInst where
  | ldstReg (isLoad : Bool) (signed : Bool) (target64 : Bool)
      (size : AccessSize) (rt rn : GprIdx) (mode : AddrMode)
  | ldrLit (kind : LiteralKind) (rt : BitVec 5) (imm19 : BitVec 19)
  | ldtr (signed : Bool) (target64 : Bool) (size : AccessSize)
      (rt rn : GprIdx) (imm9 : BitVec 9)
  | sttr (size : AccessSize) (rt rn : GprIdx) (imm9 : BitVec 9)
  | ldnp (width : PairWidth) (rt rt2 rn : GprIdx) (imm7 : BitVec 7)
  | stnp (width : PairWidth) (rt rt2 rn : GprIdx) (imm7 : BitVec 7)
  | ldnpFp (width : FpPairWidth) (rt rt2 : VecIdx) (rn : GprIdx) (imm7 : BitVec 7)
  | stnpFp (width : FpPairWidth) (rt rt2 : VecIdx) (rn : GprIdx) (imm7 : BitVec 7)
  | ldp (width : PairWidth) (rt rt2 rn : GprIdx) (mode : PairAddrMode)
  | stp (width : PairWidth) (rt rt2 rn : GprIdx) (mode : PairAddrMode)
  | ldar (size : AccessSize) (rt rn : GprIdx)
  | stlr (size : AccessSize) (rt rn : GprIdx)
  | ldapr (size : AccessSize) (rt rn : GprIdx)
  | ldapur (signed : Bool) (target64 : Bool) (size : AccessSize)
      (rt rn : GprIdx) (imm9 : BitVec 9)
  | stlur (size : AccessSize) (rt rn : GprIdx) (imm9 : BitVec 9)
  | ldxr (acq : Bool) (size : AccessSize) (rt rn : GprIdx)
  | stxr (rel : Bool) (size : AccessSize) (ws wt rn : GprIdx)
  | ldxp (acq : Bool) (is64 : Bool) (rt rt2 rn : GprIdx)
  | stxp (rel : Bool) (is64 : Bool) (ws wt wt2 rn : GprIdx)
  | clrex (crm : BitVec 4)
  | ldAtomic (op : AtomicOp) (ord : MemOrdering) (size : AccessSize)
      (rs rt rn : GprIdx)
  | swp (ord : MemOrdering) (size : AccessSize) (rs rt rn : GprIdx)
  | cas (ord : MemOrdering) (size : AccessSize) (rs rt rn : GprIdx)
  | casp (ord : MemOrdering) (is64 : Bool) (rs rt rn : GprIdx)
  | ldrFp (size : FpAccessSize) (rt : VecIdx) (rn : GprIdx) (mode : AddrMode)
  | strFp (size : FpAccessSize) (rt : VecIdx) (rn : GprIdx) (mode : AddrMode)
  | ldpFp (width : FpPairWidth) (rt rt2 : VecIdx) (rn : GprIdx) (mode : PairAddrMode)
  | stpFp (width : FpPairWidth) (rt rt2 : VecIdx) (rn : GprIdx) (mode : PairAddrMode)
  deriving DecidableEq, Repr

structure MemBus where
  read : ArchState → BitVec 64 → Nat → Bool → Bool → Except Fault (BitVec 128 × ArchState)
  write : ArchState → BitVec 64 → Nat → BitVec 128 → Bool → Bool → Except Fault ArchState
  isUnpriv : Bool := false
  isAcquire : Bool := false
  isRelease : Bool := false

def readMemLe (m : MemMap) (addr : BitVec 64) (sizeBytes : Nat) : BitVec 128 :=
  match sizeBytes with
  | 1 => BitVec.zeroExtend 128 (m.readByte addr)
  | 2 => BitVec.zeroExtend 128 (m.readLe16 addr)
  | 4 => BitVec.zeroExtend 128 (m.readLe32 addr)
  | 8 => BitVec.zeroExtend 128 (m.readLe64 addr)
  | 16 => m.readLe64 (addr + 8#64) ++ m.readLe64 addr
  | _ => 0#128

def writeMemLe (m : MemMap) (addr : BitVec 64) (sizeBytes : Nat) (val : BitVec 128) : MemMap :=
  match sizeBytes with
  | 1 => m.writeByte addr (BitVec.extractLsb' 0 8 val)
  | 2 => m.writeLe16 addr (BitVec.extractLsb' 0 16 val)
  | 4 => m.writeLe32 addr (BitVec.extractLsb' 0 32 val)
  | 8 => m.writeLe64 addr (BitVec.extractLsb' 0 64 val)
  | 16 =>
    let lo := BitVec.extractLsb' 0 64 val
    let hi := BitVec.extractLsb' 64 64 val
    (m.writeLe64 addr lo).writeLe64 (addr + 8#64) hi
  | _ => m

def dataAbortFault (s : ArchState) (addr : BitVec 64) (iss : BitVec 25) : Fault :=
  let ec := if s.pstate.el == .el0 then ExceptionClass.ecDabtLower else ExceptionClass.ecDabtSame
  mkFault ec iss addr s.pc

def isAligned (addr : BitVec 64) (sizeBytes : Nat) : Bool :=
  if sizeBytes ≤ 1 then true else addr.toNat % sizeBytes == 0

def flatMemBus (isDevice : BitVec 64 → Bool := fun _ => false)
    (checkPan : Bool := false)
    (isUserPage : BitVec 64 → Bool := fun _ => false) : MemBus :=
  { read := fun s addr sizeBytes unpriv _ =>
      if checkPan && s.pstate.pan && !unpriv && s.pstate.el != .el0 && isUserPage addr then
        Except.error (dataAbortFault s addr 0x0f#25)
      else if isDevice addr && !isAligned addr sizeBytes then
        Except.error (dataAbortFault s addr 0x21#25)
      else
        Except.ok (readMemLe s.mem addr sizeBytes, s)
    write := fun s addr sizeBytes val unpriv _ =>
      if checkPan && s.pstate.pan && !unpriv && s.pstate.el != .el0 && isUserPage addr then
        Except.error (dataAbortFault s addr 0x4f#25)
      else if isDevice addr && !isAligned addr sizeBytes then
        Except.error (dataAbortFault s addr 0x61#25)
      else
        Except.ok { s with mem := writeMemLe s.mem addr sizeBytes val } }

def maskToWidth (bits : Nat) (val : BitVec 64) : BitVec 64 :=
  match bits with
  | 8 => BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 val)
  | 16 => BitVec.zeroExtend 64 (BitVec.extractLsb' 0 16 val)
  | 32 => BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 val)
  | _ => val

def signExtendFromWidth (bits : Nat) (val : BitVec 64) : BitVec 64 :=
  match bits with
  | 8 => BitVec.signExtend 64 (BitVec.extractLsb' 0 8 val)
  | 16 => BitVec.signExtend 64 (BitVec.extractLsb' 0 16 val)
  | 32 => BitVec.signExtend 64 (BitVec.extractLsb' 0 32 val)
  | _ => val

def toSignedInt (bits : Nat) (val : BitVec 64) : Int :=
  match bits with
  | 8 => (BitVec.extractLsb' 0 8 val).toInt
  | 16 => (BitVec.extractLsb' 0 16 val).toInt
  | 32 => (BitVec.extractLsb' 0 32 val).toInt
  | _ => val.toInt

def computeAtomic (op : AtomicOp) (bits : Nat) (old arg : BitVec 64) : BitVec 64 :=
  let o := maskToWidth bits old
  let a := maskToWidth bits arg
  match op with
  | .add => maskToWidth bits (o + a)
  | .clr => maskToWidth bits (o &&& (~~~a))
  | .eor => maskToWidth bits (o ^^^ a)
  | .set => maskToWidth bits (o ||| a)
  | .smax => if toSignedInt bits o ≥ toSignedInt bits a then o else a
  | .smin => if toSignedInt bits o ≤ toSignedInt bits a then o else a
  | .umax => if o.toNat ≥ a.toNat then o else a
  | .umin => if o.toNat ≤ a.toNat then o else a

def extendOptionValid (ext : ExtendType) : Bool :=
  match ext with
  | .uxtw | .uxtx | .sxtw | .sxtx => true
  | _ => false

def encodeRegOffsetMode (rm : GprIdx) (ext : ExtendType) (shift : Bool) : Option (BitVec 10) :=
  if extendOptionValid ext then
    let s : BitVec 1 := if shift then 1#1 else 0#1
    some (rm ++ ext.encode ++ s ++ 0#1)
  else none

def encodeLoadStore (i : LoadStoreInst) : Option (BitVec 32) :=
  match i with
  | .ldstReg isLoad signed target64 size rt rn mode =>
    let opcOpt : Option (BitVec 2) :=
      if !isLoad then
        if !signed && !target64 then some 0#2 else none
      else if !signed then
        some 1#2
      else if target64 then
        if size == .x64 then none else some 2#2
      else
        if size == .b8 || size == .h16 then some 3#2 else none
    match opcOpt with
    | none => none
    | some opc =>
      match mode with
      | .uimm imm12 =>
        some (size.toBits ++ 0b111001#6 ++ opc ++ imm12 ++ rn ++ rt)
      | .unscaled imm9 =>
        some (size.toBits ++ 0b111000#6 ++ opc ++ 0#1 ++ imm9 ++ 0#2 ++ rn ++ rt)
      | .postIndex imm9 =>
        some (size.toBits ++ 0b111000#6 ++ opc ++ 0#1 ++ imm9 ++ 1#2 ++ rn ++ rt)
      | .preIndex imm9 =>
        some (size.toBits ++ 0b111000#6 ++ opc ++ 0#1 ++ imm9 ++ 3#2 ++ rn ++ rt)
      | .regOffset rm ext shift =>
        if extendOptionValid ext then
          let s : BitVec 1 := if shift then 1#1 else 0#1
          some (size.toBits ++ 0b111000#6 ++ opc ++ 1#1 ++ rm ++ ext.encode ++ s ++ 2#2 ++ rn ++ rt)
        else none
  | .ldrLit kind rt imm19 =>
    match kind with
    | .w32 => some (0#2 ++ 0b011000#6 ++ imm19 ++ rt)
    | .x64 => some (1#2 ++ 0b011000#6 ++ imm19 ++ rt)
    | .sw64 => some (2#2 ++ 0b011000#6 ++ imm19 ++ rt)
    | .prfm => some (3#2 ++ 0b011000#6 ++ imm19 ++ rt)
    | .s32 => some (0#2 ++ 0b011100#6 ++ imm19 ++ rt)
    | .d64 => some (1#2 ++ 0b011100#6 ++ imm19 ++ rt)
    | .q128 => some (2#2 ++ 0b011100#6 ++ imm19 ++ rt)
  | .ldtr signed target64 size rt rn imm9 =>
    let opcOpt : Option (BitVec 2) :=
      if !signed then some 1#2
      else if target64 then
        if size == .x64 then none else some 2#2
      else
        if size == .b8 || size == .h16 then some 3#2 else none
    match opcOpt with
    | none => none
    | some opc =>
      some (size.toBits ++ 0b111000#6 ++ opc ++ 0#1 ++ imm9 ++ 2#2 ++ rn ++ rt)
  | .sttr size rt rn imm9 =>
    some (size.toBits ++ 0b111000#6 ++ 0#2 ++ 0#1 ++ imm9 ++ 2#2 ++ rn ++ rt)
  | .ldnp width rt rt2 rn imm7 =>
    if width == .sw64 then none
    else some (width.toOpc ++ 0b1010000#7 ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt)
  | .stnp width rt rt2 rn imm7 =>
    if width == .sw64 then none
    else some (width.toOpc ++ 0b1010000#7 ++ 0#1 ++ imm7 ++ rt2 ++ rn ++ rt)
  | .ldnpFp width rt rt2 rn imm7 =>
    some (width.toOpc ++ 0b1011000#7 ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt)
  | .stnpFp width rt rt2 rn imm7 =>
    some (width.toOpc ++ 0b1011000#7 ++ 0#1 ++ imm7 ++ rt2 ++ rn ++ rt)
  | .ldp width rt rt2 rn mode =>
    let (mBits, imm7) :=
      match mode with
      | .postIndex im => (1#2, im)
      | .signedOffset im => (2#2, im)
      | .preIndex im => (3#2, im)
    some (width.toOpc ++ 0b10100#5 ++ mBits ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt)
  | .stp width rt rt2 rn mode =>
    if width == .sw64 then none
    else
      let (mBits, imm7) :=
        match mode with
        | .postIndex im => (1#2, im)
        | .signedOffset im => (2#2, im)
        | .preIndex im => (3#2, im)
      some (width.toOpc ++ 0b10100#5 ++ mBits ++ 0#1 ++ imm7 ++ rt2 ++ rn ++ rt)
  | .ldar size rt rn =>
    some (size.toBits ++ 0b001000110#9 ++ 31#5 ++ 1#1 ++ 31#5 ++ rn ++ rt)
  | .stlr size rt rn =>
    some (size.toBits ++ 0b001000100#9 ++ 31#5 ++ 1#1 ++ 31#5 ++ rn ++ rt)
  | .ldapr size rt rn =>
    some (size.toBits ++ 0b111000101#9 ++ 31#5 ++ 0b110000#6 ++ rn ++ rt)
  | .ldapur signed target64 size rt rn imm9 =>
    let opcOpt : Option (BitVec 2) :=
      if !signed then some 1#2
      else if target64 then
        if size == .x64 then none else some 2#2
      else
        if size == .b8 || size == .h16 then some 3#2 else none
    match opcOpt with
    | none => none
    | some opc =>
      some (size.toBits ++ 0b011001#6 ++ opc ++ 0#1 ++ imm9 ++ 0#2 ++ rn ++ rt)
  | .stlur size rt rn imm9 =>
    some (size.toBits ++ 0b011001000#9 ++ imm9 ++ 0#2 ++ rn ++ rt)
  | .ldxr acq size rt rn =>
    let o0 : BitVec 1 := if acq then 1#1 else 0#1
    some (size.toBits ++ 0b001000010#9 ++ 31#5 ++ o0 ++ 31#5 ++ rn ++ rt)
  | .stxr rel size ws wt rn =>
    let o0 : BitVec 1 := if rel then 1#1 else 0#1
    some (size.toBits ++ 0b001000000#9 ++ ws ++ o0 ++ 31#5 ++ rn ++ wt)
  | .ldxp acq is64 rt rt2 rn =>
    let sz : BitVec 2 := if is64 then 3#2 else 2#2
    let o0 : BitVec 1 := if acq then 1#1 else 0#1
    some (sz ++ 0b001000011#9 ++ 31#5 ++ o0 ++ rt2 ++ rn ++ rt)
  | .stxp rel is64 ws wt wt2 rn =>
    let sz : BitVec 2 := if is64 then 3#2 else 2#2
    let o0 : BitVec 1 := if rel then 1#1 else 0#1
    some (sz ++ 0b001000001#9 ++ ws ++ o0 ++ wt2 ++ rn ++ wt)
  | .clrex crm =>
    some (0xd5033#20 ++ crm ++ 0x5f#8)
  | .ldAtomic op ord size rs rt rn =>
    let (a, r) := ord.toAR
    some (size.toBits ++ 0b111000#6 ++ a ++ r ++ 1#1 ++ rs ++ 0#1 ++ op.toBits ++ 0#2 ++ rn ++ rt)
  | .swp ord size rs rt rn =>
    let (a, r) := ord.toAR
    some (size.toBits ++ 0b111000#6 ++ a ++ r ++ 1#1 ++ rs ++ 1#1 ++ 0#3 ++ 0#2 ++ rn ++ rt)
  | .cas ord size rs rt rn =>
    let (a, r) := ord.toAR
    some (size.toBits ++ 0b0010001#7 ++ a ++ 1#1 ++ rs ++ r ++ 31#5 ++ rn ++ rt)
  | .casp ord is64 rs rt rn =>
    let (a, r) := ord.toAR
    let sz : BitVec 1 := if is64 then 1#1 else 0#1
    if rs.getLsbD 0 || rt.getLsbD 0 then none
    else some (0#1 ++ sz ++ 0b0010000#7 ++ a ++ 1#1 ++ rs ++ r ++ 31#5 ++ rn ++ rt)
  | .ldrFp size rt rn mode =>
    let (sz, opc1) := size.toSizeOpc
    let opc : BitVec 2 := opc1 ++ 1#1
    match mode with
    | .uimm imm12 =>
      some (sz ++ 0b111101#6 ++ opc ++ imm12 ++ rn ++ rt)
    | .unscaled imm9 =>
      some (sz ++ 0b111100#6 ++ opc ++ 0#1 ++ imm9 ++ 0#2 ++ rn ++ rt)
    | .postIndex imm9 =>
      some (sz ++ 0b111100#6 ++ opc ++ 0#1 ++ imm9 ++ 1#2 ++ rn ++ rt)
    | .preIndex imm9 =>
      some (sz ++ 0b111100#6 ++ opc ++ 0#1 ++ imm9 ++ 3#2 ++ rn ++ rt)
    | .regOffset rm ext shift =>
      if extendOptionValid ext then
        let s : BitVec 1 := if shift then 1#1 else 0#1
        some (sz ++ 0b111100#6 ++ opc ++ 1#1 ++ rm ++ ext.encode ++ s ++ 2#2 ++ rn ++ rt)
      else none
  | .strFp size rt rn mode =>
    let (sz, opc1) := size.toSizeOpc
    let opc : BitVec 2 := opc1 ++ 0#1
    match mode with
    | .uimm imm12 =>
      some (sz ++ 0b111101#6 ++ opc ++ imm12 ++ rn ++ rt)
    | .unscaled imm9 =>
      some (sz ++ 0b111100#6 ++ opc ++ 0#1 ++ imm9 ++ 0#2 ++ rn ++ rt)
    | .postIndex imm9 =>
      some (sz ++ 0b111100#6 ++ opc ++ 0#1 ++ imm9 ++ 1#2 ++ rn ++ rt)
    | .preIndex imm9 =>
      some (sz ++ 0b111100#6 ++ opc ++ 0#1 ++ imm9 ++ 3#2 ++ rn ++ rt)
    | .regOffset rm ext shift =>
      if extendOptionValid ext then
        let s : BitVec 1 := if shift then 1#1 else 0#1
        some (sz ++ 0b111100#6 ++ opc ++ 1#1 ++ rm ++ ext.encode ++ s ++ 2#2 ++ rn ++ rt)
      else none
  | .ldpFp width rt rt2 rn mode =>
    let (mBits, imm7) :=
      match mode with
      | .postIndex im => (1#2, im)
      | .signedOffset im => (2#2, im)
      | .preIndex im => (3#2, im)
    some (width.toOpc ++ 0b10110#5 ++ mBits ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt)
  | .stpFp width rt rt2 rn mode =>
    let (mBits, imm7) :=
      match mode with
      | .postIndex im => (1#2, im)
      | .signedOffset im => (2#2, im)
      | .preIndex im => (3#2, im)
    some (width.toOpc ++ 0b10110#5 ++ mBits ++ 0#1 ++ imm7 ++ rt2 ++ rn ++ rt)

def decodeLoadStore (w : BitVec 32) : Option LoadStoreInst :=
  let size := AccessSize.fromBits (BitVec.extractLsb' 30 2 w)
  let opc := BitVec.extractLsb' 22 2 w
  let v := BitVec.extractLsb' 26 1 w
  let rm := BitVec.extractLsb' 16 5 w
  let rt2 := BitVec.extractLsb' 10 5 w
  let rn := BitVec.extractLsb' 5 5 w
  let rt := BitVec.extractLsb' 0 5 w
  let imm9 := BitVec.extractLsb' 12 9 w
  let imm7 := BitVec.extractLsb' 15 7 w
  let imm12 := BitVec.extractLsb' 10 12 w
  let imm19 := BitVec.extractLsb' 5 19 w
  if (w &&& 0xfffff0ff#32) == 0xd503305f#32 then
    some (.clrex (BitVec.extractLsb' 8 4 w))
  else if BitVec.extractLsb' 27 3 w == 3#3 && BitVec.extractLsb' 24 2 w == 0#2 then
    let sz := BitVec.extractLsb' 30 2 w
    if v == 0#1 then
      match sz.toNat with
      | 0 => some (.ldrLit .w32 rt imm19)
      | 1 => some (.ldrLit .x64 rt imm19)
      | 2 => some (.ldrLit .sw64 rt imm19)
      | _ => some (.ldrLit .prfm rt imm19)
    else
      match sz.toNat with
      | 0 => some (.ldrLit .s32 rt imm19)
      | 1 => some (.ldrLit .d64 rt imm19)
      | 2 => some (.ldrLit .q128 rt imm19)
      | _ => none
  else if BitVec.extractLsb' 27 3 w == 5#3 && BitVec.extractLsb' 25 1 w == 0#1 then
    let modeBits := BitVec.extractLsb' 23 2 w
    let isLoad := BitVec.extractLsb' 22 1 w == 1#1
    let sz := BitVec.extractLsb' 30 2 w
    if v == 0#1 then
      match PairWidth.fromOpc sz with
      | none => none
      | some pw =>
        match modeBits.toNat with
        | 0 =>
          if pw == .sw64 then none
          else if isLoad then some (.ldnp pw rt rt2 rn imm7)
          else some (.stnp pw rt rt2 rn imm7)
        | 1 =>
          if isLoad then some (.ldp pw rt rt2 rn (.postIndex imm7))
          else if pw == .sw64 then none
          else some (.stp pw rt rt2 rn (.postIndex imm7))
        | 2 =>
          if isLoad then some (.ldp pw rt rt2 rn (.signedOffset imm7))
          else if pw == .sw64 then none
          else some (.stp pw rt rt2 rn (.signedOffset imm7))
        | _ =>
          if isLoad then some (.ldp pw rt rt2 rn (.preIndex imm7))
          else if pw == .sw64 then none
          else some (.stp pw rt rt2 rn (.preIndex imm7))
    else
      match FpPairWidth.fromOpc sz with
      | none => none
      | some pw =>
        match modeBits.toNat with
        | 0 =>
          if isLoad then some (.ldnpFp pw rt rt2 rn imm7)
          else some (.stnpFp pw rt rt2 rn imm7)
        | 1 =>
          if isLoad then some (.ldpFp pw rt rt2 rn (.postIndex imm7))
          else some (.stpFp pw rt rt2 rn (.postIndex imm7))
        | 2 =>
          if isLoad then some (.ldpFp pw rt rt2 rn (.signedOffset imm7))
          else some (.stpFp pw rt rt2 rn (.signedOffset imm7))
        | _ =>
          if isLoad then some (.ldpFp pw rt rt2 rn (.preIndex imm7))
          else some (.stpFp pw rt rt2 rn (.preIndex imm7))
  else if BitVec.extractLsb' 31 1 w == 0#1 && BitVec.extractLsb' 23 7 w == 0b0010000#7 &&
      BitVec.extractLsb' 21 1 w == 1#1 && rt2 == 31#5 then
    let is64 := BitVec.extractLsb' 30 1 w == 1#1
    let a := BitVec.extractLsb' 22 1 w
    let r := BitVec.extractLsb' 15 1 w
    if rm.getLsbD 0 || rt.getLsbD 0 then none
    else some (.casp (MemOrdering.fromAR a r) is64 rm rt rn)
  else if BitVec.extractLsb' 23 7 w == 0b0010001#7 && BitVec.extractLsb' 21 1 w == 1#1 &&
      rt2 == 31#5 then
    let a := BitVec.extractLsb' 22 1 w
    let r := BitVec.extractLsb' 15 1 w
    some (.cas (MemOrdering.fromAR a r) size rm rt rn)
  else if BitVec.extractLsb' 23 7 w == 0b0010001#7 && BitVec.extractLsb' 21 1 w == 0#1 &&
      rm == 31#5 && BitVec.extractLsb' 15 1 w == 1#1 && rt2 == 31#5 then
    if BitVec.extractLsb' 22 1 w == 1#1 then
      some (.ldar size rt rn)
    else
      some (.stlr size rt rn)
  else if BitVec.extractLsb' 23 7 w == 0b0010000#7 && BitVec.extractLsb' 21 1 w == 0#1 &&
      rt2 == 31#5 then
    let o0 := BitVec.extractLsb' 15 1 w == 1#1
    if BitVec.extractLsb' 22 1 w == 1#1 then
      if rm == 31#5 then some (.ldxr o0 size rt rn) else none
    else
      some (.stxr o0 size rm rt rn)
  else if BitVec.extractLsb' 31 1 w == 1#1 && BitVec.extractLsb' 23 7 w == 0b0010000#7 &&
      BitVec.extractLsb' 21 1 w == 1#1 then
    let is64 := BitVec.extractLsb' 30 1 w == 1#1
    let o0 := BitVec.extractLsb' 15 1 w == 1#1
    if BitVec.extractLsb' 22 1 w == 1#1 then
      if rm == 31#5 then some (.ldxp o0 is64 rt rt2 rn) else none
    else
      some (.stxp o0 is64 rm rt rt2 rn)
  else if BitVec.extractLsb' 24 6 w == 0b011001#6 && BitVec.extractLsb' 21 1 w == 0#1 &&
      BitVec.extractLsb' 10 2 w == 0#2 then
    match opc.toNat with
    | 0 => some (.stlur size rt rn imm9)
    | 1 => some (.ldapur false false size rt rn imm9)
    | 2 => if size == .x64 then none else some (.ldapur true true size rt rn imm9)
    | _ => if size == .b8 || size == .h16 then some (.ldapur true false size rt rn imm9) else none
  else if (w &&& 0x3ffffc00#32) == 0x38bfc000#32 then
    some (.ldapr size rt rn)
  else if BitVec.extractLsb' 24 6 w == 0b111000#6 && BitVec.extractLsb' 21 1 w == 1#1 &&
      BitVec.extractLsb' 10 2 w == 0#2 then
    let a := BitVec.extractLsb' 23 1 w
    let r := BitVec.extractLsb' 22 1 w
    let ord := MemOrdering.fromAR a r
    let isSwp := BitVec.extractLsb' 15 1 w == 1#1
    let opBits := BitVec.extractLsb' 12 3 w
    if isSwp then
      if opBits == 0#3 then some (.swp ord size rm rt rn) else none
    else
      some (.ldAtomic (AtomicOp.fromBits opBits) ord size rm rt rn)
  else if BitVec.extractLsb' 27 3 w == 7#3 &&
      (BitVec.extractLsb' 24 2 w == 0#2 || BitVec.extractLsb' 24 2 w == 1#2) then
    let isUimm := BitVec.extractLsb' 24 2 w == 1#2
    let idxBits := BitVec.extractLsb' 10 2 w
    let bit21 := BitVec.extractLsb' 21 1 w
    if v == 0#1 then
      let decodeIntTarget : Option (Bool × Bool × Bool) :=
        match opc.toNat with
        | 0 => some (false, false, false)
        | 1 => some (true, false, false)
        | 2 => if size == .x64 then none else some (true, true, true)
        | _ => if size == .b8 || size == .h16 then some (true, true, false) else none
      match decodeIntTarget with
      | none => none
      | some (isLoad, signed, target64) =>
        if isUimm then
          some (.ldstReg isLoad signed target64 size rt rn (.uimm imm12))
        else if bit21 == 1#1 then
          if idxBits == 2#2 then
            let ext := ExtendType.decode (BitVec.extractLsb' 13 3 w)
            let sh := BitVec.extractLsb' 12 1 w == 1#1
            if extendOptionValid ext then
              some (.ldstReg isLoad signed target64 size rt rn (.regOffset rm ext sh))
            else none
          else none
        else
          match idxBits.toNat with
          | 0 => some (.ldstReg isLoad signed target64 size rt rn (.unscaled imm9))
          | 1 => some (.ldstReg isLoad signed target64 size rt rn (.postIndex imm9))
          | 2 =>
            if isLoad then some (.ldtr signed target64 size rt rn imm9)
            else some (.sttr size rt rn imm9)
          | _ => some (.ldstReg isLoad signed target64 size rt rn (.preIndex imm9))
    else
      let sz := BitVec.extractLsb' 30 2 w
      let opc1 := BitVec.extractLsb' 23 1 w
      let isLoad := BitVec.extractLsb' 22 1 w == 1#1
      match FpAccessSize.fromSizeOpc sz opc1 with
      | none => none
      | some fpSz =>
        let modeOpt : Option AddrMode :=
          if isUimm then
            some (.uimm imm12)
          else if bit21 == 1#1 then
            if idxBits == 2#2 then
              let ext := ExtendType.decode (BitVec.extractLsb' 13 3 w)
              let sh := BitVec.extractLsb' 12 1 w == 1#1
              if extendOptionValid ext then some (.regOffset rm ext sh) else none
            else none
          else
            match idxBits.toNat with
            | 0 => some (.unscaled imm9)
            | 1 => some (.postIndex imm9)
            | 3 => some (.preIndex imm9)
            | _ => none
        match modeOpt with
        | none => none
        | some mode =>
          if isLoad then some (.ldrFp fpSz rt rn mode)
          else some (.strFp fpSz rt rn mode)
  else none

def calcAddr (s : ArchState) (rn : GprIdx) (scale : Nat) (mode : AddrMode) :
    BitVec 64 × Option (BitVec 64) :=
  let base := readGprOrSp64 s rn
  match mode with
  | .uimm imm12 =>
    (base + (BitVec.zeroExtend 64 imm12 <<< scale), none)
  | .unscaled imm9 =>
    (base + BitVec.signExtend 64 imm9, none)
  | .preIndex imm9 =>
    let ea := base + BitVec.signExtend 64 imm9
    (ea, some ea)
  | .postIndex imm9 =>
    (base, some (base + BitVec.signExtend 64 imm9))
  | .regOffset rm ext shift =>
    let sh := if shift then scale else 0
    let off := ExtendType.extendReg64 (readGpr64 s rm) ext sh
    (base + off, none)

def calcPairAddr (s : ArchState) (rn : GprIdx) (scale : Nat) (mode : PairAddrMode) :
    BitVec 64 × Option (BitVec 64) :=
  let base := readGprOrSp64 s rn
  match mode with
  | .signedOffset imm7 =>
    (base + (BitVec.signExtend 64 imm7 <<< scale), none)
  | .preIndex imm7 =>
    let ea := base + (BitVec.signExtend 64 imm7 <<< scale)
    (ea, some ea)
  | .postIndex imm7 =>
    (base, some (base + (BitVec.signExtend 64 imm7 <<< scale)))

def applyWriteback (s : ArchState) (rn : GprIdx) (wb : Option (BitVec 64)) : ArchState :=
  match wb with
  | none => s
  | some newBase => writeGprOrSp64 s rn newBase

def loadResultToGpr (signed target64 : Bool) (size : AccessSize) (raw : BitVec 128) : BitVec 64 :=
  let low64 := BitVec.extractLsb' 0 64 raw
  if signed then
    let ext := signExtendFromWidth size.bits low64
    if target64 then ext else BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 ext)
  else
    maskToWidth size.bits low64

private def fpSimdLoadStoreTrap? (s : ArchState) : Option Fault :=
  let fpen := BitVec.extractLsb' 20 2 (readSysReg s SysRegId.CPACR_EL1)
  match s.pstate.el with
  | .el0 =>
    if fpen == 3#2 then none
    else some (mkFault .ecFpSimd 0x1e00000#25 0#64 s.pc)
  | .el1 =>
    if fpen == 0#2 || fpen == 2#2 then
      some (mkFault .ecFpSimd 0x1e00000#25 0#64 s.pc)
    else none
  | .el2 => none
  | .el3 => none

def clearExclOnStore (s : ArchState) (addr : BitVec 64) (sizeBytes : Nat) : ArchState :=
  if s.excl.valid &&
     addr.toNat < s.excl.addr.toNat + s.excl.sizeBytes &&
     s.excl.addr.toNat < addr.toNat + sizeBytes then
    { s with excl := ExclusiveMonitor.clear }
  else
    s

def spAlignCheckEnabled (s : ArchState) : Bool :=
  match s.pstate.el with
  | .el0 => (readSysReg s SysRegId.SCTLR_EL1).getLsbD 4
  | .el1 => (readSysReg s SysRegId.SCTLR_EL1).getLsbD 3
  | .el2 => (readSysReg s SysRegId.SCTLR_EL2).getLsbD 3
  | .el3 => (readSysReg s (SysRegId.ofNats 3 6 1 0 0)).getLsbD 3

def checkSpAlign (s : ArchState) (rn : GprIdx) : Option Fault :=
  if rn == 31#5 && spAlignCheckEnabled s && !isAligned (readSp s) 16 then
    some (mkFault .ecSpAlign 0#25 0#64 s.pc)
  else
    none

def checkNaturalAlign (s : ArchState) (addr : BitVec 64) (bytes : Nat) (isWrite : Bool) : Option Fault :=
  if bytes > 1 && !isAligned addr bytes then
    some (dataAbortFault s addr (if isWrite then 0x61#25 else 0x21#25))
  else
    none

def checkLse2Align (s : ArchState) (addr : BitVec 64) (bytes : Nat) (isWrite : Bool) : Option Fault :=
  if bytes > 1 && (addr.toNat % 16) + bytes > 16 then
    some (dataAbortFault s addr (if isWrite then 0x61#25 else 0x21#25))
  else
    none

def execLoadStore (bus : MemBus) (i : LoadStoreInst) (s : ArchState) : Except Fault ArchState :=
  match i with
  | .ldstReg isLoad signed target64 size rt rn mode =>
    match checkSpAlign s rn with
    | some f => Except.error f
    | none =>
      let (addr, wb) := calcAddr s rn size.scale mode
      if isLoad then
        match bus.read s addr size.bytes bus.isUnpriv bus.isAcquire with
        | Except.error f => Except.error f
        | Except.ok (val, s1) =>
          let res := loadResultToGpr signed target64 size val
          let s2 := writeGpr64 s1 rt res
          Except.ok (applyWriteback s2 rn wb)
      else
        let v := BitVec.zeroExtend 128 (maskToWidth size.bits (readGpr64 s rt))
        match bus.write s addr size.bytes v bus.isUnpriv bus.isRelease with
        | Except.error f => Except.error f
        | Except.ok s1 =>
          Except.ok (applyWriteback (clearExclOnStore s1 addr size.bytes) rn wb)
  | .ldrLit kind rt imm19 =>
    let addr := s.pc + (BitVec.signExtend 64 imm19 <<< 2)
    match kind with
    | .prfm => Except.ok s
    | .w32 =>
      match bus.read s addr 4 bus.isUnpriv false with
      | Except.error f => Except.error f
      | Except.ok (val, s1) =>
        Except.ok (writeGpr64 s1 rt (maskToWidth 32 (BitVec.extractLsb' 0 64 val)))
    | .x64 =>
      match bus.read s addr 8 bus.isUnpriv false with
      | Except.error f => Except.error f
      | Except.ok (val, s1) =>
        Except.ok (writeGpr64 s1 rt (BitVec.extractLsb' 0 64 val))
    | .sw64 =>
      match bus.read s addr 4 bus.isUnpriv false with
      | Except.error f => Except.error f
      | Except.ok (val, s1) =>
        Except.ok (writeGpr64 s1 rt (signExtendFromWidth 32 (BitVec.extractLsb' 0 64 val)))
    | .s32 =>
      match fpSimdLoadStoreTrap? s with
      | some f => Except.error f
      | none =>
        match bus.read s addr 4 bus.isUnpriv false with
        | Except.error f => Except.error f
        | Except.ok (val, s1) =>
          Except.ok (writeVreg s1 rt (BitVec.zeroExtend 128 (BitVec.extractLsb' 0 32 val)))
    | .d64 =>
      match fpSimdLoadStoreTrap? s with
      | some f => Except.error f
      | none =>
        match bus.read s addr 8 bus.isUnpriv false with
        | Except.error f => Except.error f
        | Except.ok (val, s1) =>
          Except.ok (writeVreg s1 rt (BitVec.zeroExtend 128 (BitVec.extractLsb' 0 64 val)))
    | .q128 =>
      match fpSimdLoadStoreTrap? s with
      | some f => Except.error f
      | none =>
        match bus.read s addr 16 bus.isUnpriv false with
        | Except.error f => Except.error f
        | Except.ok (val, s1) =>
          Except.ok (writeVreg s1 rt val)
  | .ldtr signed target64 size rt rn imm9 =>
    match checkSpAlign s rn with
    | some f => Except.error f
    | none =>
      let addr := readGprOrSp64 s rn + BitVec.signExtend 64 imm9
      let unpriv := if s.pstate.el == .el0 then true else !s.pstate.uao
      match bus.read s addr size.bytes unpriv false with
      | Except.error f => Except.error f
      | Except.ok (val, s1) =>
        let res := loadResultToGpr signed target64 size val
        Except.ok (writeGpr64 s1 rt res)
  | .sttr size rt rn imm9 =>
    match checkSpAlign s rn with
    | some f => Except.error f
    | none =>
      let addr := readGprOrSp64 s rn + BitVec.signExtend 64 imm9
      let unpriv := if s.pstate.el == .el0 then true else !s.pstate.uao
      let v := BitVec.zeroExtend 128 (maskToWidth size.bits (readGpr64 s rt))
      match bus.write s addr size.bytes v unpriv false with
      | Except.error f => Except.error f
      | Except.ok s1 => Except.ok (clearExclOnStore s1 addr size.bytes)
  | .ldnp width rt rt2 rn imm7 =>
    if rt == rt2 then
      Except.error (mkFault .ecUnknown 0#25 (readGprOrSp64 s rn) s.pc)
    else
      match checkSpAlign s rn with
      | some f => Except.error f
      | none =>
        let addr := readGprOrSp64 s rn + (BitVec.signExtend 64 imm7 <<< width.scale)
        let eb := width.elemBytes
        match bus.read s addr eb bus.isUnpriv false with
        | Except.error f => Except.error f
        | Except.ok (v1, s1) =>
          match bus.read s1 (addr + BitVec.ofNat 64 eb) eb bus.isUnpriv false with
          | Except.error f => Except.error f
          | Except.ok (v2, s2) =>
            let r1 := maskToWidth (eb * 8) (BitVec.extractLsb' 0 64 v1)
            let r2 := maskToWidth (eb * 8) (BitVec.extractLsb' 0 64 v2)
            Except.ok (writeGpr64 (writeGpr64 s2 rt r1) rt2 r2)
  | .stnp width rt rt2 rn imm7 =>
    match checkSpAlign s rn with
    | some f => Except.error f
    | none =>
      let addr := readGprOrSp64 s rn + (BitVec.signExtend 64 imm7 <<< width.scale)
      let eb := width.elemBytes
      let v1 := BitVec.zeroExtend 128 (maskToWidth (eb * 8) (readGpr64 s rt))
      let v2 := BitVec.zeroExtend 128 (maskToWidth (eb * 8) (readGpr64 s rt2))
      match bus.write s addr eb v1 bus.isUnpriv false with
      | Except.error f => Except.error f
      | Except.ok s1 =>
        match bus.write s1 (addr + BitVec.ofNat 64 eb) eb v2 bus.isUnpriv false with
        | Except.error f => Except.error f
        | Except.ok s2 => Except.ok (clearExclOnStore s2 addr (2 * eb))
  | .ldnpFp width rt rt2 rn imm7 =>
    match fpSimdLoadStoreTrap? s with
    | some f => Except.error f
    | none =>
      if rt == rt2 then
        Except.error (mkFault .ecUnknown 0#25 (readGprOrSp64 s rn) s.pc)
      else
        match checkSpAlign s rn with
        | some f => Except.error f
        | none =>
          let addr := readGprOrSp64 s rn + (BitVec.signExtend 64 imm7 <<< width.scale)
          let eb := width.elemBytes
          match bus.read s addr eb bus.isUnpriv false with
          | Except.error f => Except.error f
          | Except.ok (v1, s1) =>
            match bus.read s1 (addr + BitVec.ofNat 64 eb) eb bus.isUnpriv false with
            | Except.error f => Except.error f
            | Except.ok (v2, s2) =>
              Except.ok (writeVreg (writeVreg s2 rt v1) rt2 v2)
  | .stnpFp width rt rt2 rn imm7 =>
    match fpSimdLoadStoreTrap? s with
    | some f => Except.error f
    | none =>
      match checkSpAlign s rn with
      | some f => Except.error f
      | none =>
        let addr := readGprOrSp64 s rn + (BitVec.signExtend 64 imm7 <<< width.scale)
        let eb := width.elemBytes
        match bus.write s addr eb (readVreg s rt) bus.isUnpriv false with
        | Except.error f => Except.error f
        | Except.ok s1 =>
          match bus.write s1 (addr + BitVec.ofNat 64 eb) eb (readVreg s rt2) bus.isUnpriv false with
          | Except.error f => Except.error f
          | Except.ok s2 => Except.ok (clearExclOnStore s2 addr (2 * eb))
  | .ldp width rt rt2 rn mode =>
    let hasWb := match mode with | .signedOffset _ => false | _ => true
    if rt == rt2 || (hasWb && rn != 31#5 && (rn == rt || rn == rt2)) then
      Except.error (mkFault .ecUnknown 0#25 (readGprOrSp64 s rn) s.pc)
    else
      match checkSpAlign s rn with
      | some f => Except.error f
      | none =>
        let (addr, wb) := calcPairAddr s rn width.scale mode
        let eb := width.elemBytes
        match bus.read s addr eb bus.isUnpriv false with
        | Except.error f => Except.error f
        | Except.ok (v1, s1) =>
          match bus.read s1 (addr + BitVec.ofNat 64 eb) eb bus.isUnpriv false with
          | Except.error f => Except.error f
          | Except.ok (v2, s2) =>
            let (r1, r2) :=
              match width with
              | .sw64 =>
                (signExtendFromWidth 32 (BitVec.extractLsb' 0 64 v1),
                 signExtendFromWidth 32 (BitVec.extractLsb' 0 64 v2))
              | .w32 =>
                (maskToWidth 32 (BitVec.extractLsb' 0 64 v1),
                 maskToWidth 32 (BitVec.extractLsb' 0 64 v2))
              | .x64 =>
                (BitVec.extractLsb' 0 64 v1, BitVec.extractLsb' 0 64 v2)
            let s3 := writeGpr64 (writeGpr64 s2 rt r1) rt2 r2
            Except.ok (applyWriteback s3 rn wb)
  | .stp width rt rt2 rn mode =>
    let hasWb := match mode with | .signedOffset _ => false | _ => true
    if hasWb && rn != 31#5 && (rn == rt || rn == rt2) then
      Except.error (mkFault .ecUnknown 0#25 (readGprOrSp64 s rn) s.pc)
    else
      match checkSpAlign s rn with
      | some f => Except.error f
      | none =>
        let (addr, wb) := calcPairAddr s rn width.scale mode
        let eb := width.elemBytes
        let v1 := BitVec.zeroExtend 128 (maskToWidth (eb * 8) (readGpr64 s rt))
        let v2 := BitVec.zeroExtend 128 (maskToWidth (eb * 8) (readGpr64 s rt2))
        match bus.write s addr eb v1 bus.isUnpriv false with
        | Except.error f => Except.error f
        | Except.ok s1 =>
          match bus.write s1 (addr + BitVec.ofNat 64 eb) eb v2 bus.isUnpriv false with
          | Except.error f => Except.error f
          | Except.ok s2 =>
            Except.ok (applyWriteback (clearExclOnStore s2 addr (2 * eb)) rn wb)
  | .ldar size rt rn =>
    match checkSpAlign s rn with
    | some f => Except.error f
    | none =>
      let addr := readGprOrSp64 s rn
      match checkLse2Align s addr size.bytes false with
      | some f => Except.error f
      | none =>
        match bus.read s addr size.bytes bus.isUnpriv true with
        | Except.error f => Except.error f
        | Except.ok (val, s1) =>
          Except.ok (writeGpr64 s1 rt (maskToWidth size.bits (BitVec.extractLsb' 0 64 val)))
  | .stlr size rt rn =>
    match checkSpAlign s rn with
    | some f => Except.error f
    | none =>
      let addr := readGprOrSp64 s rn
      match checkLse2Align s addr size.bytes true with
      | some f => Except.error f
      | none =>
        let v := BitVec.zeroExtend 128 (maskToWidth size.bits (readGpr64 s rt))
        match bus.write s addr size.bytes v bus.isUnpriv true with
        | Except.error f => Except.error f
        | Except.ok s1 => Except.ok (clearExclOnStore s1 addr size.bytes)
  | .ldapr size rt rn =>
    match checkSpAlign s rn with
    | some f => Except.error f
    | none =>
      let addr := readGprOrSp64 s rn
      match checkLse2Align s addr size.bytes false with
      | some f => Except.error f
      | none =>
        match bus.read s addr size.bytes bus.isUnpriv true with
        | Except.error f => Except.error f
        | Except.ok (val, s1) =>
          Except.ok (writeGpr64 s1 rt (maskToWidth size.bits (BitVec.extractLsb' 0 64 val)))
  | .ldapur signed target64 size rt rn imm9 =>
    match checkSpAlign s rn with
    | some f => Except.error f
    | none =>
      let addr := readGprOrSp64 s rn + BitVec.signExtend 64 imm9
      match checkLse2Align s addr size.bytes false with
      | some f => Except.error f
      | none =>
        match bus.read s addr size.bytes bus.isUnpriv true with
        | Except.error f => Except.error f
        | Except.ok (val, s1) =>
          let res := loadResultToGpr signed target64 size val
          Except.ok (writeGpr64 s1 rt res)
  | .stlur size rt rn imm9 =>
    match checkSpAlign s rn with
    | some f => Except.error f
    | none =>
      let addr := readGprOrSp64 s rn + BitVec.signExtend 64 imm9
      match checkLse2Align s addr size.bytes true with
      | some f => Except.error f
      | none =>
        let v := BitVec.zeroExtend 128 (maskToWidth size.bits (readGpr64 s rt))
        match bus.write s addr size.bytes v bus.isUnpriv true with
        | Except.error f => Except.error f
        | Except.ok s1 => Except.ok (clearExclOnStore s1 addr size.bytes)
  | .ldxr acq size rt rn =>
    match checkSpAlign s rn with
    | some f => Except.error f
    | none =>
      let addr := readGprOrSp64 s rn
      match checkNaturalAlign s addr size.bytes false with
      | some f => Except.error f
      | none =>
        match bus.read s addr size.bytes bus.isUnpriv acq with
        | Except.error f => Except.error f
        | Except.ok (val, s1) =>
          let s2 := { s1 with excl := { valid := true, addr := addr, sizeBytes := size.bytes } }
          Except.ok (writeGpr64 s2 rt (maskToWidth size.bits (BitVec.extractLsb' 0 64 val)))
  | .stxr rel size ws wt rn =>
    let addr := readGprOrSp64 s rn
    if ws != 31#5 && (ws == wt || ws == rn) then
      Except.error (mkFault .ecUnknown 0#25 addr s.pc)
    else
      match checkSpAlign s rn with
      | some f => Except.error f
      | none =>
        match checkNaturalAlign s addr size.bytes true with
        | some f => Except.error f
        | none =>
          if s.excl.valid && s.excl.addr == addr && s.excl.sizeBytes == size.bytes then
            let v := BitVec.zeroExtend 128 (maskToWidth size.bits (readGpr64 s wt))
            match bus.write s addr size.bytes v bus.isUnpriv rel with
            | Except.error f => Except.error f
            | Except.ok s1 =>
              let s2 := { s1 with excl := ExclusiveMonitor.clear }
              Except.ok (writeGpr32 s2 ws 0#32)
          else
            let s1 := { s with excl := ExclusiveMonitor.clear }
            Except.ok (writeGpr32 s1 ws 1#32)
  | .ldxp acq is64 rt rt2 rn =>
    let addr := readGprOrSp64 s rn
    if rt == rt2 then
      Except.error (mkFault .ecUnknown 0#25 addr s.pc)
    else
      match checkSpAlign s rn with
      | some f => Except.error f
      | none =>
        let eb := if is64 then 8 else 4
        match checkNaturalAlign s addr (2 * eb) false with
        | some f => Except.error f
        | none =>
          match bus.read s addr eb bus.isUnpriv acq with
          | Except.error f => Except.error f
          | Except.ok (v1, s1) =>
            match bus.read s1 (addr + BitVec.ofNat 64 eb) eb bus.isUnpriv acq with
            | Except.error f => Except.error f
            | Except.ok (v2, s2) =>
              let r1 := maskToWidth (eb * 8) (BitVec.extractLsb' 0 64 v1)
              let r2 := maskToWidth (eb * 8) (BitVec.extractLsb' 0 64 v2)
              let s3 := { s2 with excl := { valid := true, addr := addr, sizeBytes := 2 * eb } }
              Except.ok (writeGpr64 (writeGpr64 s3 rt r1) rt2 r2)
  | .stxp rel is64 ws wt wt2 rn =>
    let addr := readGprOrSp64 s rn
    if ws != 31#5 && (ws == wt || ws == wt2 || ws == rn) then
      Except.error (mkFault .ecUnknown 0#25 addr s.pc)
    else
      match checkSpAlign s rn with
      | some f => Except.error f
      | none =>
        let eb := if is64 then 8 else 4
        match checkNaturalAlign s addr (2 * eb) true with
        | some f => Except.error f
        | none =>
          if s.excl.valid && s.excl.addr == addr && s.excl.sizeBytes == 2 * eb then
            let v1 := BitVec.zeroExtend 128 (maskToWidth (eb * 8) (readGpr64 s wt))
            let v2 := BitVec.zeroExtend 128 (maskToWidth (eb * 8) (readGpr64 s wt2))
            match bus.write s addr eb v1 bus.isUnpriv rel with
            | Except.error f => Except.error f
            | Except.ok s1 =>
              match bus.write s1 (addr + BitVec.ofNat 64 eb) eb v2 bus.isUnpriv rel with
              | Except.error f => Except.error f
              | Except.ok s2 =>
                let s3 := { s2 with excl := ExclusiveMonitor.clear }
                Except.ok (writeGpr32 s3 ws 0#32)
          else
            let s1 := { s with excl := ExclusiveMonitor.clear }
            Except.ok (writeGpr32 s1 ws 1#32)
  | .clrex _ =>
    Except.ok { s with excl := ExclusiveMonitor.clear }
  | .ldAtomic op ord size rs rt rn =>
    match checkSpAlign s rn with
    | some f => Except.error f
    | none =>
      let addr := readGprOrSp64 s rn
      match checkLse2Align s addr size.bytes true with
      | some f => Except.error f
      | none =>
        match bus.read s addr size.bytes bus.isUnpriv ord.isAcquire with
        | Except.error f => Except.error f
        | Except.ok (val, s1) =>
          let oldVal := maskToWidth size.bits (BitVec.extractLsb' 0 64 val)
          let argVal := readGpr64 s rs
          let newVal := computeAtomic op size.bits oldVal argVal
          match bus.write s1 addr size.bytes (BitVec.zeroExtend 128 newVal) bus.isUnpriv ord.isRelease with
          | Except.error f => Except.error f
          | Except.ok s2 =>
            Except.ok (writeGpr64 (clearExclOnStore s2 addr size.bytes) rt oldVal)
  | .swp ord size rs rt rn =>
    match checkSpAlign s rn with
    | some f => Except.error f
    | none =>
      let addr := readGprOrSp64 s rn
      match checkLse2Align s addr size.bytes true with
      | some f => Except.error f
      | none =>
        match bus.read s addr size.bytes bus.isUnpriv ord.isAcquire with
        | Except.error f => Except.error f
        | Except.ok (val, s1) =>
          let oldVal := maskToWidth size.bits (BitVec.extractLsb' 0 64 val)
          let newVal := maskToWidth size.bits (readGpr64 s rs)
          match bus.write s1 addr size.bytes (BitVec.zeroExtend 128 newVal) bus.isUnpriv ord.isRelease with
          | Except.error f => Except.error f
          | Except.ok s2 =>
            Except.ok (writeGpr64 (clearExclOnStore s2 addr size.bytes) rt oldVal)
  | .cas ord size rs rt rn =>
    match checkSpAlign s rn with
    | some f => Except.error f
    | none =>
      let addr := readGprOrSp64 s rn
      match checkLse2Align s addr size.bytes true with
      | some f => Except.error f
      | none =>
        match bus.read s addr size.bytes bus.isUnpriv ord.isAcquire with
        | Except.error f => Except.error f
        | Except.ok (val, s1) =>
          let oldVal := maskToWidth size.bits (BitVec.extractLsb' 0 64 val)
          let expected := maskToWidth size.bits (readGpr64 s rs)
          if oldVal == expected then
            let desired := maskToWidth size.bits (readGpr64 s rt)
            match bus.write s1 addr size.bytes (BitVec.zeroExtend 128 desired) bus.isUnpriv ord.isRelease with
            | Except.error f => Except.error f
            | Except.ok s2 =>
              Except.ok (writeGpr64 (clearExclOnStore s2 addr size.bytes) rs oldVal)
          else
            Except.ok (writeGpr64 s1 rs oldVal)
  | .casp ord is64 rs rt rn =>
    let addr := readGprOrSp64 s rn
    if rs.getLsbD 0 || rt.getLsbD 0 then
      Except.error (mkFault .ecUnknown 0#25 addr s.pc)
    else
      match checkSpAlign s rn with
      | some f => Except.error f
      | none =>
        let eb := if is64 then 8 else 4
        match checkNaturalAlign s addr (2 * eb) true with
        | some f => Except.error f
        | none =>
          let rs1 := rs + 1#5
          let rt1 := rt + 1#5
          match bus.read s addr eb bus.isUnpriv ord.isAcquire with
          | Except.error f => Except.error f
          | Except.ok (v0, s1) =>
            match bus.read s1 (addr + BitVec.ofNat 64 eb) eb bus.isUnpriv ord.isAcquire with
            | Except.error f => Except.error f
            | Except.ok (v1, s2) =>
              let old0 := maskToWidth (eb * 8) (BitVec.extractLsb' 0 64 v0)
              let old1 := maskToWidth (eb * 8) (BitVec.extractLsb' 0 64 v1)
              let exp0 := maskToWidth (eb * 8) (readGpr64 s rs)
              let exp1 := maskToWidth (eb * 8) (readGpr64 s rs1)
              if old0 == exp0 && old1 == exp1 then
                let des0 := BitVec.zeroExtend 128 (maskToWidth (eb * 8) (readGpr64 s rt))
                let des1 := BitVec.zeroExtend 128 (maskToWidth (eb * 8) (readGpr64 s rt1))
                match bus.write s2 addr eb des0 bus.isUnpriv ord.isRelease with
                | Except.error f => Except.error f
                | Except.ok s3 =>
                  match bus.write s3 (addr + BitVec.ofNat 64 eb) eb des1 bus.isUnpriv ord.isRelease with
                  | Except.error f => Except.error f
                  | Except.ok s4 =>
                    Except.ok (writeGpr64 (writeGpr64 (clearExclOnStore s4 addr (2 * eb)) rs old0) rs1 old1)
              else
                Except.ok (writeGpr64 (writeGpr64 s2 rs old0) rs1 old1)
  | .ldrFp size rt rn mode =>
    match fpSimdLoadStoreTrap? s with
    | some f => Except.error f
    | none =>
      match checkSpAlign s rn with
      | some f => Except.error f
      | none =>
        let (addr, wb) := calcAddr s rn size.scale mode
        match bus.read s addr size.bytes bus.isUnpriv false with
        | Except.error f => Except.error f
        | Except.ok (val, s1) =>
          let s2 := writeVreg s1 rt val
          Except.ok (applyWriteback s2 rn wb)
  | .strFp size rt rn mode =>
    match fpSimdLoadStoreTrap? s with
    | some f => Except.error f
    | none =>
      match checkSpAlign s rn with
      | some f => Except.error f
      | none =>
        let (addr, wb) := calcAddr s rn size.scale mode
        match bus.write s addr size.bytes (readVreg s rt) bus.isUnpriv false with
        | Except.error f => Except.error f
        | Except.ok s1 =>
          Except.ok (applyWriteback (clearExclOnStore s1 addr size.bytes) rn wb)
  | .ldpFp width rt rt2 rn mode =>
    match fpSimdLoadStoreTrap? s with
    | some f => Except.error f
    | none =>
      if rt == rt2 then
        Except.error (mkFault .ecUnknown 0#25 (readGprOrSp64 s rn) s.pc)
      else
        match checkSpAlign s rn with
        | some f => Except.error f
        | none =>
          let (addr, wb) := calcPairAddr s rn width.scale mode
          let eb := width.elemBytes
          match bus.read s addr eb bus.isUnpriv false with
          | Except.error f => Except.error f
          | Except.ok (v1, s1) =>
            match bus.read s1 (addr + BitVec.ofNat 64 eb) eb bus.isUnpriv false with
            | Except.error f => Except.error f
            | Except.ok (v2, s2) =>
              let s3 := writeVreg (writeVreg s2 rt v1) rt2 v2
              Except.ok (applyWriteback s3 rn wb)
  | .stpFp width rt rt2 rn mode =>
    match fpSimdLoadStoreTrap? s with
    | some f => Except.error f
    | none =>
      match checkSpAlign s rn with
      | some f => Except.error f
      | none =>
        let (addr, wb) := calcPairAddr s rn width.scale mode
        let eb := width.elemBytes
        match bus.write s addr eb (readVreg s rt) bus.isUnpriv false with
        | Except.error f => Except.error f
        | Except.ok s1 =>
          match bus.write s1 (addr + BitVec.ofNat 64 eb) eb (readVreg s rt2) bus.isUnpriv false with
          | Except.error f => Except.error f
          | Except.ok s2 =>
            Except.ok (applyWriteback (clearExclOnStore s2 addr (2 * eb)) rn wb)

def readOk (res : Except Fault ArchState) : Option ArchState :=
  match res with
  | Except.ok s => some s
  | Except.error _ => none

def isFault (res : Except Fault ArchState) : Bool :=
  match res with
  | Except.ok _ => false
  | Except.error _ => true

@[simp] private theorem clearExclOnStore_mem (s : ArchState) (addr : BitVec 64) (sz : Nat) :
    (clearExclOnStore s addr sz).mem = s.mem := by
  unfold clearExclOnStore
  split <;> rfl

@[simp] private theorem extractLsb'_append_left {m n : Nat} (a : BitVec m) (b : BitVec n)
    (start len : Nat) (h : n ≤ start) :
    BitVec.extractLsb' start len (a ++ b) = BitVec.extractLsb' (start - n) len a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  rw [show decide (i < len) = true from by simp; omega, Bool.true_and, Bool.true_and]
  rw [ite_eq_right (by omega)]
  congr 1; omega

@[simp] private theorem extractLsb'_append_right {m n : Nat} (a : BitVec m) (b : BitVec n)
    (start len : Nat) (h : start + len ≤ n) :
    BitVec.extractLsb' start len (a ++ b) = BitVec.extractLsb' start len b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  rw [show decide (i < len) = true from by simp; omega, Bool.true_and, Bool.true_and]
  rw [ite_eq_left (by omega)]

@[simp] private theorem extractLsb'_append_eq_left {m n : Nat} (a : BitVec m) (b : BitVec n) :
    BitVec.extractLsb' n m (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  rw [show decide (i < m) = true from by simp; omega, Bool.true_and]
  rw [ite_eq_right (by omega)]
  congr 1; omega

@[simp] private theorem extractLsb'_append_eq_right {m n : Nat} (a : BitVec m) (b : BitVec n) :
    BitVec.extractLsb' 0 n (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  rw [show decide (i < n) = true from by simp; omega, Bool.true_and]
  rw [ite_eq_left (by omega)]
  simp only [Nat.zero_add]

@[simp] private theorem getLsbD_append_left {m n : Nat} (a : BitVec m) (b : BitVec n)
    (i : Nat) (h : n ≤ i) :
    (a ++ b).getLsbD i = a.getLsbD (i - n) := by
  simp only [BitVec.getLsbD_append]
  rw [ite_eq_right (by omega)]

@[simp] private theorem getLsbD_append_right {m n : Nat} (a : BitVec m) (b : BitVec n)
    (i : Nat) (h : i < n) :
    (a ++ b).getLsbD i = b.getLsbD i := by
  simp only [BitVec.getLsbD_append]
  rw [ite_eq_left h]

@[simp] private theorem extractLsb'_setWidth_eq {m n : Nat} (x : BitVec m) (h : m ≤ n) :
    BitVec.extractLsb' 0 m (BitVec.setWidth n x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_setWidth]
  have hin : i < n := Nat.lt_of_lt_of_le hi h
  simp [hi, hin]

@[simp] private theorem extractLsb'_zeroExtend_64_128 (x : BitVec 64) :
    BitVec.extractLsb' 0 64 (BitVec.setWidth 128 x) = x :=
  extractLsb'_setWidth_eq x (by omega)

private theorem maskToWidth_64 (x : BitVec 64) : maskToWidth 64 x = x := rfl

private theorem ne_clrex_of_bit {w : BitVec 32} (i : Nat)
    (hm : BitVec.extractLsb' i 1 0xfffff0ff#32 = 1#1)
    (hdiff : BitVec.extractLsb' i 1 w ≠ BitVec.extractLsb' i 1 0xd503305f#32) :
    (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := by
  intro h
  have hs := congrArg (BitVec.extractLsb' i 1) h
  have hand : BitVec.extractLsb' i 1 (w &&& 0xfffff0ff#32) =
      BitVec.extractLsb' i 1 w &&& BitVec.extractLsb' i 1 0xfffff0ff#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [BitVec.getLsbD_and, hj]
  rw [hand, hm] at hs
  have hone : ∀ (x : BitVec 1), x &&& 1#1 = x := by intro x; apply BitVec.eq_of_toNat_eq; have := x.isLt; simp [BitVec.toNat_and]; omega
  rw [hone] at hs
  exact hdiff hs

private theorem ne_ldapr_of_bit {w : BitVec 32} (i : Nat)
    (hm : BitVec.extractLsb' i 1 0x3ffffc00#32 = 1#1)
    (hdiff : BitVec.extractLsb' i 1 w ≠ BitVec.extractLsb' i 1 0x38bfc000#32) :
    (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := by
  intro h
  have hs := congrArg (BitVec.extractLsb' i 1) h
  have hand : BitVec.extractLsb' i 1 (w &&& 0x3ffffc00#32) =
      BitVec.extractLsb' i 1 w &&& BitVec.extractLsb' i 1 0x3ffffc00#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [BitVec.getLsbD_and, hj]
  rw [hand, hm] at hs
  have hone : ∀ (x : BitVec 1), x &&& 1#1 = x := by intro x; apply BitVec.eq_of_toNat_eq; have := x.isLt; simp [BitVec.toNat_and]; omega
  rw [hone] at hs
  exact hdiff hs

private theorem bit_eq_of_extract {w : BitVec 32} (i : Nat) (b : BitVec 1)
    (h : BitVec.extractLsb' i 1 w = b) :
    w.getLsbD i = b.getLsbD 0 := by
  have hb := congrArg (fun x => x.getLsbD 0) h
  simp only [BitVec.getLsbD_extractLsb', show decide (0 < 1) = true from rfl,
    Bool.true_and, Nat.add_zero] at hb
  exact hb

private theorem eq_ldapr_of_bits (sz : BitVec 2) (rn rt : GprIdx) :
    ((sz ++ 0b111000101#9 ++ 31#5 ++ 0b110000#6 ++ rn ++ rt : BitVec 32) &&& 0x3ffffc00#32) = 0x38bfc000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  have hmid : BitVec.extractLsb' 10 20
      (sz ++ 0b111000101#9 ++ 31#5 ++ 0b110000#6 ++ rn ++ rt) = (0x38bfc000#32).extractLsb' 10 20 := by
    rw [extractLsb'_append_left _ _ 10 20 (by omega)]
    rw [extractLsb'_append_left _ _ 5 20 (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', show decide (j < 20) = true from by simp; omega,
      Bool.true_and]
    by_cases h6 : j < 6
    · simp only [BitVec.getLsbD_append]
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · by_cases h11 : j < 11
      · simp only [BitVec.getLsbD_append]
        have : j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp only [BitVec.getLsbD_append]
        have : j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  by_cases h10 : i < 10
  · have hm : (0x3ffffc00#32).getLsbD i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hr : (0x38bfc000#32).getLsbD i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hm, Bool.and_false, hr]
  · by_cases h30 : i < 30
    · have hm : (0x3ffffc00#32).getLsbD i = true := by
        have : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
               i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hm, Bool.and_true]
      have hb := congrArg (fun x => x.getLsbD (i - 10)) hmid
      simp only [BitVec.getLsbD_extractLsb',
        show decide (i - 10 < 20) = true from by simp; omega, Bool.true_and,
        show 10 + (i - 10) = i by omega] at hb
      exact hb
    · have hm : (0x3ffffc00#32).getLsbD i = false := by
        have : i = 30 ∨ i = 31 := by omega
        rcases this with rfl | rfl <;> rfl
      have hr : (0x38bfc000#32).getLsbD i = false := by
        have : i = 30 ∨ i = 31 := by omega
        rcases this with rfl | rfl <;> rfl
      rw [hm, Bool.and_false, hr]

private theorem eq_clrex_of_bits (crm : BitVec 4) :
    ((0xd5033#20 ++ crm ++ 0x5f#8 : BitVec 32) &&& 0xfffff0ff#32) = 0xd503305f#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  have hlo : BitVec.extractLsb' 0 8 (0xd5033#20 ++ crm ++ 0x5f#8 : BitVec 32) =
      (0xd503305f#32).extractLsb' 0 8 := by
    simp only [extractLsb'_append_eq_right]
    rfl
  have hhi : BitVec.extractLsb' 12 20 (0xd5033#20 ++ crm ++ 0x5f#8 : BitVec 32) =
      (0xd503305f#32).extractLsb' 12 20 := by
    rw [extractLsb'_append_left _ _ 12 20 (by omega)]
    rw [extractLsb'_append_left _ _ 4 20 (by omega)]
    rfl
  by_cases h8 : i < 8
  · have hm : (0xfffff0ff#32).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hm, Bool.and_true]
    have hb := congrArg (fun x => x.getLsbD i) hlo
    simp only [BitVec.getLsbD_extractLsb',
      show decide (i < 8) = true from by simp; omega, Bool.true_and, Nat.zero_add] at hb
    exact hb
  · by_cases h12 : i < 12
    · have hm : (0xfffff0ff#32).getLsbD i = false := by
        have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      have hr : (0xd503305f#32).getLsbD i = false := by
        have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      rw [hm, Bool.and_false, hr]
    · have hm : (0xfffff0ff#32).getLsbD i = true := by
        have : i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨
               i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hm, Bool.and_true]
      have hb := congrArg (fun x => x.getLsbD (i - 12)) hhi
      simp only [BitVec.getLsbD_extractLsb',
        show decide (i - 12 < 20) = true from by simp; omega, Bool.true_and,
        show 12 + (i - 12) = i by omega] at hb
      exact hb

theorem accessSize_roundtrip (sz : AccessSize) :
    AccessSize.fromBits sz.toBits = sz := by
  cases sz <;> rfl

theorem memOrdering_roundtrip (ord : MemOrdering) :
    MemOrdering.fromAR ord.toAR.1 ord.toAR.2 = ord := by
  cases ord <;> rfl

theorem atomicOp_roundtrip (op : AtomicOp) :
    AtomicOp.fromBits op.toBits = op := by
  cases op <;> rfl

theorem pairWidth_roundtrip (pw : PairWidth) :
    PairWidth.fromOpc pw.toOpc = some pw := by
  cases pw <;> rfl

theorem fpPairWidth_roundtrip (pw : FpPairWidth) :
    FpPairWidth.fromOpc pw.toOpc = some pw := by
  cases pw <;> rfl

theorem fpAccessSize_roundtrip (sz : FpAccessSize) :
    FpAccessSize.fromSizeOpc sz.toSizeOpc.1 sz.toSizeOpc.2 = some sz := by
  cases sz <;> rfl

theorem ldxr_sets_exclusive_monitor (s : ArchState) (size : AccessSize) (rt rn : GprIdx)
    (acq : Bool) (h : rt.toNat < 31)
    (hsp : checkSpAlign s rn = none)
    (hal : checkNaturalAlign s (readGprOrSp64 s rn) size.bytes false = none) :
    match execLoadStore (flatMemBus) (.ldxr acq size rt rn) s with
    | Except.ok s' =>
      s'.excl.valid = true ∧ s'.excl.addr = readGprOrSp64 s rn ∧ s'.excl.sizeBytes = size.bytes
    | Except.error _ => False := by
  simp [execLoadStore, hsp, hal, flatMemBus, writeGpr64, h]

theorem stxr_succeeds_writes_zero (s : ArchState) (size : AccessSize) (ws wt rn : GprIdx)
    (rel : Bool) (hws : ws.toNat < 31)
    (hguard : ws ≠ wt ∧ ws ≠ rn)
    (hsp : checkSpAlign s rn = none)
    (hal : checkNaturalAlign s (readGprOrSp64 s rn) size.bytes true = none)
    (hvalid : s.excl.valid = true)
    (haddr : s.excl.addr = readGprOrSp64 s rn)
    (hsize : s.excl.sizeBytes = size.bytes) :
    match execLoadStore (flatMemBus) (.stxr rel size ws wt rn) s with
    | Except.ok s' =>
      readGpr32 s' ws = 0#32 ∧ s'.excl = ExclusiveMonitor.clear
    | Except.error _ => False := by
  have hg1 : ¬(ws != 31#5 && (ws == wt || ws == rn)) = true := by
    simp [hguard.1, hguard.2]
  simp [execLoadStore, flatMemBus, hg1, hsp, hal, hvalid, haddr, hsize,
    writeGpr32, writeGpr64, readGpr32, readGpr64, hws]

theorem stxr_fails_without_monitor_writes_one (s : ArchState) (size : AccessSize)
    (ws wt rn : GprIdx) (rel : Bool) (hws : ws.toNat < 31)
    (hguard : ws ≠ wt ∧ ws ≠ rn)
    (hsp : checkSpAlign s rn = none)
    (hal : checkNaturalAlign s (readGprOrSp64 s rn) size.bytes true = none)
    (hinvalid : s.excl.valid = false) :
    match execLoadStore (flatMemBus) (.stxr rel size ws wt rn) s with
    | Except.ok s' =>
      readGpr32 s' ws = 1#32 ∧ s'.mem.readByte (readGprOrSp64 s rn) = s.mem.readByte (readGprOrSp64 s rn)
    | Except.error _ => False := by
  have hg1 : ¬(ws != 31#5 && (ws == wt || ws == rn)) = true := by
    simp [hguard.1, hguard.2]
  simp [execLoadStore, hg1, hsp, hal, hinvalid,
    writeGpr32, writeGpr64, readGpr32, readGpr64, hws]

theorem stxr_fails_addr_mismatch_writes_one (s : ArchState) (size : AccessSize)
    (ws wt rn : GprIdx) (rel : Bool) (hws : ws.toNat < 31)
    (hguard : ws ≠ wt ∧ ws ≠ rn)
    (hsp : checkSpAlign s rn = none)
    (hal : checkNaturalAlign s (readGprOrSp64 s rn) size.bytes true = none)
    (hvalid : s.excl.valid = true)
    (hmismatch : s.excl.addr ≠ readGprOrSp64 s rn) :
    match execLoadStore (flatMemBus) (.stxr rel size ws wt rn) s with
    | Except.ok s' =>
      readGpr32 s' ws = 1#32 ∧ s'.excl = ExclusiveMonitor.clear
    | Except.error _ => False := by
  have hg1 : ¬(ws != 31#5 && (ws == wt || ws == rn)) = true := by
    simp [hguard.1, hguard.2]
  simp [execLoadStore, hg1, hsp, hal, hvalid, hmismatch,
    writeGpr32, writeGpr64, readGpr32, readGpr64, hws]

theorem stxr_overlap_rejected (s : ArchState) (size : AccessSize) (ws rn : GprIdx) (rel : Bool)
    (hws : ws ≠ 31#5) :
    isFault (execLoadStore (flatMemBus) (.stxr rel size ws ws rn) s) = true := by
  simp [execLoadStore, isFault, hws]

theorem clrex_clears_exclusive_monitor (s : ArchState) (crm : BitVec 4) :
    match execLoadStore (flatMemBus) (.clrex crm) s with
    | Except.ok s' => s'.excl = ExclusiveMonitor.clear
    | Except.error _ => False := by
  simp [execLoadStore]

theorem cas_match_swaps_and_returns_old (s : ArchState) (ord : MemOrdering)
    (rs rt rn : GprIdx) (hrs : rs.toNat < 31)
    (hsp : checkSpAlign s rn = none)
    (hal : checkLse2Align s (readGprOrSp64 s rn) 8 true = none)
    (hmatch : s.mem.readLe64 (readGprOrSp64 s rn) = readGpr64 s rs) :
    match execLoadStore (flatMemBus) (.cas ord .x64 rs rt rn) s with
    | Except.ok s' =>
      s'.mem.readLe64 (readGprOrSp64 s rn) = readGpr64 s rt ∧
      readGpr64 s' rs = readGpr64 s rs
    | Except.error _ => False := by
  simp only [execLoadStore, hsp, AccessSize.bytes, hal, flatMemBus, readMemLe, writeMemLe, maskToWidth_64,
    AccessSize.bits, extractLsb'_zeroExtend_64_128, hmatch]
  simp [writeGpr64, readGpr64, hrs, clearExclOnStore_mem, mem_readLe64_writeLe64]

theorem cas_mismatch_preserves_mem_and_returns_old (s : ArchState) (ord : MemOrdering)
    (rs rt rn : GprIdx) (hrs : rs.toNat < 31)
    (hsp : checkSpAlign s rn = none)
    (hal : checkLse2Align s (readGprOrSp64 s rn) 8 true = none)
    (hmismatch : s.mem.readLe64 (readGprOrSp64 s rn) ≠ readGpr64 s rs) :
    match execLoadStore (flatMemBus) (.cas ord .x64 rs rt rn) s with
    | Except.ok s' =>
      s'.mem.readLe64 (readGprOrSp64 s rn) = s.mem.readLe64 (readGprOrSp64 s rn) ∧
      readGpr64 s' rs = s.mem.readLe64 (readGprOrSp64 s rn)
    | Except.error _ => False := by
  have hne : (s.mem.readLe64 (readGprOrSp64 s rn) == readGpr64 s rs) = false :=
    beq_eq_false_iff_ne.mpr hmismatch
  simp only [execLoadStore, hsp, AccessSize.bytes, hal, flatMemBus, readMemLe, maskToWidth_64,
    AccessSize.bits, extractLsb'_zeroExtend_64_128,
    hne, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  simp [writeGpr64, readGpr64, hrs]

theorem ldadd_returns_old_and_adds (s : ArchState) (ord : MemOrdering)
    (rs rt rn : GprIdx) (hrt : rt.toNat < 31)
    (hsp : checkSpAlign s rn = none)
    (hal : checkLse2Align s (readGprOrSp64 s rn) 8 true = none) :
    match execLoadStore (flatMemBus) (.ldAtomic .add ord .x64 rs rt rn) s with
    | Except.ok s' =>
      readGpr64 s' rt = s.mem.readLe64 (readGprOrSp64 s rn) ∧
      s'.mem.readLe64 (readGprOrSp64 s rn) =
        s.mem.readLe64 (readGprOrSp64 s rn) + readGpr64 s rs
    | Except.error _ => False := by
  simp only [execLoadStore, hsp, AccessSize.bytes, hal, flatMemBus, readMemLe, writeMemLe, maskToWidth_64, computeAtomic,
    AccessSize.bits, extractLsb'_zeroExtend_64_128, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  simp [writeGpr64, readGpr64, hrt, clearExclOnStore_mem, mem_readLe64_writeLe64]

theorem ldclr_clears_bits (s : ArchState) (ord : MemOrdering)
    (rs rt rn : GprIdx) (hrt : rt.toNat < 31)
    (hsp : checkSpAlign s rn = none)
    (hal : checkLse2Align s (readGprOrSp64 s rn) 8 true = none) :
    match execLoadStore (flatMemBus) (.ldAtomic .clr ord .x64 rs rt rn) s with
    | Except.ok s' =>
      readGpr64 s' rt = s.mem.readLe64 (readGprOrSp64 s rn) ∧
      s'.mem.readLe64 (readGprOrSp64 s rn) =
        s.mem.readLe64 (readGprOrSp64 s rn) &&& (~~~(readGpr64 s rs))
    | Except.error _ => False := by
  simp only [execLoadStore, hsp, AccessSize.bytes, hal, flatMemBus, readMemLe, writeMemLe, maskToWidth_64, computeAtomic,
    AccessSize.bits, extractLsb'_zeroExtend_64_128, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  simp [writeGpr64, readGpr64, hrt, clearExclOnStore_mem, mem_readLe64_writeLe64]

theorem ldeor_xors_bits (s : ArchState) (ord : MemOrdering)
    (rs rt rn : GprIdx) (hrt : rt.toNat < 31)
    (hsp : checkSpAlign s rn = none)
    (hal : checkLse2Align s (readGprOrSp64 s rn) 8 true = none) :
    match execLoadStore (flatMemBus) (.ldAtomic .eor ord .x64 rs rt rn) s with
    | Except.ok s' =>
      readGpr64 s' rt = s.mem.readLe64 (readGprOrSp64 s rn) ∧
      s'.mem.readLe64 (readGprOrSp64 s rn) =
        s.mem.readLe64 (readGprOrSp64 s rn) ^^^ readGpr64 s rs
    | Except.error _ => False := by
  simp only [execLoadStore, hsp, AccessSize.bytes, hal, flatMemBus, readMemLe, writeMemLe, maskToWidth_64, computeAtomic,
    AccessSize.bits, extractLsb'_zeroExtend_64_128, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  simp [writeGpr64, readGpr64, hrt, clearExclOnStore_mem, mem_readLe64_writeLe64]

theorem ldset_sets_bits (s : ArchState) (ord : MemOrdering)
    (rs rt rn : GprIdx) (hrt : rt.toNat < 31)
    (hsp : checkSpAlign s rn = none)
    (hal : checkLse2Align s (readGprOrSp64 s rn) 8 true = none) :
    match execLoadStore (flatMemBus) (.ldAtomic .set ord .x64 rs rt rn) s with
    | Except.ok s' =>
      readGpr64 s' rt = s.mem.readLe64 (readGprOrSp64 s rn) ∧
      s'.mem.readLe64 (readGprOrSp64 s rn) =
        s.mem.readLe64 (readGprOrSp64 s rn) ||| readGpr64 s rs
    | Except.error _ => False := by
  simp only [execLoadStore, hsp, AccessSize.bytes, hal, flatMemBus, readMemLe, writeMemLe, maskToWidth_64, computeAtomic,
    AccessSize.bits, extractLsb'_zeroExtend_64_128, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  simp [writeGpr64, readGpr64, hrt, clearExclOnStore_mem, mem_readLe64_writeLe64]

theorem swp_exchanges (s : ArchState) (ord : MemOrdering)
    (rs rt rn : GprIdx) (hrt : rt.toNat < 31)
    (hsp : checkSpAlign s rn = none)
    (hal : checkLse2Align s (readGprOrSp64 s rn) 8 true = none) :
    match execLoadStore (flatMemBus) (.swp ord .x64 rs rt rn) s with
    | Except.ok s' =>
      readGpr64 s' rt = s.mem.readLe64 (readGprOrSp64 s rn) ∧
      s'.mem.readLe64 (readGprOrSp64 s rn) = readGpr64 s rs
    | Except.error _ => False := by
  simp only [execLoadStore, hsp, AccessSize.bytes, hal, flatMemBus, readMemLe, writeMemLe, maskToWidth_64,
    AccessSize.bits, extractLsb'_zeroExtend_64_128, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  simp [writeGpr64, readGpr64, hrt, clearExclOnStore_mem, mem_readLe64_writeLe64]

theorem ldr_base_31_reads_sp (s : ArchState) (rt : GprIdx) (imm12 : BitVec 12)
    (hrt : rt.toNat < 31) (hsp : checkSpAlign s 31#5 = none) :
    match execLoadStore (flatMemBus) (.ldstReg true false false .x64 rt 31#5 (.uimm imm12)) s with
    | Except.ok s' =>
      readGpr64 s' rt = s.mem.readLe64 (readSp s + (BitVec.zeroExtend 64 imm12 <<< 3))
    | Except.error _ => False := by
  simp only [execLoadStore, hsp, calcAddr, flatMemBus, readMemLe, loadResultToGpr, maskToWidth_64,
    AccessSize.bytes, AccessSize.bits, AccessSize.scale, readGprOrSp64, applyWriteback,
    extractLsb'_zeroExtend_64_128, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  simp [writeGpr64, readGpr64, hrt]

theorem str_rt_31_stores_zero (s : ArchState) (rn : GprIdx) (imm12 : BitVec 12)
    (hsp : checkSpAlign s rn = none) :
    match execLoadStore (flatMemBus) (.ldstReg false false false .x64 31#5 rn (.uimm imm12)) s with
    | Except.ok s' =>
      s'.mem.readLe64 (readGprOrSp64 s rn + (BitVec.zeroExtend 64 imm12 <<< 3)) = 0#64
    | Except.error _ => False := by
  simp only [execLoadStore, hsp, calcAddr, flatMemBus, writeMemLe, maskToWidth_64,
    AccessSize.bytes, AccessSize.bits, AccessSize.scale, readGpr64_xzr, applyWriteback,
    extractLsb'_zeroExtend_64_128, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  simp [clearExclOnStore_mem, mem_readLe64_writeLe64]

theorem ldp_overlap_rejected (s : ArchState) (pw : PairWidth) (rt rn : GprIdx)
    (mode : PairAddrMode) :
    isFault (execLoadStore (flatMemBus) (.ldp pw rt rt rn mode) s) = true := by
  simp [execLoadStore, isFault]

theorem ldp_writeback_overlap_rejected (s : ArchState) (pw : PairWidth) (rt rt2 : GprIdx)
    (imm7 : BitVec 7) (hrt : rt ≠ 31#5) (hrt2 : rt2 ≠ 31#5) :
    isFault (execLoadStore (flatMemBus) (.ldp pw rt rt2 rt (.preIndex imm7)) s) = true ∧
    isFault (execLoadStore (flatMemBus) (.ldp pw rt rt2 rt2 (.postIndex imm7)) s) = true := by
  simp [execLoadStore, isFault, hrt, hrt2]

theorem stp_xzr_sp_preindex_succeeds (s : ArchState) (hsp : checkSpAlign s 31#5 = none) :
    isFault (execLoadStore (flatMemBus) (.stp .x64 31#5 31#5 31#5 (.preIndex 0x7e#7)) s) = false := by
  simp [execLoadStore, hsp, flatMemBus, isFault]

theorem ldpFp_same_index_as_base_succeeds (s : ArchState) :
    isFault (execLoadStore
      (flatMemBus)
      (.ldpFp .q128 0#5 1#5 0#5 (.postIndex 0x02#7))
      (writeSysReg s SysRegId.CPACR_EL1 3145728#64)) = false := by
  have htrap : fpSimdLoadStoreTrap? (writeSysReg s SysRegId.CPACR_EL1 3145728#64) = none := by
    unfold fpSimdLoadStoreTrap?
    cases hel : s.pstate.el <;> simp [readSysReg, writeSysReg, hel]
  simp [execLoadStore, htrap, checkSpAlign, flatMemBus, isFault]

theorem ldrFp_fpen_traps (s : ArchState)
    (hel : s.pstate.el = .el0)
    (hcpacr : BitVec.extractLsb' 20 2 (readSysReg s SysRegId.CPACR_EL1) = 0#2) :
    ∃ f, f.ec = .ecFpSimd ∧
      execLoadStore (flatMemBus) (.ldrFp .q128 0#5 1#5 (.uimm 0#12)) s = Except.error f := by
  refine ⟨mkFault .ecFpSimd 0x1e00000#25 0#64 s.pc, rfl, ?_⟩
  simp [execLoadStore, fpSimdLoadStoreTrap?, hel, hcpacr]

theorem ldrLit_sw64_reads_4_bytes (s : ArchState) (rt : GprIdx)
    (hpc : s.pc = 0#64) :
    isFault (execLoadStore
      (flatMemBus (fun _ => true))
      (.ldrLit .sw64 rt 1#19)
      s) = false := by
  have hal : isAligned 4#64 4 = true := by decide
  simp [execLoadStore, flatMemBus, hpc, isFault, hal]

theorem str_overlapping_clears_excl (s : ArchState) (rt rn : GprIdx) (imm12 : BitVec 12)
    (hsp : checkSpAlign s rn = none)
    (hvalid : s.excl.valid = true)
    (haddr : s.excl.addr = readGprOrSp64 s rn + (BitVec.zeroExtend 64 imm12 <<< 3))
    (hsize : s.excl.sizeBytes = 8) :
    match execLoadStore (flatMemBus) (.ldstReg false false false .x64 rt rn (.uimm imm12)) s with
    | Except.ok s' => s'.excl = ExclusiveMonitor.clear
    | Except.error _ => False := by
  simp only [execLoadStore, hsp, calcAddr, flatMemBus, writeMemLe, maskToWidth_64,
    AccessSize.bytes, AccessSize.bits, AccessSize.scale, applyWriteback,
    Bool.false_eq_true, Bool.false_and, ↓reduceIte, clearExclOnStore,
    hvalid, haddr, hsize, Bool.true_and]
  simp

theorem stp_pair_stores_both (s : ArchState) (rt rt2 rn : GprIdx) (imm7 : BitVec 7)
    (hsp : checkSpAlign s rn = none) :
    match execLoadStore (flatMemBus) (.stp .x64 rt rt2 rn (.signedOffset imm7)) s with
    | Except.ok s' =>
      let addr := readGprOrSp64 s rn + (BitVec.signExtend 64 imm7 <<< 3)
      s'.mem.readLe64 (addr + 8#64) = readGpr64 s rt2
    | Except.error _ => False := by
  simp only [execLoadStore, hsp, calcPairAddr, flatMemBus, writeMemLe, PairWidth.elemBytes,
    PairWidth.scale, applyWriteback, extractLsb'_zeroExtend_64_128,
    Bool.false_eq_true, Bool.false_and, Bool.and_self, ↓reduceIte]
  simp [clearExclOnStore_mem, mem_readLe64_writeLe64, maskToWidth]

theorem ldp_pair_loads_both (s : ArchState) (rt rt2 rn : GprIdx) (imm7 : BitVec 7)
    (hrt : rt.toNat < 31) (hrt2 : rt2.toNat < 31) (hne : rt ≠ rt2)
    (hsp : checkSpAlign s rn = none) :
    match execLoadStore (flatMemBus) (.ldp .x64 rt rt2 rn (.signedOffset imm7)) s with
    | Except.ok s' =>
      let addr := readGprOrSp64 s rn + (BitVec.signExtend 64 imm7 <<< 3)
      readGpr64 s' rt = s.mem.readLe64 addr ∧
      readGpr64 s' rt2 = s.mem.readLe64 (addr + 8#64)
    | Except.error _ => False := by
  have hbeq : (rt == rt2) = false := beq_eq_false_iff_ne.mpr hne
  simp only [execLoadStore, hsp, calcPairAddr, flatMemBus, readMemLe, PairWidth.elemBytes,
    PairWidth.scale, applyWriteback, hbeq, Bool.false_eq_true, Bool.false_and, Bool.false_or,
    ↓reduceIte, extractLsb'_zeroExtend_64_128]
  exact ⟨by rw [readGpr64_write_other _ _ _ _ hne.symm, readGpr64_write_same _ _ _ hrt],
         by rw [readGpr64_write_same _ _ _ hrt2]⟩

theorem ldr32_zero_extends_upper (s : ArchState) (rt rn : GprIdx) (imm12 : BitVec 12)
    (hrt : rt.toNat < 31) (hsp : checkSpAlign s rn = none) :
    match execLoadStore (flatMemBus) (.ldstReg true false false .w32 rt rn (.uimm imm12)) s with
    | Except.ok s' =>
      BitVec.extractLsb' 32 32 (readGpr64 s' rt) = 0#32
    | Except.error _ => False := by
  simp only [execLoadStore, hsp, calcAddr, flatMemBus, readMemLe, loadResultToGpr, maskToWidth,
    AccessSize.bytes, AccessSize.bits, AccessSize.scale, applyWriteback,
    writeGpr64, readGpr64, hrt, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, Bool.false_and, Bool.and_self]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  simp [hi]

theorem ldrsw_sign_extends (s : ArchState) (rt rn : GprIdx) (imm12 : BitVec 12)
    (hrt : rt.toNat < 31) (hsp : checkSpAlign s rn = none) :
    match execLoadStore (flatMemBus) (.ldstReg true true true .w32 rt rn (.uimm imm12)) s with
    | Except.ok s' =>
      readGpr64 s' rt =
        BitVec.signExtend 64 (s.mem.readLe32 (readGprOrSp64 s rn + (BitVec.zeroExtend 64 imm12 <<< 2)))
    | Except.error _ => False := by
  have hext : ∀ (x : BitVec 32),
      BitVec.extractLsb' 0 32 (BitVec.extractLsb' 0 64 (BitVec.zeroExtend 128 x)) = x := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_setWidth]
    have h64 : i < 64 := by omega
    have h128 : i < 128 := by omega
    simp [hi, h64, h128]
  simp only [execLoadStore, hsp, calcAddr, flatMemBus, readMemLe, loadResultToGpr, signExtendFromWidth,
    AccessSize.bytes, AccessSize.bits, AccessSize.scale, applyWriteback,
    Bool.false_eq_true, Bool.false_and, Bool.and_self, ↓reduceIte, hext]
  exact readGpr64_write_same _ _ _ hrt

theorem ldrb_zero_extends (s : ArchState) (rt rn : GprIdx) (imm12 : BitVec 12)
    (hrt : rt.toNat < 31) (hsp : checkSpAlign s rn = none) :
    match execLoadStore (flatMemBus) (.ldstReg true false false .b8 rt rn (.uimm imm12)) s with
    | Except.ok s' =>
      BitVec.extractLsb' 8 56 (readGpr64 s' rt) = 0#56
    | Except.error _ => False := by
  simp only [execLoadStore, hsp, calcAddr, flatMemBus, readMemLe, loadResultToGpr, maskToWidth,
    AccessSize.bytes, AccessSize.bits, AccessSize.scale, applyWriteback,
    writeGpr64, readGpr64, hrt, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, Bool.false_and, Bool.and_self]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  simp [hi]

theorem ldrsb_sign_extends (s : ArchState) (rt rn : GprIdx) (imm12 : BitVec 12)
    (hrt : rt.toNat < 31) (hsp : checkSpAlign s rn = none) :
    match execLoadStore (flatMemBus) (.ldstReg true true true .b8 rt rn (.uimm imm12)) s with
    | Except.ok s' =>
      readGpr64 s' rt =
        BitVec.signExtend 64 (s.mem.readByte (readGprOrSp64 s rn + (BitVec.zeroExtend 64 imm12 <<< 0)))
    | Except.error _ => False := by
  have hext : ∀ (x : BitVec 8),
      BitVec.extractLsb' 0 8 (BitVec.extractLsb' 0 64 (BitVec.zeroExtend 128 x)) = x := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_setWidth]
    have h64 : i < 64 := by omega
    have h128 : i < 128 := by omega
    simp [hi, h64, h128]
  simp only [execLoadStore, hsp, calcAddr, flatMemBus, readMemLe, loadResultToGpr, signExtendFromWidth,
    AccessSize.bytes, AccessSize.bits, AccessSize.scale, applyWriteback,
    Bool.false_eq_true, Bool.false_and, Bool.and_self, ↓reduceIte, hext]
  exact readGpr64_write_same _ _ _ hrt

theorem flatMemBus_pan_faults (s : ArchState) (addr : BitVec 64)
    (hpan : s.pstate.pan = true) (hel : s.pstate.el = .el1) :
    isFault (match (flatMemBus (fun _ => false) true (fun _ => true)).read s addr 8 false false with
      | Except.ok (_, s') => Except.ok s'
      | Except.error f => Except.error f) = true := by
  simp [flatMemBus, isFault, hpan, hel]

theorem flatMemBus_device_misaligned_faults (s : ArchState) :
    isFault (match (flatMemBus (fun _ => true) false (fun _ => false)).read s 3#64 8 false false with
      | Except.ok (_, s') => Except.ok s'
      | Except.error f => Except.error f) = true := by
  simp [flatMemBus, isFault, isAligned]

theorem ldtr_honors_uao (s : ArchState) (rt rn : GprIdx) (imm9 : BitVec 9)
    (hsp : checkSpAlign s rn = none)
    (hpan : s.pstate.pan = true) (hel : s.pstate.el = .el1) (huao : s.pstate.uao = true) :
    isFault (execLoadStore (flatMemBus (fun _ => false) true (fun _ => true))
      (.ldtr false false .x64 rt rn imm9) s) = true := by
  simp [execLoadStore, hsp, flatMemBus, isFault, hpan, hel, huao]

theorem ldtr_unpriv_bypasses_pan (s : ArchState) (rt rn : GprIdx) (imm9 : BitVec 9)
    (hsp : checkSpAlign s rn = none)
    (hpan : s.pstate.pan = true) (hel : s.pstate.el = .el1) (huao : s.pstate.uao = false) :
    isFault (execLoadStore (flatMemBus (fun _ => false) true (fun _ => true))
      (.ldtr false false .x64 rt rn imm9) s) = false := by
  simp [execLoadStore, hsp, flatMemBus, isFault, hpan, hel, huao]

theorem ldrLit_loads_pc_relative (s : ArchState) (rt : GprIdx) (imm19 : BitVec 19)
    (hrt : rt.toNat < 31) :
    match execLoadStore (flatMemBus) (.ldrLit .x64 rt imm19) s with
    | Except.ok s' =>
      readGpr64 s' rt = s.mem.readLe64 (s.pc + (BitVec.signExtend 64 imm19 <<< 2))
    | Except.error _ => False := by
  simp only [execLoadStore, flatMemBus, readMemLe, extractLsb'_zeroExtend_64_128,
    Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  exact readGpr64_write_same _ _ _ hrt

private theorem extract_slice_step_l {m n s l : Nat} (a : BitVec m) (b : BitVec n)
    (h : n ≤ s) :
    BitVec.extractLsb' s l (a ++ b) = BitVec.extractLsb' (s - n) l a :=
  extractLsb'_append_left a b s l h

private theorem extract_slice_step_r {m n s l : Nat} (a : BitVec m) (b : BitVec n)
    (h : s + l ≤ n) :
    BitVec.extractLsb' s l (a ++ b) = BitVec.extractLsb' s l b :=
  extractLsb'_append_right a b s l h

private theorem extract_eq_l {m n : Nat} (a : BitVec m) (b : BitVec n) :
    BitVec.extractLsb' n m (a ++ b) = a :=
  extractLsb'_append_eq_left a b

private theorem extract_eq_r {m n : Nat} (a : BitVec m) (b : BitVec n) :
    BitVec.extractLsb' 0 n (a ++ b) = b :=
  extractLsb'_append_eq_right a b

private theorem ne_clrex_bit27_1 {w : BitVec 32} (h : BitVec.extractLsb' 27 1 w = 1#1) :
    (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 :=
  ne_clrex_of_bit 27 rfl (by rw [h]; decide)

private theorem ne_clrex_bit28_0 {w : BitVec 32} (h : BitVec.extractLsb' 28 1 w = 0#1) :
    (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 :=
  ne_clrex_of_bit 28 rfl (by rw [h]; decide)

private theorem ne_clrex_bit30_0 {w : BitVec 32} (h : BitVec.extractLsb' 30 1 w = 0#1) :
    (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 :=
  ne_clrex_of_bit 30 rfl (by rw [h]; decide)

private theorem ne_clrex_bit31_0 {w : BitVec 32} (h : BitVec.extractLsb' 31 1 w = 0#1) :
    (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 :=
  ne_clrex_of_bit 31 rfl (by rw [h]; decide)

private theorem ne_ldapr_bit24_1 {w : BitVec 32} (h : BitVec.extractLsb' 24 1 w = 1#1) :
    (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 :=
  ne_ldapr_of_bit 24 rfl (by rw [h]; decide)

private theorem ne_ldapr_bit23_0 {w : BitVec 32} (h : BitVec.extractLsb' 23 1 w = 0#1) :
    (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 :=
  ne_ldapr_of_bit 23 rfl (by rw [h]; decide)

private theorem ne_ldapr_bit26_1 {w : BitVec 32} (h : BitVec.extractLsb' 26 1 w = 1#1) :
    (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 :=
  ne_ldapr_of_bit 26 rfl (by rw [h]; decide)

private theorem ne_ldapr_bit11_1 {w : BitVec 32} (h : BitVec.extractLsb' 11 1 w = 1#1) :
    (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 :=
  ne_ldapr_of_bit 11 rfl (by rw [h]; decide)

private theorem ne_ldapr_bit15_0 {w : BitVec 32} (h : BitVec.extractLsb' 15 1 w = 0#1) :
    (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 :=
  ne_ldapr_of_bit 15 rfl (by rw [h]; decide)

private theorem ne_ldapr_bit14_0 {w : BitVec 32} (h : BitVec.extractLsb' 14 1 w = 0#1) :
    (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 :=
  ne_ldapr_of_bit 14 rfl (by rw [h]; decide)

private theorem extract_cross_7_2 {m : Nat} (a : BitVec m) (b : BitVec 6) (c : BitVec 2) :
    BitVec.extractLsb' 1 7 (a ++ b ++ c) = b ++ BitVec.extractLsb' 1 1 c := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', show decide (j < 7) = true from by simp; omega, Bool.true_and]
  have hL : (a ++ b ++ c).getLsbD (1 + j) =
      if j < 1 then c.getLsbD (1 + j) else b.getLsbD (j - 1) := by
    rw [BitVec.getLsbD_append]
    by_cases h0 : j < 1
    · rw [ite_eq_left (by omega), ite_eq_left h0]
    · rw [ite_eq_right (by omega), ite_eq_right h0, BitVec.getLsbD_append, ite_eq_left (by omega)]
      congr 1; omega
  have hR : (b ++ BitVec.extractLsb' 1 1 c).getLsbD j =
      if j < 1 then c.getLsbD (1 + j) else b.getLsbD (j - 1) := by
    rw [BitVec.getLsbD_append]
    by_cases h0 : j < 1
    · rw [ite_eq_left h0, ite_eq_left h0, BitVec.getLsbD_extractLsb',
        show decide (j < 1) = true from by simp; omega, Bool.true_and]
    · rw [ite_eq_right h0, ite_eq_right h0]
  rw [hL, hR]

private theorem extract_cross_7_1 {m : Nat} (a : BitVec m) (b : BitVec 6) (c : BitVec 1) :
    BitVec.extractLsb' 0 7 (a ++ b ++ c) = b ++ c := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', show decide (j < 7) = true from by simp; omega, Bool.true_and, Nat.zero_add]
  have hL : (a ++ b ++ c).getLsbD j = if j < 1 then c.getLsbD j else b.getLsbD (j - 1) := by
    rw [BitVec.getLsbD_append]
    by_cases h0 : j < 1
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0, BitVec.getLsbD_append, ite_eq_left (by omega)]
  have hR : (b ++ c).getLsbD j = if j < 1 then c.getLsbD j else b.getLsbD (j - 1) := by
    rw [BitVec.getLsbD_append]
  rw [hL, hR]

macro "bv_extract" : tactic =>
  `(tactic| (repeat (first
    | rw [extract_eq_l]
    | rw [extract_eq_r]
    | rw [extract_slice_step_l _ _ (by decide)]
    | rw [extract_slice_step_r _ _ (by decide)]
    | rfl
    | decide)))

private theorem decode_encode_ldstReg_uimm_aux (size : AccessSize) (rt rn : GprIdx)
    (imm12 : BitVec 12) :
    decodeLoadStore (size.toBits ++ 0b111001#6 ++ 1#2 ++ imm12 ++ rn ++ rt) =
      some (.ldstReg true false false size rt rn (.uimm imm12)) := by
  let w : BitVec 32 := size.toBits ++ 0b111001#6 ++ 1#2 ++ imm12 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
  have hld : (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := ne_ldapr_bit24_1 (by dsimp [w]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
  have h24_2 : BitVec.extractLsb' 24 2 w = 1#2 := by dsimp [w]; bv_extract
  have h24_6 : BitVec.extractLsb' 24 6 w = 0b111001#6 := by dsimp [w]; bv_extract
  have h26 : BitVec.extractLsb' 26 1 w = 0#1 := by dsimp [w]; bv_extract
  have h22 : BitVec.extractLsb' 22 2 w = 1#2 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 7 w = 0b1110010#7 := by
    dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
    exact extract_cross_7_2 _ _ _
  have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
  have himm : BitVec.extractLsb' 10 12 w = imm12 := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl hld h27 h24_2 h24_6 h26 h22 h23 h30 himm hrn hrt
  simp [hcl, hld, h27, h24_2, h24_6, h26, h22, h23, h30, himm, hrn, hrt, accessSize_roundtrip]

theorem decode_encode_ldstReg_uimm (size : AccessSize) (rt rn : GprIdx) (imm12 : BitVec 12) :
    (encodeLoadStore (.ldstReg true false false size rt rn (.uimm imm12))).bind decodeLoadStore =
      some (.ldstReg true false false size rt rn (.uimm imm12)) :=
  decode_encode_ldstReg_uimm_aux size rt rn imm12

theorem decode_encode_ldstReg_unscaled (size : AccessSize) (rt rn : GprIdx) (imm9 : BitVec 9) :
    (encodeLoadStore (.ldstReg true false false size rt rn (.unscaled imm9))).bind decodeLoadStore =
      some (.ldstReg true false false size rt rn (.unscaled imm9)) := by
  change decodeLoadStore (size.toBits ++ 0b111000#6 ++ 1#2 ++ 0#1 ++ imm9 ++ 0#2 ++ rn ++ rt) = _
  let w : BitVec 32 := size.toBits ++ 0b111000#6 ++ 1#2 ++ 0#1 ++ imm9 ++ 0#2 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
  have hld : (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := ne_ldapr_bit23_0 (by dsimp [w]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
  have h24_2 : BitVec.extractLsb' 24 2 w = 0#2 := by dsimp [w]; bv_extract
  have h24_6 : BitVec.extractLsb' 24 6 w = 0b111000#6 := by dsimp [w]; bv_extract
  have h26 : BitVec.extractLsb' 26 1 w = 0#1 := by dsimp [w]; bv_extract
  have h22 : BitVec.extractLsb' 22 2 w = 1#2 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 7 w = 0b1110000#7 := by
    dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
    rw [extract_cross_7_2]; rfl
  have h21 : BitVec.extractLsb' 21 1 w = 0#1 := by dsimp [w]; bv_extract
  have h10 : BitVec.extractLsb' 10 2 w = 0#2 := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
  have himm : BitVec.extractLsb' 12 9 w = imm9 := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl hld h27 h24_2 h24_6 h26 h22 h23 h21 h10 h30 himm hrn hrt
  simp [hcl, hld, h27, h24_2, h24_6, h26, h22, h23, h21, h10, h30, himm, hrn, hrt, accessSize_roundtrip]

theorem decode_encode_ldstReg_pre (size : AccessSize) (rt rn : GprIdx) (imm9 : BitVec 9) :
    (encodeLoadStore (.ldstReg true false false size rt rn (.preIndex imm9))).bind decodeLoadStore =
      some (.ldstReg true false false size rt rn (.preIndex imm9)) := by
  change decodeLoadStore (size.toBits ++ 0b111000#6 ++ 1#2 ++ 0#1 ++ imm9 ++ 3#2 ++ rn ++ rt) = _
  let w : BitVec 32 := size.toBits ++ 0b111000#6 ++ 1#2 ++ 0#1 ++ imm9 ++ 3#2 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
  have hld : (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := ne_ldapr_bit23_0 (by dsimp [w]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
  have h24_2 : BitVec.extractLsb' 24 2 w = 0#2 := by dsimp [w]; bv_extract
  have h24_6 : BitVec.extractLsb' 24 6 w = 0b111000#6 := by dsimp [w]; bv_extract
  have h26 : BitVec.extractLsb' 26 1 w = 0#1 := by dsimp [w]; bv_extract
  have h22 : BitVec.extractLsb' 22 2 w = 1#2 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 7 w = 0b1110000#7 := by
    dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
    rw [extract_cross_7_2]; rfl
  have h21 : BitVec.extractLsb' 21 1 w = 0#1 := by dsimp [w]; bv_extract
  have h10 : BitVec.extractLsb' 10 2 w = 3#2 := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
  have himm : BitVec.extractLsb' 12 9 w = imm9 := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl hld h27 h24_2 h24_6 h26 h22 h23 h21 h10 h30 himm hrn hrt
  simp [hcl, hld, h27, h24_2, h24_6, h26, h22, h23, h21, h10, h30, himm, hrn, hrt, accessSize_roundtrip]

theorem decode_encode_ldstReg_post (size : AccessSize) (rt rn : GprIdx) (imm9 : BitVec 9) :
    (encodeLoadStore (.ldstReg true false false size rt rn (.postIndex imm9))).bind decodeLoadStore =
      some (.ldstReg true false false size rt rn (.postIndex imm9)) := by
  change decodeLoadStore (size.toBits ++ 0b111000#6 ++ 1#2 ++ 0#1 ++ imm9 ++ 1#2 ++ rn ++ rt) = _
  let w : BitVec 32 := size.toBits ++ 0b111000#6 ++ 1#2 ++ 0#1 ++ imm9 ++ 1#2 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
  have hld : (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := ne_ldapr_bit23_0 (by dsimp [w]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
  have h24_2 : BitVec.extractLsb' 24 2 w = 0#2 := by dsimp [w]; bv_extract
  have h24_6 : BitVec.extractLsb' 24 6 w = 0b111000#6 := by dsimp [w]; bv_extract
  have h26 : BitVec.extractLsb' 26 1 w = 0#1 := by dsimp [w]; bv_extract
  have h22 : BitVec.extractLsb' 22 2 w = 1#2 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 7 w = 0b1110000#7 := by
    dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
    rw [extract_cross_7_2]; rfl
  have h21 : BitVec.extractLsb' 21 1 w = 0#1 := by dsimp [w]; bv_extract
  have h10 : BitVec.extractLsb' 10 2 w = 1#2 := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
  have himm : BitVec.extractLsb' 12 9 w = imm9 := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl hld h27 h24_2 h24_6 h26 h22 h23 h21 h10 h30 himm hrn hrt
  simp [hcl, hld, h27, h24_2, h24_6, h26, h22, h23, h21, h10, h30, himm, hrn, hrt, accessSize_roundtrip]

theorem decode_encode_ldstReg_regOff (size : AccessSize) (rt rn rm : GprIdx) :
    (encodeLoadStore (.ldstReg true false false size rt rn (.regOffset rm .uxtx true))).bind decodeLoadStore =
      some (.ldstReg true false false size rt rn (.regOffset rm .uxtx true)) := by
  change decodeLoadStore (size.toBits ++ 0b111000#6 ++ 1#2 ++ 1#1 ++ rm ++ ExtendType.uxtx.encode ++ 1#1 ++ 2#2 ++ rn ++ rt) = _
  let w : BitVec 32 := size.toBits ++ 0b111000#6 ++ 1#2 ++ 1#1 ++ rm ++ ExtendType.uxtx.encode ++ 1#1 ++ 2#2 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
  have hld : (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := ne_ldapr_bit11_1 (by dsimp [w]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
  have h24_2 : BitVec.extractLsb' 24 2 w = 0#2 := by dsimp [w]; bv_extract
  have h24_6 : BitVec.extractLsb' 24 6 w = 0b111000#6 := by dsimp [w]; bv_extract
  have h26 : BitVec.extractLsb' 26 1 w = 0#1 := by dsimp [w]; bv_extract
  have h22 : BitVec.extractLsb' 22 2 w = 1#2 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 7 w = 0b1110000#7 := by
    dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
    rw [extract_cross_7_2]; rfl
  have h21 : BitVec.extractLsb' 21 1 w = 1#1 := by dsimp [w]; bv_extract
  have h10 : BitVec.extractLsb' 10 2 w = 2#2 := by dsimp [w]; bv_extract
  have h12 : BitVec.extractLsb' 12 1 w = 1#1 := by dsimp [w]; bv_extract
  have h13 : BitVec.extractLsb' 13 3 w = ExtendType.uxtx.encode := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
  have hrm : BitVec.extractLsb' 16 5 w = rm := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  rw [show size.toBits ++ 0b111000#6 ++ 1#2 ++ 1#1 ++ rm ++ ExtendType.uxtx.encode ++ 1#1 ++ 2#2 ++ rn ++ rt = w from rfl]
  simp [hcl, hld, h27, h24_2, h24_6, h26, h22, h23, h21, h10, h12, h13, h30, hrm, hrn, hrt, accessSize_roundtrip, ExtendType.encode, ExtendType.decode, extendOptionValid]


theorem decode_encode_ldrLit (rt : BitVec 5) (imm19 : BitVec 19) :
    (encodeLoadStore (.ldrLit .x64 rt imm19)).bind decodeLoadStore =
      some (.ldrLit .x64 rt imm19) := by
  change decodeLoadStore (1#2 ++ 0b011000#6 ++ imm19 ++ rt) = _
  let w : BitVec 32 := 1#2 ++ 0b011000#6 ++ imm19 ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit31_0 (by dsimp [w]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 3#3 := by dsimp [w]; bv_extract
  have h24 : BitVec.extractLsb' 24 2 w = 0#2 := by dsimp [w]; bv_extract
  have h26 : BitVec.extractLsb' 26 1 w = 0#1 := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = 1#2 := by dsimp [w]; bv_extract
  have himm : BitVec.extractLsb' 5 19 w = imm19 := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl h27 h24 h26 h30 himm hrt
  simp only [hcl, h27, h24, h26, h30, himm, hrt, beq_self_eq_true, beq_iff_eq, Bool.and_true, ↓reduceIte]; rfl

theorem decode_encode_ldtr (size : AccessSize) (rt rn : GprIdx) (imm9 : BitVec 9) :
    (encodeLoadStore (.ldtr false false size rt rn imm9)).bind decodeLoadStore =
      some (.ldtr false false size rt rn imm9) := by
  change decodeLoadStore (size.toBits ++ 0b111000#6 ++ 1#2 ++ 0#1 ++ imm9 ++ 2#2 ++ rn ++ rt) = _
  let w : BitVec 32 := size.toBits ++ 0b111000#6 ++ 1#2 ++ 0#1 ++ imm9 ++ 2#2 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
  have hld : (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := ne_ldapr_bit23_0 (by dsimp [w]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
  have h24_2 : BitVec.extractLsb' 24 2 w = 0#2 := by dsimp [w]; bv_extract
  have h24_6 : BitVec.extractLsb' 24 6 w = 0b111000#6 := by dsimp [w]; bv_extract
  have h26 : BitVec.extractLsb' 26 1 w = 0#1 := by dsimp [w]; bv_extract
  have h22 : BitVec.extractLsb' 22 2 w = 1#2 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 7 w = 0b1110000#7 := by
    dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
    rw [extract_cross_7_2]; rfl
  have h21 : BitVec.extractLsb' 21 1 w = 0#1 := by dsimp [w]; bv_extract
  have h10 : BitVec.extractLsb' 10 2 w = 2#2 := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
  have himm : BitVec.extractLsb' 12 9 w = imm9 := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl hld h27 h24_2 h24_6 h26 h22 h23 h21 h10 h30 himm hrn hrt
  simp [hcl, hld, h27, h24_2, h24_6, h26, h22, h23, h21, h10, h30, himm, hrn, hrt, accessSize_roundtrip]

theorem decode_encode_sttr (size : AccessSize) (rt rn : GprIdx) (imm9 : BitVec 9) :
    (encodeLoadStore (.sttr size rt rn imm9)).bind decodeLoadStore =
      some (.sttr size rt rn imm9) := by
  change decodeLoadStore (size.toBits ++ 0b111000#6 ++ 0#2 ++ 0#1 ++ imm9 ++ 2#2 ++ rn ++ rt) = _
  let w : BitVec 32 := size.toBits ++ 0b111000#6 ++ 0#2 ++ 0#1 ++ imm9 ++ 2#2 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
  have hld : (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := ne_ldapr_bit23_0 (by dsimp [w]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
  have h24_2 : BitVec.extractLsb' 24 2 w = 0#2 := by dsimp [w]; bv_extract
  have h24_6 : BitVec.extractLsb' 24 6 w = 0b111000#6 := by dsimp [w]; bv_extract
  have h26 : BitVec.extractLsb' 26 1 w = 0#1 := by dsimp [w]; bv_extract
  have h22 : BitVec.extractLsb' 22 2 w = 0#2 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 7 w = 0b1110000#7 := by
    dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
    rw [extract_cross_7_2]; rfl
  have h21 : BitVec.extractLsb' 21 1 w = 0#1 := by dsimp [w]; bv_extract
  have h10 : BitVec.extractLsb' 10 2 w = 2#2 := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
  have himm : BitVec.extractLsb' 12 9 w = imm9 := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl hld h27 h24_2 h24_6 h26 h22 h23 h21 h10 h30 himm hrn hrt
  simp [hcl, hld, h27, h24_2, h24_6, h26, h22, h23, h21, h10, h30, himm, hrn, hrt, accessSize_roundtrip]

theorem decode_encode_ldp_signed (rt rt2 rn : GprIdx) (imm7 : BitVec 7) :
    (encodeLoadStore (.ldp .x64 rt rt2 rn (.signedOffset imm7))).bind decodeLoadStore =
      some (.ldp .x64 rt rt2 rn (.signedOffset imm7)) := by
  change decodeLoadStore (PairWidth.x64.toOpc ++ 0b10100#5 ++ 2#2 ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt) = _
  let w : BitVec 32 := PairWidth.x64.toOpc ++ 0b10100#5 ++ 2#2 ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit30_0 (by dsimp [w, PairWidth.toOpc]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 5#3 := by dsimp [w]; bv_extract
  have h26 : BitVec.extractLsb' 26 1 w = 0#1 := by dsimp [w]; bv_extract
  have h25 : BitVec.extractLsb' 25 1 w = 0#1 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 2 w = 2#2 := by dsimp [w]; bv_extract
  have h22 : BitVec.extractLsb' 22 1 w = 1#1 := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = 2#2 := by dsimp [w, PairWidth.toOpc]; bv_extract
  have himm : BitVec.extractLsb' 15 7 w = imm7 := by dsimp [w]; bv_extract
  have hrt2 : BitVec.extractLsb' 10 5 w = rt2 := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl h27 h26 h25 h23 h22 h30 himm hrt2 hrn hrt
  simp [hcl, h27, h26, h25, h23, h22, h30, himm, hrt2, hrn, hrt, PairWidth.fromOpc]

theorem decode_encode_ldp_pre_post (rt rt2 rn : GprIdx) (imm7 : BitVec 7) :
    (encodeLoadStore (.ldp .x64 rt rt2 rn (.preIndex imm7))).bind decodeLoadStore =
      some (.ldp .x64 rt rt2 rn (.preIndex imm7)) ∧
    (encodeLoadStore (.ldp .x64 rt rt2 rn (.postIndex imm7))).bind decodeLoadStore =
      some (.ldp .x64 rt rt2 rn (.postIndex imm7)) := by
  constructor
  · change decodeLoadStore (PairWidth.x64.toOpc ++ 0b10100#5 ++ 3#2 ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt) = _
    let w : BitVec 32 := PairWidth.x64.toOpc ++ 0b10100#5 ++ 3#2 ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit30_0 (by dsimp [w, PairWidth.toOpc]; bv_extract)
    have h27 : BitVec.extractLsb' 27 3 w = 5#3 := by dsimp [w]; bv_extract
    have h26 : BitVec.extractLsb' 26 1 w = 0#1 := by dsimp [w]; bv_extract
    have h25 : BitVec.extractLsb' 25 1 w = 0#1 := by dsimp [w]; bv_extract
    have h23 : BitVec.extractLsb' 23 2 w = 3#2 := by dsimp [w]; bv_extract
    have h22 : BitVec.extractLsb' 22 1 w = 1#1 := by dsimp [w]; bv_extract
    have h30 : BitVec.extractLsb' 30 2 w = 2#2 := by dsimp [w, PairWidth.toOpc]; bv_extract
    have himm : BitVec.extractLsb' 15 7 w = imm7 := by dsimp [w]; bv_extract
    have hrt2 : BitVec.extractLsb' 10 5 w = rt2 := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl h27 h26 h25 h23 h22 h30 himm hrt2 hrn hrt
    simp [hcl, h27, h26, h25, h23, h22, h30, himm, hrt2, hrn, hrt, PairWidth.fromOpc]
  · change decodeLoadStore (PairWidth.x64.toOpc ++ 0b10100#5 ++ 1#2 ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt) = _
    let w : BitVec 32 := PairWidth.x64.toOpc ++ 0b10100#5 ++ 1#2 ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit30_0 (by dsimp [w, PairWidth.toOpc]; bv_extract)
    have h27 : BitVec.extractLsb' 27 3 w = 5#3 := by dsimp [w]; bv_extract
    have h26 : BitVec.extractLsb' 26 1 w = 0#1 := by dsimp [w]; bv_extract
    have h25 : BitVec.extractLsb' 25 1 w = 0#1 := by dsimp [w]; bv_extract
    have h23 : BitVec.extractLsb' 23 2 w = 1#2 := by dsimp [w]; bv_extract
    have h22 : BitVec.extractLsb' 22 1 w = 1#1 := by dsimp [w]; bv_extract
    have h30 : BitVec.extractLsb' 30 2 w = 2#2 := by dsimp [w, PairWidth.toOpc]; bv_extract
    have himm : BitVec.extractLsb' 15 7 w = imm7 := by dsimp [w]; bv_extract
    have hrt2 : BitVec.extractLsb' 10 5 w = rt2 := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl h27 h26 h25 h23 h22 h30 himm hrt2 hrn hrt
    simp [hcl, h27, h26, h25, h23, h22, h30, himm, hrt2, hrn, hrt, PairWidth.fromOpc]

theorem decode_encode_ldnp (rt rt2 rn : GprIdx) (imm7 : BitVec 7) :
    (encodeLoadStore (.ldnp .x64 rt rt2 rn imm7)).bind decodeLoadStore =
      some (.ldnp .x64 rt rt2 rn imm7) := by
  change decodeLoadStore (PairWidth.x64.toOpc ++ 0b1010000#7 ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt) = _
  let w : BitVec 32 := PairWidth.x64.toOpc ++ 0b1010000#7 ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit30_0 (by dsimp [w, PairWidth.toOpc]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 5#3 := by dsimp [w]; bv_extract
  have h26 : BitVec.extractLsb' 26 1 w = 0#1 := by dsimp [w]; bv_extract
  have h25 : BitVec.extractLsb' 25 1 w = 0#1 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 2 w = 0#2 := by dsimp [w]; bv_extract
  have h22 : BitVec.extractLsb' 22 1 w = 1#1 := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = 2#2 := by dsimp [w, PairWidth.toOpc]; bv_extract
  have himm : BitVec.extractLsb' 15 7 w = imm7 := by dsimp [w]; bv_extract
  have hrt2 : BitVec.extractLsb' 10 5 w = rt2 := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl h27 h26 h25 h23 h22 h30 himm hrt2 hrn hrt
  simp [hcl, h27, h26, h25, h23, h22, h30, himm, hrt2, hrn, hrt, PairWidth.fromOpc]

theorem decode_encode_ldar (size : AccessSize) (rt rn : GprIdx) :
    (encodeLoadStore (.ldar size rt rn)).bind decodeLoadStore =
      some (.ldar size rt rn) := by
  change decodeLoadStore (size.toBits ++ 0b001000110#9 ++ 31#5 ++ 1#1 ++ 31#5 ++ rn ++ rt) = _
  let w : BitVec 32 := size.toBits ++ 0b001000110#9 ++ 31#5 ++ 1#1 ++ 31#5 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit28_0 (by dsimp [w]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 1#3 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 7 w = 0b0010001#7 := by dsimp [w]; bv_extract
  have h22 : BitVec.extractLsb' 22 1 w = 1#1 := by dsimp [w]; bv_extract
  have h21 : BitVec.extractLsb' 21 1 w = 0#1 := by dsimp [w]; bv_extract
  have h16 : BitVec.extractLsb' 16 5 w = 31#5 := by dsimp [w]; bv_extract
  have h15 : BitVec.extractLsb' 15 1 w = 1#1 := by dsimp [w]; bv_extract
  have h10 : BitVec.extractLsb' 10 5 w = 31#5 := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl h27 h23 h22 h21 h16 h15 h10 h30 hrn hrt
  simp [hcl, h27, h23, h22, h21, h16, h15, h10, h30, hrn, hrt, accessSize_roundtrip]

theorem decode_encode_stlr (size : AccessSize) (rt rn : GprIdx) :
    (encodeLoadStore (.stlr size rt rn)).bind decodeLoadStore =
      some (.stlr size rt rn) := by
  change decodeLoadStore (size.toBits ++ 0b001000100#9 ++ 31#5 ++ 1#1 ++ 31#5 ++ rn ++ rt) = _
  let w : BitVec 32 := size.toBits ++ 0b001000100#9 ++ 31#5 ++ 1#1 ++ 31#5 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit28_0 (by dsimp [w]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 1#3 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 7 w = 0b0010001#7 := by dsimp [w]; bv_extract
  have h22 : BitVec.extractLsb' 22 1 w = 0#1 := by dsimp [w]; bv_extract
  have h21 : BitVec.extractLsb' 21 1 w = 0#1 := by dsimp [w]; bv_extract
  have h16 : BitVec.extractLsb' 16 5 w = 31#5 := by dsimp [w]; bv_extract
  have h15 : BitVec.extractLsb' 15 1 w = 1#1 := by dsimp [w]; bv_extract
  have h10 : BitVec.extractLsb' 10 5 w = 31#5 := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl h27 h23 h22 h21 h16 h15 h10 h30 hrn hrt
  simp [hcl, h27, h23, h22, h21, h16, h15, h10, h30, hrn, hrt, accessSize_roundtrip]

theorem decode_encode_ldapr (size : AccessSize) (rt rn : GprIdx) :
    (encodeLoadStore (.ldapr size rt rn)).bind decodeLoadStore =
      some (.ldapr size rt rn) := by
  change decodeLoadStore (size.toBits ++ 0b111000101#9 ++ 31#5 ++ 0b110000#6 ++ rn ++ rt) = _
  let w : BitVec 32 := size.toBits ++ 0b111000101#9 ++ 31#5 ++ 0b110000#6 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
  have hldapr : (w &&& 0x3ffffc00#32) = 0x38bfc000#32 := eq_ldapr_of_bits size.toBits rn rt
  have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 7 w = 0b1110001#7 := by dsimp [w]; bv_extract
  have h24 : BitVec.extractLsb' 24 6 w = 0b111000#6 := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl hldapr h27 h23 h24 h30 hrn hrt
  simp [hcl, hldapr, h27, h23, h24, h30, hrn, hrt, accessSize_roundtrip]

theorem decode_encode_ldapur (size : AccessSize) (rt rn : GprIdx) (imm9 : BitVec 9) :
    (encodeLoadStore (.ldapur false false size rt rn imm9)).bind decodeLoadStore =
      some (.ldapur false false size rt rn imm9) := by
  change decodeLoadStore (size.toBits ++ 0b011001#6 ++ 1#2 ++ 0#1 ++ imm9 ++ 0#2 ++ rn ++ rt) = _
  let w : BitVec 32 := size.toBits ++ 0b011001#6 ++ 1#2 ++ 0#1 ++ imm9 ++ 0#2 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 3#3 := by dsimp [w]; bv_extract
  have h24_2 : BitVec.extractLsb' 24 2 w = 1#2 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 7 w = 0b0110010#7 := by
    dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
    rw [extract_cross_7_2]; rfl
  have h24_6 : BitVec.extractLsb' 24 6 w = 0b011001#6 := by dsimp [w]; bv_extract
  have h21 : BitVec.extractLsb' 21 1 w = 0#1 := by dsimp [w]; bv_extract
  have h10 : BitVec.extractLsb' 10 2 w = 0#2 := by dsimp [w]; bv_extract
  have h22 : BitVec.extractLsb' 22 2 w = 1#2 := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
  have himm : BitVec.extractLsb' 12 9 w = imm9 := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl h27 h24_2 h23 h24_6 h21 h10 h22 h30 himm hrn hrt
  simp [hcl, h27, h24_2, h23, h24_6, h21, h10, h22, h30, himm, hrn, hrt, accessSize_roundtrip]

theorem decode_encode_stlur (size : AccessSize) (rt rn : GprIdx) (imm9 : BitVec 9) :
    (encodeLoadStore (.stlur size rt rn imm9)).bind decodeLoadStore =
      some (.stlur size rt rn imm9) := by
  change decodeLoadStore (size.toBits ++ 0b011001000#9 ++ imm9 ++ 0#2 ++ rn ++ rt) = _
  let w : BitVec 32 := size.toBits ++ 0b011001000#9 ++ imm9 ++ 0#2 ++ rn ++ rt
  have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
  have h27 : BitVec.extractLsb' 27 3 w = 3#3 := by dsimp [w]; bv_extract
  have h24_2 : BitVec.extractLsb' 24 2 w = 1#2 := by dsimp [w]; bv_extract
  have h23 : BitVec.extractLsb' 23 7 w = 0b0110010#7 := by dsimp [w]; bv_extract
  have h24_6 : BitVec.extractLsb' 24 6 w = 0b011001#6 := by dsimp [w]; bv_extract
  have h21 : BitVec.extractLsb' 21 1 w = 0#1 := by dsimp [w]; bv_extract
  have h10 : BitVec.extractLsb' 10 2 w = 0#2 := by dsimp [w]; bv_extract
  have h22 : BitVec.extractLsb' 22 2 w = 0#2 := by dsimp [w]; bv_extract
  have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
  have himm : BitVec.extractLsb' 12 9 w = imm9 := by dsimp [w]; bv_extract
  have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
  have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
  unfold decodeLoadStore
  dsimp only [w] at hcl h27 h24_2 h23 h24_6 h21 h10 h22 h30 himm hrn hrt
  simp [hcl, h27, h24_2, h23, h24_6, h21, h10, h22, h30, himm, hrn, hrt, accessSize_roundtrip]

theorem decode_encode_ldxr (acq : Bool) (size : AccessSize) (rt rn : GprIdx) :
    (encodeLoadStore (.ldxr acq size rt rn)).bind decodeLoadStore =
      some (.ldxr acq size rt rn) := by
  have helper : ∀ (o0 : BitVec 1),
      decodeLoadStore (size.toBits ++ 0b001000010#9 ++ 31#5 ++ o0 ++ 31#5 ++ rn ++ rt) =
        some (.ldxr (o0 == 1#1) size rt rn) := by
    intro o0
    let w : BitVec 32 := size.toBits ++ 0b001000010#9 ++ 31#5 ++ o0 ++ 31#5 ++ rn ++ rt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit28_0 (by dsimp [w]; bv_extract)
    have h27 : BitVec.extractLsb' 27 3 w = 1#3 := by dsimp [w]; bv_extract
    have h23 : BitVec.extractLsb' 23 7 w = 0b0010000#7 := by dsimp [w]; bv_extract
    have h22 : BitVec.extractLsb' 22 1 w = 1#1 := by dsimp [w]; bv_extract
    have h21 : BitVec.extractLsb' 21 1 w = 0#1 := by dsimp [w]; bv_extract
    have h16 : BitVec.extractLsb' 16 5 w = 31#5 := by dsimp [w]; bv_extract
    have h15 : BitVec.extractLsb' 15 1 w = o0 := by dsimp [w]; bv_extract
    have h10 : BitVec.extractLsb' 10 5 w = 31#5 := by dsimp [w]; bv_extract
    have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl h27 h23 h22 h21 h16 h15 h10 h30 hrn hrt
    simp [hcl, h27, h23, h22, h21, h16, h15, h10, h30, hrn, hrt, accessSize_roundtrip]
  cases acq
  · simpa [encodeLoadStore] using helper 0#1
  · simpa [encodeLoadStore] using helper 1#1

theorem decode_encode_stxr (rel : Bool) (size : AccessSize) (ws wt rn : GprIdx) :
    (encodeLoadStore (.stxr rel size ws wt rn)).bind decodeLoadStore =
      some (.stxr rel size ws wt rn) := by
  have helper : ∀ (o0 : BitVec 1),
      decodeLoadStore (size.toBits ++ 0b001000000#9 ++ ws ++ o0 ++ 31#5 ++ rn ++ wt) =
        some (.stxr (o0 == 1#1) size ws wt rn) := by
    intro o0
    let w : BitVec 32 := size.toBits ++ 0b001000000#9 ++ ws ++ o0 ++ 31#5 ++ rn ++ wt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit28_0 (by dsimp [w]; bv_extract)
    have h27 : BitVec.extractLsb' 27 3 w = 1#3 := by dsimp [w]; bv_extract
    have h23 : BitVec.extractLsb' 23 7 w = 0b0010000#7 := by dsimp [w]; bv_extract
    have h22 : BitVec.extractLsb' 22 1 w = 0#1 := by dsimp [w]; bv_extract
    have h21 : BitVec.extractLsb' 21 1 w = 0#1 := by dsimp [w]; bv_extract
    have h15 : BitVec.extractLsb' 15 1 w = o0 := by dsimp [w]; bv_extract
    have h10 : BitVec.extractLsb' 10 5 w = 31#5 := by dsimp [w]; bv_extract
    have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
    have hws : BitVec.extractLsb' 16 5 w = ws := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hwt : BitVec.extractLsb' 0 5 w = wt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl h27 h23 h22 h21 h15 h10 h30 hws hrn hwt
    simp [hcl, h27, h23, h22, h21, h15, h10, h30, hws, hrn, hwt, accessSize_roundtrip]
  cases rel
  · simpa [encodeLoadStore] using helper 0#1
  · simpa [encodeLoadStore] using helper 1#1

theorem decode_encode_ldxp (acq is64 : Bool) (rt rt2 rn : GprIdx) :
    (encodeLoadStore (.ldxp acq is64 rt rt2 rn)).bind decodeLoadStore =
      some (.ldxp acq is64 rt rt2 rn) := by
  have helper : ∀ (sz : BitVec 2) (o0 : BitVec 1),
      BitVec.extractLsb' 1 1 sz = 1#1 →
      decodeLoadStore (sz ++ 0b001000011#9 ++ 31#5 ++ o0 ++ rt2 ++ rn ++ rt) =
        some (.ldxp (o0 == 1#1) (BitVec.extractLsb' 0 1 sz == 1#1) rt rt2 rn) := by
    intro sz o0 hsz1
    let w : BitVec 32 := sz ++ 0b001000011#9 ++ 31#5 ++ o0 ++ rt2 ++ rn ++ rt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit28_0 (by dsimp [w]; bv_extract)
    have h31 : BitVec.extractLsb' 31 1 w = 1#1 := by
      dsimp [w]
      rw [extract_slice_step_l _ _ (by decide)]
      rw [extract_slice_step_l _ _ (by decide)]
      rw [extract_slice_step_l _ _ (by decide)]
      rw [extract_slice_step_l _ _ (by decide)]
      rw [extract_slice_step_l _ _ (by decide)]
      rw [extract_slice_step_l _ _ (by decide)]
      exact hsz1
    have h30 : BitVec.extractLsb' 30 1 w = BitVec.extractLsb' 0 1 sz := by dsimp [w]; bv_extract
    have h27 : BitVec.extractLsb' 27 3 w = 1#3 := by dsimp [w]; bv_extract
    have h23 : BitVec.extractLsb' 23 7 w = 0b0010000#7 := by dsimp [w]; bv_extract
    have h22 : BitVec.extractLsb' 22 1 w = 1#1 := by dsimp [w]; bv_extract
    have h21 : BitVec.extractLsb' 21 1 w = 1#1 := by dsimp [w]; bv_extract
    have h16 : BitVec.extractLsb' 16 5 w = 31#5 := by dsimp [w]; bv_extract
    have h15 : BitVec.extractLsb' 15 1 w = o0 := by dsimp [w]; bv_extract
    have hrt2 : BitVec.extractLsb' 10 5 w = rt2 := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl h31 h30 h27 h23 h22 h21 h16 h15 hrt2 hrn hrt
    simp [hcl, h31, h30, h27, h23, h22, h21, h16, h15, hrt2, hrn, hrt]
  cases acq <;> cases is64
  · simpa [encodeLoadStore] using helper 2#2 0#1 rfl
  · simpa [encodeLoadStore] using helper 3#2 0#1 rfl
  · simpa [encodeLoadStore] using helper 2#2 1#1 rfl
  · simpa [encodeLoadStore] using helper 3#2 1#1 rfl

theorem decode_encode_stxp (rel is64 : Bool) (ws wt wt2 rn : GprIdx) :
    (encodeLoadStore (.stxp rel is64 ws wt wt2 rn)).bind decodeLoadStore =
      some (.stxp rel is64 ws wt wt2 rn) := by
  have helper : ∀ (sz : BitVec 2) (o0 : BitVec 1),
      BitVec.extractLsb' 1 1 sz = 1#1 →
      decodeLoadStore (sz ++ 0b001000001#9 ++ ws ++ o0 ++ wt2 ++ rn ++ wt) =
        some (.stxp (o0 == 1#1) (BitVec.extractLsb' 0 1 sz == 1#1) ws wt wt2 rn) := by
    intro sz o0 hsz1
    let w : BitVec 32 := sz ++ 0b001000001#9 ++ ws ++ o0 ++ wt2 ++ rn ++ wt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit28_0 (by dsimp [w]; bv_extract)
    have h31 : BitVec.extractLsb' 31 1 w = 1#1 := by
      dsimp [w]
      rw [extract_slice_step_l _ _ (by decide)]
      rw [extract_slice_step_l _ _ (by decide)]
      rw [extract_slice_step_l _ _ (by decide)]
      rw [extract_slice_step_l _ _ (by decide)]
      rw [extract_slice_step_l _ _ (by decide)]
      rw [extract_slice_step_l _ _ (by decide)]
      exact hsz1
    have h30 : BitVec.extractLsb' 30 1 w = BitVec.extractLsb' 0 1 sz := by dsimp [w]; bv_extract
    have h27 : BitVec.extractLsb' 27 3 w = 1#3 := by dsimp [w]; bv_extract
    have h23 : BitVec.extractLsb' 23 7 w = 0b0010000#7 := by dsimp [w]; bv_extract
    have h22 : BitVec.extractLsb' 22 1 w = 0#1 := by dsimp [w]; bv_extract
    have h21 : BitVec.extractLsb' 21 1 w = 1#1 := by dsimp [w]; bv_extract
    have h15 : BitVec.extractLsb' 15 1 w = o0 := by dsimp [w]; bv_extract
    have hws : BitVec.extractLsb' 16 5 w = ws := by dsimp [w]; bv_extract
    have hwt2 : BitVec.extractLsb' 10 5 w = wt2 := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hwt : BitVec.extractLsb' 0 5 w = wt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl h31 h30 h27 h23 h22 h21 h15 hws hwt2 hrn hwt
    simp [hcl, h31, h30, h27, h23, h22, h21, h15, hws, hwt2, hrn, hwt]
  cases rel <;> cases is64
  · simpa [encodeLoadStore] using helper 2#2 0#1 rfl
  · simpa [encodeLoadStore] using helper 3#2 0#1 rfl
  · simpa [encodeLoadStore] using helper 2#2 1#1 rfl
  · simpa [encodeLoadStore] using helper 3#2 1#1 rfl

theorem decode_encode_clrex (crm : BitVec 4) :
    (encodeLoadStore (.clrex crm)).bind decodeLoadStore = some (.clrex crm) := by
  change decodeLoadStore (0xd5033#20 ++ crm ++ 0x5f#8) = _
  have hmask := eq_clrex_of_bits crm
  have hcrm : BitVec.extractLsb' 8 4 (0xd5033#20 ++ crm ++ 0x5f#8 : BitVec 32) = crm := by bv_extract
  unfold decodeLoadStore
  simp only [hmask, hcrm, beq_self_eq_true, ↓reduceIte]

theorem decode_encode_ldAtomic (op : AtomicOp) (ord : MemOrdering) (size : AccessSize)
    (rs rt rn : GprIdx) :
    (encodeLoadStore (.ldAtomic op ord size rs rt rn)).bind decodeLoadStore =
      some (.ldAtomic op ord size rs rt rn) := by
  have helper0 : ∀ (r : BitVec 1),
      decodeLoadStore (size.toBits ++ 0b111000#6 ++ 0#1 ++ r ++ 1#1 ++ rs ++ 0#1 ++ op.toBits ++ 0#2 ++ rn ++ rt) =
        some (.ldAtomic op (MemOrdering.fromAR 0#1 r) size rs rt rn) := by
    intro r
    let w : BitVec 32 := size.toBits ++ 0b111000#6 ++ 0#1 ++ r ++ 1#1 ++ rs ++ 0#1 ++ op.toBits ++ 0#2 ++ rn ++ rt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
    have hld : (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := ne_ldapr_bit15_0 (by dsimp [w]; bv_extract)
    have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
    have h24 : BitVec.extractLsb' 24 6 w = 0b111000#6 := by dsimp [w]; bv_extract
    have h23_7 : BitVec.extractLsb' 23 7 w = 0b1110000#7 := by
      dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
      rw [extract_cross_7_1]; rfl
    have h21 : BitVec.extractLsb' 21 1 w = 1#1 := by dsimp [w]; bv_extract
    have h10 : BitVec.extractLsb' 10 2 w = 0#2 := by dsimp [w]; bv_extract
    have h15 : BitVec.extractLsb' 15 1 w = 0#1 := by dsimp [w]; bv_extract
    have h23_1 : BitVec.extractLsb' 23 1 w = 0#1 := by dsimp [w]; bv_extract
    have h22_1 : BitVec.extractLsb' 22 1 w = r := by dsimp [w]; bv_extract
    have h12 : BitVec.extractLsb' 12 3 w = op.toBits := by dsimp [w]; bv_extract
    have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
    have hrs : BitVec.extractLsb' 16 5 w = rs := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl hld h27 h24 h23_7 h21 h10 h15 h23_1 h22_1 h12 h30 hrs hrn hrt
    simp [hcl, hld, h27, h24, h23_7, h21, h10, h15, h23_1, h22_1, h12, h30, hrs, hrn, hrt,
      accessSize_roundtrip, atomicOp_roundtrip]
  have helper1 : ∀ (r : BitVec 1),
      decodeLoadStore (size.toBits ++ 0b111000#6 ++ 1#1 ++ r ++ 1#1 ++ rs ++ 0#1 ++ op.toBits ++ 0#2 ++ rn ++ rt) =
        some (.ldAtomic op (MemOrdering.fromAR 1#1 r) size rs rt rn) := by
    intro r
    let w : BitVec 32 := size.toBits ++ 0b111000#6 ++ 1#1 ++ r ++ 1#1 ++ rs ++ 0#1 ++ op.toBits ++ 0#2 ++ rn ++ rt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
    have hld : (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := ne_ldapr_bit15_0 (by dsimp [w]; bv_extract)
    have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
    have h24 : BitVec.extractLsb' 24 6 w = 0b111000#6 := by dsimp [w]; bv_extract
    have h23_7 : BitVec.extractLsb' 23 7 w = 0b1110001#7 := by
      dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
      rw [extract_cross_7_1]; rfl
    have h21 : BitVec.extractLsb' 21 1 w = 1#1 := by dsimp [w]; bv_extract
    have h10 : BitVec.extractLsb' 10 2 w = 0#2 := by dsimp [w]; bv_extract
    have h15 : BitVec.extractLsb' 15 1 w = 0#1 := by dsimp [w]; bv_extract
    have h23_1 : BitVec.extractLsb' 23 1 w = 1#1 := by dsimp [w]; bv_extract
    have h22_1 : BitVec.extractLsb' 22 1 w = r := by dsimp [w]; bv_extract
    have h12 : BitVec.extractLsb' 12 3 w = op.toBits := by dsimp [w]; bv_extract
    have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
    have hrs : BitVec.extractLsb' 16 5 w = rs := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl hld h27 h24 h23_7 h21 h10 h15 h23_1 h22_1 h12 h30 hrs hrn hrt
    simp [hcl, hld, h27, h24, h23_7, h21, h10, h15, h23_1, h22_1, h12, h30, hrs, hrn, hrt,
      accessSize_roundtrip, atomicOp_roundtrip]
  cases ord
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR] using helper0 0#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR] using helper1 0#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR] using helper0 1#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR] using helper1 1#1

theorem decode_encode_swp (ord : MemOrdering) (size : AccessSize) (rs rt rn : GprIdx) :
    (encodeLoadStore (.swp ord size rs rt rn)).bind decodeLoadStore =
      some (.swp ord size rs rt rn) := by
  have helper0 : ∀ (r : BitVec 1),
      decodeLoadStore (size.toBits ++ 0b111000#6 ++ 0#1 ++ r ++ 1#1 ++ rs ++ 1#1 ++ 0#3 ++ 0#2 ++ rn ++ rt) =
        some (.swp (MemOrdering.fromAR 0#1 r) size rs rt rn) := by
    intro r
    let w : BitVec 32 := size.toBits ++ 0b111000#6 ++ 0#1 ++ r ++ 1#1 ++ rs ++ 1#1 ++ 0#3 ++ 0#2 ++ rn ++ rt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
    have hld : (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := ne_ldapr_bit14_0 (by dsimp [w]; bv_extract)
    have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
    have h24 : BitVec.extractLsb' 24 6 w = 0b111000#6 := by dsimp [w]; bv_extract
    have h23_7 : BitVec.extractLsb' 23 7 w = 0b1110000#7 := by
      dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
      rw [extract_cross_7_1]; rfl
    have h21 : BitVec.extractLsb' 21 1 w = 1#1 := by dsimp [w]; bv_extract
    have h10 : BitVec.extractLsb' 10 2 w = 0#2 := by dsimp [w]; bv_extract
    have h15 : BitVec.extractLsb' 15 1 w = 1#1 := by dsimp [w]; bv_extract
    have h12 : BitVec.extractLsb' 12 3 w = 0#3 := by dsimp [w]; bv_extract
    have h23_1 : BitVec.extractLsb' 23 1 w = 0#1 := by dsimp [w]; bv_extract
    have h22_1 : BitVec.extractLsb' 22 1 w = r := by dsimp [w]; bv_extract
    have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
    have hrs : BitVec.extractLsb' 16 5 w = rs := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl hld h27 h24 h23_7 h21 h10 h15 h12 h23_1 h22_1 h30 hrs hrn hrt
    simp [hcl, hld, h27, h24, h23_7, h21, h10, h15, h12, h23_1, h22_1, h30, hrs, hrn, hrt,
      accessSize_roundtrip]
  have helper1 : ∀ (r : BitVec 1),
      decodeLoadStore (size.toBits ++ 0b111000#6 ++ 1#1 ++ r ++ 1#1 ++ rs ++ 1#1 ++ 0#3 ++ 0#2 ++ rn ++ rt) =
        some (.swp (MemOrdering.fromAR 1#1 r) size rs rt rn) := by
    intro r
    let w : BitVec 32 := size.toBits ++ 0b111000#6 ++ 1#1 ++ r ++ 1#1 ++ rs ++ 1#1 ++ 0#3 ++ 0#2 ++ rn ++ rt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
    have hld : (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := ne_ldapr_bit14_0 (by dsimp [w]; bv_extract)
    have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
    have h24 : BitVec.extractLsb' 24 6 w = 0b111000#6 := by dsimp [w]; bv_extract
    have h23_7 : BitVec.extractLsb' 23 7 w = 0b1110001#7 := by
      dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
      rw [extract_cross_7_1]; rfl
    have h21 : BitVec.extractLsb' 21 1 w = 1#1 := by dsimp [w]; bv_extract
    have h10 : BitVec.extractLsb' 10 2 w = 0#2 := by dsimp [w]; bv_extract
    have h15 : BitVec.extractLsb' 15 1 w = 1#1 := by dsimp [w]; bv_extract
    have h12 : BitVec.extractLsb' 12 3 w = 0#3 := by dsimp [w]; bv_extract
    have h23_1 : BitVec.extractLsb' 23 1 w = 1#1 := by dsimp [w]; bv_extract
    have h22_1 : BitVec.extractLsb' 22 1 w = r := by dsimp [w]; bv_extract
    have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
    have hrs : BitVec.extractLsb' 16 5 w = rs := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl hld h27 h24 h23_7 h21 h10 h15 h12 h23_1 h22_1 h30 hrs hrn hrt
    simp [hcl, hld, h27, h24, h23_7, h21, h10, h15, h12, h23_1, h22_1, h30, hrs, hrn, hrt,
      accessSize_roundtrip]
  cases ord
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR] using helper0 0#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR] using helper1 0#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR] using helper0 1#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR] using helper1 1#1

theorem decode_encode_cas (ord : MemOrdering) (size : AccessSize) (rs rt rn : GprIdx) :
    (encodeLoadStore (.cas ord size rs rt rn)).bind decodeLoadStore =
      some (.cas ord size rs rt rn) := by
  have helper : ∀ (a r : BitVec 1),
      decodeLoadStore (size.toBits ++ 0b0010001#7 ++ a ++ 1#1 ++ rs ++ r ++ 31#5 ++ rn ++ rt) =
        some (.cas (MemOrdering.fromAR a r) size rs rt rn) := by
    intro a r
    let w : BitVec 32 := size.toBits ++ 0b0010001#7 ++ a ++ 1#1 ++ rs ++ r ++ 31#5 ++ rn ++ rt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit28_0 (by dsimp [w]; bv_extract)
    have h27 : BitVec.extractLsb' 27 3 w = 1#3 := by dsimp [w]; bv_extract
    have h23 : BitVec.extractLsb' 23 7 w = 0b0010001#7 := by dsimp [w]; bv_extract
    have h21 : BitVec.extractLsb' 21 1 w = 1#1 := by dsimp [w]; bv_extract
    have h10 : BitVec.extractLsb' 10 5 w = 31#5 := by dsimp [w]; bv_extract
    have h22 : BitVec.extractLsb' 22 1 w = a := by dsimp [w]; bv_extract
    have h15 : BitVec.extractLsb' 15 1 w = r := by dsimp [w]; bv_extract
    have h30 : BitVec.extractLsb' 30 2 w = size.toBits := by dsimp [w]; bv_extract
    have hrs : BitVec.extractLsb' 16 5 w = rs := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl h27 h23 h21 h10 h22 h15 h30 hrs hrn hrt
    simp [hcl, h27, h23, h21, h10, h22, h15, h30, hrs, hrn, hrt, accessSize_roundtrip]
  cases ord
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR] using helper 0#1 0#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR] using helper 1#1 0#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR] using helper 0#1 1#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR] using helper 1#1 1#1

theorem decode_encode_casp (ord : MemOrdering) (is64 : Bool) (rs rt rn : GprIdx)
    (hrs_even : rs.getLsbD 0 = false) (hrt_even : rt.getLsbD 0 = false) :
    (encodeLoadStore (.casp ord is64 rs rt rn)).bind decodeLoadStore =
      some (.casp ord is64 rs rt rn) := by
  have helper : ∀ (sz a r : BitVec 1),
      decodeLoadStore (0#1 ++ sz ++ 0b0010000#7 ++ a ++ 1#1 ++ rs ++ r ++ 31#5 ++ rn ++ rt) =
        some (.casp (MemOrdering.fromAR a r) (sz == 1#1) rs rt rn) := by
    intro sz a r
    let w : BitVec 32 := 0#1 ++ sz ++ 0b0010000#7 ++ a ++ 1#1 ++ rs ++ r ++ 31#5 ++ rn ++ rt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit28_0 (by dsimp [w]; bv_extract)
    have h31 : BitVec.extractLsb' 31 1 w = 0#1 := by dsimp [w]; bv_extract
    have h30 : BitVec.extractLsb' 30 1 w = sz := by dsimp [w]; bv_extract
    have h27 : BitVec.extractLsb' 27 3 w = 1#3 := by dsimp [w]; bv_extract
    have h23 : BitVec.extractLsb' 23 7 w = 0b0010000#7 := by dsimp [w]; bv_extract
    have h21 : BitVec.extractLsb' 21 1 w = 1#1 := by dsimp [w]; bv_extract
    have h10 : BitVec.extractLsb' 10 5 w = 31#5 := by dsimp [w]; bv_extract
    have h22 : BitVec.extractLsb' 22 1 w = a := by dsimp [w]; bv_extract
    have h15 : BitVec.extractLsb' 15 1 w = r := by dsimp [w]; bv_extract
    have hrs : BitVec.extractLsb' 16 5 w = rs := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    rw [show 0#1 ++ sz ++ 0b0010000#7 ++ a ++ 1#1 ++ rs ++ r ++ 31#5 ++ rn ++ rt = w from rfl]
    have hr0 : rs[0] = false := by simpa [BitVec.getLsbD_eq_getElem] using hrs_even
    have ht0 : rt[0] = false := by simpa [BitVec.getLsbD_eq_getElem] using hrt_even
    simp [hcl, h31, h30, h27, h23, h21, h10, h22, h15, hrs, hrn, hrt, hr0, ht0]
  have hr0 : rs[0] = false := by simpa [BitVec.getLsbD_eq_getElem] using hrs_even
  have ht0 : rt[0] = false := by simpa [BitVec.getLsbD_eq_getElem] using hrt_even
  cases ord <;> cases is64
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR, hr0, ht0] using helper 0#1 0#1 0#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR, hr0, ht0] using helper 1#1 0#1 0#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR, hr0, ht0] using helper 0#1 1#1 0#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR, hr0, ht0] using helper 1#1 1#1 0#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR, hr0, ht0] using helper 0#1 0#1 1#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR, hr0, ht0] using helper 1#1 0#1 1#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR, hr0, ht0] using helper 0#1 1#1 1#1
  · simpa [encodeLoadStore, MemOrdering.toAR, MemOrdering.fromAR, hr0, ht0] using helper 1#1 1#1 1#1

theorem decode_encode_ldstFp_uimm (size : FpAccessSize) (rt : VecIdx) (rn : GprIdx)
    (imm12 : BitVec 12) :
    (encodeLoadStore (.ldrFp size rt rn (.uimm imm12))).bind decodeLoadStore =
      some (.ldrFp size rt rn (.uimm imm12)) := by
  have helper0 : ∀ (sz : BitVec 2) (res : FpAccessSize),
      FpAccessSize.fromSizeOpc sz 0#1 = some res →
      decodeLoadStore (sz ++ 0b111101#6 ++ 1#2 ++ imm12 ++ rn ++ rt) =
        some (.ldrFp res rt rn (.uimm imm12)) := by
    intro sz res hres
    let w : BitVec 32 := sz ++ 0b111101#6 ++ 1#2 ++ imm12 ++ rn ++ rt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
    have hld : (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := ne_ldapr_bit26_1 (by dsimp [w]; bv_extract)
    have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
    have h26 : BitVec.extractLsb' 26 1 w = 1#1 := by dsimp [w]; bv_extract
    have h24_2 : BitVec.extractLsb' 24 2 w = 1#2 := by dsimp [w]; bv_extract
    have h24_6 : BitVec.extractLsb' 24 6 w = 0b111101#6 := by dsimp [w]; bv_extract
    have h23_7 : BitVec.extractLsb' 23 7 w = 0b1111010#7 := by
      dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
      rw [extract_cross_7_2]; rfl
    have h23_1 : BitVec.extractLsb' 23 1 w = 0#1 := by dsimp [w]; bv_extract
    have h22_1 : BitVec.extractLsb' 22 1 w = 1#1 := by dsimp [w]; bv_extract
    have h30 : BitVec.extractLsb' 30 2 w = sz := by dsimp [w]; bv_extract
    have himm : BitVec.extractLsb' 10 12 w = imm12 := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl hld h27 h26 h24_2 h24_6 h23_7 h23_1 h22_1 h30 himm hrn hrt
    simp [hcl, hld, h27, h26, h24_2, h24_6, h23_7, h23_1, h22_1, h30, himm, hrn, hrt, hres]
  have helper1 : ∀ (sz : BitVec 2) (res : FpAccessSize),
      FpAccessSize.fromSizeOpc sz 1#1 = some res →
      decodeLoadStore (sz ++ 0b111101#6 ++ 3#2 ++ imm12 ++ rn ++ rt) =
        some (.ldrFp res rt rn (.uimm imm12)) := by
    intro sz res hres
    let w : BitVec 32 := sz ++ 0b111101#6 ++ 3#2 ++ imm12 ++ rn ++ rt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit27_1 (by dsimp [w]; bv_extract)
    have hld : (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 := ne_ldapr_bit26_1 (by dsimp [w]; bv_extract)
    have h27 : BitVec.extractLsb' 27 3 w = 7#3 := by dsimp [w]; bv_extract
    have h26 : BitVec.extractLsb' 26 1 w = 1#1 := by dsimp [w]; bv_extract
    have h24_2 : BitVec.extractLsb' 24 2 w = 1#2 := by dsimp [w]; bv_extract
    have h24_6 : BitVec.extractLsb' 24 6 w = 0b111101#6 := by dsimp [w]; bv_extract
    have h23_7 : BitVec.extractLsb' 23 7 w = 0b1111011#7 := by
      dsimp [w]; repeat (rw [extract_slice_step_l _ _ (by decide)])
      rw [extract_cross_7_2]; rfl
    have h23_1 : BitVec.extractLsb' 23 1 w = 1#1 := by dsimp [w]; bv_extract
    have h22_1 : BitVec.extractLsb' 22 1 w = 1#1 := by dsimp [w]; bv_extract
    have h30 : BitVec.extractLsb' 30 2 w = sz := by dsimp [w]; bv_extract
    have himm : BitVec.extractLsb' 10 12 w = imm12 := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl hld h27 h26 h24_2 h24_6 h23_7 h23_1 h22_1 h30 himm hrn hrt
    simp [hcl, hld, h27, h26, h24_2, h24_6, h23_7, h23_1, h22_1, h30, himm, hrn, hrt, hres]
  cases size
  · simpa [encodeLoadStore, FpAccessSize.toSizeOpc] using helper0 0#2 .b8 rfl
  · simpa [encodeLoadStore, FpAccessSize.toSizeOpc] using helper0 1#2 .h16 rfl
  · simpa [encodeLoadStore, FpAccessSize.toSizeOpc] using helper0 2#2 .s32 rfl
  · simpa [encodeLoadStore, FpAccessSize.toSizeOpc] using helper0 3#2 .d64 rfl
  · simpa [encodeLoadStore, FpAccessSize.toSizeOpc] using helper1 0#2 .q128 rfl

theorem decode_encode_ldpFp_signed (pw : FpPairWidth) (rt rt2 : VecIdx) (rn : GprIdx)
    (imm7 : BitVec 7) :
    (encodeLoadStore (.ldpFp pw rt rt2 rn (.signedOffset imm7))).bind decodeLoadStore =
      some (.ldpFp pw rt rt2 rn (.signedOffset imm7)) := by
  have helper : ∀ (opc : BitVec 2) (res : FpPairWidth),
      FpPairWidth.fromOpc opc = some res →
      decodeLoadStore (opc ++ 0b10110#5 ++ 2#2 ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt) =
        some (.ldpFp res rt rt2 rn (.signedOffset imm7)) := by
    intro opc res hres
    let w : BitVec 32 := opc ++ 0b10110#5 ++ 2#2 ++ 1#1 ++ imm7 ++ rt2 ++ rn ++ rt
    have hcl : (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := ne_clrex_bit28_0 (by dsimp [w]; bv_extract)
    have h27 : BitVec.extractLsb' 27 3 w = 5#3 := by dsimp [w]; bv_extract
    have h26 : BitVec.extractLsb' 26 1 w = 1#1 := by dsimp [w]; bv_extract
    have h25 : BitVec.extractLsb' 25 1 w = 0#1 := by dsimp [w]; bv_extract
    have h23 : BitVec.extractLsb' 23 2 w = 2#2 := by dsimp [w]; bv_extract
    have h22 : BitVec.extractLsb' 22 1 w = 1#1 := by dsimp [w]; bv_extract
    have h30 : BitVec.extractLsb' 30 2 w = opc := by dsimp [w]; bv_extract
    have himm : BitVec.extractLsb' 15 7 w = imm7 := by dsimp [w]; bv_extract
    have hrt2 : BitVec.extractLsb' 10 5 w = rt2 := by dsimp [w]; bv_extract
    have hrn : BitVec.extractLsb' 5 5 w = rn := by dsimp [w]; bv_extract
    have hrt : BitVec.extractLsb' 0 5 w = rt := by dsimp [w]; bv_extract
    unfold decodeLoadStore
    dsimp only [w] at hcl h27 h26 h25 h23 h22 h30 himm hrt2 hrn hrt
    simp [hcl, h27, h26, h25, h23, h22, h30, himm, hrt2, hrn, hrt, hres]
  cases pw
  · simpa [encodeLoadStore, FpPairWidth.toOpc] using helper 0#2 .s32 rfl
  · simpa [encodeLoadStore, FpPairWidth.toOpc] using helper 1#2 .d64 rfl
  · simpa [encodeLoadStore, FpPairWidth.toOpc] using helper 2#2 .q128 rfl

end Arm64
