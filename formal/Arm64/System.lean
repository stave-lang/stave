import Arm64.Base

namespace Arm64

namespace SysRegId

def SCTLR_EL3 : SysRegId := ofNats 3 6 1 0 0
def TCR_EL3   : SysRegId := ofNats 3 6 2 0 2
def TTBR0_EL3 : SysRegId := ofNats 3 6 2 0 0
def MAIR_EL3  : SysRegId := ofNats 3 6 10 2 0
def VBAR_EL3  : SysRegId := ofNats 3 6 12 0 0
def ESR_EL3   : SysRegId := ofNats 3 6 5 2 0
def FAR_EL3   : SysRegId := ofNats 3 6 6 0 0
def ELR_EL3   : SysRegId := ofNats 3 6 4 0 1
def SPSR_EL3  : SysRegId := ofNats 3 6 4 0 0
def SP_EL2    : SysRegId := ofNats 3 6 4 1 0

end SysRegId

inductive Granule where
  | g4k
  | g16k
  | g64k
  deriving DecidableEq, Repr

namespace Granule

def pageShift : Granule → Nat
  | .g4k  => 12
  | .g16k => 14
  | .g64k => 16

def stride : Granule → Nat
  | .g4k  => 9
  | .g16k => 11
  | .g64k => 13

def pageSizeBytes : Granule → Nat
  | .g4k  => 4096
  | .g16k => 16384
  | .g64k => 65536

def blockShift (g : Granule) (level : Nat) : Nat :=
  g.pageShift + (3 - level) * g.stride

def blockAllowed (g : Granule) (level : Nat) (lpa2 : Bool) : Bool :=
  match g, level with
  | .g4k, 0  => lpa2
  | .g4k, 1  => true
  | .g4k, 2  => true
  | .g16k, 2 => true
  | .g64k, 2 => true
  | _, _     => false

def decodeTg0 (b : BitVec 2) : Option Granule :=
  match b.toNat with
  | 0 => some .g4k
  | 1 => some .g64k
  | 2 => some .g16k
  | _ => none

def decodeTg1 (b : BitVec 2) : Option Granule :=
  match b.toNat with
  | 1 => some .g16k
  | 2 => some .g4k
  | 3 => some .g64k
  | _ => none

def startLevel (g : Granule) (txsz : Nat) : Nat :=
  let vaBits := 64 - txsz
  match g with
  | .g4k =>
    if vaBits > 39 then 0
    else if vaBits > 30 then 1
    else if vaBits > 21 then 2
    else 3
  | .g16k =>
    if vaBits > 47 then 0
    else if vaBits > 36 then 1
    else if vaBits > 25 then 2
    else 3
  | .g64k =>
    if vaBits > 42 then 1
    else if vaBits > 29 then 2
    else 3

end Granule

structure TcrFields where
  t0sz : BitVec 6
  t1sz : BitVec 6
  tg0  : Granule
  tg1  : Granule
  ips  : BitVec 3
  epd0 : Bool
  epd1 : Bool
  a1   : Bool
  tbi0 : Bool
  tbi1 : Bool
  lpa2 : Bool := false
  deriving DecidableEq, Repr

def decodeTcrFields (tcr : BitVec 64) : Option TcrFields :=
  let epd0 := tcr.getLsbD 7
  let epd1 := tcr.getLsbD 23
  let tg0Opt := if epd0 then some .g4k else Granule.decodeTg0 (BitVec.extractLsb' 14 2 tcr)
  let tg1Opt := if epd1 then some .g4k else Granule.decodeTg1 (BitVec.extractLsb' 30 2 tcr)
  match tg0Opt, tg1Opt with
  | some tg0, some tg1 =>
    some {
      t0sz := BitVec.extractLsb' 0 6 tcr
      t1sz := BitVec.extractLsb' 16 6 tcr
      tg0  := tg0
      tg1  := tg1
      ips  := BitVec.extractLsb' 32 3 tcr
      epd0 := epd0
      epd1 := epd1
      a1   := tcr.getLsbD 22
      tbi0 := tcr.getLsbD 37
      tbi1 := tcr.getLsbD 38
      lpa2 := false
    }
  | _, _ => none

def decodeTcrEl23Fields (tcr : BitVec 64) : Option TcrFields :=
  match Granule.decodeTg0 (BitVec.extractLsb' 14 2 tcr) with
  | some tg0 =>
    let ps := BitVec.extractLsb' 16 3 tcr
    let hi := BitVec.extractLsb' 32 3 tcr
    some {
      t0sz := BitVec.extractLsb' 0 6 tcr
      t1sz := 16#6
      tg0  := tg0
      tg1  := .g4k
      ips  := if ps == 0#3 && hi != 0#3 then hi else ps
      epd0 := false
      epd1 := true
      a1   := false
      tbi0 := tcr.getLsbD 20
      tbi1 := false
      lpa2 := false
    }
  | none => none

def ipsBits (ips : BitVec 3) : Nat :=
  match ips.toNat with
  | 0 => 32
  | 1 => 36
  | 2 => 40
  | 3 => 42
  | 4 => 44
  | 5 => 48
  | 6 => 52
  | _ => 48

structure VtcrFields where
  t0sz  : BitVec 6
  sl0   : BitVec 2
  tg0   : Granule
  ps    : BitVec 3
  sh0   : BitVec 2
  orgn0 : BitVec 2
  irgn0 : BitVec 2
  ha    : Bool
  hd    : Bool
  deriving DecidableEq, Repr

def decodeVtcrFields (vtcr : BitVec 64) : Option VtcrFields :=
  match Granule.decodeTg0 (BitVec.extractLsb' 14 2 vtcr) with
  | some tg0 =>
    some {
      t0sz  := BitVec.extractLsb' 0 6 vtcr
      sl0   := BitVec.extractLsb' 6 2 vtcr
      tg0   := tg0
      ps    := BitVec.extractLsb' 16 3 vtcr
      sh0   := BitVec.extractLsb' 12 2 vtcr
      orgn0 := BitVec.extractLsb' 10 2 vtcr
      irgn0 := BitVec.extractLsb' 8 2 vtcr
      ha    := vtcr.getLsbD 21
      hd    := vtcr.getLsbD 22
    }
  | none => none

def vtcrStartLevel (g : Granule) (sl0 : BitVec 2) : Option Nat :=
  match g, sl0.toNat with
  | .g4k, 0  => some 2
  | .g4k, 1  => some 1
  | .g4k, 2  => some 0
  | .g16k, 0 => some 3
  | .g16k, 1 => some 2
  | .g16k, 2 => some 1
  | .g64k, 0 => some 3
  | .g64k, 1 => some 2
  | .g64k, 2 => some 1
  | _, _     => none

def vtcrValidSl0T0sz (g : Granule) (sl0 : BitVec 2) (t0sz : Nat) : Bool :=
  match g, sl0.toNat with
  | .g4k, 0  => t0sz >= 30 && t0sz <= 39
  | .g4k, 1  => t0sz >= 21 && t0sz <= 33
  | .g4k, 2  => t0sz >= 16 && t0sz <= 24
  | .g16k, 0 => t0sz >= 35 && t0sz <= 39
  | .g16k, 1 => t0sz >= 24 && t0sz <= 38
  | .g16k, 2 => t0sz >= 16 && t0sz <= 27
  | .g64k, 0 => t0sz >= 31 && t0sz <= 39
  | .g64k, 1 => t0sz >= 18 && t0sz <= 34
  | .g64k, 2 => t0sz >= 16 && t0sz <= 21
  | _, _     => false

def isUpperVa (va : BitVec 64) : Bool :=
  va.getLsbD 55

def stripTopByte (va : BitVec 64) (tbi : Bool) : BitVec 64 :=
  if tbi then
    let signFill : BitVec 8 := if va.getLsbD 55 then 0xff#8 else 0x00#8
    signFill ++ BitVec.extractLsb' 0 56 va
  else va

def allBitsEqual (va : BitVec 64) (lo hi : Nat) (expected : Bool) : Bool :=
  if lo > hi then true
  else
    let rec go (idx : Nat) (fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | f + 1 =>
        if va.getLsbD idx == expected then
          go (idx + 1) f
        else false
    go lo (hi - lo + 1)

def isCanonicalVa (tcr : TcrFields) (va : BitVec 64) : Bool :=
  let upper := isUpperVa va
  let txsz := (if upper then tcr.t1sz else tcr.t0sz).toNat
  let tbi := if upper then tcr.tbi1 else tcr.tbi0
  if txsz < 16 || txsz > 48 then false
  else
    let lo := 64 - txsz
    let hi := if tbi then 55 else 63
    allBitsEqual va lo hi upper

structure TableAttrs where
  pxnTable : Bool
  uxnTable : Bool
  apTable  : BitVec 2
  nsTable  : Bool
  deriving DecidableEq, Repr

structure BlockPageAttrs where
  attrIndx   : BitVec 3
  ap         : BitVec 2
  sh         : BitVec 2
  af         : Bool
  ng         : Bool
  uxn        : Bool
  pxn        : Bool
  contiguous : Bool
  dbm        : Bool
  gp         : Bool := false
  deriving DecidableEq, Repr

def decodeTableAttrs (desc : BitVec 64) : TableAttrs :=
  { nsTable  := desc.getLsbD 63
    apTable  := BitVec.extractLsb' 61 2 desc
    uxnTable := desc.getLsbD 60
    pxnTable := desc.getLsbD 59 }

def decodeBlockPageAttrs (desc : BitVec 64) : BlockPageAttrs :=
  { uxn        := desc.getLsbD 54
    pxn        := desc.getLsbD 53
    contiguous := desc.getLsbD 52
    dbm        := desc.getLsbD 51
    gp         := desc.getLsbD 50
    ng         := desc.getLsbD 11
    af         := desc.getLsbD 10
    sh         := BitVec.extractLsb' 8 2 desc
    ap         := BitVec.extractLsb' 6 2 desc
    attrIndx   := BitVec.extractLsb' 2 3 desc }

def effectiveAp (apTable apLeaf : BitVec 2) : BitVec 2 :=
  let ap0 := if apTable.getLsbD 0 then false else apLeaf.getLsbD 0
  let ap1 := apTable.getLsbD 1 || apLeaf.getLsbD 1
  (if ap1 then 2#2 else 0#2) ||| (if ap0 then 1#2 else 0#2)

def effectiveUxn (uxnTable uxnLeaf : Bool) : Bool :=
  uxnTable || uxnLeaf

def effectivePxn (pxnTable pxnLeaf : Bool) : Bool :=
  pxnTable || pxnLeaf

def decodeMairByte (b : BitVec 8) : MemAttr :=
  let hi := BitVec.extractLsb' 4 4 b
  let lo := BitVec.extractLsb' 0 4 b
  if hi == 0#4 then
    match lo.toNat with
    | 0x0 => .deviceNGnRnE
    | 0x4 => .deviceNGnRE
    | 0x8 => .deviceNGRE
    | 0xc => .deviceGRE
    | _   => .deviceNGnRnE
  else if b == 0x44#8 then .normalNC
  else if hi == 0x08#4 || hi == 0x09#4 || hi == 0x0a#4 || hi == 0x0b#4 then .normalWT
  else .normalWB

def lookupMairAttr (mair : BitVec 64) (attrIndx : BitVec 3) : MemAttr :=
  decodeMairByte (BitVec.extractLsb' (attrIndx.toNat * 8) 8 mair)

def decodeS2MemAttr (b : BitVec 4) : MemAttr :=
  let outer := BitVec.extractLsb' 2 2 b
  let inner := BitVec.extractLsb' 0 2 b
  if outer == 0#2 then
    match inner.toNat with
    | 0 => .deviceNGnRnE
    | 1 => .deviceNGnRE
    | 2 => .deviceNGRE
    | _ => .deviceGRE
  else if outer == 1#2 || inner == 1#2 then .normalNC
  else if outer == 2#2 || inner == 2#2 then .normalWT
  else .normalWB

def memAttrRank : MemAttr → Nat
  | .deviceNGnRnE => 0
  | .deviceNGnRE  => 1
  | .deviceNGRE   => 2
  | .deviceGRE    => 3
  | .normalNC     => 4
  | .normalWT     => 5
  | .normalWB     => 6

def combineStage1And2Attr (a1 a2 : MemAttr) : MemAttr :=
  if memAttrRank a1 ≤ memAttrRank a2 then a1 else a2

def combineStage1And2Ap (s1Ap s2Ap : BitVec 2) : BitVec 2 :=
  let el0Access := s1Ap.getLsbD 0
  let s1Ro := s1Ap.getLsbD 1
  let s2Ro := !s2Ap.getLsbD 1
  let effRo := s1Ro || s2Ro
  (if effRo then 2#2 else 0#2) ||| (if el0Access then 1#2 else 0#2)

inductive AccessType where
  | read
  | write
  | exec
  deriving DecidableEq, Repr

structure AccessCtx where
  el           : ExceptionLevel
  access       : AccessType
  unprivileged : Bool
  pan          : Bool
  uao          : Bool
  wxn          : Bool
  mair         : BitVec 64
  deriving DecidableEq, Repr

inductive VmsaFaultKind where
  | translation
  | accessFlag
  | permission
  | addressSize
  | external
  deriving DecidableEq, Repr

structure VmsaFault where
  kind    : VmsaFaultKind
  level   : Nat
  stage   : Nat
  isWrite : Bool
  far     : BitVec 64
  deriving DecidableEq, Repr

structure TranslationResult where
  pa       : BitVec 64
  attr     : MemAttr
  ap       : BitVec 2
  uxn      : Bool
  pxn      : Bool
  ng       : Bool
  level    : Nat
  pageSize : Nat
  gp       : Bool := false
  deriving DecidableEq, Repr

def checkStage1Permissions (ctx : AccessCtx) (effAp : BitVec 2) (effUxn effPxn : Bool)
    (level : Nat) (va : BitVec 64) : Option VmsaFault :=
  let el0Access := effAp.getLsbD 0
  let readOnly  := effAp.getLsbD 1
  let isWrite   := ctx.access == .write
  let permFault : Option VmsaFault :=
    some { kind := .permission, level := level, stage := 1, isWrite := isWrite, far := va }
  let treatAsEl0 := ctx.el == .el0 || (ctx.el == .el1 && ctx.unprivileged && !ctx.uao)
  if treatAsEl0 then
    if !el0Access then permFault
    else
      match ctx.access with
      | .read  => none
      | .write => if readOnly then permFault else none
      | .exec  =>
        if effUxn then permFault
        else if ctx.wxn && !readOnly then permFault
        else none
  else
    match ctx.access with
    | .read  => if ctx.el == .el1 && ctx.pan && el0Access then permFault else none
    | .write =>
      if readOnly then permFault
      else if ctx.el == .el1 && ctx.pan && el0Access then permFault
      else none
    | .exec  =>
      if ctx.el == .el2 || ctx.el == .el3 then
        if effUxn then permFault
        else if ctx.wxn && !readOnly then permFault
        else none
      else
        if effPxn then permFault
        else if ctx.wxn && !readOnly then permFault
        else if ctx.el == .el1 && el0Access && !readOnly then permFault
        else none

def checkStage2Permissions (s2ap : BitVec 2) (xn : BitVec 2) (ctx : AccessCtx)
    (level : Nat) (ipa : BitVec 64) : Option VmsaFault :=
  let isWrite := ctx.access == .write
  let permFault : Option VmsaFault :=
    some { kind := .permission, level := level, stage := 2, isWrite := isWrite, far := ipa }
  match ctx.access with
  | .read  => if s2ap.getLsbD 0 then none else permFault
  | .write => if s2ap.getLsbD 1 then none else permFault
  | .exec  =>
    match xn.toNat with
    | 0 => none
    | 1 => if ctx.el == .el0 then none else permFault
    | 3 => if ctx.el == .el0 then permFault else none
    | _ => permFault

def descriptorIndex (va : BitVec 64) (g : Granule) (level : Nat) (vaBits : Nat := 48) : Nat :=
  let shift := g.blockShift level
  let rawWidth := if vaBits > shift then vaBits - shift else 0
  let width := min g.stride rawWidth
  let mask := (1 <<< width) - 1
  (va.toNat >>> shift) &&& mask

def descriptorIndexS2 (ipa : BitVec 64) (g : Granule) (level startLvl ipaBits : Nat) : Nat :=
  let shift := g.blockShift level
  let rawWidth := if ipaBits > shift then ipaBits - shift else 0
  let maxWidth := if level == startLvl then g.stride + 4 else g.stride
  let width := min maxWidth rawWidth
  let mask := (1 <<< width) - 1
  (ipa.toNat >>> shift) &&& mask

def descriptorAddr (tableBase : BitVec 64) (va : BitVec 64) (g : Granule) (level : Nat)
    (vaBits : Nat := 48) : BitVec 64 :=
  let idx := descriptorIndex va g level vaBits
  BitVec.ofNat 64 (tableBase.toNat + idx * 8)

def descriptorAddrS2 (tableBase : BitVec 64) (ipa : BitVec 64) (g : Granule)
    (level startLvl ipaBits : Nat) : BitVec 64 :=
  let idx := descriptorIndexS2 ipa g level startLvl ipaBits
  BitVec.ofNat 64 (tableBase.toNat + idx * 8)

def extractOaHighBits (desc : BitVec 64) (g : Granule) (oaBits : Nat) (lpa2 : Bool) : Nat :=
  if oaBits <= 48 then 0
  else
    match g with
    | .g64k => ((desc.toNat >>> 12) &&& 0xf) <<< 48
    | .g4k | .g16k =>
      if lpa2 then
        (((desc.toNat >>> 48) &&& 0x3) <<< 48) ||| (((desc.toNat >>> 8) &&& 0x3) <<< 50)
      else 0

def extractTableBase (desc : BitVec 64) (g : Granule)
    (oaBits : Nat := 48) (lpa2 : Bool := false) : BitVec 64 :=
  let mask := ((1 <<< 48) - 1) - ((1 <<< g.pageShift) - 1)
  let hi := extractOaHighBits desc g oaBits lpa2
  BitVec.ofNat 64 (hi ||| (desc.toNat &&& mask))

def extractOutputAddr (desc : BitVec 64) (va : BitVec 64) (g : Granule) (level : Nat)
    (oaBits : Nat := 48) (lpa2 : Bool := false) : BitVec 64 :=
  let shift := g.blockShift level
  let hiMask := ((1 <<< 48) - 1) - ((1 <<< shift) - 1)
  let loMask := (1 <<< shift) - 1
  let hi := extractOaHighBits desc g oaBits lpa2
  BitVec.ofNat 64 (hi ||| (desc.toNat &&& hiMask) ||| (va.toNat &&& loMask))

def exceedsOaSize (oa : BitVec 64) (maxBits : Nat) : Bool :=
  if maxBits >= 64 then false
  else (oa.toNat >>> maxBits) != 0

def walkStage1Aux (readDesc : BitVec 64 → BitVec 64) (g : Granule) (maxPaBits : Nat)
    (lpa2 : Bool) (ctx : AccessCtx) (va : BitVec 64) (tableBase : BitVec 64)
    (level : Nat) (apTbl : BitVec 2) (uxnTbl pxnTbl : Bool) (vaBits : Nat := 48) :
    Nat → Except VmsaFault TranslationResult
  | 0 =>
    Except.error { kind := .translation, level := level, stage := 1,
                   isWrite := ctx.access == .write, far := va }
  | fuel + 1 =>
    let descAddr := descriptorAddr tableBase va g level vaBits
    let desc := readDesc descAddr
    let isWrite := ctx.access == .write
    if !desc.getLsbD 0 then
      Except.error { kind := .translation, level := level, stage := 1, isWrite := isWrite, far := va }
    else
      let isTableOrPage := desc.getLsbD 1
      if level < 3 && isTableOrPage then
        let tAttrs := decodeTableAttrs desc
        let nextBase := extractTableBase desc g maxPaBits lpa2
        if exceedsOaSize nextBase maxPaBits then
          Except.error { kind := .addressSize, level := level, stage := 1, isWrite := isWrite, far := va }
        else
          let nextApTbl :=
            (if tAttrs.apTable.getLsbD 1 || apTbl.getLsbD 1 then 2#2 else 0#2) |||
            (if tAttrs.apTable.getLsbD 0 || apTbl.getLsbD 0 then 1#2 else 0#2)
          walkStage1Aux readDesc g maxPaBits lpa2 ctx va nextBase (level + 1)
            nextApTbl (uxnTbl || tAttrs.uxnTable) (pxnTbl || tAttrs.pxnTable) vaBits fuel
      else if level < 3 && !isTableOrPage then
        if !g.blockAllowed level lpa2 then
          Except.error { kind := .translation, level := level, stage := 1, isWrite := isWrite, far := va }
        else
          let bAttrs := decodeBlockPageAttrs desc
          let pa := extractOutputAddr desc va g level maxPaBits lpa2
          if exceedsOaSize pa maxPaBits then
            Except.error { kind := .addressSize, level := level, stage := 1, isWrite := isWrite, far := va }
          else if !bAttrs.af then
            Except.error { kind := .accessFlag, level := level, stage := 1, isWrite := isWrite, far := va }
          else
            let effAp := effectiveAp apTbl bAttrs.ap
            let effUxn := effectiveUxn uxnTbl bAttrs.uxn
            let effPxn := effectivePxn pxnTbl bAttrs.pxn
            match checkStage1Permissions ctx effAp effUxn effPxn level va with
            | some fault => Except.error fault
            | none =>
              Except.ok {
                pa       := pa
                attr     := lookupMairAttr ctx.mair bAttrs.attrIndx
                ap       := effAp
                uxn      := effUxn
                pxn      := effPxn
                ng       := bAttrs.ng
                level    := level
                pageSize := 1 <<< g.blockShift level
                gp       := bAttrs.gp
              }
      else if level == 3 && isTableOrPage then
        let bAttrs := decodeBlockPageAttrs desc
        let pa := extractOutputAddr desc va g 3 maxPaBits lpa2
        if exceedsOaSize pa maxPaBits then
          Except.error { kind := .addressSize, level := 3, stage := 1, isWrite := isWrite, far := va }
        else if !bAttrs.af then
          Except.error { kind := .accessFlag, level := 3, stage := 1, isWrite := isWrite, far := va }
        else
          let effAp := effectiveAp apTbl bAttrs.ap
          let effUxn := effectiveUxn uxnTbl bAttrs.uxn
          let effPxn := effectivePxn pxnTbl bAttrs.pxn
          match checkStage1Permissions ctx effAp effUxn effPxn 3 va with
          | some fault => Except.error fault
          | none =>
            Except.ok {
              pa       := pa
              attr     := lookupMairAttr ctx.mair bAttrs.attrIndx
              ap       := effAp
              uxn      := effUxn
              pxn      := effPxn
              ng       := bAttrs.ng
              level    := 3
              pageSize := g.pageSizeBytes
              gp       := bAttrs.gp
            }
      else
        Except.error { kind := .translation, level := level, stage := 1, isWrite := isWrite, far := va }

def walkStage1AuxS2 (readDescS1 : BitVec 64 → Except VmsaFault (BitVec 64))
    (g : Granule) (maxPaBits : Nat) (lpa2 : Bool) (ctx : AccessCtx)
    (cleanVa origVa : BitVec 64) (tableBase : BitVec 64)
    (level : Nat) (apTbl : BitVec 2) (uxnTbl pxnTbl : Bool) (vaBits : Nat) :
    Nat → Except VmsaFault TranslationResult
  | 0 =>
    Except.error { kind := .translation, level := level, stage := 1,
                   isWrite := ctx.access == .write, far := origVa }
  | fuel + 1 =>
    let descAddr := descriptorAddr tableBase cleanVa g level vaBits
    let isWrite := ctx.access == .write
    match readDescS1 descAddr with
    | Except.error f => Except.error { f with far := origVa }
    | Except.ok desc =>
      if !desc.getLsbD 0 then
        Except.error { kind := .translation, level := level, stage := 1,
                       isWrite := isWrite, far := origVa }
      else
        let isTableOrPage := desc.getLsbD 1
        if level < 3 && isTableOrPage then
          let tAttrs := decodeTableAttrs desc
          let nextBase := extractTableBase desc g maxPaBits lpa2
          if exceedsOaSize nextBase maxPaBits then
            Except.error { kind := .addressSize, level := level, stage := 1,
                           isWrite := isWrite, far := origVa }
          else
            let nextApTbl :=
              (if tAttrs.apTable.getLsbD 1 || apTbl.getLsbD 1 then 2#2 else 0#2) |||
              (if tAttrs.apTable.getLsbD 0 || apTbl.getLsbD 0 then 1#2 else 0#2)
            walkStage1AuxS2 readDescS1 g maxPaBits lpa2 ctx cleanVa origVa nextBase (level + 1)
              nextApTbl (uxnTbl || tAttrs.uxnTable) (pxnTbl || tAttrs.pxnTable) vaBits fuel
        else if level < 3 && !isTableOrPage then
          if !g.blockAllowed level lpa2 then
            Except.error { kind := .translation, level := level, stage := 1,
                           isWrite := isWrite, far := origVa }
          else
            let bAttrs := decodeBlockPageAttrs desc
            let pa := extractOutputAddr desc cleanVa g level maxPaBits lpa2
            if exceedsOaSize pa maxPaBits then
              Except.error { kind := .addressSize, level := level, stage := 1,
                             isWrite := isWrite, far := origVa }
            else if !bAttrs.af then
              Except.error { kind := .accessFlag, level := level, stage := 1,
                             isWrite := isWrite, far := origVa }
            else
              let effAp := effectiveAp apTbl bAttrs.ap
              let effUxn := effectiveUxn uxnTbl bAttrs.uxn
              let effPxn := effectivePxn pxnTbl bAttrs.pxn
              match checkStage1Permissions ctx effAp effUxn effPxn level origVa with
              | some fault => Except.error fault
              | none =>
                Except.ok {
                  pa       := pa
                  attr     := lookupMairAttr ctx.mair bAttrs.attrIndx
                  ap       := effAp
                  uxn      := effUxn
                  pxn      := effPxn
                  ng       := bAttrs.ng
                  level    := level
                  pageSize := 1 <<< g.blockShift level
                  gp       := bAttrs.gp
                }
        else if level == 3 && isTableOrPage then
          let bAttrs := decodeBlockPageAttrs desc
          let pa := extractOutputAddr desc cleanVa g 3 maxPaBits lpa2
          if exceedsOaSize pa maxPaBits then
            Except.error { kind := .addressSize, level := 3, stage := 1,
                           isWrite := isWrite, far := origVa }
          else if !bAttrs.af then
            Except.error { kind := .accessFlag, level := 3, stage := 1,
                           isWrite := isWrite, far := origVa }
          else
            let effAp := effectiveAp apTbl bAttrs.ap
            let effUxn := effectiveUxn uxnTbl bAttrs.uxn
            let effPxn := effectivePxn pxnTbl bAttrs.pxn
            match checkStage1Permissions ctx effAp effUxn effPxn 3 origVa with
            | some fault => Except.error fault
            | none =>
              Except.ok {
                pa       := pa
                attr     := lookupMairAttr ctx.mair bAttrs.attrIndx
                ap       := effAp
                uxn      := effUxn
                pxn      := effPxn
                ng       := bAttrs.ng
                level    := 3
                pageSize := g.pageSizeBytes
                gp       := bAttrs.gp
              }
        else
          Except.error { kind := .translation, level := level, stage := 1,
                         isWrite := isWrite, far := origVa }

def walkStage1 (readDesc : BitVec 64 → BitVec 64) (tcr : TcrFields)
    (ttbr0 ttbr1 : BitVec 64) (ctx : AccessCtx) (va : BitVec 64) :
    Except VmsaFault TranslationResult :=
  let isWrite := ctx.access == .write
  if !isCanonicalVa tcr va then
    Except.error { kind := .translation, level := 0, stage := 1, isWrite := isWrite, far := va }
  else
    let upper := isUpperVa va
    let epd := if upper then tcr.epd1 else tcr.epd0
    if epd then
      Except.error { kind := .translation, level := 0, stage := 1, isWrite := isWrite, far := va }
    else
      let txsz := (if upper then tcr.t1sz else tcr.t0sz).toNat
      let vaBits := 64 - txsz
      let g := if upper then tcr.tg1 else tcr.tg0
      let tbi := if upper then tcr.tbi1 else tcr.tbi0
      let cleanVa := stripTopByte va tbi
      let ttbr := if upper then ttbr1 else ttbr0
      let maxPaBits := ipsBits tcr.ips
      let rootBase := extractTableBase ttbr g maxPaBits tcr.lpa2
      let startLvl := g.startLevel txsz
      match walkStage1Aux readDesc g maxPaBits tcr.lpa2 ctx cleanVa rootBase
              startLvl 0#2 false false vaBits (4 - startLvl) with
      | Except.ok r => Except.ok r
      | Except.error f => Except.error { f with far := va }

def walkStage2Aux (readDesc : BitVec 64 → BitVec 64) (g : Granule) (maxPaBits : Nat)
    (ctx : AccessCtx) (ipa : BitVec 64) (tableBase : BitVec 64)
    (level : Nat) (startLvl : Nat := 0) (ipaBits : Nat := 48) :
    Nat → Except VmsaFault TranslationResult
  | 0 =>
    Except.error { kind := .translation, level := level, stage := 2,
                   isWrite := ctx.access == .write, far := ipa }
  | fuel + 1 =>
    let descAddr := descriptorAddrS2 tableBase ipa g level startLvl ipaBits
    let desc := readDesc descAddr
    let isWrite := ctx.access == .write
    if !desc.getLsbD 0 then
      Except.error { kind := .translation, level := level, stage := 2, isWrite := isWrite, far := ipa }
    else
      let isTableOrPage := desc.getLsbD 1
      if level < 3 && isTableOrPage then
        let nextBase := extractTableBase desc g maxPaBits false
        if exceedsOaSize nextBase maxPaBits then
          Except.error { kind := .addressSize, level := level, stage := 2, isWrite := isWrite, far := ipa }
        else
          walkStage2Aux readDesc g maxPaBits ctx ipa nextBase (level + 1) startLvl ipaBits fuel
      else if (level < 3 && !isTableOrPage && g.blockAllowed level false) ||
              (level == 3 && isTableOrPage) then
        let pa := extractOutputAddr desc ipa g level maxPaBits false
        let af := desc.getLsbD 10
        let s2ap := BitVec.extractLsb' 6 2 desc
        let xn := BitVec.extractLsb' 53 2 desc
        let s2Attr := decodeS2MemAttr (BitVec.extractLsb' 2 4 desc)
        let s2Uxn := xn.getLsbD 1
        let s2Pxn := xn == 1#2 || xn == 2#2
        if exceedsOaSize pa maxPaBits then
          Except.error { kind := .addressSize, level := level, stage := 2, isWrite := isWrite, far := ipa }
        else if !af then
          Except.error { kind := .accessFlag, level := level, stage := 2, isWrite := isWrite, far := ipa }
        else
          match checkStage2Permissions s2ap xn ctx level ipa with
          | some fault => Except.error fault
          | none =>
            Except.ok {
              pa       := pa
              attr     := s2Attr
              ap       := s2ap
              uxn      := s2Uxn
              pxn      := s2Pxn
              ng       := false
              level    := level
              pageSize := 1 <<< g.blockShift level
            }
      else
        Except.error { kind := .translation, level := level, stage := 2, isWrite := isWrite, far := ipa }

def walkStage2 (readDesc : BitVec 64 → BitVec 64) (vtcr : VtcrFields)
    (vttbr : BitVec 64) (ctx : AccessCtx) (ipa : BitVec 64) :
    Except VmsaFault TranslationResult :=
  let isWrite := ctx.access == .write
  let t0sz := vtcr.t0sz.toNat
  let ipaBits := 64 - t0sz
  if t0sz < 16 || t0sz > 39 || !vtcrValidSl0T0sz vtcr.tg0 vtcr.sl0 t0sz ||
      exceedsOaSize ipa ipaBits then
    Except.error { kind := .translation, level := 0, stage := 2, isWrite := isWrite, far := ipa }
  else
    match vtcrStartLevel vtcr.tg0 vtcr.sl0 with
    | none =>
      Except.error { kind := .translation, level := 0, stage := 2, isWrite := isWrite, far := ipa }
    | some startLvl =>
      let maxPaBits := ipsBits vtcr.ps
      let rootBase := extractTableBase vttbr vtcr.tg0 maxPaBits false
      walkStage2Aux readDesc vtcr.tg0 maxPaBits ctx ipa rootBase startLvl startLvl ipaBits
        (4 - startLvl)

def translateStage1And2 (readDesc : BitVec 64 → BitVec 64) (tcr : TcrFields)
    (ttbr0 ttbr1 : BitVec 64) (vtcr : VtcrFields) (vttbr : BitVec 64)
    (ctx : AccessCtx) (va : BitVec 64) : Except VmsaFault TranslationResult :=
  let isWrite := ctx.access == .write
  if !isCanonicalVa tcr va then
    Except.error { kind := .translation, level := 0, stage := 1, isWrite := isWrite, far := va }
  else
    let upper := isUpperVa va
    let epd := if upper then tcr.epd1 else tcr.epd0
    if epd then
      Except.error { kind := .translation, level := 0, stage := 1, isWrite := isWrite, far := va }
    else
      let txsz := (if upper then tcr.t1sz else tcr.t0sz).toNat
      let vaBits := 64 - txsz
      let g := if upper then tcr.tg1 else tcr.tg0
      let tbi := if upper then tcr.tbi1 else tcr.tbi0
      let cleanVa := stripTopByte va tbi
      let ttbr := if upper then ttbr1 else ttbr0
      let maxPaBits := ipsBits tcr.ips
      let rootBase := extractTableBase ttbr g maxPaBits tcr.lpa2
      let startLvl := g.startLevel txsz
      let ptCtx : AccessCtx := { ctx with access := .read, unprivileged := false, pan := false }
      let readDescS1 : BitVec 64 → Except VmsaFault (BitVec 64) := fun descIpa =>
        match walkStage2 readDesc vtcr vttbr ptCtx descIpa with
        | Except.error f => Except.error { f with far := va }
        | Except.ok ptRes => Except.ok (readDesc ptRes.pa)
      match walkStage1AuxS2 readDescS1 g maxPaBits tcr.lpa2 ctx cleanVa va rootBase
              startLvl 0#2 false false vaBits (4 - startLvl) with
      | Except.error f => Except.error { f with far := va }
      | Except.ok s1Res =>
        match walkStage2 readDesc vtcr vttbr ctx s1Res.pa with
        | Except.error f => Except.error { f with far := va }
        | Except.ok s2Res =>
          Except.ok {
            pa       := s2Res.pa
            attr     := combineStage1And2Attr s1Res.attr s2Res.attr
            ap       := combineStage1And2Ap s1Res.ap s2Res.ap
            uxn      := s1Res.uxn || s2Res.uxn
            pxn      := s1Res.pxn || s2Res.pxn
            ng       := s1Res.ng
            level    := s1Res.level
            pageSize := min s1Res.pageSize s2Res.pageSize
            gp       := s1Res.gp
          }

structure TlbEntry where
  valid       : Bool
  vmid        : BitVec 16
  asid        : BitVec 16
  global      : Bool
  isLastLevel : Bool := true
  vaBase      : BitVec 64
  sizeBytes   : Nat
  paBase      : BitVec 64
  ap          : BitVec 2
  uxn         : Bool
  pxn         : Bool
  attr        : MemAttr
  el          : ExceptionLevel := .el1
  gp          : Bool := false
  deriving DecidableEq, Repr

structure TlbState where
  entries       : List TlbEntry
  conflictFault : Bool
  deriving DecidableEq, Repr

namespace TlbState

def empty : TlbState := { entries := [], conflictFault := false }

end TlbState

def vaRangesOverlap (baseA : BitVec 64) (sizeA : Nat) (baseB : BitVec 64) (sizeB : Nat) : Bool :=
  sizeA > 0 && sizeB > 0 &&
  baseA.toNat < baseB.toNat + sizeB &&
  baseB.toNat < baseA.toNat + sizeA

def vaInEntry (va : BitVec 64) (e : TlbEntry) : Bool :=
  e.vaBase.toNat <= va.toNat && va.toNat < e.vaBase.toNat + e.sizeBytes

def tlbEntriesConflict (a b : TlbEntry) : Bool :=
  a.valid && b.valid &&
  a.el == b.el &&
  a.vmid == b.vmid &&
  (a.global || b.global || a.asid == b.asid) &&
  vaRangesOverlap a.vaBase a.sizeBytes b.vaBase b.sizeBytes &&
  (a.paBase != b.paBase || a.sizeBytes != b.sizeBytes ||
   a.ap != b.ap || a.uxn != b.uxn || a.pxn != b.pxn || a.attr != b.attr || a.gp != b.gp)

def tlbInsert (s : TlbState) (e : TlbEntry) : TlbState :=
  let hasConflict := e.valid && s.entries.any (fun cur => tlbEntriesConflict cur e)
  { entries := e :: s.entries, conflictFault := s.conflictFault || hasConflict }

inductive TlbiOp where
  | vmalle1is
  | vae1is (asid : BitVec 16) (va : BitVec 64)
  | vale1is (asid : BitVec 16) (va : BitVec 64)
  | aside1is (asid : BitVec 16)
  | vaae1is (va : BitVec 64)
  | vaale1is (va : BitVec 64)
  | rvae1is (asid : BitVec 16) (baseVa : BitVec 64) (rangeBytes : Nat)
  | rvaae1is (baseVa : BitVec 64) (rangeBytes : Nat)
  | rvale1is (asid : BitVec 16) (baseVa : BitVec 64) (rangeBytes : Nat)
  | rvaale1is (baseVa : BitVec 64) (rangeBytes : Nat)
  | alle2is
  | vae2is (va : BitVec 64)
  | vale2is (va : BitVec 64)
  | rvae2is (baseVa : BitVec 64) (rangeBytes : Nat)
  | rvale2is (baseVa : BitVec 64) (rangeBytes : Nat)
  | alle1is
  | vmalls12e1is
  | alle3is
  | vae3is (va : BitVec 64)
  | vale3is (va : BitVec 64)
  | rvae3is (baseVa : BitVec 64) (rangeBytes : Nat)
  | rvale3is (baseVa : BitVec 64) (rangeBytes : Nat)
  deriving DecidableEq, Repr

def decodeTlbiRange (val : BitVec 64) : BitVec 16 × BitVec 64 × Nat :=
  let asid := BitVec.extractLsb' 48 16 val
  let tg := BitVec.extractLsb' 46 2 val
  let scale := (BitVec.extractLsb' 44 2 val).toNat
  let num := (BitVec.extractLsb' 39 5 val).toNat
  match tg.toNat with
  | 1 =>
    let rawVa := BitVec.zeroExtend 64 (BitVec.extractLsb' 0 37 val) <<< 12
    let baseVa := if val.getLsbD 36 then rawVa ||| 0xffff000000000000#64 else rawVa
    (asid, baseVa, (num + 1) * (2 ^ (5 * scale + 1)) * 4096)
  | 2 =>
    let rawVa := BitVec.zeroExtend 64 (BitVec.extractLsb' 0 37 val) <<< 14
    let baseVa := if val.getLsbD 36 then rawVa ||| 0xfffc000000000000#64 else rawVa
    (asid, baseVa, (num + 1) * (2 ^ (5 * scale + 1)) * 16384)
  | 3 =>
    let rawVa := BitVec.zeroExtend 64 (BitVec.extractLsb' 0 37 val) <<< 16
    let baseVa := if val.getLsbD 36 then rawVa ||| 0xfff0000000000000#64 else rawVa
    (asid, baseVa, (num + 1) * (2 ^ (5 * scale + 1)) * 65536)
  | _ => (asid, 0#64, 0)

def tlbiMatches (vmid : BitVec 16) (op : TlbiOp) (e : TlbEntry) : Bool :=
  match op with
  | .vmalle1is => e.el == .el1 && e.vmid == vmid
  | .aside1is asid => e.el == .el1 && e.vmid == vmid && !e.global && e.asid == asid
  | .vae1is asid va => e.el == .el1 && e.vmid == vmid && !e.global && e.asid == asid && vaInEntry va e
  | .vale1is asid va => e.el == .el1 && e.vmid == vmid && e.isLastLevel && !e.global && e.asid == asid && vaInEntry va e
  | .vaae1is va => e.el == .el1 && e.vmid == vmid && vaInEntry va e
  | .vaale1is va => e.el == .el1 && e.vmid == vmid && e.isLastLevel && vaInEntry va e
  | .rvae1is asid baseVa rangeBytes =>
    e.el == .el1 && e.vmid == vmid && !e.global && e.asid == asid &&
    vaRangesOverlap baseVa rangeBytes e.vaBase e.sizeBytes
  | .rvaae1is baseVa rangeBytes =>
    e.el == .el1 && e.vmid == vmid &&
    vaRangesOverlap baseVa rangeBytes e.vaBase e.sizeBytes
  | .rvale1is asid baseVa rangeBytes =>
    e.el == .el1 && e.vmid == vmid && e.isLastLevel && !e.global && e.asid == asid &&
    vaRangesOverlap baseVa rangeBytes e.vaBase e.sizeBytes
  | .rvaale1is baseVa rangeBytes =>
    e.el == .el1 && e.vmid == vmid && e.isLastLevel &&
    vaRangesOverlap baseVa rangeBytes e.vaBase e.sizeBytes
  | .alle2is => e.el == .el2
  | .vae2is va => e.el == .el2 && vaInEntry va e
  | .vale2is va => e.el == .el2 && e.isLastLevel && vaInEntry va e
  | .rvae2is baseVa rangeBytes => e.el == .el2 && vaRangesOverlap baseVa rangeBytes e.vaBase e.sizeBytes
  | .rvale2is baseVa rangeBytes => e.el == .el2 && e.isLastLevel && vaRangesOverlap baseVa rangeBytes e.vaBase e.sizeBytes
  | .alle1is => e.el == .el1
  | .vmalls12e1is => e.el == .el1 && e.vmid == vmid
  | .alle3is => e.el == .el3
  | .vae3is va => e.el == .el3 && vaInEntry va e
  | .vale3is va => e.el == .el3 && e.isLastLevel && vaInEntry va e
  | .rvae3is baseVa rangeBytes => e.el == .el3 && vaRangesOverlap baseVa rangeBytes e.vaBase e.sizeBytes
  | .rvale3is baseVa rangeBytes => e.el == .el3 && e.isLastLevel && vaRangesOverlap baseVa rangeBytes e.vaBase e.sizeBytes

def tlbiOp (s : TlbState) (vmid : BitVec 16) (op : TlbiOp) : TlbState :=
  { s with entries := s.entries.filter (fun e => !tlbiMatches vmid op e) }

inductive IrqKind where
  | sync
  | irq
  | fiq
  | serror
  deriving DecidableEq, Repr

namespace IrqKind

def offset : IrqKind → BitVec 64
  | .sync   => 0x000#64
  | .irq    => 0x080#64
  | .fiq    => 0x100#64
  | .serror => 0x180#64

end IrqKind

def vectorOffsetWithSp (fromEL targetEL : ExceptionLevel) (fromAArch64 : Bool)
    (spSel : Bool) (kind : IrqKind) : BitVec 64 :=
  let group : BitVec 64 :=
    if fromEL == targetEL then
      if spSel then 0x200#64 else 0x000#64
    else if fromEL.toNat < targetEL.toNat then
      if fromAArch64 then 0x400#64 else 0x600#64
    else 0x000#64
  group + kind.offset

def vectorOffset (fromEL targetEL : ExceptionLevel) (fromAArch64 : Bool) (kind : IrqKind) :
    BitVec 64 :=
  vectorOffsetWithSp fromEL targetEL fromAArch64 true kind

def targetExceptionLevel (s : ArchState) (fromEL : ExceptionLevel) (kind : IrqKind)
    (faultEc : ExceptionClass) : ExceptionLevel :=
  match fromEL with
  | .el3 => .el3
  | _ =>
    let hcr := readSysReg s SysRegId.HCR_EL2
    let scr := readSysReg s SysRegId.SCR_EL3
    let tge := hcr.getLsbD 27
    let amo := hcr.getLsbD 5
    let imo := hcr.getLsbD 4
    let fmo := hcr.getLsbD 3
    let scrEa := scr.getLsbD 3
    let scrFiq := scr.getLsbD 2
    let scrIrq := scr.getLsbD 1
    match kind with
    | .irq =>
      if scrIrq then .el3
      else if fromEL.le .el1 && (imo || tge) then .el2
      else if fromEL == .el2 then .el2
      else .el1
    | .fiq =>
      if scrFiq then .el3
      else if fromEL.le .el1 && (fmo || tge) then .el2
      else if fromEL == .el2 then .el2
      else .el1
    | .serror =>
      if scrEa then .el3
      else if fromEL.le .el1 && (amo || tge) then .el2
      else if fromEL == .el2 then .el2
      else .el1
    | .sync =>
      match faultEc with
      | .ecSmc64 =>
        if fromEL == .el0 then (if tge then .el2 else .el1)
        else .el3
      | .ecHvc64 =>
        if fromEL == .el0 then (if tge then .el2 else .el1)
        else if fromEL == .el1 then .el2
        else fromEL
      | _ =>
        if fromEL == .el0 && tge then .el2
        else if fromEL == .el2 then .el2
        else .el1

def encodeEsr (f : Fault) : BitVec 64 :=
  (BitVec.zeroExtend 64 f.ec.toBits <<< 26) |||
  (1#64 <<< 25) |||
  BitVec.zeroExtend 64 f.iss

def vbarForEL (s : ArchState) : ExceptionLevel → BitVec 64
  | .el3 => readSysReg s SysRegId.VBAR_EL3
  | .el2 => readSysReg s SysRegId.VBAR_EL2
  | _    => readSysReg s SysRegId.VBAR_EL1

def writeExcRegsForEL (s : ArchState) (target : ExceptionLevel)
    (elr spsr esr far : BitVec 64) : ArchState :=
  match target with
  | .el3 =>
    let s1 := writeSysReg s SysRegId.ELR_EL3 elr
    let s2 := writeSysReg s1 SysRegId.SPSR_EL3 spsr
    let s3 := writeSysReg s2 SysRegId.ESR_EL3 esr
    writeSysReg s3 SysRegId.FAR_EL3 far
  | .el2 =>
    let s1 := writeSysReg s SysRegId.ELR_EL2 elr
    let s2 := writeSysReg s1 SysRegId.SPSR_EL2 spsr
    let s3 := writeSysReg s2 SysRegId.ESR_EL2 esr
    writeSysReg s3 SysRegId.FAR_EL2 far
  | _ =>
    let s1 := writeSysReg s SysRegId.ELR_EL1 elr
    let s2 := writeSysReg s1 SysRegId.SPSR_EL1 spsr
    let s3 := writeSysReg s2 SysRegId.ESR_EL1 esr
    writeSysReg s3 SysRegId.FAR_EL1 far

def takeException (s : ArchState) (f : Fault) (kind : IrqKind) : ArchState :=
  let fromEL := s.pstate.el
  let target := targetExceptionLevel s fromEL kind f.ec
  let offset := vectorOffsetWithSp fromEL target true s.pstate.spSel kind
  let spsr := getPStateBits s.pstate
  let esr := encodeEsr f
  let vbar := vbarForEL s target
  let sWithRegs := writeExcRegsForEL s target f.elr spsr esr f.far
  let sctlr1 := readSysReg s SysRegId.SCTLR_EL1
  let spanBit := sctlr1.getLsbD 23
  let nextPan := if target == .el1 && !spanBit then true else s.pstate.pan
  let nextPState : PState := {
    s.pstate with
    el    := target
    spSel := true
    d     := true
    a     := true
    i     := true
    f     := true
    uao   := false
    btype := 0#2
    ss    := false
    il    := false
    pan   := nextPan
  }
  { sWithRegs with
    pstate  := nextPState
    pc      := vbar + offset
    excl    := ExclusiveMonitor.clear
    waiting := false }

structure GicState where
  enabled      : Nat → Bool
  pending      : Nat → Bool
  active       : Nat → Bool
  prioDropped  : Nat → Bool := fun _ => false
  priority     : Nat → BitVec 8
  rwpPending   : Bool
  pmr          : BitVec 8
  eoimode      : Bool
  spurious1023 : Nat := 1023

namespace GicState

def init : GicState :=
  { enabled      := fun _ => false
    pending      := fun _ => false
    active       := fun _ => false
    prioDropped  := fun _ => false
    priority     := fun _ => 0xff#8
    rwpPending   := false
    pmr          := 0xff#8
    eoimode      := true
    spurious1023 := 1023 }

end GicState

def gicWriteIcenabler (g : GicState) (intId : Nat) : GicState :=
  { g with
    enabled    := fun id => if id == intId then false else g.enabled id
    rwpPending := true }

def gicWriteIsenabler (g : GicState) (intId : Nat) : GicState :=
  { g with
    enabled    := fun id => if id == intId then true else g.enabled id
    rwpPending := true }

def gicDsbSy (g : GicState) : GicState := g

def gicPollRwpClear (g : GicState) : GicState :=
  { g with rwpPending := false }

def gicMinActivePrioRange (g : GicState) (lo len : Nat) : Nat → Nat
  | 0 => 255
  | fuel + 1 =>
    if len == 0 then 255
    else if len == 1 then
      if g.active lo && !g.prioDropped lo then (g.priority lo).toNat else 255
    else
      let half := len / 2
      min (gicMinActivePrioRange g lo half fuel)
          (gicMinActivePrioRange g (lo + half) (len - half) fuel)

def gicRunningPriority (g : GicState) : Nat :=
  gicMinActivePrioRange g 0 1020 11

def gicCanAck (g : GicState) (intId : Nat) : Bool :=
  intId < 1020 &&
  g.enabled intId &&
  g.pending intId &&
  !g.active intId &&
  (g.priority intId).toNat < g.pmr.toNat &&
  (g.priority intId).toNat < gicRunningPriority g

def gicAckIar1 (g : GicState) (candidate : Option Nat) : Nat × GicState :=
  match candidate with
  | some id =>
    if gicCanAck g id then
      let g' : GicState := {
        g with
        active      := fun k => if k == id then true else g.active k
        prioDropped := fun k => if k == id then false else g.prioDropped k
        pending     := fun k => if k == id then false else g.pending k
      }
      (id, g')
    else
      (g.spurious1023, g)
  | none =>
    (g.spurious1023, g)

def gicWriteEoir1 (g : GicState) (intId : Nat) : GicState :=
  if intId >= 1020 then g
  else if g.eoimode then
    { g with prioDropped := fun k => if k == intId then true else g.prioDropped k }
  else
    { g with
      active := fun k => if k == intId then false else g.active k
      prioDropped := fun k => if k == intId then false else g.prioDropped k }

def gicWriteDir (g : GicState) (intId : Nat) : GicState :=
  if intId >= 1020 then g
  else
    { g with
      active := fun k => if k == intId then false else g.active k
      prioDropped := fun k => if k == intId then false else g.prioDropped k }

structure SteEntry where
  valid    : Bool
  config   : BitVec 3
  hasAts   : Bool
  iovaToPa : BitVec 64 → Option (BitVec 64)

inductive SmmuCmd where
  | cfgiSte (sid : BitVec 32)
  | tlbiNhVa (sid : BitVec 32) (va : BitVec 64)
  | atcInv (sid : BitVec 32)
  | sync
  deriving DecidableEq, Repr

inductive SmmuEvent where
  | gerrorHalt (sid : BitVec 32)
  | cBadSte (sid : BitVec 32)
  | fTranslation (sid : BitVec 32) (iova : BitVec 64)
  deriving DecidableEq, Repr

structure SmmuState where
  bypassDisabled : Bool
  gerror         : BitVec 32
  steTable       : BitVec 32 → Option SteEntry
  cmdq           : List SmmuCmd
  eventq         : List SmmuEvent
  cfgiEpoch      : Nat
  tlbiEpoch      : Nat
  atcInvEpoch    : Nat
  syncEpoch      : Nat
  currentEpoch   : Nat
  sidCfgiEpoch   : BitVec 32 → Nat := fun _ => 0
  sidTlbiEpoch   : BitVec 32 → Nat := fun _ => 0
  sidAtcInvEpoch : BitVec 32 → Nat := fun _ => 0

def smmuSubmitCmd (s : SmmuState) (cmd : SmmuCmd) : SmmuState :=
  let nextEpoch := s.currentEpoch + 1
  let base := { s with cmdq := s.cmdq ++ [cmd], currentEpoch := nextEpoch }
  match cmd with
  | .cfgiSte sid    =>
    { base with
      cfgiEpoch := nextEpoch
      sidCfgiEpoch := fun k => if k == sid then nextEpoch else s.sidCfgiEpoch k }
  | .tlbiNhVa sid _ =>
    { base with
      tlbiEpoch := nextEpoch
      sidTlbiEpoch := fun k => if k == sid then nextEpoch else s.sidTlbiEpoch k }
  | .atcInv sid     =>
    { base with
      atcInvEpoch := nextEpoch
      sidAtcInvEpoch := fun k => if k == sid then nextEpoch else s.sidAtcInvEpoch k }
  | .sync           => { base with syncEpoch := nextEpoch }

def smmuTranslateDma (s : SmmuState) (sid : BitVec 32) (iova : BitVec 64) :
    Option (BitVec 64) × SmmuState :=
  if s.gerror.getLsbD 8 then
    (none, { s with eventq := .gerrorHalt sid :: s.eventq })
  else
    match s.steTable sid with
    | none =>
      if s.bypassDisabled then
        (none, { s with eventq := .cBadSte sid :: s.eventq })
      else
        (some iova, s)
    | some ste =>
      if !ste.valid then
        (none, { s with eventq := .cBadSte sid :: s.eventq })
      else if ste.config == 0b000#3 then
        (none, s)
      else if ste.config == 0b100#3 then
        (some iova, s)
      else if ste.config == 0b101#3 || ste.config == 0b110#3 || ste.config == 0b111#3 then
        match ste.iovaToPa iova with
        | none =>
          (none, { s with eventq := .fTranslation sid iova :: s.eventq })
        | some pa =>
          (some pa, s)
      else
        (none, { s with eventq := .cBadSte sid :: s.eventq })

def cmdqScanSidAccum (sid : BitVec 32) (hasAts : Bool) :
    List SmmuCmd → Bool → Bool → Bool → Bool
  | [], _, _, _ => false
  | .cfgiSte s :: rest, seenCfgi, seenTlbi, seenAtc =>
    cmdqScanSidAccum sid hasAts rest (seenCfgi || s == sid) seenTlbi seenAtc
  | .tlbiNhVa s _ :: rest, seenCfgi, seenTlbi, seenAtc =>
    cmdqScanSidAccum sid hasAts rest seenCfgi (seenTlbi || s == sid) seenAtc
  | .atcInv s :: rest, seenCfgi, seenTlbi, seenAtc =>
    cmdqScanSidAccum sid hasAts rest seenCfgi seenTlbi (seenAtc || s == sid)
  | .sync :: rest, seenCfgi, seenTlbi, seenAtc =>
    if seenCfgi && seenTlbi && (!hasAts || seenAtc) then true
    else cmdqScanSidAccum sid hasAts rest seenCfgi seenTlbi seenAtc

def cmdqScanAny (hasAts : Bool) :
    List SmmuCmd → Bool → Bool → Bool → Bool
  | [], _, _, _ => false
  | .cfgiSte _ :: rest, _, seenTlbi, seenAtc =>
    cmdqScanAny hasAts rest true seenTlbi seenAtc
  | .tlbiNhVa _ _ :: rest, seenCfgi, _, seenAtc =>
    cmdqScanAny hasAts rest seenCfgi true seenAtc
  | .atcInv _ :: rest, seenCfgi, seenTlbi, _ =>
    cmdqScanAny hasAts rest seenCfgi seenTlbi true
  | .sync :: rest, seenCfgi, seenTlbi, seenAtc =>
    if seenCfgi && seenTlbi && (!hasAts || seenAtc) then true
    else cmdqScanAny hasAts rest seenCfgi seenTlbi seenAtc

def dmaReclaimSafe (s : SmmuState) (hasAts : Bool) (grantEpoch : Nat) : Bool :=
  (s.gerror == 0#32) &&
  !s.cmdq.isEmpty &&
  (s.cfgiEpoch >= grantEpoch) &&
  (s.tlbiEpoch >= grantEpoch) &&
  (!hasAts || s.atcInvEpoch >= grantEpoch) &&
  (s.syncEpoch > max s.cfgiEpoch (max s.tlbiEpoch s.atcInvEpoch)) &&
  cmdqScanAny hasAts s.cmdq false false false

def dmaReclaimSafeForSid (s : SmmuState) (sid : BitVec 32) (hasAts : Bool)
    (grantEpoch : Nat) : Bool :=
  let ce := s.sidCfgiEpoch sid
  let te := s.sidTlbiEpoch sid
  let ae := s.sidAtcInvEpoch sid
  let maxInv := max ce (max te (if hasAts then ae else 0))
  (s.gerror == 0#32) &&
  !s.cmdq.isEmpty &&
  (ce > 0) &&
  (te > 0) &&
  (!hasAts || ae > 0) &&
  (ce >= grantEpoch) &&
  (te >= grantEpoch) &&
  (!hasAts || ae >= grantEpoch) &&
  (s.syncEpoch > maxInv) &&
  cmdqScanSidAccum sid hasAts s.cmdq false false false

def cacheLineSize : Nat := 64

def sameCacheLine (a b : BitVec 64) : Bool :=
  a.toNat / cacheLineSize == b.toNat / cacheLineSize

structure LineState where
  dram       : BitVec 64 → BitVec 8
  pou        : BitVec 64 → Option (BitVec 8) := fun _ => none
  dcache     : Nat → BitVec 64 → Option (BitVec 8 × Bool)
  dirtyOwner : BitVec 64 → Option Nat := fun _ => none
  icache     : Nat → BitVec 64 → Option (BitVec 8)
  storeBuf   : Nat → List (BitVec 64 × BitVec 8)

namespace LineState

def empty : LineState :=
  { dram       := fun _ => 0#8
    pou        := fun _ => none
    dcache     := fun _ _ => none
    dirtyOwner := fun _ => none
    icache     := fun _ _ => none
    storeBuf   := fun _ => [] }

end LineState

def cpuWrite (s : LineState) (core : Nat) (addr : BitVec 64) (val : BitVec 8) : LineState :=
  { s with storeBuf := fun c => if c == core then (addr, val) :: s.storeBuf c else s.storeBuf c }

def lookupStoreBuf (addr : BitVec 64) : List (BitVec 64 × BitVec 8) → Option (BitVec 8)
  | [] => none
  | (a, v) :: rest => if a == addr then some v else lookupStoreBuf addr rest

def cpuRead (s : LineState) (core : Nat) (addr : BitVec 64) : BitVec 8 :=
  match lookupStoreBuf addr (s.storeBuf core) with
  | some v => v
  | none =>
    match s.dcache core addr with
    | some (v, _) => v
    | none => s.dram addr

def dmaWriteDram (s : LineState) (addr : BitVec 64) (val : BitVec 8) : LineState :=
  { s with dram := fun a => if a == addr then val else s.dram a }

def applyStoreWrites (d : Nat → BitVec 64 → Option (BitVec 8 × Bool)) (core : Nat) :
    List (BitVec 64 × BitVec 8) → Nat → BitVec 64 → Option (BitVec 8 × Bool)
  | [], c, a => d c a
  | (addr, val) :: rest, c, a =>
    let d' := fun c' a' => if c' == core && a' == addr then some (val, true) else d c' a'
    applyStoreWrites d' core rest c a

def applyDirtyOwners (own : BitVec 64 → Option Nat) (core : Nat) :
    List (BitVec 64 × BitVec 8) → BitVec 64 → Option Nat
  | [], a => own a
  | (addr, _) :: rest, a =>
    let own' := fun a' => if a' == addr then some core else own a'
    applyDirtyOwners own' core rest a

def drainStoreBuf (s : LineState) (core : Nat) : LineState :=
  let writes := (s.storeBuf core).reverse
  { s with
    dcache     := applyStoreWrites s.dcache core writes
    dirtyOwner := applyDirtyOwners s.dirtyOwner core writes
    storeBuf   := fun c => if c == core then [] else s.storeBuf c }

def drainLineStoreBuf (s : LineState) (core : Nat) (addr : BitVec 64) : LineState :=
  let sb := s.storeBuf core
  let matching := (sb.filter (fun p => sameCacheLine p.1 addr)).reverse
  let remaining := sb.filter (fun p => !sameCacheLine p.1 addr)
  { s with
    dcache     := applyStoreWrites s.dcache core matching
    dirtyOwner := applyDirtyOwners s.dirtyOwner core matching
    storeBuf   := fun c => if c == core then remaining else s.storeBuf c }

def dmbDrain (s : LineState) (core : Nat) : LineState :=
  drainStoreBuf s core

def stlrByte (s : LineState) (core : Nat) (addr : BitVec 64) (val : BitVec 8) : LineState :=
  drainStoreBuf (cpuWrite s core addr val) core

def cleanByteToPou (s : LineState) (core : Nat) (a : BitVec 64) : Option (BitVec 8) :=
  let owner := (s.dirtyOwner a).getD core
  match s.dcache owner a with
  | some (val, true) => some val
  | _ => s.pou a

def cleanByteToDram (s : LineState) (core : Nat) (a : BitVec 64) : BitVec 8 :=
  let owner := (s.dirtyOwner a).getD core
  match s.dcache owner a with
  | some (val, true) => val
  | _ => s.dram a

def dcCvau (s : LineState) (core : Nat) (addr : BitVec 64) : LineState :=
  let s0 := drainLineStoreBuf s core addr
  { s0 with
    pou := fun a => if sameCacheLine a addr then cleanByteToPou s0 core a else s0.pou a }

def dcCvac (s : LineState) (core : Nat) (addr : BitVec 64) : LineState :=
  let s0 := drainLineStoreBuf s core addr
  { s0 with
    dram := fun a => if sameCacheLine a addr then cleanByteToDram s0 core a else s0.dram a
    pou  := fun a => if sameCacheLine a addr then cleanByteToPou s0 core a else s0.pou a
    dcache := fun c a =>
      let owner := (s0.dirtyOwner a).getD core
      if sameCacheLine a addr && c == owner then
        match s0.dcache c a with
        | some (val, true) => some (val, false)
        | other => other
      else s0.dcache c a
    dirtyOwner := fun a => if sameCacheLine a addr then none else s0.dirtyOwner a }

def dcCivac (s : LineState) (core : Nat) (addr : BitVec 64) : LineState :=
  let s0 := drainLineStoreBuf s core addr
  let cleaned := dcCvac s0 core addr
  { cleaned with
    pou := fun a => if sameCacheLine a addr then none else cleaned.pou a
    dcache := fun c a =>
      let owner := (s0.dirtyOwner a).getD core
      if sameCacheLine a addr && (c == core || c == owner) then none else cleaned.dcache c a
    dirtyOwner := fun a => if sameCacheLine a addr then none else cleaned.dirtyOwner a }

def icIvau (s : LineState) (core : Nat) (addr : BitVec 64) : LineState :=
  { s with icache := fun c a => if c == core && sameCacheLine a addr then none else s.icache c a }

def cpuFetchIcache (s : LineState) (core : Nat) (addr : BitVec 64) : BitVec 8 :=
  match s.icache core addr with
  | some insn => insn
  | none =>
    match s.pou addr with
    | some insn => insn
    | none => s.dram addr

def icacheRefill (s : LineState) (core : Nat) (addr : BitVec 64) : LineState :=
  let fetched := cpuFetchIcache s core addr
  { s with icache := fun c a => if c == core && a == addr then some fetched else s.icache c a }

def dmaReadDram (s : LineState) (addr : BitVec 64) : BitVec 8 :=
  s.dram addr

def publishProdHeadBuggy (s : LineState) (core : Nat) (headAddr : BitVec 64)
    (nextHead : BitVec 8) : LineState :=
  stlrByte (dcCvac s core headAddr) core headAddr nextHead

def publishProdHeadFixed (s : LineState) (core : Nat) (headAddr : BitVec 64)
    (nextHead : BitVec 8) : LineState :=
  dcCvac (stlrByte s core headAddr nextHead) core headAddr

private def defaultTcr4k : TcrFields :=
  { t0sz := 16#6
    t1sz := 16#6
    tg0  := .g4k
    tg1  := .g4k
    ips  := 5#3
    epd0 := false
    epd1 := false
    a1   := false
    tbi0 := false
    tbi1 := false
    lpa2 := false }

private def defaultCtx : AccessCtx :=
  { el           := .el1
    access       := .read
    unprivileged := false
    pan          := false
    uao          := false
    wxn          := false
    mair         := 0x000000000044ff00#64 }

theorem decodeTg0_values :
    Granule.decodeTg0 0#2 = some .g4k ∧
    Granule.decodeTg0 1#2 = some .g64k ∧
    Granule.decodeTg0 2#2 = some .g16k ∧
    Granule.decodeTg0 3#2 = none := by
  decide

theorem decodeTg1_values :
    Granule.decodeTg1 0#2 = none ∧
    Granule.decodeTg1 1#2 = some .g16k ∧
    Granule.decodeTg1 2#2 = some .g4k ∧
    Granule.decodeTg1 3#2 = some .g64k := by
  decide

theorem vmsa_descriptor_index_masks_upper_va :
    descriptorIndex 0xffff800000000000#64 .g16k 0 48 = 1 ∧
    descriptorIndex 0xffff000000000000#64 .g16k 0 48 = 0 ∧
    descriptorIndex 0xffff000000000000#64 .g64k 1 48 = 0 ∧
    descriptorIndex 0xfffff00000000000#64 .g4k 0 44 = 0 := by
  decide

theorem vmsa_noncanonical_va_faults (readDesc : BitVec 64 → BitVec 64)
    (tcr : TcrFields) (ttbr0 ttbr1 : BitVec 64) (ctx : AccessCtx) (va : BitVec 64)
    (hnc : isCanonicalVa tcr va = false) :
    walkStage1 readDesc tcr ttbr0 ttbr1 ctx va =
      Except.error { kind := .translation, level := 0, stage := 1,
                     isWrite := ctx.access == .write, far := va } := by
  simp [walkStage1, hnc]

theorem vmsa_noncanonical_va_witness :
    ∃ va : BitVec 64,
      isCanonicalVa defaultTcr4k va = false ∧
      walkStage1 (fun _ => 0#64) defaultTcr4k 0#64 0#64 defaultCtx va =
        Except.error { kind := .translation, level := 0, stage := 1,
                       isWrite := false, far := va } := by
  refine ⟨0x0010000000000000#64, by decide, ?_⟩
  exact vmsa_noncanonical_va_faults (fun _ => 0#64) defaultTcr4k 0#64 0#64 defaultCtx
    0x0010000000000000#64 (by decide)

theorem vmsa_l0_block_4k_faults (readDesc : BitVec 64 → BitVec 64)
    (ctx : AccessCtx) (va tableBase : BitVec 64) (maxPaBits : Nat) (vaBits : Nat)
    (hvalid : (readDesc (descriptorAddr tableBase va .g4k 0 vaBits)).getLsbD 0 = true)
    (hblock : (readDesc (descriptorAddr tableBase va .g4k 0 vaBits)).getLsbD 1 = false) :
    walkStage1Aux readDesc .g4k maxPaBits false ctx va tableBase 0 0#2 false false vaBits 4 =
      Except.error { kind := .translation, level := 0, stage := 1,
                     isWrite := ctx.access == .write, far := va } := by
  have hv : (readDesc (descriptorAddr tableBase va .g4k 0 vaBits))[0] = true := hvalid
  have hb : (readDesc (descriptorAddr tableBase va .g4k 0 vaBits))[1] = false := hblock
  simp [walkStage1Aux, hv, hb, Granule.blockAllowed]

theorem vmsa_l0_block_4k_faults_witness :
    ∃ (readDesc : BitVec 64 → BitVec 64) (va tableBase : BitVec 64),
      walkStage1Aux readDesc .g4k 48 false defaultCtx va tableBase 0 0#2 false false 48 4 =
        Except.error { kind := .translation, level := 0, stage := 1,
                       isWrite := false, far := va } := by
  exact ⟨fun _ => 1#64, 0#64, 0x1000#64, rfl⟩

theorem vmsa_af_zero_faults (readDesc : BitVec 64 → BitVec 64)
    (ctx : AccessCtx) (va tableBase : BitVec 64) (maxPaBits : Nat)
    (apTbl : BitVec 2) (uxnTbl pxnTbl : Bool) (vaBits : Nat)
    (hvalid : (readDesc (descriptorAddr tableBase va .g4k 3 vaBits)).getLsbD 0 = true)
    (hpage  : (readDesc (descriptorAddr tableBase va .g4k 3 vaBits)).getLsbD 1 = true)
    (hsize  : exceedsOaSize
      (extractOutputAddr (readDesc (descriptorAddr tableBase va .g4k 3 vaBits))
        va .g4k 3 maxPaBits false) maxPaBits = false)
    (haf    : (decodeBlockPageAttrs (readDesc (descriptorAddr tableBase va .g4k 3 vaBits))).af = false) :
    walkStage1Aux readDesc .g4k maxPaBits false ctx va tableBase 3 apTbl uxnTbl pxnTbl vaBits 1 =
      Except.error { kind := .accessFlag, level := 3, stage := 1,
                     isWrite := ctx.access == .write, far := va } := by
  simp [walkStage1Aux, hvalid, hpage, hsize, haf]

theorem vmsa_af_zero_faults_witness :
    ∃ (readDesc : BitVec 64 → BitVec 64) (va tableBase : BitVec 64),
      walkStage1Aux readDesc .g4k 48 false defaultCtx va tableBase 3 0#2 false false 48 1 =
        Except.error { kind := .accessFlag, level := 3, stage := 1,
                       isWrite := false, far := va } := by
  exact ⟨fun _ => 0x1003#64, 0#64, 0x4000#64, rfl⟩

theorem vmsa_ap_table_ro_overrides_leaf (apLeaf : BitVec 2) (va : BitVec 64)
    (level : Nat) (ctx : AccessCtx) (hwrite : ctx.access = .write)
    (hapTbl : BitVec 2) (hro : hapTbl.getLsbD 1 = true) :
    checkStage1Permissions ctx (effectiveAp hapTbl apLeaf) false false level va =
      some { kind := .permission, level := level, stage := 1, isWrite := true, far := va } := by
  have h1 : (effectiveAp hapTbl apLeaf).getLsbD 1 = true := by
    have hro' : hapTbl[1] = true := hro
    simp [effectiveAp, hro']
  simp [checkStage1Permissions, hwrite, h1]

theorem vmsa_ap_table_ro_overrides_leaf_witness :
    ∃ (ctx : AccessCtx) (hapTbl apLeaf : BitVec 2),
      hapTbl.getLsbD 1 = true ∧
      ctx.access = .write ∧
      checkStage1Permissions ctx (effectiveAp hapTbl apLeaf) false false 3 0x1000#64 =
        some { kind := .permission, level := 3, stage := 1, isWrite := true, far := 0x1000#64 } := by
  refine ⟨{ defaultCtx with access := .write }, 2#2, 1#2, by decide, rfl, by decide⟩

theorem vmsa_ap_table_no_el0_overrides_leaf (apTbl : BitVec 2)
    (hno : apTbl.getLsbD 0 = true) :
    (effectiveAp apTbl 1#2).getLsbD 0 = false := by
  simp only [effectiveAp, hno, ↓reduceIte, BitVec.getLsbD_or]
  split <;> rfl

theorem vmsa_uxn_table_overrides_leaf (uxnLeaf : Bool) (ctx : AccessCtx)
    (va : BitVec 64) (level : Nat)
    (hel0 : ctx.el = .el0) (hexec : ctx.access = .exec) :
    checkStage1Permissions ctx 1#2 (effectiveUxn true uxnLeaf) false level va =
      some { kind := .permission, level := level, stage := 1, isWrite := false, far := va } := by
  simp [checkStage1Permissions, effectiveUxn, hel0, hexec]

theorem vmsa_pxn_table_overrides_leaf (pxnLeaf : Bool) (ctx : AccessCtx)
    (va : BitVec 64) (level : Nat)
    (hel1 : ctx.el = .el1) (hunpriv : ctx.unprivileged = false) (hexec : ctx.access = .exec) :
    checkStage1Permissions ctx 0#2 false (effectivePxn true pxnLeaf) level va =
      some { kind := .permission, level := level, stage := 1, isWrite := false, far := va } := by
  simp [checkStage1Permissions, effectivePxn, hel1, hunpriv, hexec]

theorem vmsa_xn_table_overrides_witness :
    ∃ ctx0 ctx1 : AccessCtx,
      checkStage1Permissions ctx0 1#2 (effectiveUxn true false) false 3 0x1000#64 =
        some { kind := .permission, level := 3, stage := 1, isWrite := false, far := 0x1000#64 } ∧
      checkStage1Permissions ctx1 0#2 false (effectivePxn true false) 3 0x1000#64 =
        some { kind := .permission, level := 3, stage := 1, isWrite := false, far := 0x1000#64 } := by
  refine ⟨{ defaultCtx with el := .el0, access := .exec },
          { defaultCtx with el := .el1, access := .exec }, by decide, by decide⟩

theorem vmsa_pan_blocks_el1_user_rw (ctx : AccessCtx) (va : BitVec 64) (level : Nat)
    (hel1 : ctx.el = .el1) (hunpriv : ctx.unprivileged = false)
    (hpan : ctx.pan = true) (hrw : ctx.access = .read ∨ ctx.access = .write) :
    checkStage1Permissions ctx 1#2 false false level va =
      some { kind := .permission, level := level, stage := 1,
             isWrite := ctx.access == .write, far := va } := by
  rcases hrw with hr | hw
  · simp [checkStage1Permissions, hel1, hunpriv, hpan, hr]
  · simp [checkStage1Permissions, hel1, hunpriv, hpan, hw]

theorem vmsa_pan_blocks_el1_user_rw_witness :
    ∃ ctx : AccessCtx,
      ctx.el = .el1 ∧ ctx.pan = true ∧
      checkStage1Permissions ctx 1#2 false false 3 0x2000#64 =
        some { kind := .permission, level := 3, stage := 1, isWrite := false, far := 0x2000#64 } := by
  exact ⟨{ defaultCtx with el := .el1, pan := true, access := .read }, rfl, rfl, by decide⟩

theorem vmsa_pan_allows_unpriv_when_uao_zero (ctx : AccessCtx) (va : BitVec 64) (level : Nat)
    (hel1 : ctx.el = .el1) (hunpriv : ctx.unprivileged = true)
    (huao : ctx.uao = false)
    (hrw : ctx.access = .read ∨ ctx.access = .write) :
    checkStage1Permissions ctx 1#2 false false level va = none := by
  rcases hrw with hr | hw
  · simp [checkStage1Permissions, hel1, hunpriv, huao, hr]
  · simp [checkStage1Permissions, hel1, hunpriv, huao, hw]

theorem vmsa_wxn_blocks_writable_exec (ctx : AccessCtx) (va : BitVec 64) (level : Nat)
    (hel1 : ctx.el = .el1) (hunpriv : ctx.unprivileged = false)
    (hwxn : ctx.wxn = true) (hexec : ctx.access = .exec) :
    checkStage1Permissions ctx 0#2 false false level va =
      some { kind := .permission, level := level, stage := 1, isWrite := false, far := va } := by
  simp [checkStage1Permissions, hel1, hunpriv, hwxn, hexec]

theorem vmsa_wxn_blocks_el0_writable_exec (ctx : AccessCtx) (va : BitVec 64) (level : Nat)
    (hel0 : ctx.el = .el0) (hwxn : ctx.wxn = true) (hexec : ctx.access = .exec) :
    checkStage1Permissions ctx 1#2 false false level va =
      some { kind := .permission, level := level, stage := 1, isWrite := false, far := va } := by
  simp [checkStage1Permissions, hel0, hwxn, hexec]

theorem vmsa_wxn_blocks_el0_and_el1_exec_witness :
    ∃ ctx0 ctx1 : AccessCtx,
      checkStage1Permissions ctx0 1#2 false false 3 0x400000#64 =
        some { kind := .permission, level := 3, stage := 1, isWrite := false, far := 0x400000#64 } ∧
      checkStage1Permissions ctx1 0#2 false false 3 0x400000#64 =
        some { kind := .permission, level := 3, stage := 1, isWrite := false, far := 0x400000#64 } := by
  refine ⟨{ defaultCtx with el := .el0, access := .exec, wxn := true },
          { defaultCtx with el := .el1, access := .exec, wxn := true }, by decide, by decide⟩

theorem vmsa_el1_exec_ap11_ro_allowed_witness :
    ∃ ctx : AccessCtx,
      ctx.el = .el1 ∧ ctx.access = .exec ∧
      checkStage1Permissions ctx 3#2 false false 3 0x400000#64 = none := by
  exact ⟨{ defaultCtx with el := .el1, access := .exec, wxn := false }, rfl, rfl, by decide⟩

theorem vmsa_el2_ignores_pxn_uses_xn_witness :
    ∃ ctx : AccessCtx,
      ctx.el = .el2 ∧ ctx.access = .exec ∧
      checkStage1Permissions ctx 0#2 false true 3 0x1000#64 = none ∧
      checkStage1Permissions ctx 0#2 true false 3 0x1000#64 =
        some { kind := .permission, level := 3, stage := 1, isWrite := false, far := 0x1000#64 } := by
  exact ⟨{ defaultCtx with el := .el2, access := .exec }, rfl, rfl, by decide, by decide⟩

private theorem getLsbD_lt_56_congr (a b : BitVec 64) (k : Nat) (hk : k < 56)
    (h : BitVec.extractLsb' 0 56 a = BitVec.extractLsb' 0 56 b) :
    a.getLsbD k = b.getLsbD k := by
  have hbit := congrArg (fun x => x.getLsbD k) h
  simpa [BitVec.getLsbD_extractLsb', hk] using hbit

private theorem allBitsEqual_congr (a b : BitVec 64) (lo hi : Nat) (expected : Bool)
    (hhi : hi ≤ 55) (h : BitVec.extractLsb' 0 56 a = BitVec.extractLsb' 0 56 b) :
    allBitsEqual a lo hi expected = allBitsEqual b lo hi expected := by
  have hgo : ∀ (fuel idx : Nat), idx + fuel ≤ 56 →
      allBitsEqual.go a expected idx fuel = allBitsEqual.go b expected idx fuel := by
    intro fuel
    induction fuel with
    | zero => intro _ _; rfl
    | succ f ih =>
      intro idx hidx
      unfold allBitsEqual.go
      rw [getLsbD_lt_56_congr a b idx (by omega) h]
      by_cases heq : (b.getLsbD idx == expected) = true
      · simp [heq, ih (idx + 1) (by omega)]
      · simp [heq]
  unfold allBitsEqual
  by_cases hle : lo > hi
  · simp [hle]
  · simp only [hle, ↓reduceIte]
    exact hgo (hi - lo + 1) lo (by omega)

theorem vmsa_tbi_ignores_top_byte (tcr : TcrFields) (va1 va2 : BitVec 64)
    (hlow : BitVec.extractLsb' 0 56 va1 = BitVec.extractLsb' 0 56 va2)
    (htbi0 : tcr.tbi0 = true) (htbi1 : tcr.tbi1 = true) :
    isCanonicalVa tcr va1 = isCanonicalVa tcr va2 ∧
    stripTopByte va1 true = stripTopByte va2 true := by
  have h55 : isUpperVa va1 = isUpperVa va2 :=
    getLsbD_lt_56_congr va1 va2 55 (by omega) hlow
  refine ⟨?_, ?_⟩
  · unfold isCanonicalVa
    rw [h55]
    simp only [htbi0, htbi1, ite_self]
    by_cases hsz : ((if isUpperVa va2 then tcr.t1sz else tcr.t0sz).toNat < 16 ||
                    (if isUpperVa va2 then tcr.t1sz else tcr.t0sz).toNat > 48) = true
    · simp only [hsz, ↓reduceIte]
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
      exact allBitsEqual_congr va1 va2 _ 55 _ (Nat.le_refl 55) hlow
  · have hb55 : va1[55] = va2[55] := getLsbD_lt_56_congr va1 va2 55 (by omega) hlow
    simp [stripTopByte, hb55, hlow]

theorem vmsa_tbi_preserves_far_on_fault_witness :
    ∃ (tcr : TcrFields) (va : BitVec 64),
      tcr.tbi0 = true ∧
      walkStage1 (fun _ => 0#64) tcr 0x1000#64 0#64 defaultCtx va =
        Except.error { kind := .translation, level := 0, stage := 1,
                       isWrite := false, far := va } := by
  refine ⟨{ defaultTcr4k with tbi0 := true }, 0xaa00000000001000#64, rfl, rfl⟩

theorem vmsa_mair_attr_lookup :
    lookupMairAttr 0x000000000044ff00#64 0#3 = .deviceNGnRnE ∧
    lookupMairAttr 0x000000000044ff00#64 1#3 = .normalWB ∧
    lookupMairAttr 0x000000000044ff00#64 2#3 = .normalNC := by
  decide

theorem vmsa_oa_52bit_lpa_and_lpa2_witness :
    extractOutputAddr ((0xa#64 <<< 12) ||| 0x3#64) 0#64 .g64k 3 52 false =
      (0xa#64 <<< 48) ∧
    extractOutputAddr ((0x3#64 <<< 48) ||| (0x2#64 <<< 8) ||| 0x3#64) 0#64 .g4k 3 52 true =
      (0xb#64 <<< 48) := by
  decide

def WalkOutputsIn (readDesc : BitVec 64 → BitVec 64) (g : Granule)
    (maxPaBits : Nat) (lpa2 : Bool) (va : BitVec 64) (vaBits : Nat)
    (domain : BitVec 64 → Prop) :
    Nat → BitVec 64 → Nat → Prop
  | 0, _, _ => True
  | fuel + 1, tableBase, level =>
    let desc := readDesc (descriptorAddr tableBase va g level vaBits)
    if !desc.getLsbD 0 then True
    else if level < 3 && desc.getLsbD 1 then
      WalkOutputsIn readDesc g maxPaBits lpa2 va vaBits domain fuel
        (extractTableBase desc g maxPaBits lpa2) (level + 1)
    else if (level < 3 && !desc.getLsbD 1 && g.blockAllowed level lpa2) ||
            (level == 3 && desc.getLsbD 1) then
      domain (extractOutputAddr desc va g level maxPaBits lpa2)
    else True

theorem walkStage1Aux_pa_in_domain (readDesc : BitVec 64 → BitVec 64) (g : Granule)
    (maxPaBits : Nat) (lpa2 : Bool) (ctx : AccessCtx) (va : BitVec 64) (vaBits : Nat)
    (domain : BitVec 64 → Prop) :
    ∀ (fuel : Nat) (tableBase : BitVec 64) (level : Nat)
      (apTbl : BitVec 2) (uxnTbl pxnTbl : Bool) (r : TranslationResult),
      WalkOutputsIn readDesc g maxPaBits lpa2 va vaBits domain fuel tableBase level →
      walkStage1Aux readDesc g maxPaBits lpa2 ctx va tableBase level apTbl uxnTbl pxnTbl vaBits fuel =
        Except.ok r →
      domain r.pa
  | 0, _, _, _, _, _, _, _, hwalk => by
    simp [walkStage1Aux] at hwalk
  | fuel + 1, tableBase, level, apTbl, uxnTbl, pxnTbl, r, hdom, hwalk => by
    unfold walkStage1Aux at hwalk
    unfold WalkOutputsIn at hdom
    dsimp only at hwalk hdom
    split at hwalk
    · contradiction
    · rename_i hbit0
      have hb0 : (!(readDesc (descriptorAddr tableBase va g level vaBits)).getLsbD 0) = false := by
        simpa [BitVec.getLsbD_eq_getElem] using hbit0
      simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hdom
      split at hwalk
      · rename_i htbl
        simp only [htbl, ↓reduceIte] at hdom
        split at hwalk
        · contradiction
        · exact walkStage1Aux_pa_in_domain readDesc g maxPaBits lpa2 ctx va vaBits domain
            fuel _ (level + 1) _ _ _ r hdom hwalk
      · rename_i hnotTbl
        simp only [hnotTbl] at hdom
        split at hwalk
        · rename_i hblk
          split at hwalk
          · contradiction
          · rename_i hba
            have hba' : g.blockAllowed level lpa2 = true := by
              cases hval : g.blockAllowed level lpa2 <;> simp_all
            have hcond : (decide (level < 3) &&
                          !(readDesc (descriptorAddr tableBase va g level vaBits)).getLsbD 1 &&
                          g.blockAllowed level lpa2) = true := by
              rw [hblk, hba']
              rfl
            simp only [hcond, Bool.true_or, ↓reduceIte] at hdom
            split at hwalk
            · contradiction
            · split at hwalk
              · contradiction
              · split at hwalk
                · contradiction
                · cases hwalk; exact hdom
        · split at hwalk
          · rename_i hl3
            have hl3' : (level == 3) = true := by
              simp only [Bool.and_eq_true] at hl3
              exact hl3.1
            have hb1 : (readDesc (descriptorAddr tableBase va g level vaBits)).getLsbD 1 = true := by
              simp only [Bool.and_eq_true] at hl3
              simpa [BitVec.getLsbD_eq_getElem] using hl3.2
            have hl3eq : level = 3 := by
              simpa [beq_iff_eq] using hl3'
            have hcond : ((level == 3) &&
                          (readDesc (descriptorAddr tableBase va g level vaBits)).getLsbD 1) = true := by
              simp [hl3', hb1]
            simp only [hcond, Bool.or_true, ↓reduceIte] at hdom
            split at hwalk
            · contradiction
            · split at hwalk
              · contradiction
              · split at hwalk
                · contradiction
                · cases hwalk
                  dsimp only
                  simpa [hl3eq] using hdom
          · contradiction

theorem vmsa_address_space_isolation (readDesc : BitVec 64 → BitVec 64)
    (tcr : TcrFields) (ttbrA0 ttbrA1 ttbrB0 ttbrB1 : BitVec 64)
    (ctx : AccessCtx) (va : BitVec 64) (rA rB : TranslationResult)
    (domainA domainB : BitVec 64 → Prop)
    (hdisj : ∀ pa, ¬(domainA pa ∧ domainB pa))
    (hdomA :
      let upper := isUpperVa va
      let g := if upper then tcr.tg1 else tcr.tg0
      let txsz := (if upper then tcr.t1sz else tcr.t0sz).toNat
      let vaBits := 64 - txsz
      let tbi := if upper then tcr.tbi1 else tcr.tbi0
      let maxPaBits := ipsBits tcr.ips
      let root := extractTableBase (if upper then ttbrA1 else ttbrA0) g maxPaBits tcr.lpa2
      let lvl := g.startLevel txsz
      WalkOutputsIn readDesc g maxPaBits tcr.lpa2 (stripTopByte va tbi) vaBits domainA (4 - lvl) root lvl)
    (hdomB :
      let upper := isUpperVa va
      let g := if upper then tcr.tg1 else tcr.tg0
      let txsz := (if upper then tcr.t1sz else tcr.t0sz).toNat
      let vaBits := 64 - txsz
      let tbi := if upper then tcr.tbi1 else tcr.tbi0
      let maxPaBits := ipsBits tcr.ips
      let root := extractTableBase (if upper then ttbrB1 else ttbrB0) g maxPaBits tcr.lpa2
      let lvl := g.startLevel txsz
      WalkOutputsIn readDesc g maxPaBits tcr.lpa2 (stripTopByte va tbi) vaBits domainB (4 - lvl) root lvl)
    (hA : walkStage1 readDesc tcr ttbrA0 ttbrA1 ctx va = Except.ok rA)
    (hB : walkStage1 readDesc tcr ttbrB0 ttbrB1 ctx va = Except.ok rB) :
    rA.pa ≠ rB.pa := by
  unfold walkStage1 at hA hB
  dsimp only at hA hB hdomA hdomB
  by_cases hnc : isCanonicalVa tcr va = false
  · simp [hnc] at hA
  · have hcan : isCanonicalVa tcr va = true := by cases h : isCanonicalVa tcr va <;> simp_all
    simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hA hB
    by_cases hepd : (if isUpperVa va then tcr.epd1 else tcr.epd0) = true
    · simp [hepd] at hA
    · have hepdF : (if isUpperVa va then tcr.epd1 else tcr.epd0) = false := by
        cases h : (if isUpperVa va then tcr.epd1 else tcr.epd0) <;> simp_all
      simp only [hepdF, Bool.false_eq_true, ↓reduceIte] at hA hB
      have hokA :
          walkStage1Aux readDesc (if isUpperVa va then tcr.tg1 else tcr.tg0)
            (ipsBits tcr.ips) tcr.lpa2 ctx
            (stripTopByte va (if isUpperVa va then tcr.tbi1 else tcr.tbi0))
            (extractTableBase (if isUpperVa va then ttbrA1 else ttbrA0)
              (if isUpperVa va then tcr.tg1 else tcr.tg0) (ipsBits tcr.ips) tcr.lpa2)
            ((if isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
              (if isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
            0#2 false false (64 - (if isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
            (4 - (if isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
              (if isUpperVa va then tcr.t1sz else tcr.t0sz).toNat) = Except.ok rA := by
        generalize hresA :
          walkStage1Aux readDesc (if isUpperVa va then tcr.tg1 else tcr.tg0)
            (ipsBits tcr.ips) tcr.lpa2 ctx
            (stripTopByte va (if isUpperVa va then tcr.tbi1 else tcr.tbi0))
            (extractTableBase (if isUpperVa va then ttbrA1 else ttbrA0)
              (if isUpperVa va then tcr.tg1 else tcr.tg0) (ipsBits tcr.ips) tcr.lpa2)
            ((if isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
              (if isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
            0#2 false false (64 - (if isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
            (4 - (if isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
              (if isUpperVa va then tcr.t1sz else tcr.t0sz).toNat) = resA at hA
        cases resA with
        | ok r =>
          dsimp only at hA
          injection hA with hr
          rw [hr]
        | error f =>
          dsimp only at hA
          contradiction
      have hokB :
          walkStage1Aux readDesc (if isUpperVa va then tcr.tg1 else tcr.tg0)
            (ipsBits tcr.ips) tcr.lpa2 ctx
            (stripTopByte va (if isUpperVa va then tcr.tbi1 else tcr.tbi0))
            (extractTableBase (if isUpperVa va then ttbrB1 else ttbrB0)
              (if isUpperVa va then tcr.tg1 else tcr.tg0) (ipsBits tcr.ips) tcr.lpa2)
            ((if isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
              (if isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
            0#2 false false (64 - (if isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
            (4 - (if isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
              (if isUpperVa va then tcr.t1sz else tcr.t0sz).toNat) = Except.ok rB := by
        generalize hresB :
          walkStage1Aux readDesc (if isUpperVa va then tcr.tg1 else tcr.tg0)
            (ipsBits tcr.ips) tcr.lpa2 ctx
            (stripTopByte va (if isUpperVa va then tcr.tbi1 else tcr.tbi0))
            (extractTableBase (if isUpperVa va then ttbrB1 else ttbrB0)
              (if isUpperVa va then tcr.tg1 else tcr.tg0) (ipsBits tcr.ips) tcr.lpa2)
            ((if isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
              (if isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
            0#2 false false (64 - (if isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
            (4 - (if isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
              (if isUpperVa va then tcr.t1sz else tcr.t0sz).toNat) = resB at hB
        cases resB with
        | ok r =>
          dsimp only at hB
          injection hB with hr
          rw [hr]
        | error f =>
          dsimp only at hB
          contradiction
      have hinA : domainA rA.pa :=
        walkStage1Aux_pa_in_domain readDesc _ _ _ _ _ _ domainA _ _ _ _ _ _ _ hdomA hokA
      have hinB : domainB rB.pa :=
        walkStage1Aux_pa_in_domain readDesc _ _ _ _ _ _ domainB _ _ _ _ _ _ _ hdomB hokB
      intro heq
      rw [heq] at hinA
      exact hdisj rB.pa ⟨hinA, hinB⟩

private def samplePageDesc (pa : BitVec 64) (af : Bool) (ap : BitVec 2)
    (attrIndx : BitVec 3) : BitVec 64 :=
  BitVec.ofNat 64 (pa.toNat |||
    (if af then 1 <<< 10 else 0) |||
    (ap.toNat <<< 6) |||
    (attrIndx.toNat <<< 2) ||| 3)

private def sampleReadDesc (a : BitVec 64) : BitVec 64 :=
  if a == 0x1000#64 then 0x2003#64
  else if a == 0x2000#64 then 0x3003#64
  else if a == 0x3000#64 then 0x4003#64
  else if a == 0x4000#64 then samplePageDesc 0x80000#64 true 0#2 1#3
  else 0#64

theorem vmsa_walk_stage1_valid_witness :
    ∃ r : TranslationResult,
      walkStage1 sampleReadDesc defaultTcr4k 0x1000#64 0#64 defaultCtx 0#64 = Except.ok r ∧
      r.pa = 0x80000#64 ∧
      r.attr = .normalWB := by
  refine ⟨{ pa := 0x80000#64, attr := .normalWB, ap := 0#2,
            uxn := false, pxn := false, ng := false, level := 3, pageSize := 4096 }, ?_, rfl, rfl⟩
  rfl

private def sampleReadDescB (a : BitVec 64) : BitVec 64 :=
  if a == 0x5000#64 then 0x6003#64
  else if a == 0x6000#64 then 0x7003#64
  else if a == 0x7000#64 then 0x8003#64
  else if a == 0x8000#64 then samplePageDesc 0x90000#64 true 0#2 1#3
  else sampleReadDesc a

theorem vmsa_distinct_roots_isolate_pa :
    ∃ rA rB : TranslationResult,
      walkStage1 sampleReadDescB defaultTcr4k 0x1000#64 0#64 defaultCtx 0#64 = Except.ok rA ∧
      walkStage1 sampleReadDescB defaultTcr4k 0x5000#64 0#64 defaultCtx 0#64 = Except.ok rB ∧
      rA.pa ≠ rB.pa := by
  refine ⟨{ pa := 0x80000#64, attr := .normalWB, ap := 0#2,
            uxn := false, pxn := false, ng := false, level := 3, pageSize := 4096 },
          { pa := 0x90000#64, attr := .normalWB, ap := 0#2,
            uxn := false, pxn := false, ng := false, level := 3, pageSize := 4096 }, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · decide

theorem stage2_s2ap_none_faults (xn : BitVec 2) (ctx : AccessCtx) (level : Nat) (ipa : BitVec 64)
    (hrw : ctx.access = .read ∨ ctx.access = .write) :
    checkStage2Permissions 0#2 xn ctx level ipa =
      some { kind := .permission, level := level, stage := 2,
             isWrite := ctx.access == .write, far := ipa } := by
  rcases hrw with hr | hw
  · simp [checkStage2Permissions, hr]
  · simp [checkStage2Permissions, hw]

theorem stage2_s2ap_none_faults_witness :
    ∃ ctx : AccessCtx,
      checkStage2Permissions 0#2 0#2 ctx 3 0x80000#64 =
        some { kind := .permission, level := 3, stage := 2,
               isWrite := false, far := 0x80000#64 } := by
  exact ⟨defaultCtx, by decide⟩

private def defaultVtcr4k : VtcrFields :=
  { t0sz := 16#6, sl0 := 2#2, tg0 := .g4k, ps := 5#3,
    sh0 := 0#2, orgn0 := 0#2, irgn0 := 0#2, ha := false, hd := false }

private def sampleS2Desc (a : BitVec 64) : BitVec 64 :=
  if a == 0x10000#64 then 0x11003#64
  else if a == 0x11000#64 then 0x12003#64
  else if a == 0x12000#64 then 0x13003#64
  else if a == 0x13000#64 then samplePageDesc 0xa0000#64 true 3#2 0#3
  else if a == 0x20000#64 then 0x21003#64
  else if a == 0x21000#64 then 0x22003#64
  else if a == 0x22000#64 then 0x23003#64
  else if a == 0x23000#64 then samplePageDesc 0xb0000#64 true 3#2 0#3
  else 0#64

theorem stage2_ipa_isolation :
    ∃ rA rB : TranslationResult,
      walkStage2 sampleS2Desc defaultVtcr4k 0x10000#64 defaultCtx 0#64 = Except.ok rA ∧
      walkStage2 sampleS2Desc defaultVtcr4k 0x20000#64 defaultCtx 0#64 = Except.ok rB ∧
      rA.pa ≠ rB.pa := by
  refine ⟨{ pa := 0xa0000#64, attr := .deviceNGnRnE, ap := 3#2,
            uxn := false, pxn := false, ng := false, level := 3, pageSize := 4096 },
          { pa := 0xb0000#64, attr := .deviceNGnRnE, ap := 3#2,
            uxn := false, pxn := false, ng := false, level := 3, pageSize := 4096 }, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · decide

theorem stage2_invalid_sl0_t0sz_faults_witness :
    ∃ vtcr : VtcrFields,
      vtcr.tg0 = .g4k ∧ vtcr.t0sz = 16#6 ∧ vtcr.sl0 = 0#2 ∧
      walkStage2 sampleS2Desc vtcr 0x10000#64 defaultCtx 0#64 =
        Except.error { kind := .translation, level := 0, stage := 2,
                       isWrite := false, far := 0#64 } := by
  refine ⟨{ defaultVtcr4k with sl0 := 0#2 }, rfl, rfl, rfl, rfl⟩

private def sampleS1S2Mem (a : BitVec 64) : BitVec 64 :=
  if a == 0x10000#64 then 0x11003#64
  else if a == 0x11000#64 then 0x12003#64
  else if a == 0x12000#64 then 0x13003#64
  else if a == 0x13000#64 then samplePageDesc 0x1000#64 true 3#2 0#3
  else 0#64

theorem vmsa_stage1_ptw_translates_via_stage2_witness :
    ∃ f : VmsaFault,
      translateStage1And2 sampleS1S2Mem defaultTcr4k 0x1000#64 0#64 defaultVtcr4k
        0x10000#64 defaultCtx 0#64 = Except.error f ∧
      f.stage = 2 ∧
      f.far = 0#64 := by
  refine ⟨{ kind := .translation, level := 3, stage := 2, isWrite := false, far := 0#64 },
    rfl, rfl, rfl⟩

private def sampleS1S2DataFaultMem (a : BitVec 64) : BitVec 64 :=
  if a == 0x10000#64 then 0x11003#64
  else if a == 0x11000#64 then 0x12003#64
  else if a == 0x12000#64 then 0x13003#64
  else if a == 0x13008#64 then
    BitVec.ofNat 64 (0x1000 ||| (1 <<< 10) ||| (3 <<< 6) ||| (0xf <<< 2) ||| 3)
  else if a == 0x13010#64 then
    BitVec.ofNat 64 (0x2000 ||| (1 <<< 10) ||| (3 <<< 6) ||| (0xf <<< 2) ||| 3)
  else if a == 0x13018#64 then
    BitVec.ofNat 64 (0x3000 ||| (1 <<< 10) ||| (3 <<< 6) ||| (0xf <<< 2) ||| 3)
  else if a == 0x13020#64 then
    BitVec.ofNat 64 (0x4000 ||| (1 <<< 10) ||| (3 <<< 6) ||| (0xf <<< 2) ||| 3)
  else if a == 0x1000#64 then 0x2003#64
  else if a == 0x2000#64 then 0x3003#64
  else if a == 0x3000#64 then 0x4003#64
  else if a == 0x4000#64 then samplePageDesc 0x80000#64 true 0#2 1#3
  else 0#64

private def sampleS1S2CombMem (a : BitVec 64) : BitVec 64 :=
  if a == 0x13400#64 then
    BitVec.ofNat 64 ((2 <<< 53) ||| 0x90000 ||| (1 <<< 10) ||| (1 <<< 6) ||| (0xf <<< 2) ||| 3)
  else sampleS1S2DataFaultMem a

theorem vmsa_stage2_fault_reports_va_in_far_witness :
    ∃ f : VmsaFault,
      translateStage1And2 sampleS1S2DataFaultMem defaultTcr4k 0x1000#64 0#64 defaultVtcr4k
        0x10000#64 defaultCtx 0#64 = Except.error f ∧
      f.stage = 2 ∧
      f.far = 0#64 := by
  refine ⟨{ kind := .translation, level := 3, stage := 2, isWrite := false, far := 0#64 },
    rfl, rfl, rfl⟩

theorem vmsa_stage2_combines_permissions_witness :
    ∃ r : TranslationResult,
      translateStage1And2 sampleS1S2CombMem defaultTcr4k 0x1000#64 0#64 defaultVtcr4k
        0x10000#64 defaultCtx 0#64 = Except.ok r ∧
      r.pa = 0x90000#64 ∧
      r.uxn = true ∧
      r.pxn = true ∧
      r.ap = 2#2 := by
  refine ⟨{ pa := 0x90000#64, attr := .normalWB, ap := 2#2,
            uxn := true, pxn := true, ng := false, level := 3, pageSize := 4096 },
    rfl, rfl, rfl, rfl, rfl⟩

theorem bbm_live_overwrite_causes_conflict (s : TlbState) (eOld eNew : TlbEntry)
    (hmem : eOld ∈ s.entries)
    (hvalid : eNew.valid = true)
    (hconf : tlbEntriesConflict eOld eNew = true) :
    (tlbInsert s eNew).conflictFault = true := by
  simp only [tlbInsert, hvalid, Bool.true_and, Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  exact ⟨eOld, hmem, hconf⟩

private def sampleTlbEntry (asid : BitVec 16) (global : Bool)
    (vaBase paBase : BitVec 64) : TlbEntry :=
  { valid := true
    vmid := 0#16
    asid := asid
    global := global
    isLastLevel := true
    vaBase := vaBase
    sizeBytes := 4096
    paBase := paBase
    ap := 0#2
    uxn := false
    pxn := false
    attr := .normalWB }

theorem bbm_live_overwrite_causes_conflict_witness :
    ∃ (s : TlbState) (eNew : TlbEntry),
      (tlbInsert s eNew).conflictFault = true := by
  let eOld := sampleTlbEntry 1#16 false 0x1000#64 0x80000#64
  let eNew := sampleTlbEntry 1#16 false 0x1000#64 0x90000#64
  refine ⟨tlbInsert TlbState.empty eOld, eNew, by decide⟩

theorem bbm_invalidate_tlbi_prevents_conflict (s : TlbState) (vmid : BitVec 16)
    (op : TlbiOp) (eNew : TlbEntry)
    (hclean : s.conflictFault = false)
    (hnoRem : ∀ e, e ∈ s.entries → tlbiMatches vmid op e = false → tlbEntriesConflict e eNew = false) :
    (tlbInsert (tlbiOp s vmid op) eNew).conflictFault = false := by
  simp only [tlbInsert, tlbiOp, hclean, Bool.false_or]
  by_cases hv : eNew.valid
  · simp only [hv, Bool.true_and, List.any_eq_false, List.mem_filter, Bool.not_eq_true']
    intro e ⟨hmem, hkeep⟩
    rw [hnoRem e hmem hkeep]
    decide
  · simp [hv]

theorem bbm_invalidate_tlbi_prevents_conflict_witness :
    ∃ (s : TlbState) (eNew : TlbEntry),
      s.conflictFault = false ∧
      (tlbInsert (tlbiOp s 0#16 (.vae1is 1#16 0x1000#64)) eNew).conflictFault = false := by
  let eOld := sampleTlbEntry 1#16 false 0x1000#64 0x80000#64
  let eNew := sampleTlbEntry 1#16 false 0x1000#64 0x90000#64
  refine ⟨tlbInsert TlbState.empty eOld, eNew, by decide, by decide⟩

theorem tlbi_aside1is_preserves_global (s : TlbState) (vmid asid : BitVec 16) (e : TlbEntry)
    (hmem : e ∈ s.entries) (hglob : e.global = true) :
    e ∈ (tlbiOp s vmid (.aside1is asid)).entries := by
  simp only [tlbiOp, List.mem_filter]
  exact ⟨hmem, by simp [tlbiMatches, hglob]⟩

theorem tlbi_aside1is_removes_matching_asid (s : TlbState) (vmid asid : BitVec 16) (e : TlbEntry)
    (hel : e.el = .el1) (hvmid : e.vmid = vmid) (hnglob : e.global = false) (hasid : e.asid = asid) :
    e ∉ (tlbiOp s vmid (.aside1is asid)).entries := by
  simp only [tlbiOp, List.mem_filter, not_and]
  intro _
  simp [tlbiMatches, hel, hvmid, hnglob, hasid]

theorem tlbi_vae1is_preserves_global (s : TlbState) (vmid asid : BitVec 16)
    (va : BitVec 64) (e : TlbEntry)
    (hmem : e ∈ s.entries) (hglob : e.global = true) :
    e ∈ (tlbiOp s vmid (.vae1is asid va)).entries := by
  simp only [tlbiOp, List.mem_filter]
  exact ⟨hmem, by simp [tlbiMatches, hglob]⟩

theorem tlbi_vale1is_preserves_global (s : TlbState) (vmid asid : BitVec 16)
    (va : BitVec 64) (e : TlbEntry)
    (hmem : e ∈ s.entries) (hglob : e.global = true) :
    e ∈ (tlbiOp s vmid (.vale1is asid va)).entries := by
  simp only [tlbiOp, List.mem_filter]
  exact ⟨hmem, by simp [tlbiMatches, hglob]⟩

theorem tlbi_vae1is_removes_matching_non_global (s : TlbState) (vmid asid : BitVec 16)
    (va : BitVec 64) (e : TlbEntry)
    (hel : e.el = .el1) (hvmid : e.vmid = vmid) (hnglob : e.global = false)
    (hasid : e.asid = asid) (hin : vaInEntry va e = true) :
    e ∉ (tlbiOp s vmid (.vae1is asid va)).entries := by
  simp only [tlbiOp, List.mem_filter, not_and]
  intro _
  simp [tlbiMatches, hel, hvmid, hnglob, hasid, hin]

theorem tlbi_vae1is_vale1is_global_witness :
    ∃ e : TlbEntry,
      e.global = true ∧
      tlbiMatches 0#16 (.vae1is 2#16 0x1000#64) e = false ∧
      tlbiMatches 0#16 (.vale1is 2#16 0x1000#64) e = false := by
  exact ⟨sampleTlbEntry 1#16 true 0x1000#64 0x80000#64, rfl, by decide, by decide⟩

theorem tlbi_vmalle1is_clears_vmid (s : TlbState) (vmid : BitVec 16) (e : TlbEntry)
    (hel : e.el = .el1) (hvmid : e.vmid = vmid) :
    e ∉ (tlbiOp s vmid .vmalle1is).entries := by
  simp only [tlbiOp, List.mem_filter, not_and]
  intro _
  simp [tlbiMatches, hel, hvmid]

theorem tlbi_vmalle1is_preserves_other_vmid (s : TlbState) (vmid : BitVec 16) (e : TlbEntry)
    (hmem : e ∈ s.entries) (hne : e.vmid ≠ vmid) :
    e ∈ (tlbiOp s vmid .vmalle1is).entries := by
  simp only [tlbiOp, List.mem_filter]
  refine ⟨hmem, ?_⟩
  simp [tlbiMatches, hne]

theorem tlbi_vaae1is_removes_global_matching_va (s : TlbState) (vmid : BitVec 16)
    (va : BitVec 64) (e : TlbEntry)
    (hel : e.el = .el1) (hvmid : e.vmid = vmid) (hin : vaInEntry va e = true) :
    e ∉ (tlbiOp s vmid (.vaae1is va)).entries := by
  simp only [tlbiOp, List.mem_filter, not_and]
  intro _
  simp [tlbiMatches, hel, hvmid, hin]

theorem takeException_same_el_spx_offset (s : ArchState) (f : Fault) (kind : IrqKind)
    (hsp : s.pstate.spSel = true)
    (htgt : targetExceptionLevel s s.pstate.el kind f.ec = s.pstate.el) :
    (takeException s f kind).pc =
      vbarForEL s s.pstate.el + (0x200#64 + kind.offset) := by
  simp [takeException, htgt, vectorOffsetWithSp, hsp]

theorem takeException_same_el_sp0_offset (s : ArchState) (f : Fault) (kind : IrqKind)
    (hsp : s.pstate.spSel = false)
    (htgt : targetExceptionLevel s s.pstate.el kind f.ec = s.pstate.el) :
    (takeException s f kind).pc =
      vbarForEL s s.pstate.el + (0x000#64 + kind.offset) := by
  simp [takeException, htgt, vectorOffsetWithSp, hsp]

theorem takeException_lower_el_aarch64_offset (s : ArchState) (f : Fault) (kind : IrqKind)
    (target : ExceptionLevel)
    (htgt : targetExceptionLevel s s.pstate.el kind f.ec = target)
    (hlt : s.pstate.el.toNat < target.toNat) :
    (takeException s f kind).pc =
      vbarForEL s target + (0x400#64 + kind.offset) := by
  have hne : s.pstate.el ≠ target := by
    intro heq
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt
  simp [takeException, htgt, vectorOffsetWithSp, hne, hlt]

theorem vectorOffset_lower_el_aarch32 (fromEL targetEL : ExceptionLevel) (kind : IrqKind)
    (hlt : fromEL.toNat < targetEL.toNat) :
    vectorOffset fromEL targetEL false kind = 0x600#64 + kind.offset := by
  have hne : fromEL ≠ targetEL := by
    intro heq
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt
  simp [vectorOffset, vectorOffsetWithSp, hne, hlt]

theorem takeException_masks_daif_and_clears_btype (s : ArchState) (f : Fault) (kind : IrqKind) :
    let s' := takeException s f kind
    s'.pstate.d = true ∧
    s'.pstate.a = true ∧
    s'.pstate.i = true ∧
    s'.pstate.f = true ∧
    s'.pstate.uao = false ∧
    s'.pstate.btype = 0#2 ∧
    s'.pstate.ss = false ∧
    s'.pstate.spSel = true ∧
    s'.excl = ExclusiveMonitor.clear := by
  simp [takeException]

theorem takeException_clears_uao_and_excl_witness :
    ∃ s : ArchState,
      s.pstate.uao = true ∧
      s.excl.valid = true ∧
      (takeException s (mkFault .ecUnknown 0#25 0#64 0#64) .irq).pstate.uao = false ∧
      (takeException s (mkFault .ecUnknown 0#25 0#64 0#64) .irq).excl.valid = false := by
  let s : ArchState := {
    ArchState.init with
    pstate := { PState.default with uao := true }
    excl := { valid := true, addr := 0x1000#64, sizeBytes := 8 }
  }
  refine ⟨s, rfl, rfl, by decide, by decide⟩

theorem takeException_sets_pan_when_span_zero (s : ArchState) (f : Fault) (kind : IrqKind)
    (htgt : targetExceptionLevel s s.pstate.el kind f.ec = .el1)
    (hspan : (readSysReg s SysRegId.SCTLR_EL1).getLsbD 23 = false) :
    (takeException s f kind).pstate.pan = true := by
  have hs : (readSysReg s SysRegId.SCTLR_EL1)[23] = false := hspan
  simp [takeException, htgt, hs]

theorem takeException_preserves_pan_when_span_one (s : ArchState) (f : Fault) (kind : IrqKind)
    (htgt : targetExceptionLevel s s.pstate.el kind f.ec = .el1)
    (hspan : (readSysReg s SysRegId.SCTLR_EL1).getLsbD 23 = true) :
    (takeException s f kind).pstate.pan = s.pstate.pan := by
  have hs : (readSysReg s SysRegId.SCTLR_EL1)[23] = true := hspan
  simp [takeException, htgt, hs]

theorem targetEL_smc_routes_to_el3 (s : ArchState) (fromEL : ExceptionLevel)
    (hne : fromEL ≠ .el0) :
    targetExceptionLevel s fromEL .sync .ecSmc64 = .el3 := by
  cases fromEL with
  | el0 => contradiction
  | el1 => simp [targetExceptionLevel]
  | el2 => simp [targetExceptionLevel]
  | el3 => simp [targetExceptionLevel]

theorem targetEL_hvc_smc_from_el0_not_escalated (s : ArchState)
    (htge : (readSysReg s SysRegId.HCR_EL2).getLsbD 27 = false) :
    targetExceptionLevel s .el0 .sync .ecHvc64 = .el1 ∧
    targetExceptionLevel s .el0 .sync .ecSmc64 = .el1 := by
  have ht : (readSysReg s SysRegId.HCR_EL2)[27] = false := htge
  simp [targetExceptionLevel, ht]

theorem targetEL_hvc_smc_from_el0_witness :
    ∃ s : ArchState,
      targetExceptionLevel s .el0 .sync .ecHvc64 = .el1 ∧
      targetExceptionLevel s .el0 .sync .ecSmc64 = .el1 ∧
      targetExceptionLevel s .el1 .sync .ecHvc64 = .el2 ∧
      targetExceptionLevel s .el1 .sync .ecSmc64 = .el3 := by
  exact ⟨ArchState.init, by decide, by decide, by decide, by decide⟩

theorem targetEL_tge_routes_el0_irq_to_el2 (s : ArchState)
    (htge : (readSysReg s SysRegId.HCR_EL2).getLsbD 27 = true)
    (hscr : (readSysReg s SysRegId.SCR_EL3).getLsbD 1 = false) :
    targetExceptionLevel s .el0 .irq .ecUnknown = .el2 := by
  have ht : (readSysReg s SysRegId.HCR_EL2)[27] = true := htge
  have hs : (readSysReg s SysRegId.SCR_EL3)[1] = false := hscr
  simp [targetExceptionLevel, ht, hs, ExceptionLevel.le, ExceptionLevel.toNat]

private theorem gicMinActivePrioRange_le_active (g : GicState) :
    ∀ (fuel lo len id : Nat),
      len ≤ 2 ^ fuel → lo ≤ id → id < lo + len →
      g.active id = true → g.prioDropped id = false →
      gicMinActivePrioRange g lo len (fuel + 1) ≤ (g.priority id).toNat
  | 0, lo, len, id, hpow, hlo, hhi, hact, hnd => by
    have hle1 : len ≤ 1 := by simpa using hpow
    have hlen1 : len = 1 := by omega
    have hid : id = lo := by omega
    subst hid
    simp [gicMinActivePrioRange, hlen1, hact, hnd]
  | fuel + 1, lo, len, id, hpow, hlo, hhi, hact, hnd => by
    unfold gicMinActivePrioRange
    by_cases h0 : len = 0
    · omega
    · have h0b : (len == 0) = false := by simp [h0]
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : len = 1
      · have hid : id = lo := by omega
        subst hid
        simp [h1, hact, hnd]
      · have h1b : (len == 1) = false := by simp [h1]
        simp only [h1b, Bool.false_eq_true, ↓reduceIte]
        have hpow2 : len ≤ 2 ^ fuel + 2 ^ fuel := by
          have := Nat.pow_succ 2 fuel
          omega
        have hhalfLe : len / 2 ≤ 2 ^ fuel := by omega
        have hrestLe : len - len / 2 ≤ 2 ^ fuel := by omega
        by_cases hleft : id < lo + len / 2
        · exact Nat.le_trans (Nat.min_le_left _ _)
            (gicMinActivePrioRange_le_active g fuel lo (len / 2) id hhalfLe hlo hleft hact hnd)
        · exact Nat.le_trans (Nat.min_le_right _ _)
            (gicMinActivePrioRange_le_active g fuel (lo + len / 2) (len - len / 2) id
              hrestLe (by omega) (by omega) hact hnd)

theorem gic_rpr_blocks_lower_priority_preemption (g : GicState) (actId candId : Nat)
    (hactLt : actId < 1020) (hact : g.active actId = true)
    (hprio : (g.priority actId).toNat ≤ (g.priority candId).toNat)
    (hnd : g.prioDropped actId = false := by rfl) :
    gicCanAck g candId = false := by
  have hrpr : gicRunningPriority g ≤ (g.priority actId).toNat :=
    gicMinActivePrioRange_le_active g 10 0 1020 actId (by decide) (Nat.zero_le _) (by omega) hact hnd
  have hnotLt : ¬((g.priority candId).toNat < gicRunningPriority g) := by omega
  simp [gicCanAck, hnotLt]

theorem gic_rpr_blocks_lower_priority_witness :
    ∃ g : GicState,
      g.active 32 = true ∧
      g.pending 33 = true ∧
      gicCanAck g 33 = false := by
  let g : GicState := {
    GicState.init with
    enabled := fun id => id == 32 || id == 33
    active := fun id => id == 32
    pending := fun id => id == 33
    priority := fun id => if id == 32 then 0x10#8 else 0x80#8
  }
  refine ⟨g, rfl, rfl, ?_⟩
  exact gic_rpr_blocks_lower_priority_preemption g 32 33 (by omega) rfl (by decide)

theorem gic_spurious_1023_preserves_active (g : GicState) (cand : Option Nat)
    (hsp : (gicAckIar1 g cand).1 = g.spurious1023)
    (hvalid : g.spurious1023 = 1023) :
    (gicAckIar1 g cand).2 = g := by
  cases cand with
  | none => rfl
  | some id =>
    unfold gicAckIar1 at hsp ⊢
    by_cases hcan : gicCanAck g id = true
    · simp only [hcan, ↓reduceIte] at hsp
      have hlt : id < 1020 := by
        unfold gicCanAck at hcan
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
        exact hcan.1.1.1.1.1
      omega
    · simp [hcan]

theorem gic_spurious_1023_witness :
    ∃ g : GicState,
      (gicAckIar1 g (some 1023)).1 = 1023 ∧
      (gicAckIar1 g (some 1023)).2 = g := by
  exact ⟨GicState.init, by decide, rfl⟩

theorem gic_icenabler_sets_rwp_pending (g : GicState) (intId : Nat) :
    let g' := gicDsbSy (gicWriteIcenabler g intId)
    g'.enabled intId = false ∧ g'.rwpPending = true := by
  simp [gicDsbSy, gicWriteIcenabler]

theorem gic_rwp_clear_quiesces_spi (g : GicState) (intId : Nat) :
    let g' := gicPollRwpClear (gicDsbSy (gicWriteIcenabler g intId))
    g'.enabled intId = false ∧ g'.rwpPending = false := by
  simp [gicPollRwpClear, gicDsbSy, gicWriteIcenabler]

theorem gic_split_eoi_requires_dir (g : GicState) (intId : Nat)
    (heoi : g.eoimode = true) (hact : g.active intId = true) (hvalid : intId < 1020) :
    (gicWriteEoir1 g intId).active intId = true ∧
    (gicWriteDir (gicWriteEoir1 g intId) intId).active intId = false := by
  have hge : ¬(intId ≥ 1020) := by omega
  simp [gicWriteEoir1, gicWriteDir, heoi, hact, hge]

theorem gic_spurious_eoir_noop (g : GicState) :
    gicWriteEoir1 g 1023 = g ∧ gicWriteDir g 1023 = g := by
  simp [gicWriteEoir1, gicWriteDir]

theorem smmu_bypass_disabled_blocks_unmapped_dma (s : SmmuState)
    (sid : BitVec 32) (iova : BitVec 64)
    (hge : s.gerror = 0#32)
    (hbypass : s.bypassDisabled = true)
    (hnone : s.steTable sid = none) :
    smmuTranslateDma s sid iova =
      (none, { s with eventq := .cBadSte sid :: s.eventq }) := by
  simp [smmuTranslateDma, hge, hbypass, hnone]

private def emptySmmuState : SmmuState :=
  { bypassDisabled := true
    gerror         := 0#32
    steTable       := fun _ => none
    cmdq           := []
    eventq         := []
    cfgiEpoch      := 0
    tlbiEpoch      := 0
    atcInvEpoch    := 0
    syncEpoch      := 0
    currentEpoch   := 0 }

theorem smmu_bypass_disabled_witness :
    ∃ s : SmmuState,
      s.bypassDisabled = true ∧
      (smmuTranslateDma s 1#32 0x1000#64).1 = none := by
  exact ⟨emptySmmuState, rfl, by decide⟩

theorem smmu_gerror_halts_dma (s : SmmuState)
    (sid : BitVec 32) (iova : BitVec 64)
    (hge : s.gerror.getLsbD 8 = true) :
    smmuTranslateDma s sid iova =
      (none, { s with eventq := .gerrorHalt sid :: s.eventq }) := by
  simp [smmuTranslateDma, hge]

theorem smmu_gerror_halts_dma_witness :
    ∃ s : SmmuState,
      s.gerror.getLsbD 8 = true ∧
      (smmuTranslateDma s 1#32 0x1000#64).1 = none := by
  exact ⟨{ emptySmmuState with gerror := 0x100#32 }, by decide, by decide⟩

theorem smmu_ste_config_abort_blocks_dma (s : SmmuState)
    (sid : BitVec 32) (iova : BitVec 64) (ste : SteEntry)
    (hge : s.gerror = 0#32)
    (hste : s.steTable sid = some ste)
    (hvalid : ste.valid = true)
    (hcfg : ste.config = 0b000#3) :
    smmuTranslateDma s sid iova = (none, s) := by
  simp [smmuTranslateDma, hge, hste, hvalid, hcfg]

theorem smmu_ste_config_abort_witness :
    ∃ s : SmmuState,
      (smmuTranslateDma s 1#32 0x1000#64).1 = none := by
  let ste : SteEntry := {
    valid := true
    config := 0b000#3
    hasAts := false
    iovaToPa := fun _ => some 0x11000#64
  }
  exact ⟨{ emptySmmuState with steTable := fun _ => some ste }, by decide⟩

theorem smmu_reclaim_requires_atc_before_sync (s : SmmuState) (grantEpoch : Nat)
    (hsafe : dmaReclaimSafe s true grantEpoch = true) :
    s.gerror = 0#32 ∧
    !s.cmdq.isEmpty ∧
    s.cfgiEpoch ≥ grantEpoch ∧
    s.tlbiEpoch ≥ grantEpoch ∧
    s.atcInvEpoch ≥ grantEpoch ∧
    s.syncEpoch > s.atcInvEpoch ∧
    s.syncEpoch > s.cfgiEpoch ∧
    s.syncEpoch > s.tlbiEpoch := by
  unfold dmaReclaimSafe at hsafe
  simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq, decide_eq_true_eq] at hsafe
  have hge : s.gerror = 0#32 := hsafe.1.1.1.1.1.1
  have hne : !s.cmdq.isEmpty = true := hsafe.1.1.1.1.1.2
  have hcfgiG : s.cfgiEpoch ≥ grantEpoch := hsafe.1.1.1.1.2
  have htlbiG : s.tlbiEpoch ≥ grantEpoch := hsafe.1.1.1.2
  have hatcG : s.atcInvEpoch ≥ grantEpoch := hsafe.1.1.2
  have hsyncGt : max s.cfgiEpoch (max s.tlbiEpoch s.atcInvEpoch) < s.syncEpoch := hsafe.1.2
  have hcfgi : s.syncEpoch > s.cfgiEpoch :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hsyncGt
  have hright : max s.tlbiEpoch s.atcInvEpoch < s.syncEpoch :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hsyncGt
  have htlbi : s.syncEpoch > s.tlbiEpoch :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hright
  have hatc : s.syncEpoch > s.atcInvEpoch :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hright
  exact ⟨hge, hne, hcfgiG, htlbiG, hatcG, hatc, hcfgi, htlbi⟩

theorem smmu_reclaim_safe_satisfied_witness :
    let s1 := smmuSubmitCmd emptySmmuState (.cfgiSte 1#32)
    let s2 := smmuSubmitCmd s1 (.tlbiNhVa 1#32 0x1000#64)
    let s3 := smmuSubmitCmd s2 (.atcInv 1#32)
    let s4 := smmuSubmitCmd s3 .sync
    dmaReclaimSafe s4 true 1 = true ∧
    dmaReclaimSafeForSid s4 1#32 true 1 = true := by
  decide

theorem smmu_reclaim_rejects_empty_wrong_sid_and_equal_epoch :
    let sEq : SmmuState := {
      emptySmmuState with
      cmdq := [.cfgiSte 1#32, .tlbiNhVa 1#32 0x1000#64, .atcInv 1#32, .sync]
      cfgiEpoch := 1, tlbiEpoch := 2, atcInvEpoch := 3, syncEpoch := 3, currentEpoch := 3
    }
    let sWrongSid := smmuSubmitCmd
      (smmuSubmitCmd
        (smmuSubmitCmd
          (smmuSubmitCmd emptySmmuState (.cfgiSte 99#32))
          (.tlbiNhVa 99#32 0x1000#64))
        (.atcInv 99#32))
      .sync
    dmaReclaimSafe emptySmmuState false 5 = false ∧
    dmaReclaimSafe emptySmmuState true 0 = false ∧
    dmaReclaimSafe sEq true 1 = false ∧
    dmaReclaimSafeForSid sWrongSid 1#32 true 1 = false := by
  decide

private theorem applyStoreWrites_append (d : Nat → BitVec 64 → Option (BitVec 8 × Bool))
    (core : Nat) (xs ys : List (BitVec 64 × BitVec 8)) :
    ∀ c a, applyStoreWrites d core (xs ++ ys) c a =
           applyStoreWrites (applyStoreWrites d core xs) core ys c a := by
  induction xs generalizing d with
  | nil => intro c a; rfl
  | cons x rest ih =>
    intro c a
    exact ih _ c a

private theorem applyStoreWrites_singleton (d : Nat → BitVec 64 → Option (BitVec 8 × Bool))
    (core : Nat) (addr : BitVec 64) (val : BitVec 8) :
    applyStoreWrites d core [(addr, val)] core addr = some (val, true) := by
  simp [applyStoreWrites]

private theorem applyDirtyOwners_append (own : BitVec 64 → Option Nat)
    (core : Nat) (xs ys : List (BitVec 64 × BitVec 8)) :
    ∀ a, applyDirtyOwners own core (xs ++ ys) a =
         applyDirtyOwners (applyDirtyOwners own core xs) core ys a := by
  induction xs generalizing own with
  | nil => intro a; rfl
  | cons x rest ih =>
    intro a
    exact ih _ a

private theorem applyDirtyOwners_singleton (own : BitVec 64 → Option Nat)
    (core : Nat) (addr : BitVec 64) (val : BitVec 8) :
    applyDirtyOwners own core [(addr, val)] addr = some core := by
  simp [applyDirtyOwners]

private theorem stlrByte_sets_dcache_and_owner (s : LineState) (core : Nat)
    (addr : BitVec 64) (val : BitVec 8) :
    (stlrByte s core addr val).dcache core addr = some (val, true) ∧
    (stlrByte s core addr val).dirtyOwner addr = some core ∧
    (stlrByte s core addr val).storeBuf core = [] := by
  refine ⟨?_, ?_, ?_⟩
  · unfold stlrByte drainStoreBuf cpuWrite
    simp only [beq_self_eq_true, ↓reduceIte, List.reverse_cons]
    rw [applyStoreWrites_append]
    exact applyStoreWrites_singleton _ _ _ _
  · unfold stlrByte drainStoreBuf cpuWrite
    simp only [beq_self_eq_true, ↓reduceIte, List.reverse_cons]
    rw [applyDirtyOwners_append]
    exact applyDirtyOwners_singleton _ _ _ _
  · simp [stlrByte, drainStoreBuf, cpuWrite]

private theorem drainLineStoreBuf_empty_filter_noop (s : LineState) (core : Nat)
    (addr : BitVec 64)
    (hsb : ∀ p ∈ s.storeBuf core, sameCacheLine p.1 addr = false) :
    drainLineStoreBuf s core addr = s := by
  have hmatch : (s.storeBuf core).filter (fun p => sameCacheLine p.1 addr) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp [hsb p hp]
  have hrem : (s.storeBuf core).filter (fun p => !sameCacheLine p.1 addr) = s.storeBuf core := by
    rw [List.filter_eq_self]
    intro p hp
    simp [hsb p hp]
  cases s with
  | mk dram pou dcache dirtyOwner icache storeBuf =>
    dsimp [drainLineStoreBuf]
    rw [hmatch, hrem]
    simp only [List.reverse_nil, applyStoreWrites, applyDirtyOwners]
    congr
    funext c
    split <;> simp_all

theorem icache_stale_without_maintenance (s : LineState) (core : Nat)
    (addr : BitVec 64) (oldInsn newInsn : BitVec 8)
    (hic : s.icache core addr = some oldInsn)
    (hne : oldInsn ≠ newInsn) :
    let s' := dcCvau (stlrByte s core addr newInsn) core addr
    cpuFetchIcache s' core addr = oldInsn ∧ cpuFetchIcache s' core addr ≠ newInsn := by
  have h1 : (stlrByte s core addr newInsn).icache core addr = some oldInsn := by
    simp [stlrByte, drainStoreBuf, cpuWrite, hic]
  have h2 : (dcCvau (stlrByte s core addr newInsn) core addr).icache core addr = some oldInsn := by
    simpa [dcCvau, drainLineStoreBuf] using h1
  exact ⟨by simp [cpuFetchIcache, h2], by simp [cpuFetchIcache, h2, hne]⟩

theorem icache_sync_makes_code_visible (s : LineState) (core : Nat)
    (addr : BitVec 64) (newInsn : BitVec 8) :
    let s' := icIvau (dcCvau (stlrByte s core addr newInsn) core addr) core addr
    cpuFetchIcache s' core addr = newInsn := by
  obtain ⟨hd, hown, hsb⟩ := stlrByte_sets_dcache_and_owner s core addr newInsn
  have hnoop : drainLineStoreBuf (stlrByte s core addr newInsn) core addr =
      stlrByte s core addr newInsn :=
    drainLineStoreBuf_empty_filter_noop _ _ _ (by simp [hsb])
  simp [cpuFetchIcache, icIvau, dcCvau, hnoop, sameCacheLine, cleanByteToPou, hown, hd]

theorem icache_sync_full_line_witness :
    let s0 : LineState := {
      LineState.empty with
      icache := fun c a =>
        if c == 0 && (a == 0x1000#64 || a == 0x1001#64 || a == 0x1002#64 || a == 0x1003#64)
        then some 0x11#8 else none
      dram := fun _ => 0x99#8
    }
    let s1 := icIvau s0 0 0x1000#64
    cpuFetchIcache s1 0 0x1000#64 = 0x99#8 ∧
    cpuFetchIcache s1 0 0x1001#64 = 0x99#8 ∧
    cpuFetchIcache s1 0 0x1002#64 = 0x99#8 ∧
    cpuFetchIcache s1 0 0x1003#64 = 0x99#8 := by
  decide

theorem dc_cvau_vs_dc_cvac_pou_poc_witness :
    let s0 := stlrByte LineState.empty 0 0x1000#64 0xab#8
    let sPou := dcCvau s0 0 0x1000#64
    let sPoc := dcCvac sPou 0 0x1000#64
    sPou.pou 0x1000#64 = some 0xab#8 ∧
    dmaReadDram sPou 0x1000#64 = 0#8 ∧
    dmaReadDram sPoc 0x1000#64 = 0xab#8 := by
  decide

theorem icache_wrong_order_leaves_stale_witness :
    let s0 : LineState := {
      LineState.empty with
      dram := fun _ => 0x11#8
      icache := fun c a => if c == 0 && a == 0x1000#64 then some 0x11#8 else none
    }
    let s1 := stlrByte s0 0 0x1000#64 0xbb#8
    let s2 := dcCvau (icacheRefill (icIvau s1 0 0x1000#64) 0 0x1000#64) 0 0x1000#64
    cpuFetchIcache s2 0 0x1000#64 = 0x11#8 := by
  decide

theorem dc_cvac_drains_storebuf_witness :
    let s1 := dcCvac (cpuWrite LineState.empty 0 0x1000#64 0x42#8) 0 0x1000#64
    dmaReadDram s1 0x1000#64 = 0x42#8 ∧ s1.storeBuf 0 = [] := by
  decide

theorem dc_cvac_other_core_dirty_line_witness :
    let s1 := stlrByte LineState.empty 1 0x1000#64 0x77#8
    let s2 := dcCvac s1 0 0x1000#64
    dmaReadDram s2 0x1000#64 = 0x77#8 := by
  decide

theorem dc_civac_enables_dma_rx_witness :
    let s0 : LineState := {
      LineState.empty with
      dram := fun a => if a == 0x2000#64 then 0x11#8 else 0#8
      dcache := fun c a => if c == 0 && a == 0x2000#64 then some (0x11#8, false) else none
    }
    let s1 := dmaWriteDram s0 0x2000#64 0x99#8
    let s2 := dcCivac s1 0 0x2000#64
    cpuRead s1 0 0x2000#64 = 0x11#8 ∧
    cpuRead s2 0 0x2000#64 = 0x99#8 := by
  decide

theorem noncoherent_dma_old_head_if_clean_before_store (s : LineState) (core : Nat)
    (headAddr : BitVec 64) (oldHead nextHead : BitVec 8)
    (hdram : s.dram headAddr = oldHead)
    (hdcache : s.dcache core headAddr = none ∨ s.dcache core headAddr = some (oldHead, false))
    (hown : s.dirtyOwner headAddr = none ∨ s.dirtyOwner headAddr = some core)
    (hsb : ∀ p ∈ s.storeBuf core, sameCacheLine p.1 headAddr = false)
    (hne : oldHead ≠ nextHead) :
    let s' := publishProdHeadBuggy s core headAddr nextHead
    dmaReadDram s' headAddr = oldHead ∧ dmaReadDram s' headAddr ≠ nextHead := by
  have hnoop : drainLineStoreBuf s core headAddr = s :=
    drainLineStoreBuf_empty_filter_noop s core headAddr hsb
  have hclean : (dcCvac s core headAddr).dram headAddr = oldHead := by
    rcases hdcache with hnone | hcln <;> rcases hown with hoNone | hoCore
    · simp [dcCvac, hnoop, sameCacheLine, cleanByteToDram, hoNone, hnone, hdram]
    · simp [dcCvac, hnoop, sameCacheLine, cleanByteToDram, hoCore, hnone, hdram]
    · simp [dcCvac, hnoop, sameCacheLine, cleanByteToDram, hoNone, hcln, hdram]
    · simp [dcCvac, hnoop, sameCacheLine, cleanByteToDram, hoCore, hcln, hdram]
  have hres : dmaReadDram (publishProdHeadBuggy s core headAddr nextHead) headAddr = oldHead := by
    simp [publishProdHeadBuggy, dmaReadDram, stlrByte, drainStoreBuf, cpuWrite, hclean]
  exact ⟨hres, by rw [hres]; exact hne⟩

theorem noncoherent_dma_dirty_old_head_witness :
    let s0 : LineState := {
      LineState.empty with
      dram := fun a => if a == 0x3000#64 then 0x05#8 else 0#8
      dcache := fun c a => if c == 0 && a == 0x3000#64 then some (0x07#8, true) else none
      dirtyOwner := fun a => if a == 0x3000#64 then some 0 else none
    }
    let s1 := publishProdHeadBuggy s0 0 0x3000#64 0x08#8
    dmaReadDram s1 0x3000#64 = 0x07#8 ∧ dmaReadDram s1 0x3000#64 ≠ 0x08#8 := by
  decide

theorem noncoherent_dma_new_head_if_clean_after_store (s : LineState) (core : Nat)
    (headAddr : BitVec 64) (nextHead : BitVec 8) :
    dmaReadDram (publishProdHeadFixed s core headAddr nextHead) headAddr = nextHead := by
  obtain ⟨hd, hown, hsb⟩ := stlrByte_sets_dcache_and_owner s core headAddr nextHead
  have hnoop : drainLineStoreBuf (stlrByte s core headAddr nextHead) core headAddr =
      stlrByte s core headAddr nextHead :=
    drainLineStoreBuf_empty_filter_noop _ _ _ (by simp [hsb])
  simp [publishProdHeadFixed, dmaReadDram, dcCvac, hnoop, sameCacheLine, cleanByteToDram, hown, hd]

theorem dmb_drains_store_buffer (s : LineState) (core : Nat)
    (addr : BitVec 64) (val : BitVec 8) :
    let s' := dmbDrain (cpuWrite s core addr val) core
    s'.storeBuf core = [] ∧ s'.dcache core addr = some (val, true) := by
  obtain ⟨hd, _, hsb⟩ := stlrByte_sets_dcache_and_owner s core addr val
  exact ⟨hsb, hd⟩

theorem decodeTlbiRange_granules_witness :
    let val4k : BitVec 64 := (7#64 <<< 48) ||| (1#64 <<< 46) ||| (0#64 <<< 44) ||| (0#64 <<< 39) ||| 2#64
    let val16k : BitVec 64 := (3#64 <<< 48) ||| (2#64 <<< 46) ||| (1#64 <<< 44) ||| (1#64 <<< 39) ||| 4#64
    let val64k : BitVec 64 := (5#64 <<< 48) ||| (3#64 <<< 46) ||| (0#64 <<< 44) ||| (2#64 <<< 39) ||| 1#64
    decodeTlbiRange val4k = (7#16, 0x2000#64, 8192) ∧
    decodeTlbiRange val16k = (3#16, 0x10000#64, 2097152) ∧
    decodeTlbiRange val64k = (5#16, 0x10000#64, 393216) := by
  decide

theorem tlbi_rvae1is_preserves_global (s : TlbState) (vmid asid : BitVec 16)
    (baseVa : BitVec 64) (rangeBytes : Nat) (e : TlbEntry)
    (hmem : e ∈ s.entries) (hglob : e.global = true) :
    e ∈ (tlbiOp s vmid (.rvae1is asid baseVa rangeBytes)).entries := by
  simp only [tlbiOp, List.mem_filter]
  exact ⟨hmem, by simp [tlbiMatches, hglob]⟩

theorem tlbi_rvae1is_preserves_out_of_range (s : TlbState) (vmid asid : BitVec 16)
    (baseVa : BitVec 64) (rangeBytes : Nat) (e : TlbEntry)
    (hmem : e ∈ s.entries)
    (hout : vaRangesOverlap baseVa rangeBytes e.vaBase e.sizeBytes = false) :
    e ∈ (tlbiOp s vmid (.rvae1is asid baseVa rangeBytes)).entries := by
  simp only [tlbiOp, List.mem_filter]
  exact ⟨hmem, by simp [tlbiMatches, hout]⟩

theorem tlbi_rvae1is_removes_matching (s : TlbState) (vmid asid : BitVec 16)
    (baseVa : BitVec 64) (rangeBytes : Nat) (e : TlbEntry)
    (hel : e.el = .el1) (hvmid : e.vmid = vmid) (hnglob : e.global = false)
    (hasid : e.asid = asid)
    (hov : vaRangesOverlap baseVa rangeBytes e.vaBase e.sizeBytes = true) :
    e ∉ (tlbiOp s vmid (.rvae1is asid baseVa rangeBytes)).entries := by
  simp only [tlbiOp, List.mem_filter, not_and]
  intro _
  simp [tlbiMatches, hel, hvmid, hnglob, hasid, hov]

theorem tlbi_rvaae1is_removes_global_in_range (s : TlbState) (vmid : BitVec 16)
    (baseVa : BitVec 64) (rangeBytes : Nat) (e : TlbEntry)
    (hel : e.el = .el1) (hvmid : e.vmid = vmid)
    (hov : vaRangesOverlap baseVa rangeBytes e.vaBase e.sizeBytes = true) :
    e ∉ (tlbiOp s vmid (.rvaae1is baseVa rangeBytes)).entries := by
  simp only [tlbiOp, List.mem_filter, not_and]
  intro _
  simp [tlbiMatches, hel, hvmid, hov]

theorem tlbi_rvale1is_preserves_global_and_non_last_level (s : TlbState)
    (vmid asid : BitVec 16) (baseVa : BitVec 64) (rangeBytes : Nat) (e : TlbEntry)
    (hmem : e ∈ s.entries) (hkeep : e.global = true ∨ e.isLastLevel = false) :
    e ∈ (tlbiOp s vmid (.rvale1is asid baseVa rangeBytes)).entries := by
  simp only [tlbiOp, List.mem_filter]
  refine ⟨hmem, ?_⟩
  rcases hkeep with hglob | hnl
  · simp [tlbiMatches, hglob]
  · simp [tlbiMatches, hnl]

theorem tlbi_alle2is_evicts_el2_only (s : TlbState) (vmid : BitVec 16) (e : TlbEntry) :
    (e.el = .el2 → e ∉ (tlbiOp s vmid .alle2is).entries) ∧
    (e ∈ s.entries → e.el ≠ .el2 → e ∈ (tlbiOp s vmid .alle2is).entries) := by
  refine ⟨?_, ?_⟩
  · intro hel
    simp only [tlbiOp, List.mem_filter, not_and]
    intro _
    simp [tlbiMatches, hel]
  · intro hmem hne
    simp only [tlbiOp, List.mem_filter]
    exact ⟨hmem, by simp [tlbiMatches, hne]⟩

theorem tlbi_vae2is_evicts_el2_overlapping (s : TlbState) (vmid : BitVec 16)
    (va : BitVec 64) (e : TlbEntry) :
    (e.el = .el2 → vaInEntry va e = true → e ∉ (tlbiOp s vmid (.vae2is va)).entries) ∧
    (e ∈ s.entries → e.el ≠ .el2 → e ∈ (tlbiOp s vmid (.vae2is va)).entries) := by
  refine ⟨?_, ?_⟩
  · intro hel hin
    simp only [tlbiOp, List.mem_filter, not_and]
    intro _
    simp [tlbiMatches, hel, hin]
  · intro hmem hne
    simp only [tlbiOp, List.mem_filter]
    exact ⟨hmem, by simp [tlbiMatches, hne]⟩

theorem tlbi_alle1is_evicts_all_vmids_el1 (s : TlbState) (vmid : BitVec 16) (e : TlbEntry) :
    (e.el = .el1 → e ∉ (tlbiOp s vmid .alle1is).entries) ∧
    (e ∈ s.entries → e.el ≠ .el1 → e ∈ (tlbiOp s vmid .alle1is).entries) := by
  refine ⟨?_, ?_⟩
  · intro hel
    simp only [tlbiOp, List.mem_filter, not_and]
    intro _
    simp [tlbiMatches, hel]
  · intro hmem hne
    simp only [tlbiOp, List.mem_filter]
    exact ⟨hmem, by simp [tlbiMatches, hne]⟩

theorem tlbi_vmalls12e1is_evicts_vmid_el1_incl_global (s : TlbState)
    (vmid : BitVec 16) (e : TlbEntry) :
    (e.el = .el1 → e.vmid = vmid → e ∉ (tlbiOp s vmid .vmalls12e1is).entries) ∧
    (e ∈ s.entries → (e.el ≠ .el1 ∨ e.vmid ≠ vmid) →
      e ∈ (tlbiOp s vmid .vmalls12e1is).entries) := by
  refine ⟨?_, ?_⟩
  · intro hel hvmid
    simp only [tlbiOp, List.mem_filter, not_and]
    intro _
    simp [tlbiMatches, hel, hvmid]
  · intro hmem hor
    simp only [tlbiOp, List.mem_filter]
    refine ⟨hmem, ?_⟩
    rcases hor with hne | hvmid
    · simp [tlbiMatches, hne]
    · simp [tlbiMatches, hvmid]

theorem tlbi_alle3is_and_vae3is_evict_el3_only (s : TlbState) (vmid : BitVec 16)
    (va : BitVec 64) (e : TlbEntry) :
    (e.el = .el3 → e ∉ (tlbiOp s vmid .alle3is).entries) ∧
    (e ∈ s.entries → e.el ≠ .el3 → e ∈ (tlbiOp s vmid .alle3is).entries) ∧
    (e.el = .el3 → vaInEntry va e = true → e ∉ (tlbiOp s vmid (.vae3is va)).entries) ∧
    (e ∈ s.entries → e.el ≠ .el3 → e ∈ (tlbiOp s vmid (.vae3is va)).entries) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hel
    simp only [tlbiOp, List.mem_filter, not_and]
    intro _
    simp [tlbiMatches, hel]
  · intro hmem hne
    simp only [tlbiOp, List.mem_filter]
    exact ⟨hmem, by simp [tlbiMatches, hne]⟩
  · intro hel hin
    simp only [tlbiOp, List.mem_filter, not_and]
    intro _
    simp [tlbiMatches, hel, hin]
  · intro hmem hne
    simp only [tlbiOp, List.mem_filter]
    exact ⟨hmem, by simp [tlbiMatches, hne]⟩

theorem tlbi_range_and_el2_el3_witness :
    let eEl1NonGlob := sampleTlbEntry 5#16 false 0x2000#64 0x80000#64
    let eEl1Glob := sampleTlbEntry 5#16 true 0x2000#64 0x81000#64
    let eEl1NonLast := { eEl1NonGlob with isLastLevel := false, paBase := 0x82000#64 }
    let eEl1Out := sampleTlbEntry 5#16 false 0x9000#64 0x83000#64
    let eEl1OtherVmid := { eEl1NonGlob with vmid := 9#16, paBase := 0x84000#64 }
    let eEl2A := { sampleTlbEntry 0#16 true 0x4000#64 0x85000#64 with el := .el2 }
    let eEl2B := { sampleTlbEntry 0#16 true 0x8000#64 0x86000#64 with el := .el2 }
    let eEl3A := { sampleTlbEntry 0#16 true 0x5000#64 0x87000#64 with el := .el3 }
    let eEl3B := { sampleTlbEntry 0#16 true 0xa000#64 0x88000#64 with el := .el3 }
    let tlb : TlbState :=
      { entries := [eEl1NonGlob, eEl1Glob, eEl1NonLast, eEl1Out, eEl1OtherVmid,
                    eEl2A, eEl2B, eEl3A, eEl3B]
        conflictFault := false }
    (tlbiOp tlb 0#16 (.rvae1is 5#16 0x2000#64 8192)).entries =
      [eEl1Glob, eEl1Out, eEl1OtherVmid, eEl2A, eEl2B, eEl3A, eEl3B] ∧
    (tlbiOp tlb 0#16 (.rvaae1is 0x2000#64 8192)).entries =
      [eEl1Out, eEl1OtherVmid, eEl2A, eEl2B, eEl3A, eEl3B] ∧
    (tlbiOp tlb 0#16 (.rvale1is 5#16 0x2000#64 8192)).entries =
      [eEl1Glob, eEl1NonLast, eEl1Out, eEl1OtherVmid, eEl2A, eEl2B, eEl3A, eEl3B] ∧
    (tlbiOp tlb 0#16 (.vae2is 0x4000#64)).entries =
      [eEl1NonGlob, eEl1Glob, eEl1NonLast, eEl1Out, eEl1OtherVmid, eEl2B, eEl3A, eEl3B] ∧
    (tlbiOp tlb 0#16 .alle2is).entries =
      [eEl1NonGlob, eEl1Glob, eEl1NonLast, eEl1Out, eEl1OtherVmid, eEl3A, eEl3B] ∧
    (tlbiOp tlb 0#16 .alle1is).entries =
      [eEl2A, eEl2B, eEl3A, eEl3B] ∧
    (tlbiOp tlb 0#16 .vmalls12e1is).entries =
      [eEl1OtherVmid, eEl2A, eEl2B, eEl3A, eEl3B] ∧
    (tlbiOp tlb 0#16 (.vae3is 0x5000#64)).entries =
      [eEl1NonGlob, eEl1Glob, eEl1NonLast, eEl1Out, eEl1OtherVmid, eEl2A, eEl2B, eEl3B] ∧
    (tlbiOp tlb 0#16 .alle3is).entries =
      [eEl1NonGlob, eEl1Glob, eEl1NonLast, eEl1Out, eEl1OtherVmid, eEl2A, eEl2B] := by
  decide

theorem decodeTlbiRange_kernel_va_sign_extends :
    let val4k : BitVec 64 := (1#64 <<< 46) ||| (0x0000001800000002#64)
    let val16k : BitVec 64 := (2#64 <<< 46) ||| (0x0000001e00000000#64)
    let val64k : BitVec 64 := (3#64 <<< 46) ||| (0x0000001f80000000#64)
    decodeTlbiRange val4k = (0#16, 0xffff800000002000#64, 8192) ∧
    decodeTlbiRange val16k = (0#16, 0xffff800000000000#64, 32768) ∧
    decodeTlbiRange val64k = (0#16, 0xffff800000000000#64, 131072) := by
  decide

theorem decodeTlbiRange_reserved_tg0_zero_range (val : BitVec 64)
    (htg : BitVec.extractLsb' 46 2 val = 0#2) :
    (decodeTlbiRange val).2.2 = 0 := by
  unfold decodeTlbiRange
  simp [htg]

theorem decodeTlbiRange_reserved_tg0_evicts_nothing (s : TlbState) (vmid asid : BitVec 16)
    (val : BitVec 64) (htg : BitVec.extractLsb' 46 2 val = 0#2) :
    let (_, baseVa, rangeBytes) := decodeTlbiRange val
    tlbiOp s vmid (.rvae1is asid baseVa rangeBytes) = s := by
  have hr : (decodeTlbiRange val).2.2 = 0 := decodeTlbiRange_reserved_tg0_zero_range val htg
  dsimp only
  cases s
  simp [tlbiOp, tlbiMatches, vaRangesOverlap, hr]

theorem tlbEntriesConflict_isolates_el (a b : TlbEntry) (hne : a.el ≠ b.el) :
    tlbEntriesConflict a b = false := by
  simp [tlbEntriesConflict, hne]

theorem legacy_tlbi_preserves_el2_el3 (s : TlbState) (vmid asid : BitVec 16)
    (va : BitVec 64) (e : TlbEntry) (hmem : e ∈ s.entries) (hne : e.el ≠ .el1) :
    e ∈ (tlbiOp s vmid .vmalle1is).entries ∧
    e ∈ (tlbiOp s vmid (.aside1is asid)).entries ∧
    e ∈ (tlbiOp s vmid (.vae1is asid va)).entries ∧
    e ∈ (tlbiOp s vmid (.vale1is asid va)).entries ∧
    e ∈ (tlbiOp s vmid (.vaae1is va)).entries ∧
    e ∈ (tlbiOp s vmid (.vaale1is va)).entries := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [tlbiOp, tlbiMatches, hmem, hne]

theorem tlbi_vaale1is_and_rvaale1is_preserve_non_last_level (s : TlbState) (vmid : BitVec 16)
    (va baseVa : BitVec 64) (rangeBytes : Nat) (e : TlbEntry) :
    (e ∈ s.entries → e.isLastLevel = false → e ∈ (tlbiOp s vmid (.vaale1is va)).entries) ∧
    (e ∈ s.entries → e.isLastLevel = false → e ∈ (tlbiOp s vmid (.rvaale1is baseVa rangeBytes)).entries) ∧
    (e.el = .el1 → e.vmid = vmid → e.isLastLevel = true → vaInEntry va e = true →
      e ∉ (tlbiOp s vmid (.vaale1is va)).entries) ∧
    (e.el = .el1 → e.vmid = vmid → e.isLastLevel = true →
      vaRangesOverlap baseVa rangeBytes e.vaBase e.sizeBytes = true →
      e ∉ (tlbiOp s vmid (.rvaale1is baseVa rangeBytes)).entries) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmem hnl; simp [tlbiOp, tlbiMatches, hmem, hnl]
  · intro hmem hnl; simp [tlbiOp, tlbiMatches, hmem, hnl]
  · intro hel hvm hll hin; simp [tlbiOp, tlbiMatches, hel, hvm, hll, hin]
  · intro hel hvm hll hov; simp [tlbiOp, tlbiMatches, hel, hvm, hll, hov]

theorem tlbi_vale2is_and_vale3is_isolate_el_and_level (s : TlbState) (vmid : BitVec 16)
    (va : BitVec 64) (e : TlbEntry) :
    (e ∈ s.entries → (e.el ≠ .el2 ∨ e.isLastLevel = false) → e ∈ (tlbiOp s vmid (.vale2is va)).entries) ∧
    (e.el = .el2 → e.isLastLevel = true → vaInEntry va e = true → e ∉ (tlbiOp s vmid (.vale2is va)).entries) ∧
    (e ∈ s.entries → (e.el ≠ .el3 ∨ e.isLastLevel = false) → e ∈ (tlbiOp s vmid (.vale3is va)).entries) ∧
    (e.el = .el3 → e.isLastLevel = true → vaInEntry va e = true → e ∉ (tlbiOp s vmid (.vale3is va)).entries) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmem hor
    rcases hor with hne | hnl
    · simp [tlbiOp, tlbiMatches, hmem, hne]
    · simp [tlbiOp, tlbiMatches, hmem, hnl]
  · intro hel hll hin; simp [tlbiOp, tlbiMatches, hel, hll, hin]
  · intro hmem hor
    rcases hor with hne | hnl
    · simp [tlbiOp, tlbiMatches, hmem, hne]
    · simp [tlbiOp, tlbiMatches, hmem, hnl]
  · intro hel hll hin; simp [tlbiOp, tlbiMatches, hel, hll, hin]

end Arm64
