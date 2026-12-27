import Arm64.Base

namespace Arm64

def cpacrFpen (s : ArchState) : BitVec 2 :=
  BitVec.extractLsb' 20 2 (readSysReg s SysRegId.CPACR_EL1)

def cpacrZen (s : ArchState) : BitVec 2 :=
  BitVec.extractLsb' 16 2 (readSysReg s SysRegId.CPACR_EL1)

def fpSimdTrap? (s : ArchState) : Option Fault :=
  let fpen := cpacrFpen s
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

def sveTrap? (s : ArchState) : Option Fault :=
  match fpSimdTrap? s with
  | some f => some f
  | none =>
    let zen := cpacrZen s
    let zenTrap :=
      match s.pstate.el with
      | .el0 => zen != 3#2
      | .el1 => zen == 0#2 || zen == 2#2
      | .el2 => false
      | .el3 => false
    if zenTrap then
      some (mkFault .ecSve 0#25 0#64 s.pc)
    else
      none

def fpcrDn (s : ArchState) : Bool :=
  s.fpcr.getLsbD 25

def fpcrRMode (s : ArchState) : BitVec 2 :=
  BitVec.extractLsb' 22 2 s.fpcr

structure FpExceptions where
  ioc : Bool := false
  dzc : Bool := false
  ofc : Bool := false
  ufc : Bool := false
  ixc : Bool := false
  idc : Bool := false
  deriving DecidableEq, Repr

namespace FpExceptions

def none : FpExceptions := {}

def or (a b : FpExceptions) : FpExceptions :=
  { ioc := a.ioc || b.ioc
    dzc := a.dzc || b.dzc
    ofc := a.ofc || b.ofc
    ufc := a.ufc || b.ufc
    ixc := a.ixc || b.ixc
    idc := a.idc || b.idc }

def toFpsrMask (e : FpExceptions) : BitVec 32 :=
  (if e.ioc then 0x01#32 else 0#32) |||
  (if e.dzc then 0x02#32 else 0#32) |||
  (if e.ofc then 0x04#32 else 0#32) |||
  (if e.ufc then 0x08#32 else 0#32) |||
  (if e.ixc then 0x10#32 else 0#32) |||
  (if e.idc then 0x80#32 else 0#32)

end FpExceptions

def mergeFpsr (fpsr : BitVec 32) (e : FpExceptions) : BitVec 32 :=
  fpsr ||| e.toFpsrMask

inductive FpPrec where
  | f16
  | f32
  | f64
  deriving DecidableEq, Repr

namespace FpPrec

def widthBits : FpPrec → Nat
  | .f16 => 16
  | .f32 => 32
  | .f64 => 64

def expBits : FpPrec → Nat
  | .f16 => 5
  | .f32 => 8
  | .f64 => 11

def fracBits : FpPrec → Nat
  | .f16 => 10
  | .f32 => 23
  | .f64 => 52

def bias : FpPrec → Int
  | .f16 => 15
  | .f32 => 127
  | .f64 => 1023

def maxExpField : FpPrec → Nat
  | .f16 => 0x1f
  | .f32 => 0xff
  | .f64 => 0x7ff

def minNormalExp : FpPrec → Int
  | .f16 => -14
  | .f32 => -126
  | .f64 => -1022

def maxNormalExp : FpPrec → Int
  | .f16 => 15
  | .f32 => 127
  | .f64 => 1023

def widthMask : FpPrec → BitVec 64
  | .f16 => 0xffff#64
  | .f32 => 0xffffffff#64
  | .f64 => 0xffffffffffffffff#64

def signBitMask : FpPrec → BitVec 64
  | .f16 => 0x8000#64
  | .f32 => 0x80000000#64
  | .f64 => 0x8000000000000000#64

def expFieldMaskNat : FpPrec → Nat
  | .f16 => 0x1f
  | .f32 => 0xff
  | .f64 => 0x7ff

def fracMaskNat : FpPrec → Nat
  | .f16 => 0x3ff
  | .f32 => 0x7fffff
  | .f64 => 0xfffffffffffff

def qnanBitNat : FpPrec → Nat
  | .f16 => 0x200
  | .f32 => 0x400000
  | .f64 => 0x8000000000000

def defaultNan : FpPrec → BitVec 64
  | .f16 => 0x7e00#64
  | .f32 => 0x7fc00000#64
  | .f64 => 0x7ff8000000000000#64

def posInf : FpPrec → BitVec 64
  | .f16 => 0x7c00#64
  | .f32 => 0x7f800000#64
  | .f64 => 0x7ff0000000000000#64

def negInf : FpPrec → BitVec 64
  | .f16 => 0xfc00#64
  | .f32 => 0xff800000#64
  | .f64 => 0xfff0000000000000#64

def posZero (_ : FpPrec) : BitVec 64 := 0#64

def negZero (p : FpPrec) : BitVec 64 := p.signBitMask

def inf (p : FpPrec) (sign : Bool) : BitVec 64 :=
  if sign then p.negInf else p.posInf

def zero (p : FpPrec) (sign : Bool) : BitVec 64 :=
  if sign then p.negZero else p.posZero

def maxFinite (p : FpPrec) (sign : Bool) : BitVec 64 :=
  (if sign then p.signBitMask else 0#64) |||
    BitVec.ofNat 64 (((p.maxExpField - 1) <<< p.fracBits) ||| p.fracMaskNat)

def ftypeBits : FpPrec → BitVec 2
  | .f32 => 0#2
  | .f64 => 1#2
  | .f16 => 3#2

def fromFtypeBits (b : BitVec 2) : Option FpPrec :=
  match b.toNat with
  | 0 => some .f32
  | 1 => some .f64
  | 3 => some .f16
  | _ => none

end FpPrec

def fpcrFz (s : ArchState) (p : FpPrec) : Bool :=
  match p with
  | .f16 => s.fpcr.getLsbD 19
  | _ => s.fpcr.getLsbD 24

inductive FpClass where
  | posZero
  | negZero
  | posInf
  | negInf
  | qnan
  | snan
  | normal
  | subnormal
  deriving DecidableEq, Repr

def fpSign (p : FpPrec) (bits : BitVec 64) : Bool :=
  (bits &&& p.signBitMask) != 0#64

def fpExpNat (p : FpPrec) (bits : BitVec 64) : Nat :=
  (bits.toNat >>> p.fracBits) &&& p.expFieldMaskNat

def fpFracNat (p : FpPrec) (bits : BitVec 64) : Nat :=
  bits.toNat &&& p.fracMaskNat

def fpMask (p : FpPrec) (bits : BitVec 64) : BitVec 64 :=
  bits &&& p.widthMask

def fpClassify (p : FpPrec) (bits : BitVec 64) : FpClass :=
  let s := fpSign p bits
  let e := fpExpNat p bits
  let f := fpFracNat p bits
  if e == 0 then
    if f == 0 then
      if s then .negZero else .posZero
    else
      .subnormal
  else if e == p.maxExpField then
    if f == 0 then
      if s then .negInf else .posInf
    else if (f &&& p.qnanBitNat) != 0 then
      .qnan
    else
      .snan
  else
    .normal

def fpIsNan (p : FpPrec) (bits : BitVec 64) : Bool :=
  match fpClassify p bits with
  | .qnan | .snan => true
  | _ => false

def fpIsSnan (p : FpPrec) (bits : BitVec 64) : Bool :=
  match fpClassify p bits with
  | .snan => true
  | _ => false

def fpIsZero (p : FpPrec) (bits : BitVec 64) : Bool :=
  match fpClassify p bits with
  | .posZero | .negZero => true
  | _ => false

def fpIsInf (p : FpPrec) (bits : BitVec 64) : Bool :=
  match fpClassify p bits with
  | .posInf | .negInf => true
  | _ => false

def fpAbs (p : FpPrec) (bits : BitVec 64) : BitVec 64 :=
  (bits &&& p.widthMask) &&& (~~~p.signBitMask)

def fpNeg (p : FpPrec) (bits : BitVec 64) : BitVec 64 :=
  (bits &&& p.widthMask) ^^^ p.signBitMask

def fpQuietNan (p : FpPrec) (dn : Bool) (bits : BitVec 64) : BitVec 64 :=
  if dn then p.defaultNan
  else (bits &&& p.widthMask) ||| BitVec.ofNat 64 p.qnanBitNat

def fpPropagateNan2 (p : FpPrec) (dn : Bool) (a b : BitVec 64) : BitVec 64 × FpExceptions :=
  let ca := fpClassify p a
  let cb := fpClassify p b
  let ex : FpExceptions := { ioc := (ca == .snan) || (cb == .snan) }
  if dn then
    (p.defaultNan, ex)
  else if ca == .snan then
    (fpQuietNan p false a, ex)
  else if cb == .snan then
    (fpQuietNan p false b, ex)
  else if ca == .qnan then
    (fpMask p a, ex)
  else
    (fpMask p b, ex)

def fpPropagateNan3 (p : FpPrec) (dn : Bool) (ra rn rm : BitVec 64) : BitVec 64 × FpExceptions :=
  let ca := fpClassify p ra
  let cn := fpClassify p rn
  let cm := fpClassify p rm
  let ex : FpExceptions := { ioc := (ca == .snan) || (cn == .snan) || (cm == .snan) }
  if dn then
    (p.defaultNan, ex)
  else if ca == .snan then
    (fpQuietNan p false ra, ex)
  else if cn == .snan then
    (fpQuietNan p false rn, ex)
  else if cm == .snan then
    (fpQuietNan p false rm, ex)
  else if ca == .qnan then
    (fpMask p ra, ex)
  else if cn == .qnan then
    (fpMask p rn, ex)
  else
    (fpMask p rm, ex)

def fpUnpackFinite (p : FpPrec) (bits : BitVec 64) : Bool × Int × Nat :=
  let s := fpSign p bits
  let e := fpExpNat p bits
  let f := fpFracNat p bits
  if e == 0 then
    (s, p.minNormalExp - (p.fracBits : Int), f)
  else
    let hidden := 1 <<< p.fracBits
    (s, (e : Int) - p.bias - (p.fracBits : Int), hidden ||| f)

def natBitLenAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if n.testBit k then k + 1 else natBitLenAux n k

def natBitLen (n : Nat) : Nat :=
  if n == 0 then 0 else n.log2 + 1

def shiftRightSticky (val : Nat) (shift : Nat) : Nat × Bool :=
  if shift == 0 then (val, false)
  else if shift > natBitLen val then (0, val != 0)
  else
    let mask := (1 <<< shift) - 1
    (val >>> shift, (val &&& mask) != 0)

def fpFlushInput (p : FpPrec) (fz : Bool) (bits : BitVec 64) : BitVec 64 × FpExceptions :=
  if fz && fpClassify p bits == .subnormal then
    (p.zero (fpSign p bits), { idc := p != .f16 })
  else
    (bits, {})

def fpPackFinite (p : FpPrec) (sign : Bool) (expLsb : Int) (sig : Nat) (stickyIn : Bool)
    (rmode : BitVec 2 := 0#2) (fz : Bool := false) : BitVec 64 × FpExceptions :=
  if sig == 0 && !stickyIn then
    (p.zero sign, {})
  else if sig == 0 then
    if fz then
      (p.zero sign, { ufc := true })
    else if (rmode == 1#2 && !sign) || (rmode == 2#2 && sign) then
      ((if sign then p.signBitMask else 0#64) ||| 1#64, { ufc := true, ixc := true })
    else
      (p.zero sign, { ufc := true, ixc := true })
  else
    let bl := natBitLen sig
    let targetLen := p.fracBits + 1
    let minExpLsb := p.minNormalExp - (p.fracBits : Int)
    let rawTopExp := expLsb + (bl : Int) - 1
    let tinyBefore := rawTopExp < p.minNormalExp
    if fz && tinyBefore then
      (p.zero sign, { ufc := true })
    else
      let shiftRightTotal : Int :=
        if tinyBefore then
          minExpLsb - expLsb
        else
          (bl : Int) - (targetLen : Int)
      let (sigScaled, guard, roundBit, sticky, finalExpLsb) : Nat × Bool × Bool × Bool × Int :=
        if shiftRightTotal <= 0 then
          let sl := (-shiftRightTotal).toNat
          (sig <<< sl, false, false, stickyIn, expLsb - (sl : Int))
        else
          let sr := shiftRightTotal.toNat
          if sr > bl then
            (0, false, false, true, expLsb + (sr : Int))
          else if sr == 1 then
            (sig >>> 1, (sig &&& 1) != 0, false, stickyIn, expLsb + 1)
          else
            let mainSig := sig >>> sr
            let g := ((sig >>> (sr - 1)) &&& 1) != 0
            let restMask := (1 <<< (sr - 1)) - 1
            let st := ((sig &&& restMask) != 0) || stickyIn
            (mainSig, g, false, st, expLsb + (sr : Int))
      let inexact := guard || roundBit || sticky
      let roundUp :=
        match rmode.toNat with
        | 0 => guard && (roundBit || sticky || ((sigScaled &&& 1) != 0))
        | 1 => !sign && inexact
        | 2 => sign && inexact
        | _ => false
      let rounded := if roundUp then sigScaled + 1 else sigScaled
      let hidden := 1 <<< p.fracBits
      let (normSig, normExpLsb) :=
        if rounded >= (hidden <<< 1) then
          (rounded >>> 1, finalExpLsb + 1)
        else
          (rounded, finalExpLsb)
      let topExp := normExpLsb + (p.fracBits : Int)
      if topExp > p.maxNormalExp then
        let resOverflow :=
          match rmode.toNat with
          | 0 => p.inf sign
          | 1 => if !sign then p.posInf else p.maxFinite true
          | 2 => if sign then p.negInf else p.maxFinite false
          | _ => p.maxFinite sign
        (resOverflow, { ofc := true, ixc := true })
      else if normSig < hidden then
        let signBits := if sign then p.signBitMask else 0#64
        let res := signBits ||| BitVec.ofNat 64 (normSig &&& p.fracMaskNat)
        (res, { ufc := tinyBefore && inexact, ixc := inexact })
      else
        let expField := (topExp + p.bias).toNat &&& p.expFieldMaskNat
        let fracField := normSig &&& p.fracMaskNat
        let signBits := if sign then p.signBitMask else 0#64
        let res := signBits ||| BitVec.ofNat 64 ((expField <<< p.fracBits) ||| fracField)
        (res, { ufc := tinyBefore && inexact, ixc := inexact })

def fpAdd (p : FpPrec) (dn : Bool) (a b : BitVec 64)
    (rmode : BitVec 2 := 0#2) (fz : Bool := false) : BitVec 64 × FpExceptions :=
  let (a, exA) := fpFlushInput p fz a
  let (b, exB) := fpFlushInput p fz b
  let exIn := FpExceptions.or exA exB
  let ca := fpClassify p a
  let cb := fpClassify p b
  let (res, ex) :=
    if ca == .qnan || ca == .snan || cb == .qnan || cb == .snan then
      fpPropagateNan2 p dn a b
    else
      let sa := fpSign p a
      let sb := fpSign p b
      match ca, cb with
      | .posInf, .negInf | .negInf, .posInf => (p.defaultNan, { ioc := true })
      | .posInf, _ | _, .posInf => (p.posInf, {})
      | .negInf, _ | _, .negInf => (p.negInf, {})
      | .posZero, .posZero => (p.posZero, {})
      | .negZero, .negZero => (p.negZero, {})
      | .posZero, .negZero | .negZero, .posZero =>
        (if rmode == 2#2 then p.negZero else p.posZero, {})
      | .posZero, _ | .negZero, _ => (fpMask p b, {})
      | _, .posZero | _, .negZero => (fpMask p a, {})
      | _, _ =>
        let (_, ea, ma) := fpUnpackFinite p a
        let (_, eb, mb) := fpUnpackFinite p b
        let (ea', ma', eb', mb', stA, stB) :=
          if ea >= eb then
            let diff := (ea - eb).toNat
            if diff > 128 then
              (ea - 128, ma <<< 128, ea - 128, 0, false, mb != 0)
            else
              (eb, ma <<< diff, eb, mb, false, false)
          else
            let diff := (eb - ea).toNat
            if diff > 128 then
              (eb - 128, 0, eb - 128, mb <<< 128, ma != 0, false)
            else
              (ea, ma, ea, mb <<< diff, false, false)
        let _ := eb'
        let sigA := (ma' <<< 3) ||| (if stA then 1 else 0)
        let sigB := (mb' <<< 3) ||| (if stB then 1 else 0)
        let baseExp := ea' - 3
        if sa == sb then
          fpPackFinite p sa baseExp (sigA + sigB) false rmode fz
        else if sigA == sigB then
          (if rmode == 2#2 then p.negZero else p.posZero, {})
        else if sigA > sigB then
          fpPackFinite p sa baseExp (sigA - sigB) false rmode fz
        else
          fpPackFinite p sb baseExp (sigB - sigA) false rmode fz
  (res, FpExceptions.or exIn ex)

def fpSub (p : FpPrec) (dn : Bool) (a b : BitVec 64)
    (rmode : BitVec 2 := 0#2) (fz : Bool := false) : BitVec 64 × FpExceptions :=
  let (a, exA) := fpFlushInput p fz a
  let (b, exB) := fpFlushInput p fz b
  let exIn := FpExceptions.or exA exB
  let ca := fpClassify p a
  let cb := fpClassify p b
  if ca == .qnan || ca == .snan || cb == .qnan || cb == .snan then
    let (res, ex) := fpPropagateNan2 p dn a b
    (res, FpExceptions.or exIn ex)
  else
    let (res, ex) := fpAdd p dn a (fpNeg p b) rmode fz
    (res, FpExceptions.or exIn ex)

def fpMul (p : FpPrec) (dn : Bool) (a b : BitVec 64)
    (rmode : BitVec 2 := 0#2) (fz : Bool := false) : BitVec 64 × FpExceptions :=
  let (a, exA) := fpFlushInput p fz a
  let (b, exB) := fpFlushInput p fz b
  let exIn := FpExceptions.or exA exB
  let ca := fpClassify p a
  let cb := fpClassify p b
  let (res, ex) :=
    if ca == .qnan || ca == .snan || cb == .qnan || cb == .snan then
      fpPropagateNan2 p dn a b
    else
      let sign := fpSign p a != fpSign p b
      let aInf := fpIsInf p a
      let bInf := fpIsInf p b
      let aZero := fpIsZero p a
      let bZero := fpIsZero p b
      if (aInf && bZero) || (aZero && bInf) then
        (p.defaultNan, { ioc := true })
      else if aInf || bInf then
        (p.inf sign, {})
      else if aZero || bZero then
        (p.zero sign, {})
      else
        let (_, ea, ma) := fpUnpackFinite p a
        let (_, eb, mb) := fpUnpackFinite p b
        fpPackFinite p sign (ea + eb) (ma * mb) false rmode fz
  (res, FpExceptions.or exIn ex)

def fpDiv (p : FpPrec) (dn : Bool) (a b : BitVec 64)
    (rmode : BitVec 2 := 0#2) (fz : Bool := false) : BitVec 64 × FpExceptions :=
  let (a, exA) := fpFlushInput p fz a
  let (b, exB) := fpFlushInput p fz b
  let exIn := FpExceptions.or exA exB
  let ca := fpClassify p a
  let cb := fpClassify p b
  let (res, ex) :=
    if ca == .qnan || ca == .snan || cb == .qnan || cb == .snan then
      fpPropagateNan2 p dn a b
    else
      let sign := fpSign p a != fpSign p b
      let aInf := fpIsInf p a
      let bInf := fpIsInf p b
      let aZero := fpIsZero p a
      let bZero := fpIsZero p b
      if (aZero && bZero) || (aInf && bInf) then
        (p.defaultNan, { ioc := true })
      else if aInf then
        (p.inf sign, {})
      else if bZero then
        (p.inf sign, { dzc := true })
      else if bInf || aZero then
        (p.zero sign, {})
      else
        let (_, ea, ma) := fpUnpackFinite p a
        let (_, eb, mb) := fpUnpackFinite p b
        let leadDiff := if natBitLen mb > natBitLen ma then natBitLen mb - natBitLen ma else 0
        let extra := p.fracBits + 4 + leadDiff
        let num := ma <<< extra
        let q := num / mb
        let rem := num % mb
        fpPackFinite p sign (ea - eb - (extra : Int)) q (rem != 0) rmode fz
  (res, FpExceptions.or exIn ex)

def fpMadd (p : FpPrec) (dn : Bool) (ra rn rm : BitVec 64)
    (rmode : BitVec 2 := 0#2) (fz : Bool := false) : BitVec 64 × FpExceptions :=
  let (ra, exA) := fpFlushInput p fz ra
  let (rn, exN) := fpFlushInput p fz rn
  let (rm, exM) := fpFlushInput p fz rm
  let exIn := FpExceptions.or exA (FpExceptions.or exN exM)
  let ca := fpClassify p ra
  let cn := fpClassify p rn
  let cm := fpClassify p rm
  let nInf := fpIsInf p rn
  let mInf := fpIsInf p rm
  let nZero := fpIsZero p rn
  let mZero := fpIsZero p rm
  let infTimesZero := (nInf && mZero) || (nZero && mInf)
  let (res, ex) :=
    if ca == .snan || cn == .snan || cm == .snan then
      fpPropagateNan3 p dn ra rn rm
    else if infTimesZero then
      (p.defaultNan, { ioc := true })
    else if ca == .qnan || cn == .qnan || cm == .qnan then
      fpPropagateNan3 p dn ra rn rm
    else
      let prodSign := fpSign p rn != fpSign p rm
      let raSign := fpSign p ra
      let aInf := fpIsInf p ra
      let aZero := fpIsZero p ra
      if nInf || mInf then
        if aInf && (raSign != prodSign) then
          (p.defaultNan, { ioc := true })
        else
          (p.inf prodSign, {})
      else if aInf then
        (p.inf raSign, {})
      else if nZero || mZero then
        if aZero then
          if raSign == prodSign then (p.zero raSign, {})
          else (if rmode == 2#2 then p.negZero else p.posZero, {})
        else
          (fpMask p ra, {})
      else if aZero then
        let (_, en, mn) := fpUnpackFinite p rn
        let (_, em, mm) := fpUnpackFinite p rm
        fpPackFinite p prodSign (en + em) (mn * mm) false rmode fz
      else
        let (_, ea, ma) := fpUnpackFinite p ra
        let (_, en, mn) := fpUnpackFinite p rn
        let (_, em, mm) := fpUnpackFinite p rm
        let ep := en + em
        let mp := mn * mm
        let (baseExp, sigA, sigP) :=
          if ea >= ep then
            let diff := (ea - ep).toNat
            if diff > 192 then
              (ea - 192 - 3, ma <<< 195, if mp != 0 then 1 else 0)
            else
              (ep - 3, ma <<< (diff + 3), mp <<< 3)
          else
            let diff := (ep - ea).toNat
            if diff > 192 then
              (ep - 192 - 3, if ma != 0 then 1 else 0, mp <<< 195)
            else
              (ea - 3, ma <<< 3, mp <<< (diff + 3))
        if raSign == prodSign then
          fpPackFinite p raSign baseExp (sigA + sigP) false rmode fz
        else if sigA == sigP then
          (if rmode == 2#2 then p.negZero else p.posZero, {})
        else if sigA > sigP then
          fpPackFinite p raSign baseExp (sigA - sigP) false rmode fz
        else
          fpPackFinite p prodSign baseExp (sigP - sigA) false rmode fz
  (res, FpExceptions.or exIn ex)

def fpCompareFiniteMag (p : FpPrec) (a b : BitVec 64) : Ordering :=
  let ea := fpExpNat p a
  let eb := fpExpNat p b
  if ea < eb then .lt
  else if ea > eb then .gt
  else
    let fa := fpFracNat p a
    let fb := fpFracNat p b
    if fa < fb then .lt
    else if fa > fb then .gt
    else .eq

def fpCompare (p : FpPrec) (signal : Bool) (a b : BitVec 64)
    (fz : Bool := false) : Nzcv × FpExceptions :=
  let (a, exA) := fpFlushInput p fz a
  let (b, exB) := fpFlushInput p fz b
  let exIn := FpExceptions.or exA exB
  let ca := fpClassify p a
  let cb := fpClassify p b
  let (flags, ex) :=
    if ca == .qnan || ca == .snan || cb == .qnan || cb == .snan then
      let ioc := signal || ca == .snan || cb == .snan
      ({ n := false, z := false, c := true, v := true }, { ioc := ioc })
    else if fpIsZero p a && fpIsZero p b then
      ({ n := false, z := true, c := true, v := false }, {})
    else
      let ord : Ordering :=
        match ca, cb with
        | .negInf, .negInf => .eq
        | .negInf, _ => .lt
        | _, .negInf => .gt
        | .posInf, .posInf => .eq
        | .posInf, _ => .gt
        | _, .posInf => .lt
        | _, _ =>
          let sa := fpSign p a
          let sb := fpSign p b
          if sa && !sb then .lt
          else if !sa && sb then .gt
          else
            let mag := fpCompareFiniteMag p a b
            if !sa then mag
            else
              match mag with
              | .lt => .gt
              | .gt => .lt
              | .eq => .eq
      match ord with
      | .lt => ({ n := true, z := false, c := false, v := false }, {})
      | .eq => ({ n := false, z := true, c := true, v := false }, {})
      | .gt => ({ n := false, z := false, c := true, v := false }, {})
  (flags, FpExceptions.or exIn ex)

def fpFromUnsigned (p : FpPrec) (val : Nat) (rmode : BitVec 2 := 0#2)
    (fz : Bool := false) : BitVec 64 × FpExceptions :=
  if val == 0 then (p.posZero, {})
  else fpPackFinite p false 0 val false rmode fz

def fpFromSigned (p : FpPrec) (val : Int) (rmode : BitVec 2 := 0#2)
    (fz : Bool := false) : BitVec 64 × FpExceptions :=
  if val == 0 then (p.posZero, {})
  else if val > 0 then fpPackFinite p false 0 val.toNat false rmode fz
  else fpPackFinite p true 0 (-val).toNat false rmode fz

def fpToIntTrunc (p : FpPrec) (bits : BitVec 64) (intBits : Nat) (signed : Bool)
    (fz : Bool := false) : BitVec 64 × FpExceptions :=
  let (bits, exIn) := fpFlushInput p fz bits
  let mask := if intBits == 32 then 0xffffffff#64 else 0xffffffffffffffff#64
  let maxVal : Int :=
    if signed then
      if intBits == 32 then (0x7fffffff : Int) else (0x7fffffffffffffff : Int)
    else
      if intBits == 32 then (0xffffffff : Int) else (0xffffffffffffffff : Int)
  let minVal : Int :=
    if signed then
      if intBits == 32 then -(0x80000000 : Int) else -(0x8000000000000000 : Int)
    else
      0
  let c := fpClassify p bits
  let (res, ex) :=
    match c with
    | .qnan | .snan => (0#64, { ioc := true })
    | .posZero | .negZero => (0#64, {})
    | .posInf => (BitVec.ofInt 64 maxVal &&& mask, { ioc := true })
    | .negInf => (BitVec.ofInt 64 minVal &&& mask, { ioc := true })
    | .normal | .subnormal =>
      let (sign, expLsb, sig) := fpUnpackFinite p bits
      let (mag, fracNonZero) : Nat × Bool :=
        if expLsb >= 0 then
          let sl := expLsb.toNat
          if sl > 70 then (1 <<< 70, false)
          else (sig <<< sl, false)
        else
          let sr := (-expLsb).toNat
          shiftRightSticky sig sr
      let valInt : Int := if sign then -(mag : Int) else (mag : Int)
      if valInt > maxVal then
        (BitVec.ofInt 64 maxVal &&& mask, { ioc := true })
      else if valInt < minVal then
        (BitVec.ofInt 64 minVal &&& mask, { ioc := true })
      else
        (BitVec.ofInt 64 valInt &&& mask, { ixc := fracNonZero })
  (res, FpExceptions.or exIn ex)

def fpExpandImm (p : FpPrec) (imm8 : BitVec 8) : BitVec 64 :=
  let sign := if imm8.getLsbD 7 then 1 else 0
  let low := (imm8.toNat >>> 4) &&& 3
  let run := if imm8.getLsbD 6 then (1 <<< (p.expBits - 3)) - 1 else 0
  let top := if imm8.getLsbD 6 then 0 else 1
  let exp := (top <<< (p.expBits - 1)) ||| (run <<< 2) ||| low
  let frac := (imm8.toNat &&& 15) <<< (p.fracBits - 4)
  BitVec.ofNat 64 ((sign <<< (p.widthBits - 1)) ||| (exp <<< p.fracBits) ||| frac)

def fpNmul (p : FpPrec) (dn : Bool) (a b : BitVec 64)
    (rmode : BitVec 2 := 0#2) (fz : Bool := false) : BitVec 64 × FpExceptions :=
  let (res, ex) := fpMul p dn a b rmode fz
  (fpNeg p res, ex)

def readFpScalar (s : ArchState) (p : FpPrec) (idx : VecIdx) : BitVec 64 :=
  BitVec.extractLsb' 0 64 (readVreg s idx) &&& p.widthMask

def writeFpScalar (s : ArchState) (p : FpPrec) (idx : VecIdx) (val : BitVec 64) : ArchState :=
  writeVreg s idx (BitVec.zeroExtend 128 (val &&& p.widthMask))

inductive VecShape where
  | b8
  | b16
  | h4
  | h8
  | s2
  | s4
  | d2
  deriving DecidableEq, Repr

namespace VecShape

def isQ : VecShape → Bool
  | .b8 | .h4 | .s2 => false
  | .b16 | .h8 | .s4 | .d2 => true

def elemBits : VecShape → Nat
  | .b8 | .b16 => 8
  | .h4 | .h8 => 16
  | .s2 | .s4 => 32
  | .d2 => 64

def elemBytes (sh : VecShape) : Nat := sh.elemBits / 8

def laneCount : VecShape → Nat
  | .b8 => 8
  | .b16 => 16
  | .h4 => 4
  | .h8 => 8
  | .s2 => 2
  | .s4 => 4
  | .d2 => 2

def sizeCode : VecShape → BitVec 2
  | .b8 | .b16 => 0#2
  | .h4 | .h8 => 1#2
  | .s2 | .s4 => 2#2
  | .d2 => 3#2

def fromQSize (q : Bool) (sz : BitVec 2) : Option VecShape :=
  match q, sz.toNat with
  | false, 0 => some .b8
  | true, 0 => some .b16
  | false, 1 => some .h4
  | true, 1 => some .h8
  | false, 2 => some .s2
  | true, 2 => some .s4
  | true, 3 => some .d2
  | _, _ => none

def elemMask64 (sh : VecShape) : BitVec 64 :=
  match sh.elemBits with
  | 8 => 0xff#64
  | 16 => 0xffff#64
  | 32 => 0xffffffff#64
  | _ => 0xffffffffffffffff#64

def elemMask128 (sh : VecShape) : BitVec 128 :=
  BitVec.zeroExtend 128 sh.elemMask64

def maxUnsigned (sh : VecShape) : Nat :=
  match sh.elemBits with
  | 8 => 0xff
  | 16 => 0xffff
  | 32 => 0xffffffff
  | _ => 0xffffffffffffffff

def maxSigned (sh : VecShape) : Int :=
  match sh.elemBits with
  | 8 => 127
  | 16 => 32767
  | 32 => 2147483647
  | _ => 9223372036854775807

def minSigned (sh : VecShape) : Int :=
  match sh.elemBits with
  | 8 => -128
  | 16 => -32768
  | 32 => -2147483648
  | _ => -9223372036854775808

def toSignedInt (sh : VecShape) (x : BitVec 64) : Int :=
  let v := x &&& sh.elemMask64
  let w := sh.elemBits
  let half := 1 <<< (w - 1)
  if v.toNat >= half then (v.toNat : Int) - ((1 <<< w) : Int)
  else (v.toNat : Int)

end VecShape

def neonMask (isQ : Bool) (v : BitVec 128) : BitVec 128 :=
  if isQ then v else v &&& 0xffffffffffffffff#128

def writeNeon (s : ArchState) (isQ : Bool) (idx : VecIdx) (val : BitVec 128) : ArchState :=
  writeVreg s idx (neonMask isQ val)

def getLane (sh : VecShape) (v : BitVec 128) (idx : Nat) : BitVec 64 :=
  if idx < sh.laneCount then
    BitVec.extractLsb' 0 64 (v >>> (idx * sh.elemBits)) &&& sh.elemMask64
  else
    0#64

def setLane (sh : VecShape) (v : BitVec 128) (idx : Nat) (val : BitVec 64) : BitVec 128 :=
  let base := neonMask sh.isQ v
  if idx < sh.laneCount then
    let shift := idx * sh.elemBits
    let clearMask := ~~~(sh.elemMask128 <<< shift)
    let inserted := (BitVec.zeroExtend 128 (val &&& sh.elemMask64)) <<< shift
    neonMask sh.isQ ((base &&& clearMask) ||| inserted)
  else
    base

def buildLanesAux (sh : VecShape) (f : Nat → BitVec 64) : Nat → BitVec 128 → BitVec 128
  | 0, acc => acc
  | n + 1, acc =>
    let shift := n * sh.elemBits
    let lane := BitVec.zeroExtend 128 (f n &&& sh.elemMask64) <<< shift
    buildLanesAux sh f n (acc ||| lane)

def buildLanes (sh : VecShape) (f : Nat → BitVec 64) : BitVec 128 :=
  neonMask sh.isQ (buildLanesAux sh f sh.laneCount 0#128)

def dupGpr (sh : VecShape) (val : BitVec 64) : BitVec 128 :=
  buildLanes sh (fun _ => val)

def dupElem (sh : VecShape) (src : BitVec 128) (srcIdx : Nat) : BitVec 128 :=
  let fullShape :=
    match sh.elemBits with
    | 8 => VecShape.b16
    | 16 => VecShape.h8
    | 32 => VecShape.s4
    | _ => VecShape.d2
  let elem := getLane fullShape src srcIdx
  buildLanes sh (fun _ => elem)

def fullElemShape (elemBits : Nat) : VecShape :=
  match elemBits with
  | 8 => .b16
  | 16 => .h8
  | 32 => .s4
  | _ => .d2

def insGpr (elemBits : Nat) (dst : BitVec 128) (dstIdx : Nat) (val : BitVec 64) : BitVec 128 :=
  setLane (fullElemShape elemBits) dst dstIdx val

def insElem (elemBits : Nat) (dst src : BitVec 128) (dstIdx srcIdx : Nat) : BitVec 128 :=
  let sh := fullElemShape elemBits
  setLane sh dst dstIdx (getLane sh src srcIdx)

def umovElem (elemBits : Nat) (src : BitVec 128) (srcIdx : Nat) : BitVec 64 :=
  getLane (fullElemShape elemBits) src srcIdx

def smovElem (elemBits : Nat) (dst64 : Bool) (src : BitVec 128) (srcIdx : Nat) : BitVec 64 :=
  let sh := fullElemShape elemBits
  let raw := getLane sh src srcIdx
  let s := sh.toSignedInt raw
  let v := BitVec.ofInt 64 s
  if dst64 then v else BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 v)

def getByte128 (v : BitVec 128) (idx : Nat) : BitVec 8 :=
  if idx < 16 then BitVec.extractLsb' 0 8 (v >>> (idx * 8)) else 0#8

def extV (isQ : Bool) (vn vm : BitVec 128) (imm4 : Nat) : BitVec 128 :=
  let len := if isQ then 16 else 8
  let sh := if isQ then VecShape.b16 else VecShape.b8
  let concatByte (i : Nat) : BitVec 8 :=
    let k := (i + imm4) % (2 * len)
    if k < len then getByte128 vn k else getByte128 vm (k - len)
  buildLanes sh (fun i => BitVec.zeroExtend 64 (concatByte i))

def tblV (isQ : Bool) (vn vm : BitVec 128) : BitVec 128 :=
  let sh := if isQ then VecShape.b16 else VecShape.b8
  buildLanes sh (fun i =>
    let idx := (getLane sh vm i).toNat
    if idx < 16 then BitVec.zeroExtend 64 (getByte128 vn idx) else 0#64)

def tbxV (isQ : Bool) (vd vn vm : BitVec 128) : BitVec 128 :=
  let sh := if isQ then VecShape.b16 else VecShape.b8
  buildLanes sh (fun i =>
    let idx := (getLane sh vm i).toNat
    if idx < 16 then BitVec.zeroExtend 64 (getByte128 vn idx)
    else getLane sh vd i)

def uzp1V (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  let n := sh.laneCount
  buildLanes sh (fun i =>
    let k := 2 * i
    if k < n then getLane sh vn k else getLane sh vm (k - n))

def uzp2V (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  let n := sh.laneCount
  buildLanes sh (fun i =>
    let k := 2 * i + 1
    if k < n then getLane sh vn k else getLane sh vm (k - n))

def zip1V (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i =>
    if i % 2 == 0 then getLane sh vn (i / 2) else getLane sh vm (i / 2))

def zip2V (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  let half := sh.laneCount / 2
  buildLanes sh (fun i =>
    if i % 2 == 0 then getLane sh vn (half + i / 2) else getLane sh vm (half + i / 2))

def trn1V (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i =>
    let base := (i / 2) * 2
    if i % 2 == 0 then getLane sh vn base else getLane sh vm base)

def trn2V (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i =>
    let base := (i / 2) * 2 + 1
    if i % 2 == 0 then getLane sh vn base else getLane sh vm base)

def revInContainer (sh : VecShape) (containerBits : Nat) (vn : BitVec 128) : BitVec 128 :=
  let per := containerBits / sh.elemBits
  if per == 0 then neonMask sh.isQ vn
  else
    buildLanes sh (fun i =>
      let grp := i / per
      let off := i % per
      getLane sh vn (grp * per + (per - 1 - off)))

def rev16V (sh : VecShape) (vn : BitVec 128) : BitVec 128 := revInContainer sh 16 vn
def rev32V (sh : VecShape) (vn : BitVec 128) : BitVec 128 := revInContainer sh 32 vn
def rev64V (sh : VecShape) (vn : BitVec 128) : BitVec 128 := revInContainer sh 64 vn

def addV (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i => (getLane sh vn i + getLane sh vm i) &&& sh.elemMask64)

def subV (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i => (getLane sh vn i - getLane sh vm i) &&& sh.elemMask64)

def mulV (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i => (getLane sh vn i * getLane sh vm i) &&& sh.elemMask64)

def clampSigned (sh : VecShape) (x : Int) : BitVec 64 :=
  let hi := sh.maxSigned
  let lo := sh.minSigned
  let clamped := if x > hi then hi else if x < lo then lo else x
  BitVec.ofInt 64 clamped &&& sh.elemMask64

def clampUnsigned (sh : VecShape) (x : Int) : BitVec 64 :=
  let hi := (sh.maxUnsigned : Int)
  let clamped := if x > hi then hi else if x < 0 then 0 else x
  BitVec.ofInt 64 clamped &&& sh.elemMask64

def sqaddV (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i =>
    clampSigned sh (sh.toSignedInt (getLane sh vn i) + sh.toSignedInt (getLane sh vm i)))

def uqaddV (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i =>
    clampUnsigned sh (((getLane sh vn i).toNat : Int) + ((getLane sh vm i).toNat : Int)))

def sqsubV (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i =>
    clampSigned sh (sh.toSignedInt (getLane sh vn i) - sh.toSignedInt (getLane sh vm i)))

def uqsubV (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i =>
    clampUnsigned sh (((getLane sh vn i).toNat : Int) - ((getLane sh vm i).toNat : Int)))

def anyLaneSat (sh : VecShape) (f : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | k + 1 => f k || go k
  go sh.laneCount

def sqaddSat (sh : VecShape) (vn vm : BitVec 128) : Bool :=
  anyLaneSat sh (fun i =>
    let x := sh.toSignedInt (getLane sh vn i) + sh.toSignedInt (getLane sh vm i)
    x > sh.maxSigned || x < sh.minSigned)

def uqaddSat (sh : VecShape) (vn vm : BitVec 128) : Bool :=
  anyLaneSat sh (fun i =>
    let x := ((getLane sh vn i).toNat : Int) + ((getLane sh vm i).toNat : Int)
    x > (sh.maxUnsigned : Int))

def sqsubSat (sh : VecShape) (vn vm : BitVec 128) : Bool :=
  anyLaneSat sh (fun i =>
    let x := sh.toSignedInt (getLane sh vn i) - sh.toSignedInt (getLane sh vm i)
    x > sh.maxSigned || x < sh.minSigned)

def uqsubSat (sh : VecShape) (vn vm : BitVec 128) : Bool :=
  anyLaneSat sh (fun i =>
    let x := ((getLane sh vn i).toNat : Int) - ((getLane sh vm i).toNat : Int)
    x < 0)

def andV (isQ : Bool) (vn vm : BitVec 128) : BitVec 128 := neonMask isQ (vn &&& vm)
def bicV (isQ : Bool) (vn vm : BitVec 128) : BitVec 128 := neonMask isQ (vn &&& (~~~vm))
def orrV (isQ : Bool) (vn vm : BitVec 128) : BitVec 128 := neonMask isQ (vn ||| vm)
def ornV (isQ : Bool) (vn vm : BitVec 128) : BitVec 128 := neonMask isQ (vn ||| (~~~vm))
def eorV (isQ : Bool) (vn vm : BitVec 128) : BitVec 128 := neonMask isQ (vn ^^^ vm)

def bslV (isQ : Bool) (vd vn vm : BitVec 128) : BitVec 128 :=
  neonMask isQ ((vd &&& vn) ||| ((~~~vd) &&& vm))

def bitV (isQ : Bool) (vd vn vm : BitVec 128) : BitVec 128 :=
  neonMask isQ ((vm &&& vn) ||| ((~~~vm) &&& vd))

def bifV (isQ : Bool) (vd vn vm : BitVec 128) : BitVec 128 :=
  neonMask isQ ((vm &&& vd) ||| ((~~~vm) &&& vn))

def cmpMask (sh : VecShape) (cond : Bool) : BitVec 64 :=
  if cond then sh.elemMask64 else 0#64

def cmeqV (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i => cmpMask sh (getLane sh vn i == getLane sh vm i))

def cmhiV (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i => cmpMask sh ((getLane sh vn i).toNat > (getLane sh vm i).toNat))

def cmhsV (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i => cmpMask sh ((getLane sh vn i).toNat >= (getLane sh vm i).toNat))

def cmgtV (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i =>
    cmpMask sh (sh.toSignedInt (getLane sh vn i) > sh.toSignedInt (getLane sh vm i)))

def cmgeV (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i =>
    cmpMask sh (sh.toSignedInt (getLane sh vn i) >= sh.toSignedInt (getLane sh vm i)))

def cmtstV (sh : VecShape) (vn vm : BitVec 128) : BitVec 128 :=
  buildLanes sh (fun i => cmpMask sh ((getLane sh vn i &&& getLane sh vm i) != 0#64))

def shlV (sh : VecShape) (vn : BitVec 128) (shift : Nat) : BitVec 128 :=
  buildLanes sh (fun i =>
    if shift >= sh.elemBits then 0#64
    else (getLane sh vn i <<< shift) &&& sh.elemMask64)

def ushrV (sh : VecShape) (vn : BitVec 128) (shift : Nat) : BitVec 128 :=
  buildLanes sh (fun i =>
    if shift >= sh.elemBits then 0#64
    else BitVec.ushiftRight (getLane sh vn i) shift &&& sh.elemMask64)

def sshrV (sh : VecShape) (vn : BitVec 128) (shift : Nat) : BitVec 128 :=
  buildLanes sh (fun i =>
    let s := sh.toSignedInt (getLane sh vn i)
    if shift >= sh.elemBits then
      if s < 0 then sh.elemMask64 else 0#64
    else
      let d := s / ((1 <<< shift) : Int)
      BitVec.ofInt 64 d &&& sh.elemMask64)

def foldLanesAux (sh : VecShape) (vn : BitVec 128) (f : BitVec 64 → BitVec 64 → BitVec 64)
    : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | n + 1, acc => foldLanesAux sh vn f n (f (getLane sh vn n) acc)

def addvV (sh : VecShape) (vn : BitVec 128) : BitVec 128 :=
  let sum := foldLanesAux sh vn (fun x acc => (x + acc) &&& sh.elemMask64) sh.laneCount 0#64
  BitVec.zeroExtend 128 (sum &&& sh.elemMask64)

def umaxvV (sh : VecShape) (vn : BitVec 128) : BitVec 128 :=
  let init := getLane sh vn 0
  let m := foldLanesAux sh vn (fun x acc => if x.toNat > acc.toNat then x else acc) sh.laneCount init
  BitVec.zeroExtend 128 (m &&& sh.elemMask64)

def uminvV (sh : VecShape) (vn : BitVec 128) : BitVec 128 :=
  let init := getLane sh vn 0
  let m := foldLanesAux sh vn (fun x acc => if x.toNat < acc.toNat then x else acc) sh.laneCount init
  BitVec.zeroExtend 128 (m &&& sh.elemMask64)

def smaxvV (sh : VecShape) (vn : BitVec 128) : BitVec 128 :=
  let init := getLane sh vn 0
  let m := foldLanesAux sh vn
    (fun x acc => if sh.toSignedInt x > sh.toSignedInt acc then x else acc) sh.laneCount init
  BitVec.zeroExtend 128 (m &&& sh.elemMask64)

def sminvV (sh : VecShape) (vn : BitVec 128) : BitVec 128 :=
  let init := getLane sh vn 0
  let m := foldLanesAux sh vn
    (fun x acc => if sh.toSignedInt x < sh.toSignedInt acc then x else acc) sh.laneCount init
  BitVec.zeroExtend 128 (m &&& sh.elemMask64)

def popcountByte (b : BitVec 8) : BitVec 8 :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc + if b.getLsbD k then 1 else 0)
  BitVec.ofNat 8 (go 8 0)

def rbitByte (b : BitVec 8) : BitVec 8 :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc ||| (if b.getLsbD k then 1 <<< (7 - k) else 0))
  BitVec.ofNat 8 (go 8 0)

def cntV (isQ : Bool) (vn : BitVec 128) : BitVec 128 :=
  let sh := if isQ then VecShape.b16 else VecShape.b8
  buildLanes sh (fun i => BitVec.zeroExtend 64 (popcountByte (getByte128 vn i)))

def rbitV (isQ : Bool) (vn : BitVec 128) : BitVec 128 :=
  let sh := if isQ then VecShape.b16 else VecShape.b8
  buildLanes sh (fun i => BitVec.zeroExtend 64 (rbitByte (getByte128 vn i)))

def aesSbox : List (BitVec 8) := [
  0x63#8, 0x7c#8, 0x77#8, 0x7b#8, 0xf2#8, 0x6b#8, 0x6f#8, 0xc5#8, 0x30#8, 0x01#8, 0x67#8, 0x2b#8, 0xfe#8, 0xd7#8, 0xab#8, 0x76#8,
  0xca#8, 0x82#8, 0xc9#8, 0x7d#8, 0xfa#8, 0x59#8, 0x47#8, 0xf0#8, 0xad#8, 0xd4#8, 0xa2#8, 0xaf#8, 0x9c#8, 0xa4#8, 0x72#8, 0xc0#8,
  0xb7#8, 0xfd#8, 0x93#8, 0x26#8, 0x36#8, 0x3f#8, 0xf7#8, 0xcc#8, 0x34#8, 0xa5#8, 0xe5#8, 0xf1#8, 0x71#8, 0xd8#8, 0x31#8, 0x15#8,
  0x04#8, 0xc7#8, 0x23#8, 0xc3#8, 0x18#8, 0x96#8, 0x05#8, 0x9a#8, 0x07#8, 0x12#8, 0x80#8, 0xe2#8, 0xeb#8, 0x27#8, 0xb2#8, 0x75#8,
  0x09#8, 0x83#8, 0x2c#8, 0x1a#8, 0x1b#8, 0x6e#8, 0x5a#8, 0xa0#8, 0x52#8, 0x3b#8, 0xd6#8, 0xb3#8, 0x29#8, 0xe3#8, 0x2f#8, 0x84#8,
  0x53#8, 0xd1#8, 0x00#8, 0xed#8, 0x20#8, 0xfc#8, 0xb1#8, 0x5b#8, 0x6a#8, 0xcb#8, 0xbe#8, 0x39#8, 0x4a#8, 0x4c#8, 0x58#8, 0xcf#8,
  0xd0#8, 0xef#8, 0xaa#8, 0xfb#8, 0x43#8, 0x4d#8, 0x33#8, 0x85#8, 0x45#8, 0xf9#8, 0x02#8, 0x7f#8, 0x50#8, 0x3c#8, 0x9f#8, 0xa8#8,
  0x51#8, 0xa3#8, 0x40#8, 0x8f#8, 0x92#8, 0x9d#8, 0x38#8, 0xf5#8, 0xbc#8, 0xb6#8, 0xda#8, 0x21#8, 0x10#8, 0xff#8, 0xf3#8, 0xd2#8,
  0xcd#8, 0x0c#8, 0x13#8, 0xec#8, 0x5f#8, 0x97#8, 0x44#8, 0x17#8, 0xc4#8, 0xa7#8, 0x7e#8, 0x3d#8, 0x64#8, 0x5d#8, 0x19#8, 0x73#8,
  0x60#8, 0x81#8, 0x4f#8, 0xdc#8, 0x22#8, 0x2a#8, 0x90#8, 0x88#8, 0x46#8, 0xee#8, 0xb8#8, 0x14#8, 0xde#8, 0x5e#8, 0x0b#8, 0xdb#8,
  0xe0#8, 0x32#8, 0x3a#8, 0x0a#8, 0x49#8, 0x06#8, 0x24#8, 0x5c#8, 0xc2#8, 0xd3#8, 0xac#8, 0x62#8, 0x91#8, 0x95#8, 0xe4#8, 0x79#8,
  0xe7#8, 0xc8#8, 0x37#8, 0x6d#8, 0x8d#8, 0xd5#8, 0x4e#8, 0xa9#8, 0x6c#8, 0x56#8, 0xf4#8, 0xea#8, 0x65#8, 0x7a#8, 0xae#8, 0x08#8,
  0xba#8, 0x78#8, 0x25#8, 0x2e#8, 0x1c#8, 0xa6#8, 0xb4#8, 0xc6#8, 0xe8#8, 0xdd#8, 0x74#8, 0x1f#8, 0x4b#8, 0xbd#8, 0x8b#8, 0x8a#8,
  0x70#8, 0x3e#8, 0xb5#8, 0x66#8, 0x48#8, 0x03#8, 0xf6#8, 0x0e#8, 0x61#8, 0x35#8, 0x57#8, 0xb9#8, 0x86#8, 0xc1#8, 0x1d#8, 0x9e#8,
  0xe1#8, 0xf8#8, 0x98#8, 0x11#8, 0x69#8, 0xd9#8, 0x8e#8, 0x94#8, 0x9b#8, 0x1e#8, 0x87#8, 0xe9#8, 0xce#8, 0x55#8, 0x28#8, 0xdf#8,
  0x8c#8, 0xa1#8, 0x89#8, 0x0d#8, 0xbf#8, 0xe6#8, 0x42#8, 0x68#8, 0x41#8, 0x99#8, 0x2d#8, 0x0f#8, 0xb0#8, 0x54#8, 0xbb#8, 0x16#8
]

def aesInvSbox : List (BitVec 8) := [
  0x52#8, 0x09#8, 0x6a#8, 0xd5#8, 0x30#8, 0x36#8, 0xa5#8, 0x38#8, 0xbf#8, 0x40#8, 0xa3#8, 0x9e#8, 0x81#8, 0xf3#8, 0xd7#8, 0xfb#8,
  0x7c#8, 0xe3#8, 0x39#8, 0x82#8, 0x9b#8, 0x2f#8, 0xff#8, 0x87#8, 0x34#8, 0x8e#8, 0x43#8, 0x44#8, 0xc4#8, 0xde#8, 0xe9#8, 0xcb#8,
  0x54#8, 0x7b#8, 0x94#8, 0x32#8, 0xa6#8, 0xc2#8, 0x23#8, 0x3d#8, 0xee#8, 0x4c#8, 0x95#8, 0x0b#8, 0x42#8, 0xfa#8, 0xc3#8, 0x4e#8,
  0x08#8, 0x2e#8, 0xa1#8, 0x66#8, 0x28#8, 0xd9#8, 0x24#8, 0xb2#8, 0x76#8, 0x5b#8, 0xa2#8, 0x49#8, 0x6d#8, 0x8b#8, 0xd1#8, 0x25#8,
  0x72#8, 0xf8#8, 0xf6#8, 0x64#8, 0x86#8, 0x68#8, 0x98#8, 0x16#8, 0xd4#8, 0xa4#8, 0x5c#8, 0xcc#8, 0x5d#8, 0x65#8, 0xb6#8, 0x92#8,
  0x6c#8, 0x70#8, 0x48#8, 0x50#8, 0xfd#8, 0xed#8, 0xb9#8, 0xda#8, 0x5e#8, 0x15#8, 0x46#8, 0x57#8, 0xa7#8, 0x8d#8, 0x9d#8, 0x84#8,
  0x90#8, 0xd8#8, 0xab#8, 0x00#8, 0x8c#8, 0xbc#8, 0xd3#8, 0x0a#8, 0xf7#8, 0xe4#8, 0x58#8, 0x05#8, 0xb8#8, 0xb3#8, 0x45#8, 0x06#8,
  0xd0#8, 0x2c#8, 0x1e#8, 0x8f#8, 0xca#8, 0x3f#8, 0x0f#8, 0x02#8, 0xc1#8, 0xaf#8, 0xbd#8, 0x03#8, 0x01#8, 0x13#8, 0x8a#8, 0x6b#8,
  0x3a#8, 0x91#8, 0x11#8, 0x41#8, 0x4f#8, 0x67#8, 0xdc#8, 0xea#8, 0x97#8, 0xf2#8, 0xcf#8, 0xce#8, 0xf0#8, 0xb4#8, 0xe6#8, 0x73#8,
  0x96#8, 0xac#8, 0x74#8, 0x22#8, 0xe7#8, 0xad#8, 0x35#8, 0x85#8, 0xe2#8, 0xf9#8, 0x37#8, 0xe8#8, 0x1c#8, 0x75#8, 0xdf#8, 0x6e#8,
  0x47#8, 0xf1#8, 0x1a#8, 0x71#8, 0x1d#8, 0x29#8, 0xc5#8, 0x89#8, 0x6f#8, 0xb7#8, 0x62#8, 0x0e#8, 0xaa#8, 0x18#8, 0xbe#8, 0x1b#8,
  0xfc#8, 0x56#8, 0x3e#8, 0x4b#8, 0xc6#8, 0xd2#8, 0x79#8, 0x20#8, 0x9a#8, 0xdb#8, 0xc0#8, 0xfe#8, 0x78#8, 0xcd#8, 0x5a#8, 0xf4#8,
  0x1f#8, 0xdd#8, 0xa8#8, 0x33#8, 0x88#8, 0x07#8, 0xc7#8, 0x31#8, 0xb1#8, 0x12#8, 0x10#8, 0x59#8, 0x27#8, 0x80#8, 0xec#8, 0x5f#8,
  0x60#8, 0x51#8, 0x7f#8, 0xa9#8, 0x19#8, 0xb5#8, 0x4a#8, 0x0d#8, 0x2d#8, 0xe5#8, 0x7a#8, 0x9f#8, 0x93#8, 0xc9#8, 0x9c#8, 0xef#8,
  0xa0#8, 0xe0#8, 0x3b#8, 0x4d#8, 0xae#8, 0x2a#8, 0xf5#8, 0xb0#8, 0xc8#8, 0xeb#8, 0xbb#8, 0x3c#8, 0x83#8, 0x53#8, 0x99#8, 0x61#8,
  0x17#8, 0x2b#8, 0x04#8, 0x7e#8, 0xba#8, 0x77#8, 0xd6#8, 0x26#8, 0xe1#8, 0x69#8, 0x14#8, 0x63#8, 0x55#8, 0x21#8, 0x0c#8, 0x7d#8
]

def aesSboxLookup (b : BitVec 8) : BitVec 8 :=
  aesSbox.getD b.toNat 0#8

def aesInvSboxLookup (b : BitVec 8) : BitVec 8 :=
  aesInvSbox.getD b.toNat 0#8

def aesShiftRows (s : BitVec 128) : BitVec 128 :=
  buildLanes .b16 (fun i =>
    let row := i % 4
    let col := i / 4
    let srcCol := (col + row) % 4
    BitVec.zeroExtend 64 (getByte128 s (srcCol * 4 + row)))

def aesInvShiftRows (s : BitVec 128) : BitVec 128 :=
  buildLanes .b16 (fun i =>
    let row := i % 4
    let col := i / 4
    let srcCol := (col + 4 - row) % 4
    BitVec.zeroExtend 64 (getByte128 s (srcCol * 4 + row)))

def aesSubBytes (s : BitVec 128) : BitVec 128 :=
  buildLanes .b16 (fun i => BitVec.zeroExtend 64 (aesSboxLookup (getByte128 s i)))

def aesInvSubBytes (s : BitVec 128) : BitVec 128 :=
  buildLanes .b16 (fun i => BitVec.zeroExtend 64 (aesInvSboxLookup (getByte128 s i)))

def aese (state key : BitVec 128) : BitVec 128 :=
  aesSubBytes (aesShiftRows (state ^^^ key))

def aesd (state key : BitVec 128) : BitVec 128 :=
  aesInvSubBytes (aesInvShiftRows (state ^^^ key))

def gf256Xtime (a : BitVec 8) : BitVec 8 :=
  let s := a <<< 1
  if a.getLsbD 7 then s ^^^ 0x1b#8 else s

def gf256Mul (a b : BitVec 8) : BitVec 8 :=
  let rec go (x y acc : BitVec 8) : Nat → BitVec 8
    | 0 => acc
    | k + 1 =>
      let acc' := if y.getLsbD 0 then acc ^^^ x else acc
      go (gf256Xtime x) (y >>> 1) acc' k
  go a b 0#8 8

def aesMixColumn (s : BitVec 128) (col : Nat) : BitVec 32 :=
  let b0 := getByte128 s (col * 4)
  let b1 := getByte128 s (col * 4 + 1)
  let b2 := getByte128 s (col * 4 + 2)
  let b3 := getByte128 s (col * 4 + 3)
  let r0 := gf256Mul 0x02#8 b0 ^^^ gf256Mul 0x03#8 b1 ^^^ b2 ^^^ b3
  let r1 := b0 ^^^ gf256Mul 0x02#8 b1 ^^^ gf256Mul 0x03#8 b2 ^^^ b3
  let r2 := b0 ^^^ b1 ^^^ gf256Mul 0x02#8 b2 ^^^ gf256Mul 0x03#8 b3
  let r3 := gf256Mul 0x03#8 b0 ^^^ b1 ^^^ b2 ^^^ gf256Mul 0x02#8 b3
  r3 ++ r2 ++ r1 ++ r0

def aesInvMixColumn (s : BitVec 128) (col : Nat) : BitVec 32 :=
  let b0 := getByte128 s (col * 4)
  let b1 := getByte128 s (col * 4 + 1)
  let b2 := getByte128 s (col * 4 + 2)
  let b3 := getByte128 s (col * 4 + 3)
  let r0 := gf256Mul 0x0e#8 b0 ^^^ gf256Mul 0x0b#8 b1 ^^^ gf256Mul 0x0d#8 b2 ^^^ gf256Mul 0x09#8 b3
  let r1 := gf256Mul 0x09#8 b0 ^^^ gf256Mul 0x0e#8 b1 ^^^ gf256Mul 0x0b#8 b2 ^^^ gf256Mul 0x0d#8 b3
  let r2 := gf256Mul 0x0d#8 b0 ^^^ gf256Mul 0x09#8 b1 ^^^ gf256Mul 0x0e#8 b2 ^^^ gf256Mul 0x0b#8 b3
  let r3 := gf256Mul 0x0b#8 b0 ^^^ gf256Mul 0x0d#8 b1 ^^^ gf256Mul 0x09#8 b2 ^^^ gf256Mul 0x0e#8 b3
  r3 ++ r2 ++ r1 ++ r0

def aesmc (s : BitVec 128) : BitVec 128 :=
  aesMixColumn s 3 ++ aesMixColumn s 2 ++ aesMixColumn s 1 ++ aesMixColumn s 0

def aesimc (s : BitVec 128) : BitVec 128 :=
  aesInvMixColumn s 3 ++ aesInvMixColumn s 2 ++ aesInvMixColumn s 1 ++ aesInvMixColumn s 0

def pmullAux (a : BitVec 128) (b : BitVec 64) : Nat → BitVec 128 → BitVec 128
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := if b.getLsbD k then acc ^^^ (a <<< k) else acc
    pmullAux a b k acc'

def pmull (a b : BitVec 64) : BitVec 128 :=
  pmullAux (BitVec.zeroExtend 128 a) b 64 0#128

def pmullVec (upper : Bool) (vn vm : BitVec 128) : BitVec 128 :=
  let a := if upper then BitVec.extractLsb' 64 64 vn else BitVec.extractLsb' 0 64 vn
  let b := if upper then BitVec.extractLsb' 64 64 vm else BitVec.extractLsb' 0 64 vm
  pmull a b

inductive SveElemSize where
  | b
  | h
  | s
  | d
  deriving DecidableEq, Repr

namespace SveElemSize

def bytes : SveElemSize → Nat
  | .b => 1
  | .h => 2
  | .s => 4
  | .d => 8

def bits (es : SveElemSize) : Nat := es.bytes * 8

def elemMask64 : SveElemSize → BitVec 64
  | .b => 0xff#64
  | .h => 0xffff#64
  | .s => 0xffffffff#64
  | .d => 0xffffffffffffffff#64

def sizeCode : SveElemSize → BitVec 2
  | .b => 0#2
  | .h => 1#2
  | .s => 2#2
  | .d => 3#2

def fromSizeCode (b : BitVec 2) : SveElemSize :=
  match b.toNat with
  | 0 => .b
  | 1 => .h
  | 2 => .s
  | _ => .d

end SveElemSize

def largestPow2Le (n : Nat) : Nat :=
  if n >= 256 then 256
  else if n >= 128 then 128
  else if n >= 64 then 64
  else if n >= 32 then 32
  else if n >= 16 then 16
  else if n >= 8 then 8
  else if n >= 4 then 4
  else if n >= 2 then 2
  else if n >= 1 then 1
  else 0

def svePatternCount (pat : BitVec 5) (elemCount : Nat) : Nat :=
  match pat.toNat with
  | 0 => largestPow2Le elemCount
  | 1 => if elemCount >= 1 then 1 else 0
  | 2 => if elemCount >= 2 then 2 else 0
  | 3 => if elemCount >= 3 then 3 else 0
  | 4 => if elemCount >= 4 then 4 else 0
  | 5 => if elemCount >= 5 then 5 else 0
  | 6 => if elemCount >= 6 then 6 else 0
  | 7 => if elemCount >= 7 then 7 else 0
  | 8 => if elemCount >= 8 then 8 else 0
  | 9 => if elemCount >= 16 then 16 else 0
  | 10 => if elemCount >= 32 then 32 else 0
  | 11 => if elemCount >= 64 then 64 else 0
  | 12 => if elemCount >= 128 then 128 else 0
  | 13 => if elemCount >= 256 then 256 else 0
  | 29 => (elemCount / 4) * 4
  | 30 => (elemCount / 3) * 3
  | 31 => elemCount
  | _ => 0

def sveElemCount (vlBytes : Nat) (es : SveElemSize) : Nat :=
  let clamped := vlBytes.min 256
  clamped / es.bytes

def ptrueAux (es : SveElemSize) (count : Nat) : Nat → BitVec 256 → BitVec 256
  | 0, acc => acc
  | n + 1, acc =>
    let bit := if n < count then 1#256 <<< (n * es.bytes) else 0#256
    ptrueAux es count n (acc ||| bit)

def ptrue (vlBytes : Nat) (es : SveElemSize) (pat : BitVec 5) : BitVec 256 :=
  let n := sveElemCount vlBytes es
  let count := svePatternCount pat n
  ptrueAux es count n 0#256

def whileltAux (es : SveElemSize) (is64 : Bool) (rn rm : BitVec 64) : Nat → BitVec 256 → BitVec 256
  | 0, acc => acc
  | n + 1, acc =>
    let active :=
      if is64 then
        let lhs : Int := rn.toInt + (n : Int)
        let rhs : Int := rm.toInt
        lhs < rhs
      else
        let rn32 : BitVec 32 := BitVec.extractLsb' 0 32 rn
        let rm32 : BitVec 32 := BitVec.extractLsb' 0 32 rm
        let lhs : Int := rn32.toInt + (n : Int)
        let rhs : Int := rm32.toInt
        lhs < rhs
    let bit := if active then 1#256 <<< (n * es.bytes) else 0#256
    whileltAux es is64 rn rm n (acc ||| bit)

def predTestFlags (vlBytes : Nat) (es : SveElemSize) (pred : BitVec 256) : Nzcv :=
  let n := sveElemCount vlBytes es
  let first := if n > 0 then pred.getLsbD 0 else false
  let last := if n > 0 then pred.getLsbD ((n - 1) * es.bytes) else false
  let anyActive := pred != 0#256
  { n := first, z := !anyActive, c := !last, v := false }

def whilelt (vlBytes : Nat) (es : SveElemSize) (is64 : Bool) (rn rm : BitVec 64) : BitVec 256 :=
  let n := sveElemCount vlBytes es
  whileltAux es is64 rn rm n 0#256

def getZLane (es : SveElemSize) (z : BitVec 2048) (idx : Nat) : BitVec 64 :=
  BitVec.extractLsb' 0 64 (z >>> (idx * es.bits)) &&& es.elemMask64

def buildZLanesAux (es : SveElemSize) (f : Nat → BitVec 64) : Nat → BitVec 2048 → BitVec 2048
  | 0, acc => acc
  | n + 1, acc =>
    let lane := BitVec.zeroExtend 2048 (f n &&& es.elemMask64) <<< (n * es.bits)
    buildZLanesAux es f n (acc ||| lane)

def addSve (vlBytes : Nat) (es : SveElemSize) (pg : BitVec 256) (zdn zm : BitVec 2048) : BitVec 2048 :=
  let n := sveElemCount vlBytes es
  buildZLanesAux es (fun i =>
    let a := getZLane es zdn i
    let b := getZLane es zm i
    if pg.getLsbD (i * es.bytes) then (a + b) &&& es.elemMask64 else a) n 0#2048

def movSve (vlBytes : Nat) (es : SveElemSize) (pg : BitVec 256) (zd zn : BitVec 2048) : BitVec 2048 :=
  let n := sveElemCount vlBytes es
  buildZLanesAux es (fun i =>
    if pg.getLsbD (i * es.bytes) then getZLane es zn i else getZLane es zd i) n 0#2048

def readZreg (s : ArchState) (idx : VecIdx) : BitVec 2048 :=
  let target : Fin 32 := ⟨idx.toNat, idx.isLt⟩
  BitVec.extractLsb' 128 1920 (s.zregs target) ++ s.vregs target

def writeZreg (s : ArchState) (idx : VecIdx) (val : BitVec 2048) : ArchState :=
  let target : Fin 32 := ⟨idx.toNat, idx.isLt⟩
  { s with
    vregs := fun i => if i == target then BitVec.extractLsb' 0 128 val else s.vregs i
    zregs := fun i => if i == target then val else s.zregs i }

def readPreg (s : ArchState) (idx : PredIdx) : BitVec 256 :=
  s.pregs ⟨idx.toNat, idx.isLt⟩

def writePreg (s : ArchState) (idx : PredIdx) (val : BitVec 256) : ArchState :=
  let target : Fin 16 := ⟨idx.toNat, idx.isLt⟩
  { s with pregs := fun i => if i == target then val else s.pregs i }

inductive FmovGprKind where
  | wFromS
  | sFromW
  | xFromD
  | dFromX
  | wFromH
  | hFromW
  | xFromH
  | hFromX
  | xFromD1
  | d1FromX
  deriving DecidableEq, Repr

inductive SimdFpInst where
  | fcmp (p : FpPrec) (rn rm : VecIdx) (isZero : Bool) (signal : Bool)
  | fccmp (p : FpPrec) (rn rm : VecIdx) (nzcv : BitVec 4) (cond : Cond) (signal : Bool)
  | fcsel (p : FpPrec) (rd rn rm : VecIdx) (cond : Cond)
  | fabs (p : FpPrec) (rd rn : VecIdx)
  | fneg (p : FpPrec) (rd rn : VecIdx)
  | fmovReg (p : FpPrec) (rd rn : VecIdx)
  | fmovGpr (kind : FmovGprKind) (rd rn : BitVec 5)
  | fmovImm (p : FpPrec) (rd : VecIdx) (imm8 : BitVec 8)
  | fadd (p : FpPrec) (rd rn rm : VecIdx)
  | fsub (p : FpPrec) (rd rn rm : VecIdx)
  | fmul (p : FpPrec) (rd rn rm : VecIdx)
  | fdiv (p : FpPrec) (rd rn rm : VecIdx)
  | fnmul (p : FpPrec) (rd rn rm : VecIdx)
  | fmadd (p : FpPrec) (rd rn rm ra : VecIdx)
  | scvtf (is64 : Bool) (p : FpPrec) (rd : VecIdx) (rn : GprIdx)
  | ucvtf (is64 : Bool) (p : FpPrec) (rd : VecIdx) (rn : GprIdx)
  | fcvtzs (is64 : Bool) (p : FpPrec) (rd : GprIdx) (rn : VecIdx)
  | fcvtzu (is64 : Bool) (p : FpPrec) (rd : GprIdx) (rn : VecIdx)
  | dupGpr (sh : VecShape) (rd : VecIdx) (rn : GprIdx)
  | dupElem (sh : VecShape) (rd rn : VecIdx) (idx : Nat)
  | insGpr (elemBits : Nat) (rd : VecIdx) (rn : GprIdx) (idx : Nat)
  | insElem (elemBits : Nat) (rd rn : VecIdx) (dstIdx srcIdx : Nat)
  | umov (elemBits : Nat) (rd : GprIdx) (rn : VecIdx) (idx : Nat)
  | smov (elemBits : Nat) (dst64 : Bool) (rd : GprIdx) (rn : VecIdx) (idx : Nat)
  | ext (isQ : Bool) (rd rn rm : VecIdx) (imm4 : BitVec 4)
  | tbl (isQ : Bool) (rd rn rm : VecIdx)
  | tbx (isQ : Bool) (rd rn rm : VecIdx)
  | uzp1 (sh : VecShape) (rd rn rm : VecIdx)
  | uzp2 (sh : VecShape) (rd rn rm : VecIdx)
  | zip1 (sh : VecShape) (rd rn rm : VecIdx)
  | zip2 (sh : VecShape) (rd rn rm : VecIdx)
  | trn1 (sh : VecShape) (rd rn rm : VecIdx)
  | trn2 (sh : VecShape) (rd rn rm : VecIdx)
  | rev16 (sh : VecShape) (rd rn : VecIdx)
  | rev32 (sh : VecShape) (rd rn : VecIdx)
  | rev64 (sh : VecShape) (rd rn : VecIdx)
  | addV (sh : VecShape) (rd rn rm : VecIdx)
  | subV (sh : VecShape) (rd rn rm : VecIdx)
  | mulV (sh : VecShape) (rd rn rm : VecIdx)
  | sqadd (sh : VecShape) (rd rn rm : VecIdx)
  | uqadd (sh : VecShape) (rd rn rm : VecIdx)
  | sqsub (sh : VecShape) (rd rn rm : VecIdx)
  | uqsub (sh : VecShape) (rd rn rm : VecIdx)
  | andV (isQ : Bool) (rd rn rm : VecIdx)
  | bicV (isQ : Bool) (rd rn rm : VecIdx)
  | orrV (isQ : Bool) (rd rn rm : VecIdx)
  | ornV (isQ : Bool) (rd rn rm : VecIdx)
  | eorV (isQ : Bool) (rd rn rm : VecIdx)
  | bsl (isQ : Bool) (rd rn rm : VecIdx)
  | bit (isQ : Bool) (rd rn rm : VecIdx)
  | bif (isQ : Bool) (rd rn rm : VecIdx)
  | cmeq (sh : VecShape) (rd rn rm : VecIdx)
  | cmhi (sh : VecShape) (rd rn rm : VecIdx)
  | cmhs (sh : VecShape) (rd rn rm : VecIdx)
  | cmgt (sh : VecShape) (rd rn rm : VecIdx)
  | cmge (sh : VecShape) (rd rn rm : VecIdx)
  | cmtst (sh : VecShape) (rd rn rm : VecIdx)
  | shlV (sh : VecShape) (rd rn : VecIdx) (shift : Nat)
  | ushrV (sh : VecShape) (rd rn : VecIdx) (shift : Nat)
  | sshrV (sh : VecShape) (rd rn : VecIdx) (shift : Nat)
  | addv (sh : VecShape) (rd rn : VecIdx)
  | umaxv (sh : VecShape) (rd rn : VecIdx)
  | uminv (sh : VecShape) (rd rn : VecIdx)
  | smaxv (sh : VecShape) (rd rn : VecIdx)
  | sminv (sh : VecShape) (rd rn : VecIdx)
  | cntV (isQ : Bool) (rd rn : VecIdx)
  | rbitV (isQ : Bool) (rd rn : VecIdx)
  | aese (rd rn : VecIdx)
  | aesd (rd rn : VecIdx)
  | aesmc (rd rn : VecIdx)
  | aesimc (rd rn : VecIdx)
  | pmull (upper : Bool) (rd rn rm : VecIdx)
  | ptrue (es : SveElemSize) (pd : PredIdx) (pat : BitVec 5)
  | whilelt (es : SveElemSize) (is64 : Bool) (pd : PredIdx) (rn rm : GprIdx)
  | addSve (es : SveElemSize) (pg : BitVec 3) (zdn zm : VecIdx)
  | movSve (es : SveElemSize) (pg : BitVec 3) (zd zn : VecIdx)
  deriving DecidableEq, Repr

def encodeImm5 (elemBits idx : Nat) : Option (BitVec 5) :=
  match elemBits with
  | 8 => if idx < 16 then some (BitVec.ofNat 5 ((idx <<< 1) ||| 1)) else none
  | 16 => if idx < 8 then some (BitVec.ofNat 5 ((idx <<< 2) ||| 2)) else none
  | 32 => if idx < 4 then some (BitVec.ofNat 5 ((idx <<< 3) ||| 4)) else none
  | 64 => if idx < 2 then some (BitVec.ofNat 5 ((idx <<< 4) ||| 8)) else none
  | _ => none

def decodeImm5 (imm5 : BitVec 5) : Option (Nat × Nat) :=
  let v := imm5.toNat
  if (v &&& 1) != 0 then some (8, v >>> 1)
  else if (v &&& 2) != 0 then some (16, v >>> 2)
  else if (v &&& 4) != 0 then some (32, v >>> 3)
  else if (v &&& 8) != 0 then some (64, v >>> 4)
  else none

def encodeImm4 (elemBits srcIdx : Nat) : Option (BitVec 4) :=
  match elemBits with
  | 8 => if srcIdx < 16 then some (BitVec.ofNat 4 srcIdx) else none
  | 16 => if srcIdx < 8 then some (BitVec.ofNat 4 (srcIdx <<< 1)) else none
  | 32 => if srcIdx < 4 then some (BitVec.ofNat 4 (srcIdx <<< 2)) else none
  | 64 => if srcIdx < 2 then some (BitVec.ofNat 4 (srcIdx <<< 3)) else none
  | _ => none

def decodeImm4 (elemBits : Nat) (imm4 : BitVec 4) : Option Nat :=
  let v := imm4.toNat
  match elemBits with
  | 8 => some v
  | 16 => if (v &&& 1) == 0 then some (v >>> 1) else none
  | 32 => if (v &&& 3) == 0 then some (v >>> 2) else none
  | 64 => if (v &&& 7) == 0 then some (v >>> 3) else none
  | _ => none

def encodeShiftImm (sh : VecShape) (isRight : Bool) (shift : Nat) : Option (BitVec 7) :=
  let eb := sh.elemBits
  if isRight then
    if shift >= 1 && shift <= eb then
      some (BitVec.ofNat 7 (2 * eb - shift))
    else none
  else
    if shift < eb then
      some (BitVec.ofNat 7 (eb + shift))
    else none

def decodeShiftImm (isQ : Bool) (immhb : BitVec 7) (isRight : Bool) : Option (VecShape × Nat) :=
  let immh := (immhb.toNat >>> 3) &&& 0xf
  let eb :=
    if (immh &&& 0x8) != 0 then 64
    else if (immh &&& 0x4) != 0 then 32
    else if (immh &&& 0x2) != 0 then 16
    else if (immh &&& 0x1) != 0 then 8
    else 0
  if eb == 0 then none
  else
    let shOpt :=
      match isQ, eb with
      | false, 8 => some VecShape.b8
      | true, 8 => some VecShape.b16
      | false, 16 => some VecShape.h4
      | true, 16 => some VecShape.h8
      | false, 32 => some VecShape.s2
      | true, 32 => some VecShape.s4
      | true, 64 => some VecShape.d2
      | _, _ => none
    match shOpt with
    | none => none
    | some sh =>
      let v := immhb.toNat
      let shift := if isRight then 2 * eb - v else v - eb
      some (sh, shift)

def encBit (b : Bool) : BitVec 1 := if b then 1#1 else 0#1

def encodeSimdFp : SimdFpInst → Option (BitVec 32)
  | .fcmp p rn rm isZero signal =>
    let rmBits := if isZero then 0#5 else rm
    let opBits : BitVec 5 := (encBit signal) ++ (encBit isZero) ++ 0#3
    some (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rmBits ++ 0x08#6 ++ rn ++ opBits)
  | .fccmp p rn rm nzcv cond signal =>
    some (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ encBit signal ++ nzcv)
  | .fcsel p rd rn rm cond =>
    some (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 3#2 ++ rn ++ rd)
  | .fabs p rd rn =>
    some (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ 0x01#6 ++ 0x10#5 ++ rn ++ rd)
  | .fneg p rd rn =>
    some (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ 0x02#6 ++ 0x10#5 ++ rn ++ rd)
  | .fmovReg p rd rn =>
    some (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ 0x00#6 ++ 0x10#5 ++ rn ++ rd)
  | .fmovGpr kind rd rn =>
    let (sf, ftype, rmode, opc) : BitVec 1 × BitVec 2 × BitVec 2 × BitVec 3 :=
      match kind with
      | .wFromS => (0#1, 0#2, 0#2, 6#3)
      | .sFromW => (0#1, 0#2, 0#2, 7#3)
      | .xFromD => (1#1, 1#2, 0#2, 6#3)
      | .dFromX => (1#1, 1#2, 0#2, 7#3)
      | .wFromH => (0#1, 3#2, 0#2, 6#3)
      | .hFromW => (0#1, 3#2, 0#2, 7#3)
      | .xFromH => (1#1, 3#2, 0#2, 6#3)
      | .hFromX => (1#1, 3#2, 0#2, 7#3)
      | .xFromD1 => (1#1, 2#2, 1#2, 6#3)
      | .d1FromX => (1#1, 2#2, 1#2, 7#3)
    some (sf ++ 0x1e#7 ++ ftype ++ 1#1 ++ rmode ++ opc ++ 0#6 ++ rn ++ rd)
  | .fadd p rd rn rm =>
    some (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ 0x0a#6 ++ rn ++ rd)
  | .fsub p rd rn rm =>
    some (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ 0x0e#6 ++ rn ++ rd)
  | .fmul p rd rn rm =>
    some (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ 0x02#6 ++ rn ++ rd)
  | .fdiv p rd rn rm =>
    some (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ 0x06#6 ++ rn ++ rd)
  | .fnmul p rd rn rm =>
    some (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ 0x22#6 ++ rn ++ rd)
  | .fmovImm p rd imm8 =>
    some (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ imm8 ++ 4#3 ++ 0#5 ++ rd)
  | .fmadd p rd rn rm ra =>
    some (0#3 ++ 0x1f#5 ++ p.ftypeBits ++ 0#1 ++ rm ++ 0#1 ++ ra ++ rn ++ rd)
  | .scvtf is64 p rd rn =>
    some (encBit is64 ++ 0x1e#7 ++ p.ftypeBits ++ 1#1 ++ 0#2 ++ 2#3 ++ 0#6 ++ rn ++ rd)
  | .ucvtf is64 p rd rn =>
    some (encBit is64 ++ 0x1e#7 ++ p.ftypeBits ++ 1#1 ++ 0#2 ++ 3#3 ++ 0#6 ++ rn ++ rd)
  | .fcvtzs is64 p rd rn =>
    some (encBit is64 ++ 0x1e#7 ++ p.ftypeBits ++ 1#1 ++ 3#2 ++ 0#3 ++ 0#6 ++ rn ++ rd)
  | .fcvtzu is64 p rd rn =>
    some (encBit is64 ++ 0x1e#7 ++ p.ftypeBits ++ 1#1 ++ 3#2 ++ 1#3 ++ 0#6 ++ rn ++ rd)
  | .dupGpr sh rd rn =>
    match encodeImm5 sh.elemBits 0 with
    | some imm5 => some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ 0#3 ++ imm5 ++ 0x03#6 ++ rn ++ rd)
    | none => none
  | .dupElem sh rd rn idx =>
    match encodeImm5 sh.elemBits idx with
    | some imm5 => some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ 0#3 ++ imm5 ++ 0x01#6 ++ rn ++ rd)
    | none => none
  | .insGpr eb rd rn idx =>
    match encodeImm5 eb idx with
    | some imm5 => some (0#1 ++ 1#1 ++ 0x0e#6 ++ 0#3 ++ imm5 ++ 0x07#6 ++ rn ++ rd)
    | none => none
  | .insElem eb rd rn dstIdx srcIdx =>
    match encodeImm5 eb dstIdx, encodeImm4 eb srcIdx with
    | some imm5, some imm4 => some (0#1 ++ 1#1 ++ 0x2e#6 ++ 0#3 ++ imm5 ++ 0#1 ++ imm4 ++ 1#1 ++ rn ++ rd)
    | _, _ => none
  | .umov eb rd rn idx =>
    let q := eb == 64
    match encodeImm5 eb idx with
    | some imm5 => some (0#1 ++ encBit q ++ 0x0e#6 ++ 0#3 ++ imm5 ++ 0x0f#6 ++ rn ++ rd)
    | none => none
  | .smov eb dst64 rd rn idx =>
    if dst64 && eb >= 64 then none
    else if !dst64 && eb >= 32 then none
    else
      match encodeImm5 eb idx with
      | some imm5 => some (0#1 ++ encBit dst64 ++ 0x0e#6 ++ 0#3 ++ imm5 ++ 0x0b#6 ++ rn ++ rd)
      | none => none
  | .ext isQ rd rn rm imm4 =>
    if !isQ && imm4.getLsbD 3 then none
    else some (0#1 ++ encBit isQ ++ 0x2e#6 ++ 0#3 ++ rm ++ 0#1 ++ imm4 ++ 0#1 ++ rn ++ rd)
  | .tbl isQ rd rn rm =>
    some (0#1 ++ encBit isQ ++ 0x0e#6 ++ 0#3 ++ rm ++ 0x00#6 ++ rn ++ rd)
  | .tbx isQ rd rn rm =>
    some (0#1 ++ encBit isQ ++ 0x0e#6 ++ 0#3 ++ rm ++ 0x04#6 ++ rn ++ rd)
  | .uzp1 sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 0#1 ++ rm ++ 0x06#6 ++ rn ++ rd)
  | .trn1 sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 0#1 ++ rm ++ 0x0a#6 ++ rn ++ rd)
  | .zip1 sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 0#1 ++ rm ++ 0x0e#6 ++ rn ++ rd)
  | .uzp2 sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 0#1 ++ rm ++ 0x16#6 ++ rn ++ rd)
  | .trn2 sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 0#1 ++ rm ++ 0x1a#6 ++ rn ++ rd)
  | .zip2 sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 0#1 ++ rm ++ 0x1e#6 ++ rn ++ rd)
  | .rev16 sh rd rn =>
    if sh.elemBits != 8 then none
    else some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 0x20#6 ++ 0x06#6 ++ rn ++ rd)
  | .rev32 sh rd rn =>
    if sh.elemBits > 16 then none
    else some (0#1 ++ encBit sh.isQ ++ 0x2e#6 ++ sh.sizeCode ++ 0x20#6 ++ 0x02#6 ++ rn ++ rd)
  | .rev64 sh rd rn =>
    if sh.elemBits > 32 then none
    else some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 0x20#6 ++ 0x02#6 ++ rn ++ rd)
  | .addV sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 1#1 ++ rm ++ 0x21#6 ++ rn ++ rd)
  | .subV sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x2e#6 ++ sh.sizeCode ++ 1#1 ++ rm ++ 0x21#6 ++ rn ++ rd)
  | .mulV sh rd rn rm =>
    if sh.elemBits > 32 then none
    else some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 1#1 ++ rm ++ 0x27#6 ++ rn ++ rd)
  | .sqadd sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 1#1 ++ rm ++ 0x03#6 ++ rn ++ rd)
  | .uqadd sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x2e#6 ++ sh.sizeCode ++ 1#1 ++ rm ++ 0x03#6 ++ rn ++ rd)
  | .sqsub sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 1#1 ++ rm ++ 0x0b#6 ++ rn ++ rd)
  | .uqsub sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x2e#6 ++ sh.sizeCode ++ 1#1 ++ rm ++ 0x0b#6 ++ rn ++ rd)
  | .andV isQ rd rn rm =>
    some (0#1 ++ encBit isQ ++ 0x0e#6 ++ 0#2 ++ 1#1 ++ rm ++ 0x07#6 ++ rn ++ rd)
  | .bicV isQ rd rn rm =>
    some (0#1 ++ encBit isQ ++ 0x0e#6 ++ 1#2 ++ 1#1 ++ rm ++ 0x07#6 ++ rn ++ rd)
  | .orrV isQ rd rn rm =>
    some (0#1 ++ encBit isQ ++ 0x0e#6 ++ 2#2 ++ 1#1 ++ rm ++ 0x07#6 ++ rn ++ rd)
  | .ornV isQ rd rn rm =>
    some (0#1 ++ encBit isQ ++ 0x0e#6 ++ 3#2 ++ 1#1 ++ rm ++ 0x07#6 ++ rn ++ rd)
  | .eorV isQ rd rn rm =>
    some (0#1 ++ encBit isQ ++ 0x2e#6 ++ 0#2 ++ 1#1 ++ rm ++ 0x07#6 ++ rn ++ rd)
  | .bsl isQ rd rn rm =>
    some (0#1 ++ encBit isQ ++ 0x2e#6 ++ 1#2 ++ 1#1 ++ rm ++ 0x07#6 ++ rn ++ rd)
  | .bit isQ rd rn rm =>
    some (0#1 ++ encBit isQ ++ 0x2e#6 ++ 2#2 ++ 1#1 ++ rm ++ 0x07#6 ++ rn ++ rd)
  | .bif isQ rd rn rm =>
    some (0#1 ++ encBit isQ ++ 0x2e#6 ++ 3#2 ++ 1#1 ++ rm ++ 0x07#6 ++ rn ++ rd)
  | .cmeq sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x2e#6 ++ sh.sizeCode ++ 1#1 ++ rm ++ 0x23#6 ++ rn ++ rd)
  | .cmhi sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x2e#6 ++ sh.sizeCode ++ 1#1 ++ rm ++ 0x0d#6 ++ rn ++ rd)
  | .cmhs sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x2e#6 ++ sh.sizeCode ++ 1#1 ++ rm ++ 0x0f#6 ++ rn ++ rd)
  | .cmgt sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 1#1 ++ rm ++ 0x0d#6 ++ rn ++ rd)
  | .cmge sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 1#1 ++ rm ++ 0x0f#6 ++ rn ++ rd)
  | .cmtst sh rd rn rm =>
    some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 1#1 ++ rm ++ 0x23#6 ++ rn ++ rd)
  | .shlV sh rd rn shift =>
    match encodeShiftImm sh false shift with
    | some immhb => some (0#1 ++ encBit sh.isQ ++ 0x1e#7 ++ immhb ++ 0x15#6 ++ rn ++ rd)
    | none => none
  | .ushrV sh rd rn shift =>
    match encodeShiftImm sh true shift with
    | some immhb => some (0#1 ++ encBit sh.isQ ++ 0x5e#7 ++ immhb ++ 0x01#6 ++ rn ++ rd)
    | none => none
  | .sshrV sh rd rn shift =>
    match encodeShiftImm sh true shift with
    | some immhb => some (0#1 ++ encBit sh.isQ ++ 0x1e#7 ++ immhb ++ 0x01#6 ++ rn ++ rd)
    | none => none
  | .addv sh rd rn =>
    if sh == .d2 || sh == .s2 then none
    else some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 0x31#6 ++ 0x2e#6 ++ rn ++ rd)
  | .umaxv sh rd rn =>
    if sh == .d2 || sh == .s2 then none
    else some (0#1 ++ encBit sh.isQ ++ 0x2e#6 ++ sh.sizeCode ++ 0x30#6 ++ 0x2a#6 ++ rn ++ rd)
  | .uminv sh rd rn =>
    if sh == .d2 || sh == .s2 then none
    else some (0#1 ++ encBit sh.isQ ++ 0x2e#6 ++ sh.sizeCode ++ 0x31#6 ++ 0x2a#6 ++ rn ++ rd)
  | .smaxv sh rd rn =>
    if sh == .d2 || sh == .s2 then none
    else some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 0x30#6 ++ 0x2a#6 ++ rn ++ rd)
  | .sminv sh rd rn =>
    if sh == .d2 || sh == .s2 then none
    else some (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 0x31#6 ++ 0x2a#6 ++ rn ++ rd)
  | .cntV isQ rd rn =>
    some (0#1 ++ encBit isQ ++ 0x0e#6 ++ 0#2 ++ 0x20#6 ++ 0x16#6 ++ rn ++ rd)
  | .rbitV isQ rd rn =>
    some (0#1 ++ encBit isQ ++ 0x2e#6 ++ 1#2 ++ 0x20#6 ++ 0x16#6 ++ rn ++ rd)
  | .aese rd rn =>
    some (0x4e284800#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd)
  | .aesd rd rn =>
    some (0x4e285800#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd)
  | .aesmc rd rn =>
    some (0x4e286800#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd)
  | .aesimc rd rn =>
    some (0x4e287800#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd)
  | .pmull upper rd rn rm =>
    some (0#1 ++ encBit upper ++ 0x0e#6 ++ 3#2 ++ 1#1 ++ rm ++ 0x38#6 ++ rn ++ rd)
  | .ptrue es pd pat =>
    some (0x25#8 ++ es.sizeCode ++ 0x18#6 ++ 0x38#6 ++ pat ++ 0#1 ++ pd)
  | .whilelt es is64 pd rn rm =>
    some (0x25#8 ++ es.sizeCode ++ 1#1 ++ rm ++ 0#3 ++ encBit is64 ++ 1#2 ++ rn ++ 0#1 ++ pd)
  | .addSve es pg zdn zm =>
    some (0x04#8 ++ es.sizeCode ++ 0#6 ++ 0#3 ++ pg ++ zm ++ zdn)
  | .movSve es pg zd zn =>
    some (0x05#8 ++ es.sizeCode ++ 1#1 ++ zd ++ 3#2 ++ 0#1 ++ pg ++ zn ++ zd)

def decodeSimdFp (w : BitVec 32) : Option SimdFpInst :=
  let rd := BitVec.extractLsb' 0 5 w
  let rn := BitVec.extractLsb' 5 5 w
  let rm := BitVec.extractLsb' 16 5 w
  let ra := BitVec.extractLsb' 10 5 w
  let cond := Cond.fromBits (BitVec.extractLsb' 12 4 w)
  let nzcv := BitVec.extractLsb' 0 4 w
  let ftype := BitVec.extractLsb' 22 2 w
  let q := w.getLsbD 30
  let u := w.getLsbD 29
  let sf := w.getLsbD 31
  let size := BitVec.extractLsb' 22 2 w
  let top8 := BitVec.extractLsb' 24 8 w
  let bits21_16 := BitVec.extractLsb' 16 6 w
  let bits15_10 := BitVec.extractLsb' 10 6 w
  if (w &&& 0xfffffc00#32) == 0x4e284800#32 then some (.aese rd rn)
  else if (w &&& 0xfffffc00#32) == 0x4e285800#32 then some (.aesd rd rn)
  else if (w &&& 0xfffffc00#32) == 0x4e286800#32 then some (.aesmc rd rn)
  else if (w &&& 0xfffffc00#32) == 0x4e287800#32 then some (.aesimc rd rn)
  else if (w &&& 0xbfe0fc00#32) == 0x0ee0e000#32 then some (.pmull q rd rn rm)
  else if (w &&& 0xff3ffc10#32) == 0x2518e000#32 then
    some (.ptrue (SveElemSize.fromSizeCode size) (BitVec.extractLsb' 0 4 w) (BitVec.extractLsb' 5 5 w))
  else if (w &&& 0xff20ec10#32) == 0x25200400#32 then
    some (.whilelt (SveElemSize.fromSizeCode size) (w.getLsbD 12) (BitVec.extractLsb' 0 4 w) rn rm)
  else if (w &&& 0xff3fe000#32) == 0x04000000#32 then
    some (.addSve (SveElemSize.fromSizeCode size) (BitVec.extractLsb' 10 3 w) rd rn)
  else if (w &&& 0xff20e000#32) == 0x0520c000#32 && rm == rd then
    some (.movSve (SveElemSize.fromSizeCode size) (BitVec.extractLsb' 10 3 w) rd rn)
  else if top8 == 0x1e && w.getLsbD 21 then
    match FpPrec.fromFtypeBits ftype with
    | none => none
    | some p =>
      if bits15_10 == 0x08 && BitVec.extractLsb' 0 3 w == 0#3 then
        if w.getLsbD 3 && rm != 0#5 then none
        else some (.fcmp p rn rm (w.getLsbD 3) (w.getLsbD 4))
      else if BitVec.extractLsb' 10 2 w == 1#2 then
        some (.fccmp p rn rm nzcv cond (w.getLsbD 4))
      else if BitVec.extractLsb' 10 2 w == 3#2 then
        some (.fcsel p rd rn rm cond)
      else if bits21_16 == 0x20 && bits15_10 == 0x10 then
        some (.fmovReg p rd rn)
      else if bits21_16 == 0x20 && bits15_10 == 0x30 then
        some (.fabs p rd rn)
      else if bits21_16 == 0x21 && bits15_10 == 0x10 then
        some (.fneg p rd rn)
      else if bits15_10 == 0x0a then some (.fadd p rd rn rm)
      else if bits15_10 == 0x0e then some (.fsub p rd rn rm)
      else if bits15_10 == 0x02 then some (.fmul p rd rn rm)
      else if bits15_10 == 0x06 then some (.fdiv p rd rn rm)
      else if bits15_10 == 0x00 then
        let rmode := BitVec.extractLsb' 19 2 w
        let opc := BitVec.extractLsb' 16 3 w
        match rmode.toNat, opc.toNat with
        | 0, 2 => some (.scvtf sf p rd rn)
        | 0, 3 => some (.ucvtf sf p rd rn)
        | 3, 0 => some (.fcvtzs sf p rd rn)
        | 3, 1 => some (.fcvtzu sf p rd rn)
        | 0, 6 =>
          match sf, p with
          | false, .f32 => some (.fmovGpr .wFromS rd rn)
          | true, .f64 => some (.fmovGpr .xFromD rd rn)
          | false, .f16 => some (.fmovGpr .wFromH rd rn)
          | true, .f16 => some (.fmovGpr .xFromH rd rn)
          | _, _ => none
        | 0, 7 =>
          match sf, p with
          | false, .f32 => some (.fmovGpr .sFromW rd rn)
          | true, .f64 => some (.fmovGpr .dFromX rd rn)
          | false, .f16 => some (.fmovGpr .hFromW rd rn)
          | true, .f16 => some (.fmovGpr .hFromX rd rn)
          | _, _ => none
        | _, _ => none
      else if bits15_10 == 0x22 then some (.fnmul p rd rn rm)
      else if BitVec.extractLsb' 10 3 w == 4#3 && rn == 0#5 then
        some (.fmovImm p rd (BitVec.extractLsb' 13 8 w))
      else none
  else if top8 == 0x9e && w.getLsbD 21 && bits15_10 == 0x00 then
    let rmode := BitVec.extractLsb' 19 2 w
    let opc := BitVec.extractLsb' 16 3 w
    if ftype == 2#2 && rmode == 1#2 && opc == 6#3 then some (.fmovGpr .xFromD1 rd rn)
    else if ftype == 2#2 && rmode == 1#2 && opc == 7#3 then some (.fmovGpr .d1FromX rd rn)
    else
      match FpPrec.fromFtypeBits ftype, rmode.toNat, opc.toNat with
      | some p, 0, 2 => some (.scvtf true p rd rn)
      | some p, 0, 3 => some (.ucvtf true p rd rn)
      | some p, 3, 0 => some (.fcvtzs true p rd rn)
      | some p, 3, 1 => some (.fcvtzu true p rd rn)
      | some .f64, 0, 6 => some (.fmovGpr .xFromD rd rn)
      | some .f64, 0, 7 => some (.fmovGpr .dFromX rd rn)
      | some .f16, 0, 6 => some (.fmovGpr .xFromH rd rn)
      | some .f16, 0, 7 => some (.fmovGpr .hFromX rd rn)
      | _, _, _ => none
  else if top8 == 0x1f && !w.getLsbD 21 && !w.getLsbD 15 then
    match FpPrec.fromFtypeBits ftype with
    | some p => some (.fmadd p rd rn rm ra)
    | none => none
  else if !sf && BitVec.extractLsb' 24 5 w == 0x0e && BitVec.extractLsb' 21 3 w == 0#3 then
    let imm5 := BitVec.extractLsb' 16 5 w
    if !u then
      if bits15_10 == 0x00 then
        some (.tbl q rd rn rm)
      else if bits15_10 == 0x04 then
        some (.tbx q rd rn rm)
      else if bits15_10 == 0x06 || bits15_10 == 0x0a || bits15_10 == 0x0e ||
              bits15_10 == 0x16 || bits15_10 == 0x1a || bits15_10 == 0x1e then
        match VecShape.fromQSize q 0#2 with
        | none => none
        | some sh =>
          match bits15_10.toNat with
          | 0x06 => some (.uzp1 sh rd rn rm)
          | 0x0a => some (.trn1 sh rd rn rm)
          | 0x0e => some (.zip1 sh rd rn rm)
          | 0x16 => some (.uzp2 sh rd rn rm)
          | 0x1a => some (.trn2 sh rd rn rm)
          | 0x1e => some (.zip2 sh rd rn rm)
          | _ => none
      else
        match decodeImm5 imm5 with
        | none => none
        | some (eb, idx) =>
          if bits15_10 == 0x01 then
            let shOpt := VecShape.fromQSize q (match eb with | 8 => 0#2 | 16 => 1#2 | 32 => 2#2 | _ => 3#2)
            match shOpt with
            | some sh => some (.dupElem sh rd rn idx)
            | none => none
          else if bits15_10 == 0x03 then
            if idx != 0 then none
            else
              let shOpt := VecShape.fromQSize q (match eb with | 8 => 0#2 | 16 => 1#2 | 32 => 2#2 | _ => 3#2)
              match shOpt with
              | some sh => some (.dupGpr sh rd rn)
              | none => none
          else if bits15_10 == 0x07 && q then
            some (.insGpr eb rd rn idx)
          else if bits15_10 == 0x0f then
            if q == (eb == 64) then some (.umov eb rd rn idx) else none
          else if bits15_10 == 0x0b then
            if (if q then eb < 64 else eb < 32) then some (.smov eb q rd rn idx) else none
          else none
    else
      if q && w.getLsbD 10 && !w.getLsbD 15 then
        match decodeImm5 imm5 with
        | some (eb, dstIdx) =>
          match decodeImm4 eb (BitVec.extractLsb' 11 4 w) with
          | some srcIdx => some (.insElem eb rd rn dstIdx srcIdx)
          | none => none
        | none => none
      else if !w.getLsbD 15 && !w.getLsbD 10 then
        let imm4 := BitVec.extractLsb' 11 4 w
        if q || !imm4.getLsbD 3 then some (.ext q rd rn rm imm4) else none
      else none
  else if !sf && BitVec.extractLsb' 24 5 w == 0x0e then
    if !u && !w.getLsbD 21 then
      match VecShape.fromQSize q size with
      | none => none
      | some sh =>
        match bits15_10.toNat with
        | 0x06 => some (.uzp1 sh rd rn rm)
        | 0x0a => some (.trn1 sh rd rn rm)
        | 0x0e => some (.zip1 sh rd rn rm)
        | 0x16 => some (.uzp2 sh rd rn rm)
        | 0x1a => some (.trn2 sh rd rn rm)
        | 0x1e => some (.zip2 sh rd rn rm)
        | _ => none
    else if bits21_16 == 0x20 && bits15_10 == 0x16 then
      if !u && size == 0#2 then some (.cntV q rd rn)
      else if u && size == 1#2 then some (.rbitV q rd rn)
      else none
    else if bits21_16 == 0x20 && (bits15_10 == 0x02 || bits15_10 == 0x06) then
      match VecShape.fromQSize q size with
      | none => none
      | some sh =>
        if !u && bits15_10 == 0x06 then
          if sh.elemBits == 8 then some (.rev16 sh rd rn) else none
        else if u && bits15_10 == 0x02 then
          if sh.elemBits <= 16 then some (.rev32 sh rd rn) else none
        else if !u && bits15_10 == 0x02 then
          if sh.elemBits <= 32 then some (.rev64 sh rd rn) else none
        else none
    else if (bits21_16 == 0x31 || bits21_16 == 0x30) && (bits15_10 == 0x2e || bits15_10 == 0x2a) then
      match VecShape.fromQSize q size with
      | none => none
      | some sh =>
        if sh == .d2 || sh == .s2 then none
        else
          match u, bits21_16.toNat, bits15_10.toNat with
          | false, 0x31, 0x2e => some (.addv sh rd rn)
          | true,  0x30, 0x2a => some (.umaxv sh rd rn)
          | true,  0x31, 0x2a => some (.uminv sh rd rn)
          | false, 0x30, 0x2a => some (.smaxv sh rd rn)
          | false, 0x31, 0x2a => some (.sminv sh rd rn)
          | _, _, _ => none
    else if w.getLsbD 21 && bits15_10 == 0x07 then
      match u, size.toNat with
      | false, 0 => some (.andV q rd rn rm)
      | false, 1 => some (.bicV q rd rn rm)
      | false, 2 => some (.orrV q rd rn rm)
      | false, 3 => some (.ornV q rd rn rm)
      | true,  0 => some (.eorV q rd rn rm)
      | true,  1 => some (.bsl q rd rn rm)
      | true,  2 => some (.bit q rd rn rm)
      | true,  3 => some (.bif q rd rn rm)
      | _, _ => none
    else if w.getLsbD 21 then
      match VecShape.fromQSize q size with
      | none => none
      | some sh =>
        match u, bits15_10.toNat with
        | false, 0x21 => some (.addV sh rd rn rm)
        | true,  0x21 => some (.subV sh rd rn rm)
        | false, 0x27 => if sh.elemBits <= 32 then some (.mulV sh rd rn rm) else none
        | false, 0x03 => some (.sqadd sh rd rn rm)
        | true,  0x03 => some (.uqadd sh rd rn rm)
        | false, 0x0b => some (.sqsub sh rd rn rm)
        | true,  0x0b => some (.uqsub sh rd rn rm)
        | true,  0x23 => some (.cmeq sh rd rn rm)
        | true,  0x0d => some (.cmhi sh rd rn rm)
        | true,  0x0f => some (.cmhs sh rd rn rm)
        | false, 0x0d => some (.cmgt sh rd rn rm)
        | false, 0x0f => some (.cmge sh rd rn rm)
        | false, 0x23 => some (.cmtst sh rd rn rm)
        | _, _ => none
    else none
  else if !sf && BitVec.extractLsb' 24 5 w == 0x0f && !w.getLsbD 23 then
    let immhb := BitVec.extractLsb' 16 7 w
    match u, bits15_10.toNat with
    | false, 0x15 =>
      match decodeShiftImm q immhb false with
      | some (sh, s) => some (.shlV sh rd rn s)
      | none => none
    | true, 0x01 =>
      match decodeShiftImm q immhb true with
      | some (sh, s) => some (.ushrV sh rd rn s)
      | none => none
    | false, 0x01 =>
      match decodeShiftImm q immhb true with
      | some (sh, s) => some (.sshrV sh rd rn s)
      | none => none
    | _, _ => none
  else
    none

def isSveInst : SimdFpInst → Bool
  | .ptrue _ _ _ | .whilelt _ _ _ _ _ | .addSve _ _ _ _ | .movSve _ _ _ _ => true
  | _ => false

def execSimdFp (inst : SimdFpInst) (s : ArchState) : Except Fault ArchState :=
  let trap := if isSveInst inst then sveTrap? s else fpSimdTrap? s
  match trap with
  | some f => .error f
  | none =>
    let dn := fpcrDn s
    let rmode := fpcrRMode s
    let s1 :=
      match inst with
      | .fcmp p rn rm isZero signal =>
        let a := readFpScalar s p rn
        let b := if isZero then p.posZero else readFpScalar s p rm
        let (flags, ex) := fpCompare p signal a b (fpcrFz s p)
        { setNzcv s flags with fpsr := mergeFpsr s.fpsr ex }
      | .fccmp p rn rm nzcv cond signal =>
        if Cond.conditionHolds cond (getNzcv s) then
          let a := readFpScalar s p rn
          let b := readFpScalar s p rm
          let (flags, ex) := fpCompare p signal a b (fpcrFz s p)
          { setNzcv s flags with fpsr := mergeFpsr s.fpsr ex }
        else
          setNzcv s (Nzcv.fromBitVec4 nzcv)
      | .fcsel p rd rn rm cond =>
        let res :=
          if Cond.conditionHolds cond (getNzcv s) then readFpScalar s p rn
          else readFpScalar s p rm
        writeFpScalar s p rd res
      | .fabs p rd rn =>
        writeFpScalar s p rd (fpAbs p (readFpScalar s p rn))
      | .fneg p rd rn =>
        writeFpScalar s p rd (fpNeg p (readFpScalar s p rn))
      | .fmovReg p rd rn =>
        writeFpScalar s p rd (readFpScalar s p rn)
      | .fmovGpr kind rd rn =>
        match kind with
        | .wFromS => writeGpr32 s rd (BitVec.extractLsb' 0 32 (readFpScalar s .f32 rn))
        | .sFromW => writeFpScalar s .f32 rd (BitVec.zeroExtend 64 (readGpr32 s rn))
        | .xFromD => writeGpr64 s rd (readFpScalar s .f64 rn)
        | .dFromX => writeFpScalar s .f64 rd (readGpr64 s rn)
        | .wFromH => writeGpr32 s rd (BitVec.zeroExtend 32 (BitVec.extractLsb' 0 16 (readFpScalar s .f16 rn)))
        | .hFromW => writeFpScalar s .f16 rd (BitVec.zeroExtend 64 (readGpr32 s rn))
        | .xFromH => writeGpr64 s rd (readFpScalar s .f16 rn)
        | .hFromX => writeFpScalar s .f16 rd (readGpr64 s rn)
        | .xFromD1 => writeGpr64 s rd (BitVec.extractLsb' 64 64 (readVreg s rn))
        | .d1FromX => writeVreg s rd (setLane .d2 (readVreg s rd) 1 (readGpr64 s rn))
      | .fadd p rd rn rm =>
        let (res, ex) := fpAdd p dn (readFpScalar s p rn) (readFpScalar s p rm) rmode (fpcrFz s p)
        { writeFpScalar s p rd res with fpsr := mergeFpsr s.fpsr ex }
      | .fsub p rd rn rm =>
        let (res, ex) := fpSub p dn (readFpScalar s p rn) (readFpScalar s p rm) rmode (fpcrFz s p)
        { writeFpScalar s p rd res with fpsr := mergeFpsr s.fpsr ex }
      | .fmul p rd rn rm =>
        let (res, ex) := fpMul p dn (readFpScalar s p rn) (readFpScalar s p rm) rmode (fpcrFz s p)
        { writeFpScalar s p rd res with fpsr := mergeFpsr s.fpsr ex }
      | .fdiv p rd rn rm =>
        let (res, ex) := fpDiv p dn (readFpScalar s p rn) (readFpScalar s p rm) rmode (fpcrFz s p)
        { writeFpScalar s p rd res with fpsr := mergeFpsr s.fpsr ex }
      | .fnmul p rd rn rm =>
        let (res, ex) := fpNmul p dn (readFpScalar s p rn) (readFpScalar s p rm) rmode (fpcrFz s p)
        { writeFpScalar s p rd res with fpsr := mergeFpsr s.fpsr ex }
      | .fmovImm p rd imm8 =>
        writeFpScalar s p rd (fpExpandImm p imm8)
      | .fmadd p rd rn rm ra =>
        let (res, ex) := fpMadd p dn (readFpScalar s p ra) (readFpScalar s p rn) (readFpScalar s p rm) rmode (fpcrFz s p)
        { writeFpScalar s p rd res with fpsr := mergeFpsr s.fpsr ex }
      | .scvtf is64 p rd rn =>
        let iv := if is64 then (readGpr64 s rn).toInt else (readGpr32 s rn).toInt
        let (res, ex) := fpFromSigned p iv rmode (fpcrFz s p)
        { writeFpScalar s p rd res with fpsr := mergeFpsr s.fpsr ex }
      | .ucvtf is64 p rd rn =>
        let uv := if is64 then (readGpr64 s rn).toNat else (readGpr32 s rn).toNat
        let (res, ex) := fpFromUnsigned p uv rmode (fpcrFz s p)
        { writeFpScalar s p rd res with fpsr := mergeFpsr s.fpsr ex }
      | .fcvtzs is64 p rd rn =>
        let (res, ex) := fpToIntTrunc p (readFpScalar s p rn) (if is64 then 64 else 32) true (fpcrFz s p)
        let s' := if is64 then writeGpr64 s rd res else writeGpr32 s rd (BitVec.extractLsb' 0 32 res)
        { s' with fpsr := mergeFpsr s.fpsr ex }
      | .fcvtzu is64 p rd rn =>
        let (res, ex) := fpToIntTrunc p (readFpScalar s p rn) (if is64 then 64 else 32) false (fpcrFz s p)
        let s' := if is64 then writeGpr64 s rd res else writeGpr32 s rd (BitVec.extractLsb' 0 32 res)
        { s' with fpsr := mergeFpsr s.fpsr ex }
      | .dupGpr sh rd rn => writeNeon s sh.isQ rd (dupGpr sh (readGpr64 s rn))
      | .dupElem sh rd rn idx => writeNeon s sh.isQ rd (dupElem sh (readVreg s rn) idx)
      | .insGpr eb rd rn idx => writeVreg s rd (insGpr eb (readVreg s rd) idx (readGpr64 s rn))
      | .insElem eb rd rn dstIdx srcIdx =>
        writeVreg s rd (insElem eb (readVreg s rd) (readVreg s rn) dstIdx srcIdx)
      | .umov eb rd rn idx =>
        let v := umovElem eb (readVreg s rn) idx
        if eb == 64 then writeGpr64 s rd v else writeGpr32 s rd (BitVec.extractLsb' 0 32 v)
      | .smov eb dst64 rd rn idx =>
        let v := smovElem eb dst64 (readVreg s rn) idx
        if dst64 then writeGpr64 s rd v else writeGpr32 s rd (BitVec.extractLsb' 0 32 v)
      | .ext isQ rd rn rm imm4 =>
        writeNeon s isQ rd (extV isQ (readVreg s rn) (readVreg s rm) imm4.toNat)
      | .tbl isQ rd rn rm =>
        writeNeon s isQ rd (tblV isQ (readVreg s rn) (readVreg s rm))
      | .tbx isQ rd rn rm =>
        writeNeon s isQ rd (tbxV isQ (readVreg s rd) (readVreg s rn) (readVreg s rm))
      | .uzp1 sh rd rn rm => writeNeon s sh.isQ rd (uzp1V sh (readVreg s rn) (readVreg s rm))
      | .uzp2 sh rd rn rm => writeNeon s sh.isQ rd (uzp2V sh (readVreg s rn) (readVreg s rm))
      | .zip1 sh rd rn rm => writeNeon s sh.isQ rd (zip1V sh (readVreg s rn) (readVreg s rm))
      | .zip2 sh rd rn rm => writeNeon s sh.isQ rd (zip2V sh (readVreg s rn) (readVreg s rm))
      | .trn1 sh rd rn rm => writeNeon s sh.isQ rd (trn1V sh (readVreg s rn) (readVreg s rm))
      | .trn2 sh rd rn rm => writeNeon s sh.isQ rd (trn2V sh (readVreg s rn) (readVreg s rm))
      | .rev16 sh rd rn => writeNeon s sh.isQ rd (rev16V sh (readVreg s rn))
      | .rev32 sh rd rn => writeNeon s sh.isQ rd (rev32V sh (readVreg s rn))
      | .rev64 sh rd rn => writeNeon s sh.isQ rd (rev64V sh (readVreg s rn))
      | .addV sh rd rn rm => writeNeon s sh.isQ rd (addV sh (readVreg s rn) (readVreg s rm))
      | .subV sh rd rn rm => writeNeon s sh.isQ rd (subV sh (readVreg s rn) (readVreg s rm))
      | .mulV sh rd rn rm => writeNeon s sh.isQ rd (mulV sh (readVreg s rn) (readVreg s rm))
      | .sqadd sh rd rn rm =>
        let a := readVreg s rn
        let b := readVreg s rm
        let qc := if sqaddSat sh a b then 0x08000000#32 else 0#32
        { writeNeon s sh.isQ rd (sqaddV sh a b) with fpsr := s.fpsr ||| qc }
      | .uqadd sh rd rn rm =>
        let a := readVreg s rn
        let b := readVreg s rm
        let qc := if uqaddSat sh a b then 0x08000000#32 else 0#32
        { writeNeon s sh.isQ rd (uqaddV sh a b) with fpsr := s.fpsr ||| qc }
      | .sqsub sh rd rn rm =>
        let a := readVreg s rn
        let b := readVreg s rm
        let qc := if sqsubSat sh a b then 0x08000000#32 else 0#32
        { writeNeon s sh.isQ rd (sqsubV sh a b) with fpsr := s.fpsr ||| qc }
      | .uqsub sh rd rn rm =>
        let a := readVreg s rn
        let b := readVreg s rm
        let qc := if uqsubSat sh a b then 0x08000000#32 else 0#32
        { writeNeon s sh.isQ rd (uqsubV sh a b) with fpsr := s.fpsr ||| qc }
      | .andV isQ rd rn rm => writeNeon s isQ rd (andV isQ (readVreg s rn) (readVreg s rm))
      | .bicV isQ rd rn rm => writeNeon s isQ rd (bicV isQ (readVreg s rn) (readVreg s rm))
      | .orrV isQ rd rn rm => writeNeon s isQ rd (orrV isQ (readVreg s rn) (readVreg s rm))
      | .ornV isQ rd rn rm => writeNeon s isQ rd (ornV isQ (readVreg s rn) (readVreg s rm))
      | .eorV isQ rd rn rm => writeNeon s isQ rd (eorV isQ (readVreg s rn) (readVreg s rm))
      | .bsl isQ rd rn rm => writeNeon s isQ rd (bslV isQ (readVreg s rd) (readVreg s rn) (readVreg s rm))
      | .bit isQ rd rn rm => writeNeon s isQ rd (bitV isQ (readVreg s rd) (readVreg s rn) (readVreg s rm))
      | .bif isQ rd rn rm => writeNeon s isQ rd (bifV isQ (readVreg s rd) (readVreg s rn) (readVreg s rm))
      | .cmeq sh rd rn rm => writeNeon s sh.isQ rd (cmeqV sh (readVreg s rn) (readVreg s rm))
      | .cmhi sh rd rn rm => writeNeon s sh.isQ rd (cmhiV sh (readVreg s rn) (readVreg s rm))
      | .cmhs sh rd rn rm => writeNeon s sh.isQ rd (cmhsV sh (readVreg s rn) (readVreg s rm))
      | .cmgt sh rd rn rm => writeNeon s sh.isQ rd (cmgtV sh (readVreg s rn) (readVreg s rm))
      | .cmge sh rd rn rm => writeNeon s sh.isQ rd (cmgeV sh (readVreg s rn) (readVreg s rm))
      | .cmtst sh rd rn rm => writeNeon s sh.isQ rd (cmtstV sh (readVreg s rn) (readVreg s rm))
      | .shlV sh rd rn shift => writeNeon s sh.isQ rd (shlV sh (readVreg s rn) shift)
      | .ushrV sh rd rn shift => writeNeon s sh.isQ rd (ushrV sh (readVreg s rn) shift)
      | .sshrV sh rd rn shift => writeNeon s sh.isQ rd (sshrV sh (readVreg s rn) shift)
      | .addv sh rd rn => writeVreg s rd (addvV sh (readVreg s rn))
      | .umaxv sh rd rn => writeVreg s rd (umaxvV sh (readVreg s rn))
      | .uminv sh rd rn => writeVreg s rd (uminvV sh (readVreg s rn))
      | .smaxv sh rd rn => writeVreg s rd (smaxvV sh (readVreg s rn))
      | .sminv sh rd rn => writeVreg s rd (sminvV sh (readVreg s rn))
      | .cntV isQ rd rn => writeNeon s isQ rd (cntV isQ (readVreg s rn))
      | .rbitV isQ rd rn => writeNeon s isQ rd (rbitV isQ (readVreg s rn))
      | .aese rd rn => writeVreg s rd (aese (readVreg s rd) (readVreg s rn))
      | .aesd rd rn => writeVreg s rd (aesd (readVreg s rd) (readVreg s rn))
      | .aesmc rd rn => writeVreg s rd (aesmc (readVreg s rn))
      | .aesimc rd rn => writeVreg s rd (aesimc (readVreg s rn))
      | .pmull upper rd rn rm => writeVreg s rd (pmullVec upper (readVreg s rn) (readVreg s rm))
      | .ptrue es pd pat => writePreg s pd (ptrue s.sveVlBytes es pat)
      | .whilelt es is64 pd rn rm =>
        let pred := whilelt s.sveVlBytes es is64 (readGpr64 s rn) (readGpr64 s rm)
        setNzcv (writePreg s pd pred) (predTestFlags s.sveVlBytes es pred)
      | .addSve es pg zdn zm =>
        let p := readPreg s (BitVec.zeroExtend 4 pg)
        writeZreg s zdn (addSve s.sveVlBytes es p (readZreg s zdn) (readZreg s zm))
      | .movSve es pg zd zn =>
        let p := readPreg s (BitVec.zeroExtend 4 pg)
        writeZreg s zd (movSve s.sveVlBytes es p (readZreg s zd) (readZreg s zn))
    .ok { s1 with pc := s.pc + 4#64 }

theorem fpen_00_traps_el0_and_el1_preserves_vregs (s : ArchState) (inst : SimdFpInst)
    (hSve : isSveInst inst = false)
    (hFpen : cpacrFpen s = 0#2)
    (hEl : s.pstate.el = .el0 ∨ s.pstate.el = .el1) :
    ∃ f, f.ec = .ecFpSimd ∧ execSimdFp inst s = .error f ∧
      (∀ s', execSimdFp inst s = .ok s' → s'.vregs = s.vregs) := by
  refine ⟨mkFault .ecFpSimd 0x1e00000#25 0#64 s.pc, rfl, ?_, ?_⟩
  · cases hEl with
    | inl h0 =>
      simp [execSimdFp, hSve, fpSimdTrap?, h0, hFpen]
    | inr h1 =>
      simp [execSimdFp, hSve, fpSimdTrap?, h1, hFpen]
  · intro s' hok
    cases hEl with
    | inl h0 =>
      simp [execSimdFp, hSve, fpSimdTrap?, h0, hFpen] at hok
    | inr h1 =>
      simp [execSimdFp, hSve, fpSimdTrap?, h1, hFpen] at hok

theorem fpen_01_traps_el0_allows_el1 (s : ArchState) (hFpen : cpacrFpen s = 1#2) :
    (∃ f, f.ec = .ecFpSimd ∧ fpSimdTrap? { s with pstate := { s.pstate with el := .el0 } } = some f) ∧
    fpSimdTrap? { s with pstate := { s.pstate with el := .el1 } } = none := by
  have h : BitVec.extractLsb' 20 2 (s.sysregs SysRegId.CPACR_EL1) = 1#2 := by
    simpa [cpacrFpen, readSysReg] using hFpen
  constructor
  · exact ⟨mkFault .ecFpSimd 0x1e00000#25 0#64 s.pc, rfl, by
      simp [fpSimdTrap?, cpacrFpen, readSysReg, h]⟩
  · simp [fpSimdTrap?, cpacrFpen, readSysReg, h]

theorem fpen_10_traps_el0_and_el1 (s : ArchState) (hFpen : cpacrFpen s = 2#2) :
    (∃ f, f.ec = .ecFpSimd ∧ fpSimdTrap? { s with pstate := { s.pstate with el := .el0 } } = some f) ∧
    (∃ f, f.ec = .ecFpSimd ∧ fpSimdTrap? { s with pstate := { s.pstate with el := .el1 } } = some f) := by
  have h : BitVec.extractLsb' 20 2 (s.sysregs SysRegId.CPACR_EL1) = 2#2 := by
    simpa [cpacrFpen, readSysReg] using hFpen
  constructor
  · exact ⟨mkFault .ecFpSimd 0x1e00000#25 0#64 s.pc, rfl, by
      simp [fpSimdTrap?, cpacrFpen, readSysReg, h]⟩
  · exact ⟨mkFault .ecFpSimd 0x1e00000#25 0#64 s.pc, rfl, by
      simp [fpSimdTrap?, cpacrFpen, readSysReg, h]⟩

theorem fpen_11_allows_both (s : ArchState) (hFpen : cpacrFpen s = 3#2) :
    fpSimdTrap? { s with pstate := { s.pstate with el := .el0 } } = none ∧
    fpSimdTrap? { s with pstate := { s.pstate with el := .el1 } } = none := by
  have h : BitVec.extractLsb' 20 2 (s.sysregs SysRegId.CPACR_EL1) = 3#2 := by
    simpa [cpacrFpen, readSysReg] using hFpen
  constructor <;> simp [fpSimdTrap?, cpacrFpen, readSysReg, h]

theorem zen_00_traps_sve (s : ArchState) (hFpen : cpacrFpen s = 3#2)
    (hZen : cpacrZen s = 0#2)
    (hEl : s.pstate.el = .el0 ∨ s.pstate.el = .el1) :
    ∃ f, f.ec = .ecSve ∧ sveTrap? s = some f := by
  have hf : BitVec.extractLsb' 20 2 (s.sysregs SysRegId.CPACR_EL1) = 3#2 := by
    simpa [cpacrFpen, readSysReg] using hFpen
  refine ⟨mkFault .ecSve 0#25 0#64 s.pc, rfl, ?_⟩
  cases hEl with
  | inl h0 => simp [sveTrap?, fpSimdTrap?, cpacrFpen, readSysReg, hf, h0, hZen]
  | inr h1 => simp [sveTrap?, fpSimdTrap?, cpacrFpen, readSysReg, hf, h1, hZen]

theorem sveTrap_checks_fpen_before_zen (s : ArchState)
    (hFpen : cpacrFpen s = 0#2) (hZen : cpacrZen s = 0#2)
    (hEl : s.pstate.el = .el0 ∨ s.pstate.el = .el1) :
    ∃ f, f.ec = .ecFpSimd ∧ sveTrap? s = some f := by
  have _ := hZen
  refine ⟨mkFault .ecFpSimd 0x1e00000#25 0#64 s.pc, rfl, ?_⟩
  cases hEl with
  | inl h0 => simp [sveTrap?, fpSimdTrap?, h0, hFpen]
  | inr h1 => simp [sveTrap?, fpSimdTrap?, h1, hFpen]

theorem zen_01_traps_el0_allows_el1 (s : ArchState)
    (hFpen : cpacrFpen s = 3#2) (hZen : cpacrZen s = 1#2) :
    (∃ f, f.ec = .ecSve ∧ sveTrap? { s with pstate := { s.pstate with el := .el0 } } = some f) ∧
    sveTrap? { s with pstate := { s.pstate with el := .el1 } } = none := by
  have hf : BitVec.extractLsb' 20 2 (s.sysregs SysRegId.CPACR_EL1) = 3#2 := by
    simpa [cpacrFpen, readSysReg] using hFpen
  have hz : BitVec.extractLsb' 16 2 (s.sysregs SysRegId.CPACR_EL1) = 1#2 := by
    simpa [cpacrZen, readSysReg] using hZen
  constructor
  · exact ⟨mkFault .ecSve 0#25 0#64 s.pc, rfl, by
      simp [sveTrap?, fpSimdTrap?, cpacrZen, cpacrFpen, readSysReg, hz, hf]⟩
  · simp [sveTrap?, fpSimdTrap?, cpacrZen, cpacrFpen, readSysReg, hz, hf]

theorem zen_11_allows_both (s : ArchState)
    (hFpen : cpacrFpen s = 3#2) (hZen : cpacrZen s = 3#2) :
    sveTrap? { s with pstate := { s.pstate with el := .el0 } } = none ∧
    sveTrap? { s with pstate := { s.pstate with el := .el1 } } = none := by
  have hf : BitVec.extractLsb' 20 2 (s.sysregs SysRegId.CPACR_EL1) = 3#2 := by
    simpa [cpacrFpen, readSysReg] using hFpen
  have hz : BitVec.extractLsb' 16 2 (s.sysregs SysRegId.CPACR_EL1) = 3#2 := by
    simpa [cpacrZen, readSysReg] using hZen
  constructor <;> simp [sveTrap?, fpSimdTrap?, cpacrZen, cpacrFpen, readSysReg, hz, hf]

theorem fcmp_nan_sets_unordered_0011 (p : FpPrec) (signal : Bool) (a b : BitVec 64)
    (ha : fpClassify p a = .qnan ∨ fpClassify p a = .snan) :
    (fpCompare p signal a b).1.toBitVec4 = 0x3#4 := by
  cases ha with
  | inl h => simp [fpCompare, fpFlushInput, h, Nzcv.toBitVec4]
  | inr h => simp [fpCompare, fpFlushInput, h, Nzcv.toBitVec4]

theorem fcmp_eq_sets_0110 :
    (fpCompare .f32 false 0x3f800000#64 0x3f800000#64).1.toBitVec4 = 0x6#4 ∧
    (fpCompare .f64 false 0x3ff0000000000000#64 0x3ff0000000000000#64).1.toBitVec4 = 0x6#4 := by
  decide

theorem fcmp_lt_sets_1000 :
    (fpCompare .f32 false 0x3f800000#64 0x40000000#64).1.toBitVec4 = 0x8#4 ∧
    (fpCompare .f64 false 0xbff0000000000000#64 0x3ff0000000000000#64).1.toBitVec4 = 0x8#4 := by
  decide

theorem fcmp_gt_sets_0010 :
    (fpCompare .f32 false 0x40000000#64 0x3f800000#64).1.toBitVec4 = 0x2#4 ∧
    (fpCompare .f64 false 0x3ff0000000000000#64 0xbff0000000000000#64).1.toBitVec4 = 0x2#4 := by
  decide

theorem fcmp_poszero_eq_negzero (p : FpPrec) (signal : Bool) :
    (fpCompare p signal p.posZero p.negZero).1.toBitVec4 = 0x6#4 := by
  cases p <;> cases signal <;> decide

theorem fneg_involutive (p : FpPrec) (x : BitVec 64) :
    fpNeg p (fpNeg p x) = fpMask p x := by
  cases p <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp [fpNeg, fpMask, FpPrec.widthMask, FpPrec.signBitMask] <;>
    cases x.getLsbD i <;> decide +revert

theorem fabs_idempotent (p : FpPrec) (x : BitVec 64) :
    fpAbs p (fpAbs p x) = fpAbs p x := by
  cases p <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp [fpAbs, FpPrec.widthMask, FpPrec.signBitMask] <;>
    cases x.getLsbD i <;> decide +revert

theorem fabs_fneg_eq_fabs (p : FpPrec) (x : BitVec 64) :
    fpAbs p (fpNeg p x) = fpAbs p x := by
  cases p <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp [fpAbs, fpNeg, FpPrec.widthMask, FpPrec.signBitMask] <;>
    cases x.getLsbD i <;> decide +revert

theorem default_nan_canonical (p : FpPrec) (a b : BitVec 64)
    (ha : fpClassify p a = .qnan ∨ fpClassify p a = .snan) :
    (fpAdd p true a b).1 = p.defaultNan ∧
    (fpSub p true a b).1 = p.defaultNan ∧
    (fpMul p true a b).1 = p.defaultNan ∧
    (fpDiv p true a b).1 = p.defaultNan := by
  cases ha with
  | inl h =>
    simp [fpAdd, fpSub, fpMul, fpDiv, fpFlushInput, fpPropagateNan2, h]
  | inr h =>
    simp [fpAdd, fpSub, fpMul, fpDiv, fpFlushInput, fpPropagateNan2, h]

theorem neon_64_write_zeroes_upper (s : ArchState) (rd : VecIdx) (val : BitVec 128) :
    BitVec.extractLsb' 64 64 (readVreg (writeNeon s false rd val) rd) = 0#64 := by
  simp [writeNeon, readVreg, writeVreg, neonMask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
  have h1 : (0xffffffffffffffff#128).getLsbD (64 + i) = false := by
    rw [BitVec.getLsbD_ofNat]
    simp [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : 0xffffffffffffffff < 2 ^ (64 + i) := by
      calc 0xffffffffffffffff < 2 ^ 64 := by decide
      _ ≤ 2 ^ (64 + i) := Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv : 0xffffffffffffffff / 2 ^ (64 + i) = 0 := Nat.div_eq_of_lt hlt
    simp [hdiv]
  simp [h1]

private theorem mask_bit_lo (w m i : Nat) (hi : i < w) :
    (BitVec.ofNat w (2 ^ m - 1)).getLsbD i = decide (i < m) := by
  rw [BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  exact Nat.testBit_two_pow_sub_one m i

private theorem getLsbD_d2_mask (i : Nat) (hi : i < 128) :
    VecShape.d2.elemMask128.getLsbD i = decide (i < 64) := by
  simpa [VecShape.elemMask128, VecShape.elemMask64, VecShape.elemBits,
    show (2 ^ 64 - 1 : Nat) = 0xffffffffffffffff by decide] using
    mask_bit_lo 128 64 i hi

private theorem getLsbD_d2_mask64 (i : Nat) (hi : i < 64) :
    VecShape.d2.elemMask64.getLsbD i = true := by
  have := mask_bit_lo 64 64 i hi
  simpa [VecShape.elemMask64, VecShape.elemBits, hi,
    show (2 ^ 64 - 1 : Nat) = 0xffffffffffffffff by decide] using this

private theorem getLsbD_s4_mask (i : Nat) (hi : i < 128) :
    VecShape.s4.elemMask128.getLsbD i = decide (i < 32) := by
  simpa [VecShape.elemMask128, VecShape.elemMask64, VecShape.elemBits,
    show (2 ^ 32 - 1 : Nat) = 0xffffffff by decide] using
    mask_bit_lo 128 32 i hi

private theorem getLsbD_s4_mask64 (i : Nat) (hi : i < 64) :
    VecShape.s4.elemMask64.getLsbD i = decide (i < 32) := by
  simpa [VecShape.elemMask64, VecShape.elemBits,
    show (2 ^ 32 - 1 : Nat) = 0xffffffff by decide] using
    mask_bit_lo 64 32 i hi

private theorem getLsbD_b8_mask (i : Nat) (hi : i < 128) :
    VecShape.b8.elemMask128.getLsbD i = decide (i < 8) := by
  simpa [VecShape.elemMask128, VecShape.elemMask64, VecShape.elemBits,
    show (2 ^ 8 - 1 : Nat) = 0xff by decide] using
    mask_bit_lo 128 8 i hi

private theorem getLsbD_b8_mask64 (i : Nat) (hi : i < 64) :
    VecShape.b8.elemMask64.getLsbD i = decide (i < 8) := by
  simpa [VecShape.elemMask64, VecShape.elemBits,
    show (2 ^ 8 - 1 : Nat) = 0xff by decide] using
    mask_bit_lo 64 8 i hi

theorem getLane_setLane_same :
    (∀ (v : BitVec 128) (val : BitVec 64), getLane .d2 (setLane .d2 v 0 val) 0 = val) ∧
    (∀ (v : BitVec 128) (val : BitVec 64), getLane .d2 (setLane .d2 v 1 val) 1 = val) ∧
    (∀ (v : BitVec 128) (val : BitVec 64), getLane .s4 (setLane .s4 v 2 val) 2 = val &&& 0xffffffff#64) ∧
    (∀ (v : BitVec 128) (val : BitVec 64), getLane .b8 (setLane .b8 v 3 val) 3 = val &&& 0xff#64) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v val
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold getLane setLane neonMask
    simp only [VecShape.laneCount, VecShape.elemBits, VecShape.isQ, ite_true,
      show 0 < 2 by decide, show 0 * 64 = 0 by decide, BitVec.zeroExtend]
    simp [-BitVec.getLsbD_eq_getElem, getLsbD_d2_mask i (by omega), getLsbD_d2_mask64 i hi,
      hi, show i < 128 by omega]
  · intro v val
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold getLane setLane neonMask
    simp only [VecShape.laneCount, VecShape.elemBits, VecShape.isQ, ite_true,
      show 1 < 2 by decide, show 1 * 64 = 64 by decide, BitVec.zeroExtend]
    simp [-BitVec.getLsbD_eq_getElem, getLsbD_d2_mask i (by omega), getLsbD_d2_mask64 i hi,
      hi, show i < 128 by omega, show 64 + i < 128 by omega, show ¬(64 + i < 64) by omega]
  · intro v val
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold getLane setLane neonMask
    simp only [VecShape.laneCount, VecShape.elemBits, VecShape.isQ, ite_true,
      show 2 < 4 by decide, show 2 * 32 = 64 by decide, BitVec.zeroExtend]
    simp [-BitVec.getLsbD_eq_getElem, getLsbD_s4_mask i (by omega), getLsbD_s4_mask64 i hi,
      hi, show i < 128 by omega, show 64 + i < 128 by omega, show ¬(64 + i < 64) by omega]
    by_cases h32 : i < 32
    · have hm : (0xffffffff#64).getLsbD i = true := by
        simpa [VecShape.elemMask64, VecShape.elemBits, h32] using getLsbD_s4_mask64 i hi
      simp [h32, hm]
    · have hm : (0xffffffff#64).getLsbD i = false := by
        simpa [VecShape.elemMask64, VecShape.elemBits, h32] using getLsbD_s4_mask64 i hi
      simp [h32, hm]
  · intro v val
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold getLane setLane neonMask
    simp only [VecShape.laneCount, VecShape.elemBits, VecShape.isQ, Bool.false_eq_true, ite_false,
      show 3 < 8 by decide, show 3 * 8 = 24 by decide, BitVec.zeroExtend]
    simp [-BitVec.getLsbD_eq_getElem, getLsbD_b8_mask i (by omega), getLsbD_b8_mask64 i hi,
      hi, show i < 128 by omega, show 24 + i < 128 by omega, show ¬(24 + i < 24) by omega]
    by_cases h8 : i < 8
    · have hm : (0xff#64).getLsbD i = true := by
        simpa [VecShape.elemMask64, VecShape.elemBits, h8] using getLsbD_b8_mask64 i hi
      have hlo : (0xffffffffffffffff#128).getLsbD (24 + i) = true := by
        simpa [VecShape.elemMask128, VecShape.elemMask64, VecShape.elemBits,
          show 24 + i < 64 by omega] using getLsbD_d2_mask (24 + i) (by omega)
      simp [h8, hm, hlo]
    · have hm : (0xff#64).getLsbD i = false := by
        simpa [VecShape.elemMask64, VecShape.elemBits, h8] using getLsbD_b8_mask64 i hi
      simp [h8, hm]

theorem getLane_setLane_other (v : BitVec 128) (val : BitVec 64) :
    getLane .d2 (setLane .d2 v 0 val) 1 = getLane .d2 v 1 ∧
    getLane .d2 (setLane .d2 v 1 val) 0 = getLane .d2 v 0 := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold getLane setLane neonMask
    simp only [VecShape.laneCount, VecShape.elemBits, VecShape.isQ, ite_true,
      show 0 < 2 by decide, show 1 < 2 by decide,
      show 0 * 64 = 0 by decide, show 1 * 64 = 64 by decide, BitVec.zeroExtend]
    simp [-BitVec.getLsbD_eq_getElem, getLsbD_d2_mask (64 + i) (by omega),
      hi, show 64 + i < 128 by omega, show ¬(64 + i < 64) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold getLane setLane neonMask
    simp only [VecShape.laneCount, VecShape.elemBits, VecShape.isQ, ite_true,
      show 0 < 2 by decide, show 1 < 2 by decide,
      show 0 * 64 = 0 by decide, show 1 * 64 = 64 by decide, BitVec.zeroExtend]
    simp [hi, show i < 128 by omega]

theorem uqadd_saturates_at_max :
    uqaddV .b16 (dupGpr .b16 200#64) (dupGpr .b16 100#64) = dupGpr .b16 255#64 ∧
    uqaddV .h8 (dupGpr .h8 50000#64) (dupGpr .h8 30000#64) = dupGpr .h8 65535#64 := by
  decide

theorem sqadd_saturates_pos :
    sqaddV .b16 (dupGpr .b16 100#64) (dupGpr .b16 50#64) = dupGpr .b16 127#64 ∧
    sqaddV .h8 (dupGpr .h8 30000#64) (dupGpr .h8 10000#64) = dupGpr .h8 32767#64 := by
  decide

theorem sqadd_saturates_neg :
    sqaddV .b16 (dupGpr .b16 0x80#64) (dupGpr .b16 0x80#64) = dupGpr .b16 0x80#64 := by
  decide

theorem uqsub_saturates_at_zero :
    uqsubV .b16 (dupGpr .b16 5#64) (dupGpr .b16 10#64) = 0#128 ∧
    uqsubV .s4 (dupGpr .s4 1#64) (dupGpr .s4 99#64) = 0#128 := by
  decide

theorem bsl_all_ones_picks_src1 (vn vm : BitVec 128) :
    bslV true (BitVec.allOnes 128) vn vm = vn := by
  simp only [bslV, neonMask, ite_true]
  rw [BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.or_zero]

theorem bsl_all_zeros_picks_src2 (vn vm : BitVec 128) :
    bslV true 0#128 vn vm = vm := by
  simp only [bslV, neonMask, ite_true]
  rw [BitVec.zero_and, BitVec.not_zero, BitVec.allOnes_and, BitVec.zero_or]

theorem andV_self (isQ : Bool) (vn : BitVec 128) :
    andV isQ vn vn = neonMask isQ vn := by
  simp [andV]

theorem eorV_self_zero (isQ : Bool) (vn : BitVec 128) :
    eorV isQ vn vn = 0#128 := by
  simp [eorV, neonMask]

theorem pmullAux_zero_right (a : BitVec 128) :
    ∀ n acc, pmullAux a 0#64 n acc = acc
  | 0, acc => rfl
  | k + 1, acc => by
    simp [pmullAux, pmullAux_zero_right]

theorem pmull_zero_right (a : BitVec 64) :
    pmull a 0#64 = 0#128 := by
  simp [pmull, pmullAux_zero_right]

theorem pmull_one_right (a : BitVec 64) :
    pmull a 1#64 = BitVec.zeroExtend 128 a := by
  have hbit : ∀ j, j ≥ 1 → (1#64).getLsbD j = false := by
    intro j hj
    rw [BitVec.getLsbD_ofNat]
    by_cases hlt64 : j < 64
    · simp [hlt64]
      have hlt : 1 < 2 ^ j := by
        calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
      simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
    · simp [hlt64]
  have h : ∀ k acc, k ≥ 1 →
      pmullAux (BitVec.zeroExtend 128 a) 1#64 k acc = acc ^^^ BitVec.zeroExtend 128 a := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ k ih =>
      intro acc hk
      cases k with
      | zero => simp [pmullAux]
      | succ k' =>
        have hf : (1#64).getLsbD (k' + 1) = false := hbit (k' + 1) (by omega)
        simp only [pmullAux, hf, Bool.false_eq_true, ↓reduceIte]
        exact ih acc (by omega)
  simpa [pmull] using h 64 0#128 (by omega)

theorem pmullAux_zero_left (b : BitVec 64) :
    ∀ n acc, pmullAux 0#128 b n acc = acc
  | 0, acc => rfl
  | k + 1, acc => by
    simp [pmullAux, pmullAux_zero_left]

theorem pmull_zero_left (b : BitVec 64) :
    pmull 0#64 b = 0#128 := by
  simp [pmull, pmullAux_zero_left]

theorem ptrue_all_sets_vl_bits :
    ptrue 16 .b 31#5 = 0xffff#256 ∧
    ptrue 32 .b 31#5 = 0xffffffff#256 ∧
    ptrue 16 .s 31#5 = 0x1111#256 ∧
    ptrue 16 .d 31#5 = 0x0101#256 := by
  decide

theorem aese_zero_key_sbox :
    aese 0#128 0#128 = 0x63636363636363636363636363636363#128 ∧
    aesd (aese 0#128 0#128) 0#128 = 0#128 := by
  decide

theorem aesmc_aesimc_roundtrip_sample :
    aesimc (aesmc 0x00112233445566778899aabbccddeeff#128) =
      0x00112233445566778899aabbccddeeff#128 := by
  decide

theorem decode_encode_fcmp_sample :
    (encodeSimdFp (.fcmp .f32 1#5 2#5 false false)).bind decodeSimdFp =
      some (.fcmp .f32 1#5 2#5 false false) ∧
    (encodeSimdFp (.fcmp .f64 1#5 0#5 true true)).bind decodeSimdFp =
      some (.fcmp .f64 1#5 0#5 true true) ∧
    (encodeSimdFp (.fcmp .f16 3#5 4#5 false false)).bind decodeSimdFp =
      some (.fcmp .f16 3#5 4#5 false false) := by
  decide

theorem decode_encode_fp_arith_samples :
    (encodeSimdFp (.fadd .f32 0#5 1#5 2#5)).bind decodeSimdFp =
      some (.fadd .f32 0#5 1#5 2#5) ∧
    (encodeSimdFp (.fsub .f64 0#5 1#5 2#5)).bind decodeSimdFp =
      some (.fsub .f64 0#5 1#5 2#5) ∧
    (encodeSimdFp (.fmul .f16 0#5 1#5 2#5)).bind decodeSimdFp =
      some (.fmul .f16 0#5 1#5 2#5) ∧
    (encodeSimdFp (.fdiv .f32 0#5 1#5 2#5)).bind decodeSimdFp =
      some (.fdiv .f32 0#5 1#5 2#5) ∧
    (encodeSimdFp (.fnmul .f64 0#5 1#5 2#5)).bind decodeSimdFp =
      some (.fnmul .f64 0#5 1#5 2#5) ∧
    (encodeSimdFp (.fmovImm .f32 0#5 0x70#8)).bind decodeSimdFp =
      some (.fmovImm .f32 0#5 0x70#8) ∧
    (encodeSimdFp (.fmadd .f64 0#5 1#5 2#5 3#5)).bind decodeSimdFp =
      some (.fmadd .f64 0#5 1#5 2#5 3#5) := by
  decide

theorem decode_encode_neon_samples :
    (encodeSimdFp (.dupGpr .s4 0#5 1#5)).bind decodeSimdFp =
      some (.dupGpr .s4 0#5 1#5) ∧
    (encodeSimdFp (.addv .s4 0#5 1#5)).bind decodeSimdFp =
      some (.addv .s4 0#5 1#5) ∧
    (encodeSimdFp (.addV .b16 0#5 1#5 2#5)).bind decodeSimdFp =
      some (.addV .b16 0#5 1#5 2#5) ∧
    (encodeSimdFp (.bsl true 0#5 1#5 2#5)).bind decodeSimdFp =
      some (.bsl true 0#5 1#5 2#5) := by
  decide

theorem decode_encode_crypto_samples :
    (encodeSimdFp (.aese 0#5 1#5)).bind decodeSimdFp = some (.aese 0#5 1#5) ∧
    (encodeSimdFp (.aesd 0#5 1#5)).bind decodeSimdFp = some (.aesd 0#5 1#5) ∧
    (encodeSimdFp (.aesmc 0#5 1#5)).bind decodeSimdFp = some (.aesmc 0#5 1#5) ∧
    (encodeSimdFp (.aesimc 0#5 1#5)).bind decodeSimdFp = some (.aesimc 0#5 1#5) ∧
    (encodeSimdFp (.pmull false 0#5 1#5 2#5)).bind decodeSimdFp = some (.pmull false 0#5 1#5 2#5) ∧
    (encodeSimdFp (.pmull true 0#5 1#5 2#5)).bind decodeSimdFp = some (.pmull true 0#5 1#5 2#5) := by
  decide

theorem decode_encode_sve_samples :
    (encodeSimdFp (.ptrue .b 0#4 31#5)).bind decodeSimdFp = some (.ptrue .b 0#4 31#5) ∧
    (encodeSimdFp (.whilelt .s true 0#4 1#5 2#5)).bind decodeSimdFp = some (.whilelt .s true 0#4 1#5 2#5) ∧
    (encodeSimdFp (.addSve .d 1#3 0#5 2#5)).bind decodeSimdFp = some (.addSve .d 1#3 0#5 2#5) ∧
    (encodeSimdFp (.movSve .b 1#3 0#5 2#5)).bind decodeSimdFp = some (.movSve .b 1#3 0#5 2#5) := by
  decide

theorem fpAdd_large_exp_diff_exact :
    (fpAdd .f64 false 0x3ff0000000000000#64 0x2b2eff2ed18e8b0b#64).1 = 0x3ff0000000000000#64 ∧
    (fpAdd .f64 false 0x2b2eff2ed18e8b0b#64 0x3ff0000000000000#64).1 = 0x3ff0000000000000#64 ∧
    (fpAdd .f64 false 0x3ff0000000000000#64 0x0000000000000001#64).1 = 0x3ff0000000000000#64 ∧
    (fpAdd .f64 false 0x3ff0000000000000#64 0x8000000000000001#64).1 = 0x3ff0000000000000#64 := by
  decide

theorem fpMadd_large_exp_diff_and_bitlen_exact :
    (fpMadd .f64 false 0x3ff0000000000000#64 0x2b2eff2ed18e8b0b#64 0x3ff0000000000000#64).1 = 0x3ff0000000000000#64 ∧
    (fpMadd .f64 false 0x2b2eff2ed18e8b0b#64 0x3ff0000000000000#64 0x3ff0000000000000#64).1 = 0x3ff0000000000000#64 ∧
    (fpMadd .f64 false 0x3ff0000000000000#64 0x4d30000000000000#64 0x3ff0000000000000#64).1 = 0x4d30000000000000#64 ∧
    (fpMadd .f64 false 0x3ff0000000000000#64 0x4ef0000000000000#64 0x3ff0000000000001#64).1 = 0x4ef0000000000001#64 ∧
    (fpMadd .f64 false 0x3ff0000000000000#64 0x4f40000000000000#64 0x3ff0000000000000#64).1 = 0x4f40000000000000#64 := by
  decide

theorem fpMadd_qnan_inf_zero_sets_ioc :
    fpMadd .f64 false 0x7ff8000000001234#64 0x7ff0000000000000#64 0x0#64 =
      (0x7ff8000000000000#64, { ioc := true }) := by
  decide

theorem decodeSimdFp_rm0_rm16_byte_ops :
    decodeSimdFp 0x4e000020#32 = some (.tbl true 0#5 1#5 0#5) ∧
    decodeSimdFp 0x4e100020#32 = some (.tbl true 0#5 1#5 16#5) ∧
    decodeSimdFp 0x4e001020#32 = some (.tbx true 0#5 1#5 0#5) ∧
    decodeSimdFp 0x0e101020#32 = some (.tbx false 0#5 1#5 16#5) ∧
    decodeSimdFp 0x4e001820#32 = some (.uzp1 .b16 0#5 1#5 0#5) ∧
    decodeSimdFp 0x4e105820#32 = some (.uzp2 .b16 0#5 1#5 16#5) ∧
    decodeSimdFp 0x4e002820#32 = some (.trn1 .b16 0#5 1#5 0#5) ∧
    decodeSimdFp 0x4e106820#32 = some (.trn2 .b16 0#5 1#5 16#5) ∧
    decodeSimdFp 0x4e003820#32 = some (.zip1 .b16 0#5 1#5 0#5) ∧
    decodeSimdFp 0x4e107820#32 = some (.zip2 .b16 0#5 1#5 16#5) := by
  decide

theorem decodeSimdFp_rejects_reserved_and_noncanonical :
    decodeSimdFp 0x4ee00820#32 = none ∧
    decodeSimdFp 0x6ea00820#32 = none ∧
    decodeSimdFp 0x4e601820#32 = none ∧
    decodeSimdFp 0x4ef1b820#32 = none ∧
    decodeSimdFp 0x0eb1b820#32 = none ∧
    decodeSimdFp 0x4ef0a820#32 = none ∧
    decodeSimdFp 0x6ef0a820#32 = none ∧
    decodeSimdFp 0x6ef1a820#32 = none ∧
    decodeSimdFp 0x4ef1a820#32 = none ∧
    decodeSimdFp 0x4ee29c20#32 = none ∧
    decodeSimdFp 0x0e083c20#32 = none ∧
    decodeSimdFp 0x4e043c20#32 = none ∧
    decodeSimdFp 0x4e013c20#32 = none ∧
    decodeSimdFp 0x4e082c20#32 = none ∧
    decodeSimdFp 0x0e042c20#32 = none ∧
    decodeSimdFp 0x2e024020#32 = none ∧
    decodeSimdFp 0x2e027820#32 = none ∧
    decodeSimdFp 0x4e060c20#32 = none ∧
    decodeSimdFp 0x6e1e3c20#32 = none ∧
    decodeSimdFp 0x1e7f2008#32 = none ∧
    decodeSimdFp 0x1e652018#32 = none := by
  decide

theorem whilelt_sets_nzcv_flags :
    predTestFlags 16 .s (whilelt 16 .s true 0#64 4#64) =
      { n := true, z := false, c := false, v := false } ∧
    predTestFlags 16 .s (whilelt 16 .s true 4#64 4#64) =
      { n := false, z := true, c := true, v := false } ∧
    predTestFlags 16 .s (whilelt 16 .s true 0#64 2#64) =
      { n := true, z := false, c := true, v := false } := by
  decide

end Arm64
