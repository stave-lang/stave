import A64Leaf.Map
import A64Leaf.Sym
import Leaf.Arith
import Leaf.ArithRefute

set_option autoImplicit false

namespace A64Leaf

structure CheckConfig where
  maxBlockSteps : Nat := 1024
  maxEdgeSteps : Nat := 64
  maxExprNodes : Nat := 4096
  maxSplits : Nat := 128
  deriving DecidableEq, Repr, Inhabited

def exprSize : SymExpr → Nat
  | .const _ | .var _ => 1
  | .bin _ _ a b => 1 + exprSize a + exprSize b
  | .un _ _ a => 1 + exprSize a
  | .extr _ a b _ => 1 + exprSize a + exprSize b
  | .ite c t f => 1 + condSize c + exprSize t + exprSize f
  | .load _ _ _ _ a => 1 + exprSize a
where
  condSize : SymCond → Nat
    | .tt | .ff => 1
    | .cmp _ _ a b | .addOv _ a b | .subOv _ a b
    | .addCarry _ a b | .subNoBorrow _ a b | .mulOv _ _ a b =>
      1 + exprSize a + exprSize b
    | .bit _ e _ => 1 + exprSize e
    | .not c => 1 + condSize c
    | .and a b | .or a b => 1 + condSize a + condSize b

def a64ShiftExpr (wd : A64.Width) (kind : A64.ShiftKind) (v : SymExpr) (amt : Nat) : SymExpr :=
  let k := match wd with | .w => amt % 32 | .x => amt % 64
  if k == 0 then
    match wd with
    | .w => .un (.zext 32) .x v
    | .x => v
  else
    let binOp := match kind with
      | .lsl => SymBin.lsl
      | .lsr => SymBin.lsr
      | .asr => SymBin.asr
      | .ror => SymBin.ror
    .bin binOp wd v (.const (BitVec.ofNat 64 k))

def a64ExtExpr (v : SymExpr) (ext : A64.ExtendKind) (shift : Nat) : SymExpr :=
  let base := match ext with
    | .uxtb => .un (.zext 8) .x v
    | .uxth => .un (.zext 16) .x v
    | .uxtw => .un (.zext 32) .x v
    | .uxtx => v
    | .sxtb => .un (.sext 8) .x v
    | .sxth => .un (.sext 16) .x v
    | .sxtw => .un (.sext 32) .x v
    | .sxtx => v
  if shift == 0 then base else .bin .lsl .x base (.const (BitVec.ofNat 64 shift))

def evalBitOpSym (op : A64.BitOp) (wd : A64.Width) (v : SymExpr) : Option SymExpr :=
  match op, wd with
  | .rev64, .w => none
  | .rev16, _ => some (.un .rev16 wd v)
  | .rev32, _ => some (.un .rev32 wd v)
  | .rev64, .x => some (.un .rev64 .x v)
  | .rbit, _ => some (.un .rbit wd v)
  | .clz, _ => some (.un .clz wd v)

def evalLogicSym (op : A64.LogicOp) (wd : A64.Width) (a b : SymExpr) : SymExpr × Option SymFlags :=
  let raw := match op with
    | .and_ | .ands => .bin .and wd a b
    | .orr => .bin .or wd a b
    | .eor => .bin .xor wd a b
    | .bic | .bics => .bin .and wd a (.un .not wd b)
    | .orn => .bin .or wd a (.un .not wd b)
    | .eon => .bin .xor wd a (.un .not wd b)
  let fl := if op.setsFlags then some (mkLogicFlags wd raw) else none
  (raw, fl)

def evalAddSubSym (op : A64.AddSubOp) (wd : A64.Width) (a b : SymExpr) : SymExpr × Option SymFlags :=
  match op with
  | .add => (.bin .add wd a b, none)
  | .adds => (.bin .add wd a b, some (mkAddFlags wd a b))
  | .sub => (.bin .sub wd a b, none)
  | .subs => (.bin .sub wd a b, some (mkSubFlags wd a b))

def symAddrOffset (base : SymExpr) (off : BitVec 64) : SymExpr :=
  simpConst (.bin .add .x base (.const off))

def isConstSpDelta (spExpr : SymExpr) (spVarId : Nat) : Option Int :=
  match simpConst spExpr with
  | .var id => if id == spVarId then some 0 else none
  | .bin .add .x (.var id) (.const c) => if id == spVarId then some c.toInt else none
  | .bin .sub .x (.var id) (.const c) => if id == spVarId then some (-c.toInt) else none
  | _ => none

def frameAddrRel (fm : FrameMode) (spVarId fpVarId : Nat) (addr : SymExpr) : Option Int :=
  match fm with
  | .frameless => none
  | .leafFrame _ =>
    match simpConst addr with
    | .var id =>
      if id == spVarId then some 0
      else if id == fpVarId then some (-16)
      else none
    | .bin .add .x (.var id) (.const c) =>
      if id == spVarId then some c.toInt
      else if id == fpVarId then some (-16 + c.toInt)
      else none
    | .bin .sub .x (.var id) (.const c) =>
      if id == spVarId then some (-c.toInt)
      else if id == fpVarId then some (-16 - c.toInt)
      else none
    | _ => none

def spDeltaWithFp (fm : FrameMode) (spVarId fpVarId : Nat) (spExpr : SymExpr) : Option Int :=
  match fm with
  | .frameless => isConstSpDelta spExpr spVarId
  | .leafFrame _ => frameAddrRel fm spVarId fpVarId spExpr

def classifyAddr (fm : FrameMode) (spVarId : Nat) (fpVarId : Nat)
    (addr : SymExpr) (nbytes : Nat) : Option SymSpace :=
  match fm with
  | .frameless => some .irMem
  | .leafFrame locals =>
    match frameAddrRel fm spVarId fpVarId addr with
    | none => some .irMem
    | some rel =>
      let lo : Int := -(16 + locals : Nat)
      let hi : Int := -16
      if decide (lo ≤ rel) && decide (rel + (nbytes : Int) ≤ hi) then some .frame
      else none

def touchesSavedFpLr (fm : FrameMode) (spVarId fpVarId : Nat)
    (addr : SymExpr) (nbytes : Nat) : Bool :=
  match fm with
  | .frameless => false
  | .leafFrame _ =>
    match frameAddrRel fm spVarId fpVarId addr with
    | none => false
    | some rel =>
      let lo : Int := -16
      let hi : Int := 0
      decide (nbytes > 0) && !(decide (rel + (nbytes : Int) ≤ lo) || decide (hi ≤ rel))

def isSpBased (spVarId : Nat) (base : A64.Reg) (ss : SymState) : Bool :=
  if base == A64.Reg.sp then true
  else
    match isConstSpDelta (ss.readGprSp base .x) spVarId with
    | some _ => true
    | none => false

def symEvalAddr (ss : SymState) (mw : A64.MemWidth) (addr : A64.AddrMode)
    : Except Refusal (SymExpr × Option (A64.Reg × SymExpr)) :=
  match addr with
  | .unsignedOff base imm12 =>
    let bv := ss.readGprSp base .x
    let off := (imm12.setWidth 64) <<< mw.scale
    .ok (symAddrOffset bv off, none)
  | .unscaledOff base imm9 =>
    let bv := ss.readGprSp base .x
    let off := imm9.signExtend 64
    .ok (symAddrOffset bv off, none)
  | .preIdx base imm9 =>
    let bv := ss.readGprSp base .x
    let eff := symAddrOffset bv (imm9.signExtend 64)
    .ok (eff, some (base, eff))
  | .postIdx base imm9 =>
    let bv := ss.readGprSp base .x
    let wb := symAddrOffset bv (imm9.signExtend 64)
    .ok (bv, some (base, wb))
  | .regOff base idx ext scaled =>
    let bv := ss.readGprSp base .x
    let off := a64ExtExpr (ss.readGpr idx .x) ext (if scaled then mw.scale else 0)
    .ok (simpConst (.bin .add .x bv off), none)

def symEvalPairAddr (ss : SymState) (wd : A64.Width) (addr : A64.PairAddrMode)
    : SymExpr × Option (A64.Reg × SymExpr) :=
  let scale := match wd with | .w => 2 | .x => 3
  match addr with
  | .off base imm7 =>
    let bv := ss.readGprSp base .x
    (symAddrOffset bv (imm7.signExtend 64 <<< scale), none)
  | .preIdx base imm7 =>
    let bv := ss.readGprSp base .x
    let eff := symAddrOffset bv (imm7.signExtend 64 <<< scale)
    (eff, some (base, eff))
  | .postIdx base imm7 =>
    let bv := ss.readGprSp base .x
    let wb := symAddrOffset bv (imm7.signExtend 64 <<< scale)
    (bv, some (base, wb))

def symApplyWb (ss : SymState) (wb : Option (A64.Reg × SymExpr)) : SymState :=
  match wb with
  | some (base, v) => ss.writeGprSp base .x v
  | none => ss

def wbHasAlias (rt : A64.Reg) (wb : Option (A64.Reg × SymExpr)) : Bool :=
  match wb with
  | some (base, _) => base != A64.Reg.sp && rt == base
  | none => false

def lookupFrameLoad (fm : FrameMode) (spVarId fpVarId : Nat)
    (writes : List SymWrite) (addr : SymExpr) (mw : A64.MemWidth)
    (signed : Bool) (wd : A64.Width) : Option SymExpr :=
  match frameAddrRel fm spVarId fpVarId addr with
  | none => none
  | some ra =>
    let rec go : List SymWrite → Option SymExpr
      | [] => none
      | w :: ws =>
        if w.space != .frame then go ws
        else
          match frameAddrRel fm spVarId fpVarId w.addr with
          | none => none
          | some rw =>
            if ra == rw && mw == w.mw then
              let bits := mw.bytes * 8
              let ext := if signed then SymUn.sext bits else SymUn.zext bits
              some (simpConst (.un ext wd w.val))
            else if ra + (mw.bytes : Int) ≤ rw || rw + (w.mw.bytes : Int) ≤ ra then
              go ws
            else none
    go writes

def atOrAboveSp (fm : FrameMode) (spVarId fpVarId : Nat) (sp addr : SymExpr) : Bool :=
  match fm with
  | .frameless => false
  | .leafFrame locals =>
    match frameAddrRel fm spVarId fpVarId sp, frameAddrRel fm spVarId fpVarId addr with
    | some d, some rel => decide (-((16 + locals : Nat) : Int) ≤ d) && decide (d ≤ rel)
    | _, _ => false

def symFrameSpace (fm : FrameMode) (spVarId fpVarId : Nat)
    (pc : BitVec 64) (ss : SymState) (base : A64.Reg) (addr : SymExpr) (nbytes : Nat)
    : Except Refusal SymSpace :=
  if base == A64.Reg.sp then
    match spDeltaWithFp fm spVarId fpVarId ss.sp with
    | none => .error (.badSp pc "non-constant sp delta at memory access")
    | some d =>
      if d % 16 != 0 then .error (.badSp pc "sp not 16-byte aligned")
      else
        if touchesSavedFpLr fm spVarId fpVarId addr nbytes then
          .error (.badSp pc "access touches saved x29/x30")
        else
          match classifyAddr fm spVarId fpVarId addr nbytes with
          | some sp => .ok sp
          | none => .error (.badSp pc "sp access outside locals")
  else
    if touchesSavedFpLr fm spVarId fpVarId addr nbytes then
      .error (.badSp pc "access touches saved x29/x30")
    else
      match classifyAddr fm spVarId fpVarId addr nbytes with
      | some sp => .ok sp
      | none => .error (.badSp pc "frame access outside locals")

def symFrameAddrCheck (fm : FrameMode) (spVarId fpVarId : Nat)
    (pc : BitVec 64) (ss : SymState) (base : A64.Reg) (addr : SymExpr) (nbytes : Nat)
    : Except Refusal SymSpace :=
  match symFrameSpace fm spVarId fpVarId pc ss base addr nbytes with
  | .error e => .error e
  | .ok .irMem => .ok .irMem
  | .ok .frame =>
    if atOrAboveSp fm spVarId fpVarId ss.sp addr then .ok .frame
    else .error (.badSp pc "frame access below sp")

inductive SymA64Step where
  | next (s : SymState)
  | branch (cond : SymCond) (takenPc fallPc : BitVec 64) (s : SymState)
  | jump (target : BitVec 64) (s : SymState)
  | ret (s : SymState)

def symStepA64 (fm : FrameMode) (spVarId fpVarId : Nat) (initRegs : Fin 31 → SymExpr) (ss : SymState)
    (word : BitVec 32) (instr : A64.Instr) : Except Refusal SymA64Step :=
  if !isLeafA64Instr instr then
    .error (.unsupportedA64 ss.pc instr)
  else
    match instr with
    | .hint .nop => .ok (.next ss.advance)
    | .movWide op wd rd imm16 hw =>
      let sh := hw.toNat * 16
      let shifted := imm16.setWidth 64 <<< sh
      let res := match op with
        | .movz => .const (A64.State.maskWidth wd shifted)
        | .movn => .const (A64.State.maskWidth wd (~~~shifted))
        | .movk =>
          let mask := ~~~(0xffff#64 <<< sh)
          simpConst (.bin .or wd (.bin .and wd (ss.readGpr rd wd) (.const mask)) (.const shifted))
      .ok (.next (ss.writeGpr rd wd res).advance)
    | .addSubImm op wd rd rn imm12 sh =>
      let a := ss.readGprSp rn wd
      let b := SymExpr.const (if sh then imm12.setWidth 64 <<< 12 else imm12.setWidth 64)
      let (res, fl) := evalAddSubSym op wd a b
      let s1 := if op.setsFlags then ss.writeGpr rd wd (simpConst res) else ss.writeGprSp rd wd (simpConst res)
      let s2 := match fl with | some f => { s1 with flags := f } | none => s1
      .ok (.next s2.advance)
    | .addSubReg op wd rd rn rm shift imm6 =>
      let a := ss.readGpr rn wd
      let b := a64ShiftExpr wd shift (ss.readGpr rm wd) imm6.toNat
      let (res, fl) := evalAddSubSym op wd a b
      let s1 := ss.writeGpr rd wd (simpConst res)
      let s2 := match fl with | some f => { s1 with flags := f } | none => s1
      .ok (.next s2.advance)
    | .addSubExt op wd rd rn rm ext imm3 =>
      let a := ss.readGprSp rn wd
      let b := a64ExtExpr (ss.readGpr rm wd) ext imm3.toNat
      let (res, fl) := evalAddSubSym op wd a b
      let s1 := if op.setsFlags then ss.writeGpr rd wd (simpConst res) else ss.writeGprSp rd wd (simpConst res)
      let s2 := match fl with | some f => { s1 with flags := f } | none => s1
      .ok (.next s2.advance)
    | .logicImm op wd rd rn n immr imms =>
      match A64.decodeBitMasks n imms immr true wd with
      | none => .error (.decodeFailed ss.pc word)
      | some (wmask, _) =>
        let (res, fl) := evalLogicSym op wd (ss.readGpr rn wd) (.const wmask)
        let s1 := if op.setsFlags then ss.writeGpr rd wd (simpConst res) else ss.writeGprSp rd wd (simpConst res)
        let s2 := match fl with | some f => { s1 with flags := f } | none => s1
        .ok (.next s2.advance)
    | .logicReg op wd rd rn rm shift imm6 =>
      let a := ss.readGpr rn wd
      let b := a64ShiftExpr wd shift (ss.readGpr rm wd) imm6.toNat
      let (res, fl) := evalLogicSym op wd a b
      let s1 := ss.writeGpr rd wd (simpConst res)
      let s2 := match fl with | some f => { s1 with flags := f } | none => s1
      .ok (.next s2.advance)
    | .bitfield op wd rd rn n immr imms =>
      if wd == .w && (immr.getLsbD 5 || imms.getLsbD 5) then
        .error (.decodeFailed ss.pc word)
      else
        match A64.decodeBitMasks n imms immr false wd with
        | none => .error (.decodeFailed ss.pc word)
        | some (wmask, tmask) =>
          let src := ss.readGpr rn wd
          let bits := wd.bits
          let ir := immr.toNat
          let is := imms.toNat
          let fullMask := A64.State.maskWidth wd (~~~0#64)
          let lowMask (k : Nat) := A64.State.maskWidth wd (if k ≥ 64 then ~~~0#64 else (1#64 <<< k) - 1#64)
          let zextM := lowMask (is + 1)
          let lsrM := A64.State.maskWidth wd (fullMask >>> ir)
          let lslM := A64.State.maskWidth wd (fullMask <<< (bits - ir))
          let res :=
            if op == .ubfm && ir == 0 && wmask == zextM && tmask == zextM then
              simpConst (.un (.zext (is + 1)) wd src)
            else if op == .sbfm && ir == 0 && wmask == zextM && tmask == zextM then
              simpConst (.un (.sext (is + 1)) wd src)
            else if op == .ubfm && is + 1 == bits && wmask == fullMask && tmask == lsrM && ir < bits then
              simpConst (.bin .lsr wd src (.const (BitVec.ofNat 64 ir)))
            else if op == .sbfm && is + 1 == bits && wmask == fullMask && tmask == lsrM && ir < bits then
              simpConst (.bin .asr wd src (.const (BitVec.ofNat 64 ir)))
            else if op == .ubfm && is + 1 == ir && wmask == lslM && tmask == fullMask && 0 < ir && ir < bits then
              simpConst (.bin .lsl wd src (.const (BitVec.ofNat 64 (bits - ir))))
            else
              let dst := match op with | .bfm => ss.readGpr rd wd | _ => .const 0#64
              let rorSrc := a64ShiftExpr wd .ror src ir
              let bot := .bin .or wd (.bin .and wd dst (.const (~~~wmask))) (.bin .and wd rorSrc (.const wmask))
              match op with
              | .ubfm => simpConst (.bin .and wd bot (.const tmask))
              | .bfm => simpConst (.bin .or wd (.bin .and wd dst (.const (~~~tmask))) (.bin .and wd bot (.const tmask)))
              | .sbfm =>
                let top := .ite (.bit wd src is) (.const fullMask) (.const 0#64)
                simpConst (.bin .or wd (.bin .and wd top (.const (~~~tmask))) (.bin .and wd bot (.const tmask)))
          .ok (.next (ss.writeGpr rd wd res).advance)
    | .extr wd rd rn rm _ imms =>
      let res := simpConst (.extr wd (ss.readGpr rn wd) (ss.readGpr rm wd) imms.toNat)
      .ok (.next (ss.writeGpr rd wd res).advance)
    | .shiftReg op wd rd rn rm =>
      let binOp := match op with
        | .lsl => SymBin.lsl
        | .lsr => SymBin.lsr
        | .asr => SymBin.asr
        | .ror => SymBin.ror
      let res := simpConst (.bin binOp wd (ss.readGpr rn wd) (ss.readGpr rm wd))
      .ok (.next (ss.writeGpr rd wd res).advance)
    | .madd wd rd rn rm ra =>
      let res := simpConst (.bin .add wd (ss.readGpr ra wd) (.bin .mul wd (ss.readGpr rn wd) (ss.readGpr rm wd)))
      .ok (.next (ss.writeGpr rd wd res).advance)
    | .msub wd rd rn rm ra =>
      let res := simpConst (.bin .sub wd (ss.readGpr ra wd) (.bin .mul wd (ss.readGpr rn wd) (ss.readGpr rm wd)))
      .ok (.next (ss.writeGpr rd wd res).advance)
    | .smaddl rd rn rm ra =>
      let a := .un (.sext 32) .x (ss.readGpr rn .w)
      let b := .un (.sext 32) .x (ss.readGpr rm .w)
      let res := simpConst (.bin .add .x (ss.readGpr ra .x) (.bin .mul .x a b))
      .ok (.next (ss.writeGpr rd .x res).advance)
    | .smsubl rd rn rm ra =>
      let a := .un (.sext 32) .x (ss.readGpr rn .w)
      let b := .un (.sext 32) .x (ss.readGpr rm .w)
      let res := simpConst (.bin .sub .x (ss.readGpr ra .x) (.bin .mul .x a b))
      .ok (.next (ss.writeGpr rd .x res).advance)
    | .umaddl rd rn rm ra =>
      let a := .un (.zext 32) .x (ss.readGpr rn .w)
      let b := .un (.zext 32) .x (ss.readGpr rm .w)
      let res := simpConst (.bin .add .x (ss.readGpr ra .x) (.bin .mul .x a b))
      .ok (.next (ss.writeGpr rd .x res).advance)
    | .umsubl rd rn rm ra =>
      let a := .un (.zext 32) .x (ss.readGpr rn .w)
      let b := .un (.zext 32) .x (ss.readGpr rm .w)
      let res := simpConst (.bin .sub .x (ss.readGpr ra .x) (.bin .mul .x a b))
      .ok (.next (ss.writeGpr rd .x res).advance)
    | .smulh rd rn rm =>
      let res := simpConst (.bin .smulh .x (ss.readGpr rn .x) (ss.readGpr rm .x))
      .ok (.next (ss.writeGpr rd .x res).advance)
    | .umulh rd rn rm =>
      let res := simpConst (.bin .umulh .x (ss.readGpr rn .x) (ss.readGpr rm .x))
      .ok (.next (ss.writeGpr rd .x res).advance)
    | .udiv wd rd rn rm =>
      let res := simpConst (.bin .udiv wd (ss.readGpr rn wd) (ss.readGpr rm wd))
      .ok (.next (ss.writeGpr rd wd res).advance)
    | .sdiv wd rd rn rm =>
      let res := simpConst (.bin .sdiv wd (ss.readGpr rn wd) (ss.readGpr rm wd))
      .ok (.next (ss.writeGpr rd wd res).advance)
    | .bitOp op wd rd rn =>
      match evalBitOpSym op wd (ss.readGpr rn wd) with
      | none => .error (.decodeFailed ss.pc word)
      | some res => .ok (.next (ss.writeGpr rd wd (simpConst res)).advance)
    | .condSel op wd rd rn rm cond =>
      let c := normCond (simpNot (simpNot (mkCondExpr cond ss.flags)))
      let a := ss.readGpr rn wd
      let b := ss.readGpr rm wd
      let els := match op with
        | .csel => b
        | .csinc => simpConst (.bin .add wd b (.const 1#64))
        | .csinv => simpConst (.un .not wd b)
        | .csneg => simpConst (.un .neg wd b)
      let res := .ite c a els
      .ok (.next (ss.writeGpr rd wd res).advance)
    | .condCmpReg isSub wd rn rm nzcv cond =>
      let c := normCond (mkCondExpr cond ss.flags)
      let a := ss.readGpr rn wd
      let b := ss.readGpr rm wd
      let tf := if isSub then mkSubFlags wd a b else mkAddFlags wd a b
      let ff : SymFlags := {
        n := if nzcv.getLsbD 3 then SymCond.tt else SymCond.ff
        z := if nzcv.getLsbD 2 then SymCond.tt else SymCond.ff
        c := if nzcv.getLsbD 1 then SymCond.tt else SymCond.ff
        v := if nzcv.getLsbD 0 then SymCond.tt else SymCond.ff
      }
      let fl : SymFlags := {
        n := simpOr (simpAnd c tf.n) (simpAnd (simpNot c) ff.n)
        z := simpOr (simpAnd c tf.z) (simpAnd (simpNot c) ff.z)
        c := simpOr (simpAnd c tf.c) (simpAnd (simpNot c) ff.c)
        v := simpOr (simpAnd c tf.v) (simpAnd (simpNot c) ff.v)
      }
      .ok (.next { ss with flags := fl }.advance)
    | .condCmpImm isSub wd rn imm5 nzcv cond =>
      let c := normCond (mkCondExpr cond ss.flags)
      let a := ss.readGpr rn wd
      let b := SymExpr.const (imm5.setWidth 64)
      let tf := if isSub then mkSubFlags wd a b else mkAddFlags wd a b
      let ff : SymFlags := {
        n := if nzcv.getLsbD 3 then SymCond.tt else SymCond.ff
        z := if nzcv.getLsbD 2 then SymCond.tt else SymCond.ff
        c := if nzcv.getLsbD 1 then SymCond.tt else SymCond.ff
        v := if nzcv.getLsbD 0 then SymCond.tt else SymCond.ff
      }
      let fl : SymFlags := {
        n := simpOr (simpAnd c tf.n) (simpAnd (simpNot c) ff.n)
        z := simpOr (simpAnd c tf.z) (simpAnd (simpNot c) ff.z)
        c := simpOr (simpAnd c tf.c) (simpAnd (simpNot c) ff.c)
        v := simpOr (simpAnd c tf.v) (simpAnd (simpNot c) ff.v)
      }
      .ok (.next { ss with flags := fl }.advance)
    | .b imm26 =>
      let target := ss.pc + (imm26.signExtend 64 <<< 2)
      .ok (.jump target { ss with pc := target, steps := ss.steps + 1 })
    | .bCond cond imm19 =>
      let target := ss.pc + (imm19.signExtend 64 <<< 2)
      let c := normCond (mkCondExpr cond ss.flags)
      .ok (.branch c target (ss.pc + 4#64) { ss with steps := ss.steps + 1 })
    | .cbz wd rt imm19 =>
      let target := ss.pc + (imm19.signExtend 64 <<< 2)
      let c := SymCond.cmp .eq wd (ss.readGpr rt wd) (.const 0#64)
      .ok (.branch c target (ss.pc + 4#64) { ss with steps := ss.steps + 1 })
    | .cbnz wd rt imm19 =>
      let target := ss.pc + (imm19.signExtend 64 <<< 2)
      let c := SymCond.cmp .ne wd (ss.readGpr rt wd) (.const 0#64)
      .ok (.branch c target (ss.pc + 4#64) { ss with steps := ss.steps + 1 })
    | .tbz rt b imm14 =>
      let target := ss.pc + (imm14.signExtend 64 <<< 2)
      let c := SymCond.not (.bit .x (ss.readGpr rt .x) b.toNat)
      .ok (.branch c target (ss.pc + 4#64) { ss with steps := ss.steps + 1 })
    | .tbnz rt b imm14 =>
      let target := ss.pc + (imm14.signExtend 64 <<< 2)
      let c := SymCond.bit .x (ss.readGpr rt .x) b.toNat
      .ok (.branch c target (ss.pc + 4#64) { ss with steps := ss.steps + 1 })
    | .ret rn =>
      if rn == A64.Reg.lr then
        .ok (.ret { ss with steps := ss.steps + 1 })
      else .error (.badRetReg ss.pc rn)
    | .ldr mw rt addr =>
      match symEvalAddr ss mw addr with
      | .error e => .error e
      | .ok (eff, wb) =>
        if wbHasAlias rt wb then .error (.unmodeledA64 ss.pc)
        else
          let base := match addr with
            | .unsignedOff b _ | .unscaledOff b _ | .preIdx b _ | .postIdx b _ | .regOff b _ _ _ => b
          match symFrameAddrCheck fm spVarId fpVarId ss.pc ss base eff mw.bytes with
          | .error e => .error e
          | .ok .frame =>
            match lookupFrameLoad fm spVarId fpVarId ss.writes eff mw false mw.toWidth with
            | some v => .ok (.next ((symApplyWb ss wb).writeGpr rt mw.toWidth v).advance)
            | none => .error (.memAliasUnknown 0 ss.pc)
          | .ok .irMem =>
            let v := SymExpr.load ss.memId mw false mw.toWidth eff
            let rdLog : SymRead := { memId := ss.memId, addr := simpConst eff, mw := mw }
            let s1 := symApplyWb ss wb
            .ok (.next ({ s1 with reads := rdLog :: s1.reads }.writeGpr rt mw.toWidth v).advance)
    | .ldrs mw wd rt addr =>
      match symEvalAddr ss mw addr with
      | .error e => .error e
      | .ok (eff, wb) =>
        if wbHasAlias rt wb then .error (.unmodeledA64 ss.pc)
        else
          let base := match addr with
            | .unsignedOff b _ | .unscaledOff b _ | .preIdx b _ | .postIdx b _ | .regOff b _ _ _ => b
          match symFrameAddrCheck fm spVarId fpVarId ss.pc ss base eff mw.bytes with
          | .error e => .error e
          | .ok .frame =>
            match lookupFrameLoad fm spVarId fpVarId ss.writes eff mw true wd with
            | some v => .ok (.next ((symApplyWb ss wb).writeGpr rt wd v).advance)
            | none => .error (.memAliasUnknown 0 ss.pc)
          | .ok .irMem =>
            let v := SymExpr.load ss.memId mw true wd eff
            let rdLog : SymRead := { memId := ss.memId, addr := simpConst eff, mw := mw }
            let s1 := symApplyWb ss wb
            .ok (.next ({ s1 with reads := rdLog :: s1.reads }.writeGpr rt wd v).advance)
    | .str mw rt addr =>
      match symEvalAddr ss mw addr with
      | .error e => .error e
      | .ok (eff, wb) =>
        if wbHasAlias rt wb then .error (.unmodeledA64 ss.pc)
        else
          let base := match addr with
            | .unsignedOff b _ | .unscaledOff b _ | .preIdx b _ | .postIdx b _ | .regOff b _ _ _ => b
          match symFrameAddrCheck fm spVarId fpVarId ss.pc ss base eff mw.bytes with
          | .error e => .error e
          | .ok sp =>
            let val := ss.readGpr rt mw.toWidth
            let w : SymWrite := { id := ss.memId, space := sp, addr := eff, mw := mw, val := val }
            let s1 := symApplyWb ss wb
            let nextId := match sp with | .irMem => s1.memId + 1 | .frame => s1.memId
            .ok (.next { s1 with memId := nextId, writes := w :: s1.writes }.advance)
    | .ldp wd rt1 rt2 addr =>
      if rt1 == rt2 then .error (.unmodeledA64 ss.pc)
      else
        match fm, wd, rt1, rt2, addr with
        | .leafFrame _, .x, 29#5, 30#5, .postIdx 31#5 imm7 =>
          if imm7.signExtend 64 == 2#64 && spDeltaWithFp fm spVarId fpVarId ss.sp == some (-16) then
            let s1 := { ss with sp := .var spVarId }
            let s2 := s1.writeGpr 29#5 .x (initRegs ⟨29, by decide⟩)
            let s3 := s2.writeGpr 30#5 .x (initRegs ⟨30, by decide⟩)
            .ok (.next s3.advance)
          else .error (.badSp ss.pc "epilogue ldp requires sp = entrySp - 16 and imm 16")
        | _, _, _, _, _ =>
          let (eff, wb) := symEvalPairAddr ss wd addr
          if wbHasAlias rt1 wb || wbHasAlias rt2 wb then .error (.unmodeledA64 ss.pc)
          else
            let mw := match wd with | .w => A64.MemWidth.w | .x => A64.MemWidth.x
            let off2 : BitVec 64 := match wd with | .w => 4#64 | .x => 8#64
            let base := match addr with | .off b _ | .preIdx b _ | .postIdx b _ => b
            match symFrameAddrCheck fm spVarId fpVarId ss.pc ss base eff mw.bytes,
                  symFrameAddrCheck fm spVarId fpVarId ss.pc ss base (symAddrOffset eff off2) mw.bytes with
            | .ok .frame, .ok .frame =>
              match lookupFrameLoad fm spVarId fpVarId ss.writes eff mw false wd,
                    lookupFrameLoad fm spVarId fpVarId ss.writes (symAddrOffset eff off2) mw false wd with
              | some v1, some v2 =>
                .ok (.next (((symApplyWb ss wb).writeGpr rt1 wd v1).writeGpr rt2 wd v2).advance)
              | _, _ => .error (.memAliasUnknown 0 ss.pc)
            | .ok .irMem, .ok .irMem =>
              let v1 := SymExpr.load ss.memId mw false wd eff
              let v2 := SymExpr.load ss.memId mw false wd (symAddrOffset eff off2)
              let r1 : SymRead := { memId := ss.memId, addr := simpConst eff, mw := mw }
              let r2 : SymRead := { memId := ss.memId, addr := simpConst (symAddrOffset eff off2), mw := mw }
              let s1 := symApplyWb ss wb
              .ok (.next ((({ s1 with reads := r2 :: r1 :: s1.reads }.writeGpr rt1 wd v1).writeGpr rt2 wd v2)).advance)
            | .error e, _ => .error e
            | _, .error e => .error e
            | _, _ => .error (.memAliasUnknown 0 ss.pc)
    | .stp wd rt1 rt2 addr =>
      let (eff, wb) := symEvalPairAddr ss wd addr
      if wbHasAlias rt1 wb || wbHasAlias rt2 wb then .error (.unmodeledA64 ss.pc)
      else
        let mw := match wd with | .w => A64.MemWidth.w | .x => A64.MemWidth.x
        let off2 : BitVec 64 := match wd with | .w => 4#64 | .x => 8#64
        let base := match addr with | .off b _ | .preIdx b _ | .postIdx b _ => b
        match symFrameAddrCheck fm spVarId fpVarId ss.pc ss base eff mw.bytes,
              symFrameAddrCheck fm spVarId fpVarId ss.pc ss base (symAddrOffset eff off2) mw.bytes with
        | .ok sp1, .ok sp2 =>
          if sp1 != sp2 then .error (.memAliasUnknown 0 ss.pc)
          else
          let v1 := ss.readGpr rt1 wd
          let v2 := ss.readGpr rt2 wd
          let s1 := symApplyWb ss wb
          let id1 := s1.memId
          let inc1 := match sp1 with | .irMem => 1 | .frame => 0
          let id2 := id1 + inc1
          let inc2 := match sp2 with | .irMem => 1 | .frame => 0
          let w1 : SymWrite := { id := id1, space := sp1, addr := eff, mw := mw, val := v1 }
          let w2 : SymWrite := { id := id2, space := sp2, addr := symAddrOffset eff off2, mw := mw, val := v2 }
          .ok (.next { s1 with memId := id2 + inc2, writes := w2 :: w1 :: s1.writes }.advance)
        | .error e, _ => .error e
        | _, .error e => .error e
    | other => .error (.unsupportedA64 ss.pc other)

def mwOfSize : Nat → Option A64.MemWidth
  | 1 => some .b
  | 2 => some .h
  | 4 => some .w
  | 8 => some .x
  | _ => none

def widthOfBits : Nat → A64.Width
  | 64 => .x
  | _ => .w

def resolveCuts (M : Ir.Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId)
    : Except Refusal (FrameMode × List CutSpec) := do
  let h ← match M.head? f with
    | some hd => .ok hd
    | none => .error (.missingFn f)
  let blocks ← match M.body? f with
    | some bs => .ok bs
    | none => .error (.missingBody f)
  if !isLeafTarget M.tab.target then
    .error (.badTarget M.tab.target)
  if h.variadic then
    .error (.unsupportedAbi "variadic")
  if h.altstack then
    .error (.unsupportedAbi "altstack")
  if !h.hasBody then
    .error (.missingBody f)
  if h.params.length > 8 then
    .error (.unsupportedAbi "more than 8 params")
  if !h.params.all (isScalarTy M.tab.types) then
    .error (.unsupportedAbi "non-scalar param")
  match h.ret with
  | some rt =>
    if !isScalarTy M.tab.types rt then
      .error (.unsupportedAbi "non-scalar return")
  | none => pure ()
  let b0 ← match blocks[0]? with
    | some b => .ok b
    | none => .error (.missingBody f)
  if b0.params.map Prod.snd != h.params then
    .error (.unsupportedAbi "b0 params differ from head")
  if !(Ir.slotLays M.tab.types b0).isEmpty then
    .error (.hasFrame "ir slot allocations")
  if !hint.relocs.isEmpty then
    match hint.relocs with
    | r :: _ => .error (.hasReloc r.off r.kind)
    | [] => pure ()
  if !hint.probes.isEmpty then
    .error .hasProbe
  if hint.altEntry.isSome then
    .error .hasAltEntry
  let fm ← if hint.frameless then
      .ok FrameMode.frameless
    else
      let locals := hint.frame.locals
      if locals % 16 != 0 then
        .error (.hasFrame "locals not 16-byte aligned")
      else if locals > 4096 then
        .error (.hasFrame "locals > 4096 requires probe")
      else
        .ok (FrameMode.leafFrame locals)
  let entryPc := c.base + BitVec.ofNat 64 hint.entryOff
  if entryPc.toNat % 4 != 0 then
    .error (.unalignedPc entryPc)
  if !c.inBounds entryPc 4 then
    .error (.badCodeBounds entryPc)
  if (decodeTrapStub c tenv entryPc).isSome then
    .error (.badBlockHint 0 "entry pc coincides with trap stub")
  let b0Binds : List CutBinding :=
    (b0.params.zipIdx).map fun ((vid, ty), k) =>
      { vid := vid, ty := ty, place := .reg (BitVec.ofNat 5 k), mode := .canon }
  let b0Cut : CutSpec := { blk := 0, pc := entryPc, spDelta := fm.bodySpDelta, bindings := b0Binds }
  let mut cuts : List CutSpec := [b0Cut]
  for bi in [1:blocks.size] do
    let blk ← match blocks[bi]? with
      | some b => .ok b
      | none => .error (.badBlockHint bi "block index out of range")
    match hint.blocks.find? (fun bh =>
      match bh with
      | .atPc b _ => b == bi
      | .bypassed b => b == bi) with
    | some (.bypassed _) =>
      if blk.insts.size != 0 then
        .error (.badBlockHint bi "bypassed block has instructions")
      match blk.term with
      | .br _ => pure ()
      | _ => .error (.badBlockHint bi "bypassed block terminator is not br")
    | some (.atPc _ off) =>
      let pc := c.base + BitVec.ofNat 64 off
      if pc.toNat % 4 != 0 then
        .error (.unalignedPc pc)
      if !c.inBounds pc 4 then
        .error (.badCodeBounds pc)
      if (decodeTrapStub c tenv pc).isSome then
        .error (.badBlockHint bi "block pc coincides with trap stub")
      if cuts.any (fun cs => cs.pc == pc) then
        .error (.badBlockHint bi "duplicate block pc")
      let mut binds : List CutBinding := []
      for (vid, ty) in blk.params do
        match hint.locs.find? (fun lh => lh.val == vid && lh.lo ≤ off && off < lh.hi) with
        | some lh =>
          match lh.place with
          | .regX idx =>
            if idx < 29 then
              binds := binds ++ [{ vid := vid, ty := ty, place := .reg (BitVec.ofNat 5 idx), mode := .canon }]
            else
              .error (.badLocHint bi vid "invalid register hint")
          | .slotSp soff ssz =>
            match fm with
            | .frameless => .error (.badLocHint bi vid "slotSp in frameless fn")
            | .leafFrame locals =>
              if ssz != 1 && ssz != 2 && ssz != 4 && ssz != 8 then
                .error (.badLocHint bi vid "invalid slot size")
              else if soff + ssz > locals then
                .error (.badLocHint bi vid "slotSp outside locals")
              else
                let mode := if isNarrowSigned M.tab.types ty && ssz < 8 then RepMode.lowBits else RepMode.canon
                binds := binds ++ [{ vid := vid, ty := ty, place := .slotSp soff ssz, mode := mode }]
          | .const v =>
            binds := binds ++ [{ vid := vid, ty := ty, place := .const v, mode := .canon }]
          | _ => .error (.badLocHint bi vid "unsupported place kind")
        | none => .error (.badLocHint bi vid "missing loc hint for block param")
      cuts := cuts ++ [{ blk := bi, pc := pc, spDelta := fm.bodySpDelta, bindings := binds }]
    | none => pure ()
  pure (fm, cuts)

def checkPrologueFrameless (c : Code) (entryPc : BitVec 64) : Nat → BitVec 64 → Except Refusal Unit
  | 0, pc =>
    if pc != entryPc then .error (.badPrologue pc "did not reach entry pc") else .ok ()
  | fuel + 1, pc =>
    if pc == entryPc then .ok ()
    else if !c.inBounds pc 4 then .error (.badPrologue pc "out of bounds")
    else match c.decodeAt pc with
    | some (_, .hint .nop) => checkPrologueFrameless c entryPc fuel (pc + 4#64)
    | _ => .error (.badPrologue pc "expected nop or entry in frameless prologue")

def isAllowedPrologueSetup : A64.Instr → Bool
  | .hint .nop => true
  | .str _ _ (.unsignedOff base _) => base == 29#5 || base == 31#5
  | .str _ _ (.unscaledOff base _) => base == 29#5 || base == 31#5
  | .logicReg .orr _ rd 31#5 _ .lsl 0#6 => rd != 29#5 && rd != 30#5 && rd != 31#5
  | .addSubImm .add _ rd _ 0#12 false => rd != 29#5 && rd != 30#5 && rd != 31#5
  | .bitfield _ _ rd _ _ _ _ => rd != 29#5 && rd != 30#5 && rd != 31#5
  | _ => false

def hasNonNopSetup (c : Code) (entryPc : BitVec 64) : Nat → BitVec 64 → Bool
  | 0, pc => pc != entryPc
  | fuel + 1, pc =>
    if pc == entryPc then false
    else if !c.inBounds pc 4 then true
    else match c.decodeAt pc with
    | some (_, .hint .nop) => hasNonNopSetup c entryPc fuel (pc + 4#64)
    | _ => true

def checkPrologueSpills (c : Code) (entryPc : BitVec 64) : Nat → BitVec 64 → Except Refusal Unit
  | 0, pc =>
    if pc != entryPc then .error (.badPrologue pc "prologue does not reach entry pc") else .ok ()
  | fuel + 1, pc =>
    if pc == entryPc then .ok ()
    else if !c.inBounds pc 4 then .error (.badPrologue pc "out of bounds")
    else match c.decodeAt pc with
    | some (_, instr) =>
      if isAllowedPrologueSetup instr then
        checkPrologueSpills c entryPc fuel (pc + 4#64)
      else
        .error (.badPrologue pc "prologue does not reach entry pc")
    | none => .error (.badPrologue pc "invalid instruction in prologue")

def checkPrologue (c : Code) (fm : FrameMode) (entryCut : CutSpec) : Except Refusal (BitVec 64) := do
  match fm with
  | .frameless =>
    checkPrologueFrameless c entryCut.pc 16 c.base
    pure entryCut.pc
  | .leafFrame locals =>
    let pc0 := c.base
    if !c.inBounds pc0 8 then .error (.badPrologue pc0 "truncated leafFrame prologue")
    match c.decodeAt pc0 with
    | some (_, .stp .x 29#5 30#5 (.preIdx 31#5 imm7)) =>
      if imm7.signExtend 64 != -2#64 then
        .error (.badPrologue pc0 "expected stp x29, x30, [sp, -16]!")
    | _ => .error (.badPrologue pc0 "expected stp x29, x30, [sp, -16]!")
    match c.decodeAt (pc0 + 4#64) with
    | some (_, .addSubImm .add .x 29#5 31#5 0#12 false) => pure ()
    | _ => .error (.badPrologue (pc0 + 4#64) "expected mov x29, sp")
    let mut pc := pc0 + 8#64
    if locals > 0 then
      if !c.inBounds pc 4 then .error (.badPrologue pc "truncated sub sp")
      match c.decodeAt pc with
      | some (_, .addSubImm .sub .x 31#5 31#5 imm12 sh) =>
        let amt := if sh then imm12.toNat * 4096 else imm12.toNat
        if amt != locals then
          .error (.badPrologue pc "sub sp amount disagrees with locals")
        pc := pc + 4#64
      | _ => .error (.badPrologue pc "expected sub sp, sp, #locals")
    let afterFramePc := pc
    checkPrologueSpills c entryCut.pc 16 afterFramePc
    pure afterFramePc

def runPrologueSpills (c : Code) (fm : FrameMode) (spVarId fpVarId : Nat)
    (initRegs : Fin 31 → SymExpr) (entryPc : BitVec 64) : Nat → SymState → Except Refusal SymState
  | 0, ss =>
    if ss.pc != entryPc then .error (.badPrologue ss.pc "prologue does not reach entry pc") else .ok ss
  | fuel + 1, ss =>
    if ss.pc == entryPc then .ok ss
    else if !c.inBounds ss.pc 4 then .error (.badPrologue ss.pc "out of bounds")
    else match c.decodeAt ss.pc with
    | none => .error (.badPrologue ss.pc "invalid instruction in prologue")
    | some (w, instr) =>
      if !isAllowedPrologueSetup instr then
        .error (.badPrologue ss.pc "disallowed instruction in prologue")
      else match symStepA64 fm spVarId fpVarId initRegs ss w instr with
      | .ok (.next s') =>
        if s'.memId == ss.memId && s'.sp == ss.sp &&
           s'.regs ⟨29, by decide⟩ == ss.regs ⟨29, by decide⟩ &&
           s'.regs ⟨30, by decide⟩ == ss.regs ⟨30, by decide⟩ then
          runPrologueSpills c fm spVarId fpVarId initRegs entryPc fuel s'
        else
          .error (.badPrologue ss.pc "prologue setup modifies frame/memory state")
      | .error e => .error e
      | _ => .error (.badPrologue ss.pc "control flow in prologue")

def hasDupVid : List Ir.Vid → Bool
  | [] => false
  | v :: vs => vs.contains v || hasDupVid vs

def scalarByteWidth (T : Ir.Types) (ty : Ir.Ty) : Option Nat :=
  match T.key ty with
  | .int _ bw => some (bw.bits / 8)
  | .bool => some 1
  | .char => some 4
  | .ref _ u | .ptr _ u => if !T.wide u then some 8 else none
  | _ => none

def loadsSized (T : Ir.Types) (blocks : Array Ir.Block) : Bool :=
  blocks.toList.all fun b => b.insts.toList.all fun i =>
    i.op != .load || scalarByteWidth T (i.ty.getD 0) == some (T.lay (i.ty.getD 0)).size

def checkLeafBodyOps (M : Ir.Module) (blocks : Array Ir.Block) : Except Refusal Unit := do
  if !loadsSized M.tab.types blocks then
    .error (.unsupportedAbi "a load of a type whose size is not its register size")
  for bi in [0:blocks.size] do
    let b ← match blocks[bi]? with
      | some blk => .ok blk
      | none => .error (.badBlockHint bi "block index out of range")
    if hasDupVid (b.params.map Prod.fst) then
      .error (.badBlockHint bi "duplicate param vid")
    for (_, ty) in b.params do
      if !isScalarTy M.tab.types ty then
        .error (.unsupportedIrType ty)
    for pi in [0:b.insts.size] do
      let inst ← match b.insts[pi]? with
        | some i => .ok i
        | none => .error (.badBlockHint bi "inst index out of range")
      match inst.op with
      | .call _ | .callInd | .cpuInit | .callOnStack =>
        .error (.hasCall bi pi)
      | .slot =>
        .error (.hasFrame "ir slot instruction")
      | op =>
        if !isLeafOp op then
          .error (.unsupportedIrOp bi pi op)
      match inst.ty with
      | some t =>
        if !isScalarTy M.tab.types t then
          .error (.unsupportedIrType t)
      | none => pure ()
      for tyOpt in inst.tys do
        match tyOpt with
        | some t =>
          if (M.tab.types.key t).opaque then
            .error (.unsupportedIrType t)
        | none => pure ()
    match b.term with
    | .br _ | .cbr _ _ _ | .switch _ _ _ | .ret _ | .unreachable => pure ()

inductive IrSymArg where
  | typed (ty : Ir.Ty) (e : SymExpr)
  | lit (z : Int) (e : SymExpr)
  deriving DecidableEq, Repr

def IrSymArg.expr : IrSymArg → SymExpr
  | .typed _ e => e
  | .lit _ e => e

def intLitFitsKey (k : Ir.Key) (z : Int) : Bool :=
  match k with
  | .int s bw => (Ir.IT.mk s bw.bits).fits z
  | .char => decide (0 ≤ z) && decide (z < 2 ^ 32)
  | _ => false

def keyIsNarrowPtr (T : Ir.Types) : Ir.Key → Bool
  | .ref _ u | .ptr _ u => !T.wide u
  | _ => false

def keyEq (T : Ir.Types) (a b : Ir.Key) : Bool :=
  match a, b with
  | .int s1 bw1, .int s2 bw2 => s1 == s2 && bw1.bits == bw2.bits
  | .bool, .bool => true
  | .char, .char => true
  | .ref _ u1, .ref _ u2 => !T.wide u1 && !T.wide u2
  | .ptr _ u1, .ptr _ u2 => !T.wide u1 && !T.wide u2
  | _, _ => false

def argMatchesTy (T : Ir.Types) (want : Ir.Ty) : IrSymArg → Bool
  | .typed ty _ => keyEq T (T.key ty) (T.key want)
  | .lit z _ => intLitFitsKey (T.key want) z

def argIsIntOrLit64 (T : Ir.Types) : IrSymArg → Bool
  | .typed ty _ =>
    match T.key ty with
    | .int _ _ | .bool | .char => true
    | _ => false
  | .lit z _ => decide (-(2 ^ 63 : Int) ≤ z) && decide (z < 2 ^ 64)

def argIsScalarOrLit64 (T : Ir.Types) : IrSymArg → Bool
  | .typed ty _ => isScalarTy T ty
  | .lit z _ => decide (-(2 ^ 63 : Int) ≤ z) && decide (z < 2 ^ 64)

def argIsNarrowPtr (T : Ir.Types) : IrSymArg → Option Ir.Ty
  | .typed ty _ => if keyIsNarrowPtr T (T.key ty) then some ty else none
  | .lit _ _ => none

def irOpndSym (M : Ir.Module) (env : List (Ir.Vid × Ir.Ty × SymExpr)) : Ir.Opnd → Option IrSymArg
  | .val v => (env.find? (fun p => p.1 == v)).map (fun p => .typed p.2.1 p.2.2)
  | .int z (some ty) =>
    match M.tab.types.key ty with
    | .int s bw =>
      if (Ir.IT.mk s bw.bits).fits z then some (.typed ty (.const (BitVec.ofInt 64 z)))
      else none
    | .bool =>
      some (.typed ty (.const (if z != 0 then 1#64 else 0#64)))
    | .char =>
      if decide (0 ≤ z) && decide (z < 2 ^ 32) then some (.typed ty (.const (BitVec.ofInt 64 z)))
      else none
    | .ref _ u | .ptr _ u =>
      if !M.tab.types.wide u then some (.typed ty (.const (BitVec.ofInt 64 z)))
      else none
    | _ => none
  | .int z none =>
    if decide (-(2 ^ 63 : Int) ≤ z) && decide (z < 2 ^ 64) then
      some (.lit z (.const (BitVec.ofInt 64 z)))
    else none
  | _ => none

def isNonNegSym (nonNegVars : List Nat) (e : SymExpr) : Bool :=
  match simpConst e with
  | .const v => decide (0 ≤ v.toInt)
  | .un (.zext bits) _ _ => decide (bits < 64)
  | .var id => nonNegVars.contains id
  | _ => false

def isNonNegArg (nonNegVars : List Nat) : IrSymArg → Bool
  | .typed _ e => isNonNegSym nonNegVars e
  | .lit z _ => decide (0 ≤ z) && decide (z < 2 ^ 63)

inductive IrSymEnd where
  | jump (blk : Ir.Bid) (args : List (Ir.Vid × Ir.Ty × SymExpr))
  | ret (val : Option (Ir.Ty × SymExpr))
  | trap (kind : Ir.TrapKind) (site : Option Nat)
  | unreachable
  deriving DecidableEq, Repr

structure IrSymOutcome where
  cond : SymCond
  writes : List SymWrite
  reads : List SymRead
  end_ : IrSymEnd
  deriving DecidableEq, Repr

def isWd32Or64 : Option Ir.Key → Bool
  | some (.int _ .w32) | some (.int _ .w64) | some (.int _ .size) => true
  | _ => false

def isIntOrBool : Option Ir.Key → Bool
  | some (.int _ _) | some .bool => true
  | _ => false

def canonizeIrInt (tyKey : Option Ir.Key) (e : SymExpr) : SymExpr :=
  match tyKey with
  | some (.int true bw) => if bw.bits < 64 then .un (.sext bw.bits) .x e else e
  | some (.int false bw) => if bw.bits < 64 then .un (.zext bw.bits) .x e else e
  | some .bool => .un (.zext 1) .x e
  | _ => e

def arithArgs (x86 : Bool) (T : Ir.Types) (o : Ir.Arith) (ty : Option Ir.Ty) (a b : Option IrSymArg) : Option Leaf.Out :=
  match ty, a with
  | some t, some x =>
    match T.key t with
    | .int s bw =>
      if argMatchesTy T t x then
        if o = .neg then Leaf.Arith.arith x86 .neg s bw.bits x.expr x.expr
        else match b with
          | some y =>
            if (if Leaf.Arith.isShift o then argIsIntOrLit64 T y else argMatchesTy T t y) then
              Leaf.Arith.arith x86 o s bw.bits x.expr y.expr
            else none
          | none => none
      else none
    | _ => none
  | _, _ => none

def cmpSign (T : Ir.Types) (t : Ir.Ty) : Option Bool :=
  match T.key t with
  | .int s bw => if bw.bits < 64 then some s else none
  | .char | .bool => some false
  | _ => none

def totalArgs (x86 : Bool) (T : Ir.Types) (o : Ir.Total) (ty : Option Ir.Ty) (tys : List (Option Ir.Ty))
    (a b : Option IrSymArg) : Option Leaf.Out :=
  match ty, a, b with
  | some t, some x, some y =>
    match T.key t with
    | .int s bw =>
      if argMatchesTy T t x && argMatchesTy T t y then
        (Leaf.Arith.totalOf x86 o s bw.bits x.expr y.expr).map (fun e => ⟨[], e⟩)
      else none
    | .bool =>
      match tys[0]? with
      | some (some t0) =>
        match cmpSign T t0 with
        | some s =>
          if !x86 && argMatchesTy T t0 x && argMatchesTy T t0 y then
            (Leaf.Arith.cmpOf o s x.expr y.expr).map (fun c => ⟨[], .ite c (.const 1#64) (.const 0#64)⟩)
          else none
        | none => none
      | _ => none
    | _ => none
  | some t, some x, none =>
    match T.key t with
    | .int s bw => if argMatchesTy T t x then (Leaf.Arith.countOf x86 o bw.bits x.expr).map (fun e => ⟨[], e⟩) else none
    | _ => none
  | _, _, _ => none

@[reducible] def arithStep (x86 : Bool) (T : Ir.Types) (op : Ir.Op) (ty : Option Ir.Ty) (tys : List (Option Ir.Ty))
    (a b : Option IrSymArg) : Option Leaf.Out :=
  match op with
  | .arith o => arithArgs x86 T o ty a b
  | .total o => totalArgs x86 T o ty tys a b
  | _ => none

def trapOuts (writes : List SymWrite) (reads : List SymRead) (site : Option Nat) :
    SymCond → List (SymCond × Ir.TrapKind) → List IrSymOutcome
  | _, [] => []
  | p, (c, k) :: r =>
    { cond := normCond (simpAnd p c), writes := writes, reads := reads, end_ := .trap k site } ::
      trapOuts writes reads site (normCond (simpAnd p (simpNot c))) r

def trapRest : SymCond → List (SymCond × Ir.TrapKind) → SymCond
  | p, [] => p
  | p, (c, _) :: r => trapRest (normCond (simpAnd p (simpNot c))) r

def goJumpArgs (M : Ir.Module) (blk : Ir.Bid) (term : Ir.Term)
    (env : List (Ir.Vid × Ir.Ty × SymExpr)) :
    List ((Ir.Vid × Ir.Ty) × Ir.Opnd) → Except Refusal (List (Ir.Vid × Ir.Ty × SymExpr))
  | [] => .ok []
  | ((vid, ty), o) :: rs =>
    match irOpndSym M env o with
    | none => .error (.unsupportedIrTerm blk term)
    | some arg =>
      if !argMatchesTy M.tab.types ty arg then
        .error (.unsupportedIrTerm blk term)
      else
        (goJumpArgs M blk term env rs).map (fun xs => (vid, ty, simpConst arg.expr) :: xs)

def switchFits (T : Ir.Types) (c : IrSymArg) (cs : List (Int × Ir.Target)) : Bool :=
  match c with
  | .typed ty _ =>
    match T.key ty with
    | .int s bw => cs.all (fun p => (Ir.IT.mk s bw.bits).fits p.1)
    | .char => cs.all (fun p => decide (0 ≤ p.1) && decide (p.1 < 2 ^ 32))
    | _ => false
  | .lit _ _ => false

def jumpOut (M : Ir.Module) (blk : Ir.Bid) (term : Ir.Term) (blocks : Array Ir.Block)
    (env : List (Ir.Vid × Ir.Ty × SymExpr)) (writes : List SymWrite) (reads : List SymRead)
    (tgt : Ir.Target) (cond : SymCond) : Except Refusal IrSymOutcome :=
  match blocks[tgt.blk]? with
  | none => .error (.badBranchTarget blk 0#64 (BitVec.ofNat 64 tgt.blk))
  | some tb =>
    if tb.params.length != tgt.args.length then
      .error (.unsupportedIrTerm blk term)
    else
      (goJumpArgs M blk term env (tb.params.zip tgt.args)).map
        (fun xs => { cond := cond, writes := writes, reads := reads, end_ := .jump tgt.blk xs })

def switchOuts (mk : Ir.Target → SymCond → Except Refusal IrSymOutcome) (e : SymExpr) (d : Ir.Target) :
    SymCond → List (Int × Ir.Target) → Except Refusal (List IrSymOutcome)
  | p, [] => (mk d p).map (fun o => [o])
  | p, (z, t) :: r => do
    let o ← mk t (normCond (simpAnd p (.cmp .eq .x e (.const (BitVec.ofInt 64 z)))))
    let os ← switchOuts mk e d (normCond (simpAnd p (.cmp .ne .x e (.const (BitVec.ofInt 64 z))))) r
    .ok (o :: os)

def runIrInsts (M : Ir.Module) (f : Ir.FnId) (blk : Ir.Bid) (blocks : Array Ir.Block)
    (nonNegVars : List Nat)
    (insts : List Ir.Inst) (pos : Nat) (env : List (Ir.Vid × Ir.Ty × SymExpr))
    (path : SymCond) (writes : List SymWrite) (reads : List SymRead) (memId : Nat)
    : Except Refusal (List IrSymOutcome) := do
  match insts with
  | [] =>
    let b ← match blocks[blk]? with
      | some b => .ok b
      | none => .error (.badBlockHint blk "block index out of range")
    let retTy? := (M.head? f).bind (·.ret)
    match b.term with
    | .ret none =>
      if retTy?.isSome then .error (.unsupportedIrTerm blk b.term)
      else .ok [{ cond := path, writes := writes, reads := reads, end_ := .ret none }]
    | .ret (some o) =>
      match retTy?, irOpndSym M env o with
      | some rty, some arg =>
        if !argMatchesTy M.tab.types rty arg then
          .error (.unsupportedIrTerm blk b.term)
        else
          .ok [{ cond := path, writes := writes, reads := reads, end_ := .ret (some (rty, simpConst arg.expr)) }]
      | _, _ => .error (.unsupportedIrTerm blk b.term)
    | .br t =>
      match blocks[t.blk]? with
      | none => .error (.badBranchTarget blk 0#64 (BitVec.ofNat 64 t.blk))
      | some tb =>
        if tb.params.length != t.args.length then
          .error (.unsupportedIrTerm blk b.term)
        else
          let targs ← goJumpArgs M blk b.term env (tb.params.zip t.args)
          .ok [{ cond := path, writes := writes, reads := reads, end_ := .jump t.blk targs }]
    | .cbr c t f =>
      match irOpndSym M env c with
      | none => .error (.unsupportedIrTerm blk b.term)
      | some carg =>
        if !argIsScalarOrLit64 M.tab.types carg then
          .error (.unsupportedIrTerm blk b.term)
        else
          let ce := carg.expr
          let tc := normCond (simpAnd path (.cmp .ne .x ce (.const 0#64)))
          let fc := normCond (simpAnd path (.cmp .eq .x ce (.const 0#64)))
          let mkJ (tgt : Ir.Target) (cond : SymCond) : Except Refusal IrSymOutcome :=
            match blocks[tgt.blk]? with
            | none => .error (.badBranchTarget blk 0#64 (BitVec.ofNat 64 tgt.blk))
            | some tb =>
              if tb.params.length != tgt.args.length then
                .error (.unsupportedIrTerm blk b.term)
              else
                (goJumpArgs M blk b.term env (tb.params.zip tgt.args)).map
                  (fun xs => { cond := cond, writes := writes, reads := reads, end_ := .jump tgt.blk xs })
          let j1 ← mkJ t tc
          let j2 ← mkJ f fc
          .ok [j1, j2]
    | .unreachable =>
      .ok [{ cond := path, writes := writes, reads := reads, end_ := .unreachable }]
    | .switch c cs d =>
      match irOpndSym M env c with
      | none => .error (.unsupportedIrTerm blk b.term)
      | some carg =>
        if switchFits M.tab.types carg cs then
          switchOuts (jumpOut M blk b.term blocks env writes reads) carg.expr d path cs
        else .error (.unsupportedIrTerm blk b.term)
  | inst :: rest =>
    let argS (k : Nat) : Option IrSymArg :=
      match inst.args[k]? with
      | some o => irOpndSym M env o
      | none => none
    let bindRes (e : SymExpr) : List (Ir.Vid × Ir.Ty × SymExpr) :=
      match inst.res, inst.ty with
      | some v, some ty => (v, ty, simpConst e) :: env
      | _, _ => env
    let tyKey := inst.ty.map M.tab.types.key
    let bindIntRes (e : SymExpr) : List (Ir.Vid × Ir.Ty × SymExpr) :=
      bindRes (canonizeIrInt tyKey e)
    let wd := match tyKey with
      | some (.int _ .w64) | some (.int _ .size) | some (.ref _ _) | some (.ptr _ _) => A64.Width.x
      | _ => A64.Width.w
    let T := M.tab.types
    match arithStep M.tab.selfThread T inst.op inst.ty inst.tys (argS 0) (argS 1) with
    | some o => do
      let ok ← runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes o.val) (trapRest path o.traps) writes reads memId
      .ok (trapOuts writes reads inst.site path o.traps ++ ok)
    | none =>
    match inst.op with
    | .total .addWrap =>
      if !isWd32Or64 tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0, argS 1 with
      | some ty, some a, some b =>
        if !argMatchesTy T ty a || !argMatchesTy T ty b then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.bin .add wd a.expr b.expr)) path writes reads memId
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .total .subWrap =>
      if !isWd32Or64 tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0, argS 1 with
      | some ty, some a, some b =>
        if !argMatchesTy T ty a || !argMatchesTy T ty b then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.bin .sub wd a.expr b.expr)) path writes reads memId
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .total .mulWrap =>
      if !isWd32Or64 tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0, argS 1 with
      | some ty, some a, some b =>
        if !argMatchesTy T ty a || !argMatchesTy T ty b then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.bin .mul wd a.expr b.expr)) path writes reads memId
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .total .and =>
      if !isIntOrBool tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0, argS 1 with
      | some ty, some a, some b =>
        if !argMatchesTy T ty a || !argMatchesTy T ty b then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.bin .and wd a.expr b.expr)) path writes reads memId
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .total .or =>
      if !isIntOrBool tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0, argS 1 with
      | some ty, some a, some b =>
        if !argMatchesTy T ty a || !argMatchesTy T ty b then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.bin .or wd a.expr b.expr)) path writes reads memId
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .total .xor =>
      if !isIntOrBool tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0, argS 1 with
      | some ty, some a, some b =>
        if !argMatchesTy T ty a || !argMatchesTy T ty b then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.bin .xor wd a.expr b.expr)) path writes reads memId
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .total .not =>
      if !isWd32Or64 tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0 with
      | some ty, some a =>
        if !argMatchesTy T ty a then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.un .not wd a.expr)) path writes reads memId
      | _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .total .shlWrap =>
      if !isWd32Or64 tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0, argS 1 with
      | some ty, some a, some b =>
        if !argMatchesTy T ty a || !argIsIntOrLit64 T b then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.bin .lsl wd a.expr b.expr)) path writes reads memId
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .total .shrWrap =>
      if !isWd32Or64 tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else
      let binOp := match tyKey with | some (.int true _) => SymBin.asr | _ => SymBin.lsr
      match inst.ty, argS 0, argS 1 with
      | some ty, some a, some b =>
        if !argMatchesTy T ty a || !argIsIntOrLit64 T b then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.bin binOp wd a.expr b.expr)) path writes reads memId
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .total .rotr =>
      if !isWd32Or64 tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0, argS 1 with
      | some ty, some a, some b =>
        if !argMatchesTy T ty a || !argIsIntOrLit64 T b then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.bin .ror wd a.expr b.expr)) path writes reads memId
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .total .clz =>
      if !isWd32Or64 tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0 with
      | some ty, some a =>
        if !argMatchesTy T ty a then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.un .clz wd a.expr)) path writes reads memId
      | _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .total .reverseBits =>
      if !isWd32Or64 tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0 with
      | some ty, some a =>
        if !argMatchesTy T ty a then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.un .rbit wd a.expr)) path writes reads memId
      | _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .total .bswap =>
      match inst.ty, tyKey, argS 0 with
      | some ty, some (.int _ .w32), some a =>
        if !argMatchesTy T ty a then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.un .rev32 .w a.expr)) path writes reads memId
      | some ty, some (.int _ .w64), some a | some ty, some (.int _ .size), some a =>
        if !argMatchesTy T ty a then .error (.unsupportedIrOp blk pos inst.op)
        else runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.un .rev64 .x a.expr)) path writes reads memId
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .total .eq | .total .ne | .total .lt | .total .le | .total .gt | .total .ge =>
      if tyKey != some .bool then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.tys[0]? with
      | some (some t0) =>
        if !isScalarTy T t0 then .error (.unsupportedIrOp blk pos inst.op)
        else
        let t1Ok := match inst.tys[1]? with
          | none => true
          | some (some t1) => keyEq T (T.key t1) (T.key t0)
          | some none => false
        if !t1Ok then .error (.unsupportedIrOp blk pos inst.op)
        else
        let argTy := T.key t0
        let cmpWd := match argTy with
          | .int _ .w64 | .int _ .size | .ref _ _ | .ptr _ _ => A64.Width.x
          | _ => A64.Width.w
        let signed := match argTy with | .int true _ => true | _ => false
        let cop := match inst.op with
          | .total .eq => SymCmp.eq
          | .total .ne => SymCmp.ne
          | .total .lt => if signed then SymCmp.slt else SymCmp.ult
          | .total .le => if signed then SymCmp.sle else SymCmp.ule
          | .total .gt => if signed then SymCmp.slt else SymCmp.ult
          | _ => if signed then SymCmp.sle else SymCmp.ule
        match argS 0, argS 1 with
        | some a, some b =>
          if !argMatchesTy T t0 a || !argMatchesTy T t0 b then .error (.unsupportedIrOp blk pos inst.op)
          else
            let c := match inst.op with
              | .total .gt | .total .ge => SymCond.cmp cop cmpWd b.expr a.expr
              | _ => SymCond.cmp cop cmpWd a.expr b.expr
            let res := SymExpr.ite c (.const 1#64) (.const 0#64)
            runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes res) path writes reads memId
        | _, _ => .error (.unsupportedIrOp blk pos inst.op)
      | _ => .error (.unsupportedIrOp blk pos inst.op)
    | .arith .add =>
      if !isWd32Or64 tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0, argS 1 with
      | some ty, some a, some b =>
        if !argMatchesTy T ty a || !argMatchesTy T ty b then .error (.unsupportedIrOp blk pos inst.op)
        else
          let ov := match tyKey with
            | some (.int true _) => SymCond.addOv wd a.expr b.expr
            | _ => SymCond.addCarry wd a.expr b.expr
          let trapOut : IrSymOutcome := { cond := normCond (simpAnd path ov), writes := writes, reads := reads, end_ := .trap .overflow inst.site }
          let okRest ← runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.bin .add wd a.expr b.expr)) (normCond (simpAnd path (simpNot ov))) writes reads memId
          .ok (trapOut :: okRest)
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .arith .sub =>
      if !isWd32Or64 tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0, argS 1 with
      | some ty, some a, some b =>
        if !argMatchesTy T ty a || !argMatchesTy T ty b then .error (.unsupportedIrOp blk pos inst.op)
        else
          let ov := match tyKey with
            | some (.int true _) => SymCond.subOv wd a.expr b.expr
            | _ => SymCond.not (.subNoBorrow wd a.expr b.expr)
          let trapOut : IrSymOutcome := { cond := normCond (simpAnd path ov), writes := writes, reads := reads, end_ := .trap .overflow inst.site }
          let okRest ← runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.bin .sub wd a.expr b.expr)) (normCond (simpAnd path (simpNot ov))) writes reads memId
          .ok (trapOut :: okRest)
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .arith .div =>
      if !isWd32Or64 tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0, argS 1 with
      | some ty, some a, some b =>
        if !argMatchesTy T ty a || !argMatchesTy T ty b then .error (.unsupportedIrOp blk pos inst.op)
        else
          let divZero := SymCond.cmp .eq wd b.expr (.const 0#64)
          let trap0 : IrSymOutcome := { cond := normCond (simpAnd path divZero), writes := writes, reads := reads, end_ := .trap .divByZero inst.site }
          match tyKey with
          | some (.int true _) =>
            let minBv : BitVec 64 := match wd with | .w => 0x8000_0000#64 | .x => 0x8000_0000_0000_0000#64
            let negOneBv : BitVec 64 := match wd with | .w => 0xffff_ffff#64 | .x => 0xffff_ffff_ffff_ffff#64
            let ov := SymCond.and (SymCond.cmp .eq wd a.expr (.const minBv)) (SymCond.cmp .eq wd b.expr (.const negOneBv))
            let trapOv : IrSymOutcome := { cond := normCond (simpAnd (simpAnd path (simpNot divZero)) ov), writes := writes, reads := reads, end_ := .trap .overflow inst.site }
            let okPath := normCond (simpAnd (simpAnd path (simpNot divZero)) (simpNot ov))
            let okRest ← runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.bin .sdiv wd a.expr b.expr)) okPath writes reads memId
            .ok (trap0 :: trapOv :: okRest)
          | _ =>
            let okRest ← runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.bin .udiv wd a.expr b.expr)) (normCond (simpAnd path (simpNot divZero))) writes reads memId
            .ok (trap0 :: okRest)
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .arith .neg =>
      if !isWd32Or64 tyKey then .error (.unsupportedIrOp blk pos inst.op)
      else match inst.ty, argS 0 with
      | some ty, some a =>
        if !argMatchesTy T ty a then .error (.unsupportedIrOp blk pos inst.op)
        else
          let ov := match tyKey with
            | some (.int true _) =>
              let minBv : BitVec 64 := match wd with | .w => 0x8000_0000#64 | .x => 0x8000_0000_0000_0000#64
              SymCond.cmp .eq wd a.expr (.const minBv)
            | _ =>
              SymCond.cmp .ne wd a.expr (.const 0#64)
          let trapOut : IrSymOutcome := { cond := normCond (simpAnd path ov), writes := writes, reads := reads, end_ := .trap .overflow inst.site }
          let okRest ← runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindIntRes (.un .neg wd a.expr)) (normCond (simpAnd path (simpNot ov))) writes reads memId
          .ok (trapOut :: okRest)
      | _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .select =>
      match inst.ty, argS 0, argS 1, argS 2 with
      | some ty, some c, some t, some f_ =>
        if !argIsScalarOrLit64 T c || !argMatchesTy T ty t || !argMatchesTy T ty f_ then
          .error (.unsupportedIrOp blk pos inst.op)
        else
          runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes (.ite (.cmp .ne .x c.expr (.const 0#64)) t.expr f_.expr)) path writes reads memId
      | _, _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .cast .exact | .cast .wrap =>
      match argS 0 with
      | some a =>
        if !argIsScalarOrLit64 T a then .error (.unsupportedIrOp blk pos inst.op)
        else
        match tyKey with
        | some (.int true bw) =>
          let res := if bw.bits < 64 then .un (.sext bw.bits) .x a.expr else a.expr
          runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes res) path writes reads memId
        | some (.int false bw) =>
          let res := if bw.bits < 64 then .un (.zext bw.bits) .x a.expr else a.expr
          runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes res) path writes reads memId
        | some .bool =>
          runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes (.un (.zext 1) .x a.expr)) path writes reads memId
        | some .char =>
          runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes (.un (.zext 32) .x a.expr)) path writes reads memId
        | some (.ref _ u) | some (.ptr _ u) =>
          if !T.wide u then
            runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes a.expr) path writes reads memId
          else
            .error (.unsupportedIrOp blk pos inst.op)
        | _ => .error (.unsupportedIrOp blk pos inst.op)
      | none => .error (.unsupportedIrOp blk pos inst.op)
    | .checkBounds =>
      match argS 0, argS 1 with
      | some a, some b =>
        if !isNonNegArg nonNegVars a || !isNonNegArg nonNegVars b then
          .error (.trapMismatch blk 0#64 "checkBounds operands not proven non-negative")
        else
          let bad := SymCond.cmp .ule .x b.expr a.expr
          let trapOut : IrSymOutcome := { cond := normCond (simpAnd path bad), writes := writes, reads := reads, end_ := .trap .bounds inst.site }
          let okRest ← runIrInsts M f blk blocks nonNegVars rest (pos + 1) env (normCond (simpAnd path (simpNot bad))) writes reads memId
          .ok (trapOut :: okRest)
      | _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .panic k =>
      .ok [{ cond := path, writes := writes, reads := reads, end_ := .trap k inst.site }]
    | .load =>
      match argS 0, inst.ty with
      | some addr, some ty =>
        if (argIsNarrowPtr T addr).isNone then .error (.unsupportedIrOp blk pos inst.op)
        else
        let sz := (T.lay ty).size
        if scalarByteWidth T ty != some sz then .error (.unsupportedIrType ty)
        else
        match T.key ty, mwOfSize sz with
        | .bool, _ =>
          .error (.unsupportedIrOp blk pos inst.op)
        | .int signed bw, some mw =>
          let lwd := if signed || bw.bits == 64 then A64.Width.x else A64.Width.w
          let v := SymExpr.load memId mw signed lwd (simpConst addr.expr)
          let rdLog : SymRead := { memId := memId, addr := simpConst addr.expr, mw := mw }
          runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes v) path writes (rdLog :: reads) memId
        | .char, some mw =>
          let v := SymExpr.load memId mw false .w (simpConst addr.expr)
          let rdLog : SymRead := { memId := memId, addr := simpConst addr.expr, mw := mw }
          runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes v) path writes (rdLog :: reads) memId
        | .ref _ _, some mw | .ptr _ _, some mw =>
          let v := SymExpr.load memId mw false .x (simpConst addr.expr)
          let rdLog : SymRead := { memId := memId, addr := simpConst addr.expr, mw := mw }
          runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes v) path writes (rdLog :: reads) memId
        | _, _ => .error (.unsupportedIrType ty)
      | _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .store =>
      match argS 0, argS 1, inst.tys.getD 0 none with
      | some addr, some val, some pty =>
        match argIsNarrowPtr T addr with
        | some ptyA =>
          if ptyA != pty || !keyIsNarrowPtr T (T.key pty) then
            .error (.unsupportedIrOp blk pos inst.op)
          else
            let vty := T.pointee pty
            if !isScalarTy T vty || !argMatchesTy T vty val then
              .error (.unsupportedIrOp blk pos inst.op)
            else
              let sz := (T.lay vty).size
              if scalarByteWidth T vty != some sz then
                .error (.unsupportedIrType vty)
              else
                match mwOfSize sz with
                | some mw =>
                  let w : SymWrite := { id := memId, space := .irMem, addr := simpConst addr.expr, mw := mw, val := simpConst val.expr }
                  runIrInsts M f blk blocks nonNegVars rest (pos + 1) env path (w :: writes) reads (memId + 1)
                | none => .error (.unsupportedIrType vty)
        | none => .error (.unsupportedIrOp blk pos inst.op)
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .addrField i =>
      match inst.ty, argS 0, inst.tys.getD 0 none with
      | some rty, some addr, some pty =>
        match argIsNarrowPtr T addr with
        | some ptyA =>
          if ptyA != pty || !keyIsNarrowPtr T (T.key rty) then
            .error (.unsupportedIrOp blk pos inst.op)
          else
            let off := T.offset pty 0 i
            runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes (symAddrOffset addr.expr (BitVec.ofNat 64 off))) path writes reads memId
        | none => .error (.unsupportedIrOp blk pos inst.op)
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .addrEnumField v i =>
      match inst.ty, argS 0, inst.tys.getD 0 none with
      | some rty, some addr, some pty =>
        match argIsNarrowPtr T addr with
        | some ptyA =>
          if ptyA != pty || !keyIsNarrowPtr T (T.key rty) then
            .error (.unsupportedIrOp blk pos inst.op)
          else
            let off := T.offset pty v i
            runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes (symAddrOffset addr.expr (BitVec.ofNat 64 off))) path writes reads memId
        | none => .error (.unsupportedIrOp blk pos inst.op)
      | _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | .addrElem =>
      match inst.ty, argS 0, argS 1, inst.tys.getD 0 none with
      | some rty, some base, some idx, some pty =>
        match argIsNarrowPtr T base with
        | some ptyA =>
          if ptyA != pty || !argIsIntOrLit64 T idx || !keyIsNarrowPtr T (T.key rty) then
            .error (.unsupportedIrOp blk pos inst.op)
          else
            let stride := T.elem pty
            let off := simpConst (.bin .mul .x idx.expr (.const (BitVec.ofNat 64 stride)))
            runIrInsts M f blk blocks nonNegVars rest (pos + 1) (bindRes (.bin .add .x base.expr off)) path writes reads memId
        | none => .error (.unsupportedIrOp blk pos inst.op)
      | _, _, _, _ => .error (.unsupportedIrOp blk pos inst.op)
    | op => .error (.unsupportedIrOp blk pos op)

inductive A64OutcomeEnd where
  | atCut (cs : CutSpec)
  | ret
  | atStub (stubPc : BitVec 64) (stub : TrapStub)
  deriving DecidableEq, Repr

structure A64Outcome where
  cond : SymCond
  steps : Nat
  state : SymState
  end_ : A64OutcomeEnd

def runA64Paths (cfg : CheckConfig) (c : Code) (tenv : TrapEnv) (fm : FrameMode)
    (spVarId fpVarId : Nat) (initRegs : Fin 31 → SymExpr) (cuts : List CutSpec) (blk : Ir.Bid)
    (fuel : Nat) (ss : SymState) (allowEntryCut : Bool)
    : Except Refusal (List A64Outcome) :=
  match fuel with
  | 0 => .error (.stepLimit blk ss.pc)
  | fuel' + 1 =>
    match decodeTrapStub c tenv ss.pc with
    | some stub =>
      if ss.steps == 0 then
        .error (.trapMismatch blk ss.pc "cut pc is trap stub")
      else
        .ok [{ cond := ss.path, steps := ss.steps, state := ss, end_ := .atStub ss.pc stub }]
    | none =>
      let cutHit := if allowEntryCut then none else cuts.find? (fun cs => cs.pc == ss.pc)
      match cutHit with
      | some cs =>
        if ss.steps == 0 then .error (.badBranchTarget blk ss.pc cs.pc)
        else .ok [{ cond := ss.path, steps := ss.steps, state := ss, end_ := .atCut cs }]
      | none =>
        if !c.inBounds ss.pc 4 then .error (.badCodeBounds ss.pc)
        else
          match c.decodeAt ss.pc with
          | none =>
            match c.readU32 ss.pc with
            | some w => .error (.decodeFailed ss.pc w)
            | none => .error (.badCodeBounds ss.pc)
          | some (w, instr) =>
            match symStepA64 fm spVarId fpVarId initRegs ss w instr with
            | .error e => .error e
            | .ok (.next s') =>
              runA64Paths cfg c tenv fm spVarId fpVarId initRegs cuts blk fuel' s' false
            | .ok (.jump target s') =>
              if !c.inBounds target 4 then .error (.badBranchTarget blk ss.pc target)
              else runA64Paths cfg c tenv fm spVarId fpVarId initRegs cuts blk fuel' s' false
            | .ok (.ret s') =>
              .ok [{ cond := ss.path, steps := s'.steps, state := s', end_ := .ret }]
            | .ok (.branch cond takenPc fallPc s') =>
              let tc := normCond (simpAnd ss.path cond)
              let fc := normCond (simpAnd ss.path (simpNot cond))
              let tRes : Except Refusal (List A64Outcome) :=
                if unsat tc then .ok []
                else if !c.inBounds takenPc 4 then .error (.badBranchTarget blk ss.pc takenPc)
                else runA64Paths cfg c tenv fm spVarId fpVarId initRegs cuts blk fuel' { s' with pc := takenPc, path := tc } false
              let fRes : Except Refusal (List A64Outcome) :=
                if unsat fc then .ok []
                else if !c.inBounds fallPc 4 then .error (.badBranchTarget blk ss.pc fallPc)
                else runA64Paths cfg c tenv fm spVarId fpVarId initRegs cuts blk fuel' { s' with pc := fallPc, path := fc } false
              match tRes, fRes with
              | .ok xs, .ok ys => .ok (xs ++ ys)
              | .error e, _ => .error e
              | _, .error e => .error e

def writeValEq (mw : A64.MemWidth) (v1 v2 : SymExpr) : Bool :=
  match mw with
  | .x => simpConst v1 == simpConst v2
  | .w => simpConst (.un (.zext 32) .x v1) == simpConst (.un (.zext 32) .x v2)
  | .h => simpConst (.un (.zext 16) .x v1) == simpConst (.un (.zext 16) .x v2)
  | .b => simpConst (.un (.zext 8) .x v1) == simpConst (.un (.zext 8) .x v2)

def writeListsEq (ws1 ws2 : List SymWrite) : Bool :=
  let ir1 := ws1.filter (fun w => w.space == .irMem)
  let ir2 := ws2.filter (fun w => w.space == .irMem)
  ir1.length == ir2.length &&
  (ir1.zip ir2).all (fun (a, b) =>
    simpConst a.addr == simpConst b.addr &&
    a.mw == b.mw &&
    writeValEq a.mw a.val b.val)

def readsCovered (aReads irReads : List SymRead) : Bool :=
  aReads.all (fun ar =>
    irReads.any (fun ir =>
      ar.memId == ir.memId &&
      simpConst ar.addr == simpConst ir.addr &&
      ar.mw == ir.mw))

def exprsMatch (T : Ir.Types) (canonInts : List (Nat × Bool × Nat)) (ty : Ir.Ty) (mode : RepMode) (irE a64E : SymExpr) : Bool :=
  let i := simpCanon canonInts (simpConst irE)
  let a := simpCanon canonInts (simpConst a64E)
  if i == a then true
  else
    match mode, T.key ty with
    | .lowBits, .int _ bw =>
      simpConst (.un (.zext bw.bits) .x i) == simpConst (.un (.zext bw.bits) .x a)
    | _, _ => false

def readSymPlace (fm : FrameMode) (spVarId fpVarId : Nat) (ss : SymState) (p : CutPlace) : Option SymExpr :=
  match p with
  | .reg r => if r.toNat < 31 then some (ss.readGpr r .x) else none
  | .const v => some (.const v)
  | .slotSp off sz =>
    match mwOfSize sz with
    | none => none
    | some mw =>
      let addr := symAddrOffset ss.sp (BitVec.ofNat 64 off)
      match fm with
      | .frameless => none
      | .leafFrame _ =>
        match classifyAddr fm spVarId fpVarId addr sz with
        | some .frame => lookupFrameLoad fm spVarId fpVarId ss.writes addr mw false .x
        | _ => none

def checkCalleeSavedState (fm : FrameMode) (spVarId fpVarId : Nat)
    (initRegs : Fin 31 → SymExpr) (ss : SymState) (isTrapCall : Bool) : Except Refusal Unit := do
  for r in calleeSavedNoLr do
    if h : r.toNat < 31 then
      let cur := simpConst (ss.regs ⟨r.toNat, h⟩)
      let old := simpConst (initRegs ⟨r.toNat, h⟩)
      if r == A64.Reg.fp then
        match fm with
        | .frameless =>
          if cur != old then .error (.clobberedCalleeSaved r)
        | .leafFrame _ =>
          if cur != simpConst (.var fpVarId) then .error (.clobberedCalleeSaved r)
      else
        if cur != old then .error (.clobberedCalleeSaved r)
  if !isTrapCall then
    match fm with
    | .frameless =>
      if simpConst (ss.regs ⟨30, by decide⟩) != simpConst (initRegs ⟨30, by decide⟩) then
        .error (.clobberedCalleeSaved A64.Reg.lr)
    | .leafFrame _ =>
      let _ := spVarId
      pure ()

def checkMatchPair (M : Ir.Module) (fm : FrameMode) (spVarId fpVarId : Nat)
    (initRegs : Fin 31 → SymExpr) (canonInts : List (Nat × Bool × Nat)) (blk : Ir.Bid)
    (b0HasSetup : Bool)
    (ao : A64Outcome) (io : IrSymOutcome) : Except Refusal Unit := do
  let both := normCond (simpAnd ao.cond io.cond)
  if unsat both then return ()
  if ao.steps == 0 then
    .error (.stepLimit blk ao.state.pc)
  if !writeListsEq ao.state.writes io.writes then
    .error (.symMismatch blk "memory writes differ")
  if !readsCovered ao.state.reads io.reads then
    .error (.memAliasUnknown blk ao.state.pc)
  match ao.end_, io.end_ with
  | .ret, .ret val? =>
    match isConstSpDelta ao.state.sp spVarId with
    | some 0 => pure ()
    | _ => .error (.badSp ao.state.pc "sp not restored at ret")
    for r in calleeSavedRegs do
      if h : r.toNat < 31 then
        if simpConst (ao.state.regs ⟨r.toNat, h⟩) != simpConst (initRegs ⟨r.toNat, h⟩) then
          .error (.clobberedCalleeSaved r)
    match val? with
    | none => pure ()
    | some (rty, irE) =>
      let a64E := ao.state.readGpr 0#5 .x
      if !exprsMatch M.tab.types canonInts rty .canon irE a64E then
        .error (.symMismatch blk "return value in x0 differs")
  | .atCut cs, .jump tgtBlk args =>
    if cs.blk != tgtBlk || (cs.blk == 0 && b0HasSetup) then
      .error (.badBranchTarget blk ao.state.pc cs.pc)
    match isConstSpDelta ao.state.sp spVarId with
    | some d =>
      if d != cs.spDelta then
        .error (.badSp ao.state.pc "sp delta mismatch at cut")
    | none => .error (.badSp ao.state.pc "non-constant sp at cut")
    checkCalleeSavedState fm spVarId fpVarId initRegs ao.state false
    for b in cs.bindings do
      match args.find? (fun (v, _, _) => v == b.vid), readSymPlace fm spVarId fpVarId ao.state b.place with
      | some (_, ty, irE), some a64E =>
        if !keyEq M.tab.types (M.tab.types.key ty) (M.tab.types.key b.ty) then
          .error (.symMismatch blk s!"binding %{b.vid} type differs")
        else if !exprsMatch M.tab.types canonInts ty b.mode irE a64E then
          .error (.symMismatch blk s!"binding %{b.vid} differs")
      | _, _ => .error (.badLocHint blk b.vid "missing binding at cut")
  | .atStub stubPc stub, .trap kind site =>
    if stub.kind != kind then
      .error (.trapMismatch blk stubPc "trap kind differs")
    match stub with
    | .callHandler _ _ sNat =>
      if sNat ≥ 2 ^ 32 then
        .error (.trapMismatch blk stubPc "trap site out of u32 range")
      if site != some sNat then
        .error (.trapMismatch blk stubPc "trap site differs")
      match isConstSpDelta ao.state.sp spVarId with
      | some d =>
        if d != fm.bodySpDelta then
          .error (.badSp stubPc "sp mismatch at callHandler trap stub")
      | none => .error (.badSp stubPc "non-constant sp at callHandler trap stub")
      checkCalleeSavedState fm spVarId fpVarId initRegs ao.state true
    | .brkSite _ _ sOpt | .udfSite _ _ sOpt =>
      if sOpt != site then
        .error (.trapMismatch blk stubPc "trap site differs")
  | _, _ =>
    .error (.symMismatch blk "outcome kind mismatch")

def checkBlock (cfg : CheckConfig) (M : Ir.Module) (f : Ir.FnId) (c : Code) (tenv : TrapEnv)
    (fm : FrameMode) (cuts : List CutSpec) (blocks : Array Ir.Block) (afterFramePc : BitVec 64)
    (b0HasSetup : Bool) (cs : CutSpec) : Except Refusal Unit := do
  let b ← match blocks[cs.blk]? with
    | some blk => .ok blk
    | none => .error (.badBlockHint cs.blk "block index out of range")
  let spVarId : Nat := 10000
  let fpVarId : Nat := 10001
  let lrCurVarId : Nat := 10002
  let baseReg (i : Fin 31) : SymExpr := .var (20000 + i.val)
  let mut regs : Fin 31 → SymExpr := baseReg
  let mut irEnv : List (Ir.Vid × Ir.Ty × SymExpr) := []
  let mut nonNegVars : List Nat := []
  let mut canonInts : List (Nat × Bool × Nat) := []
  let mut nextVar : Nat := 40000
  for bind in cs.bindings do
    let (ve, vidOpt) : SymExpr × Option Nat := match bind.place with
      | .reg r =>
        if h : r.toNat < 31 then (baseReg ⟨r.toNat, h⟩, some (20000 + r.toNat))
        else (.var nextVar, some nextVar)
      | .const v => (.const v, none)
      | .slotSp _ _ => (.var nextVar, some nextVar)
    match vidOpt, bind.mode, M.tab.types.key bind.ty with
    | some nid, .canon, .int false bw =>
      if bw.bits < 64 then
        nonNegVars := nid :: nonNegVars
        canonInts := (nid, false, bw.bits) :: canonInts
    | some nid, .canon, .int true bw =>
      if bw.bits < 64 then
        canonInts := (nid, true, bw.bits) :: canonInts
    | some nid, .canon, .bool =>
      nonNegVars := nid :: nonNegVars
    | some nid, .canon, .char =>
      nonNegVars := nid :: nonNegVars
    | _, _, _ => pure ()
    let canonVe : SymExpr := match bind.mode, M.tab.types.key bind.ty with
      | .lowBits, .int true bw => if bw.bits < 64 then .un (.sext bw.bits) .x ve else ve
      | .lowBits, .int false bw => if bw.bits < 64 then .un (.zext bw.bits) .x ve else ve
      | .lowBits, .bool => .un (.zext 1) .x ve
      | .lowBits, .char => .un (.zext 32) .x ve
      | _, _ => ve
    nextVar := nextVar + 1
    irEnv := (bind.vid, bind.ty, canonVe) :: irEnv
  let initSpExpr : SymExpr := match fm with
    | .frameless => .var spVarId
    | .leafFrame locals => symAddrOffset (.var spVarId) (BitVec.ofInt 64 (-(16 + locals : Nat)))
  match fm with
  | .leafFrame _ =>
    regs := fun i =>
      if i.val == 29 then .var fpVarId
      else if i.val == 30 then .var lrCurVarId
      else regs i
  | .frameless => pure ()
  let ssInit : SymState := {
    regs := regs
    sp := initSpExpr
    pc := cs.pc
    flags := { n := .cmp .ne .x (.var 30000) (.const 0#64)
               z := .cmp .ne .x (.var 30001) (.const 0#64)
               c := .cmp .ne .x (.var 30002) (.const 0#64)
               v := .cmp .ne .x (.var 30003) (.const 0#64) }
    memId := 0
    writes := []
    reads := []
    path := .tt
    steps := 0
  }
  let ss0 ← match cs.blk == 0, fm with
    | true, .leafFrame _ =>
      if afterFramePc == cs.pc then .ok ssInit
      else
        let sPre := { ssInit with pc := afterFramePc }
        let sPost ← runPrologueSpills c fm spVarId fpVarId baseReg cs.pc 16 sPre
        .ok { sPost with steps := 0, reads := [] }
    | _, _ => .ok ssInit
  let irOuts ← runIrInsts M f cs.blk blocks nonNegVars b.insts.toList 0 irEnv .tt [] [] 0
  let a64Outs ← runA64Paths cfg c tenv fm spVarId fpVarId baseReg cuts cs.blk cfg.maxBlockSteps ss0 true
  if a64Outs.isEmpty then
    .error (.symMismatch cs.blk "no reachable a64 paths")
  for ao in a64Outs do
    for io in irOuts do
      checkMatchPair M fm spVarId fpVarId baseReg canonInts cs.blk b0HasSetup ao io

def checkLeaf (cfg : CheckConfig) (M : Ir.Module) (c : Code)
    (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) : Except Refusal Unit := do
  let (fm, cuts) ← resolveCuts M c hint tenv f
  let blocks ← match M.body? f with
    | some bs => .ok bs
    | none => .error (.missingBody f)
  checkLeafBodyOps M blocks
  let entryCut ← match cuts.head? with
    | some cs => .ok cs
    | none => .error (.badBlockHint 0 "missing entry cut")
  let afterFramePc ← checkPrologue c fm entryCut
  let b0HasSetup := fm != .frameless && hasNonNopSetup c entryCut.pc 16 afterFramePc
  for cs in cuts do
    checkBlock cfg M f c tenv fm cuts blocks afterFramePc b0HasSetup cs

end A64Leaf
