import A64.Syntax
import A64.State
import A64.Decode

namespace A64

def advance (s : State) : State :=
  s.setPc (s.pc + 4#64)

def isAligned (a : BitVec 64) (n : Nat) : Bool :=
  (a.toNat % n) == 0

private def addWithCarry (wd : Width) (a b : BitVec 64) (carryIn : Bool) : BitVec 64 × Nzcv :=
  match wd with
  | .w =>
    let x := a.setWidth 32
    let y := b.setWidth 32
    let cIn := if carryIn then 1 else 0
    let uSum := x.toNat + y.toNat + cIn
    let sSum := x.toInt + y.toInt + cIn
    let r : BitVec 32 := BitVec.ofNat 32 uSum
    let flags : Nzcv :=
      { n := r.msb
        z := r == 0#32
        c := r.toNat != uSum
        v := r.toInt != sSum }
    (r.setWidth 64, flags)
  | .x =>
    let cIn := if carryIn then 1 else 0
    let uSum := a.toNat + b.toNat + cIn
    let sSum := a.toInt + b.toInt + cIn
    let r : BitVec 64 := BitVec.ofNat 64 uSum
    let flags : Nzcv :=
      { n := r.msb
        z := r == 0#64
        c := r.toNat != uSum
        v := r.toInt != sSum }
    (r, flags)

private def evalAddSub (op : AddSubOp) (wd : Width) (a b : BitVec 64) : BitVec 64 × Option Nzcv :=
  match op with
  | .add  => ((addWithCarry wd a b false).1, none)
  | .adds =>
    let (r, f) := addWithCarry wd a b false
    (r, some f)
  | .sub  => ((addWithCarry wd a (~~~b) true).1, none)
  | .subs =>
    let (r, f) := addWithCarry wd a (~~~b) true
    (r, some f)

private def applyShift (wd : Width) (kind : ShiftKind) (v : BitVec 64) (amt : Nat) : BitVec 64 :=
  match wd with
  | .w =>
    let x := v.setWidth 32
    let k := amt % 32
    let r := match kind with
      | .lsl => x <<< k
      | .lsr => x >>> k
      | .asr => x.sshiftRight k
      | .ror => if k == 0 then x else (x >>> k) ||| (x <<< (32 - k))
    r.setWidth 64
  | .x =>
    let k := amt % 64
    match kind with
    | .lsl => v <<< k
    | .lsr => v >>> k
    | .asr => v.sshiftRight k
    | .ror => if k == 0 then v else (v >>> k) ||| (v <<< (64 - k))

private def applyExtend (v : BitVec 64) (ext : ExtendKind) (shift : Nat) : BitVec 64 :=
  let base : BitVec 64 := match ext with
    | .uxtb => (v.setWidth 8).setWidth 64
    | .uxth => (v.setWidth 16).setWidth 64
    | .uxtw => (v.setWidth 32).setWidth 64
    | .uxtx => v
    | .sxtb => (v.setWidth 8).signExtend 64
    | .sxth => (v.setWidth 16).signExtend 64
    | .sxtw => (v.setWidth 32).signExtend 64
    | .sxtx => v
  base <<< shift

private def evalLogic (op : LogicOp) (wd : Width) (a b : BitVec 64) : BitVec 64 × Option Nzcv :=
  let raw := match op with
    | .and_ | .ands => a &&& b
    | .orr          => a ||| b
    | .eor          => a ^^^ b
    | .bic  | .bics => a &&& ~~~b
    | .orn          => a ||| ~~~b
    | .eon          => a ^^^ ~~~b
  let res := State.maskWidth wd raw
  let flags := if op.setsFlags then
    let n := match wd with
      | .w => (res.setWidth 32).msb
      | .x => res.msb
    some { n := n, z := res == 0#64, c := false, v := false }
  else
    none
  (res, flags)

private def highestSetBit : Nat → Nat → Option Nat
  | _, 0 => none
  | x, i + 1 => if (x >>> i) &&& 1 == 1 then some i else highestSetBit x i

private def rorNat (x : Nat) (width r : Nat) : Nat :=
  let mask := 2 ^ width - 1
  let v := x &&& mask
  let k := r % width
  if k == 0 then v
  else ((v >>> k) ||| (v <<< (width - k))) &&& mask

private def replicateNat (elem : Nat) (esize total : Nat) : Nat :=
  let count := total / esize
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k ((acc <<< esize) ||| elem)
  go count 0

def decodeBitMasks (n : BitVec 1) (imms immr : BitVec 6) (immediate : Bool) (wd : Width)
    : Option (BitVec 64 × BitVec 64) :=
  let datasize := wd.bits
  let combined := (n.toNat <<< 6) ||| ((~~~imms).toNat &&& 0x3f)
  match highestSetBit combined 7 with
  | none => none
  | some len =>
    if len < 1 then none
    else
      let esize := 1 <<< len
      if esize > datasize then none
      else
        let levels := esize - 1
        let s := imms.toNat &&& levels
        let r := immr.toNat &&& levels
        if immediate && s == levels then none
        else
          let diff := (s + esize - r) &&& levels
          let welem := (1 <<< (s + 1)) - 1
          let telem := (1 <<< (diff + 1)) - 1
          let wmask := replicateNat (rorNat welem esize r) esize datasize
          let tmask := replicateNat telem esize datasize
          some (BitVec.ofNat 64 wmask, BitVec.ofNat 64 tmask)

private def rbitLoop (v : BitVec 64) (bits : Nat) : BitVec 64 :=
  let rec go (i : Nat) (acc : BitVec 64) : BitVec 64 :=
    if i >= bits then acc
    else
      let b := if v.getLsbD i then 1#64 <<< (bits - 1 - i) else 0#64
      go (i + 1) (acc ||| b)
  go 0 0#64

private def byteSwap32 (v : BitVec 32) : BitVec 32 :=
  let b0 := (v &&& 0x0000_00ff#32) <<< 24
  let b1 := (v &&& 0x0000_ff00#32) <<< 8
  let b2 := (v &&& 0x00ff_0000#32) >>> 8
  let b3 := (v &&& 0xff00_0000#32) >>> 24
  b0 ||| b1 ||| b2 ||| b3

private def rev16_32 (v : BitVec 32) : BitVec 32 :=
  let b0 := (v &&& 0x00ff_00ff#32) <<< 8
  let b1 := (v &&& 0xff00_ff00#32) >>> 8
  b0 ||| b1

private def clzLoop (v : BitVec 64) (bits : Nat) : Nat :=
  let rec go (i : Nat) (acc : Nat) : Nat :=
    if i >= bits then acc
    else if v.getLsbD (bits - 1 - i) then acc
    else go (i + 1) (acc + 1)
  go 0 0

private def evalBitOp (op : BitOp) (wd : Width) (v : BitVec 64) : BitVec 64 :=
  match op, wd with
  | .rbit, .w => rbitLoop (State.maskWidth .w v) 32
  | .rbit, .x => rbitLoop v 64
  | .rev16, .w => (rev16_32 (v.setWidth 32)).setWidth 64
  | .rev16, .x =>
    let lo := rev16_32 (v.setWidth 32)
    let hi := rev16_32 ((v >>> 32).setWidth 32)
    (hi.setWidth 64 <<< 32) ||| lo.setWidth 64
  | .rev32, .w => (byteSwap32 (v.setWidth 32)).setWidth 64
  | .rev32, .x =>
    let lo := byteSwap32 (v.setWidth 32)
    let hi := byteSwap32 ((v >>> 32).setWidth 32)
    (hi.setWidth 64 <<< 32) ||| lo.setWidth 64
  | .rev64, .w => 0#64
  | .rev64, .x =>
    let lo := byteSwap32 (v.setWidth 32)
    let hi := byteSwap32 ((v >>> 32).setWidth 32)
    (lo.setWidth 64 <<< 32) ||| hi.setWidth 64
  | .clz, .w => BitVec.ofNat 64 (clzLoop v 32)
  | .clz, .x => BitVec.ofNat 64 (clzLoop v 64)

private def evalUdiv (wd : Width) (a b : BitVec 64) : BitVec 64 :=
  let na := (State.maskWidth wd a).toNat
  let nb := (State.maskWidth wd b).toNat
  if nb == 0 then 0#64
  else State.maskWidth wd (BitVec.ofNat 64 (na / nb))

private def evalSdiv (wd : Width) (a b : BitVec 64) : BitVec 64 :=
  match wd with
  | .w =>
    let x := (a.setWidth 32).toInt
    let y := (b.setWidth 32).toInt
    if y == 0 then 0#64
    else (BitVec.ofInt 32 (Int.tdiv x y)).setWidth 64
  | .x =>
    let x := a.toInt
    let y := b.toInt
    if y == 0 then 0#64
    else BitVec.ofInt 64 (Int.tdiv x y)

private def evalExtr (wd : Width) (vn vm : BitVec 64) (lsb : Nat) : BitVec 64 :=
  match wd with
  | .w =>
    let concat := ((vn.setWidth 32).setWidth 64 <<< 32) ||| (vm.setWidth 32).setWidth 64
    State.maskWidth .w (concat >>> (lsb % 32))
  | .x =>
    let concat := (vn.setWidth 128 <<< 64) ||| vm.setWidth 128
    (concat >>> (lsb % 64)).setWidth 64

private def evalAddr (s : State) (mw : MemWidth) (addr : AddrMode)
    : Except FaultKind (BitVec 64 × Option (Reg × BitVec 64)) :=
  let checkSp (base : Reg) : Except FaultKind (BitVec 64) :=
    let bv := s.readGprSp base .x
    if base == Reg.sp && !isAligned bv 16 then
      Except.error .spAlign
    else
      Except.ok bv
  match addr with
  | .unsignedOff base imm12 =>
    match checkSp base with
    | .error e => .error e
    | .ok bv   => .ok (bv + (imm12.setWidth 64 <<< mw.scale), none)
  | .unscaledOff base imm9 =>
    match checkSp base with
    | .error e => .error e
    | .ok bv   => .ok (bv + imm9.signExtend 64, none)
  | .preIdx base imm9 =>
    match checkSp base with
    | .error e => .error e
    | .ok bv   =>
      let eff := bv + imm9.signExtend 64
      .ok (eff, some (base, eff))
  | .postIdx base imm9 =>
    match checkSp base with
    | .error e => .error e
    | .ok bv   =>
      let wb := bv + imm9.signExtend 64
      .ok (bv, some (base, wb))
  | .regOff base idx ext scaled =>
    match checkSp base with
    | .error e => .error e
    | .ok bv   =>
      let off := applyExtend (s.readGpr idx .x) ext (if scaled then mw.scale else 0)
      .ok (bv + off, none)

private def evalPairAddr (s : State) (wd : Width) (addr : PairAddrMode)
    : Except FaultKind (BitVec 64 × Option (Reg × BitVec 64)) :=
  let scale := match wd with | .w => 2 | .x => 3
  let checkSp (base : Reg) : Except FaultKind (BitVec 64) :=
    let bv := s.readGprSp base .x
    if base == Reg.sp && !isAligned bv 16 then
      Except.error .spAlign
    else
      Except.ok bv
  match addr with
  | .off base imm7 =>
    match checkSp base with
    | .error e => .error e
    | .ok bv   => .ok (bv + (imm7.signExtend 64 <<< scale), none)
  | .preIdx base imm7 =>
    match checkSp base with
    | .error e => .error e
    | .ok bv   =>
      let eff := bv + (imm7.signExtend 64 <<< scale)
      .ok (eff, some (base, eff))
  | .postIdx base imm7 =>
    match checkSp base with
    | .error e => .error e
    | .ok bv   =>
      let wb := bv + (imm7.signExtend 64 <<< scale)
      .ok (bv, some (base, wb))

private def wbHasAlias (rt : Reg) (wb : Option (Reg × BitVec 64)) : Bool :=
  match wb with
  | some (base, _) => base != Reg.sp && rt == base
  | none           => false

def applyWb (s : State) (wb : Option (Reg × BitVec 64)) : State :=
  match wb with
  | some (base, val) => s.writeGprSp base .x val
  | none             => s

private def readMem (s : State) (mw : MemWidth) (addr : BitVec 64) : Option (BitVec 64) :=
  match mw with
  | .b => (s.readU8 addr).map (fun v => v.setWidth 64)
  | .h => (s.readU16 addr).map (fun v => v.setWidth 64)
  | .w => (s.readU32 addr).map (fun v => v.setWidth 64)
  | .x => s.readU64 addr

private def readMemSigned (s : State) (mw : MemWidth) (wd : Width) (addr : BitVec 64) : Option (BitVec 64) :=
  match mw with
  | .b => (s.readU8 addr).map (fun v => State.maskWidth wd (v.signExtend 64))
  | .h => (s.readU16 addr).map (fun v => State.maskWidth wd (v.signExtend 64))
  | .w => (s.readU32 addr).map (fun v => State.maskWidth wd (v.signExtend 64))
  | .x => s.readU64 addr

private def checkMapped (s : State) (addr : BitVec 64) : Nat → Bool
  | 0     => true
  | n + 1 => (s.mem addr).isSome && checkMapped s (addr + 1#64) n

def writeMem (s : State) (mw : MemWidth) (addr : BitVec 64) (val : BitVec 64) : State :=
  match mw with
  | .b => s.writeU8 addr (val.setWidth 8)
  | .h => s.writeU16 addr (val.setWidth 16)
  | .w => s.writeU32 addr (val.setWidth 32)
  | .x => s.writeU64 addr val

def execInstr (s : State) (rawWord : BitVec 32) (instr : Instr) : StepOut :=
  match instr with
  | .movWide op wd rd imm16 hw =>
    let sh := hw.toNat * 16
    let shifted := imm16.setWidth 64 <<< sh
    let res := match op with
      | .movz => State.maskWidth wd shifted
      | .movn => State.maskWidth wd (~~~shifted)
      | .movk =>
        let mask := ~~~(0xffff#64 <<< sh)
        State.maskWidth wd ((s.readGpr rd wd &&& mask) ||| shifted)
    .next (advance (s.writeGpr rd wd res))
  | .addSubImm op wd rd rn imm12 sh =>
    let a := s.readGprSp rn wd
    let b := if sh then imm12.setWidth 64 <<< 12 else imm12.setWidth 64
    let (res, fl) := evalAddSub op wd a b
    let s1 := if op.setsFlags then s.writeGpr rd wd res else s.writeGprSp rd wd res
    let s2 := match fl with | some f => s1.setNzcv f | none => s1
    .next (advance s2)
  | .addSubReg op wd rd rn rm shift imm6 =>
    let a := s.readGpr rn wd
    let b := applyShift wd shift (s.readGpr rm wd) imm6.toNat
    let (res, fl) := evalAddSub op wd a b
    let s1 := s.writeGpr rd wd res
    let s2 := match fl with | some f => s1.setNzcv f | none => s1
    .next (advance s2)
  | .addSubExt op wd rd rn rm ext imm3 =>
    let a := s.readGprSp rn wd
    let b := applyExtend (s.readGpr rm wd) ext imm3.toNat
    let (res, fl) := evalAddSub op wd a b
    let s1 := if op.setsFlags then s.writeGpr rd wd res else s.writeGprSp rd wd res
    let s2 := match fl with | some f => s1.setNzcv f | none => s1
    .next (advance s2)
  | .logicImm op wd rd rn n immr imms =>
    match decodeBitMasks n imms immr true wd with
    | none => .fault (.illegalInsn rawWord) s
    | some (wmask, _) =>
      let a := s.readGpr rn wd
      let (res, fl) := evalLogic op wd a wmask
      let s1 := if op.setsFlags then s.writeGpr rd wd res else s.writeGprSp rd wd res
      let s2 := match fl with | some f => s1.setNzcv f | none => s1
      .next (advance s2)
  | .logicReg op wd rd rn rm shift imm6 =>
    let a := s.readGpr rn wd
    let b := applyShift wd shift (s.readGpr rm wd) imm6.toNat
    let (res, fl) := evalLogic op wd a b
    let s1 := s.writeGpr rd wd res
    let s2 := match fl with | some f => s1.setNzcv f | none => s1
    .next (advance s2)
  | .bitfield op wd rd rn n immr imms =>
    match decodeBitMasks n imms immr false wd with
    | none => .fault (.illegalInsn rawWord) s
    | some (wmask, tmask) =>
      let src := s.readGpr rn wd
      let dst := match op with
        | .bfm => s.readGpr rd wd
        | _    => 0#64
      let bot := (dst &&& ~~~wmask) ||| (applyShift wd .ror src immr.toNat &&& wmask)
      let res := match op with
        | .ubfm => State.maskWidth wd (bot &&& tmask)
        | .bfm  => State.maskWidth wd ((dst &&& ~~~tmask) ||| (bot &&& tmask))
        | .sbfm =>
          let st := imms.toNat
          let topBit := match wd with
            | .w => (src.setWidth 32).getLsbD st
            | .x => src.getLsbD st
          let top := if topBit then State.maskWidth wd (~~~0#64) else 0#64
          State.maskWidth wd ((top &&& ~~~tmask) ||| (bot &&& tmask))
      .next (advance (s.writeGpr rd wd res))
  | .extr wd rd rn rm _ imms =>
    let res := evalExtr wd (s.readGpr rn wd) (s.readGpr rm wd) imms.toNat
    .next (advance (s.writeGpr rd wd res))
  | .shiftReg op wd rd rn rm =>
    let res := applyShift wd op (s.readGpr rn wd) (s.readGpr rm wd).toNat
    .next (advance (s.writeGpr rd wd res))
  | .madd wd rd rn rm ra =>
    let res := State.maskWidth wd (s.readGpr ra wd + s.readGpr rn wd * s.readGpr rm wd)
    .next (advance (s.writeGpr rd wd res))
  | .msub wd rd rn rm ra =>
    let res := State.maskWidth wd (s.readGpr ra wd - s.readGpr rn wd * s.readGpr rm wd)
    .next (advance (s.writeGpr rd wd res))
  | .smaddl rd rn rm ra =>
    let a := (s.readGpr rn .w).setWidth 32 |>.signExtend 64
    let b := (s.readGpr rm .w).setWidth 32 |>.signExtend 64
    let c := s.readGpr ra .x
    .next (advance (s.writeGpr rd .x (c + a * b)))
  | .smsubl rd rn rm ra =>
    let a := (s.readGpr rn .w).setWidth 32 |>.signExtend 64
    let b := (s.readGpr rm .w).setWidth 32 |>.signExtend 64
    let c := s.readGpr ra .x
    .next (advance (s.writeGpr rd .x (c - a * b)))
  | .umaddl rd rn rm ra =>
    let a := (s.readGpr rn .w).setWidth 32 |>.setWidth 64
    let b := (s.readGpr rm .w).setWidth 32 |>.setWidth 64
    let c := s.readGpr ra .x
    .next (advance (s.writeGpr rd .x (c + a * b)))
  | .umsubl rd rn rm ra =>
    let a := (s.readGpr rn .w).setWidth 32 |>.setWidth 64
    let b := (s.readGpr rm .w).setWidth 32 |>.setWidth 64
    let c := s.readGpr ra .x
    .next (advance (s.writeGpr rd .x (c - a * b)))
  | .smulh rd rn rm =>
    let p : BitVec 128 := BitVec.ofInt 128 ((s.readGpr rn .x).toInt * (s.readGpr rm .x).toInt)
    .next (advance (s.writeGpr rd .x (p.extractLsb' 64 64)))
  | .umulh rd rn rm =>
    let p : Nat := (s.readGpr rn .x).toNat * (s.readGpr rm .x).toNat
    .next (advance (s.writeGpr rd .x (BitVec.ofNat 64 (p / 2 ^ 64))))
  | .udiv wd rd rn rm =>
    .next (advance (s.writeGpr rd wd (evalUdiv wd (s.readGpr rn wd) (s.readGpr rm wd))))
  | .sdiv wd rd rn rm =>
    .next (advance (s.writeGpr rd wd (evalSdiv wd (s.readGpr rn wd) (s.readGpr rm wd))))
  | .bitOp op wd rd rn =>
    match op, wd with
    | .rev64, .w => .fault (.illegalInsn rawWord) s
    | _, _ => .next (advance (s.writeGpr rd wd (evalBitOp op wd (s.readGpr rn wd))))
  | .condSel op wd rd rn rm cond =>
    let res := if Nzcv.condHolds cond s.nzcv then
      s.readGpr rn wd
    else
      let b := s.readGpr rm wd
      match op with
      | .csel  => b
      | .csinc => State.maskWidth wd (b + 1#64)
      | .csinv => State.maskWidth wd (~~~b)
      | .csneg => State.maskWidth wd (0#64 - b)
    .next (advance (s.writeGpr rd wd res))
  | .condCmpReg isSub wd rn rm nzcv cond =>
    let f := if Nzcv.condHolds cond s.nzcv then
      let a := s.readGpr rn wd
      let b := s.readGpr rm wd
      if isSub then (addWithCarry wd a (~~~b) true).2 else (addWithCarry wd a b false).2
    else
      Nzcv.ofBitVec nzcv
    .next (advance (s.setNzcv f))
  | .condCmpImm isSub wd rn imm5 nzcv cond =>
    let f := if Nzcv.condHolds cond s.nzcv then
      let a := s.readGpr rn wd
      let b := imm5.setWidth 64
      if isSub then (addWithCarry wd a (~~~b) true).2 else (addWithCarry wd a b false).2
    else
      Nzcv.ofBitVec nzcv
    .next (advance (s.setNzcv f))
  | .b imm26 =>
    .next (s.setPc (s.pc + (imm26.signExtend 64 <<< 2)))
  | .bl imm26 =>
    let s1 := s.writeGpr Reg.lr .x (s.pc + 4#64)
    .next (s1.setPc (s.pc + (imm26.signExtend 64 <<< 2)))
  | .bCond cond imm19 =>
    if Nzcv.condHolds cond s.nzcv then
      .next (s.setPc (s.pc + (imm19.signExtend 64 <<< 2)))
    else
      .next (advance s)
  | .cbz wd rt imm19 =>
    if s.readGpr rt wd == 0#64 then
      .next (s.setPc (s.pc + (imm19.signExtend 64 <<< 2)))
    else
      .next (advance s)
  | .cbnz wd rt imm19 =>
    if s.readGpr rt wd != 0#64 then
      .next (s.setPc (s.pc + (imm19.signExtend 64 <<< 2)))
    else
      .next (advance s)
  | .tbz rt b imm14 =>
    if !(s.readGpr rt .x).getLsbD b.toNat then
      .next (s.setPc (s.pc + (imm14.signExtend 64 <<< 2)))
    else
      .next (advance s)
  | .tbnz rt b imm14 =>
    if (s.readGpr rt .x).getLsbD b.toNat then
      .next (s.setPc (s.pc + (imm14.signExtend 64 <<< 2)))
    else
      .next (advance s)
  | .br rn =>
    .next (s.setPc (s.readGpr rn .x))
  | .blr rn =>
    let target := s.readGpr rn .x
    let s1 := s.writeGpr Reg.lr .x (s.pc + 4#64)
    .next (s1.setPc target)
  | .ret rn =>
    .next (s.setPc (s.readGpr rn .x))
  | .adr rd imm21 =>
    .next (advance (s.writeGpr rd .x (s.pc + imm21.signExtend 64)))
  | .adrp rd imm21 =>
    let page := s.pc &&& ~~~0xfff#64
    .next (advance (s.writeGpr rd .x (page + (imm21.signExtend 64 <<< 12))))
  | .ldrLit wd rt imm19 =>
    let addr := s.pc + (imm19.signExtend 64 <<< 2)
    let mw := match wd with | .w => MemWidth.w | .x => MemWidth.x
    match readMem s mw addr with
    | none   => .fault (.memUnmapped addr) s
    | some v => .next (advance (s.writeGpr rt wd v))
  | .ldrswLit rt imm19 =>
    let addr := s.pc + (imm19.signExtend 64 <<< 2)
    match readMemSigned s .w .x addr with
    | none   => .fault (.memUnmapped addr) s
    | some v => .next (advance (s.writeGpr rt .x v))
  | .ldr mw rt addr =>
    match evalAddr s mw addr with
    | .error e => .fault e s
    | .ok (eff, wb) =>
      if wbHasAlias rt wb then .unmodeled rawWord s
      else
        match readMem s mw eff with
        | none   => .fault (.memUnmapped eff) s
        | some v => .next (advance ((applyWb s wb).writeGpr rt mw.toWidth v))
  | .ldrs mw wd rt addr =>
    match evalAddr s mw addr with
    | .error e => .fault e s
    | .ok (eff, wb) =>
      if wbHasAlias rt wb then .unmodeled rawWord s
      else
        match readMemSigned s mw wd eff with
        | none   => .fault (.memUnmapped eff) s
        | some v => .next (advance ((applyWb s wb).writeGpr rt wd v))
  | .str mw rt addr =>
    match evalAddr s mw addr with
    | .error e => .fault e s
    | .ok (eff, wb) =>
      if wbHasAlias rt wb then .unmodeled rawWord s
      else if !checkMapped s eff mw.bytes then .fault (.memUnmapped eff) s
      else
        let val := s.readGpr rt mw.toWidth
        .next (advance (writeMem (applyWb s wb) mw eff val))
  | .ldp wd rt1 rt2 addr =>
    if rt1 == rt2 && rt1 != Reg.zr then .unmodeled rawWord s
    else
      match evalPairAddr s wd addr with
      | .error e => .fault e s
      | .ok (eff, wb) =>
        if wbHasAlias rt1 wb || wbHasAlias rt2 wb then .unmodeled rawWord s
        else
          let mw := match wd with | .w => MemWidth.w | .x => MemWidth.x
          let off2 : BitVec 64 := match wd with | .w => 4#64 | .x => 8#64
          match readMem s mw eff with
          | none    => .fault (.memUnmapped eff) s
          | some v1 =>
            match readMem s mw (eff + off2) with
            | none    => .fault (.memUnmapped (eff + off2)) s
            | some v2 =>
              let s1 := (applyWb s wb).writeGpr rt1 wd v1
              .next (advance (s1.writeGpr rt2 wd v2))
  | .stp wd rt1 rt2 addr =>
    match evalPairAddr s wd addr with
    | .error e => .fault e s
    | .ok (eff, wb) =>
      if wbHasAlias rt1 wb || wbHasAlias rt2 wb then .unmodeled rawWord s
      else
        let mw := match wd with | .w => MemWidth.w | .x => MemWidth.x
        let off2 : BitVec 64 := match wd with | .w => 4#64 | .x => 8#64
        match checkMapped s eff mw.bytes, checkMapped s (eff + off2) mw.bytes with
        | false, _ => .fault (.memUnmapped eff) s
        | true, false => .fault (.memUnmapped (eff + off2)) s
        | true, true =>
          let v1 := s.readGpr rt1 wd
          let v2 := s.readGpr rt2 wd
          let s1 := writeMem (applyWb s wb) mw eff v1
          .next (advance (writeMem s1 mw (eff + off2) v2))
  | .prfm op addr =>
    match evalAddr s .x addr with
    | .error e      => .fault e s
    | .ok (eff, _)  => .ask (.prefetch op eff) s
  | .ldar mw rt rn =>
    let addr := s.readGprSp rn .x
    .ask (.atomic .load mw .acquire addr 0#64 0#64 rt Reg.zr rn) s
  | .stlr mw rt rn =>
    let addr := s.readGprSp rn .x
    let val := s.readGpr rt mw.toWidth
    .ask (.atomic .store mw .release addr val 0#64 rt Reg.zr rn) s
  | .ldaxr mw rt rn =>
    let addr := s.readGprSp rn .x
    .ask (.atomic .ldaxr mw .acquire addr 0#64 0#64 rt Reg.zr rn) s
  | .stlxr mw rs rt rn =>
    let addr := s.readGprSp rn .x
    let val := s.readGpr rt mw.toWidth
    .ask (.atomic .stlxr mw .release addr val 0#64 rt rs rn) s
  | .clrex imm4 =>
    .ask (.clrex imm4) s
  | .lse op mw ord rs rt rn =>
    let addr := s.readGprSp rn .x
    let val := s.readGpr rs mw.toWidth
    let aop := match op with
      | .ldadd => AtomicOp.ldadd
      | .ldclr => AtomicOp.ldclr
      | .ldeor => AtomicOp.ldeor
      | .ldset => AtomicOp.ldset
      | .swp   => AtomicOp.swp
    .ask (.atomic aop mw ord addr val 0#64 rt rs rn) s
  | .cas mw ord rs rt rn =>
    let addr := s.readGprSp rn .x
    let cmp := s.readGpr rs mw.toWidth
    let val := s.readGpr rt mw.toWidth
    .ask (.atomic .cas mw ord addr val cmp rt rs rn) s
  | .barrier kind =>
    .ask (.barrier kind) s
  | .hint .nop =>
    .next (advance s)
  | .hint kind =>
    .ask (.hint kind) s
  | .pac kind =>
    .ask (.pac kind) s
  | .mrs rt sr =>
    .ask (.sysRead sr rt) s
  | .msr sr rt =>
    .ask (.sysWrite sr rt) s
  | .msrImm op1 crm op2 =>
    .ask (.pstateWrite op1 crm op2) s
  | .cacheOp kind op1 crm op2 rt =>
    .ask (.cacheOp kind op1 crm op2 (s.readGpr rt .x)) s
  | .tlbOp op1 crm op2 rt =>
    .ask (.tlbOp op1 crm op2 (s.readGpr rt .x)) s
  | .svc imm16 =>
    .trap (.svc imm16) s
  | .hvc imm16 =>
    .trap (.hvc imm16) s
  | .smc imm16 =>
    .trap (.smc imm16) s
  | .brk imm16 =>
    .trap (.brk imm16) s
  | .eret =>
    .ask .eret s
  | .udf imm16 =>
    .fault (.udf imm16) s

def step (s : State) : StepOut :=
  if !isAligned s.pc 4 then
    .fault .pcAlign s
  else
    match s.readU32 s.pc with
    | none => .fault (.memUnmapped s.pc) s
    | some rawWord =>
      match decode rawWord with
      | none       => .fault (.illegalInsn rawWord) s
      | some instr => execInstr s rawWord instr

end A64
