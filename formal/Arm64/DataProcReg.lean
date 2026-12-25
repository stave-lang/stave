import Arm64.Base

namespace Arm64

inductive DataProcRegInst where
  | andShifted  (is64 : Bool) (rd rn rm : GprIdx) (shift : ShiftType) (imm6 : BitVec 6)
  | bicShifted  (is64 : Bool) (rd rn rm : GprIdx) (shift : ShiftType) (imm6 : BitVec 6)
  | orrShifted  (is64 : Bool) (rd rn rm : GprIdx) (shift : ShiftType) (imm6 : BitVec 6)
  | ornShifted  (is64 : Bool) (rd rn rm : GprIdx) (shift : ShiftType) (imm6 : BitVec 6)
  | eorShifted  (is64 : Bool) (rd rn rm : GprIdx) (shift : ShiftType) (imm6 : BitVec 6)
  | eonShifted  (is64 : Bool) (rd rn rm : GprIdx) (shift : ShiftType) (imm6 : BitVec 6)
  | andsShifted (is64 : Bool) (rd rn rm : GprIdx) (shift : ShiftType) (imm6 : BitVec 6)
  | bicsShifted (is64 : Bool) (rd rn rm : GprIdx) (shift : ShiftType) (imm6 : BitVec 6)
  | addShifted  (is64 : Bool) (rd rn rm : GprIdx) (shift : ShiftType) (imm6 : BitVec 6)
  | addsShifted (is64 : Bool) (rd rn rm : GprIdx) (shift : ShiftType) (imm6 : BitVec 6)
  | subShifted  (is64 : Bool) (rd rn rm : GprIdx) (shift : ShiftType) (imm6 : BitVec 6)
  | subsShifted (is64 : Bool) (rd rn rm : GprIdx) (shift : ShiftType) (imm6 : BitVec 6)
  | addExt      (is64 : Bool) (rd rn rm : GprIdx) (extend : ExtendType) (imm3 : BitVec 3)
  | addsExt     (is64 : Bool) (rd rn rm : GprIdx) (extend : ExtendType) (imm3 : BitVec 3)
  | subExt      (is64 : Bool) (rd rn rm : GprIdx) (extend : ExtendType) (imm3 : BitVec 3)
  | subsExt     (is64 : Bool) (rd rn rm : GprIdx) (extend : ExtendType) (imm3 : BitVec 3)
  | adc         (is64 : Bool) (rd rn rm : GprIdx)
  | adcs        (is64 : Bool) (rd rn rm : GprIdx)
  | sbc         (is64 : Bool) (rd rn rm : GprIdx)
  | sbcs        (is64 : Bool) (rd rn rm : GprIdx)
  | rmif        (rn : GprIdx) (imm6 : BitVec 6) (mask : BitVec 4)
  | setf8       (rn : GprIdx)
  | setf16      (rn : GprIdx)
  | ccmnReg     (is64 : Bool) (rn rm : GprIdx) (cond : Cond) (nzcv : BitVec 4)
  | ccmpReg     (is64 : Bool) (rn rm : GprIdx) (cond : Cond) (nzcv : BitVec 4)
  | ccmnImm     (is64 : Bool) (rn : GprIdx) (imm5 : BitVec 5) (cond : Cond) (nzcv : BitVec 4)
  | ccmpImm     (is64 : Bool) (rn : GprIdx) (imm5 : BitVec 5) (cond : Cond) (nzcv : BitVec 4)
  | csel        (is64 : Bool) (rd rn rm : GprIdx) (cond : Cond)
  | csinc       (is64 : Bool) (rd rn rm : GprIdx) (cond : Cond)
  | csinv       (is64 : Bool) (rd rn rm : GprIdx) (cond : Cond)
  | csneg       (is64 : Bool) (rd rn rm : GprIdx) (cond : Cond)
  | madd        (is64 : Bool) (rd rn rm ra : GprIdx)
  | msub        (is64 : Bool) (rd rn rm ra : GprIdx)
  | smaddl      (rd rn rm ra : GprIdx)
  | smsubl      (rd rn rm ra : GprIdx)
  | smulh       (rd rn rm : GprIdx)
  | umaddl      (rd rn rm ra : GprIdx)
  | umsubl      (rd rn rm ra : GprIdx)
  | umulh       (rd rn rm : GprIdx)
  | udiv        (is64 : Bool) (rd rn rm : GprIdx)
  | sdiv        (is64 : Bool) (rd rn rm : GprIdx)
  | lslv        (is64 : Bool) (rd rn rm : GprIdx)
  | lsrv        (is64 : Bool) (rd rn rm : GprIdx)
  | asrv        (is64 : Bool) (rd rn rm : GprIdx)
  | rorv        (is64 : Bool) (rd rn rm : GprIdx)
  | crc32b      (rd rn rm : GprIdx)
  | crc32h      (rd rn rm : GprIdx)
  | crc32w      (rd rn rm : GprIdx)
  | crc32x      (rd rn rm : GprIdx)
  | crc32cb     (rd rn rm : GprIdx)
  | crc32ch     (rd rn rm : GprIdx)
  | crc32cw     (rd rn rm : GprIdx)
  | crc32cx     (rd rn rm : GprIdx)
  | rbit        (is64 : Bool) (rd rn : GprIdx)
  | rev16       (is64 : Bool) (rd rn : GprIdx)
  | rev32       (is64 : Bool) (rd rn : GprIdx)
  | rev64       (rd rn : GprIdx)
  | clz         (is64 : Bool) (rd rn : GprIdx)
  | cls         (is64 : Bool) (rd rn : GprIdx)
  | cnt         (is64 : Bool) (rd rn : GprIdx)
  | ctz         (is64 : Bool) (rd rn : GprIdx)
  | abs         (is64 : Bool) (rd rn : GprIdx)
  | smax        (is64 : Bool) (rd rn rm : GprIdx)
  | smin        (is64 : Bool) (rd rn rm : GprIdx)
  | umax        (is64 : Bool) (rd rn rm : GprIdx)
  | umin        (is64 : Bool) (rd rn rm : GprIdx)
  deriving DecidableEq, Repr

private def sfBit (is64 : Bool) : BitVec 1 :=
  if is64 then 1#1 else 0#1

private def mkLogical (is64 : Bool) (opc : BitVec 2) (shift : ShiftType) (nBit : BitVec 1)
    (rm : GprIdx) (imm6 : BitVec 6) (rn rd : GprIdx) : BitVec 32 :=
  sfBit is64 ++ opc ++ 0b01010#5 ++ shift.encode ++ nBit ++ rm ++ imm6 ++ rn ++ rd

private def mkAddSubShifted (is64 : Bool) (op s : BitVec 1) (shift : ShiftType)
    (rm : GprIdx) (imm6 : BitVec 6) (rn rd : GprIdx) : BitVec 32 :=
  sfBit is64 ++ op ++ s ++ 0b01011#5 ++ shift.encode ++ 0#1 ++ rm ++ imm6 ++ rn ++ rd

private def mkAddSubExt (is64 : Bool) (op s : BitVec 1)
    (rm : GprIdx) (extend : ExtendType) (imm3 : BitVec 3) (rn rd : GprIdx) : BitVec 32 :=
  sfBit is64 ++ op ++ s ++ 0b01011001#8 ++ rm ++ extend.encode ++ imm3 ++ rn ++ rd

private def mkCarry (is64 : Bool) (op s : BitVec 1) (rm rn rd : GprIdx) : BitVec 32 :=
  sfBit is64 ++ op ++ s ++ 0b11010000#8 ++ rm ++ 0#6 ++ rn ++ rd

private def mkRmif (rn : GprIdx) (imm6 : BitVec 6) (mask : BitVec 4) : BitVec 32 :=
  0b10111010000#11 ++ imm6 ++ 0b00001#5 ++ rn ++ 0#1 ++ mask

private def mkSetf (sz : BitVec 1) (rn : GprIdx) : BitVec 32 :=
  0b00111010000000000#17 ++ sz ++ 0b0010#4 ++ rn ++ 0b01101#5

private def mkCondCmp (is64 : Bool) (op : BitVec 1) (rmOrImm : BitVec 5)
    (cond : Cond) (isImm : BitVec 1) (rn : GprIdx) (nzcv : BitVec 4) : BitVec 32 :=
  sfBit is64 ++ op ++ 0b111010010#9 ++ rmOrImm ++ cond.toBits ++ isImm ++ 0#1 ++ rn ++ 0#1 ++ nzcv

private def mkCondSel (is64 : Bool) (op : BitVec 1) (rm : GprIdx)
    (cond : Cond) (op2 : BitVec 2) (rn rd : GprIdx) : BitVec 32 :=
  sfBit is64 ++ op ++ 0b011010100#9 ++ rm ++ cond.toBits ++ op2 ++ rn ++ rd

private def mkData3Src (is64 : Bool) (op31 : BitVec 3) (rm : GprIdx)
    (o0 : BitVec 1) (ra rn rd : GprIdx) : BitVec 32 :=
  sfBit is64 ++ 0b0011011#7 ++ op31 ++ rm ++ o0 ++ ra ++ rn ++ rd

private def mkData2Src (is64 : Bool) (rm : GprIdx) (opcode : BitVec 6)
    (rn rd : GprIdx) : BitVec 32 :=
  sfBit is64 ++ 0b0011010110#10 ++ rm ++ opcode ++ rn ++ rd

private def mkData1Src (is64 : Bool) (opcode : BitVec 6)
    (rn rd : GprIdx) : BitVec 32 :=
  sfBit is64 ++ 0b101101011000000#15 ++ opcode ++ rn ++ rd

def encodeDataProcReg : DataProcRegInst → Option (BitVec 32)
  | .andShifted  is64 rd rn rm shift imm6 =>
    if !is64 && imm6.toNat ≥ 32 then none else some (mkLogical is64 0#2 shift 0#1 rm imm6 rn rd)
  | .bicShifted  is64 rd rn rm shift imm6 =>
    if !is64 && imm6.toNat ≥ 32 then none else some (mkLogical is64 0#2 shift 1#1 rm imm6 rn rd)
  | .orrShifted  is64 rd rn rm shift imm6 =>
    if !is64 && imm6.toNat ≥ 32 then none else some (mkLogical is64 1#2 shift 0#1 rm imm6 rn rd)
  | .ornShifted  is64 rd rn rm shift imm6 =>
    if !is64 && imm6.toNat ≥ 32 then none else some (mkLogical is64 1#2 shift 1#1 rm imm6 rn rd)
  | .eorShifted  is64 rd rn rm shift imm6 =>
    if !is64 && imm6.toNat ≥ 32 then none else some (mkLogical is64 2#2 shift 0#1 rm imm6 rn rd)
  | .eonShifted  is64 rd rn rm shift imm6 =>
    if !is64 && imm6.toNat ≥ 32 then none else some (mkLogical is64 2#2 shift 1#1 rm imm6 rn rd)
  | .andsShifted is64 rd rn rm shift imm6 =>
    if !is64 && imm6.toNat ≥ 32 then none else some (mkLogical is64 3#2 shift 0#1 rm imm6 rn rd)
  | .bicsShifted is64 rd rn rm shift imm6 =>
    if !is64 && imm6.toNat ≥ 32 then none else some (mkLogical is64 3#2 shift 1#1 rm imm6 rn rd)
  | .addShifted  is64 rd rn rm shift imm6 =>
    if shift == .ror || (!is64 && imm6.toNat ≥ 32) then none
    else some (mkAddSubShifted is64 0#1 0#1 shift rm imm6 rn rd)
  | .addsShifted is64 rd rn rm shift imm6 =>
    if shift == .ror || (!is64 && imm6.toNat ≥ 32) then none
    else some (mkAddSubShifted is64 0#1 1#1 shift rm imm6 rn rd)
  | .subShifted  is64 rd rn rm shift imm6 =>
    if shift == .ror || (!is64 && imm6.toNat ≥ 32) then none
    else some (mkAddSubShifted is64 1#1 0#1 shift rm imm6 rn rd)
  | .subsShifted is64 rd rn rm shift imm6 =>
    if shift == .ror || (!is64 && imm6.toNat ≥ 32) then none
    else some (mkAddSubShifted is64 1#1 1#1 shift rm imm6 rn rd)
  | .addExt  is64 rd rn rm extend imm3 =>
    if imm3.toNat > 4 then none else some (mkAddSubExt is64 0#1 0#1 rm extend imm3 rn rd)
  | .addsExt is64 rd rn rm extend imm3 =>
    if imm3.toNat > 4 then none else some (mkAddSubExt is64 0#1 1#1 rm extend imm3 rn rd)
  | .subExt  is64 rd rn rm extend imm3 =>
    if imm3.toNat > 4 then none else some (mkAddSubExt is64 1#1 0#1 rm extend imm3 rn rd)
  | .subsExt is64 rd rn rm extend imm3 =>
    if imm3.toNat > 4 then none else some (mkAddSubExt is64 1#1 1#1 rm extend imm3 rn rd)
  | .adc  is64 rd rn rm => some (mkCarry is64 0#1 0#1 rm rn rd)
  | .adcs is64 rd rn rm => some (mkCarry is64 0#1 1#1 rm rn rd)
  | .sbc  is64 rd rn rm => some (mkCarry is64 1#1 0#1 rm rn rd)
  | .sbcs is64 rd rn rm => some (mkCarry is64 1#1 1#1 rm rn rd)
  | .rmif rn imm6 mask  => some (mkRmif rn imm6 mask)
  | .setf8 rn           => some (mkSetf 0#1 rn)
  | .setf16 rn          => some (mkSetf 1#1 rn)
  | .ccmnReg is64 rn rm cond nzcv   => some (mkCondCmp is64 0#1 rm cond 0#1 rn nzcv)
  | .ccmpReg is64 rn rm cond nzcv   => some (mkCondCmp is64 1#1 rm cond 0#1 rn nzcv)
  | .ccmnImm is64 rn imm5 cond nzcv => some (mkCondCmp is64 0#1 imm5 cond 1#1 rn nzcv)
  | .ccmpImm is64 rn imm5 cond nzcv => some (mkCondCmp is64 1#1 imm5 cond 1#1 rn nzcv)
  | .csel  is64 rd rn rm cond => some (mkCondSel is64 0#1 rm cond 0#2 rn rd)
  | .csinc is64 rd rn rm cond => some (mkCondSel is64 0#1 rm cond 1#2 rn rd)
  | .csinv is64 rd rn rm cond => some (mkCondSel is64 1#1 rm cond 0#2 rn rd)
  | .csneg is64 rd rn rm cond => some (mkCondSel is64 1#1 rm cond 1#2 rn rd)
  | .madd   is64 rd rn rm ra => some (mkData3Src is64 0#3 rm 0#1 ra rn rd)
  | .msub   is64 rd rn rm ra => some (mkData3Src is64 0#3 rm 1#1 ra rn rd)
  | .smaddl rd rn rm ra      => some (mkData3Src true 1#3 rm 0#1 ra rn rd)
  | .smsubl rd rn rm ra      => some (mkData3Src true 1#3 rm 1#1 ra rn rd)
  | .smulh  rd rn rm         => some (mkData3Src true 2#3 rm 0#1 31#5 rn rd)
  | .umaddl rd rn rm ra      => some (mkData3Src true 5#3 rm 0#1 ra rn rd)
  | .umsubl rd rn rm ra      => some (mkData3Src true 5#3 rm 1#1 ra rn rd)
  | .umulh  rd rn rm         => some (mkData3Src true 6#3 rm 0#1 31#5 rn rd)
  | .udiv is64 rd rn rm => some (mkData2Src is64 rm 0x02#6 rn rd)
  | .sdiv is64 rd rn rm => some (mkData2Src is64 rm 0x03#6 rn rd)
  | .lslv is64 rd rn rm => some (mkData2Src is64 rm 0x08#6 rn rd)
  | .lsrv is64 rd rn rm => some (mkData2Src is64 rm 0x09#6 rn rd)
  | .asrv is64 rd rn rm => some (mkData2Src is64 rm 0x0a#6 rn rd)
  | .rorv is64 rd rn rm => some (mkData2Src is64 rm 0x0b#6 rn rd)
  | .crc32b  rd rn rm   => some (mkData2Src false rm 0x10#6 rn rd)
  | .crc32h  rd rn rm   => some (mkData2Src false rm 0x11#6 rn rd)
  | .crc32w  rd rn rm   => some (mkData2Src false rm 0x12#6 rn rd)
  | .crc32x  rd rn rm   => some (mkData2Src true  rm 0x13#6 rn rd)
  | .crc32cb rd rn rm   => some (mkData2Src false rm 0x14#6 rn rd)
  | .crc32ch rd rn rm   => some (mkData2Src false rm 0x15#6 rn rd)
  | .crc32cw rd rn rm   => some (mkData2Src false rm 0x16#6 rn rd)
  | .crc32cx rd rn rm   => some (mkData2Src true  rm 0x17#6 rn rd)
  | .smax is64 rd rn rm => some (mkData2Src is64 rm 0x18#6 rn rd)
  | .umax is64 rd rn rm => some (mkData2Src is64 rm 0x19#6 rn rd)
  | .smin is64 rd rn rm => some (mkData2Src is64 rm 0x1a#6 rn rd)
  | .umin is64 rd rn rm => some (mkData2Src is64 rm 0x1b#6 rn rd)
  | .rbit  is64 rd rn   => some (mkData1Src is64 0x00#6 rn rd)
  | .rev16 is64 rd rn   => some (mkData1Src is64 0x01#6 rn rd)
  | .rev32 is64 rd rn   => some (mkData1Src is64 0x02#6 rn rd)
  | .rev64 rd rn        => some (mkData1Src true 0x03#6 rn rd)
  | .clz   is64 rd rn   => some (mkData1Src is64 0x04#6 rn rd)
  | .cls   is64 rd rn   => some (mkData1Src is64 0x05#6 rn rd)
  | .ctz   is64 rd rn   => some (mkData1Src is64 0x06#6 rn rd)
  | .cnt   is64 rd rn   => some (mkData1Src is64 0x07#6 rn rd)
  | .abs   is64 rd rn   => some (mkData1Src is64 0x08#6 rn rd)

def decodeDataProcReg (w : BitVec 32) : Option DataProcRegInst :=
  let sf := w.getLsbD 31
  let op := w.getLsbD 30
  let sBit := w.getLsbD 29
  let opc := BitVec.extractLsb' 29 2 w
  let grp28_24 := BitVec.extractLsb' 24 5 w
  let grp28_21 := BitVec.extractLsb' 21 8 w
  let shiftBits := BitVec.extractLsb' 22 2 w
  let bit21 := w.getLsbD 21
  let rm := BitVec.extractLsb' 16 5 w
  let imm6 := BitVec.extractLsb' 10 6 w
  let imm3 := BitVec.extractLsb' 10 3 w
  let opt3 := BitVec.extractLsb' 13 3 w
  let rn := BitVec.extractLsb' 5 5 w
  let rd := BitVec.extractLsb' 0 5 w
  if grp28_24 == 0b01010#5 then
    if !sf && imm6.toNat ≥ 32 then none
    else
      let st := ShiftType.decode shiftBits
      match opc.toNat, bit21 with
      | 0, false => some (.andShifted  sf rd rn rm st imm6)
      | 0, true  => some (.bicShifted  sf rd rn rm st imm6)
      | 1, false => some (.orrShifted  sf rd rn rm st imm6)
      | 1, true  => some (.ornShifted  sf rd rn rm st imm6)
      | 2, false => some (.eorShifted  sf rd rn rm st imm6)
      | 2, true  => some (.eonShifted  sf rd rn rm st imm6)
      | 3, false => some (.andsShifted sf rd rn rm st imm6)
      | 3, true  => some (.bicsShifted sf rd rn rm st imm6)
      | _, _     => none
  else if grp28_24 == 0b01011#5 then
    if !bit21 then
      let st := ShiftType.decode shiftBits
      if st == .ror || (!sf && imm6.toNat ≥ 32) then none
      else
        match op, sBit with
        | false, false => some (.addShifted  sf rd rn rm st imm6)
        | false, true  => some (.addsShifted sf rd rn rm st imm6)
        | true,  false => some (.subShifted  sf rd rn rm st imm6)
        | true,  true  => some (.subsShifted sf rd rn rm st imm6)
    else
      if shiftBits != 0#2 || imm3.toNat > 4 then none
      else
        let et := ExtendType.decode opt3
        match op, sBit with
        | false, false => some (.addExt  sf rd rn rm et imm3)
        | false, true  => some (.addsExt sf rd rn rm et imm3)
        | true,  false => some (.subExt  sf rd rn rm et imm3)
        | true,  true  => some (.subsExt sf rd rn rm et imm3)
  else if grp28_24 == 0b11011#5 then
    if op || sBit then none
    else
      let op31 := BitVec.extractLsb' 21 3 w
      let o0 := w.getLsbD 15
      let ra := BitVec.extractLsb' 10 5 w
      match op31.toNat, o0, sf with
      | 0, false, _    => some (.madd sf rd rn rm ra)
      | 0, true,  _    => some (.msub sf rd rn rm ra)
      | 1, false, true => some (.smaddl rd rn rm ra)
      | 1, true,  true => some (.smsubl rd rn rm ra)
      | 2, false, true => if ra == 31#5 then some (.smulh rd rn rm) else none
      | 5, false, true => some (.umaddl rd rn rm ra)
      | 5, true,  true => some (.umsubl rd rn rm ra)
      | 6, false, true => if ra == 31#5 then some (.umulh rd rn rm) else none
      | _, _, _        => none
  else if grp28_21 == 0b11010000#8 then
    if imm6 == 0#6 then
      match op, sBit with
      | false, false => some (.adc  sf rd rn rm)
      | false, true  => some (.adcs sf rd rn rm)
      | true,  false => some (.sbc  sf rd rn rm)
      | true,  true  => some (.sbcs sf rd rn rm)
    else if sf && !op && sBit && BitVec.extractLsb' 10 5 w == 0b00001#5 && !w.getLsbD 4 then
      some (.rmif rn (BitVec.extractLsb' 15 6 w) (BitVec.extractLsb' 0 4 w))
    else if !sf && !op && sBit && rm == 0#5 && !w.getLsbD 15 &&
        BitVec.extractLsb' 10 4 w == 0b0010#4 && rd == 0b01101#5 then
      if w.getLsbD 14 then some (.setf16 rn) else some (.setf8 rn)
    else none
  else if grp28_21 == 0b11010010#8 then
    if !sBit || w.getLsbD 10 || w.getLsbD 4 then none
    else
      let cond := Cond.fromBits (BitVec.extractLsb' 12 4 w)
      let nzcv := BitVec.extractLsb' 0 4 w
      let isImm := w.getLsbD 11
      match op, isImm with
      | false, false => some (.ccmnReg sf rn rm cond nzcv)
      | true,  false => some (.ccmpReg sf rn rm cond nzcv)
      | false, true  => some (.ccmnImm sf rn rm cond nzcv)
      | true,  true  => some (.ccmpImm sf rn rm cond nzcv)
  else if grp28_21 == 0b11010100#8 then
    if sBit then none
    else
      let cond := Cond.fromBits (BitVec.extractLsb' 12 4 w)
      let op2 := BitVec.extractLsb' 10 2 w
      match op, op2.toNat with
      | false, 0 => some (.csel  sf rd rn rm cond)
      | false, 1 => some (.csinc sf rd rn rm cond)
      | true,  0 => some (.csinv sf rd rn rm cond)
      | true,  1 => some (.csneg sf rd rn rm cond)
      | _, _     => none
  else if grp28_21 == 0b11010110#8 then
    if sBit then none
    else if !op then
      match imm6.toNat, sf with
      | 0x02, _     => some (.udiv sf rd rn rm)
      | 0x03, _     => some (.sdiv sf rd rn rm)
      | 0x08, _     => some (.lslv sf rd rn rm)
      | 0x09, _     => some (.lsrv sf rd rn rm)
      | 0x0a, _     => some (.asrv sf rd rn rm)
      | 0x0b, _     => some (.rorv sf rd rn rm)
      | 0x10, false => some (.crc32b  rd rn rm)
      | 0x11, false => some (.crc32h  rd rn rm)
      | 0x12, false => some (.crc32w  rd rn rm)
      | 0x13, true  => some (.crc32x  rd rn rm)
      | 0x14, false => some (.crc32cb rd rn rm)
      | 0x15, false => some (.crc32ch rd rn rm)
      | 0x16, false => some (.crc32cw rd rn rm)
      | 0x17, true  => some (.crc32cx rd rn rm)
      | 0x18, _     => some (.smax sf rd rn rm)
      | 0x19, _     => some (.umax sf rd rn rm)
      | 0x1a, _     => some (.smin sf rd rn rm)
      | 0x1b, _     => some (.umin sf rd rn rm)
      | _, _        => none
    else if rm != 0#5 then none
    else
      match imm6.toNat, sf with
      | 0x00, _    => some (.rbit  sf rd rn)
      | 0x01, _    => some (.rev16 sf rd rn)
      | 0x02, _    => some (.rev32 sf rd rn)
      | 0x03, true => some (.rev64 rd rn)
      | 0x04, _    => some (.clz   sf rd rn)
      | 0x05, _    => some (.cls   sf rd rn)
      | 0x06, _    => some (.ctz   sf rd rn)
      | 0x07, _    => some (.cnt   sf rd rn)
      | 0x08, _    => some (.abs   sf rd rn)
      | _, _       => none
  else none

def udiv64 (x y : BitVec 64) : BitVec 64 :=
  if y == 0#64 then 0#64 else BitVec.ofNat 64 (x.toNat / y.toNat)

def udiv32 (x y : BitVec 32) : BitVec 32 :=
  if y == 0#32 then 0#32 else BitVec.ofNat 32 (x.toNat / y.toNat)

def sdiv64 (x y : BitVec 64) : BitVec 64 :=
  if y == 0#64 then 0#64
  else if x == 0x8000000000000000#64 && y == 0xffffffffffffffff#64 then 0x8000000000000000#64
  else BitVec.ofInt 64 (x.toInt.tdiv y.toInt)

def sdiv32 (x y : BitVec 32) : BitVec 32 :=
  if y == 0#32 then 0#32
  else if x == 0x80000000#32 && y == 0xffffffff#32 then 0x80000000#32
  else BitVec.ofInt 32 (x.toInt.tdiv y.toInt)

def smulh64 (x y : BitVec 64) : BitVec 64 :=
  BitVec.extractLsb' 64 64 (BitVec.ofInt 128 (x.toInt * y.toInt))

def umulh64 (x y : BitVec 64) : BitVec 64 :=
  BitVec.extractLsb' 64 64 (BitVec.ofNat 128 (x.toNat * y.toNat))

def crcStep (poly acc : BitVec 32) : BitVec 32 :=
  let shifted := BitVec.ushiftRight acc 1
  if acc.getLsbD 0 then shifted ^^^ poly else shifted

def crcIter (poly acc : BitVec 32) : Nat → BitVec 32
  | 0 => acc
  | n + 1 => crcIter poly (crcStep poly acc) n

def crcByte (poly acc : BitVec 32) (b : BitVec 8) : BitVec 32 :=
  crcIter poly (acc ^^^ BitVec.zeroExtend 32 b) 8

def crcBytes (poly acc : BitVec 32) (val : BitVec 64) : Nat → Nat → BitVec 32
  | _, 0 => acc
  | offset, n + 1 =>
    let b := BitVec.extractLsb' offset 8 val
    crcBytes poly (crcByte poly acc b) val (offset + 8) n

def crc32Poly : BitVec 32 := 0xedb88320#32
def crc32cPoly : BitVec 32 := 0x82f63b78#32

def rbit64 (x : BitVec 64) : BitVec 64 := x.reverse
def rbit32 (x : BitVec 32) : BitVec 32 := x.reverse

def revBytes16 (x : BitVec 16) : BitVec 16 :=
  BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x

def rev16In32 (x : BitVec 32) : BitVec 32 :=
  revBytes16 (BitVec.extractLsb' 16 16 x) ++ revBytes16 (BitVec.extractLsb' 0 16 x)

def rev16In64 (x : BitVec 64) : BitVec 64 :=
  rev16In32 (BitVec.extractLsb' 32 32 x) ++ rev16In32 (BitVec.extractLsb' 0 32 x)

def revBytes32 (x : BitVec 32) : BitVec 32 :=
  BitVec.extractLsb' 0 8 x ++
  BitVec.extractLsb' 8 8 x ++
  BitVec.extractLsb' 16 8 x ++
  BitVec.extractLsb' 24 8 x

def rev32In64 (x : BitVec 64) : BitVec 64 :=
  revBytes32 (BitVec.extractLsb' 32 32 x) ++ revBytes32 (BitVec.extractLsb' 0 32 x)

def revBytes64 (x : BitVec 64) : BitVec 64 :=
  BitVec.extractLsb' 0 8 x ++
  BitVec.extractLsb' 8 8 x ++
  BitVec.extractLsb' 16 8 x ++
  BitVec.extractLsb' 24 8 x ++
  BitVec.extractLsb' 32 8 x ++
  BitVec.extractLsb' 40 8 x ++
  BitVec.extractLsb' 48 8 x ++
  BitVec.extractLsb' 56 8 x

def clzAux {n : Nat} (x : BitVec n) : Nat → Nat
  | 0 => 0
  | k + 1 => if x.getLsbD k then 0 else 1 + clzAux x k

def clz64 (x : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (clzAux x 64)
def clz32 (x : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (clzAux x 32)

def cls64 (x : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (clzAux (if x.msb then ~~~x else x) 64 - 1)

def cls32 (x : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (clzAux (if x.msb then ~~~x else x) 32 - 1)

def ctz64 (x : BitVec 64) : BitVec 64 := clz64 x.reverse
def ctz32 (x : BitVec 32) : BitVec 32 := clz32 x.reverse

def popcntAux {n : Nat} (x : BitVec n) : Nat → Nat
  | 0 => 0
  | k + 1 => (if x.getLsbD k then 1 else 0) + popcntAux x k

def cnt64 (x : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (popcntAux x 64)
def cnt32 (x : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (popcntAux x 32)

def abs64 (x : BitVec 64) : BitVec 64 := if x.msb then 0#64 - x else x
def abs32 (x : BitVec 32) : BitVec 32 := if x.msb then 0#32 - x else x

def nzcvFromLogical64 (res : BitVec 64) : Nzcv :=
  { n := res.msb, z := res == 0#64, c := false, v := false }

def nzcvFromLogical32 (res : BitVec 32) : Nzcv :=
  { n := res.msb, z := res == 0#32, c := false, v := false }

private def execLogical (is64 setFlags : Bool) (rd rn rm : GprIdx)
    (shift : ShiftType) (imm6 : BitVec 6)
    (op64 : BitVec 64 → BitVec 64 → BitVec 64)
    (op32 : BitVec 32 → BitVec 32 → BitVec 32)
    (s : ArchState) : ArchState :=
  if is64 then
    let a := readGpr64 s rn
    let b := ShiftType.shift64 shift (readGpr64 s rm) imm6.toNat
    let res := op64 a b
    let s' := writeGpr64 s rd res
    if setFlags then setNzcv s' (nzcvFromLogical64 res) else s'
  else
    let a := readGpr32 s rn
    let b := ShiftType.shift32 shift (readGpr32 s rm) (imm6.toNat % 32)
    let res := op32 a b
    let s' := writeGpr32 s rd res
    if setFlags then setNzcv s' (nzcvFromLogical32 res) else s'

private def execAddSubShifted (is64 isSub setFlags : Bool) (rd rn rm : GprIdx)
    (shift : ShiftType) (imm6 : BitVec 6) (s : ArchState) : ArchState :=
  if is64 then
    let a := readGpr64 s rn
    let b := ShiftType.shift64 shift (readGpr64 s rm) imm6.toNat
    let (res, flags) := addWithCarry64 a (if isSub then ~~~b else b) isSub
    let s' := writeGpr64 s rd res
    if setFlags then setNzcv s' flags else s'
  else
    let a := readGpr32 s rn
    let b := ShiftType.shift32 shift (readGpr32 s rm) (imm6.toNat % 32)
    let (res, flags) := addWithCarry32 a (if isSub then ~~~b else b) isSub
    let s' := writeGpr32 s rd res
    if setFlags then setNzcv s' flags else s'

private def execAddSubExt (is64 isSub setFlags : Bool) (rd rn rm : GprIdx)
    (extend : ExtendType) (imm3 : BitVec 3) (s : ArchState) : ArchState :=
  if is64 then
    let a := readGprOrSp64 s rn
    let b := ExtendType.extendReg64 (readGpr64 s rm) extend imm3.toNat
    let (res, flags) := addWithCarry64 a (if isSub then ~~~b else b) isSub
    if setFlags then setNzcv (writeGpr64 s rd res) flags else writeGprOrSp64 s rd res
  else
    let a := readGprOrSp32 s rn
    let b := ExtendType.extendReg32 (readGpr32 s rm) extend imm3.toNat
    let (res, flags) := addWithCarry32 a (if isSub then ~~~b else b) isSub
    if setFlags then setNzcv (writeGpr32 s rd res) flags else writeGprOrSp32 s rd res

private def execCarry (is64 isSub setFlags : Bool) (rd rn rm : GprIdx) (s : ArchState) : ArchState :=
  let cin := s.pstate.c
  if is64 then
    let a := readGpr64 s rn
    let b := readGpr64 s rm
    let (res, flags) := addWithCarry64 a (if isSub then ~~~b else b) cin
    let s' := writeGpr64 s rd res
    if setFlags then setNzcv s' flags else s'
  else
    let a := readGpr32 s rn
    let b := readGpr32 s rm
    let (res, flags) := addWithCarry32 a (if isSub then ~~~b else b) cin
    let s' := writeGpr32 s rd res
    if setFlags then setNzcv s' flags else s'

private def execCondCmp (is64 isSub isImm : Bool) (rn : GprIdx) (rmOrImm : BitVec 5)
    (cond : Cond) (nzcv : BitVec 4) (s : ArchState) : ArchState :=
  let flags :=
    if Cond.conditionHolds cond (getNzcv s) then
      if is64 then
        let a := readGpr64 s rn
        let b := if isImm then BitVec.zeroExtend 64 rmOrImm else readGpr64 s rmOrImm
        (addWithCarry64 a (if isSub then ~~~b else b) isSub).2
      else
        let a := readGpr32 s rn
        let b := if isImm then BitVec.zeroExtend 32 rmOrImm else readGpr32 s rmOrImm
        (addWithCarry32 a (if isSub then ~~~b else b) isSub).2
    else
      Nzcv.fromBitVec4 nzcv
  setNzcv s flags

private def execCondSel (is64 : Bool) (rd rn rm : GprIdx) (cond : Cond)
    (elseOp64 : BitVec 64 → BitVec 64)
    (elseOp32 : BitVec 32 → BitVec 32)
    (s : ArchState) : ArchState :=
  let take := Cond.conditionHolds cond (getNzcv s)
  if is64 then
    writeGpr64 s rd (if take then readGpr64 s rn else elseOp64 (readGpr64 s rm))
  else
    writeGpr32 s rd (if take then readGpr32 s rn else elseOp32 (readGpr32 s rm))

def execDataProcReg (inst : DataProcRegInst) (s : ArchState) : Except Fault ArchState :=
  .ok <| match inst with
  | .andShifted  is64 rd rn rm st imm6 => execLogical is64 false rd rn rm st imm6 (· &&& ·) (· &&& ·) s
  | .bicShifted  is64 rd rn rm st imm6 => execLogical is64 false rd rn rm st imm6 (fun a b => a &&& ~~~b) (fun a b => a &&& ~~~b) s
  | .orrShifted  is64 rd rn rm st imm6 => execLogical is64 false rd rn rm st imm6 (· ||| ·) (· ||| ·) s
  | .ornShifted  is64 rd rn rm st imm6 => execLogical is64 false rd rn rm st imm6 (fun a b => a ||| ~~~b) (fun a b => a ||| ~~~b) s
  | .eorShifted  is64 rd rn rm st imm6 => execLogical is64 false rd rn rm st imm6 (· ^^^ ·) (· ^^^ ·) s
  | .eonShifted  is64 rd rn rm st imm6 => execLogical is64 false rd rn rm st imm6 (fun a b => a ^^^ ~~~b) (fun a b => a ^^^ ~~~b) s
  | .andsShifted is64 rd rn rm st imm6 => execLogical is64 true  rd rn rm st imm6 (· &&& ·) (· &&& ·) s
  | .bicsShifted is64 rd rn rm st imm6 => execLogical is64 true  rd rn rm st imm6 (fun a b => a &&& ~~~b) (fun a b => a &&& ~~~b) s
  | .addShifted  is64 rd rn rm st imm6 => execAddSubShifted is64 false false rd rn rm st imm6 s
  | .addsShifted is64 rd rn rm st imm6 => execAddSubShifted is64 false true  rd rn rm st imm6 s
  | .subShifted  is64 rd rn rm st imm6 => execAddSubShifted is64 true  false rd rn rm st imm6 s
  | .subsShifted is64 rd rn rm st imm6 => execAddSubShifted is64 true  true  rd rn rm st imm6 s
  | .addExt  is64 rd rn rm et imm3 => execAddSubExt is64 false false rd rn rm et imm3 s
  | .addsExt is64 rd rn rm et imm3 => execAddSubExt is64 false true  rd rn rm et imm3 s
  | .subExt  is64 rd rn rm et imm3 => execAddSubExt is64 true  false rd rn rm et imm3 s
  | .subsExt is64 rd rn rm et imm3 => execAddSubExt is64 true  true  rd rn rm et imm3 s
  | .adc  is64 rd rn rm => execCarry is64 false false rd rn rm s
  | .adcs is64 rd rn rm => execCarry is64 false true  rd rn rm s
  | .sbc  is64 rd rn rm => execCarry is64 true  false rd rn rm s
  | .sbcs is64 rd rn rm => execCarry is64 true  true  rd rn rm s
  | .rmif rn imm6 mask =>
    let rot := BitVec.rotateRight (readGpr64 s rn) imm6.toNat
    setNzcv s
      { n := if mask.getLsbD 3 then rot.getLsbD 3 else s.pstate.n
        z := if mask.getLsbD 2 then rot.getLsbD 2 else s.pstate.z
        c := if mask.getLsbD 1 then rot.getLsbD 1 else s.pstate.c
        v := if mask.getLsbD 0 then rot.getLsbD 0 else s.pstate.v }
  | .setf8 rn =>
    let op := readGpr32 s rn
    setNzcv s
      { n := op.getLsbD 7
        z := BitVec.extractLsb' 0 8 op == 0#8
        c := s.pstate.c
        v := op.getLsbD 8 != op.getLsbD 7 }
  | .setf16 rn =>
    let op := readGpr32 s rn
    setNzcv s
      { n := op.getLsbD 15
        z := BitVec.extractLsb' 0 16 op == 0#16
        c := s.pstate.c
        v := op.getLsbD 16 != op.getLsbD 15 }
  | .ccmnReg is64 rn rm cond nzcv   => execCondCmp is64 false false rn rm cond nzcv s
  | .ccmpReg is64 rn rm cond nzcv   => execCondCmp is64 true  false rn rm cond nzcv s
  | .ccmnImm is64 rn imm5 cond nzcv => execCondCmp is64 false true  rn imm5 cond nzcv s
  | .ccmpImm is64 rn imm5 cond nzcv => execCondCmp is64 true  true  rn imm5 cond nzcv s
  | .csel  is64 rd rn rm cond => execCondSel is64 rd rn rm cond id id s
  | .csinc is64 rd rn rm cond => execCondSel is64 rd rn rm cond (· + 1#64) (· + 1#32) s
  | .csinv is64 rd rn rm cond => execCondSel is64 rd rn rm cond (~~~·) (~~~·) s
  | .csneg is64 rd rn rm cond => execCondSel is64 rd rn rm cond (fun x => ~~~x + 1#64) (fun x => ~~~x + 1#32) s
  | .madd is64 rd rn rm ra =>
    if is64 then writeGpr64 s rd (readGpr64 s ra + readGpr64 s rn * readGpr64 s rm)
    else writeGpr32 s rd (readGpr32 s ra + readGpr32 s rn * readGpr32 s rm)
  | .msub is64 rd rn rm ra =>
    if is64 then writeGpr64 s rd (readGpr64 s ra - readGpr64 s rn * readGpr64 s rm)
    else writeGpr32 s rd (readGpr32 s ra - readGpr32 s rn * readGpr32 s rm)
  | .smaddl rd rn rm ra =>
    let n64 := BitVec.signExtend 64 (readGpr32 s rn)
    let m64 := BitVec.signExtend 64 (readGpr32 s rm)
    writeGpr64 s rd (readGpr64 s ra + n64 * m64)
  | .smsubl rd rn rm ra =>
    let n64 := BitVec.signExtend 64 (readGpr32 s rn)
    let m64 := BitVec.signExtend 64 (readGpr32 s rm)
    writeGpr64 s rd (readGpr64 s ra - n64 * m64)
  | .smulh rd rn rm =>
    writeGpr64 s rd (smulh64 (readGpr64 s rn) (readGpr64 s rm))
  | .umaddl rd rn rm ra =>
    let n64 := BitVec.zeroExtend 64 (readGpr32 s rn)
    let m64 := BitVec.zeroExtend 64 (readGpr32 s rm)
    writeGpr64 s rd (readGpr64 s ra + n64 * m64)
  | .umsubl rd rn rm ra =>
    let n64 := BitVec.zeroExtend 64 (readGpr32 s rn)
    let m64 := BitVec.zeroExtend 64 (readGpr32 s rm)
    writeGpr64 s rd (readGpr64 s ra - n64 * m64)
  | .umulh rd rn rm =>
    writeGpr64 s rd (umulh64 (readGpr64 s rn) (readGpr64 s rm))
  | .udiv is64 rd rn rm =>
    if is64 then writeGpr64 s rd (udiv64 (readGpr64 s rn) (readGpr64 s rm))
    else writeGpr32 s rd (udiv32 (readGpr32 s rn) (readGpr32 s rm))
  | .sdiv is64 rd rn rm =>
    if is64 then writeGpr64 s rd (sdiv64 (readGpr64 s rn) (readGpr64 s rm))
    else writeGpr32 s rd (sdiv32 (readGpr32 s rn) (readGpr32 s rm))
  | .lslv is64 rd rn rm =>
    if is64 then writeGpr64 s rd (readGpr64 s rn <<< ((readGpr64 s rm).toNat % 64))
    else writeGpr32 s rd (readGpr32 s rn <<< ((readGpr32 s rm).toNat % 32))
  | .lsrv is64 rd rn rm =>
    if is64 then writeGpr64 s rd (BitVec.ushiftRight (readGpr64 s rn) ((readGpr64 s rm).toNat % 64))
    else writeGpr32 s rd (BitVec.ushiftRight (readGpr32 s rn) ((readGpr32 s rm).toNat % 32))
  | .asrv is64 rd rn rm =>
    if is64 then writeGpr64 s rd (BitVec.sshiftRight (readGpr64 s rn) ((readGpr64 s rm).toNat % 64))
    else writeGpr32 s rd (BitVec.sshiftRight (readGpr32 s rn) ((readGpr32 s rm).toNat % 32))
  | .rorv is64 rd rn rm =>
    if is64 then writeGpr64 s rd (BitVec.rotateRight (readGpr64 s rn) ((readGpr64 s rm).toNat % 64))
    else writeGpr32 s rd (BitVec.rotateRight (readGpr32 s rn) ((readGpr32 s rm).toNat % 32))
  | .crc32b  rd rn rm => writeGpr32 s rd (crcBytes crc32Poly  (readGpr32 s rn) (readGpr64 s rm) 0 1)
  | .crc32h  rd rn rm => writeGpr32 s rd (crcBytes crc32Poly  (readGpr32 s rn) (readGpr64 s rm) 0 2)
  | .crc32w  rd rn rm => writeGpr32 s rd (crcBytes crc32Poly  (readGpr32 s rn) (readGpr64 s rm) 0 4)
  | .crc32x  rd rn rm => writeGpr32 s rd (crcBytes crc32Poly  (readGpr32 s rn) (readGpr64 s rm) 0 8)
  | .crc32cb rd rn rm => writeGpr32 s rd (crcBytes crc32cPoly (readGpr32 s rn) (readGpr64 s rm) 0 1)
  | .crc32ch rd rn rm => writeGpr32 s rd (crcBytes crc32cPoly (readGpr32 s rn) (readGpr64 s rm) 0 2)
  | .crc32cw rd rn rm => writeGpr32 s rd (crcBytes crc32cPoly (readGpr32 s rn) (readGpr64 s rm) 0 4)
  | .crc32cx rd rn rm => writeGpr32 s rd (crcBytes crc32cPoly (readGpr32 s rn) (readGpr64 s rm) 0 8)
  | .rbit is64 rd rn =>
    if is64 then writeGpr64 s rd (rbit64 (readGpr64 s rn))
    else writeGpr32 s rd (rbit32 (readGpr32 s rn))
  | .rev16 is64 rd rn =>
    if is64 then writeGpr64 s rd (rev16In64 (readGpr64 s rn))
    else writeGpr32 s rd (rev16In32 (readGpr32 s rn))
  | .rev32 is64 rd rn =>
    if is64 then writeGpr64 s rd (rev32In64 (readGpr64 s rn))
    else writeGpr32 s rd (revBytes32 (readGpr32 s rn))
  | .rev64 rd rn => writeGpr64 s rd (revBytes64 (readGpr64 s rn))
  | .clz is64 rd rn =>
    if is64 then writeGpr64 s rd (clz64 (readGpr64 s rn))
    else writeGpr32 s rd (clz32 (readGpr32 s rn))
  | .cls is64 rd rn =>
    if is64 then writeGpr64 s rd (cls64 (readGpr64 s rn))
    else writeGpr32 s rd (cls32 (readGpr32 s rn))
  | .cnt is64 rd rn =>
    if is64 then writeGpr64 s rd (cnt64 (readGpr64 s rn))
    else writeGpr32 s rd (cnt32 (readGpr32 s rn))
  | .ctz is64 rd rn =>
    if is64 then writeGpr64 s rd (ctz64 (readGpr64 s rn))
    else writeGpr32 s rd (ctz32 (readGpr32 s rn))
  | .abs is64 rd rn =>
    if is64 then writeGpr64 s rd (abs64 (readGpr64 s rn))
    else writeGpr32 s rd (abs32 (readGpr32 s rn))
  | .smax is64 rd rn rm =>
    if is64 then
      let a := readGpr64 s rn
      let b := readGpr64 s rm
      writeGpr64 s rd (if a.toInt ≥ b.toInt then a else b)
    else
      let a := readGpr32 s rn
      let b := readGpr32 s rm
      writeGpr32 s rd (if a.toInt ≥ b.toInt then a else b)
  | .smin is64 rd rn rm =>
    if is64 then
      let a := readGpr64 s rn
      let b := readGpr64 s rm
      writeGpr64 s rd (if a.toInt ≤ b.toInt then a else b)
    else
      let a := readGpr32 s rn
      let b := readGpr32 s rm
      writeGpr32 s rd (if a.toInt ≤ b.toInt then a else b)
  | .umax is64 rd rn rm =>
    if is64 then
      let a := readGpr64 s rn
      let b := readGpr64 s rm
      writeGpr64 s rd (if a.toNat ≥ b.toNat then a else b)
    else
      let a := readGpr32 s rn
      let b := readGpr32 s rm
      writeGpr32 s rd (if a.toNat ≥ b.toNat then a else b)
  | .umin is64 rd rn rm =>
    if is64 then
      let a := readGpr64 s rn
      let b := readGpr64 s rm
      writeGpr64 s rd (if a.toNat ≤ b.toNat then a else b)
    else
      let a := readGpr32 s rn
      let b := readGpr32 s rm
      writeGpr32 s rd (if a.toNat ≤ b.toNat then a else b)

private theorem bv_getLsbD_append_left {n m i : Nat} (a : BitVec n) (b : BitVec m) (h : m ≤ i) :
    (a ++ b).getLsbD i = a.getLsbD (i - m) := by
  rw [BitVec.getLsbD_append, ite_eq_right (by omega)]

private theorem bv_getLsbD_append_right {n m i : Nat} (a : BitVec n) (b : BitVec m) (h : i < m) :
    (a ++ b).getLsbD i = b.getLsbD i := by
  rw [BitVec.getLsbD_append, ite_eq_left h]

private theorem bv_extract_append_left {n m start len : Nat} (a : BitVec n) (b : BitVec m)
    (h : m ≤ start) :
    BitVec.extractLsb' start len (a ++ b) = BitVec.extractLsb' (start - m) len a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  rw [show decide (i < len) = true from by simp [hi], Bool.true_and, Bool.true_and]
  rw [bv_getLsbD_append_left a b (by omega)]
  congr 1; omega

private theorem bv_extract_append_right {n m start len : Nat} (a : BitVec n) (b : BitVec m)
    (h : start + len ≤ m) :
    BitVec.extractLsb' start len (a ++ b) = BitVec.extractLsb' start len b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  rw [show decide (i < len) = true from by simp [hi], Bool.true_and, Bool.true_and]
  exact bv_getLsbD_append_right a b (by omega)

private theorem bv_extract_self {n : Nat} (a : BitVec n) :
    BitVec.extractLsb' 0 n a = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', show decide (i < n) = true from by simp [hi], Bool.true_and, Nat.zero_add]

private theorem bv_eq_append_ext {n m : Nat} (a b : BitVec (n + m))
    (hl : BitVec.extractLsb' m n a = BitVec.extractLsb' m n b)
    (hr : BitVec.extractLsb' 0 m a = BitVec.extractLsb' 0 m b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hm : i < m
  · have h := congrArg (fun v => v.getLsbD i) hr
    simpa [BitVec.getLsbD_extractLsb', hm] using h
  · have h := congrArg (fun v => v.getLsbD (i - m)) hl
    have hlt : i - m < n := by omega
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb'] at h
    rw [show decide (i - m < n) = true from by simp [hlt], Bool.true_and, Bool.true_and] at h
    rw [show m + (i - m) = i by omega] at h
    exact h

private theorem rev16_eq_self_helper (x : BitVec 16) : revBytes16 (revBytes16 x) = x := by
  dsimp only [revBytes16]
  have h1 : BitVec.extractLsb' 0 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x) =
      BitVec.extractLsb' 8 8 x := by
    rw [bv_extract_append_right _ _ (by omega), bv_extract_self]
  have h2 : BitVec.extractLsb' 8 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x) =
      BitVec.extractLsb' 0 8 x := by
    rw [bv_extract_append_left _ _ (by omega)]; simp
  rw [h1, h2]
  apply bv_eq_append_ext (n := 8) (m := 8)
  · rw [bv_extract_append_left _ _ (by omega)]; simp
  · rw [bv_extract_append_right _ _ (by omega), bv_extract_self]

theorem rev32_involutive (x : BitVec 32) :
    revBytes32 (revBytes32 x) = x := by
  dsimp only [revBytes32]
  have b0 : BitVec.extractLsb' 0 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 16 8 x ++ BitVec.extractLsb' 24 8 x) = BitVec.extractLsb' 24 8 x := by
    rw [bv_extract_append_right _ _ (by omega), bv_extract_self]
  have b1 : BitVec.extractLsb' 8 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 16 8 x ++ BitVec.extractLsb' 24 8 x) = BitVec.extractLsb' 16 8 x := by
    rw [bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]; simp
  have b2 : BitVec.extractLsb' 16 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 16 8 x ++ BitVec.extractLsb' 24 8 x) = BitVec.extractLsb' 8 8 x := by
    rw [bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]; simp
  have b3 : BitVec.extractLsb' 24 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 16 8 x ++ BitVec.extractLsb' 24 8 x) = BitVec.extractLsb' 0 8 x := by
    rw [bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega)]; simp
  rw [b0, b1, b2, b3]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h0 : i < 8
  · rw [bv_getLsbD_append_right _ _ h0]
    simp [h0]
  · rw [bv_getLsbD_append_left _ _ (by omega)]
    by_cases h1 : i < 16
    · rw [bv_getLsbD_append_right _ _ (by omega)]
      simp [show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · rw [bv_getLsbD_append_left _ _ (by omega)]
      by_cases h2 : i < 24
      · rw [bv_getLsbD_append_right _ _ (by omega)]
        simp [show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
      · rw [bv_getLsbD_append_left _ _ (by omega)]
        simp [show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

theorem rev64_involutive (x : BitVec 64) :
    revBytes64 (revBytes64 x) = x := by
  dsimp only [revBytes64]
  have b0 : BitVec.extractLsb' 0 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 16 8 x ++ BitVec.extractLsb' 24 8 x ++ BitVec.extractLsb' 32 8 x ++ BitVec.extractLsb' 40 8 x ++ BitVec.extractLsb' 48 8 x ++ BitVec.extractLsb' 56 8 x) = BitVec.extractLsb' 56 8 x := by
    rw [bv_extract_append_right _ _ (by omega), bv_extract_self]
  have b1 : BitVec.extractLsb' 8 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 16 8 x ++ BitVec.extractLsb' 24 8 x ++ BitVec.extractLsb' 32 8 x ++ BitVec.extractLsb' 40 8 x ++ BitVec.extractLsb' 48 8 x ++ BitVec.extractLsb' 56 8 x) = BitVec.extractLsb' 48 8 x := by
    rw [bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]; simp
  have b2 : BitVec.extractLsb' 16 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 16 8 x ++ BitVec.extractLsb' 24 8 x ++ BitVec.extractLsb' 32 8 x ++ BitVec.extractLsb' 40 8 x ++ BitVec.extractLsb' 48 8 x ++ BitVec.extractLsb' 56 8 x) = BitVec.extractLsb' 40 8 x := by
    rw [bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]; simp
  have b3 : BitVec.extractLsb' 24 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 16 8 x ++ BitVec.extractLsb' 24 8 x ++ BitVec.extractLsb' 32 8 x ++ BitVec.extractLsb' 40 8 x ++ BitVec.extractLsb' 48 8 x ++ BitVec.extractLsb' 56 8 x) = BitVec.extractLsb' 32 8 x := by
    rw [bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]; simp
  have b4 : BitVec.extractLsb' 32 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 16 8 x ++ BitVec.extractLsb' 24 8 x ++ BitVec.extractLsb' 32 8 x ++ BitVec.extractLsb' 40 8 x ++ BitVec.extractLsb' 48 8 x ++ BitVec.extractLsb' 56 8 x) = BitVec.extractLsb' 24 8 x := by
    rw [bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]; simp
  have b5 : BitVec.extractLsb' 40 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 16 8 x ++ BitVec.extractLsb' 24 8 x ++ BitVec.extractLsb' 32 8 x ++ BitVec.extractLsb' 40 8 x ++ BitVec.extractLsb' 48 8 x ++ BitVec.extractLsb' 56 8 x) = BitVec.extractLsb' 16 8 x := by
    rw [bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]; simp
  have b6 : BitVec.extractLsb' 48 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 16 8 x ++ BitVec.extractLsb' 24 8 x ++ BitVec.extractLsb' 32 8 x ++ BitVec.extractLsb' 40 8 x ++ BitVec.extractLsb' 48 8 x ++ BitVec.extractLsb' 56 8 x) = BitVec.extractLsb' 8 8 x := by
    rw [bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]; simp
  have b7 : BitVec.extractLsb' 56 8 (BitVec.extractLsb' 0 8 x ++ BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 16 8 x ++ BitVec.extractLsb' 24 8 x ++ BitVec.extractLsb' 32 8 x ++ BitVec.extractLsb' 40 8 x ++ BitVec.extractLsb' 48 8 x ++ BitVec.extractLsb' 56 8 x) = BitVec.extractLsb' 0 8 x := by
    rw [bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega), bv_extract_append_left _ _ (by omega)]; simp
  rw [b0, b1, b2, b3, b4, b5, b6, b7]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h0 : i < 8
  · rw [bv_getLsbD_append_right _ _ h0]; simp [h0]
  · rw [bv_getLsbD_append_left _ _ (by omega)]
    by_cases h1 : i < 16
    · rw [bv_getLsbD_append_right _ _ (by omega)]; simp [show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · rw [bv_getLsbD_append_left _ _ (by omega)]
      by_cases h2 : i < 24
      · rw [bv_getLsbD_append_right _ _ (by omega)]; simp [show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
      · rw [bv_getLsbD_append_left _ _ (by omega)]
        by_cases h3 : i < 32
        · rw [bv_getLsbD_append_right _ _ (by omega)]; simp [show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
        · rw [bv_getLsbD_append_left _ _ (by omega)]
          by_cases h4 : i < 40
          · rw [bv_getLsbD_append_right _ _ (by omega)]; simp [show i - 8 - 8 - 8 - 8 < 8 by omega, show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · rw [bv_getLsbD_append_left _ _ (by omega)]
            by_cases h5 : i < 48
            · rw [bv_getLsbD_append_right _ _ (by omega)]; simp [show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · rw [bv_getLsbD_append_left _ _ (by omega)]
              by_cases h6 : i < 56
              · rw [bv_getLsbD_append_right _ _ (by omega)]; simp [show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · rw [bv_getLsbD_append_left _ _ (by omega)]; simp [show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

theorem rev16_64_involutive (x : BitVec 64) :
    rev16In64 (rev16In64 x) = x := by
  have h32 : ∀ y : BitVec 32, rev16In32 (rev16In32 y) = y := by
    intro y
    dsimp only [rev16In32]
    have hl : BitVec.extractLsb' 16 16 (revBytes16 (BitVec.extractLsb' 16 16 y) ++ revBytes16 (BitVec.extractLsb' 0 16 y)) = revBytes16 (BitVec.extractLsb' 16 16 y) := by
      rw [bv_extract_append_left _ _ (by omega)]; simp
    have hr : BitVec.extractLsb' 0 16 (revBytes16 (BitVec.extractLsb' 16 16 y) ++ revBytes16 (BitVec.extractLsb' 0 16 y)) = revBytes16 (BitVec.extractLsb' 0 16 y) := by
      rw [bv_extract_append_right _ _ (by omega), bv_extract_self]
    rw [hl, hr, rev16_eq_self_helper, rev16_eq_self_helper]
    apply bv_eq_append_ext (n := 16) (m := 16)
    · rw [bv_extract_append_left _ _ (by omega)]; simp
    · rw [bv_extract_append_right _ _ (by omega), bv_extract_self]
  dsimp only [rev16In64]
  have hl : BitVec.extractLsb' 32 32 (rev16In32 (BitVec.extractLsb' 32 32 x) ++ rev16In32 (BitVec.extractLsb' 0 32 x)) = rev16In32 (BitVec.extractLsb' 32 32 x) := by
    rw [bv_extract_append_left _ _ (by omega)]; simp
  have hr : BitVec.extractLsb' 0 32 (rev16In32 (BitVec.extractLsb' 32 32 x) ++ rev16In32 (BitVec.extractLsb' 0 32 x)) = rev16In32 (BitVec.extractLsb' 0 32 x) := by
    rw [bv_extract_append_right _ _ (by omega), bv_extract_self]
  rw [hl, hr, h32, h32]
  apply bv_eq_append_ext (n := 32) (m := 32)
  · rw [bv_extract_append_left _ _ (by omega)]; simp
  · rw [bv_extract_append_right _ _ (by omega), bv_extract_self]

theorem udiv64_by_zero (s : ArchState) (rd rn rm : GprIdx)
    (hrm : readGpr64 s rm = 0#64) :
    execDataProcReg (.udiv true rd rn rm) s = .ok (writeGpr64 s rd 0#64) := by
  simp [execDataProcReg, udiv64, hrm]

theorem udiv32_by_zero (s : ArchState) (rd rn rm : GprIdx)
    (hrm : readGpr32 s rm = 0#32) :
    execDataProcReg (.udiv false rd rn rm) s = .ok (writeGpr32 s rd 0#32) := by
  simp [execDataProcReg, udiv32, hrm]

theorem sdiv64_by_zero (s : ArchState) (rd rn rm : GprIdx)
    (hrm : readGpr64 s rm = 0#64) :
    execDataProcReg (.sdiv true rd rn rm) s = .ok (writeGpr64 s rd 0#64) := by
  simp [execDataProcReg, sdiv64, hrm]

theorem sdiv32_by_zero (s : ArchState) (rd rn rm : GprIdx)
    (hrm : readGpr32 s rm = 0#32) :
    execDataProcReg (.sdiv false rd rn rm) s = .ok (writeGpr32 s rd 0#32) := by
  simp [execDataProcReg, sdiv32, hrm]

theorem sdiv64_intMin_negOne (s : ArchState) (rd rn rm : GprIdx)
    (hrn : readGpr64 s rn = 0x8000000000000000#64)
    (hrm : readGpr64 s rm = 0xffffffffffffffff#64) :
    execDataProcReg (.sdiv true rd rn rm) s =
      .ok (writeGpr64 s rd 0x8000000000000000#64) := by
  simp [execDataProcReg, sdiv64, hrn, hrm]

theorem sdiv32_intMin_negOne (s : ArchState) (rd rn rm : GprIdx)
    (hrn : readGpr32 s rn = 0x80000000#32)
    (hrm : readGpr32 s rm = 0xffffffff#32) :
    execDataProcReg (.sdiv false rd rn rm) s =
      .ok (writeGpr32 s rd 0x80000000#32) := by
  simp [execDataProcReg, sdiv32, hrn, hrm]

theorem rbit64_involutive (x : BitVec 64) :
    rbit64 (rbit64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rbit64, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  rw [show decide (i < 64) = true by simp; omega, Bool.true_and]
  have hlt : 64 - 1 - i < 64 := by omega
  rw [show decide (64 - 1 - i < 64) = true by simp; omega, Bool.true_and]
  congr 1; omega

theorem rbit32_involutive (x : BitVec 32) :
    rbit32 (rbit32 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rbit32, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  rw [show decide (i < 32) = true by simp; omega, Bool.true_and]
  have hlt : 32 - 1 - i < 32 := by omega
  rw [show decide (32 - 1 - i < 32) = true by simp; omega, Bool.true_and]
  congr 1; omega

theorem csel_true (s : ArchState) (is64 : Bool) (rd rn rm : GprIdx) (cond : Cond)
    (h : Cond.conditionHolds cond (getNzcv s) = true) :
    execDataProcReg (.csel is64 rd rn rm cond) s =
      .ok (if is64 then writeGpr64 s rd (readGpr64 s rn) else writeGpr32 s rd (readGpr32 s rn)) := by
  cases is64 <;> simp [execDataProcReg, execCondSel, h]

theorem csel_false (s : ArchState) (is64 : Bool) (rd rn rm : GprIdx) (cond : Cond)
    (h : Cond.conditionHolds cond (getNzcv s) = false) :
    execDataProcReg (.csel is64 rd rn rm cond) s =
      .ok (if is64 then writeGpr64 s rd (readGpr64 s rm) else writeGpr32 s rd (readGpr32 s rm)) := by
  cases is64 <;> simp [execDataProcReg, execCondSel, h]

theorem madd_zero_mul (s : ArchState) (rd rn rm ra : GprIdx)
    (hrm : readGpr64 s rm = 0#64) :
    execDataProcReg (.madd true rd rn rm ra) s =
      .ok (writeGpr64 s rd (readGpr64 s ra)) := by
  simp [execDataProcReg, hrm]

theorem addShifted_uses_xzr_not_sp (s : ArchState) (rd : GprIdx) :
    execDataProcReg (.addShifted true rd 31#5 31#5 .lsl 0#6) s =
      .ok (writeGpr64 s rd 0#64) := by
  simp [execDataProcReg, execAddSubShifted, readGpr64_xzr, ShiftType.shift64, addWithCarry64_zero_add]

theorem addExt_uses_sp_for_rn_and_rd (s : ArchState) (rm : GprIdx) (et : ExtendType) (imm3 : BitVec 3) :
    execDataProcReg (.addExt true 31#5 31#5 rm et imm3) s =
      .ok (writeSp s (readSp s + ExtendType.extendReg64 (readGpr64 s rm) et imm3.toNat)) := by
  have hadd : ∀ (x y : BitVec 64), (addWithCarry64 x y false).1 = x + y := by
    intro x y
    apply BitVec.eq_of_toNat_eq
    simp [addWithCarry64, BitVec.toNat_ofNat, BitVec.toNat_add]
  simp [execDataProcReg, execAddSubExt, readGprOrSp64, writeGprOrSp64, hadd]

theorem subsExt_c_flag_not_borrow (s : ArchState) (rd rn rm : GprIdx)
    (et : ExtendType) (imm3 : BitVec 3) :
    let op1 := readGprOrSp64 s rn
    let op2 := ExtendType.extendReg64 (readGpr64 s rm) et imm3.toNat
    let next := execDataProcReg (.subsExt true rd rn rm et imm3) s
    ∃ s', next = .ok s' ∧ s'.pstate.c = decide (op1.toNat ≥ op2.toNat) := by
  refine ⟨_, rfl, ?_⟩
  simp only [execAddSubExt, setNzcv, addWithCarry64, ite_true]
  have hnot : (~~~(ExtendType.extendReg64 (readGpr64 s rm) et imm3.toNat)).toNat =
      2 ^ 64 - 1 - (ExtendType.extendReg64 (readGpr64 s rm) et imm3.toNat).toNat := by
    rw [BitVec.toNat_not]
  have h1 := (readGprOrSp64 s rn).isLt
  have h2 := (ExtendType.extendReg64 (readGpr64 s rm) et imm3.toNat).isLt
  rw [BitVec.toNat_ofNat, hnot]
  by_cases hge : (readGprOrSp64 s rn).toNat ≥ (ExtendType.extendReg64 (readGpr64 s rm) et imm3.toNat).toNat
  · have hne : ((readGprOrSp64 s rn).toNat + (2 ^ 64 - 1 - (ExtendType.extendReg64 (readGpr64 s rm) et imm3.toNat).toNat) + 1) % 2 ^ 64 ≠
        (readGprOrSp64 s rn).toNat + (2 ^ 64 - 1 - (ExtendType.extendReg64 (readGpr64 s rm) et imm3.toNat).toNat) + 1 := by
      omega
    simp [hge, hne]
  · have heq : ((readGprOrSp64 s rn).toNat + (2 ^ 64 - 1 - (ExtendType.extendReg64 (readGpr64 s rm) et imm3.toNat).toNat) + 1) % 2 ^ 64 =
        (readGprOrSp64 s rn).toNat + (2 ^ 64 - 1 - (ExtendType.extendReg64 (readGpr64 s rm) et imm3.toNat).toNat) + 1 := by
      omega
    simp [hge, heq]

theorem addShifted32_zero_extends (s : ArchState) (rd rn rm : GprIdx)
    (st : ShiftType) (imm6 : BitVec 6) (h : rd.toNat < 31) :
    ∃ s', execDataProcReg (.addShifted false rd rn rm st imm6) s = .ok s' ∧
      BitVec.extractLsb' 32 32 (readGpr64 s' rd) = 0#32 := by
  refine ⟨_, rfl, ?_⟩
  simp only [execAddSubShifted]
  exact writeGpr32_zero_extends s rd _ h

theorem andShifted32_zero_extends (s : ArchState) (rd rn rm : GprIdx)
    (st : ShiftType) (imm6 : BitVec 6) (h : rd.toNat < 31) :
    ∃ s', execDataProcReg (.andShifted false rd rn rm st imm6) s = .ok s' ∧
      BitVec.extractLsb' 32 32 (readGpr64 s' rd) = 0#32 := by
  refine ⟨_, rfl, ?_⟩
  simp only [execLogical]
  exact writeGpr32_zero_extends s rd _ h

private theorem clzAux_zero {n : Nat} : ∀ k, clzAux (0#n) k = k
  | 0 => rfl
  | k + 1 => by simp [clzAux, clzAux_zero k]; omega

private theorem popcntAux_zero {n : Nat} : ∀ k, popcntAux (0#n) k = 0
  | 0 => rfl
  | k + 1 => by simp [popcntAux, popcntAux_zero k]

theorem clz64_zero : clz64 0#64 = 64#64 := by
  simp [clz64, clzAux_zero]

theorem clz32_zero : clz32 0#32 = 32#32 := by
  simp [clz32, clzAux_zero]

theorem cls64_zero : cls64 0#64 = 63#64 := by
  simp [cls64, clzAux_zero]

theorem ctz64_zero : ctz64 0#64 = 64#64 := by
  have hrev : (0#64).reverse = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  simp [ctz64, hrev, clz64, clzAux_zero]

theorem cnt64_zero : cnt64 0#64 = 0#64 := by
  simp [cnt64, popcntAux_zero]

theorem abs64_intMin : abs64 0x8000000000000000#64 = 0x8000000000000000#64 := by
  simp [abs64]

theorem adc_zero_carry (s : ArchState) (rd rn rm : GprIdx)
    (hc : s.pstate.c = false) (hrm : readGpr64 s rm = 0#64) :
    execDataProcReg (.adc true rd rn rm) s =
      .ok (writeGpr64 s rd (readGpr64 s rn)) := by
  simp [execDataProcReg, execCarry, hc, hrm, addWithCarry64_zero_add]

theorem crc32b_zero : crcBytes crc32Poly 0#32 0#64 0 1 = 0#32 := by
  simp [crcBytes, crcByte, crcIter, crcStep]

theorem encode_addShifted_rejects_ror (is64 : Bool) (rd rn rm : GprIdx) (imm6 : BitVec 6) :
    encodeDataProcReg (.addShifted is64 rd rn rm .ror imm6) = none := by
  simp [encodeDataProcReg]

theorem encode_addExt_rejects_imm3_gt4 (is64 : Bool) (rd rn rm : GprIdx)
    (et : ExtendType) (imm3 : BitVec 3) (h : imm3.toNat > 4) :
    encodeDataProcReg (.addExt is64 rd rn rm et imm3) = none := by
  simp [encodeDataProcReg, h]

private theorem extract_sf_helper (is64 : Bool) :
    (sfBit is64).getLsbD 0 = is64 := by
  cases is64 <;> rfl

private theorem bv_extract_zero_eq_self {n m : Nat} (a : BitVec n) (h : n = m) :
    BitVec.extractLsb' 0 m a = h ▸ a := by
  subst h
  exact bv_extract_self a

private theorem bit1_zero_lsb : (0#1 : BitVec 1).getLsbD 0 = false := rfl
private theorem bit1_one_lsb : (1#1 : BitVec 1).getLsbD 0 = true := rfl

private theorem extract_logical_fields (is64 : Bool) (opc : BitVec 2) (shift : ShiftType)
    (nBit : BitVec 1) (rm : GprIdx) (imm6 : BitVec 6) (rn rd : GprIdx) :
    let w := mkLogical is64 opc shift nBit rm imm6 rn rd
    w.getLsbD 31 = is64 ∧
    BitVec.extractLsb' 29 2 w = opc ∧
    BitVec.extractLsb' 24 5 w = 0b01010#5 ∧
    BitVec.extractLsb' 22 2 w = shift.encode ∧
    w.getLsbD 21 = nBit.getLsbD 0 ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    BitVec.extractLsb' 10 6 w = imm6 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only [mkLogical]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    exact extract_sf_helper is64
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self opc
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self shift.encode
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rm
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self imm6
  · rw [bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rn
  · rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rd

private theorem extract_addsub_shifted_fields (is64 : Bool) (op s : BitVec 1)
    (shift : ShiftType) (rm : GprIdx) (imm6 : BitVec 6) (rn rd : GprIdx) :
    let w := mkAddSubShifted is64 op s shift rm imm6 rn rd
    w.getLsbD 31 = is64 ∧
    w.getLsbD 30 = op.getLsbD 0 ∧
    w.getLsbD 29 = s.getLsbD 0 ∧
    BitVec.extractLsb' 24 5 w = 0b01011#5 ∧
    BitVec.extractLsb' 22 2 w = shift.encode ∧
    w.getLsbD 21 = false ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    BitVec.extractLsb' 10 6 w = imm6 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only [mkAddSubShifted]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    exact extract_sf_helper is64
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self shift.encode
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rm
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self imm6
  · rw [bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rn
  · rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rd

private theorem extract_addsub_ext_fields (is64 : Bool) (op s : BitVec 1)
    (rm : GprIdx) (extend : ExtendType) (imm3 : BitVec 3) (rn rd : GprIdx) :
    let w := mkAddSubExt is64 op s rm extend imm3 rn rd
    w.getLsbD 31 = is64 ∧
    w.getLsbD 30 = op.getLsbD 0 ∧
    w.getLsbD 29 = s.getLsbD 0 ∧
    BitVec.extractLsb' 24 5 w = 0b01011#5 ∧
    BitVec.extractLsb' 22 2 w = 0#2 ∧
    w.getLsbD 21 = true ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    BitVec.extractLsb' 13 3 w = extend.encode ∧
    BitVec.extractLsb' 10 3 w = imm3 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only [mkAddSubExt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    exact extract_sf_helper is64
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rm
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self extend.encode
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self imm3
  · rw [bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rn
  · rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rd

private theorem extract_carry_fields (is64 : Bool) (op s : BitVec 1) (rm rn rd : GprIdx) :
    let w := mkCarry is64 op s rm rn rd
    w.getLsbD 31 = is64 ∧
    w.getLsbD 30 = op.getLsbD 0 ∧
    w.getLsbD 29 = s.getLsbD 0 ∧
    BitVec.extractLsb' 24 5 w = 0b11010#5 ∧
    BitVec.extractLsb' 21 8 w = 0b11010000#8 ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    BitVec.extractLsb' 10 6 w = 0#6 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only [mkCarry]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    exact extract_sf_helper is64
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rm
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · rw [bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rn
  · rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rd

private theorem extract_rmif_fields (rn : GprIdx) (imm6 : BitVec 6) (mask : BitVec 4) :
    let w := mkRmif rn imm6 mask
    w.getLsbD 31 = true ∧
    w.getLsbD 30 = false ∧
    w.getLsbD 29 = true ∧
    BitVec.extractLsb' 24 5 w = 0b11010#5 ∧
    BitVec.extractLsb' 21 8 w = 0b11010000#8 ∧
    BitVec.extractLsb' 15 6 w = imm6 ∧
    BitVec.extractLsb' 10 5 w = 0b00001#5 ∧
    (BitVec.extractLsb' 10 6 w == 0#6) = false ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    w.getLsbD 4 = false ∧
    BitVec.extractLsb' 0 4 w = mask := by
  dsimp only [mkRmif]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rfl
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rfl
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self imm6
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · rw [beq_eq_false_iff_ne]
    intro h
    have hb := congrArg (fun v => v.getLsbD 0) h
    rw [BitVec.getLsbD_extractLsb'] at hb
    simp only [show decide (0 < 6) = true from rfl, Bool.true_and, Nat.add_zero] at hb
    repeat rw [bv_getLsbD_append_left _ _ (by omega)] at hb
    rw [bv_getLsbD_append_right _ _ (by omega)] at hb
    cases hb
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rn
  · rw [bv_getLsbD_append_left _ _ (by omega), bv_getLsbD_append_right _ _ (by omega)]
    rfl
  · rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self mask

private theorem extract_setf_fields (sz : BitVec 1) (rn : GprIdx) :
    let w := mkSetf sz rn
    w.getLsbD 31 = false ∧
    w.getLsbD 30 = false ∧
    w.getLsbD 29 = true ∧
    BitVec.extractLsb' 24 5 w = 0b11010#5 ∧
    BitVec.extractLsb' 21 8 w = 0b11010000#8 ∧
    BitVec.extractLsb' 16 5 w = 0#5 ∧
    w.getLsbD 15 = false ∧
    w.getLsbD 14 = sz.getLsbD 0 ∧
    BitVec.extractLsb' 10 4 w = 0b0010#4 ∧
    (BitVec.extractLsb' 10 6 w == 0#6) = false ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = 0b01101#5 := by
  dsimp only [mkSetf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rfl
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rfl
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rfl
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rfl
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · rw [beq_eq_false_iff_ne]
    intro h
    have hb := congrArg (fun v => v.getLsbD 1) h
    rw [BitVec.getLsbD_extractLsb'] at hb
    simp only [show decide (1 < 6) = true from rfl, Bool.true_and] at hb
    repeat rw [bv_getLsbD_append_left _ _ (by omega)] at hb
    rw [bv_getLsbD_append_right _ _ (by omega)] at hb
    cases hb
  · rw [bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rn
  · rw [bv_extract_append_right _ _ (by omega)]
    rfl

private theorem extract_condcmp_fields (is64 : Bool) (op : BitVec 1) (rmOrImm : BitVec 5)
    (cond : Cond) (isImm : BitVec 1) (rn : GprIdx) (nzcv : BitVec 4) :
    let w := mkCondCmp is64 op rmOrImm cond isImm rn nzcv
    w.getLsbD 31 = is64 ∧
    w.getLsbD 30 = op.getLsbD 0 ∧
    w.getLsbD 29 = true ∧
    BitVec.extractLsb' 24 5 w = 0b11010#5 ∧
    BitVec.extractLsb' 21 8 w = 0b11010010#8 ∧
    BitVec.extractLsb' 16 5 w = rmOrImm ∧
    BitVec.extractLsb' 12 4 w = cond.toBits ∧
    w.getLsbD 11 = isImm.getLsbD 0 ∧
    w.getLsbD 10 = false ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    w.getLsbD 4 = false ∧
    BitVec.extractLsb' 0 4 w = nzcv := by
  dsimp only [mkCondCmp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    exact extract_sf_helper is64
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rmOrImm
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self cond.toBits
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rn
  · rw [bv_getLsbD_append_left _ _ (by omega), bv_getLsbD_append_right _ _ (by omega)]
    rfl
  · rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self nzcv

private theorem extract_condsel_fields (is64 : Bool) (op : BitVec 1) (rm : GprIdx)
    (cond : Cond) (op2 : BitVec 2) (rn rd : GprIdx) :
    let w := mkCondSel is64 op rm cond op2 rn rd
    w.getLsbD 31 = is64 ∧
    w.getLsbD 30 = op.getLsbD 0 ∧
    w.getLsbD 29 = false ∧
    BitVec.extractLsb' 24 5 w = 0b11010#5 ∧
    BitVec.extractLsb' 21 8 w = 0b11010100#8 ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    BitVec.extractLsb' 12 4 w = cond.toBits ∧
    BitVec.extractLsb' 10 2 w = op2 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only [mkCondSel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    exact extract_sf_helper is64
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rm
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self cond.toBits
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self op2
  · rw [bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rn
  · rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rd

private theorem extract_data3src_fields (is64 : Bool) (op31 : BitVec 3) (rm : GprIdx)
    (o0 : BitVec 1) (ra rn rd : GprIdx) :
    let w := mkData3Src is64 op31 rm o0 ra rn rd
    w.getLsbD 31 = is64 ∧
    w.getLsbD 30 = false ∧
    w.getLsbD 29 = false ∧
    BitVec.extractLsb' 24 5 w = 0b11011#5 ∧
    BitVec.extractLsb' 21 3 w = op31 ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    w.getLsbD 15 = o0.getLsbD 0 ∧
    BitVec.extractLsb' 10 5 w = ra ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only [mkData3Src]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    exact extract_sf_helper is64
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self op31
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rm
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self ra
  · rw [bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rn
  · rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rd

private theorem extract_data2src_fields (is64 : Bool) (rm : GprIdx) (opcode : BitVec 6)
    (rn rd : GprIdx) :
    let w := mkData2Src is64 rm opcode rn rd
    w.getLsbD 31 = is64 ∧
    w.getLsbD 30 = false ∧
    w.getLsbD 29 = false ∧
    BitVec.extractLsb' 24 5 w = 0b11010#5 ∧
    BitVec.extractLsb' 21 8 w = 0b11010110#8 ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    BitVec.extractLsb' 10 6 w = opcode ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only [mkData2Src]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    exact extract_sf_helper is64
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rm
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self opcode
  · rw [bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rn
  · rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rd

private theorem extract_data1src_fields (is64 : Bool) (opcode : BitVec 6) (rn rd : GprIdx) :
    let w := mkData1Src is64 opcode rn rd
    w.getLsbD 31 = is64 ∧
    w.getLsbD 30 = true ∧
    w.getLsbD 29 = false ∧
    BitVec.extractLsb' 24 5 w = 0b11010#5 ∧
    BitVec.extractLsb' 21 8 w = 0b11010110#8 ∧
    BitVec.extractLsb' 16 5 w = 0#5 ∧
    BitVec.extractLsb' 10 6 w = opcode ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only [mkData1Src]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    exact extract_sf_helper is64
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_getLsbD_append_left _ _ (by omega)]
    rw [bv_getLsbD_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    rfl
  · repeat rw [bv_extract_append_left _ _ (by omega)]
    rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self opcode
  · rw [bv_extract_append_left _ _ (by omega), bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rn
  · rw [bv_extract_append_right _ _ (by omega)]
    exact bv_extract_self rd

private theorem decode_mkData2Src (is64 : Bool) (rm : GprIdx) (opc : BitVec 6) (rn rd : GprIdx) :
    decodeDataProcReg (mkData2Src is64 rm opc rn rd) =
      match opc.toNat, is64 with
      | 0x02, _     => some (.udiv is64 rd rn rm)
      | 0x03, _     => some (.sdiv is64 rd rn rm)
      | 0x08, _     => some (.lslv is64 rd rn rm)
      | 0x09, _     => some (.lsrv is64 rd rn rm)
      | 0x0a, _     => some (.asrv is64 rd rn rm)
      | 0x0b, _     => some (.rorv is64 rd rn rm)
      | 0x10, false => some (.crc32b  rd rn rm)
      | 0x11, false => some (.crc32h  rd rn rm)
      | 0x12, false => some (.crc32w  rd rn rm)
      | 0x13, true  => some (.crc32x  rd rn rm)
      | 0x14, false => some (.crc32cb rd rn rm)
      | 0x15, false => some (.crc32ch rd rn rm)
      | 0x16, false => some (.crc32cw rd rn rm)
      | 0x17, true  => some (.crc32cx rd rn rm)
      | 0x18, _     => some (.smax is64 rd rn rm)
      | 0x19, _     => some (.umax is64 rd rn rm)
      | 0x1a, _     => some (.smin is64 rd rn rm)
      | 0x1b, _     => some (.umin is64 rd rn rm)
      | _, _        => none := by
  obtain ⟨hsf, hop, hs, h24, h21, hrm, hopc, hrn, hrd⟩ := extract_data2src_fields is64 rm opc rn rd
  simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hopc, hrn, hrd]
  rfl

private theorem decode_mkData1Src (is64 : Bool) (opc : BitVec 6) (rn rd : GprIdx) :
    decodeDataProcReg (mkData1Src is64 opc rn rd) =
      match opc.toNat, is64 with
      | 0x00, _    => some (.rbit  is64 rd rn)
      | 0x01, _    => some (.rev16 is64 rd rn)
      | 0x02, _    => some (.rev32 is64 rd rn)
      | 0x03, true => some (.rev64 rd rn)
      | 0x04, _    => some (.clz   is64 rd rn)
      | 0x05, _    => some (.cls   is64 rd rn)
      | 0x06, _    => some (.ctz   is64 rd rn)
      | 0x07, _    => some (.cnt   is64 rd rn)
      | 0x08, _    => some (.abs   is64 rd rn)
      | _, _       => none := by
  obtain ⟨hsf, hop, hs, h24, h21, hrm, hopc, hrn, hrd⟩ := extract_data1src_fields is64 opc rn rd
  simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hopc, hrn, hrd]
  rfl

theorem decode_encode_all (inst : DataProcRegInst) (w : BitVec 32)
    (hw : encodeDataProcReg inst = some w) :
    decodeDataProcReg w = some inst := by
  cases inst with
  | andShifted is64 rd rn rm st imm6 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd⟩ := extract_logical_fields is64 0#2 st 0#1 rm imm6 rn rd
      simp only [decodeDataProcReg, hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd, bit1_zero_lsb, shiftType_roundtrip, hok]
      simp
  | bicShifted is64 rd rn rm st imm6 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd⟩ := extract_logical_fields is64 0#2 st 1#1 rm imm6 rn rd
      simp only [decodeDataProcReg, hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd, bit1_one_lsb, shiftType_roundtrip, hok]
      simp
  | orrShifted is64 rd rn rm st imm6 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd⟩ := extract_logical_fields is64 1#2 st 0#1 rm imm6 rn rd
      simp only [decodeDataProcReg, hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd, bit1_zero_lsb, shiftType_roundtrip, hok]
      simp
  | ornShifted is64 rd rn rm st imm6 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd⟩ := extract_logical_fields is64 1#2 st 1#1 rm imm6 rn rd
      simp only [decodeDataProcReg, hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd, bit1_one_lsb, shiftType_roundtrip, hok]
      simp
  | eorShifted is64 rd rn rm st imm6 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd⟩ := extract_logical_fields is64 2#2 st 0#1 rm imm6 rn rd
      simp only [decodeDataProcReg, hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd, bit1_zero_lsb, shiftType_roundtrip, hok]
      simp
  | eonShifted is64 rd rn rm st imm6 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd⟩ := extract_logical_fields is64 2#2 st 1#1 rm imm6 rn rd
      simp only [decodeDataProcReg, hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd, bit1_one_lsb, shiftType_roundtrip, hok]
      simp
  | andsShifted is64 rd rn rm st imm6 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd⟩ := extract_logical_fields is64 3#2 st 0#1 rm imm6 rn rd
      simp only [decodeDataProcReg, hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd, bit1_zero_lsb, shiftType_roundtrip, hok]
      simp
  | bicsShifted is64 rd rn rm st imm6 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd⟩ := extract_logical_fields is64 3#2 st 1#1 rm imm6 rn rd
      simp only [decodeDataProcReg, hsf, hopc, hgrp, hsh, hn, hrm, himm, hrn, hrd, bit1_one_lsb, shiftType_roundtrip, hok]
      simp
  | addShifted is64 rd rn rm st imm6 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hop, hs, hgrp, hsh, h21, hrm, himm, hrn, hrd⟩ := extract_addsub_shifted_fields is64 0#1 0#1 st rm imm6 rn rd
      simp only [decodeDataProcReg, hsf, hop, hs, hgrp, hsh, h21, hrm, himm, hrn, hrd, bit1_zero_lsb, shiftType_roundtrip, hok]
      simp
  | addsShifted is64 rd rn rm st imm6 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hop, hs, hgrp, hsh, h21, hrm, himm, hrn, hrd⟩ := extract_addsub_shifted_fields is64 0#1 1#1 st rm imm6 rn rd
      simp only [decodeDataProcReg, hsf, hop, hs, hgrp, hsh, h21, hrm, himm, hrn, hrd, bit1_zero_lsb, bit1_one_lsb, shiftType_roundtrip, hok]
      simp
  | subShifted is64 rd rn rm st imm6 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hop, hs, hgrp, hsh, h21, hrm, himm, hrn, hrd⟩ := extract_addsub_shifted_fields is64 1#1 0#1 st rm imm6 rn rd
      simp only [decodeDataProcReg, hsf, hop, hs, hgrp, hsh, h21, hrm, himm, hrn, hrd, bit1_zero_lsb, bit1_one_lsb, shiftType_roundtrip, hok]
      simp
  | subsShifted is64 rd rn rm st imm6 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hop, hs, hgrp, hsh, h21, hrm, himm, hrn, hrd⟩ := extract_addsub_shifted_fields is64 1#1 1#1 st rm imm6 rn rd
      simp only [decodeDataProcReg, hsf, hop, hs, hgrp, hsh, h21, hrm, himm, hrn, hrd, bit1_one_lsb, shiftType_roundtrip, hok]
      simp
  | addExt is64 rd rn rm et imm3 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hop, hs, hgrp, hsh, h21, hrm, het, himm, hrn, hrd⟩ := extract_addsub_ext_fields is64 0#1 0#1 rm et imm3 rn rd
      simp only [decodeDataProcReg, hsf, hop, hs, hgrp, hsh, h21, hrm, het, himm, hrn, hrd, bit1_zero_lsb, extendType_roundtrip, hok]
      simp
  | addsExt is64 rd rn rm et imm3 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hop, hs, hgrp, hsh, h21, hrm, het, himm, hrn, hrd⟩ := extract_addsub_ext_fields is64 0#1 1#1 rm et imm3 rn rd
      simp only [decodeDataProcReg, hsf, hop, hs, hgrp, hsh, h21, hrm, het, himm, hrn, hrd, bit1_zero_lsb, bit1_one_lsb, extendType_roundtrip, hok]
      simp
  | subExt is64 rd rn rm et imm3 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hop, hs, hgrp, hsh, h21, hrm, het, himm, hrn, hrd⟩ := extract_addsub_ext_fields is64 1#1 0#1 rm et imm3 rn rd
      simp only [decodeDataProcReg, hsf, hop, hs, hgrp, hsh, h21, hrm, het, himm, hrn, hrd, bit1_zero_lsb, bit1_one_lsb, extendType_roundtrip, hok]
      simp
  | subsExt is64 rd rn rm et imm3 =>
    simp only [encodeDataProcReg] at hw; split at hw
    · contradiction
    · rename_i hok; injection hw with hw; subst hw
      obtain ⟨hsf, hop, hs, hgrp, hsh, h21, hrm, het, himm, hrn, hrd⟩ := extract_addsub_ext_fields is64 1#1 1#1 rm et imm3 rn rd
      simp only [decodeDataProcReg, hsf, hop, hs, hgrp, hsh, h21, hrm, het, himm, hrn, hrd, bit1_one_lsb, extendType_roundtrip, hok]
      simp
  | adc is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, hi6, hrn, hrd⟩ := extract_carry_fields is64 0#1 0#1 rm rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hi6, hrn, hrd, bit1_zero_lsb]
    simp
  | adcs is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, hi6, hrn, hrd⟩ := extract_carry_fields is64 0#1 1#1 rm rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hi6, hrn, hrd, bit1_zero_lsb, bit1_one_lsb]
    simp
  | sbc is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, hi6, hrn, hrd⟩ := extract_carry_fields is64 1#1 0#1 rm rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hi6, hrn, hrd, bit1_zero_lsb, bit1_one_lsb]
    simp
  | sbcs is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, hi6, hrn, hrd⟩ := extract_carry_fields is64 1#1 1#1 rm rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hi6, hrn, hrd, bit1_one_lsb]
    simp
  | rmif rn imm6 mask =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hi6, h10, hne, hrn, h4, hmask⟩ := extract_rmif_fields rn imm6 mask
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hi6, h10, hne, hrn, h4, hmask]
    simp
  | setf8 rn =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, h15, h14, h10, hne, hrn, hrd⟩ := extract_setf_fields 0#1 rn
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, h15, h14, h10, hne, hrn, hrd, bit1_zero_lsb]
    simp
  | setf16 rn =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, h15, h14, h10, hne, hrn, hrd⟩ := extract_setf_fields 1#1 rn
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, h15, h14, h10, hne, hrn, hrd, bit1_one_lsb]
    simp
  | ccmnReg is64 rn rm cond nzcv =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, hcond, h11, h10, hrn, h4, hnzcv⟩ := extract_condcmp_fields is64 0#1 rm cond 0#1 rn nzcv
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hcond, h11, h10, hrn, h4, hnzcv, bit1_zero_lsb, cond_roundtrip]
    simp
  | ccmpReg is64 rn rm cond nzcv =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, hcond, h11, h10, hrn, h4, hnzcv⟩ := extract_condcmp_fields is64 1#1 rm cond 0#1 rn nzcv
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hcond, h11, h10, hrn, h4, hnzcv, bit1_zero_lsb, bit1_one_lsb, cond_roundtrip]
    simp
  | ccmnImm is64 rn imm5 cond nzcv =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, hcond, h11, h10, hrn, h4, hnzcv⟩ := extract_condcmp_fields is64 0#1 imm5 cond 1#1 rn nzcv
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hcond, h11, h10, hrn, h4, hnzcv, bit1_zero_lsb, bit1_one_lsb, cond_roundtrip]
    simp
  | ccmpImm is64 rn imm5 cond nzcv =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, hcond, h11, h10, hrn, h4, hnzcv⟩ := extract_condcmp_fields is64 1#1 imm5 cond 1#1 rn nzcv
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hcond, h11, h10, hrn, h4, hnzcv, bit1_one_lsb, cond_roundtrip]
    simp
  | csel is64 rd rn rm cond =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, hcond, hop2, hrn, hrd⟩ := extract_condsel_fields is64 0#1 rm cond 0#2 rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hcond, hop2, hrn, hrd, bit1_zero_lsb, cond_roundtrip]
    simp
  | csinc is64 rd rn rm cond =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, hcond, hop2, hrn, hrd⟩ := extract_condsel_fields is64 0#1 rm cond 1#2 rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hcond, hop2, hrn, hrd, bit1_zero_lsb, cond_roundtrip]
    simp
  | csinv is64 rd rn rm cond =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, hcond, hop2, hrn, hrd⟩ := extract_condsel_fields is64 1#1 rm cond 0#2 rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hcond, hop2, hrn, hrd, bit1_one_lsb, cond_roundtrip]
    simp
  | csneg is64 rd rn rm cond =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, h21, hrm, hcond, hop2, hrn, hrd⟩ := extract_condsel_fields is64 1#1 rm cond 1#2 rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, h21, hrm, hcond, hop2, hrn, hrd, bit1_one_lsb, cond_roundtrip]
    simp
  | madd is64 rd rn rm ra =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd⟩ := extract_data3src_fields is64 0#3 rm 0#1 ra rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd, bit1_zero_lsb]
    simp
  | msub is64 rd rn rm ra =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd⟩ := extract_data3src_fields is64 0#3 rm 1#1 ra rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd, bit1_one_lsb]
    simp
  | smaddl rd rn rm ra =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd⟩ := extract_data3src_fields true 1#3 rm 0#1 ra rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd, bit1_zero_lsb]
    simp
  | smsubl rd rn rm ra =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd⟩ := extract_data3src_fields true 1#3 rm 1#1 ra rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd, bit1_one_lsb]
    simp
  | smulh rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd⟩ := extract_data3src_fields true 2#3 rm 0#1 31#5 rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd, bit1_zero_lsb]
    simp
  | umaddl rd rn rm ra =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd⟩ := extract_data3src_fields true 5#3 rm 0#1 ra rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd, bit1_zero_lsb]
    simp
  | umsubl rd rn rm ra =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd⟩ := extract_data3src_fields true 5#3 rm 1#1 ra rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd, bit1_one_lsb]
    simp
  | umulh rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw
    obtain ⟨hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd⟩ := extract_data3src_fields true 6#3 rm 0#1 31#5 rn rd
    simp only [decodeDataProcReg, hsf, hop, hs, h24, hop31, hrm, ho0, hra, hrn, hrd, bit1_zero_lsb]
    simp
  | udiv is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src is64 rm 0x02#6 rn rd
  | sdiv is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src is64 rm 0x03#6 rn rd
  | lslv is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src is64 rm 0x08#6 rn rd
  | lsrv is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src is64 rm 0x09#6 rn rd
  | asrv is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src is64 rm 0x0a#6 rn rd
  | rorv is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src is64 rm 0x0b#6 rn rd
  | crc32b rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src false rm 0x10#6 rn rd
  | crc32h rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src false rm 0x11#6 rn rd
  | crc32w rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src false rm 0x12#6 rn rd
  | crc32x rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src true rm 0x13#6 rn rd
  | crc32cb rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src false rm 0x14#6 rn rd
  | crc32ch rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src false rm 0x15#6 rn rd
  | crc32cw rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src false rm 0x16#6 rn rd
  | crc32cx rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src true rm 0x17#6 rn rd
  | smax is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src is64 rm 0x18#6 rn rd
  | umax is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src is64 rm 0x19#6 rn rd
  | smin is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src is64 rm 0x1a#6 rn rd
  | umin is64 rd rn rm =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData2Src is64 rm 0x1b#6 rn rd
  | rbit is64 rd rn =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData1Src is64 0x00#6 rn rd
  | rev16 is64 rd rn =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData1Src is64 0x01#6 rn rd
  | rev32 is64 rd rn =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData1Src is64 0x02#6 rn rd
  | rev64 rd rn =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData1Src true 0x03#6 rn rd
  | clz is64 rd rn =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData1Src is64 0x04#6 rn rd
  | cls is64 rd rn =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData1Src is64 0x05#6 rn rd
  | ctz is64 rd rn =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData1Src is64 0x06#6 rn rd
  | cnt is64 rd rn =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData1Src is64 0x07#6 rn rd
  | abs is64 rd rn =>
    simp only [encodeDataProcReg, Option.some.injEq] at hw; subst hw; exact decode_mkData1Src is64 0x08#6 rn rd

theorem decode_encode_logical (is64 : Bool) (rd rn rm : GprIdx) (st : ShiftType) (imm6 : BitVec 6)
    (w : BitVec 32) (hw : encodeDataProcReg (.andShifted is64 rd rn rm st imm6) = some w) :
    decodeDataProcReg w = some (.andShifted is64 rd rn rm st imm6) :=
  decode_encode_all _ w hw

theorem decode_encode_addShifted (is64 : Bool) (rd rn rm : GprIdx) (st : ShiftType) (imm6 : BitVec 6)
    (w : BitVec 32) (hw : encodeDataProcReg (.addShifted is64 rd rn rm st imm6) = some w) :
    decodeDataProcReg w = some (.addShifted is64 rd rn rm st imm6) :=
  decode_encode_all _ w hw

theorem decode_encode_addExt (is64 : Bool) (rd rn rm : GprIdx) (et : ExtendType) (imm3 : BitVec 3)
    (w : BitVec 32) (hw : encodeDataProcReg (.addExt is64 rd rn rm et imm3) = some w) :
    decodeDataProcReg w = some (.addExt is64 rd rn rm et imm3) :=
  decode_encode_all _ w hw

theorem decode_encode_carry (is64 : Bool) (rd rn rm : GprIdx)
    (w : BitVec 32) (hw : encodeDataProcReg (.adc is64 rd rn rm) = some w) :
    decodeDataProcReg w = some (.adc is64 rd rn rm) :=
  decode_encode_all _ w hw

theorem decode_encode_flagm (rn : GprIdx) (imm6 : BitVec 6) (mask : BitVec 4)
    (w : BitVec 32) (hw : encodeDataProcReg (.rmif rn imm6 mask) = some w) :
    decodeDataProcReg w = some (.rmif rn imm6 mask) :=
  decode_encode_all _ w hw

theorem decode_encode_condCmp (is64 : Bool) (rn rm : GprIdx) (cond : Cond) (nzcv : BitVec 4)
    (w : BitVec 32) (hw : encodeDataProcReg (.ccmpReg is64 rn rm cond nzcv) = some w) :
    decodeDataProcReg w = some (.ccmpReg is64 rn rm cond nzcv) :=
  decode_encode_all _ w hw

theorem decode_encode_condSel (is64 : Bool) (rd rn rm : GprIdx) (cond : Cond)
    (w : BitVec 32) (hw : encodeDataProcReg (.csel is64 rd rn rm cond) = some w) :
    decodeDataProcReg w = some (.csel is64 rd rn rm cond) :=
  decode_encode_all _ w hw

theorem decode_encode_3src (is64 : Bool) (rd rn rm ra : GprIdx)
    (w : BitVec 32) (hw : encodeDataProcReg (.madd is64 rd rn rm ra) = some w) :
    decodeDataProcReg w = some (.madd is64 rd rn rm ra) :=
  decode_encode_all _ w hw

theorem decode_encode_2src (is64 : Bool) (rd rn rm : GprIdx)
    (w : BitVec 32) (hw : encodeDataProcReg (.udiv is64 rd rn rm) = some w) :
    decodeDataProcReg w = some (.udiv is64 rd rn rm) :=
  decode_encode_all _ w hw

theorem decode_encode_1src (is64 : Bool) (rd rn : GprIdx)
    (w : BitVec 32) (hw : encodeDataProcReg (.rbit is64 rd rn) = some w) :
    decodeDataProcReg w = some (.rbit is64 rd rn) :=
  decode_encode_all _ w hw

end Arm64
