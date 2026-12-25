import Arm64.Base

namespace Arm64

inductive DataProcImmInst where
  | adr (imm21 : BitVec 21) (rd : GprIdx)
  | adrp (imm21 : BitVec 21) (rd : GprIdx)
  | addImm (is64 : Bool) (sh : Bool) (imm12 : BitVec 12) (rn rd : GprIdx)
  | addsImm (is64 : Bool) (sh : Bool) (imm12 : BitVec 12) (rn rd : GprIdx)
  | subImm (is64 : Bool) (sh : Bool) (imm12 : BitVec 12) (rn rd : GprIdx)
  | subsImm (is64 : Bool) (sh : Bool) (imm12 : BitVec 12) (rn rd : GprIdx)
  | andImm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
  | orrImm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
  | eorImm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
  | andsImm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
  | movn (is64 : Bool) (hw : BitVec 2) (imm16 : BitVec 16) (rd : GprIdx)
  | movz (is64 : Bool) (hw : BitVec 2) (imm16 : BitVec 16) (rd : GprIdx)
  | movk (is64 : Bool) (hw : BitVec 2) (imm16 : BitVec 16) (rd : GprIdx)
  | sbfm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
  | bfm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
  | ubfm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
  | extr (is64 : Bool) (n : BitVec 1) (rm : GprIdx) (imms : BitVec 6) (rn rd : GprIdx)
  deriving DecidableEq, Repr

abbrev cmpImm (is64 : Bool) (sh : Bool) (imm12 : BitVec 12) (rn : GprIdx) : DataProcImmInst :=
  .subsImm is64 sh imm12 rn 31#5

abbrev tstImm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn : GprIdx) : DataProcImmInst :=
  .andsImm is64 n immr imms rn 31#5

def validMoveWideHw (is64 : Bool) (hw : BitVec 2) : Bool :=
  is64 || !(hw.getLsbD 1)

def validBitfieldFields (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) : Bool :=
  if is64 then
    n == 1#1
  else
    n == 0#1 && !(immr.getLsbD 5) && !(imms.getLsbD 5)

def validBitfield (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) : Bool :=
  validBitfieldFields is64 n immr imms &&
  (decodeBitMasks (if is64 then 64 else 32) n imms immr false).isSome

def validExtr (is64 : Bool) (n : BitVec 1) (imms : BitVec 6) : Bool :=
  if is64 then
    n == 1#1
  else
    n == 0#1 && !(imms.getLsbD 5)

def boolToBit1 (b : Bool) : BitVec 1 :=
  if b then 1#1 else 0#1

def addSubImm64 (sh : Bool) (imm12 : BitVec 12) : BitVec 64 :=
  let base := BitVec.zeroExtend 64 imm12
  if sh then base <<< 12 else base

def addSubImm32 (sh : Bool) (imm12 : BitVec 12) : BitVec 32 :=
  let base := BitVec.zeroExtend 32 imm12
  if sh then base <<< 12 else base

def encodeDataProcImm : DataProcImmInst → Option (BitVec 32)
  | .adr imm21 rd =>
    let immlo : BitVec 2 := BitVec.extractLsb' 0 2 imm21
    let immhi : BitVec 19 := BitVec.extractLsb' 2 19 imm21
    some (0#1 ++ immlo ++ 16#5 ++ immhi ++ rd)
  | .adrp imm21 rd =>
    let immlo : BitVec 2 := BitVec.extractLsb' 0 2 imm21
    let immhi : BitVec 19 := BitVec.extractLsb' 2 19 imm21
    some (1#1 ++ immlo ++ 16#5 ++ immhi ++ rd)
  | .addImm is64 sh imm12 rn rd =>
    some (boolToBit1 is64 ++ 0#1 ++ 0#1 ++ 0x22#6 ++ boolToBit1 sh ++ imm12 ++ rn ++ rd)
  | .addsImm is64 sh imm12 rn rd =>
    some (boolToBit1 is64 ++ 0#1 ++ 1#1 ++ 0x22#6 ++ boolToBit1 sh ++ imm12 ++ rn ++ rd)
  | .subImm is64 sh imm12 rn rd =>
    some (boolToBit1 is64 ++ 1#1 ++ 0#1 ++ 0x22#6 ++ boolToBit1 sh ++ imm12 ++ rn ++ rd)
  | .subsImm is64 sh imm12 rn rd =>
    some (boolToBit1 is64 ++ 1#1 ++ 1#1 ++ 0x22#6 ++ boolToBit1 sh ++ imm12 ++ rn ++ rd)
  | .andImm is64 n immr imms rn rd =>
    if (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome then
      some (boolToBit1 is64 ++ 0#2 ++ 0x24#6 ++ n ++ immr ++ imms ++ rn ++ rd)
    else none
  | .orrImm is64 n immr imms rn rd =>
    if (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome then
      some (boolToBit1 is64 ++ 1#2 ++ 0x24#6 ++ n ++ immr ++ imms ++ rn ++ rd)
    else none
  | .eorImm is64 n immr imms rn rd =>
    if (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome then
      some (boolToBit1 is64 ++ 2#2 ++ 0x24#6 ++ n ++ immr ++ imms ++ rn ++ rd)
    else none
  | .andsImm is64 n immr imms rn rd =>
    if (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome then
      some (boolToBit1 is64 ++ 3#2 ++ 0x24#6 ++ n ++ immr ++ imms ++ rn ++ rd)
    else none
  | .movn is64 hw imm16 rd =>
    if validMoveWideHw is64 hw then
      some (boolToBit1 is64 ++ 0#2 ++ 0x25#6 ++ hw ++ imm16 ++ rd)
    else none
  | .movz is64 hw imm16 rd =>
    if validMoveWideHw is64 hw then
      some (boolToBit1 is64 ++ 2#2 ++ 0x25#6 ++ hw ++ imm16 ++ rd)
    else none
  | .movk is64 hw imm16 rd =>
    if validMoveWideHw is64 hw then
      some (boolToBit1 is64 ++ 3#2 ++ 0x25#6 ++ hw ++ imm16 ++ rd)
    else none
  | .sbfm is64 n immr imms rn rd =>
    if validBitfield is64 n immr imms then
      some (boolToBit1 is64 ++ 0#2 ++ 0x26#6 ++ n ++ immr ++ imms ++ rn ++ rd)
    else none
  | .bfm is64 n immr imms rn rd =>
    if validBitfield is64 n immr imms then
      some (boolToBit1 is64 ++ 1#2 ++ 0x26#6 ++ n ++ immr ++ imms ++ rn ++ rd)
    else none
  | .ubfm is64 n immr imms rn rd =>
    if validBitfield is64 n immr imms then
      some (boolToBit1 is64 ++ 2#2 ++ 0x26#6 ++ n ++ immr ++ imms ++ rn ++ rd)
    else none
  | .extr is64 n rm imms rn rd =>
    if validExtr is64 n imms then
      some (boolToBit1 is64 ++ 0#2 ++ 0x27#6 ++ n ++ 0#1 ++ rm ++ imms ++ rn ++ rd)
    else none

def decodeDataProcImm (w : BitVec 32) : Option DataProcImmInst :=
  let opGroup5 := BitVec.extractLsb' 24 5 w
  if opGroup5 == 16#5 then
    let isAdrp := w.getLsbD 31
    let immlo := BitVec.extractLsb' 29 2 w
    let immhi := BitVec.extractLsb' 5 19 w
    let imm21 : BitVec 21 := immhi ++ immlo
    let rd := BitVec.extractLsb' 0 5 w
    some (if isAdrp then .adrp imm21 rd else .adr imm21 rd)
  else
    let opGroup6 := BitVec.extractLsb' 23 6 w
    let is64 := w.getLsbD 31
    let opc := BitVec.extractLsb' 29 2 w
    let rd := BitVec.extractLsb' 0 5 w
    let rn := BitVec.extractLsb' 5 5 w
    if opGroup6 == 0x22#6 then
      let sh := w.getLsbD 22
      let imm12 := BitVec.extractLsb' 10 12 w
      match opc.toNat with
      | 0 => some (.addImm is64 sh imm12 rn rd)
      | 1 => some (.addsImm is64 sh imm12 rn rd)
      | 2 => some (.subImm is64 sh imm12 rn rd)
      | _ => some (.subsImm is64 sh imm12 rn rd)
    else if opGroup6 == 0x24#6 then
      let n := BitVec.extractLsb' 22 1 w
      let immr := BitVec.extractLsb' 16 6 w
      let imms := BitVec.extractLsb' 10 6 w
      if (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome then
        match opc.toNat with
        | 0 => some (.andImm is64 n immr imms rn rd)
        | 1 => some (.orrImm is64 n immr imms rn rd)
        | 2 => some (.eorImm is64 n immr imms rn rd)
        | _ => some (.andsImm is64 n immr imms rn rd)
      else none
    else if opGroup6 == 0x25#6 then
      let hw := BitVec.extractLsb' 21 2 w
      let imm16 := BitVec.extractLsb' 5 16 w
      if validMoveWideHw is64 hw then
        match opc.toNat with
        | 0 => some (.movn is64 hw imm16 rd)
        | 2 => some (.movz is64 hw imm16 rd)
        | 3 => some (.movk is64 hw imm16 rd)
        | _ => none
      else none
    else if opGroup6 == 0x26#6 then
      let n := BitVec.extractLsb' 22 1 w
      let immr := BitVec.extractLsb' 16 6 w
      let imms := BitVec.extractLsb' 10 6 w
      if validBitfield is64 n immr imms then
        match opc.toNat with
        | 0 => some (.sbfm is64 n immr imms rn rd)
        | 1 => some (.bfm is64 n immr imms rn rd)
        | 2 => some (.ubfm is64 n immr imms rn rd)
        | _ => none
      else none
    else if opGroup6 == 0x27#6 then
      let n := BitVec.extractLsb' 22 1 w
      let o0 := w.getLsbD 21
      let rm := BitVec.extractLsb' 16 5 w
      let imms := BitVec.extractLsb' 10 6 w
      if opc == 0#2 && !o0 && validExtr is64 n imms then
        some (.extr is64 n rm imms rn rd)
      else none
    else none

def advancePc (s : ArchState) : ArchState :=
  { s with pc := s.pc + 4#64 }

def illegalFault (s : ArchState) : Fault :=
  mkFault .ecUnknown 0#25 s.pc s.pc

def execBitfieldMove (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6)
    (rn rd : GprIdx) (inzero extend : Bool) (s : ArchState) : Except Fault ArchState :=
  if !validBitfieldFields is64 n immr imms then
    Except.error (illegalFault s)
  else
    let datasize := if is64 then 64 else 32
    match decodeBitMasks datasize n imms immr false with
    | none => Except.error (illegalFault s)
    | some (wmask, tmask) =>
      if is64 then
        let dst := if inzero then 0#64 else readGpr64 s rd
        let src := readGpr64 s rn
        let rot := BitVec.rotateRight src immr.toNat
        let bot := (dst &&& (~~~wmask)) ||| (rot &&& wmask)
        let top := if extend then (if src.getLsbD imms.toNat then ~~~0#64 else 0#64) else dst
        let res := (top &&& (~~~tmask)) ||| (bot &&& tmask)
        Except.ok (advancePc (writeGpr64 s rd res))
      else
        let dst32 := if inzero then 0#32 else readGpr32 s rd
        let src32 := readGpr32 s rn
        let rot32 := BitVec.rotateRight src32 immr.toNat
        let wmask32 := BitVec.extractLsb' 0 32 wmask
        let tmask32 := BitVec.extractLsb' 0 32 tmask
        let bot32 := (dst32 &&& (~~~wmask32)) ||| (rot32 &&& wmask32)
        let top32 := if extend then (if src32.getLsbD imms.toNat then ~~~0#32 else 0#32) else dst32
        let res32 := (top32 &&& (~~~tmask32)) ||| (bot32 &&& tmask32)
        Except.ok (advancePc (writeGpr32 s rd res32))

def execLogicalImm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6)
    (rn rd : GprIdx) (op : BitVec 64 → BitVec 64 → BitVec 64) (setFlags : Bool)
    (s : ArchState) : Except Fault ArchState :=
  let datasize := if is64 then 64 else 32
  match decodeBitMasks datasize n imms immr true with
  | none => Except.error (illegalFault s)
  | some (imm, _) =>
    if is64 then
      let lhs := readGpr64 s rn
      let res := op lhs imm
      if setFlags then
        let flags : Nzcv := { n := res.msb, z := res == 0#64, c := false, v := false }
        Except.ok (advancePc (setNzcv (writeGpr64 s rd res) flags))
      else
        Except.ok (advancePc (writeGprOrSp64 s rd res))
    else
      let lhs := BitVec.zeroExtend 64 (readGpr32 s rn)
      let res32 := BitVec.extractLsb' 0 32 (op lhs imm)
      if setFlags then
        let flags : Nzcv := { n := res32.msb, z := res32 == 0#32, c := false, v := false }
        Except.ok (advancePc (setNzcv (writeGpr32 s rd res32) flags))
      else
        Except.ok (advancePc (writeGprOrSp32 s rd res32))

def execDataProcImm (i : DataProcImmInst) (s : ArchState) : Except Fault ArchState :=
  match i with
  | .adr imm21 rd =>
    let res := s.pc + BitVec.signExtend 64 imm21
    Except.ok (advancePc (writeGpr64 s rd res))
  | .adrp imm21 rd =>
    let pageBase := s.pc &&& (~~~0xfff#64)
    let res := pageBase + ((BitVec.signExtend 64 imm21) <<< 12)
    Except.ok (advancePc (writeGpr64 s rd res))
  | .addImm is64 sh imm12 rn rd =>
    if is64 then
      let (res, _) := addWithCarry64 (readGprOrSp64 s rn) (addSubImm64 sh imm12) false
      Except.ok (advancePc (writeGprOrSp64 s rd res))
    else
      let (res, _) := addWithCarry32 (readGprOrSp32 s rn) (addSubImm32 sh imm12) false
      Except.ok (advancePc (writeGprOrSp32 s rd res))
  | .addsImm is64 sh imm12 rn rd =>
    if is64 then
      let (res, flags) := addWithCarry64 (readGprOrSp64 s rn) (addSubImm64 sh imm12) false
      Except.ok (advancePc (setNzcv (writeGpr64 s rd res) flags))
    else
      let (res, flags) := addWithCarry32 (readGprOrSp32 s rn) (addSubImm32 sh imm12) false
      Except.ok (advancePc (setNzcv (writeGpr32 s rd res) flags))
  | .subImm is64 sh imm12 rn rd =>
    if is64 then
      let (res, _) := addWithCarry64 (readGprOrSp64 s rn) (~~~(addSubImm64 sh imm12)) true
      Except.ok (advancePc (writeGprOrSp64 s rd res))
    else
      let (res, _) := addWithCarry32 (readGprOrSp32 s rn) (~~~(addSubImm32 sh imm12)) true
      Except.ok (advancePc (writeGprOrSp32 s rd res))
  | .subsImm is64 sh imm12 rn rd =>
    if is64 then
      let (res, flags) := addWithCarry64 (readGprOrSp64 s rn) (~~~(addSubImm64 sh imm12)) true
      Except.ok (advancePc (setNzcv (writeGpr64 s rd res) flags))
    else
      let (res, flags) := addWithCarry32 (readGprOrSp32 s rn) (~~~(addSubImm32 sh imm12)) true
      Except.ok (advancePc (setNzcv (writeGpr32 s rd res) flags))
  | .andImm is64 n immr imms rn rd =>
    execLogicalImm is64 n immr imms rn rd (fun a b => a &&& b) false s
  | .orrImm is64 n immr imms rn rd =>
    execLogicalImm is64 n immr imms rn rd (fun a b => a ||| b) false s
  | .eorImm is64 n immr imms rn rd =>
    execLogicalImm is64 n immr imms rn rd (fun a b => a ^^^ b) false s
  | .andsImm is64 n immr imms rn rd =>
    execLogicalImm is64 n immr imms rn rd (fun a b => a &&& b) true s
  | .movn is64 hw imm16 rd =>
    if !validMoveWideHw is64 hw then
      Except.error (illegalFault s)
    else
      let pos := hw.toNat * 16
      if is64 then
        let res := ~~~((BitVec.zeroExtend 64 imm16) <<< pos)
        Except.ok (advancePc (writeGpr64 s rd res))
      else
        let res32 := ~~~((BitVec.zeroExtend 32 imm16) <<< pos)
        Except.ok (advancePc (writeGpr32 s rd res32))
  | .movz is64 hw imm16 rd =>
    if !validMoveWideHw is64 hw then
      Except.error (illegalFault s)
    else
      let pos := hw.toNat * 16
      if is64 then
        let res := (BitVec.zeroExtend 64 imm16) <<< pos
        Except.ok (advancePc (writeGpr64 s rd res))
      else
        let res32 := (BitVec.zeroExtend 32 imm16) <<< pos
        Except.ok (advancePc (writeGpr32 s rd res32))
  | .movk is64 hw imm16 rd =>
    if !validMoveWideHw is64 hw then
      Except.error (illegalFault s)
    else
      let pos := hw.toNat * 16
      if is64 then
        let old := readGpr64 s rd
        let mask := ~~~(0xffff#64 <<< pos)
        let res := (old &&& mask) ||| ((BitVec.zeroExtend 64 imm16) <<< pos)
        Except.ok (advancePc (writeGpr64 s rd res))
      else
        let old32 := readGpr32 s rd
        let mask32 := ~~~(0xffff#32 <<< pos)
        let res32 := (old32 &&& mask32) ||| ((BitVec.zeroExtend 32 imm16) <<< pos)
        Except.ok (advancePc (writeGpr32 s rd res32))
  | .sbfm is64 n immr imms rn rd =>
    execBitfieldMove is64 n immr imms rn rd true true s
  | .bfm is64 n immr imms rn rd =>
    execBitfieldMove is64 n immr imms rn rd false false s
  | .ubfm is64 n immr imms rn rd =>
    execBitfieldMove is64 n immr imms rn rd true false s
  | .extr is64 n rm imms rn rd =>
    if !validExtr is64 n imms then
      Except.error (illegalFault s)
    else if is64 then
      let concat128 : BitVec 128 := readGpr64 s rn ++ readGpr64 s rm
      let res := BitVec.extractLsb' 0 64 (concat128 >>> imms.toNat)
      Except.ok (advancePc (writeGpr64 s rd res))
    else
      let concat64 : BitVec 64 := readGpr32 s rn ++ readGpr32 s rm
      let res32 := BitVec.extractLsb' 0 32 (concat64 >>> imms.toNat)
      Except.ok (advancePc (writeGpr32 s rd res32))

private theorem getLsbD_boolToBit1 (b : Bool) :
    (boolToBit1 b).getLsbD 0 = b := by
  cases b <;> rfl

private theorem extractLsb'_of_append_eq {a b : Nat} (x : BitVec a) (y : BitVec b) :
    BitVec.extractLsb' 0 b (x ++ y) = y ∧ BitVec.extractLsb' b a (x ++ y) = x := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_append, hi]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega)]
    simp [show b + i - b = i by omega]

private theorem extractLsb'_imm21_roundtrip (imm21 : BitVec 21) :
    BitVec.extractLsb' 2 19 imm21 ++ BitVec.extractLsb' 0 2 imm21 = imm21 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h2 : i < 2
  · rw [ite_eq_left h2, show decide (i < 2) = true from by simp; omega, Bool.true_and]
    simp only [Nat.zero_add]
  · rw [ite_eq_right h2, show decide (i - 2 < 19) = true from by simp; omega, Bool.true_and]
    congr 1; omega

private theorem pcRel_fields (op : BitVec 1) (imm21 : BitVec 21) (rd : GprIdx) :
    let w : BitVec 32 := op ++ BitVec.extractLsb' 0 2 imm21 ++ 16#5 ++ BitVec.extractLsb' 2 19 imm21 ++ rd
    BitVec.extractLsb' 24 5 w = 16#5 ∧
    w.getLsbD 31 = op.getLsbD 0 ∧
    BitVec.extractLsb' 29 2 w = BitVec.extractLsb' 0 2 imm21 ∧
    BitVec.extractLsb' 5 19 w = BitVec.extractLsb' 2 19 imm21 ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · simp only [BitVec.getLsbD_append]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [show 29 + i - 5 - 19 - 5 = i by omega, hi, decide_true, Bool.true_and]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [show 5 + i - 5 = i by omega, hi, decide_true, Bool.true_and]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_left (by omega)]
    simp only [Nat.zero_add]

private theorem addSub_fields (sf op sFlag sh : Bool) (imm12 : BitVec 12) (rn rd : GprIdx) :
    let w : BitVec 32 := boolToBit1 sf ++ boolToBit1 op ++ boolToBit1 sFlag ++ 0x22#6 ++
      boolToBit1 sh ++ imm12 ++ rn ++ rd
    BitVec.extractLsb' 24 5 w = 17#5 ∧
    BitVec.extractLsb' 23 6 w = 0x22#6 ∧
    w.getLsbD 31 = sf ∧
    BitVec.extractLsb' 29 2 w = boolToBit1 op ++ boolToBit1 sFlag ∧
    w.getLsbD 22 = sh ∧
    BitVec.extractLsb' 10 12 w = imm12 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · simp only [BitVec.getLsbD_append]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact getLsbD_boolToBit1 sf
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
  · simp only [BitVec.getLsbD_append]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact getLsbD_boolToBit1 sh
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [show 10 + i - 5 - 5 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [show 5 + i - 5 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_left (by omega)]
    simp only [Nat.zero_add]

private theorem logBf_fields (sf : Bool) (opc : BitVec 2) (grp : BitVec 6)
    (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx) :
    let w : BitVec 32 := boolToBit1 sf ++ opc ++ grp ++ n ++ immr ++ imms ++ rn ++ rd
    BitVec.extractLsb' 23 6 w = grp ∧
    w.getLsbD 31 = sf ∧
    BitVec.extractLsb' 29 2 w = opc ∧
    BitVec.extractLsb' 22 1 w = n ∧
    BitVec.extractLsb' 16 6 w = immr ∧
    BitVec.extractLsb' 10 6 w = imms ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · simp only [BitVec.getLsbD_append]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact getLsbD_boolToBit1 sf
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [show 16 + i - 5 - 5 - 6 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [show 10 + i - 5 - 5 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [show 5 + i - 5 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_left (by omega)]
    simp only [Nat.zero_add]

private theorem movWide_fields (sf : Bool) (opc : BitVec 2) (hw : BitVec 2)
    (imm16 : BitVec 16) (rd : GprIdx) :
    let w : BitVec 32 := boolToBit1 sf ++ opc ++ 0x25#6 ++ hw ++ imm16 ++ rd
    BitVec.extractLsb' 24 5 w = 18#5 ∧
    BitVec.extractLsb' 23 6 w = 0x25#6 ∧
    w.getLsbD 31 = sf ∧
    BitVec.extractLsb' 29 2 w = opc ∧
    BitVec.extractLsb' 21 2 w = hw ∧
    BitVec.extractLsb' 5 16 w = imm16 ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · simp only [BitVec.getLsbD_append]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    exact getLsbD_boolToBit1 sf
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [show 5 + i - 5 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_left (by omega)]
    simp only [Nat.zero_add]

private theorem extr_fields (sf : Bool) (n : BitVec 1) (rm : GprIdx)
    (imms : BitVec 6) (rn rd : GprIdx) :
    let w : BitVec 32 := boolToBit1 sf ++ 0#2 ++ 0x27#6 ++ n ++ 0#1 ++ rm ++ imms ++ rn ++ rd
    BitVec.extractLsb' 24 5 w = 19#5 ∧
    BitVec.extractLsb' 23 6 w = 0x27#6 ∧
    w.getLsbD 31 = sf ∧
    BitVec.extractLsb' 29 2 w = 0#2 ∧
    BitVec.extractLsb' 22 1 w = n ∧
    w.getLsbD 21 = false ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    BitVec.extractLsb' 10 6 w = imms ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · simp only [BitVec.getLsbD_append]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact getLsbD_boolToBit1 sf
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · simp only [BitVec.getLsbD_append]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [show 16 + i - 5 - 5 - 6 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [show 10 + i - 5 - 5 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [show 5 + i - 5 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [ite_eq_left (by omega)]
    simp only [Nat.zero_add]

private theorem logBf_opGroup5 (sf : Bool) (opc : BitVec 2) (grp : BitVec 6)
    (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
    (hgrp : grp = 0x24#6 ∨ grp = 0x26#6) :
    BitVec.extractLsb' 24 5 (boolToBit1 sf ++ opc ++ grp ++ n ++ immr ++ imms ++ rn ++ rd) ≠ 16#5 := by
  intro heq
  have hbit : (BitVec.extractLsb' 24 5 (boolToBit1 sf ++ opc ++ grp ++ n ++ immr ++ imms ++ rn ++ rd)).getLsbD 1 =
      (16#5 : BitVec 5).getLsbD 1 := congrArg (fun b => b.getLsbD 1) heq
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] at hbit
  rw [show decide (1 < 5) = true from rfl, Bool.true_and] at hbit
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)] at hbit
  rcases hgrp with rfl | rfl <;> exact Bool.noConfusion hbit

theorem decode_encode_adr (imm21 : BitVec 21) (rd : GprIdx) :
    ∃ w, encodeDataProcImm (.adr imm21 rd) = some w ∧ decodeDataProcImm w = some (.adr imm21 rd) := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨h5, h31, hlo, hhi, hrd⟩ := pcRel_fields 0#1 imm21 rd
  unfold decodeDataProcImm
  dsimp only
  rw [h5, h31, hlo, hhi, hrd, extractLsb'_imm21_roundtrip]
  rfl

theorem decode_encode_adrp (imm21 : BitVec 21) (rd : GprIdx) :
    ∃ w, encodeDataProcImm (.adrp imm21 rd) = some w ∧ decodeDataProcImm w = some (.adrp imm21 rd) := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨h5, h31, hlo, hhi, hrd⟩ := pcRel_fields 1#1 imm21 rd
  unfold decodeDataProcImm
  dsimp only
  rw [h5, h31, hlo, hhi, hrd, extractLsb'_imm21_roundtrip]
  rfl

theorem decode_encode_addImm (is64 sh : Bool) (imm12 : BitVec 12) (rn rd : GprIdx) :
    ∃ w, encodeDataProcImm (.addImm is64 sh imm12 rn rd) = some w ∧
      decodeDataProcImm w = some (.addImm is64 sh imm12 rn rd) := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨h5, h6, h31, hopc, hsh, himm, hrn, hrd⟩ := addSub_fields is64 false false sh imm12 rn rd
  rw [show boolToBit1 false = 0#1 from rfl] at h5 h6 h31 hopc hsh himm hrn hrd
  unfold decodeDataProcImm
  dsimp only
  rw [h5, h6, h31, hopc, hsh, himm, hrn, hrd]
  rfl

theorem decode_encode_addsImm (is64 sh : Bool) (imm12 : BitVec 12) (rn rd : GprIdx) :
    ∃ w, encodeDataProcImm (.addsImm is64 sh imm12 rn rd) = some w ∧
      decodeDataProcImm w = some (.addsImm is64 sh imm12 rn rd) := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨h5, h6, h31, hopc, hsh, himm, hrn, hrd⟩ := addSub_fields is64 false true sh imm12 rn rd
  rw [show boolToBit1 false = 0#1 from rfl, show boolToBit1 true = 1#1 from rfl] at h5 h6 h31 hopc hsh himm hrn hrd
  unfold decodeDataProcImm
  dsimp only
  rw [h5, h6, h31, hopc, hsh, himm, hrn, hrd]
  rfl

theorem decode_encode_subImm (is64 sh : Bool) (imm12 : BitVec 12) (rn rd : GprIdx) :
    ∃ w, encodeDataProcImm (.subImm is64 sh imm12 rn rd) = some w ∧
      decodeDataProcImm w = some (.subImm is64 sh imm12 rn rd) := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨h5, h6, h31, hopc, hsh, himm, hrn, hrd⟩ := addSub_fields is64 true false sh imm12 rn rd
  rw [show boolToBit1 false = 0#1 from rfl, show boolToBit1 true = 1#1 from rfl] at h5 h6 h31 hopc hsh himm hrn hrd
  unfold decodeDataProcImm
  dsimp only
  rw [h5, h6, h31, hopc, hsh, himm, hrn, hrd]
  rfl

theorem decode_encode_subsImm (is64 sh : Bool) (imm12 : BitVec 12) (rn rd : GprIdx) :
    ∃ w, encodeDataProcImm (.subsImm is64 sh imm12 rn rd) = some w ∧
      decodeDataProcImm w = some (.subsImm is64 sh imm12 rn rd) := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨h5, h6, h31, hopc, hsh, himm, hrn, hrd⟩ := addSub_fields is64 true true sh imm12 rn rd
  rw [show boolToBit1 true = 1#1 from rfl] at h5 h6 h31 hopc hsh himm hrn hrd
  unfold decodeDataProcImm
  dsimp only
  rw [h5, h6, h31, hopc, hsh, himm, hrn, hrd]
  rfl

theorem decode_encode_andImm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
    (hvalid : (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome = true) :
    ∃ w, encodeDataProcImm (.andImm is64 n immr imms rn rd) = some w ∧
      decodeDataProcImm w = some (.andImm is64 n immr imms rn rd) := by
  refine ⟨boolToBit1 is64 ++ 0#2 ++ 0x24#6 ++ n ++ immr ++ imms ++ rn ++ rd,
    by simp [encodeDataProcImm, hvalid], ?_⟩
  obtain ⟨h6, h31, hopc, hn, himmr, himms, hrn, hrd⟩ := logBf_fields is64 0#2 0x24#6 n immr imms rn rd
  have h5 := logBf_opGroup5 is64 0#2 0x24#6 n immr imms rn rd (Or.inl rfl)
  unfold decodeDataProcImm
  dsimp only
  rw [beq_eq_false_iff_ne.mpr h5, h6, h31, hopc, hn, himmr, himms, hrn, hrd]
  simp only [show ((0x24#6 : BitVec 6) == 0x22#6) = false from rfl,
    show ((0x24#6 : BitVec 6) == 0x24#6) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hvalid]
  rfl

theorem decode_encode_orrImm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
    (hvalid : (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome = true) :
    ∃ w, encodeDataProcImm (.orrImm is64 n immr imms rn rd) = some w ∧
      decodeDataProcImm w = some (.orrImm is64 n immr imms rn rd) := by
  refine ⟨boolToBit1 is64 ++ 1#2 ++ 0x24#6 ++ n ++ immr ++ imms ++ rn ++ rd,
    by simp [encodeDataProcImm, hvalid], ?_⟩
  obtain ⟨h6, h31, hopc, hn, himmr, himms, hrn, hrd⟩ := logBf_fields is64 1#2 0x24#6 n immr imms rn rd
  have h5 := logBf_opGroup5 is64 1#2 0x24#6 n immr imms rn rd (Or.inl rfl)
  unfold decodeDataProcImm
  dsimp only
  rw [beq_eq_false_iff_ne.mpr h5, h6, h31, hopc, hn, himmr, himms, hrn, hrd]
  simp only [show ((0x24#6 : BitVec 6) == 0x22#6) = false from rfl,
    show ((0x24#6 : BitVec 6) == 0x24#6) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hvalid]
  rfl

theorem decode_encode_eorImm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
    (hvalid : (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome = true) :
    ∃ w, encodeDataProcImm (.eorImm is64 n immr imms rn rd) = some w ∧
      decodeDataProcImm w = some (.eorImm is64 n immr imms rn rd) := by
  refine ⟨boolToBit1 is64 ++ 2#2 ++ 0x24#6 ++ n ++ immr ++ imms ++ rn ++ rd,
    by simp [encodeDataProcImm, hvalid], ?_⟩
  obtain ⟨h6, h31, hopc, hn, himmr, himms, hrn, hrd⟩ := logBf_fields is64 2#2 0x24#6 n immr imms rn rd
  have h5 := logBf_opGroup5 is64 2#2 0x24#6 n immr imms rn rd (Or.inl rfl)
  unfold decodeDataProcImm
  dsimp only
  rw [beq_eq_false_iff_ne.mpr h5, h6, h31, hopc, hn, himmr, himms, hrn, hrd]
  simp only [show ((0x24#6 : BitVec 6) == 0x22#6) = false from rfl,
    show ((0x24#6 : BitVec 6) == 0x24#6) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hvalid]
  rfl

theorem decode_encode_andsImm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
    (hvalid : (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome = true) :
    ∃ w, encodeDataProcImm (.andsImm is64 n immr imms rn rd) = some w ∧
      decodeDataProcImm w = some (.andsImm is64 n immr imms rn rd) := by
  refine ⟨boolToBit1 is64 ++ 3#2 ++ 0x24#6 ++ n ++ immr ++ imms ++ rn ++ rd,
    by simp [encodeDataProcImm, hvalid], ?_⟩
  obtain ⟨h6, h31, hopc, hn, himmr, himms, hrn, hrd⟩ := logBf_fields is64 3#2 0x24#6 n immr imms rn rd
  have h5 := logBf_opGroup5 is64 3#2 0x24#6 n immr imms rn rd (Or.inl rfl)
  unfold decodeDataProcImm
  dsimp only
  rw [beq_eq_false_iff_ne.mpr h5, h6, h31, hopc, hn, himmr, himms, hrn, hrd]
  simp only [show ((0x24#6 : BitVec 6) == 0x22#6) = false from rfl,
    show ((0x24#6 : BitVec 6) == 0x24#6) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hvalid]
  rfl

theorem decode_encode_movn (is64 : Bool) (hw : BitVec 2) (imm16 : BitVec 16) (rd : GprIdx)
    (hvalid : validMoveWideHw is64 hw = true) :
    ∃ w, encodeDataProcImm (.movn is64 hw imm16 rd) = some w ∧
      decodeDataProcImm w = some (.movn is64 hw imm16 rd) := by
  refine ⟨boolToBit1 is64 ++ 0#2 ++ 0x25#6 ++ hw ++ imm16 ++ rd,
    by simp [encodeDataProcImm, hvalid], ?_⟩
  obtain ⟨h5, h6, h31, hopc, hhw, himm, hrd⟩ := movWide_fields is64 0#2 hw imm16 rd
  unfold decodeDataProcImm
  dsimp only
  rw [h5, h6, h31, hopc, hhw, himm, hrd]
  simp only [show ((18#5 : BitVec 5) == 16#5) = false from rfl,
    show ((0x25#6 : BitVec 6) == 0x22#6) = false from rfl,
    show ((0x25#6 : BitVec 6) == 0x24#6) = false from rfl,
    show ((0x25#6 : BitVec 6) == 0x25#6) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hvalid]
  rfl

theorem decode_encode_movz (is64 : Bool) (hw : BitVec 2) (imm16 : BitVec 16) (rd : GprIdx)
    (hvalid : validMoveWideHw is64 hw = true) :
    ∃ w, encodeDataProcImm (.movz is64 hw imm16 rd) = some w ∧
      decodeDataProcImm w = some (.movz is64 hw imm16 rd) := by
  refine ⟨boolToBit1 is64 ++ 2#2 ++ 0x25#6 ++ hw ++ imm16 ++ rd,
    by simp [encodeDataProcImm, hvalid], ?_⟩
  obtain ⟨h5, h6, h31, hopc, hhw, himm, hrd⟩ := movWide_fields is64 2#2 hw imm16 rd
  unfold decodeDataProcImm
  dsimp only
  rw [h5, h6, h31, hopc, hhw, himm, hrd]
  simp only [show ((18#5 : BitVec 5) == 16#5) = false from rfl,
    show ((0x25#6 : BitVec 6) == 0x22#6) = false from rfl,
    show ((0x25#6 : BitVec 6) == 0x24#6) = false from rfl,
    show ((0x25#6 : BitVec 6) == 0x25#6) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hvalid]
  rfl

theorem decode_encode_movk (is64 : Bool) (hw : BitVec 2) (imm16 : BitVec 16) (rd : GprIdx)
    (hvalid : validMoveWideHw is64 hw = true) :
    ∃ w, encodeDataProcImm (.movk is64 hw imm16 rd) = some w ∧
      decodeDataProcImm w = some (.movk is64 hw imm16 rd) := by
  refine ⟨boolToBit1 is64 ++ 3#2 ++ 0x25#6 ++ hw ++ imm16 ++ rd,
    by simp [encodeDataProcImm, hvalid], ?_⟩
  obtain ⟨h5, h6, h31, hopc, hhw, himm, hrd⟩ := movWide_fields is64 3#2 hw imm16 rd
  unfold decodeDataProcImm
  dsimp only
  rw [h5, h6, h31, hopc, hhw, himm, hrd]
  simp only [show ((18#5 : BitVec 5) == 16#5) = false from rfl,
    show ((0x25#6 : BitVec 6) == 0x22#6) = false from rfl,
    show ((0x25#6 : BitVec 6) == 0x24#6) = false from rfl,
    show ((0x25#6 : BitVec 6) == 0x25#6) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hvalid]
  rfl

theorem decode_encode_sbfm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
    (hvalid : validBitfield is64 n immr imms = true) :
    ∃ w, encodeDataProcImm (.sbfm is64 n immr imms rn rd) = some w ∧
      decodeDataProcImm w = some (.sbfm is64 n immr imms rn rd) := by
  refine ⟨boolToBit1 is64 ++ 0#2 ++ 0x26#6 ++ n ++ immr ++ imms ++ rn ++ rd,
    by simp [encodeDataProcImm, hvalid], ?_⟩
  obtain ⟨h6, h31, hopc, hn, himmr, himms, hrn, hrd⟩ := logBf_fields is64 0#2 0x26#6 n immr imms rn rd
  have h5 := logBf_opGroup5 is64 0#2 0x26#6 n immr imms rn rd (Or.inr rfl)
  unfold decodeDataProcImm
  dsimp only
  rw [beq_eq_false_iff_ne.mpr h5, h6, h31, hopc, hn, himmr, himms, hrn, hrd]
  simp only [show ((0x26#6 : BitVec 6) == 0x22#6) = false from rfl,
    show ((0x26#6 : BitVec 6) == 0x24#6) = false from rfl,
    show ((0x26#6 : BitVec 6) == 0x25#6) = false from rfl,
    show ((0x26#6 : BitVec 6) == 0x26#6) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hvalid]
  rfl

theorem decode_encode_bfm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
    (hvalid : validBitfield is64 n immr imms = true) :
    ∃ w, encodeDataProcImm (.bfm is64 n immr imms rn rd) = some w ∧
      decodeDataProcImm w = some (.bfm is64 n immr imms rn rd) := by
  refine ⟨boolToBit1 is64 ++ 1#2 ++ 0x26#6 ++ n ++ immr ++ imms ++ rn ++ rd,
    by simp [encodeDataProcImm, hvalid], ?_⟩
  obtain ⟨h6, h31, hopc, hn, himmr, himms, hrn, hrd⟩ := logBf_fields is64 1#2 0x26#6 n immr imms rn rd
  have h5 := logBf_opGroup5 is64 1#2 0x26#6 n immr imms rn rd (Or.inr rfl)
  unfold decodeDataProcImm
  dsimp only
  rw [beq_eq_false_iff_ne.mpr h5, h6, h31, hopc, hn, himmr, himms, hrn, hrd]
  simp only [show ((0x26#6 : BitVec 6) == 0x22#6) = false from rfl,
    show ((0x26#6 : BitVec 6) == 0x24#6) = false from rfl,
    show ((0x26#6 : BitVec 6) == 0x25#6) = false from rfl,
    show ((0x26#6 : BitVec 6) == 0x26#6) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hvalid]
  rfl

theorem decode_encode_ubfm (is64 : Bool) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : GprIdx)
    (hvalid : validBitfield is64 n immr imms = true) :
    ∃ w, encodeDataProcImm (.ubfm is64 n immr imms rn rd) = some w ∧
      decodeDataProcImm w = some (.ubfm is64 n immr imms rn rd) := by
  refine ⟨boolToBit1 is64 ++ 2#2 ++ 0x26#6 ++ n ++ immr ++ imms ++ rn ++ rd,
    by simp [encodeDataProcImm, hvalid], ?_⟩
  obtain ⟨h6, h31, hopc, hn, himmr, himms, hrn, hrd⟩ := logBf_fields is64 2#2 0x26#6 n immr imms rn rd
  have h5 := logBf_opGroup5 is64 2#2 0x26#6 n immr imms rn rd (Or.inr rfl)
  unfold decodeDataProcImm
  dsimp only
  rw [beq_eq_false_iff_ne.mpr h5, h6, h31, hopc, hn, himmr, himms, hrn, hrd]
  simp only [show ((0x26#6 : BitVec 6) == 0x22#6) = false from rfl,
    show ((0x26#6 : BitVec 6) == 0x24#6) = false from rfl,
    show ((0x26#6 : BitVec 6) == 0x25#6) = false from rfl,
    show ((0x26#6 : BitVec 6) == 0x26#6) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hvalid]
  rfl

theorem decode_encode_extr (is64 : Bool) (n : BitVec 1) (rm : GprIdx) (imms : BitVec 6)
    (rn rd : GprIdx) (hvalid : validExtr is64 n imms = true) :
    ∃ w, encodeDataProcImm (.extr is64 n rm imms rn rd) = some w ∧
      decodeDataProcImm w = some (.extr is64 n rm imms rn rd) := by
  refine ⟨boolToBit1 is64 ++ 0#2 ++ 0x27#6 ++ n ++ 0#1 ++ rm ++ imms ++ rn ++ rd,
    by simp [encodeDataProcImm, hvalid], ?_⟩
  obtain ⟨h5, h6, h31, hopc, hn, ho0, hrm, himms, hrn, hrd⟩ := extr_fields is64 n rm imms rn rd
  unfold decodeDataProcImm
  dsimp only
  rw [h5, h6, h31, hopc, hn, ho0, hrm, himms, hrn, hrd]
  simp only [show ((19#5 : BitVec 5) == 16#5) = false from rfl,
    show ((0x27#6 : BitVec 6) == 0x22#6) = false from rfl,
    show ((0x27#6 : BitVec 6) == 0x24#6) = false from rfl,
    show ((0x27#6 : BitVec 6) == 0x25#6) = false from rfl,
    show ((0x27#6 : BitVec 6) == 0x26#6) = false from rfl,
    show ((0x27#6 : BitVec 6) == 0x27#6) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hvalid]
  rfl

theorem decode_encode_roundtrip (i : DataProcImmInst) (w : BitVec 32)
    (h : encodeDataProcImm i = some w) :
    decodeDataProcImm w = some i := by
  cases i with
  | adr imm21 rd =>
    obtain ⟨w', hw', hd'⟩ := decode_encode_adr imm21 rd
    rw [hw'] at h; injection h with heq; subst heq; exact hd'
  | adrp imm21 rd =>
    obtain ⟨w', hw', hd'⟩ := decode_encode_adrp imm21 rd
    rw [hw'] at h; injection h with heq; subst heq; exact hd'
  | addImm is64 sh imm12 rn rd =>
    obtain ⟨w', hw', hd'⟩ := decode_encode_addImm is64 sh imm12 rn rd
    rw [hw'] at h; injection h with heq; subst heq; exact hd'
  | addsImm is64 sh imm12 rn rd =>
    obtain ⟨w', hw', hd'⟩ := decode_encode_addsImm is64 sh imm12 rn rd
    rw [hw'] at h; injection h with heq; subst heq; exact hd'
  | subImm is64 sh imm12 rn rd =>
    obtain ⟨w', hw', hd'⟩ := decode_encode_subImm is64 sh imm12 rn rd
    rw [hw'] at h; injection h with heq; subst heq; exact hd'
  | subsImm is64 sh imm12 rn rd =>
    obtain ⟨w', hw', hd'⟩ := decode_encode_subsImm is64 sh imm12 rn rd
    rw [hw'] at h; injection h with heq; subst heq; exact hd'
  | andImm is64 n immr imms rn rd =>
    by_cases hcond : (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome = true
    · obtain ⟨w', hw', hd'⟩ := decode_encode_andImm is64 n immr imms rn rd hcond
      simp only [encodeDataProcImm, hcond, ↓reduceIte, Option.some.injEq] at h hw'
      rw [← h, hw']; exact hd'
    · simp [encodeDataProcImm, hcond] at h
  | orrImm is64 n immr imms rn rd =>
    by_cases hcond : (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome = true
    · obtain ⟨w', hw', hd'⟩ := decode_encode_orrImm is64 n immr imms rn rd hcond
      simp only [encodeDataProcImm, hcond, ↓reduceIte, Option.some.injEq] at h hw'
      rw [← h, hw']; exact hd'
    · simp [encodeDataProcImm, hcond] at h
  | eorImm is64 n immr imms rn rd =>
    by_cases hcond : (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome = true
    · obtain ⟨w', hw', hd'⟩ := decode_encode_eorImm is64 n immr imms rn rd hcond
      simp only [encodeDataProcImm, hcond, ↓reduceIte, Option.some.injEq] at h hw'
      rw [← h, hw']; exact hd'
    · simp [encodeDataProcImm, hcond] at h
  | andsImm is64 n immr imms rn rd =>
    by_cases hcond : (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome = true
    · obtain ⟨w', hw', hd'⟩ := decode_encode_andsImm is64 n immr imms rn rd hcond
      simp only [encodeDataProcImm, hcond, ↓reduceIte, Option.some.injEq] at h hw'
      rw [← h, hw']; exact hd'
    · simp [encodeDataProcImm, hcond] at h
  | movn is64 hw imm16 rd =>
    by_cases hcond : validMoveWideHw is64 hw = true
    · obtain ⟨w', hw', hd'⟩ := decode_encode_movn is64 hw imm16 rd hcond
      simp only [encodeDataProcImm, hcond, ↓reduceIte, Option.some.injEq] at h hw'
      rw [← h, hw']; exact hd'
    · simp [encodeDataProcImm, hcond] at h
  | movz is64 hw imm16 rd =>
    by_cases hcond : validMoveWideHw is64 hw = true
    · obtain ⟨w', hw', hd'⟩ := decode_encode_movz is64 hw imm16 rd hcond
      simp only [encodeDataProcImm, hcond, ↓reduceIte, Option.some.injEq] at h hw'
      rw [← h, hw']; exact hd'
    · simp [encodeDataProcImm, hcond] at h
  | movk is64 hw imm16 rd =>
    by_cases hcond : validMoveWideHw is64 hw = true
    · obtain ⟨w', hw', hd'⟩ := decode_encode_movk is64 hw imm16 rd hcond
      simp only [encodeDataProcImm, hcond, ↓reduceIte, Option.some.injEq] at h hw'
      rw [← h, hw']; exact hd'
    · simp [encodeDataProcImm, hcond] at h
  | sbfm is64 n immr imms rn rd =>
    by_cases hcond : validBitfield is64 n immr imms = true
    · obtain ⟨w', hw', hd'⟩ := decode_encode_sbfm is64 n immr imms rn rd hcond
      simp only [encodeDataProcImm, hcond, ↓reduceIte, Option.some.injEq] at h hw'
      rw [← h, hw']; exact hd'
    · simp [encodeDataProcImm, hcond] at h
  | bfm is64 n immr imms rn rd =>
    by_cases hcond : validBitfield is64 n immr imms = true
    · obtain ⟨w', hw', hd'⟩ := decode_encode_bfm is64 n immr imms rn rd hcond
      simp only [encodeDataProcImm, hcond, ↓reduceIte, Option.some.injEq] at h hw'
      rw [← h, hw']; exact hd'
    · simp [encodeDataProcImm, hcond] at h
  | ubfm is64 n immr imms rn rd =>
    by_cases hcond : validBitfield is64 n immr imms = true
    · obtain ⟨w', hw', hd'⟩ := decode_encode_ubfm is64 n immr imms rn rd hcond
      simp only [encodeDataProcImm, hcond, ↓reduceIte, Option.some.injEq] at h hw'
      rw [← h, hw']; exact hd'
    · simp [encodeDataProcImm, hcond] at h
  | extr is64 n rm imms rn rd =>
    by_cases hcond : validExtr is64 n imms = true
    · obtain ⟨w', hw', hd'⟩ := decode_encode_extr is64 n rm imms rn rd hcond
      simp only [encodeDataProcImm, hcond, ↓reduceIte, Option.some.injEq] at h hw'
      rw [← h, hw']; exact hd'
    · simp [encodeDataProcImm, hcond] at h

private theorem readGpr64_advancePc (s : ArchState) (idx : GprIdx) :
    readGpr64 (advancePc s) idx = readGpr64 s idx := rfl

private theorem readSp_advancePc (s : ArchState) :
    readSp (advancePc s) = readSp s := rfl

private theorem readGpr64_setNzcv (s : ArchState) (f : Nzcv) (idx : GprIdx) :
    readGpr64 (setNzcv s f) idx = readGpr64 s idx := rfl

private theorem readSp_setNzcv (s : ArchState) (f : Nzcv) :
    readSp (setNzcv s f) = readSp s := by
  simp [readSp, setNzcv]

theorem exec_adr_pc_rel (s : ArchState) (imm21 : BitVec 21) (rd : GprIdx)
    (hrd : rd.toNat < 31) :
    ∃ s', execDataProcImm (.adr imm21 rd) s = Except.ok s' ∧
      readGpr64 s' rd = s.pc + BitVec.signExtend 64 imm21 ∧
      s'.pc = s.pc + 4#64 := by
  refine ⟨advancePc (writeGpr64 s rd (s.pc + BitVec.signExtend 64 imm21)), rfl, ?_, ?_⟩
  · rw [readGpr64_advancePc, readGpr64_write_same s rd _ hrd]
  · simp [advancePc, writeGpr64, hrd]

theorem exec_adrp_page_base (s : ArchState) (imm21 : BitVec 21) (rd : GprIdx)
    (hrd : rd.toNat < 31) :
    ∃ s', execDataProcImm (.adrp imm21 rd) s = Except.ok s' ∧
      readGpr64 s' rd = (s.pc &&& (~~~0xfff#64)) + ((BitVec.signExtend 64 imm21) <<< 12) ∧
      s'.pc = s.pc + 4#64 := by
  refine ⟨advancePc (writeGpr64 s rd ((s.pc &&& (~~~0xfff#64)) + ((BitVec.signExtend 64 imm21) <<< 12))),
    rfl, ?_, ?_⟩
  · rw [readGpr64_advancePc, readGpr64_write_same s rd _ hrd]
  · simp [advancePc, writeGpr64, hrd]

private theorem extract12_add_zero (a b : BitVec 64)
    (ha : ∀ k, k < 12 → a.getLsbD k = false)
    (hb : ∀ k, k < 12 → b.getLsbD k = false) :
    BitVec.extractLsb' 0 12 (a + b) = 0#12 := by
  have mod_zero : ∀ (x : BitVec 64), (∀ k, k < 12 → x.getLsbD k = false) → x.toNat % 4096 = 0 := by
    intro x hx
    have hpow : x.toNat % 2^12 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_mod_two_pow]
      by_cases hk : k < 12
      · have : x.toNat.testBit k = x.getLsbD k := rfl
        simp [hk, this, hx k hk]
      · simp [hk]
    simpa [show (2^12 : Nat) = 4096 by decide] using hpow
  have hma := mod_zero a ha
  have hmb := mod_zero b hb
  apply BitVec.eq_of_toNat_eq
  change ((a.toNat + b.toNat) % 2^64) % 2^12 = 0
  have hmod_pow : (2^64 : Nat) % 4096 = 0 := by decide
  rw [show (2^12 : Nat) = 4096 by decide]
  omega

theorem exec_adrp_clears_low12 (s : ArchState) (imm21 : BitVec 21) (rd : GprIdx) :
    ∃ s', execDataProcImm (.adrp imm21 rd) s = Except.ok s' ∧
      BitVec.extractLsb' 0 12 (readGpr64 s' rd) = 0#12 := by
  refine ⟨advancePc (writeGpr64 s rd ((s.pc &&& (~~~0xfff#64)) + ((BitVec.signExtend 64 imm21) <<< 12))),
    rfl, ?_⟩
  by_cases hrd : rd.toNat < 31
  · rw [readGpr64_advancePc, readGpr64_write_same s rd _ hrd]
    apply extract12_add_zero
    · intro k hk
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
      have h1 : (0xfff#64 : BitVec 64).getLsbD k = true := by
        change (0xfff : Nat).testBit k = true
        rw [show (0xfff : Nat) = 2^12 - 1 by decide, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk
      have hlt : k < 64 := by omega
      simp [hlt, h1]
    · intro k hk
      rw [BitVec.getLsbD_shiftLeft]
      have hlt : k < 64 := by omega
      have hn : ¬(12 ≤ k) := by omega
      simp [hlt, hn]
  · simp [readGpr64, hrd]

theorem exec_cmpImm64_preserves_regs_sp (s : ArchState) (sh : Bool) (imm12 : BitVec 12)
    (rn : GprIdx) :
    ∃ s', execDataProcImm (cmpImm true sh imm12 rn) s = Except.ok s' ∧
      (∀ idx, readGpr64 s' idx = readGpr64 s idx) ∧
      readSp s' = readSp s ∧
      s'.pc = s.pc + 4#64 := by
  refine ⟨_, rfl, ?_, ?_, rfl⟩
  · intro idx
    simp [readGpr64_advancePc, readGpr64_setNzcv, writeGpr64_xzr_noop]
  · simp [readSp_advancePc, readSp_setNzcv, writeGpr64_xzr_noop]

theorem exec_cmpImm64_carry_no_borrow (s : ArchState) (sh : Bool) (imm12 : BitVec 12)
    (rn : GprIdx) :
    ∃ s', execDataProcImm (cmpImm true sh imm12 rn) s = Except.ok s' ∧
      s'.pstate.c = decide ((readGprOrSp64 s rn).toNat ≥ (addSubImm64 sh imm12).toNat) := by
  refine ⟨_, rfl, ?_⟩
  simp only [advancePc, setNzcv, ↓reduceIte]
  have hx := (readGprOrSp64 s rn).isLt
  have hy := (addSubImm64 sh imm12).isLt
  have hnot : (~~~(addSubImm64 sh imm12)).toNat = 2^64 - 1 - (addSubImm64 sh imm12).toNat := by
    rw [BitVec.toNat_not]
  rw [hnot]
  by_cases hge : (readGprOrSp64 s rn).toNat ≥ (addSubImm64 sh imm12).toNat
  · rw [decide_eq_true hge]
    simp only [BitVec.toNat_ofNat, bne_iff_ne]
    omega
  · rw [decide_eq_false hge]
    simp only [BitVec.toNat_ofNat, bne_eq_false_iff_eq]
    omega

theorem exec_cmpImm64_zero_flag (s : ArchState) (sh : Bool) (imm12 : BitVec 12)
    (rn : GprIdx) :
    ∃ s', execDataProcImm (cmpImm true sh imm12 rn) s = Except.ok s' ∧
      s'.pstate.z = (readGprOrSp64 s rn == addSubImm64 sh imm12) := by
  refine ⟨_, rfl, ?_⟩
  change (addWithCarry64 (readGprOrSp64 s rn) (~~~addSubImm64 sh imm12) true).2.z = _
  have hsub := addWithCarry64_sub_eq_carry_one (readGprOrSp64 s rn) (addSubImm64 sh imm12)
  change ((addWithCarry64 (readGprOrSp64 s rn) (~~~addSubImm64 sh imm12) true).1 == 0#64) = _
  rw [hsub]
  by_cases heq : readGprOrSp64 s rn = addSubImm64 sh imm12
  · simp [heq]
  · have hne : readGprOrSp64 s rn - addSubImm64 sh imm12 ≠ 0#64 := by
      intro h0
      have h1 := congrArg (fun x => x + addSubImm64 sh imm12) h0
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      exact heq h1
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr heq]

theorem exec_tstImm64_preserves_regs_sp (s : ArchState) (n : BitVec 1) (immr imms : BitVec 6)
    (rn : GprIdx) (wmask tmask : BitVec 64)
    (hmask : decodeBitMasks 64 n imms immr true = some (wmask, tmask)) :
    ∃ s', execDataProcImm (tstImm true n immr imms rn) s = Except.ok s' ∧
      (∀ idx, readGpr64 s' idx = readGpr64 s idx) ∧
      readSp s' = readSp s ∧
      s'.pc = s.pc + 4#64 := by
  let res := readGpr64 s rn &&& wmask
  let flags : Nzcv := { n := res.msb, z := res == 0#64, c := false, v := false }
  refine ⟨advancePc (setNzcv (writeGpr64 s 31#5 res) flags), ?_, ?_, ?_, ?_⟩
  · unfold execDataProcImm execLogicalImm
    simp only [↓reduceIte, hmask]
    rfl
  · intro idx
    simp [readGpr64_advancePc, readGpr64_setNzcv, writeGpr64_xzr_noop]
  · simp [readSp_advancePc, readSp_setNzcv, writeGpr64_xzr_noop]
  · simp [advancePc, setNzcv, writeGpr64_xzr_noop]

theorem exec_tstImm64_clears_cv (s : ArchState) (n : BitVec 1) (immr imms : BitVec 6)
    (rn : GprIdx) (wmask tmask : BitVec 64)
    (hmask : decodeBitMasks 64 n imms immr true = some (wmask, tmask)) :
    ∃ s', execDataProcImm (tstImm true n immr imms rn) s = Except.ok s' ∧
      s'.pstate.c = false ∧ s'.pstate.v = false := by
  let res := readGpr64 s rn &&& wmask
  let flags : Nzcv := { n := res.msb, z := res == 0#64, c := false, v := false }
  refine ⟨advancePc (setNzcv (writeGpr64 s 31#5 res) flags), ?_, rfl, rfl⟩
  unfold execDataProcImm execLogicalImm
  simp only [↓reduceIte, hmask]
  rfl

theorem exec_movz_movk_reconstructs_64 (s : ArchState) (rd : GprIdx) (val : BitVec 64)
    (hrd : rd.toNat < 31) :
    let h0 : BitVec 16 := BitVec.extractLsb' 0 16 val
    let h1 : BitVec 16 := BitVec.extractLsb' 16 16 val
    let h2 : BitVec 16 := BitVec.extractLsb' 32 16 val
    let h3 : BitVec 16 := BitVec.extractLsb' 48 16 val
    ∃ s1 s2 s3 s4,
      execDataProcImm (.movz true 0#2 h0 rd) s = Except.ok s1 ∧
      execDataProcImm (.movk true 1#2 h1 rd) s1 = Except.ok s2 ∧
      execDataProcImm (.movk true 2#2 h2 rd) s2 = Except.ok s3 ∧
      execDataProcImm (.movk true 3#2 h3 rd) s3 = Except.ok s4 ∧
      readGpr64 s4 rd = val ∧
      s4.pc = s.pc + 16#64 := by
  dsimp only
  let h0 : BitVec 16 := BitVec.extractLsb' 0 16 val
  let h1 : BitVec 16 := BitVec.extractLsb' 16 16 val
  let h2 : BitVec 16 := BitVec.extractLsb' 32 16 val
  let h3 : BitVec 16 := BitVec.extractLsb' 48 16 val
  let v1 : BitVec 64 := (BitVec.zeroExtend 64 h0) <<< 0
  let v2 : BitVec 64 := (v1 &&& ~~~(0xffff#64 <<< 16)) ||| ((BitVec.zeroExtend 64 h1) <<< 16)
  let v3 : BitVec 64 := (v2 &&& ~~~(0xffff#64 <<< 32)) ||| ((BitVec.zeroExtend 64 h2) <<< 32)
  let v4 : BitVec 64 := (v3 &&& ~~~(0xffff#64 <<< 48)) ||| ((BitVec.zeroExtend 64 h3) <<< 48)
  let s1 := advancePc (writeGpr64 s rd v1)
  let s2 := advancePc (writeGpr64 s1 rd v2)
  let s3 := advancePc (writeGpr64 s2 rd v3)
  let s4 := advancePc (writeGpr64 s3 rd v4)
  refine ⟨s1, s2, s3, s4, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold execDataProcImm
    dsimp only [validMoveWideHw]
    change Except.ok (advancePc (writeGpr64 s1 rd ((readGpr64 s1 rd &&& ~~~(0xffff#64 <<< 16)) ||| ((BitVec.zeroExtend 64 h1) <<< 16)))) = Except.ok s2
    rw [readGpr64_advancePc, readGpr64_write_same s rd v1 hrd]
  · unfold execDataProcImm
    dsimp only [validMoveWideHw]
    change Except.ok (advancePc (writeGpr64 s2 rd ((readGpr64 s2 rd &&& ~~~(0xffff#64 <<< 32)) ||| ((BitVec.zeroExtend 64 h2) <<< 32)))) = Except.ok s3
    rw [readGpr64_advancePc, readGpr64_write_same s1 rd v2 hrd]
  · unfold execDataProcImm
    dsimp only [validMoveWideHw]
    change Except.ok (advancePc (writeGpr64 s3 rd ((readGpr64 s3 rd &&& ~~~(0xffff#64 <<< 48)) ||| ((BitVec.zeroExtend 64 h3) <<< 48)))) = Except.ok s4
    rw [readGpr64_advancePc, readGpr64_write_same s2 rd v3 hrd]
  · rw [readGpr64_advancePc, readGpr64_write_same s3 rd v4 hrd]
    have hm16 : ∀ k : Nat, k < 16 → (0xffff#64 : BitVec 64).getLsbD k = true := by
      intro k hk
      change (0xffff : Nat).testBit k = true
      rw [show (0xffff : Nat) = 2^16 - 1 by decide, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hk
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [v4, v3, v2, v1, h0, h1, h2, h3, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h16 : i < 16
    · have d16 : decide (i < 16) = true := decide_eq_true h16
      have d32 : decide (i < 32) = true := decide_eq_true (by omega)
      have d48 : decide (i < 48) = true := decide_eq_true (by omega)
      simp [d16, d32, d48, hi]
    · by_cases h32 : i < 32
      · have d16 : decide (i < 16) = false := decide_eq_false h16
        have d32 : decide (i < 32) = true := decide_eq_true h32
        have d48 : decide (i < 48) = true := decide_eq_true (by omega)
        have dsub : decide (i - 16 < 16) = true := decide_eq_true (by omega)
        have dsub64 : decide (i - 16 < 64) = true := decide_eq_true (by omega)
        simp [d16, d32, d48, dsub, dsub64, hm16 (i - 16) (by omega), show 16 + (i - 16) = i by omega]
      · by_cases h48 : i < 48
        · have d32 : decide (i < 32) = false := decide_eq_false h32
          have d48 : decide (i < 48) = true := decide_eq_true h48
          have dsub : decide (i - 32 < 16) = true := decide_eq_true (by omega)
          have dsub64 : decide (i - 32 < 64) = true := decide_eq_true (by omega)
          simp [d32, d48, dsub, dsub64, hm16 (i - 32) (by omega), show 32 + (i - 32) = i by omega]
        · have d48 : decide (i < 48) = false := decide_eq_false h48
          have dsub : decide (i - 48 < 16) = true := decide_eq_true (by omega)
          have dsub64 : decide (i - 48 < 64) = true := decide_eq_true (by omega)
          simp [d48, dsub, dsub64, hm16 (i - 48) (by omega), show 48 + (i - 48) = i by omega]
  · simp [s4, s3, s2, s1, advancePc, writeGpr64, hrd, BitVec.add_assoc]

theorem exec_addImm32_zero_extends (s : ArchState) (sh : Bool) (imm12 : BitVec 12)
    (rn rd : GprIdx) (hrd : rd.toNat < 31) :
    ∃ s', execDataProcImm (.addImm false sh imm12 rn rd) s = Except.ok s' ∧
      BitVec.extractLsb' 32 32 (readGpr64 s' rd) = 0#32 := by
  let res := (addWithCarry32 (readGprOrSp32 s rn) (addSubImm32 sh imm12) false).1
  refine ⟨advancePc (writeGprOrSp32 s rd res), rfl, ?_⟩
  have hwr : writeGprOrSp32 s rd res = writeGpr32 s rd res := by
    simp [writeGprOrSp32, writeGprOrSp64, writeGpr32, writeGpr64, hrd]
  rw [readGpr64_advancePc, hwr]
  exact writeGpr32_zero_extends s rd res hrd

theorem exec_movz32_zero_extends (s : ArchState) (hw : BitVec 2) (imm16 : BitVec 16)
    (rd : GprIdx) (hrd : rd.toNat < 31) (hvalid : validMoveWideHw false hw = true) :
    ∃ s', execDataProcImm (.movz false hw imm16 rd) s = Except.ok s' ∧
      BitVec.extractLsb' 32 32 (readGpr64 s' rd) = 0#32 := by
  let res32 := (BitVec.zeroExtend 32 imm16) <<< (hw.toNat * 16)
  refine ⟨advancePc (writeGpr32 s rd res32), by simp [execDataProcImm, hvalid, res32], ?_⟩
  rw [readGpr64_advancePc]
  exact writeGpr32_zero_extends s rd res32 hrd

theorem exec_subImm64_eq_gives_zero (s : ArchState) (sh : Bool) (imm12 : BitVec 12)
    (rn rd : GprIdx) (hrd : rd.toNat < 31)
    (heq : readGprOrSp64 s rn = addSubImm64 sh imm12) :
    ∃ s', execDataProcImm (.subImm true sh imm12 rn rd) s = Except.ok s' ∧
      readGpr64 s' rd = 0#64 := by
  refine ⟨advancePc (writeGprOrSp64 s rd (addWithCarry64 (readGprOrSp64 s rn) (~~~addSubImm64 sh imm12) true).1),
    rfl, ?_⟩
  rw [readGpr64_advancePc, addWithCarry64_sub_eq_carry_one, heq, BitVec.sub_self]
  have hwr : writeGprOrSp64 s rd 0#64 = writeGpr64 s rd 0#64 := by
    simp [writeGprOrSp64, writeGpr64, hrd]
  rw [hwr, readGpr64_write_same s rd 0#64 hrd]

theorem exec_subImm64_zero_gives_self (s : ArchState) (sh : Bool) (rn rd : GprIdx)
    (hrd : rd.toNat < 31) :
    ∃ s', execDataProcImm (.subImm true sh 0#12 rn rd) s = Except.ok s' ∧
      readGpr64 s' rd = readGprOrSp64 s rn := by
  refine ⟨advancePc (writeGprOrSp64 s rd (addWithCarry64 (readGprOrSp64 s rn) (~~~addSubImm64 sh 0#12) true).1),
    rfl, ?_⟩
  have hz : addSubImm64 sh 0#12 = 0#64 := by
    cases sh <;> rfl
  rw [readGpr64_advancePc, addWithCarry64_sub_eq_carry_one, hz, BitVec.sub_zero]
  have hwr : writeGprOrSp64 s rd (readGprOrSp64 s rn) = writeGpr64 s rd (readGprOrSp64 s rn) := by
    simp [writeGprOrSp64, writeGpr64, hrd]
  rw [hwr, readGpr64_write_same s rd _ hrd]

theorem exec_extr64_imms0_selects_rm (s : ArchState) (rm rn rd : GprIdx)
    (hrd : rd.toNat < 31) :
    ∃ s', execDataProcImm (.extr true 1#1 rm 0#6 rn rd) s = Except.ok s' ∧
      readGpr64 s' rd = readGpr64 s rm := by
  refine ⟨advancePc (writeGpr64 s rd (BitVec.extractLsb' 0 64 ((readGpr64 s rn ++ readGpr64 s rm) >>> 0))),
    rfl, ?_⟩
  rw [readGpr64_advancePc, readGpr64_write_same s rd _ hrd]
  exact (extractLsb'_of_append_eq (readGpr64 s rn) (readGpr64 s rm)).1

theorem exec_extr32_imms0_selects_rm (s : ArchState) (rm rn rd : GprIdx)
    (hrd : rd.toNat < 31) :
    ∃ s', execDataProcImm (.extr false 0#1 rm 0#6 rn rd) s = Except.ok s' ∧
      readGpr64 s' rd = BitVec.zeroExtend 64 (readGpr32 s rm) := by
  refine ⟨advancePc (writeGpr32 s rd (BitVec.extractLsb' 0 32 ((readGpr32 s rn ++ readGpr32 s rm) >>> 0))),
    rfl, ?_⟩
  rw [readGpr64_advancePc]
  simp only [writeGpr32, readGpr64_write_same s rd _ hrd]
  rw [BitVec.ushiftRight_zero, (extractLsb'_of_append_eq (readGpr32 s rn) (readGpr32 s rm)).1]

theorem exec_andImm_all_ones_faults (s : ArchState) (immr : BitVec 6) (rn rd : GprIdx) :
    execDataProcImm (.andImm true 1#1 immr 0x3f#6 rn rd) s = Except.error (illegalFault s) := by
  unfold execDataProcImm execLogicalImm
  simp only [↓reduceIte, decodeBitMasks_rejects_all_ones]

theorem exec_andImm_32bit_N1_faults (s : ArchState) (immr imms : BitVec 6) (rn rd : GprIdx) :
    execDataProcImm (.andImm false 1#1 immr imms rn rd) s = Except.error (illegalFault s) := by
  unfold execDataProcImm execLogicalImm
  simp only [Bool.false_eq_true, ↓reduceIte, decodeBitMasks_rejects_32bit_N1]

theorem decode_andImm_32bit_N1_none (opc : BitVec 2) (immr imms : BitVec 6) (rn rd : GprIdx) :
    decodeDataProcImm (0#1 ++ opc ++ 0x24#6 ++ 1#1 ++ immr ++ imms ++ rn ++ rd) = none := by
  obtain ⟨h6, h31, _, hn, himmr, himms, _, _⟩ := logBf_fields false opc 0x24#6 1#1 immr imms rn rd
  have h5 := logBf_opGroup5 false opc 0x24#6 1#1 immr imms rn rd (Or.inl rfl)
  rw [show boolToBit1 false = 0#1 from rfl] at h5 h6 h31 hn himmr himms
  unfold decodeDataProcImm
  dsimp only
  rw [beq_eq_false_iff_ne.mpr h5, h6, h31, hn, himmr, himms]
  simp only [show ((0x24#6 : BitVec 6) == 0x22#6) = false from rfl,
    show ((0x24#6 : BitVec 6) == 0x24#6) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  rw [decodeBitMasks_rejects_32bit_N1]
  rfl

theorem encode_andImm_all_ones_none (immr : BitVec 6) (rn rd : GprIdx) :
    encodeDataProcImm (.andImm true 1#1 immr 0x3f#6 rn rd) = none := by
  simp [encodeDataProcImm, decodeBitMasks_rejects_all_ones]

theorem encode_movz32_bad_hw_none (imm16 : BitVec 16) (rd : GprIdx) :
    encodeDataProcImm (.movz false 2#2 imm16 rd) = none := by
  simp [encodeDataProcImm, validMoveWideHw]

theorem exec_movz32_bad_hw_faults (s : ArchState) (imm16 : BitVec 16) (rd : GprIdx) :
    execDataProcImm (.movz false 2#2 imm16 rd) s = Except.error (illegalFault s) := by
  simp [execDataProcImm, validMoveWideHw]

theorem exec_addImm64_xzr_writes_sp (s : ArchState) (sh : Bool) (imm12 : BitVec 12)
    (rn : GprIdx) :
    ∃ s', execDataProcImm (.addImm true sh imm12 rn 31#5) s = Except.ok s' ∧
      readSp s' = (addWithCarry64 (readGprOrSp64 s rn) (addSubImm64 sh imm12) false).1 ∧
      (∀ idx, readGpr64 s' idx = readGpr64 s idx) := by
  let res := (addWithCarry64 (readGprOrSp64 s rn) (addSubImm64 sh imm12) false).1
  refine ⟨advancePc (writeGprOrSp64 s 31#5 res), rfl, ?_, ?_⟩
  · by_cases hsp : s.pstate.spSel
    · cases hel : s.pstate.el <;> simp [advancePc, writeGprOrSp64, writeSp, readSp, hsp, hel, res]
    · simp [advancePc, writeGprOrSp64, writeSp, readSp, hsp, res]
  · intro idx
    rw [readGpr64_advancePc]
    exact writeGprOrSp64_sp_preserves_gpr s res idx

end Arm64
