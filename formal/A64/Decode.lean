import A64.Syntax

namespace A64

private def bits (w : BitVec 32) (hi lo : Nat) : BitVec (hi - lo + 1) :=
  (w >>> lo).setWidth (hi - lo + 1)

private def bit (w : BitVec 32) (i : Nat) : Bool :=
  w.getLsbD i

private def orderOfBits (a r : Bool) : MemOrder :=
  match a, r with
  | false, false => .none
  | true,  false => .acquire
  | false, true  => .release
  | true,  true  => .acqRel

private def orderToBits : MemOrder → BitVec 1 × BitVec 1
  | .none    => (0#1, 0#1)
  | .acquire => (1#1, 0#1)
  | .release => (0#1, 1#1)
  | .acqRel  => (1#1, 1#1)

private def validLsExt : ExtendKind → Bool
  | .uxtw | .uxtx | .sxtw | .sxtx => true
  | _ => false

def decodeMoveWide (w : BitVec 32) : Option Instr :=
  let sf := Width.ofSf (bits w 31 31)
  let opc := bits w 30 29
  let hw := bits w 22 21
  let imm16 := bits w 20 5
  let rd := bits w 4 0
  if sf == .w && hw.getLsbD 1 then none
  else
    match opc with
    | 0#2 => some (.movWide .movn sf rd imm16 hw)
    | 2#2 => some (.movWide .movz sf rd imm16 hw)
    | 3#2 => some (.movWide .movk sf rd imm16 hw)
    | _   => none

def decodeAddSubImm (w : BitVec 32) : Option Instr :=
  let sf := Width.ofSf (bits w 31 31)
  let op := AddSubOp.ofCode (bits w 30 29)
  let sh := bit w 22
  let imm12 := bits w 21 10
  let rn := bits w 9 5
  let rd := bits w 4 0
  some (.addSubImm op sf rd rn imm12 sh)

def decodeAddSubReg (w : BitVec 32) : Option Instr :=
  let sf := Width.ofSf (bits w 31 31)
  let op := AddSubOp.ofCode (bits w 30 29)
  let sh := bits w 23 22
  let rm := bits w 20 16
  let imm6 := bits w 15 10
  let rn := bits w 9 5
  let rd := bits w 4 0
  if sh == 3#2 then none
  else if sf == .w && imm6.getLsbD 5 then none
  else some (.addSubReg op sf rd rn rm (ShiftKind.ofCode sh) imm6)

def decodeAddSubExt (w : BitVec 32) : Option Instr :=
  let sf := Width.ofSf (bits w 31 31)
  let op := AddSubOp.ofCode (bits w 30 29)
  let rm := bits w 20 16
  let opt := ExtendKind.ofCode (bits w 15 13)
  let imm3 := bits w 12 10
  let rn := bits w 9 5
  let rd := bits w 4 0
  if imm3.toNat > 4 then none
  else some (.addSubExt op sf rd rn rm opt imm3)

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

def decodeLogicImm (w : BitVec 32) : Option Instr :=
  let sf := Width.ofSf (bits w 31 31)
  let opc := bits w 30 29
  let n := bits w 22 22
  let immr := bits w 21 16
  let imms := bits w 15 10
  let rn := bits w 9 5
  let rd := bits w 4 0
  if sf == .w && n == 1#1 then none
  else if (decodeBitMasks n imms immr true sf).isNone then none
  else some (.logicImm (LogicOp.ofBits opc 0#1) sf rd rn n immr imms)

def decodeLogicReg (w : BitVec 32) : Option Instr :=
  let sf := Width.ofSf (bits w 31 31)
  let opc := bits w 30 29
  let sh := ShiftKind.ofCode (bits w 23 22)
  let n := bits w 21 21
  let rm := bits w 20 16
  let imm6 := bits w 15 10
  let rn := bits w 9 5
  let rd := bits w 4 0
  if sf == .w && imm6.getLsbD 5 then none
  else some (.logicReg (LogicOp.ofBits opc n) sf rd rn rm sh imm6)

def decodeBitfield (w : BitVec 32) : Option Instr :=
  let sf := Width.ofSf (bits w 31 31)
  let opc := bits w 30 29
  let n := bits w 22 22
  let immr := bits w 21 16
  let imms := bits w 15 10
  let rn := bits w 9 5
  let rd := bits w 4 0
  if n != sf.sf then none
  else if sf == .w && (immr.getLsbD 5 || imms.getLsbD 5) then none
  else
    match opc with
    | 0#2 => some (.bitfield .sbfm sf rd rn n immr imms)
    | 1#2 => some (.bitfield .bfm sf rd rn n immr imms)
    | 2#2 => some (.bitfield .ubfm sf rd rn n immr imms)
    | _   => none

def decodeExtr (w : BitVec 32) : Option Instr :=
  let sf := Width.ofSf (bits w 31 31)
  let opc := bits w 30 29
  let n := bits w 22 22
  let o0 := bit w 21
  let rm := bits w 20 16
  let imms := bits w 15 10
  let rn := bits w 9 5
  let rd := bits w 4 0
  if opc != 0#2 || o0 || n != sf.sf then none
  else if sf == .w && imms.getLsbD 5 then none
  else some (.extr sf rd rn rm n imms)

def decodeDp3 (w : BitVec 32) : Option Instr :=
  let sf := Width.ofSf (bits w 31 31)
  let op54 := bits w 30 29
  let op31 := bits w 23 21
  let rm := bits w 20 16
  let o0 := bit w 15
  let ra := bits w 14 10
  let rn := bits w 9 5
  let rd := bits w 4 0
  if op54 != 0#2 then none
  else
    match op31, o0, sf with
    | 0#3, false, _  => some (.madd sf rd rn rm ra)
    | 0#3, true,  _  => some (.msub sf rd rn rm ra)
    | 1#3, false, .x => some (.smaddl rd rn rm ra)
    | 1#3, true,  .x => some (.smsubl rd rn rm ra)
    | 2#3, false, .x => if ra == 31#5 then some (.smulh rd rn rm) else none
    | 5#3, false, .x => some (.umaddl rd rn rm ra)
    | 5#3, true,  .x => some (.umsubl rd rn rm ra)
    | 6#3, false, .x => if ra == 31#5 then some (.umulh rd rn rm) else none
    | _,   _,     _  => none

def decodeDp2 (w : BitVec 32) : Option Instr :=
  let sf := Width.ofSf (bits w 31 31)
  let s := bit w 29
  let rm := bits w 20 16
  let opcode := bits w 15 10
  let rn := bits w 9 5
  let rd := bits w 4 0
  if s then none
  else
    match opcode with
    | 2#6  => some (.udiv sf rd rn rm)
    | 3#6  => some (.sdiv sf rd rn rm)
    | 8#6  => some (.shiftReg .lsl sf rd rn rm)
    | 9#6  => some (.shiftReg .lsr sf rd rn rm)
    | 10#6 => some (.shiftReg .asr sf rd rn rm)
    | 11#6 => some (.shiftReg .ror sf rd rn rm)
    | _    => none

def decodeDp1 (w : BitVec 32) : Option Instr :=
  let sf := Width.ofSf (bits w 31 31)
  let s := bit w 29
  let opcode2 := bits w 20 16
  let opcode := bits w 15 10
  let rn := bits w 9 5
  let rd := bits w 4 0
  if s || opcode2 != 0#5 then none
  else
    match opcode, sf with
    | 0#6, _  => some (.bitOp .rbit sf rd rn)
    | 1#6, _  => some (.bitOp .rev16 sf rd rn)
    | 2#6, .w => some (.bitOp .rev32 .w rd rn)
    | 2#6, .x => some (.bitOp .rev32 .x rd rn)
    | 3#6, .x => some (.bitOp .rev64 .x rd rn)
    | 4#6, _  => some (.bitOp .clz sf rd rn)
    | _,   _  => none

def decodeCondSel (w : BitVec 32) : Option Instr :=
  let sf := Width.ofSf (bits w 31 31)
  let op := bit w 30
  let s := bit w 29
  let rm := bits w 20 16
  let cond := Cond.ofCode (bits w 15 12)
  let op2 := bits w 11 10
  let rn := bits w 9 5
  let rd := bits w 4 0
  if s then none
  else
    match op, op2 with
    | false, 0#2 => some (.condSel .csel sf rd rn rm cond)
    | false, 1#2 => some (.condSel .csinc sf rd rn rm cond)
    | true,  0#2 => some (.condSel .csinv sf rd rn rm cond)
    | true,  1#2 => some (.condSel .csneg sf rd rn rm cond)
    | _,     _   => none

def decodeCondCmp (w : BitVec 32) : Option Instr :=
  let sf := Width.ofSf (bits w 31 31)
  let isSub := bit w 30
  let s := bit w 29
  let op2 := bits w 20 16
  let cond := Cond.ofCode (bits w 15 12)
  let isImm := bit w 11
  let o2 := bit w 10
  let rn := bits w 9 5
  let o3 := bit w 4
  let nzcv := bits w 3 0
  if !s || o2 || o3 then none
  else if isImm then some (.condCmpImm isSub sf rn op2 nzcv cond)
  else some (.condCmpReg isSub sf rn op2 nzcv cond)

def decodeSystem (w : BitVec 32) : Option Instr :=
  let l := bit w 21
  let op0 := bits w 20 19
  let op1 := bits w 18 16
  let crn := bits w 15 12
  let crm := bits w 11 8
  let op2 := bits w 7 5
  let rt := bits w 4 0
  if op0 == 0#2 && !l then
    if op1 == 3#3 && crn == 2#4 && rt == 31#5 then
      match crm, op2 with
      | 0#4, 0#3 => some (.hint .nop)
      | 0#4, 1#3 => some (.hint .yield)
      | 0#4, 2#3 => some (.hint .wfe)
      | 0#4, 3#3 => some (.hint .wfi)
      | 0#4, 4#3 => some (.hint .sev)
      | 0#4, 5#3 => some (.hint .sevl)
      | 2#4, 4#3 => some (.barrier .csdb)
      | 3#4, 1#3 => some (.pac .paciasp)
      | 3#4, 5#3 => some (.pac .autiasp)
      | 4#4, 0#3 => some (.pac (.bti 0#2))
      | 4#4, 2#3 => some (.pac (.bti 1#2))
      | 4#4, 4#3 => some (.pac (.bti 2#2))
      | 4#4, 6#3 => some (.pac (.bti 3#2))
      | _,   _   => none
    else if op1 == 3#3 && crn == 3#4 && rt == 31#5 then
      match op2 with
      | 2#3 => some (.clrex crm)
      | 4#3 =>
        if crm == 0#4 then some (.barrier .ssbb)
        else if crm == 4#4 then some (.barrier .pssbb)
        else some (.barrier (.dsb crm))
      | 5#3 => some (.barrier (.dmb crm))
      | 6#3 => some (.barrier (.isb crm))
      | 7#3 => if crm == 0#4 then some (.barrier .sb) else none
      | _   => none
    else if crn == 4#4 && rt == 31#5 then
      some (.msrImm op1 crm op2)
    else none
  else if op0 == 1#2 && !l then
    if crn == 7#4 then
      if crm == 1#4 || crm == 5#4 then some (.cacheOp .ic op1 crm op2 rt)
      else if crm == 4#4 || crm == 6#4 || crm == 10#4 || crm == 11#4 || crm == 12#4 || crm == 14#4 then
        some (.cacheOp .dc op1 crm op2 rt)
      else none
    else if crn == 8#4 then
      if crm == 1#4 || crm == 2#4 || crm == 3#4 || crm == 5#4 || crm == 6#4 || crm == 7#4 then
        some (.tlbOp op1 crm op2 rt)
      else none
    else none
  else if op0.getLsbD 1 then
    let o0 := bits w 19 19
    let sr := SysReg.ofEnc o0 op1 crn crm op2
    if l then some (.mrs rt sr) else some (.msr sr rt)
  else none

def decodeLoadStoreSingle (w : BitVec 32) : Option Instr :=
  let mw := MemWidth.ofSizeCode (bits w 31 30)
  let opc := bits w 23 22
  let rn := bits w 9 5
  let rt := bits w 4 0
  let addrOpt : Option AddrMode :=
    if bit w 24 then
      some (.unsignedOff rn (bits w 21 10))
    else if !bit w 21 then
      let imm9 := bits w 20 12
      match bits w 11 10 with
      | 0#2 => some (.unscaledOff rn imm9)
      | 1#2 => some (.postIdx rn imm9)
      | 3#2 => some (.preIdx rn imm9)
      | _   => none
    else if bits w 11 10 == 2#2 then
      let ext := ExtendKind.ofCode (bits w 15 13)
      if validLsExt ext then some (.regOff rn (bits w 20 16) ext (bit w 12))
      else none
    else none
  match addrOpt with
  | none => none
  | some addr =>
    if mw == .x && opc == 2#2 then
      match addr with
      | .preIdx _ _ | .postIdx _ _ => none
      | _ => some (.prfm rt addr)
    else
      match opc with
      | 0#2 => some (.str mw rt addr)
      | 1#2 => some (.ldr mw rt addr)
      | 2#2 =>
        match mw with
        | .x => none
        | _  => some (.ldrs mw .x rt addr)
      | 3#2 =>
        match mw with
        | .b | .h => some (.ldrs mw .w rt addr)
        | _       => none

def decodeLoadStorePair (w : BitVec 32) : Option Instr :=
  let opc := bits w 31 30
  let mode := bits w 24 23
  let l := bit w 22
  let imm7 := bits w 21 15
  let rt2 := bits w 14 10
  let rn := bits w 9 5
  let rt1 := bits w 4 0
  let widthOpt : Option Width :=
    match opc with
    | 0#2 => some .w
    | 2#2 => some .x
    | _   => none
  let addrOpt : Option PairAddrMode :=
    match mode with
    | 1#2 => some (.postIdx rn imm7)
    | 2#2 => some (.off rn imm7)
    | 3#2 => some (.preIdx rn imm7)
    | _   => none
  match widthOpt, addrOpt with
  | some wd, some addr =>
    if l then some (.ldp wd rt1 rt2 addr) else some (.stp wd rt1 rt2 addr)
  | _, _ => none

def decodeAtomicExcl (w : BitVec 32) : Option Instr :=
  let mw := MemWidth.ofSizeCode (bits w 31 30)
  let o2 := bit w 23
  let l := bit w 22
  let o1 := bit w 21
  let rs := bits w 20 16
  let o0 := bit w 15
  let rt2 := bits w 14 10
  let rn := bits w 9 5
  let rt := bits w 4 0
  if o1 then
    if o2 && rt2 == 31#5 then
      some (.cas mw (orderOfBits l o0) rs rt rn)
    else none
  else if rt2 != 31#5 then none
  else
    match o2, l, o0 with
    | true,  true,  true  => if rs == 31#5 then some (.ldar mw rt rn) else none
    | true,  false, true  => if rs == 31#5 then some (.stlr mw rt rn) else none
    | false, true,  true  => if rs == 31#5 then some (.ldaxr mw rt rn) else none
    | false, false, true  => some (.stlxr mw rs rt rn)
    | _,     _,     _     => none

def decodeLse (w : BitVec 32) : Option Instr :=
  let mw := MemWidth.ofSizeCode (bits w 31 30)
  let a := bit w 23
  let r := bit w 22
  let rs := bits w 20 16
  let opc := bits w 15 10
  let rn := bits w 9 5
  let rt := bits w 4 0
  let ord := orderOfBits a r
  match opc with
  | 0#6  => some (.lse .ldadd mw ord rs rt rn)
  | 4#6  => some (.lse .ldclr mw ord rs rt rn)
  | 8#6  => some (.lse .ldeor mw ord rs rt rn)
  | 12#6 => some (.lse .ldset mw ord rs rt rn)
  | 32#6 => some (.lse .swp mw ord rs rt rn)
  | _    => none

def decode (w : BitVec 32) : Option Instr :=
  if bits w 31 16 == 0#16 then
    some (.udf (bits w 15 0))
  else if (w &&& 0xffe0_0000#32) == 0xd400_0000#32 then
    let imm16 := bits w 20 5
    match bits w 4 0 with
    | 1#5 => some (.svc imm16)
    | 2#5 => some (.hvc imm16)
    | 3#5 => some (.smc imm16)
    | _   => none
  else if (w &&& 0xffe0_001f#32) == 0xd420_0000#32 then
    some (.brk (bits w 20 5))
  else if w == 0xd69f_03e0#32 then
    some .eret
  else if (w &&& 0xffff_fc1f#32) == 0xd61f_0000#32 then
    some (.br (bits w 9 5))
  else if (w &&& 0xffff_fc1f#32) == 0xd63f_0000#32 then
    some (.blr (bits w 9 5))
  else if (w &&& 0xffff_fc1f#32) == 0xd65f_0000#32 then
    some (.ret (bits w 9 5))
  else if (w &&& 0xffff_ffe0#32) == 0xdac1_43e0#32 then
    some (.pac (.xpaci (bits w 4 0)))
  else if (w &&& 0xffc0_0000#32) == 0xd500_0000#32 then
    decodeSystem w
  else if (w &&& 0x7c00_0000#32) == 0x1400_0000#32 then
    let imm26 := bits w 25 0
    if bit w 31 then some (.bl imm26) else some (.b imm26)
  else if (w &&& 0xff00_0010#32) == 0x5400_0000#32 then
    some (.bCond (Cond.ofCode (bits w 3 0)) (bits w 23 5))
  else if (w &&& 0x7e00_0000#32) == 0x3400_0000#32 then
    let sf := Width.ofSf (bits w 31 31)
    let imm19 := bits w 23 5
    let rt := bits w 4 0
    if bit w 24 then some (.cbnz sf rt imm19) else some (.cbz sf rt imm19)
  else if (w &&& 0x7e00_0000#32) == 0x3600_0000#32 then
    let b := (bits w 31 31).append (bits w 23 19)
    let imm14 := bits w 18 5
    let rt := bits w 4 0
    if bit w 24 then some (.tbnz rt b imm14) else some (.tbz rt b imm14)
  else if (w &&& 0x1f00_0000#32) == 0x1000_0000#32 then
    let imm21 := (bits w 23 5).append (bits w 30 29)
    let rd := bits w 4 0
    if bit w 31 then some (.adrp rd imm21) else some (.adr rd imm21)
  else if (w &&& 0x3f00_0000#32) == 0x1800_0000#32 then
    let opc := bits w 31 30
    let imm19 := bits w 23 5
    let rt := bits w 4 0
    match opc with
    | 0#2 => some (.ldrLit .w rt imm19)
    | 1#2 => some (.ldrLit .x rt imm19)
    | 2#2 => some (.ldrswLit rt imm19)
    | _   => none
  else if (w &&& 0x1f80_0000#32) == 0x1280_0000#32 then
    decodeMoveWide w
  else if (w &&& 0x1f80_0000#32) == 0x1100_0000#32 then
    decodeAddSubImm w
  else if (w &&& 0x1f20_0000#32) == 0x0b00_0000#32 then
    decodeAddSubReg w
  else if (w &&& 0x1fe0_0000#32) == 0x0b20_0000#32 then
    decodeAddSubExt w
  else if (w &&& 0x1f80_0000#32) == 0x1200_0000#32 then
    decodeLogicImm w
  else if (w &&& 0x1f00_0000#32) == 0x0a00_0000#32 then
    decodeLogicReg w
  else if (w &&& 0x1f80_0000#32) == 0x1300_0000#32 then
    decodeBitfield w
  else if (w &&& 0x1f80_0000#32) == 0x1380_0000#32 then
    decodeExtr w
  else if (w &&& 0x1f00_0000#32) == 0x1b00_0000#32 then
    decodeDp3 w
  else if (w &&& 0x5fe0_0000#32) == 0x1ac0_0000#32 then
    decodeDp2 w
  else if (w &&& 0x5fe0_0000#32) == 0x5ac0_0000#32 then
    decodeDp1 w
  else if (w &&& 0x1fe0_0800#32) == 0x1a80_0000#32 then
    decodeCondSel w
  else if (w &&& 0x1fe0_0000#32) == 0x1a40_0000#32 then
    decodeCondCmp w
  else if (w &&& 0x3f00_0000#32) == 0x0800_0000#32 then
    decodeAtomicExcl w
  else if (w &&& 0x3f20_0c00#32) == 0x3820_0000#32 then
    decodeLse w
  else if (w &&& 0x3e00_0000#32) == 0x2800_0000#32 then
    decodeLoadStorePair w
  else if (w &&& 0x3e00_0000#32) == 0x3800_0000#32 then
    decodeLoadStoreSingle w
  else
    none

private def encLsAddr (baseWord : BitVec 32) (addr : AddrMode) (allowWb : Bool) : Option (BitVec 32) :=
  match addr with
  | .unsignedOff rn imm12 =>
    some (baseWord ||| (1#32 <<< 24) ||| (imm12.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5))
  | .unscaledOff rn imm9 =>
    some (baseWord ||| (imm9.setWidth 32 <<< 12) ||| (rn.setWidth 32 <<< 5))
  | .postIdx rn imm9 =>
    if allowWb then
      some (baseWord ||| (imm9.setWidth 32 <<< 12) ||| (1#32 <<< 10) ||| (rn.setWidth 32 <<< 5))
    else none
  | .preIdx rn imm9 =>
    if allowWb then
      some (baseWord ||| (imm9.setWidth 32 <<< 12) ||| (3#32 <<< 10) ||| (rn.setWidth 32 <<< 5))
    else none
  | .regOff rn rm ext scaled =>
    if validLsExt ext then
      let sc : BitVec 32 := if scaled then 1#32 <<< 12 else 0#32
      some (baseWord ||| (1#32 <<< 21) ||| (rm.setWidth 32 <<< 16) |||
            (ext.code.setWidth 32 <<< 13) ||| sc ||| (2#32 <<< 10) ||| (rn.setWidth 32 <<< 5))
    else none

private def encPairWord (wd : Width) (load : Bool) (rt1 rt2 : Reg) (addr : PairAddrMode) : Option (BitVec 32) :=
  let opc : BitVec 32 := match wd with | .w => 0#32 | .x => 2#32
  let l : BitVec 32 := if load then 1#32 <<< 22 else 0#32
  let (mode, rn, imm7) := match addr with
    | .postIdx r i => (1#32, r, i)
    | .off r i     => (2#32, r, i)
    | .preIdx r i  => (3#32, r, i)
  some ((opc <<< 30) ||| (5#32 <<< 27) ||| (mode <<< 23) ||| l |||
        (imm7.setWidth 32 <<< 15) ||| (rt2.setWidth 32 <<< 10) |||
        (rn.setWidth 32 <<< 5) ||| rt1.setWidth 32)

def encode : Instr → Option (BitVec 32)
  | .movWide op wd rd imm16 hw =>
    if wd == .w && hw.getLsbD 1 then none
    else
      let opc : BitVec 32 := match op with | .movn => 0#32 | .movz => 2#32 | .movk => 3#32
      some ((wd.sf.setWidth 32 <<< 31) ||| (opc <<< 29) ||| 0x1280_0000#32 |||
            (hw.setWidth 32 <<< 21) ||| (imm16.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .addSubImm op wd rd rn imm12 sh =>
    let shb : BitVec 32 := if sh then 1#32 <<< 22 else 0#32
    some ((wd.sf.setWidth 32 <<< 31) ||| (op.code.setWidth 32 <<< 29) ||| 0x1100_0000#32 |||
          shb ||| (imm12.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .addSubReg op wd rd rn rm sh imm6 =>
    if sh == .ror then none
    else if wd == .w && imm6.getLsbD 5 then none
    else
      some ((wd.sf.setWidth 32 <<< 31) ||| (op.code.setWidth 32 <<< 29) ||| 0x0b00_0000#32 |||
            (sh.code.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
            (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .addSubExt op wd rd rn rm ext imm3 =>
    if imm3.toNat > 4 then none
    else
      some ((wd.sf.setWidth 32 <<< 31) ||| (op.code.setWidth 32 <<< 29) ||| 0x0b20_0000#32 |||
            (rm.setWidth 32 <<< 16) ||| (ext.code.setWidth 32 <<< 13) |||
            (imm3.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .logicImm op wd rd rn n immr imms =>
    let (opc, inv) := op.bits
    if inv != 0#1 then none
    else if wd == .w && n == 1#1 then none
    else if (decodeBitMasks n imms immr true wd).isNone then none
    else
      some ((wd.sf.setWidth 32 <<< 31) ||| (opc.setWidth 32 <<< 29) ||| 0x1200_0000#32 |||
            (n.setWidth 32 <<< 22) ||| (immr.setWidth 32 <<< 16) |||
            (imms.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .logicReg op wd rd rn rm sh imm6 =>
    if wd == .w && imm6.getLsbD 5 then none
    else
      let (opc, inv) := op.bits
      some ((wd.sf.setWidth 32 <<< 31) ||| (opc.setWidth 32 <<< 29) ||| 0x0a00_0000#32 |||
            (sh.code.setWidth 32 <<< 22) ||| (inv.setWidth 32 <<< 21) |||
            (rm.setWidth 32 <<< 16) ||| (imm6.setWidth 32 <<< 10) |||
            (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .bitfield op wd rd rn n immr imms =>
    if n != wd.sf then none
    else if wd == .w && (immr.getLsbD 5 || imms.getLsbD 5) then none
    else
      let opc : BitVec 32 := match op with | .sbfm => 0#32 | .bfm => 1#32 | .ubfm => 2#32
      some ((wd.sf.setWidth 32 <<< 31) ||| (opc <<< 29) ||| 0x1300_0000#32 |||
            (n.setWidth 32 <<< 22) ||| (immr.setWidth 32 <<< 16) |||
            (imms.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .extr wd rd rn rm n imms =>
    if n != wd.sf then none
    else if wd == .w && imms.getLsbD 5 then none
    else
      some ((wd.sf.setWidth 32 <<< 31) ||| 0x1380_0000#32 ||| (n.setWidth 32 <<< 22) |||
            (rm.setWidth 32 <<< 16) ||| (imms.setWidth 32 <<< 10) |||
            (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .shiftReg op wd rd rn rm =>
    let code : BitVec 32 := match op with | .lsl => 8#32 | .lsr => 9#32 | .asr => 10#32 | .ror => 11#32
    some ((wd.sf.setWidth 32 <<< 31) ||| 0x1ac0_0000#32 ||| (rm.setWidth 32 <<< 16) |||
          (code <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .madd wd rd rn rm ra =>
    some ((wd.sf.setWidth 32 <<< 31) ||| 0x1b00_0000#32 ||| (rm.setWidth 32 <<< 16) |||
          (ra.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .msub wd rd rn rm ra =>
    some ((wd.sf.setWidth 32 <<< 31) ||| 0x1b00_8000#32 ||| (rm.setWidth 32 <<< 16) |||
          (ra.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .smaddl rd rn rm ra =>
    some (0x9b20_0000#32 ||| (rm.setWidth 32 <<< 16) ||| (ra.setWidth 32 <<< 10) |||
          (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .smsubl rd rn rm ra =>
    some (0x9b20_8000#32 ||| (rm.setWidth 32 <<< 16) ||| (ra.setWidth 32 <<< 10) |||
          (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .umaddl rd rn rm ra =>
    some (0x9ba0_0000#32 ||| (rm.setWidth 32 <<< 16) ||| (ra.setWidth 32 <<< 10) |||
          (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .umsubl rd rn rm ra =>
    some (0x9ba0_8000#32 ||| (rm.setWidth 32 <<< 16) ||| (ra.setWidth 32 <<< 10) |||
          (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .smulh rd rn rm =>
    some (0x9b40_7c00#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .umulh rd rn rm =>
    some (0x9bc0_7c00#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .udiv wd rd rn rm =>
    some ((wd.sf.setWidth 32 <<< 31) ||| 0x1ac0_0800#32 ||| (rm.setWidth 32 <<< 16) |||
          (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .sdiv wd rd rn rm =>
    some ((wd.sf.setWidth 32 <<< 31) ||| 0x1ac0_0c00#32 ||| (rm.setWidth 32 <<< 16) |||
          (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .bitOp op wd rd rn =>
    match op, wd with
    | .rev64, .w => none
    | _, _ =>
      let code : BitVec 32 := match op with
        | .rbit => 0#32 | .rev16 => 1#32 | .rev32 => 2#32 | .rev64 => 3#32 | .clz => 4#32
      some ((wd.sf.setWidth 32 <<< 31) ||| 0x5ac0_0000#32 ||| (code <<< 10) |||
            (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .condSel op wd rd rn rm cond =>
    let base : BitVec 32 := match op with
      | .csel  => 0x1a80_0000#32
      | .csinc => 0x1a80_0400#32
      | .csinv => 0x5a80_0000#32
      | .csneg => 0x5a80_0400#32
    some ((wd.sf.setWidth 32 <<< 31) ||| base ||| (rm.setWidth 32 <<< 16) |||
          (cond.code.setWidth 32 <<< 12) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .condCmpReg isSub wd rn rm nzcv cond =>
    let base : BitVec 32 := if isSub then 0x7a40_0000#32 else 0x3a40_0000#32
    some ((wd.sf.setWidth 32 <<< 31) ||| base ||| (rm.setWidth 32 <<< 16) |||
          (cond.code.setWidth 32 <<< 12) ||| (rn.setWidth 32 <<< 5) ||| nzcv.setWidth 32)
  | .condCmpImm isSub wd rn imm5 nzcv cond =>
    let base : BitVec 32 := if isSub then 0x7a40_0800#32 else 0x3a40_0800#32
    some ((wd.sf.setWidth 32 <<< 31) ||| base ||| (imm5.setWidth 32 <<< 16) |||
          (cond.code.setWidth 32 <<< 12) ||| (rn.setWidth 32 <<< 5) ||| nzcv.setWidth 32)
  | .b imm26 => some (0x1400_0000#32 ||| imm26.setWidth 32)
  | .bl imm26 => some (0x9400_0000#32 ||| imm26.setWidth 32)
  | .bCond cond imm19 =>
    some (0x5400_0000#32 ||| (imm19.setWidth 32 <<< 5) ||| cond.code.setWidth 32)
  | .cbz wd rt imm19 =>
    some ((wd.sf.setWidth 32 <<< 31) ||| 0x3400_0000#32 ||| (imm19.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .cbnz wd rt imm19 =>
    some ((wd.sf.setWidth 32 <<< 31) ||| 0x3500_0000#32 ||| (imm19.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .tbz rt b imm14 =>
    some (((b >>> 5).setWidth 32 <<< 31) ||| 0x3600_0000#32 ||| ((b &&& 31#6).setWidth 32 <<< 19) |||
          (imm14.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .tbnz rt b imm14 =>
    some (((b >>> 5).setWidth 32 <<< 31) ||| 0x3700_0000#32 ||| ((b &&& 31#6).setWidth 32 <<< 19) |||
          (imm14.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .br rn => some (0xd61f_0000#32 ||| (rn.setWidth 32 <<< 5))
  | .blr rn => some (0xd63f_0000#32 ||| (rn.setWidth 32 <<< 5))
  | .ret rn => some (0xd65f_0000#32 ||| (rn.setWidth 32 <<< 5))
  | .adr rd imm21 =>
    some (0x1000_0000#32 ||| ((imm21 &&& 3#21).setWidth 32 <<< 29) |||
          (((imm21 >>> 2).setWidth 32 &&& 0x7ffff#32) <<< 5) ||| rd.setWidth 32)
  | .adrp rd imm21 =>
    some (0x9000_0000#32 ||| ((imm21 &&& 3#21).setWidth 32 <<< 29) |||
          (((imm21 >>> 2).setWidth 32 &&& 0x7ffff#32) <<< 5) ||| rd.setWidth 32)
  | .ldrLit wd rt imm19 =>
    let opc : BitVec 32 := match wd with | .w => 0x1800_0000#32 | .x => 0x5800_0000#32
    some (opc ||| (imm19.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .ldrswLit rt imm19 =>
    some (0x9800_0000#32 ||| (imm19.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .ldr mw rt addr =>
    encLsAddr ((mw.sizeCode.setWidth 32 <<< 30) ||| 0x3840_0000#32 ||| rt.setWidth 32) addr true
  | .ldrs mw wd rt addr =>
    match mw, wd with
    | .x, _  => none
    | .w, .w => none
    | _,  .x => encLsAddr ((mw.sizeCode.setWidth 32 <<< 30) ||| 0x3880_0000#32 ||| rt.setWidth 32) addr true
    | _,  .w => encLsAddr ((mw.sizeCode.setWidth 32 <<< 30) ||| 0x38c0_0000#32 ||| rt.setWidth 32) addr true
  | .str mw rt addr =>
    encLsAddr ((mw.sizeCode.setWidth 32 <<< 30) ||| 0x3800_0000#32 ||| rt.setWidth 32) addr true
  | .ldp wd rt1 rt2 addr => encPairWord wd true rt1 rt2 addr
  | .stp wd rt1 rt2 addr => encPairWord wd false rt1 rt2 addr
  | .prfm op addr =>
    encLsAddr (0xf880_0000#32 ||| op.setWidth 32) addr false
  | .ldar mw rt rn =>
    some ((mw.sizeCode.setWidth 32 <<< 30) ||| 0x08df_fc00#32 ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .stlr mw rt rn =>
    some ((mw.sizeCode.setWidth 32 <<< 30) ||| 0x089f_fc00#32 ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .ldaxr mw rt rn =>
    some ((mw.sizeCode.setWidth 32 <<< 30) ||| 0x085f_fc00#32 ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .stlxr mw rs rt rn =>
    some ((mw.sizeCode.setWidth 32 <<< 30) ||| 0x0800_fc00#32 ||| (rs.setWidth 32 <<< 16) |||
          (rn.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .clrex imm4 =>
    some (0xd503_305f#32 ||| (imm4.setWidth 32 <<< 8))
  | .lse op mw ord rs rt rn =>
    let (a, r) := orderToBits ord
    let opc : BitVec 32 := match op with
      | .ldadd => 0#32 | .ldclr => 4#32 | .ldeor => 8#32 | .ldset => 12#32 | .swp => 32#32
    some ((mw.sizeCode.setWidth 32 <<< 30) ||| 0x3820_0000#32 ||| (a.setWidth 32 <<< 23) |||
          (r.setWidth 32 <<< 22) ||| (rs.setWidth 32 <<< 16) ||| (opc <<< 10) |||
          (rn.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .cas mw ord rs rt rn =>
    let (l, o0) := orderToBits ord
    some ((mw.sizeCode.setWidth 32 <<< 30) ||| 0x08a0_7c00#32 ||| (l.setWidth 32 <<< 22) |||
          (rs.setWidth 32 <<< 16) ||| (o0.setWidth 32 <<< 15) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .barrier k =>
    match k with
    | .dmb crm => some (0xd503_30bf#32 ||| (crm.setWidth 32 <<< 8))
    | .dsb crm =>
      if crm == 0#4 || crm == 4#4 then none
      else some (0xd503_309f#32 ||| (crm.setWidth 32 <<< 8))
    | .isb crm => some (0xd503_30df#32 ||| (crm.setWidth 32 <<< 8))
    | .csdb    => some 0xd503_229f#32
    | .sb      => some 0xd503_30ff#32
    | .ssbb    => some 0xd503_309f#32
    | .pssbb   => some 0xd503_349f#32
  | .hint k =>
    match k with
    | .nop   => some 0xd503_201f#32
    | .yield => some 0xd503_203f#32
    | .wfe   => some 0xd503_205f#32
    | .wfi   => some 0xd503_207f#32
    | .sev   => some 0xd503_209f#32
    | .sevl  => some 0xd503_20bf#32
  | .pac k =>
    match k with
    | .bti t   => some (0xd503_241f#32 ||| (t.setWidth 32 <<< 6))
    | .paciasp => some 0xd503_233f#32
    | .autiasp => some 0xd503_23bf#32
    | .xpaci rd => some (0xdac1_43e0#32 ||| rd.setWidth 32)
  | .mrs rt sr =>
    if !sr.isCanonical then none
    else
      let (o0, o1, cn, cm, o2) := sr.toEnc
      some (0xd530_0000#32 ||| (o0.setWidth 32 <<< 19) ||| (o1.setWidth 32 <<< 16) |||
            (cn.setWidth 32 <<< 12) ||| (cm.setWidth 32 <<< 8) ||| (o2.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .msr sr rt =>
    if !sr.isCanonical then none
    else
      let (o0, o1, cn, cm, o2) := sr.toEnc
      some (0xd510_0000#32 ||| (o0.setWidth 32 <<< 19) ||| (o1.setWidth 32 <<< 16) |||
            (cn.setWidth 32 <<< 12) ||| (cm.setWidth 32 <<< 8) ||| (o2.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .msrImm op1 crm op2 =>
    some (0xd500_401f#32 ||| (op1.setWidth 32 <<< 16) ||| (crm.setWidth 32 <<< 8) ||| (op2.setWidth 32 <<< 5))
  | .cacheOp kind op1 crm op2 rt =>
    let ok := match kind with
      | .ic => crm == 1#4 || crm == 5#4
      | .dc => crm == 4#4 || crm == 6#4 || crm == 10#4 || crm == 11#4 || crm == 12#4 || crm == 14#4
    if ok then
      some (0xd508_7000#32 ||| (op1.setWidth 32 <<< 16) ||| (crm.setWidth 32 <<< 8) |||
            (op2.setWidth 32 <<< 5) ||| rt.setWidth 32)
    else none
  | .tlbOp op1 crm op2 rt =>
    if crm == 1#4 || crm == 2#4 || crm == 3#4 || crm == 5#4 || crm == 6#4 || crm == 7#4 then
      some (0xd508_8000#32 ||| (op1.setWidth 32 <<< 16) ||| (crm.setWidth 32 <<< 8) |||
            (op2.setWidth 32 <<< 5) ||| rt.setWidth 32)
    else none
  | .svc imm16 => some (0xd400_0001#32 ||| (imm16.setWidth 32 <<< 5))
  | .hvc imm16 => some (0xd400_0002#32 ||| (imm16.setWidth 32 <<< 5))
  | .smc imm16 => some (0xd400_0003#32 ||| (imm16.setWidth 32 <<< 5))
  | .brk imm16 => some (0xd420_0000#32 ||| (imm16.setWidth 32 <<< 5))
  | .eret      => some 0xd69f_03e0#32
  | .udf imm16 => some (imm16.setWidth 32)

end A64
