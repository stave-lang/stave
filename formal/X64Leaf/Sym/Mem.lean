import X64Leaf.Sym.State

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (SymExpr SymWrite SymRead simpConst)

def frameOff (addr : SymExpr) : Option Int := A64Leaf.isConstSpDelta addr entryVar

def lowZero (k : Nat) (v : BitVec 64) : Bool := v.toNat % 2 ^ k == 0

def lowZeroE (k : Nat) : SymExpr → Bool
  | .const v => lowZero k v
  | .bin .and .x _ (.const m) => lowZero k m
  | .bin .lsl .x _ (.const n) => decide (k ≤ n.toNat) && decide (n.toNat < 64)
  | _ => false

def plainLoad (id : Nat) (mw : A64.MemWidth) (addr : SymExpr) : SymExpr :=
  .load id mw false (match mw with | .x => .x | _ => .w) addr

def lowE (k : Nat) : SymExpr → SymExpr
  | .bin .or .x a b =>
    if lowZeroE k a then lowE k b else if lowZeroE k b then lowE k a else .bin .or .x a b
  | .un (.zext j) .x e => if k ≤ j then lowE k e else .un (.zext j) .x e
  | .un (.sext j) .x e => if k ≤ j then lowE k e else .un (.sext j) .x e
  | .load id mw s wd addr => if k ≤ 8 * mw.bytes then plainLoad id mw addr else .load id mw s wd addr
  | e => e

def fitsE (k : Nat) : SymExpr → Bool
  | .const v => decide (v.toNat < 2 ^ k)
  | .ite _ t f => fitsE k t && fitsE k f
  | .un (.zext j) .x _ => decide (j ≤ k) && decide (j < 64)
  | .load _ mw false _ _ => decide (8 * mw.bytes ≤ k)
  | _ => false

def narrowE (wd : X64.Width) (e : SymExpr) : SymExpr :=
  match wd with
  | .q => simpConst e
  | wd =>
    let x := lowE wd.bits (simpConst e)
    if fitsE wd.bits x then x else simpConst (zextE wd x)

def signLoad (k : Nat) : SymExpr → Option SymExpr
  | .load id mw false _ addr => if 8 * mw.bytes = k then some (.load id mw true .x addr) else none
  | _ => none

def widenE (wd : X64.Width) (e : SymExpr) : SymExpr :=
  match wd with
  | .q => simpConst e
  | wd =>
    let x := lowE wd.bits (simpConst e)
    if fitsE (wd.bits - 1) x then x
    else
      match signLoad wd.bits x with
      | some y => y
      | none => simpConst (sextE wd x)

def extNorm (op : A64Leaf.SymUn) (wd : A64.Width) (e : SymExpr) : SymExpr :=
  match op, wd with
  | .zext 8, .x => narrowE .b e
  | .zext 16, .x => narrowE .w e
  | .zext 32, .x => narrowE .d e
  | .sext 8, .x => widenE .b e
  | .sext 16, .x => widenE .w e
  | .sext 32, .x => widenE .d e
  | op, wd => .un op wd e

def loadNorm (id : Nat) (mw : A64.MemWidth) (signed : Bool) (wd : A64.Width) (addr : SymExpr) : SymExpr :=
  match mw, signed with
  | .x, _ => .load id .x false .x addr
  | mw, false => plainLoad id mw addr
  | mw, true => .load id mw true wd addr

def readE (signed : Bool) (wd : X64.Width) (e : SymExpr) : SymExpr :=
  if signed then widenE wd e else narrowE wd e

def cutE (sh : Nat) (wd : X64.Width) (e : SymExpr) : SymExpr :=
  if sh = 0 then narrowE wd e
  else narrowE wd (.bin .lsr .x e (.const (BitVec.ofNat 64 (8 * sh))))

def readFrame : List SymWrite → Int → X64.Width → Option SymExpr
  | [], _, _ => none
  | w :: ws, rel, wd =>
    match w.space with
    | .irMem => readFrame ws rel wd
    | .frame =>
      match frameOff w.addr with
      | none => none
      | some rw =>
        if rw ≤ rel ∧ rel + (wd.bytes : Int) ≤ rw + (w.mw.bytes : Int) then
          some (cutE (rel - rw).toNat wd w.val)
        else if rel + (wd.bytes : Int) ≤ rw ∨ rw + (w.mw.bytes : Int) ≤ rel then readFrame ws rel wd
        else none

def Frame.has (fr : Frame) (rel : Int) (n : Nat) : Bool :=
  decide (fr.low ≤ rel) && decide (rel + (n : Int) ≤ fr.high) && fr.clear rel n

def loadE (id : Nat) (wd : X64.Width) (signed : Bool) (addr : SymExpr) : SymExpr :=
  match wd with
  | .q => .load id .x false .x addr
  | wd => .load id (mwOf wd) signed (if signed then .x else .w) addr

def slotE (rel : Int) : SymExpr :=
  simpConst (.bin .add .x (.var entryVar) (.const (BitVec.ofInt 64 rel)))

def untouched : List SymWrite → Int → Nat → Bool
  | [], _, _ => true
  | w :: ws, rel, n =>
    match w.space with
    | .irMem => untouched ws rel n
    | .frame =>
      match frameOff w.addr with
      | none => false
      | some rw =>
        (decide (rel + (n : Int) ≤ rw) || decide (rw + (w.mw.bytes : Int) ≤ rel)) && untouched ws rel n

def pieceE (fr : Frame) (ws : List SymWrite) (rel : Int) (wd : X64.Width) : Option SymExpr :=
  match readFrame ws rel wd with
  | some e => some e
  | none =>
    if fr.has rel wd.bytes && untouched ws rel wd.bytes then some (loadE 0 wd false (slotE rel)) else none

def joinE (k : Nat) (whole lo hi : Option SymExpr) : Option SymExpr :=
  match whole, lo, hi with
  | some e, _, _ => some e
  | none, some a, some b => some (simpConst (.bin .or .x a (.bin .lsl .x b (.const (BitVec.ofNat 64 k)))))
  | _, _, _ => none

def wideW (fr : Frame) (ws : List SymWrite) (rel : Int) : Option SymExpr :=
  joinE 8 (pieceE fr ws rel .w) (pieceE fr ws rel .b) (pieceE fr ws (rel + 1) .b)

def wideD (fr : Frame) (ws : List SymWrite) (rel : Int) : Option SymExpr :=
  joinE 16 (pieceE fr ws rel .d) (wideW fr ws rel) (wideW fr ws (rel + 2))

def wideQ (fr : Frame) (ws : List SymWrite) (rel : Int) : Option SymExpr :=
  joinE 32 (pieceE fr ws rel .q) (wideD fr ws rel) (wideD fr ws (rel + 4))

def frameLoad (fr : Frame) (ws : List SymWrite) (rel : Int) : X64.Width → Option SymExpr
  | .b => pieceE fr ws rel .b
  | .w => wideW fr ws rel
  | .d => wideD fr ws rel
  | .q => wideQ fr ws rel

def held (ss : SymState) (rel : Int) : Bool :=
  match frameOff (ss.regs X64.Reg.rsp) with
  | some sp => decide (sp - 128 ≤ rel)
  | none => false

def symLoad (fr : Frame) (ss : SymState) (wd : X64.Width) (signed : Bool) (addr : SymExpr) :
    Except Refusal (SymExpr × SymState) :=
  match frameOff addr with
  | some rel =>
    if held ss rel then
      if fr.inHole rel wd.bytes then
        .ok (loadE ss.memId wd signed (simpConst addr),
          { ss with reads := ⟨ss.memId, simpConst addr, mwOf wd⟩ :: ss.reads })
      else match frameLoad fr ss.writes rel wd with
      | some e => .ok (readE signed wd e, ss)
      | none => .error (.code ss.pc "frame" "content not known")
    else .error (.code ss.pc "frame" "load below the red zone")
  | none =>
    .ok (loadE ss.memId wd signed (simpConst addr),
      { ss with reads := ⟨ss.memId, simpConst addr, mwOf wd⟩ :: ss.reads })

def symStore (fr : Frame) (ss : SymState) (wd : X64.Width) (addr val : SymExpr) :
    Except Refusal SymState :=
  match frameOff addr with
  | some rel =>
    if fr.has rel wd.bytes && held ss rel then
      .ok { ss with writes := ⟨ss.memId, .frame, simpConst addr, mwOf wd, narrowE wd val⟩ :: ss.writes }
    else if fr.inHole rel wd.bytes && held ss rel then
      .ok { ss with
        memId := ss.memId + 1
        writes := ⟨ss.memId, .irMem, simpConst addr, mwOf wd, narrowE wd val⟩ :: ss.writes }
    else .error (.code ss.pc "frame" "store outside the frame or below the red zone")
  | none =>
    .ok { ss with
      memId := ss.memId + 1
      writes := ⟨ss.memId, .irMem, simpConst addr, mwOf wd, narrowE wd val⟩ :: ss.writes }

def symReadOpd (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (signed : Bool) :
    X64.Opd → Except Refusal (SymExpr × SymState)
  | .reg r => .ok (readE signed wd (ss.regs r), ss)
  | .imm v => .ok (simpConst (extE signed wd (.const v)), ss)
  | .mem a => symLoad fr ss wd signed (symEa ss next a)
  | .high _ => .error (.code ss.pc "operand" "high byte register")

def symWriteOpd (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (o : X64.Opd)
    (e : SymExpr) : Except Refusal SymState :=
  match o with
  | .reg r => .ok (ss.writeReg r wd e)
  | .mem a => symStore fr ss wd (symEa ss next a) e
  | _ => .error (.code ss.pc "operand" "not writable")

def offE (e : SymExpr) (d : BitVec 64) : SymExpr := simpConst (.bin .add .x e (.const d))

def SymState.setX (ss : SymState) (r : X64.XReg) (v : SymExpr × SymExpr) : SymState :=
  { ss with xmm := fun i => if i = r then v else ss.xmm i }

def alignedE (addr : SymExpr) : Bool :=
  match frameOff addr with
  | some rel => rel % 16 == 8
  | none => false

def symLoadX (fr : Frame) (ss : SymState) (aligned : Bool) (addr : SymExpr) :
    Except Refusal ((SymExpr × SymExpr) × SymState) :=
  if aligned && !alignedE addr then .error (.code ss.pc "align" "alignment not known")
  else
    match symLoad fr ss .q false addr with
    | .error e => .error e
    | .ok (lo, s1) =>
      match symLoad fr s1 .q false (offE addr 8#64) with
      | .error e => .error e
      | .ok (hi, s2) => .ok ((lo, hi), s2)

def symStoreX (fr : Frame) (ss : SymState) (aligned : Bool) (addr : SymExpr) (v : SymExpr × SymExpr) :
    Except Refusal SymState :=
  if aligned && !alignedE addr then .error (.code ss.pc "align" "alignment not known")
  else
    match symStore fr ss .q addr v.1 with
    | .error e => .error e
    | .ok s1 => symStore fr s1 .q (offE addr 8#64) v.2

def symReadX (fr : Frame) (ss : SymState) (next : BitVec 64) :
    X64.XOpd → Except Refusal ((SymExpr × SymExpr) × SymState)
  | .reg r => .ok (ss.xmm r, ss)
  | .mem a => symLoadX fr ss true (symEa ss next a)

def xorE (a b : SymExpr) : SymExpr := simpConst (.bin .xor .x a b)

def symPush (fr : Frame) (ss : SymState) (next : BitVec 64) (src : X64.Opd) : Except Refusal SymState :=
  match symReadOpd fr ss next .q false src with
  | .error e => .error e
  | .ok (v, s1) =>
    match symStore fr s1 .q (offE (ss.regs X64.Reg.rsp) (-8#64)) v with
    | .error e => .error e
    | .ok s2 => .ok ((s2.setReg X64.Reg.rsp (offE (ss.regs X64.Reg.rsp) (-8#64))).go next)

def symPop (fr : Frame) (ss : SymState) (next : BitVec 64) (dst : X64.Opd) : Except Refusal SymState :=
  match symLoad fr ss .q false (ss.regs X64.Reg.rsp) with
  | .error e => .error e
  | .ok (v, s1) =>
    (symWriteOpd fr (s1.setReg X64.Reg.rsp (offE (ss.regs X64.Reg.rsp) 8#64)) next .q dst v).map (·.go next)

def symLeave (fr : Frame) (ss : SymState) (next : BitVec 64) : Except Refusal SymState :=
  match symLoad fr ss .q false (ss.regs X64.Reg.rbp) with
  | .error e => .error e
  | .ok (v, s1) =>
    .ok (((s1.setReg X64.Reg.rsp (offE (ss.regs X64.Reg.rbp) 8#64)).setReg X64.Reg.rbp v).go next)

def symPxor (fr : Frame) (ss : SymState) (next : BitVec 64) (dst : X64.XReg) (src : X64.XOpd) :
    Except Refusal SymState :=
  if src = .reg dst then .ok ((ss.setX dst (.const 0#64, .const 0#64)).go next)
  else
    match symReadX fr ss next src with
    | .error e => .error e
    | .ok (v, s1) =>
      .ok ((s1.setX dst (xorE (ss.xmm dst).1 v.1, xorE (ss.xmm dst).2 v.2)).go next)

def symToX (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (dst : X64.XReg) (src : X64.Opd) :
    Except Refusal SymState :=
  if X64.isWide wd then
    match symReadOpd fr ss next wd false src with
    | .error e => .error e
    | .ok (v, s1) => .ok ((s1.setX dst (v, .const 0#64)).go next)
  else .error (.code ss.pc "instr" "narrow xmm move")

def symMem (fr : Frame) (ss : SymState) (next : BitVec 64) (i : X64.MemInstr) :
    Except Refusal SymState :=
  match i with
  | .push src => symPush fr ss next src
  | .pop dst => symPop fr ss next dst
  | .leave => symLeave fr ss next
  | .xload al dst a =>
    match symLoadX fr ss al (symEa ss next a) with
    | .error e => .error e
    | .ok (v, s1) => .ok ((s1.setX dst v).go next)
  | .xstore al a src => (symStoreX fr ss al (symEa ss next a) (ss.xmm src)).map (·.go next)
  | .xmov dst src => .ok ((ss.setX dst (ss.xmm src)).go next)
  | .pxor dst src => symPxor fr ss next dst src
  | .toX wd dst src => symToX fr ss next wd dst src
  | .ofX wd dst src =>
    if X64.isWide wd then (symWriteOpd fr ss next wd dst (ss.xmm src).1).map (·.go next)
    else .error (.code ss.pc "instr" "narrow xmm move")
  | .xmovLow dst src => .ok ((ss.setX dst ((ss.xmm src).1, .const 0#64)).go next)
  | .fsLoad dst disp =>
    match symLoad fr ss .q false (offE (.var A64Leaf.threadVar) disp) with
    | .error e => .error e
    | .ok (v, s1) => .ok ((s1.setReg dst v).go next)

end X64Leaf
