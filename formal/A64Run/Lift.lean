import A64Run.FloatE
import A64Run.Sign

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

inductive RV where
  | full (e : E)
  | low (e : E)
  | init (r : Nat)
  | frame (k : Nat)
  | ptr (k s : Nat) (e : E)
  | page (i : Nat)
  | roPage (k b off : Nat)
  | ro (b : Nat) (e : E)
  | gpage (k : Nat) (e : E)
  | junk
  deriving DecidableEq, Repr

structure Cell where
  off : Nat
  wd : Width
  rv : RV
  deriving DecidableEq, Repr

structure St where
  n : Nat
  regs : List (Nat × RV)
  fl : Fl
  sp : Nat
  cells : List Cell
  deriving DecidableEq, Repr

structure Head where
  pc : Nat
  params : List Width
  st : St
  deriving DecidableEq, Repr

structure Callee where
  sig : Sig
  total : Bool
  deriving DecidableEq, Repr

structure Fn where
  code : List Slot
  sig : Sig
  lo : Nat
  size : Nat
  heads : List Head
  callees : List Callee
  data : List (BitVec 64) := []
  blobs : List (List (BitVec 8)) := []
  rmap : List (Nat × Nat × Nat) := []
  deriving DecidableEq, Repr

inductive Stop where
  | unmodeled (pc : Nat) (word : BitVec 32)
  | unsupported (pc : Nat) (i : Instr)
  | unknownValue (pc : Nat) (i : Instr)
  | badFlags (pc : Nat)
  | badFrame (pc : Nat)
  | badReturn (pc : Nat) (reg : Nat)
  | badTarget (pc : Nat) (to : Int)
  | dmem (pc : Nat) (word : BitVec 32)
  | float (pc : Nat) (word : BitVec 32)
  | vector (pc : Nat) (word : BitVec 32)
  | badHead (pc : Nat) (head : Nat)
  | badCall (pc : Nat)
  | badData (pc : Nat)
  | badRo (pc : Nat)
  | outside (pc : Nat)
  | fuel
  deriving DecidableEq, Repr

abbrev Res := Except Stop Prog

def Res.map (f : Prog → Prog) : Res → Res
  | .ok p => .ok (f p)
  | .error e => .error e

def getR : List (Nat × RV) → Nat → RV
  | [], r => .init r
  | (k, v) :: t, r => if k = r then v else getR t r

def putR (rs : List (Nat × RV)) (r : Nat) (v : RV) : List (Nat × RV) :=
  if r = 31 then rs else (r, v) :: rs.filter fun p => p.1 != r && p.1 != r + 128 && p.1 != r + 256

def E.closed : E → Bool
  | .lit _ => true
  | .var _ _ => false
  | .bin _ a b => a.closed && b.closed
  | .shi _ a _ => a.closed
  | .not a => a.closed
  | .low a => a.closed
  | .sx a => a.closed
  | .mulh _ a b => a.closed && b.closed
  | .bit _ a => a.closed

def E.isW : E → Bool
  | .lit n => n < 2 ^ 32
  | .var k _ => k == .w
  | .low _ => true
  | _ => false

def E.mkLow (e : E) : E :=
  if e.isW then e else .low e

def E.trim : E → E
  | .bin .or (.lit 0) b => b
  | .bin .or a (.lit 0) => a
  | .bin .xor a (.lit 0) => a
  | .bin .xor (.lit 0) b => b
  | .bin .add (.lit 0) b => b
  | .bin .add a (.lit 0) => a
  | .bin .sub a (.lit 0) => a
  | e => e

def E.simp (w : Width) (e : E) : E :=
  if e.closed then .lit (e.ev (fun _ => .x 0#64) w).toNat else e.trim

def E.atom (w : Width) : E → Bool
  | .lit n => w == .x || decide (n < 2 ^ 32)
  | .var k _ => w == .x || k == .w
  | _ => false

inductive FlU where
  | keep
  | sub (a b : E)
  | add (a b : E)
  | log
  | set (f : Fl)
  deriving DecidableEq, Repr

structure VI where
  rd : Reg
  w : Width
  r : Rhs
  fl : FlU
  deriving DecidableEq, Repr

def rdE (st : St) (r : Reg) (w : Width) : Option E :=
  if r = 31#5 then some (.lit 0)
  else
    match getR st.regs r.toNat, w with
    | .full e, _ => some e
    | .low e, .w => some e
    | _, _ => none

def lowE (st : St) (r : Reg) (w : Width) (fits : Bool) : Option E :=
  match rdE st r w with
  | some e => some e
  | none => if fits then (rdE st r .w).map .low else none

def shE (w : Width) (o : ShiftKind) (e : E) (k : Nat) : E :=
  if k % w.bits = 0 then e else .shi o e (k % w.bits)

def addSubE : AddSubOp → E → E → E
  | .add, a, b => .bin .add a b
  | .adds, a, b => .bin .add a b
  | .sub, a, b => .bin .sub a b
  | .subs, a, b => .bin .sub a b

def addSubF : AddSubOp → E → E → FlU
  | .add, _, _ => .keep
  | .sub, _, _ => .keep
  | .adds, a, b => .add a b
  | .subs, a, b => .sub a b

def logicE : LogicOp → E → E → E
  | .and_, a, b => .bin .and a b
  | .ands, a, b => .bin .and a b
  | .orr, a, b => .bin .or a b
  | .eor, a, b => .bin .xor a b
  | .bic, a, b => .bin .and a (.not b)
  | .bics, a, b => .bin .and a (.not b)
  | .orn, a, b => .bin .or a (.not b)
  | .eon, a, b => .bin .xor a (.not b)

def extE (st : St) (r : Reg) : ExtendKind → Nat → Option E
  | .uxtw, k => (rdE st r .w).map fun e => if k = 0 then e.mkLow else .shi .lsl e.mkLow k
  | .sxtw, k => (rdE st r .w).map fun e => if k = 0 then .sx e else .shi .lsl (.sx e) k
  | .uxtx, k => (rdE st r .x).map fun e => if k = 0 then e else .shi .lsl e k
  | .sxtx, k => (rdE st r .x).map fun e => if k = 0 then e else .shi .lsl e k
  | _, _ => none

def ubfmE (w : Width) (e : E) (r s : Nat) : E :=
  if s = w.bits - 1 then shE w .lsr e r
  else if r ≤ s then .bin .and (shE w .lsr e r) (.lit (2 ^ (s - r + 1) - 1))
  else if s + 1 = r then .shi .lsl e (w.bits - r)
  else .shi .lsl (.bin .and e (.lit (2 ^ (s + 1) - 1))) (w.bits - r)

def selE : CondSelOp → E → E
  | .csel, b => b
  | .csinc, b => .bin .add b (.lit 1)
  | .csinv, b => .not b
  | .csneg, b => .bin .sub (.lit 0) b

def known (f : Fl) (c : Cond) : Option Cnd :=
  match f with
  | .same a b =>
    match c with
    | .eq => some (.cmp .eq .x a b)
    | .ne => some (.cmp .ne .x a b)
    | _ => none
  | f => if f.known then some (f.cond c) else none

def ccF (w : Width) (isSub : Bool) (a b : E) : Fl :=
  if isSub then .sub w a b else .add w a b

def valI (st : St) : Instr → Option VI
  | .movWide .movz w rd imm hw =>
    some ⟨rd, w, .val (.lit (State.maskWidth w (imm.setWidth 64 <<< (hw.toNat * 16))).toNat), .keep⟩
  | .movWide .movn w rd imm hw =>
    some ⟨rd, w, .val (.lit (State.maskWidth w (~~~(imm.setWidth 64 <<< (hw.toNat * 16)))).toNat), .keep⟩
  | .movWide .movk w rd imm hw =>
    (rdE st rd w).map fun a =>
      ⟨rd, w, .val (.bin .or (.bin .and a (.lit (~~~(0xffff#64 <<< (hw.toNat * 16))).toNat))
        (.lit (imm.setWidth 64 <<< (hw.toNat * 16)).toNat)), .keep⟩
  | .addSubImm op w rd rn imm sh =>
    if rn = 31#5 ∨ (rd = 31#5 ∧ op.setsFlags = false) then none
    else
      (rdE st rn w).map fun a =>
        let b := E.lit (if sh then imm.setWidth 64 <<< 12 else imm.setWidth 64).toNat
        ⟨rd, w, .val (addSubE op a b), addSubF op a b⟩
  | .addSubReg op w rd rn rm sh k =>
    (rdE st rn w).bind fun a => (rdE st rm w).map fun b =>
      let b := shE w sh b k.toNat
      ⟨rd, w, .val (addSubE op a b), addSubF op a b⟩
  | .addSubExt op .x rd rn rm ext k =>
    if rn = 31#5 ∨ (rd = 31#5 ∧ op.setsFlags = false) then none
    else
      (rdE st rn .x).bind fun a => (extE st rm ext k.toNat).map fun b =>
        ⟨rd, .x, .val (addSubE op a b), addSubF op a b⟩
  | .logicImm op w rd rn n immr imms =>
    if rd = 31#5 ∧ op.setsFlags = false then none
    else
      match decodeBitMasks n imms immr true w with
      | none => none
      | some (m, _) =>
        (lowE st rn w ((op == .and_ || op == .ands) && decide ((State.maskWidth w m).toNat < 2 ^ 32))).map fun a =>
          ⟨rd, w, .val (logicE op a (.lit (State.maskWidth w m).toNat)), if op.setsFlags then .log else .keep⟩
  | .logicReg op w rd rn rm sh k =>
    (rdE st rn w).bind fun a => (rdE st rm w).map fun b =>
      ⟨rd, w, .val (logicE op a (shE w sh b k.toNat)), if op.setsFlags then .log else .keep⟩
  | .shiftReg op w rd rn rm =>
    (rdE st rn w).bind fun a => (lowE st rm w true).bind fun b =>
      match op with
      | .lsl => some ⟨rd, w, .val (.bin .shl a b), .keep⟩
      | .lsr => some ⟨rd, w, .val (.bin .shr a b), .keep⟩
      | .asr => some ⟨rd, w, .val (.bin .sar a b), .keep⟩
      | .ror => some ⟨rd, w, .val (.bin .ror a b), .keep⟩
  | .bitOp op w rd rn =>
    if op == .rev64 && w == .w then none
    else (rdE st rn w).map fun a => ⟨rd, w, .val (.bit op a), .keep⟩
  | .madd w rd rn rm ra =>
    (rdE st rn w).bind fun a => (rdE st rm w).bind fun b => (rdE st ra w).map fun c =>
      ⟨rd, w, .val (E.bin .add c (.bin .mul a b)), .keep⟩
  | .msub w rd rn rm ra =>
    (rdE st rn w).bind fun a => (rdE st rm w).bind fun b => (rdE st ra w).map fun c =>
      ⟨rd, w, .val (E.bin .sub c (.bin .mul a b)), .keep⟩
  | .umaddl rd rn rm ra =>
    (rdE st rn .w).bind fun a => (rdE st rm .w).bind fun b => (rdE st ra .x).map fun c =>
      ⟨rd, .x, .val (E.bin .add c (.bin .mul a.mkLow b.mkLow)), .keep⟩
  | .umsubl rd rn rm ra =>
    (rdE st rn .w).bind fun a => (rdE st rm .w).bind fun b => (rdE st ra .x).map fun c =>
      ⟨rd, .x, .val (E.bin .sub c (.bin .mul a.mkLow b.mkLow)), .keep⟩
  | .umulh rd rn rm =>
    (rdE st rn .x).bind fun a => (rdE st rm .x).map fun b => ⟨rd, .x, .val (.mulh false a b), .keep⟩
  | .smulh rd rn rm =>
    (rdE st rn .x).bind fun a => (rdE st rm .x).map fun b => ⟨rd, .x, .val (.mulh true a b), .keep⟩
  | .udiv w rd rn rm =>
    (rdE st rn w).bind fun a => (rdE st rm w).map fun b => ⟨rd, w, .val (.bin .udiv a b), .keep⟩
  | .sdiv w rd rn rm =>
    (rdE st rn w).bind fun a => (rdE st rm w).map fun b => ⟨rd, w, .val (.bin .sdiv a b), .keep⟩
  | .condSel op w rd rn rm c =>
    (rdE st rn w).bind fun a => (rdE st rm w).bind fun b => (known st.fl c).map fun g =>
      ⟨rd, w, .sel g (a.simp w) ((selE op b).simp w), .keep⟩
  | .condCmpReg isSub w rn rm k c =>
    (rdE st rn w).bind fun a => (rdE st rm w).bind fun b => (known st.fl c).map fun g =>
      ⟨31#5, w, .val (.lit 0), .set (.cc g (ccF w isSub a b) k)⟩
  | .condCmpImm isSub w rn imm k c =>
    (rdE st rn w).bind fun a => (known st.fl c).map fun g =>
      ⟨31#5, w, .val (.lit 0), .set (.cc g (ccF w isSub a (.lit imm.toNat)) k)⟩
  | .bitfield op w rd rn n immr imms =>
    if w == .w && (immr.getLsbD 5 || imms.getLsbD 5) then none
    else
      match op, decodeBitMasks n imms immr false w with
      | .ubfm, some (m, t) =>
        (lowE st rn w (decide (imms.toNat < 32))).bind fun a =>
          if ubfmMask w immr.toNat imms.toNat = some (State.maskWidth w (m &&& t)) then
            some ⟨rd, w, .val (ubfmE w a immr.toNat imms.toNat), .keep⟩
          else none
      | _, _ => none
  | .hint .nop => some ⟨31#5, .x, .val (.lit 0), .keep⟩
  | _ => none
where
  ubfmMask (w : Width) (r s : Nat) : Option (BitVec 64) :=
    if r < w.bits ∧ s < w.bits then
      if r ≤ s then some (BitVec.ofNat 64 (2 ^ (s - r + 1) - 1))
      else some (BitVec.ofNat 64 ((2 ^ (s + 1) - 1) * 2 ^ (w.bits - r)))
    else none

def isNarrow : ExtendKind → Bool
  | .uxtb | .uxth | .sxtb | .sxth => true
  | _ => false

def narrowE (w : Width) (e : E) : ExtendKind → E
  | .uxtb => .bin .and e (.lit 0xff)
  | .uxth => .bin .and e (.lit 0xffff)
  | .sxtb => .shi .asr (.shi .lsl e (w.bits - 8)) (w.bits - 8)
  | .sxth => .shi .asr (.shi .lsl e (w.bits - 16)) (w.bits - 16)
  | _ => e

def widen : Width → E → E
  | .w, e => e
  | .x, e => e.mkLow

def shlE (e : E) (k : Nat) : E := if k = 0 then e else .shi .lsl e k

def ptrOf (st : St) (r : Reg) : Option (Nat × Nat × E) :=
  if r = 31#5 then none
  else
    match getR st.regs r.toNat with
    | .frame k => some (k, 0, .lit 0)
    | .ptr k s e => some (k, s, e)
    | _ => none

def ptrE (p : Nat × Nat × E) : E := E.trim (.bin .add (.lit p.1) (shlE p.2.2 p.2.1))

def andLow (a a' b b' : Option E) : Option E :=
  match a, b with
  | some a, none => if a.isW then b'.map fun b => .bin .and a (.low b) else none
  | none, some b => if b.isW then a'.map fun a => .bin .and (.low a) b else none
  | _, _ => none

def formI (st : St) : Instr → Option VI
  | .addSubReg .sub .x rd rn rm .lsl k =>
    match ptrOf st rn, ptrOf st rm with
    | some p, some q => if k = 0#6 then some ⟨rd, .x, .val (.bin .sub (ptrE p) (ptrE q)), .keep⟩ else none
    | _, _ => none
  | .addSubExt op w rd rn rm ext k =>
    if rn = 31#5 ∨ (rd = 31#5 ∧ op.setsFlags = false) ∨ (w = .x ∧ isNarrow ext = false) then none
    else
      (rdE st rn w).bind fun a => (rdE st rm .w).map fun e =>
        let b := shlE (narrowE w (widen w e) ext) k.toNat
        ⟨rd, w, .val (addSubE op a b), addSubF op a b⟩
  | .logicReg op .x rd rn rm sh k =>
    if (op = .and_ ∨ op = .ands) ∧ k = 0#6 then
      (andLow (rdE st rn .x) (rdE st rn .w) (rdE st rm .x) (rdE st rm .w)).map fun e =>
        ⟨rd, .x, .val e, if op.setsFlags then .log else .keep⟩
    else if (op = .and_ ∨ op = .ands) ∧ sh = .lsr ∧ rn ≠ 31#5 then
      match getR st.regs (rn.toNat + 256), rdE st rn .x, rdE st rm .w with
      | .low (.lit b), some a, some c =>
        if b + k.toNat ≤ 32 then some ⟨rd, .x, .val (.bin .and a (.shi .lsr (.low c) k.toNat)), if op.setsFlags then .log else .keep⟩ else none
      | _, _, _ => none
    else none
  | _ => none

def valF (st : St) (i : Instr) : Option VI :=
  match valI st i with
  | some v => some v
  | none => formI st i

def valX (st : St) (i : Instr) : Option VI :=
  match valF st i with
  | some v => some v
  | none => (signI (rdE st) (lowE st) ubfmE i).map fun v => ⟨v.1, v.2.1, .val v.2.2, .keep⟩

def flOf (st : St) (w : Width) (v : E) : FlU → Fl
  | .keep => st.fl
  | .sub a b => .sub w a b
  | .add a b => .add w a b
  | .log => .log w v
  | .set f => f

def FlU.isLog : FlU → Bool
  | .log => true
  | _ => false

def Rhs.simp (w : Width) : Rhs → Rhs
  | .val e => .val (e.simp w)
  | r => r

def Rhs.atom? (w : Width) : Rhs → Option E
  | .val e => if e.atom w then some e else none
  | _ => none

def capOf : Width → Rhs → Option Nat
  | .x, .val (.shi .lsr _ k) => if 32 ≤ k then some (64 - k) else none
  | _, _ => none

def capR (regs : List (Nat × RV)) (r : Nat) (c : Option Nat) : List (Nat × RV) :=
  match c with
  | some b => if r = 31 then regs else (r + 256, .low (.lit b)) :: regs
  | none => regs

def commit (st : St) (v : VI) (k : St → Res) : Res :=
  if v.rd = 31#5 ∧ v.fl.isLog = false then
    k { st with fl := flOf st v.w (.lit 0) v.fl }
  else
    let r := v.r.simp v.w
    match r.atom? v.w with
    | some e => k { st with regs := putR st.regs v.rd.toNat (.full e), fl := flOf st v.w e v.fl }
    | none =>
      (k { st with
        n := st.n + 1
        regs := capR (putR st.regs v.rd.toNat (.full (.var v.w st.n))) v.rd.toNat (capOf v.w r)
        fl := flOf st v.w (.var v.w st.n) v.fl }).map (.bind v.w r)

def frameBase (st : St) (r : Reg) : Option Nat :=
  if r = 31#5 then some st.sp
  else
    match getR st.regs r.toNat with
    | .frame k => some k
    | _ => none

def moveOff (depth k : Nat) (d : BitVec 64) : Option Nat :=
  let t := (BitVec.ofNat 64 k + d).toNat
  if t ≤ depth then some t else none

def setBase (st : St) (r : Reg) (k : Nat) : St :=
  if r = 31#5 then { st with sp := k } else { st with regs := putR st.regs r.toNat (.frame k) }

def frameI (depth : Nat) (st : St) : Instr → Option St
  | .addSubImm op .x rd rn imm sh =>
    let v := if sh then imm.setWidth 64 <<< 12 else imm.setWidth 64
    match op, frameBase st rn with
    | .add, some k => (moveOff depth k v).map (setBase st rd)
    | .sub, some k => (moveOff depth k (0#64 - v)).map (setBase st rd)
    | _, _ => none
  | .logicReg .orr .x rd rn rm .lsl k =>
    if rn = 31#5 ∧ rm ≠ 31#5 ∧ k = 0#6 then some { st with regs := putR st.regs rd.toNat (getR st.regs rm.toNat) }
    else none
  | _ => none

inductive Where where
  | at (o : Nat)
  | dyn (k : Nat) (i : E)
  deriving DecidableEq, Repr

def bytesOf : Width → Nat
  | .w => 4
  | .x => 8

def widthOf : MemWidth → Option Width
  | .w => some .w
  | .x => some .x
  | _ => none

def spOnly (r : Reg) {α : Type} (a : Option α) : Option α :=
  if r = 31#5 then a else none

def addrI (depth : Nat) (st : St) (w : Width) : AddrMode → Option (Where × St)
  | .unsignedOff b imm =>
    (frameBase st b).bind fun k => (moveOff depth k (imm.setWidth 64 <<< (if w == .w then 2 else 3))).map fun o => (.at o, st)
  | .unscaledOff b imm =>
    (frameBase st b).bind fun k => (moveOff depth k (imm.signExtend 64)).map fun o => (.at o, st)
  | .preIdx b imm =>
    spOnly b <| (frameBase st b).bind fun k => (moveOff depth k (imm.signExtend 64)).map fun o => (.at o, setBase st b o)
  | .postIdx b imm =>
    spOnly b <| (frameBase st b).bind fun k => (moveOff depth k (imm.signExtend 64)).map fun o => (.at k, setBase st b o)
  | .regOff b i ext sc =>
    (frameBase st b).bind fun k => (extE st i ext (if sc then (if w == .w then 2 else 3) else 0)).map fun e => (.dyn k e, st)

def pairI (depth : Nat) (st : St) (w : Width) : PairAddrMode → Option (Nat × St)
  | .off b imm =>
    (frameBase st b).bind fun k => (moveOff depth k (imm.signExtend 64 <<< (if w == .w then 2 else 3))).map fun o => (o, st)
  | .preIdx b imm =>
    spOnly b <| (frameBase st b).bind fun k => (moveOff depth k (imm.signExtend 64 <<< (if w == .w then 2 else 3))).map fun o => (o, setBase st b o)
  | .postIdx b imm =>
    spOnly b <| (frameBase st b).bind fun k => (moveOff depth k (imm.signExtend 64 <<< (if w == .w then 2 else 3))).map fun o => (k, setBase st b o)

def apart (a n b m : Nat) : Bool :=
  decide (a + n ≤ b) || decide (b + m ≤ a)

def rvOf (st : St) (r : Reg) (w : Width) : RV :=
  if r = 31#5 then (if w == .w then .low (.lit 0) else .full (.lit 0))
  else
    match getR st.regs r.toNat, w with
    | .full e, .x => .full e
    | .full e, .w => .low e
    | .low e, .w => .low e
    | .low _, .x => .junk
    | .init k, .x => .init k
    | .frame k, .x => .frame k
    | .ptr k s e, .x => .ptr k s e
    | _, _ => .junk

def rvE (w : Width) : RV → Option E
  | .full e => some e
  | .low e => if w == .w then some e else none
  | _ => none

structure Zone where
  lo : Nat
  size : Nat
  depth : Nat

def putCell (z : Zone) (st : St) (w : Width) (at_ : Where) (v : RV) (k : St → Res) (bad : Stop) : Res :=
  match at_ with
  | .at o =>
    if apart o (bytesOf w) z.lo z.size then
      if o + bytesOf w ≤ z.depth then
        k { st with cells := ⟨o, w, v⟩ :: st.cells.filter fun c => apart o (bytesOf w) c.off (bytesOf c.wd) }
      else .error bad
    else
      match rvE w v with
      | some e => if z.lo ≤ o ∧ z.size ≠ 0 then (k st).map (.store w z.size (.lit (o - z.lo)) e) else .error bad
      | none => .error bad
  | .dyn b i =>
    match rvE w v with
    | some e => if z.lo ≤ b ∧ z.size ≠ 0 then (k st).map (.store w z.size (E.trim (.bin .add (.lit (b - z.lo)) i)) e) else .error bad
    | none => .error bad

def findCell (o : Nat) (w : Width) : List Cell → Option RV
  | [] => none
  | c :: t => if c.off = o ∧ c.wd = w then some c.rv else findCell o w t

def partCell (o : Nat) (cs : List Cell) : Option E :=
  match (findCell o .x cs).or (findCell o .w cs) with
  | some (.full e) => some e
  | some (.low e) => some e
  | _ => none

def fromZone (st : St) (w : Width) (rt : Reg) : St :=
  { st with n := st.n + 1, regs := putR st.regs rt.toNat (.full (.var w st.n)) }

def getCell (z : Zone) (st : St) (w : Width) (at_ : Where) (rt : Reg) (k : St → Res) (bad : Stop) : Res :=
  match at_ with
  | .at o =>
    if apart o (bytesOf w) z.lo z.size then
      match findCell o w st.cells with
      | some v =>
        match w, v with
        | .x, v => k { st with regs := putR st.regs rt.toNat v }
        | .w, .low e => commit st ⟨rt, .w, .val e, .keep⟩ k
        | _, _ => .error bad
      | none =>
        match w, partCell o st.cells with
        | .w, some e => commit st ⟨rt, .w, .val e, .keep⟩ k
        | _, _ => .error bad
    else if z.lo ≤ o ∧ z.size ≠ 0 then (k (fromZone st w rt)).map (.load w (.lit (o - z.lo))) else .error bad
  | .dyn b i =>
    if z.lo ≤ b ∧ z.size ≠ 0 then (k (fromZone st w rt)).map (.load w (E.trim (.bin .add (.lit (b - z.lo)) i))) else .error bad

def lowMask : MemWidth → Option Nat
  | .b => some 0xff
  | .h => some 0xffff
  | _ => none

def spotI (depth : Nat) (st : St) (mw : MemWidth) : AddrMode → Option Nat
  | .unsignedOff b imm => (frameBase st b).bind fun k => moveOff depth k (imm.setWidth 64 <<< mw.scale)
  | .unscaledOff b imm => (frameBase st b).bind fun k => moveOff depth k (imm.signExtend 64)
  | _ => none

def partI (z : Zone) (pc : Nat) (st : St) (mw : MemWidth) (rt : Reg) (addr : AddrMode) (k : St → Res) : Res :=
  match lowMask mw, (spotI z.depth st mw addr).bind fun o => partCell o st.cells with
  | some n, some e =>
    if st.sp % 16 = 0 ∧ rt ≠ 31#5 then commit st ⟨rt, .w, .val (.bin .and e (.lit n)), .keep⟩ k else .error (.badFrame pc)
  | _, _ => .error (.unsupported pc (.ldr mw rt addr))

def memI (z : Zone) (pc : Nat) (st : St) (i : Instr) (k : St → Res) : Res :=
  match i with
  | .str mw rt addr =>
    match widthOf mw with
    | none => .error (.unsupported pc i)
    | some w =>
      match addrI z.depth st w addr with
      | none => .error (.unknownValue pc i)
      | some (a, st1) => if st.sp % 16 = 0 then putCell z st1 w a (rvOf st rt w) k (.badFrame pc) else .error (.badFrame pc)
  | .ldr mw rt addr =>
    match widthOf mw with
    | none => partI z pc st mw rt addr k
    | some w =>
      match addrI z.depth st w addr with
      | none => .error (.unknownValue pc i)
      | some (a, st1) => if st.sp % 16 = 0 ∧ rt ≠ 31#5 then getCell z st1 w a rt k (.badFrame pc) else .error (.badFrame pc)
  | .stp w r1 r2 addr =>
    match pairI z.depth st w addr with
    | none => .error (.unknownValue pc i)
    | some (o, st1) =>
      if st.sp % 16 = 0 then
        putCell z st1 w (.at o) (rvOf st r1 w)
          (fun st2 => putCell z st2 w (.at (o + bytesOf w)) (rvOf st r2 w) k (.badFrame pc)) (.badFrame pc)
      else .error (.badFrame pc)
  | .ldp w r1 r2 addr =>
    match pairI z.depth st w addr with
    | none => .error (.unknownValue pc i)
    | some (o, st1) =>
      if st.sp % 16 = 0 ∧ r1 ≠ 31#5 ∧ r2 ≠ 31#5 ∧ r1 ≠ r2 then
        getCell z st1 w (.at o) r1
          (fun st2 => getCell z st2 w (.at (o + bytesOf w)) r2 k (.badFrame pc)) (.badFrame pc)
      else .error (.badFrame pc)
  | _ => .error (.unsupported pc i)

def vkey (r : Reg) : Nat := 64 + r.toNat

def halvesI (q : Bool) (n : Nat) : List Nat :=
  if q then [n % 2 ^ 64, n / 2 ^ 64 % 2 ^ 64] else [n % 2 ^ 64]

def wordsI (st : St) (q : Bool) : List Reg → Option (List Nat)
  | [] => some []
  | r :: rs =>
    match getR st.regs (vkey r) with
    | .full (.lit n) => (wordsI st q rs).map fun ns => halvesI q n ++ ns
    | _ => none

def putCells (z : Zone) (st : St) (o : Nat) (ns : List Nat) (k : St → Res) (bad : Stop) : Res :=
  match ns with
  | [] => k st
  | n :: ns => putCell z st .x (.at o) (.full (.lit n)) (fun st2 => putCells z st2 (o + 8) ns k bad) bad

def markOf (st : St) (r : Reg) : Option Nat :=
  match getR st.regs (vkey r + 256) with
  | .low (.lit k) => some k
  | _ => none

def marked (st : St) (r : Reg) (k : Nat) : St :=
  { st with regs := (vkey r + 256, .low (.lit k)) :: putR st.regs (vkey r) .junk }

def splits (c : BitVec 128) : Bool := lane c 0 != lane c 1 && lane c 2 != lane c 3

def vecI (z : Zone) (pc : Nat) (w : BitVec 32) (st : St) (k : St → Res) : V → Res
  | .imm rd v => k { st with regs := putR st.regs (vkey rd) (.full (.lit v.toNat)) }
  | .fold op rd rn =>
    match getR st.regs (vkey rn) with
    | .full (.lit n) => k { st with regs := putR st.regs (vkey rd) (.full (.lit (op.ev (BitVec.ofNat 128 n)).toNat)) }
    | _ => if op = .not ∧ markOf st rn = some 1 then k (marked st rd 2) else .error (.vector pc w)
  | .dup4 rd _ => k (marked st rd 0)
  | .pair .eq4 rd rn rm =>
    match getR st.regs (vkey rm) with
    | .full (.lit c) => if markOf st rn = some 0 ∧ splits (BitVec.ofNat 128 c) = true then k (marked st rd 1) else .error (.vector pc w)
    | _ => .error (.vector pc w)
  | .pair .maxp4 rd rn rm =>
    if rn = rm ∧ markOf st rn = some 2 then k { st with regs := putR st.regs (vkey rd) (.full (.lit (BitVec.allOnes 128).toNat)) }
    else .error (.vector pc w)
  | .fix _ _ _ => .error (.vector pc w)
  | .mask _ _ _ _ => .error (.vector pc w)
  | .ldq _ _ _ => .error (.vector pc w)
  | .st rs q rn off =>
    match wordsI st q rs, (frameBase st rn).bind fun b => moveOff z.depth b off with
    | some ns, some o => if st.sp % 16 = 0 then putCells z st o ns k (.badFrame pc) else .error (.badFrame pc)
    | _, _ => .error (.vector pc w)

def targetI (len pc : Nat) (d : BitVec 64) : Option Nat :=
  let a := BitVec.ofNat 64 (4 * pc) + d
  let t := a.toNat / 4
  if a = BitVec.ofNat 64 (4 * t) ∧ t < len then some t else none

def ptrGap (k k' : Nat) : Nat := (BitVec.ofNat 64 k' - BitVec.ofNat 64 k).toNat

def ptrArg (k s k' s' : Nat) (e : E) : E :=
  E.trim (.bin .add (shlE e (s' - s)) (.lit (ptrGap k k' / 2 ^ s)))

def okPtr (as : List (Width × E)) (k s j k' s' : Nat) (e : E) : Bool :=
  decide (s ≤ s') && decide (ptrGap k k' % 2 ^ s = 0) && decide (as[j]? = some (.x, ptrArg k s k' s' e))

def okRV (as : List (Width × E)) : RV → RV → Bool
  | .junk, _ => true
  | .init r, .init r' => r == r'
  | .frame k, .frame k' => k == k'
  | .page i, .page i' => i == i'
  | .ptr k s (.var .x j), .frame k' => okPtr as k s j k' s (.lit 0)
  | .ptr k s (.var .x j), .ptr k' s' e => okPtr as k s j k' s' e
  | .full (.lit n), .full (.lit n') => n == n'
  | .full (.var .x j), .full e => decide (as[j]? = some (.x, e))
  | .full (.var .w j), .full e => e.isW && decide (as[j]? = some (.w, e))
  | .low (.var .w j), .low e => decide (as[j]? = some (.w, e))
  | .low (.var .w j), .full e => decide (as[j]? = some (.w, e))
  | _, _ => false

def isParam (j : Nat) : RV → Bool
  | .full (.var _ i) => i == j
  | .low (.var _ i) => i == j
  | .ptr _ _ (.var _ i) => i == j
  | .ro _ (.var _ i) => i == j
  | _ => false

def valOf : RV → Option E
  | .full e => some e
  | .low e => some e
  | _ => none

def valIn : RV → RV → Option E
  | .ptr k s _, .frame k' => some (ptrArg k s k' s (.lit 0))
  | .ptr k s _, .ptr k' s' e => some (ptrArg k s k' s' e)
  | .ro _ _, .ro _ e => some e
  | _, v => valOf v

def argFor (t cur : St) (j : Nat) : Option E :=
  match t.regs.find? (fun p => isParam j p.2) with
  | some p => valIn p.2 (getR cur.regs p.1)
  | none =>
    match t.cells.find? (fun c => isParam j c.rv) with
    | some c => (findCell c.off c.wd cur.cells).bind (valIn c.rv)
    | none => none

def argsFor (t cur : St) : List Width → Nat → Option (List (Width × E))
  | [], _ => some []
  | w :: ws, j => (argFor t cur j).bind fun e => (argsFor t cur ws (j + 1)).map fun es => (w, e) :: es

def okV (as : List (Width × E)) : RV → RV → Bool
  | .junk, _ => true
  | .init r, .init r' => r == r'
  | .full (.lit n), .full (.lit n') => n == n'
  | .low (.var .x j), .low e => decide (as[j]? = some (.x, e))
  | .low (.var .x j), .full (.lit n) => decide (n < 2 ^ 64) && decide (as[j]? = some (.x, .lit n))
  | _, _ => false

def okVec (as : List (Width × E)) (t cur : List (Nat × RV)) : Bool :=
  t.all (fun p => Nat.blt p.1 64 || okV as (getR t p.1) (getR cur p.1)) &&
  cur.all fun p => Nat.blt p.1 64 || Nat.ble 256 p.1 || okV as (getR t p.1) (getR cur p.1)

def scratchD : List (Nat × RV) := (List.range 8 ++ (List.range 16).map (16 + ·)).map fun r => (64 + r, .junk)

def okHead (t cur : St) (as : List (Width × E)) : Bool :=
  t.sp == cur.sp && okVec as t.regs cur.regs &&
  (List.range 31).all (fun r => okRV as (getR t.regs r) (getR cur.regs r)) &&
  t.cells.all fun c =>
    match findCell c.off c.wd cur.cells with
    | some v => okRV as c.rv v
    | none => false

def jumpTo (heads : List Head) (h pc : Nat) (st : St) : Res :=
  match heads[h]? with
  | none => .error (.badHead pc h)
  | some t =>
    match argsFor t.st st t.params 0 with
    | none => .error (.badHead pc h)
    | some as => if okHead t.st st as then .ok (.jump h as) else .error (.badHead pc h)

def okRVRo (as : List (Width × E)) : RV → RV → Bool
  | .roPage k b off, .roPage k' b' off' => k == k' && b == b' && off == off'
  | .ro b (.lit n), .ro b' (.lit n') => b == b' && n == n'
  | .ro b (.var .x j), .ro b' e => b == b' && decide (as[j]? = some (.x, e))
  | t, c => okRV as t c

def okHeadRo (t cur : St) (as : List (Width × E)) : Bool :=
  t.sp == cur.sp && okVec as t.regs cur.regs &&
  (List.range 31).all (fun r => okRVRo as (getR t.regs r) (getR cur.regs r)) &&
  t.cells.all fun c =>
    match findCell c.off c.wd cur.cells with
    | some v => okRVRo as c.rv v
    | none => false

def jumpToRo (heads : List Head) (h pc : Nat) (st : St) : Res :=
  match heads[h]? with
  | none => .error (.badHead pc h)
  | some t =>
    match argsFor t.st st t.params 0 with
    | none => .error (.badHead pc h)
    | some as => if okHeadRo t.st st as then .ok (.jump h as) else .error (.badHead pc h)

def findHead : List Head → Nat → Nat → Option Nat
  | [], _, _ => none
  | h :: t, i, pc => if h.pc = pc ∧ i ≠ 0 then some i else findHead t (i + 1) pc

def rdD (st : St) (r : Reg) : Option E :=
  match getR st.regs (vkey r) with
  | .low e => some e
  | .full (.lit n) => if n < 2 ^ 64 then some (.lit n) else some (.lit (n % 2 ^ 64))
  | _ => none

def rdK (st : St) (k : Nat) (w : Width) : Option E :=
  if k < 30 then rdE st (BitVec.ofNat 5 k) w
  else if 64 ≤ k ∧ k < 96 ∧ w = .x then rdD st (BitVec.ofNat 5 (k - 64))
  else none

def retI (u : Fn) (pc : Nat) (st : St) (rn : Reg) : Res :=
  if rn ≠ 30#5 then .error (.badReturn pc rn.toNat)
  else if getR st.regs 30 ≠ .init 30 then .error (.badReturn pc 30)
  else if st.sp ≠ u.sig.depth then .error (.badFrame pc)
  else
    match u.sig.keep.find? (fun r => getR st.regs r != .init r && getR st.regs (r + 128) != .init r) with
    | some r => .error (.badReturn pc r)
    | none =>
      match if u.sig.fret then rdK st 64 u.sig.ret else rdE st 0#5 u.sig.ret with
      | some e => .ok (.ret e)
      | none => .error (.badReturn pc 0)

def lowOf : RV → RV
  | .low e => .low e
  | .init k => .init k
  | .full (.lit n) => .low (.lit (n % 2 ^ 64))
  | _ => .junk

def heldIn (keep : List Nat) (regs : List (Nat × RV)) : List (Nat × RV) :=
  regs.filter fun p => Nat.ble 128 p.1 && Nat.blt p.1 256 && p.1 != 158 && keep.contains (p.1 - 128)

def havoc (keep : List Nat) (regs : List (Nat × RV)) : List (Nat × RV) :=
  ((List.range 31 ++ (List.range 32).map (64 + ·)).map fun r =>
    (r, if r < 64 then (if r != 30 && keep.contains r then getR regs r else .junk)
      else if keep.contains r then lowOf (getR regs r) else .junk)) ++ heldIn keep regs

def callArgs (st : St) (locs : List Nat) : List Width → Nat → Option (List (Width × E))
  | [], _ => some []
  | w :: ws, i => (rdK st (locs.getD i i) w).bind fun e => (callArgs st locs ws (i + 1)).map fun es => (w, e) :: es

def resRV (n : Nat) : Width → RV
  | .w => .low (.var .w n)
  | .x => .full (.var .x n)

def fresRV (n : Nat) : Width → RV
  | .w => .junk
  | .x => .low (.var .x n)

def afterCall (st : St) (g : Sig) : St :=
  { n := st.n + 1
    regs := if g.fret then putR (havoc g.keep st.regs) 64 (fresRV st.n g.ret) else putR (havoc g.keep st.regs) 0 (resRV st.n g.ret)
    fl := .junk
    sp := st.sp
    cells := st.cells.filter fun c => decide (st.sp ≤ c.off) }

def callI (u : Fn) (pc : Nat) (st : St) (g : Nat) (k : St → Res) : Res :=
  match u.callees[g]? with
  | none => .error (.badCall pc)
  | some c =>
    if st.sp % 16 = 0 ∧ c.sig.depth ≤ st.sp ∧ (u.size = 0 ∨ st.sp ≤ u.lo) ∧
        (u.sig.exact = true → c.sig.exact = true) then
      match callArgs st c.sig.locs c.sig.args 0 with
      | none => .error (.badCall pc)
      | some as =>
        (k (afterCall st c.sig)).map
          (if c.total then .callT c.sig.ret g as else .callP c.sig.ret g as)
    else .error (.badCall pc)

def Fn.zone (u : Fn) : Zone := ⟨u.lo, u.size, u.sig.depth⟩

def branch (c : Cnd) (a b : Res) : Res :=
  match a, b with
  | .ok a, .ok b => .ok (.ite c a b)
  | .error e, _ => .error e
  | _, .error e => .error e

def ptrSp (st : St) (r : Reg) : Option (Nat × Nat × E) :=
  if r = 31#5 then some (st.sp, 0, .lit 0) else ptrOf st r

def mkPtr (k s : Nat) (e : E) : RV := if e = .lit 0 then .frame k else .ptr k s e

def ptrAdd (p : Nat × Nat × E) (d : BitVec 64) : Nat := (BitVec.ofNat 64 p.1 + d).toNat

def ptrIdx (p : Nat × Nat × E) (i : E) (s : Nat) : Option RV :=
  match i with
  | .lit n => some (mkPtr (ptrAdd p (BitVec.ofNat 64 n <<< s)) p.2.1 p.2.2)
  | i => if p.2.2 = .lit 0 then some (.ptr p.1 s i) else none

def ptrBack (p : Nat × Nat × E) (i : E) (s : Nat) : Option RV :=
  match i with
  | .lit n => some (mkPtr (ptrAdd p (0#64 - BitVec.ofNat 64 n <<< s)) p.2.1 p.2.2)
  | i => if p.2.2 = .lit 0 then some (.ptr p.1 s (.bin .sub (.lit 0) i)) else none

def ptrWhere (k s : Nat) (e : E) : Where := if e = .lit 0 then .at k else .dyn k (shlE e s)

def ptrI (st : St) : Instr → Option St
  | .addSubImm op .x rd rn imm sh =>
    let v := if sh then imm.setWidth 64 <<< 12 else imm.setWidth 64
    if rd = 31#5 then none
    else
      match op, ptrOf st rn with
      | .add, some p => some { st with regs := putR st.regs rd.toNat (mkPtr (ptrAdd p v) p.2.1 p.2.2) }
      | .sub, some p => some { st with regs := putR st.regs rd.toNat (mkPtr (ptrAdd p (0#64 - v)) p.2.1 p.2.2) }
      | _, _ => none
  | .addSubReg .add .x rd rn rm .lsl k =>
    if rd = 31#5 then none
    else
      match ptrOf st rn, rdE st rm .x with
      | some p, some i => (ptrIdx p i (k.toNat % 64)).map fun v => { st with regs := putR st.regs rd.toNat v }
      | _, _ =>
        match ptrOf st rm, rdE st rn .x with
        | some p, some i => if k = 0#6 then (ptrIdx p i 0).map fun v => { st with regs := putR st.regs rd.toNat v } else none
        | _, _ => none
  | .addSubReg .sub .x rd rn rm .lsl k =>
    if rd = 31#5 then none
    else
      match ptrOf st rn, rdE st rm .x with
      | some p, some i => (ptrBack p i (k.toNat % 64)).map fun v => { st with regs := putR st.regs rd.toNat v }
      | _, _ => none
  | .addSubReg .subs .x rd rn rm .lsl k =>
    match ptrOf st rn, ptrOf st rm with
    | some p, some q => if rd = 31#5 ∧ k = 0#6 then some { st with fl := .same (ptrE p) (ptrE q) } else none
    | _, _ => none
  | .addSubExt .add .x rd rn rm ext k =>
    if rd = 31#5 then none
    else
      match ptrSp st rn, extE st rm ext k.toNat with
      | some p, some i => (ptrIdx p i 0).map fun v => { st with regs := putR st.regs rd.toNat v }
      | _, _ => none
  | _ => none

def ptrAddr (st : St) (w : Width) (rt : Reg) : AddrMode → Option (Where × St)
  | .unsignedOff b imm =>
    (ptrOf st b).map fun p => (ptrWhere (ptrAdd p (imm.setWidth 64 <<< (if w == .w then 2 else 3))) p.2.1 p.2.2, st)
  | .unscaledOff b imm => (ptrOf st b).map fun p => (ptrWhere (ptrAdd p (imm.signExtend 64)) p.2.1 p.2.2, st)
  | .preIdx b imm =>
    if rt = b then none
    else
      (ptrOf st b).map fun p =>
        let k := ptrAdd p (imm.signExtend 64)
        (ptrWhere k p.2.1 p.2.2, { st with regs := putR st.regs b.toNat (mkPtr k p.2.1 p.2.2) })
  | .postIdx b imm =>
    if rt = b then none
    else
      (ptrOf st b).map fun p =>
        (ptrWhere p.1 p.2.1 p.2.2, { st with regs := putR st.regs b.toNat (mkPtr (ptrAdd p (imm.signExtend 64)) p.2.1 p.2.2) })
  | .regOff b i ext sc =>
    (ptrOf st b).bind fun p =>
      if p.2.2 = .lit 0 then none
      else (extE st i ext (if sc then (if w == .w then 2 else 3) else 0)).map fun e =>
        (.dyn p.1 (E.trim (.bin .add (shlE p.2.2 p.2.1) e)), st)

def ptrMem (z : Zone) (pc : Nat) (st : St) (i : Instr) (k : St → Res) : Option Res :=
  match i with
  | .str mw rt addr =>
    (widthOf mw).bind fun w => (ptrAddr st w rt addr).map fun (a, st1) => putCell z st1 w a (rvOf st rt w) k (.badFrame pc)
  | .ldr mw rt addr =>
    if rt = 31#5 then none
    else (widthOf mw).bind fun w => (ptrAddr st w rt addr).map fun (a, st1) => getCell z st1 w a rt k (.badFrame pc)
  | _ => none

def ptrRes (z : Zone) (pc : Nat) (st : St) (i : Instr) (k : St → Res) : Option Res :=
  match ptrI st i with
  | some st' => some (k st')
  | none => ptrMem z pc st i k

def jumpOut (pc : Nat) (d : BitVec 64) : Stop :=
  .badTarget pc (BitVec.ofNat 64 (4 * pc) + d).toInt

def roCalls (blobs : List (List (BitVec 8))) (base : Calls := noCalls) : Calls where
  t := base.t
  p := fun w g as =>
    if roBase ≤ g ∧ g < 2 ^ 40 then
      match blobs[(g - roBase) / 16]?, roDecodeKind ((g - roBase) % 16), as with
      | some bs, some (mw, signed, wd), [.x off] =>
        if wd = w then readBlob bs mw signed w off.toNat else none
      | _, _, _ => none
    else base.p w g as

def roOf (st : St) (r : Reg) : Option (Nat × E) :=
  if r = 31#5 then none
  else
    match getR st.regs r.toNat with
    | .ro b e => some (b, e)
    | _ => none

def roAddE (e : E) (op : AddSubOp) (d : E) : Option E :=
  match op with
  | .add => some ((E.bin .add e d).simp .x)
  | .sub => some ((E.bin .sub e d).simp .x)
  | _ => none

def roArith (st : St) : Instr → Option St
  | .addSubImm op .x rd rn imm sh =>
    if rd = 31#5 then none
    else
      (roOf st rn).bind fun (b, e) =>
        let d := E.lit (if sh then imm.setWidth 64 <<< 12 else imm.setWidth 64).toNat
        (roAddE e op d).map fun e' => { st with regs := putR st.regs rd.toNat (.ro b e') }
  | .addSubReg op .x rd rn rm sh k =>
    if rd = 31#5 then none
    else
      match roOf st rn, rdE st rm .x with
      | some (b, e), some i =>
        (roAddE e op (shE .x sh i k.toNat)).map fun e' => { st with regs := putR st.regs rd.toNat (.ro b e') }
      | _, _ =>
        match op, roOf st rm, rdE st rn .x with
        | .add, some (b, e), some i =>
          if sh = .lsl ∧ k = 0#6 then
            some { st with regs := putR st.regs rd.toNat (.ro b ((E.bin .add e i).simp .x)) }
          else none
        | _, _, _ => none
  | .addSubExt op .x rd rn rm ext k =>
    if rd = 31#5 then none
    else
      (roOf st rn).bind fun (b, e) =>
        (extE st rm ext k.toNat).bind fun i =>
          (roAddE e op i).map fun e' => { st with regs := putR st.regs rd.toNat (.ro b e') }
  | _ => none

def roEmit (u : Fn) (pc : Nat) (b : Nat) (mw : MemWidth) (signed : Bool) (w : Width)
    (offE : E) (st1 : St) (putLit : St → Nat → St) (putDyn : St → St) (go : St → Res) : Res :=
  if roDecodeKind (roKind mw signed w) != some (mw, signed, w) then .error (.badRo pc) else
  match u.blobs[b]? with
  | none => .error (.badRo pc)
  | some bs =>
    match offE with
    | .lit c =>
      match readBlob bs mw signed w (BitVec.ofNat 64 c).toNat with
      | some v => go (putLit st1 v.toNat)
      | none => .error (.badRo pc)
    | _ =>
      if u.sig.exact = true then .error (.badRo pc)
      else (go (putDyn { st1 with n := st1.n + 1 })).map (.callP w (roId b mw signed w) [(.x, offE)])

def roAddr (st : St) (mw : MemWidth) (rt : Reg) : AddrMode → Option (Nat × E × St)
  | .unsignedOff b imm =>
    (roOf st b).map fun (bi, e) =>
      let d := E.lit (imm.setWidth 64 <<< mw.scale).toNat
      (bi, (E.bin .add e d).simp .x, st)
  | .unscaledOff b imm =>
    (roOf st b).map fun (bi, e) =>
      (bi, (E.bin .add e (.lit (imm.signExtend 64).toNat)).simp .x, st)
  | .preIdx b imm =>
    if rt = b then none
    else
      (roOf st b).map fun (bi, e) =>
        let e' := (E.bin .add e (.lit (imm.signExtend 64).toNat)).simp .x
        (bi, e', { st with regs := putR st.regs b.toNat (.ro bi e') })
  | .postIdx b imm =>
    if rt = b then none
    else
      (roOf st b).map fun (bi, e) =>
        let e' := (E.bin .add e (.lit (imm.signExtend 64).toNat)).simp .x
        (bi, e, { st with regs := putR st.regs b.toNat (.ro bi e') })
  | .regOff b i ext sc =>
    (roOf st b).bind fun (bi, e) =>
      (extE st i ext (if sc then mw.scale else 0)).map fun idx =>
        (bi, (E.bin .add e idx).simp .x, st)

def roPairAddr (st : St) (w : Width) (r1 r2 : Reg) : PairAddrMode → Option (Nat × E × St)
  | .off b imm =>
    (roOf st b).map fun (bi, e) =>
      let sh := if w == .w then 2 else 3
      (bi, (E.bin .add e (.lit (imm.signExtend 64 <<< sh).toNat)).simp .x, st)
  | .preIdx b imm =>
    if r1 = b ∨ r2 = b then none
    else
      (roOf st b).map fun (bi, e) =>
        let sh := if w == .w then 2 else 3
        let e' := (E.bin .add e (.lit (imm.signExtend 64 <<< sh).toNat)).simp .x
        (bi, e', { st with regs := putR st.regs b.toNat (.ro bi e') })
  | .postIdx b imm =>
    if r1 = b ∨ r2 = b then none
    else
      (roOf st b).map fun (bi, e) =>
        let sh := if w == .w then 2 else 3
        let e' := (E.bin .add e (.lit (imm.signExtend 64 <<< sh).toNat)).simp .x
        (bi, e, { st with regs := putR st.regs b.toNat (.ro bi e') })

def roMem (u : Fn) (pc : Nat) (st : St) (i : Instr) (go : St → Res) : Option Res :=
  if u.blobs.isEmpty then none else
  match i with
  | .ldr mw rt addr =>
    if rt = 31#5 then none
    else
      (roAddr st mw rt addr).map fun (b, e, st1) =>
        roEmit u pc b mw false mw.toWidth e st1
          (fun s n => { s with regs := putR s.regs rt.toNat (.full (.lit n)) })
          (fun s => { s with regs := putR s.regs rt.toNat (resRV st1.n mw.toWidth) }) go
  | .ldrs mw wd rt addr =>
    if rt = 31#5 then none
    else
      (roAddr st mw rt addr).map fun (b, e, st1) =>
        roEmit u pc b mw true wd e st1
          (fun s n => { s with regs := putR s.regs rt.toNat (.full (.lit n)) })
          (fun s => { s with regs := putR s.regs rt.toNat (resRV st1.n wd) }) go
  | .ldp w r1 r2 addr =>
    if r1 = 31#5 ∨ r2 = 31#5 ∨ r1 = r2 then none
    else
      (roPairAddr st w r1 r2 addr).map fun (b, e, st1) =>
        let mw := if w == .w then MemWidth.w else MemWidth.x
        roEmit u pc b mw false w e st1
          (fun s n => { s with regs := putR s.regs r1.toNat (.full (.lit n)) })
          (fun s => { s with regs := putR s.regs r1.toNat (resRV st1.n w) })
          fun st2 =>
            let e2 := (E.bin .add e (.lit (bytesOf w))).simp .x
            roEmit u pc b mw false w e2 st2
              (fun s n => { s with regs := putR s.regs r2.toNat (.full (.lit n)) })
              (fun s => { s with regs := putR s.regs r2.toNat (resRV st2.n w) }) go
  | _ => none

def roDM (u : Fn) (pc : Nat) (st : St) (d : DM) (go : St → Res) : Option Res :=
  if u.blobs.isEmpty then none else
  match d with
  | .ldr r addr =>
    (roAddr st .x 31#5 addr).map fun (b, e, st1) =>
      roEmit u pc b .x false .x e st1
        (fun s n => { s with regs := putR s.regs (vkey r) (.full (.lit n)) })
        (fun s => { s with regs := putR s.regs (vkey r) (.low (.var .x st1.n)) }) go
  | .ldp r1 r2 addr =>
    if r1 = r2 then none
    else
      (roPairAddr st .x 31#5 31#5 addr).map fun (b, e, st1) =>
        roEmit u pc b .x false .x e st1
          (fun s n => { s with regs := putR s.regs (vkey r1) (.full (.lit n)) })
          (fun s => { s with regs := putR s.regs (vkey r1) (.low (.var .x st1.n)) })
          fun st2 =>
            let e2 := (E.bin .add e (.lit 8)).simp .x
            roEmit u pc b .x false .x e2 st2
              (fun s n => { s with regs := putR s.regs (vkey r2) (.full (.lit n)) })
              (fun s => { s with regs := putR s.regs (vkey r2) (.low (.var .x st2.n)) }) go
  | _ => none

def roRes (u : Fn) (pc : Nat) (st : St) (i : Instr) (go : St → Res) : Option Res :=
  if u.blobs.isEmpty && u.rmap.isEmpty then none else
  match roArith st i with
  | some st' => some (go st')
  | none => roMem u pc st i go

def instrI (u : Fn) (pc : Nat) (st : St) (i : Instr) (k : Nat → St → Res) : Res :=
  let go (c : Option Cnd) (d : BitVec 64) : Res :=
    match c, targetI u.code.length pc d with
    | some c, some t => branch c (k t st) (k (pc + 1) st)
    | none, _ => .error (.unknownValue pc i)
    | _, none => .error (jumpOut pc d)
  match i with
  | .ret rn => retI u pc st rn
  | .b imm =>
    match targetI u.code.length pc (imm.signExtend 64 <<< 2) with
    | some t => k t st
    | none => .error (jumpOut pc (imm.signExtend 64 <<< 2))
  | .bCond c imm => go (known st.fl c) (imm.signExtend 64 <<< 2)
  | .cbz w rt imm => go ((rdE st rt w).map fun a => .cmp .eq w a (.lit 0)) (imm.signExtend 64 <<< 2)
  | .cbnz w rt imm => go ((rdE st rt w).map fun a => .cmp .ne w a (.lit 0)) (imm.signExtend 64 <<< 2)
  | .tbz rt b imm =>
    let w := if b.toNat < 32 then Width.w else Width.x
    go ((rdE st rt w).map fun a => .not (.bit w a b.toNat)) (imm.signExtend 64 <<< 2)
  | .tbnz rt b imm =>
    let w := if b.toNat < 32 then Width.w else Width.x
    go ((rdE st rt w).map fun a => .bit w a b.toNat) (imm.signExtend 64 <<< 2)
  | .pac (.bti _) | .pac .paciasp | .pac .autiasp => k (pc + 1) st
  | i =>
    match valX st i with
    | some v => commit st v (k (pc + 1))
    | none =>
      match frameI u.sig.depth st i with
      | some st' => k (pc + 1) st'
      | none =>
        match ptrRes u.zone pc st i (k (pc + 1)) with
        | some r => r
        | none => memI u.zone pc st i (k (pc + 1))

def instrIRo (u : Fn) (pc : Nat) (st : St) (i : Instr) (k : Nat → St → Res) : Res :=
  match roRes u pc st i (k (pc + 1)) with
  | some r => r
  | none => instrI u pc st i k

def dRV : E → RV
  | .lit n => if n < 2 ^ 64 then .full (.lit n) else .low (.lit n)
  | e => .low e

def dRead (st : St) (r : Reg) : RV :=
  match getR st.regs (vkey r) with
  | .low e => if e.atom .x then .full e else .junk
  | .full (.lit n) => .full (.lit (n % 2 ^ 64))
  | .init k => if 64 ≤ k then .init k else .junk
  | _ => .junk

def toD : RV → RV
  | .full e => dRV e
  | .init k => if 64 ≤ k then .init k else .junk
  | _ => .junk

def fromZoneD (st : St) (r : Reg) : St :=
  { st with n := st.n + 1, regs := putR st.regs (vkey r) (.low (.var .x st.n)) }

def getCellD (z : Zone) (st : St) (at_ : Where) (r : Reg) (k : St → Res) (bad : Stop) : Res :=
  match at_ with
  | .at o =>
    if apart o 8 z.lo z.size then
      match findCell o .x st.cells with
      | some v => k { st with regs := putR st.regs (vkey r) (toD v) }
      | none => .error bad
    else if z.lo ≤ o ∧ z.size ≠ 0 then (k (fromZoneD st r)).map (.load .x (.lit (o - z.lo))) else .error bad
  | .dyn b i =>
    if z.lo ≤ b ∧ z.size ≠ 0 then (k (fromZoneD st r)).map (.load .x (E.trim (.bin .add (.lit (b - z.lo)) i))) else .error bad

def dmI (z : Zone) (pc : Nat) (w : BitVec 32) (st : St) (k : St → Res) : DM → Res
  | .str r addr =>
    match addrI z.depth st .x addr with
    | none => .error (.dmem pc w)
    | some (a, st1) => if st.sp % 16 = 0 then putCell z st1 .x a (dRead st r) k (.badFrame pc) else .error (.badFrame pc)
  | .ldr r addr =>
    match addrI z.depth st .x addr with
    | none => .error (.dmem pc w)
    | some (a, st1) => if st.sp % 16 = 0 then getCellD z st1 a r k (.badFrame pc) else .error (.badFrame pc)
  | .stp r1 r2 addr =>
    match pairI z.depth st .x addr with
    | none => .error (.dmem pc w)
    | some (o, st1) =>
      if st.sp % 16 = 0 then
        putCell z st1 .x (.at o) (dRead st r1)
          (fun st2 => putCell z st2 .x (.at (o + 8)) (dRead st r2) k (.badFrame pc)) (.badFrame pc)
      else .error (.badFrame pc)
  | .ldp r1 r2 addr =>
    match pairI z.depth st .x addr with
    | none => .error (.dmem pc w)
    | some (o, st1) =>
      if st.sp % 16 = 0 ∧ r1 ≠ r2 then
        getCellD z st1 (.at o) r1 (fun st2 => getCellD z st2 (.at (o + 8)) r2 k (.badFrame pc)) (.badFrame pc)
      else .error (.badFrame pc)

def putF (st : St) (e : E) : FDst → St
  | .d r => { st with regs := putR st.regs (vkey r) (dRV e) }
  | .g r => { st with regs := putR st.regs r.toNat (.full e) }
  | .fl => { st with fl := cmpFl e }
  | .cc c k => { st with fl := .cc c (cmpFl e) k }

def floatI (pc : Nat) (w : BitVec 32) (st : St) (k : St → Res) : Res :=
  match decodeFp w with
  | none => .error (.unmodeled pc w)
  | some i =>
    match floatV (rdE st) (rdD st) (known st.fl) i with
    | none => .error (.float pc w)
    | some (.atom e, t) => if e.atom .x then k (putF st e t) else .error (.float pc w)
    | some (.rhs r, t) => (k (putF { st with n := st.n + 1 } (.var .x st.n) t)).map (.bind .x r)
    | some (.call v g as, t) => (k (putF { st with n := st.n + 1 } (.var v st.n) t)).map (.callT v g as)

def fixI (pc : Nat) (w : BitVec 32) (st : St) (go : St → Res) (rd rn : Reg) (k : Nat) : Res :=
  match rdE st rn .w with
  | some e =>
    if k ≤ 64 then
      (go { st with n := st.n + 2, regs := putR st.regs (vkey rd) (.low (.var .x (st.n + 1))) }).map fun p =>
        .callT .x (fbase + 7) [(.w, e)] (.callT .x (fbase + 2) [(.x, .var .x st.n), (.x, .lit (scaleLit k))] p)
    else .error (.float pc w)
  | none => .error (.float pc w)

def maskI (pc : Nat) (w : BitVec 32) (st : St) (go : St → Res) (gt : Bool) (rd rn rm : Reg) : Res :=
  match rdD st rn, rdD st rm, known (cmpFl (.var .w st.n)) (if gt then .gt else .ge) with
  | some a, some b, some c =>
    (go { st with n := st.n + 2, regs := putR st.regs (vkey rd) (.low (.var .x (st.n + 1))) }).map fun p =>
      .callT .w (fbase + 2) [(.x, a), (.x, b)] (.bind .x (.sel c (.lit 0xffffffffffffffff) (.lit 0)) p)
  | _, _, _ => .error (.float pc w)

def pageKey (u : Fn) (i : Nat) : Option Nat :=
  match u.code[i]? with
  | some (.page _ k) => some k
  | _ => none

def dataI (u : Fn) (pc : Nat) (st : St) (rt rn : Reg) (k : Nat) (go : St → Res) : Res :=
  match getR st.regs rn.toNat, u.data[k]? with
  | .page i, some v =>
    if pageKey u i = some k ∧ rn ≠ 31#5 then go { st with regs := putR st.regs (vkey rt) (.full (.lit v.toNat)) }
    else .error (.badData pc)
  | _, _ => .error (.badData pc)

def dataQ (u : Fn) (pc : Nat) (st : St) (rt rn : Reg) (k : Nat) (go : St → Res) : Res :=
  match getR st.regs rn.toNat, u.data[k]?, u.data[k + 1]? with
  | .page i, some lo, some hi =>
    if pageKey u i = some k ∧ rn ≠ 31#5 then go { st with regs := putR st.regs (vkey rt) (.full (.lit (hi ++ lo).toNat)) }
    else .error (.badData pc)
  | _, _, _ => .error (.badData pc)

def addLoI (u : Fn) (pc : Nat) (st : St) (rd rn : Reg) (k : Nat) (go : St → Res) : Res :=
  match lookupRMap u.rmap k, getR st.regs rn.toNat with
  | some (b', off'), .roPage k' b off =>
    if k' = k ∧ b' = b ∧ off' = off ∧ rn ≠ 31#5 ∧ rd ≠ 31#5 then
      go { st with regs := putR st.regs rd.toNat (.ro b (.lit off)) }
    else .error (.badRo pc)
  | _, _ => .error (.badRo pc)

def adrAtI (u : Fn) (pc : Nat) (st : St) (rd : Reg) (k : Nat) (go : St → Res) : Res :=
  match lookupRMap u.rmap k with
  | some (b, off) =>
    if rd ≠ 31#5 then
      go { st with regs := putR st.regs rd.toNat (.ro b (.lit off)) }
    else .error (.badRo pc)
  | none => .error (.badRo pc)

def roLoadAt (u : Fn) (pc : Nat) (st : St) (op : LoMem) (rt : Reg) (b off : Nat) (go : St → Res) : Res :=
  match u.blobs[b]? with
  | none => .error (.badRo pc)
  | some bs =>
    match op with
    | .ldr mw false wd =>
      if wd = mw.toWidth ∧ rt ≠ 31#5 then
        match readBlob bs mw false wd off with
        | some v => go { st with regs := putR st.regs rt.toNat (.full (.lit v.toNat)) }
        | none => .error (.badRo pc)
      else .error (.badRo pc)
    | .ldr mw true wd =>
      if rt ≠ 31#5 ∧ roDecodeKind (roKind mw true wd) = some (mw, true, wd) then
        match readBlob bs mw true wd off with
        | some v => go { st with regs := putR st.regs rt.toNat (.full (.lit v.toNat)) }
        | none => .error (.badRo pc)
      else .error (.badRo pc)
    | .fldr =>
      match readBlobU64 bs off with
      | some v => go { st with regs := putR st.regs (vkey rt) (.full (.lit v.toNat)) }
      | none => .error (.badRo pc)
    | _ => .error (.badRo pc)

def memLoI (u : Fn) (pc : Nat) (st : St) (op : LoMem) (rt rn : Reg) (k : Nat) (go : St → Res) : Res :=
  match lookupRMap u.rmap k, getR st.regs rn.toNat with
  | some (b', off'), .roPage k' b off =>
    if k' = k ∧ b' = b ∧ off' = off ∧ rn ≠ 31#5 then roLoadAt u pc st op rt b off go else .error (.badRo pc)
  | _, _ => .error (.badRo pc)

def litAtI (u : Fn) (pc : Nat) (st : St) (op : LoMem) (rt : Reg) (k : Nat) (go : St → Res) : Res :=
  match lookupRMap u.rmap k with
  | some (b, off) =>
    match op with
    | .ldr .w false .w | .ldr .x false .x | .ldr .w true .x => roLoadAt u pc st op rt b off go
    | _ => .error (.badRo pc)
  | none => .error (.badRo pc)

def pageRV (u : Fn) (pc k : Nat) : RV :=
  match lookupRMap u.rmap k with
  | some (b, off) => .roPage k b off
  | none => .page pc

def tailI (u : Fn) (pc : Nat) (st : St) (g : Nat) : Res :=
  match u.callees[g]? with
  | none => .error (.badCall pc)
  | some c =>
    if st.sp = u.sig.depth ∧ c.sig.depth ≤ st.sp ∧ (u.sig.exact = true → c.sig.exact = true) ∧ getR st.regs 30 = .init 30 ∧
        c.sig.ret = u.sig.ret ∧ c.sig.fret = u.sig.fret ∧
        (u.sig.keep.all fun r => c.sig.keep.contains r && (getR st.regs r == .init r || getR st.regs (r + 128) == .init r)) = true then
      match callArgs st c.sig.locs c.sig.args 0 with
      | none => .error (.badCall pc)
      | some as => .ok ((if c.total then Prog.callT c.sig.ret g as else .callP c.sig.ret g as) (.ret (.var c.sig.ret st.n)))
    else .error (.badCall pc)

def Fn.noRo (u : Fn) : Fn := { u with blobs := [], rmap := [] }

def liftCore (u : Fn) (arrive : Nat → Nat → St → Res) : Nat → Bool → Nat → St → Res
  | 0, _, _, _ => .error .fuel
  | f + 1, first, pc, st =>
    match (if first then none else findHead u.heads 0 pc) with
    | some h => arrive h pc st
    | none =>
      match u.code[pc]? with
      | none => .error (.outside pc)
      | some (.call g) => callI u pc st g (liftCore u arrive f false (pc + 1))
      | some (.page rd k) => liftCore u arrive f false (pc + 1) { st with regs := putR st.regs rd.toNat (pageRV u pc k) }
      | some (.loadD rt rn k) => dataI u pc st rt rn k (liftCore u arrive f false (pc + 1))
      | some (.loadQ rt rn k) => dataQ u pc st rt rn k (liftCore u arrive f false (pc + 1))
      | some (.tail g) => tailI u pc st g
      | some (.addLo rd rn k) => addLoI u pc st rd rn k (liftCore u arrive f false (pc + 1))
      | some (.adrAt rd k) => adrAtI u pc st rd k (liftCore u arrive f false (pc + 1))
      | some (.memLo op rt rn k) => memLoI u pc st op rt rn k (liftCore u arrive f false (pc + 1))
      | some (.litAt op rt k) => litAtI u pc st op rt k (liftCore u arrive f false (pc + 1))
      | some (.word w) =>
        match decode w with
        | none =>
          match decodeDM w with
          | some d =>
            match roDM u pc st d (liftCore u arrive f false (pc + 1)) with
            | some r => r
            | none => dmI u.zone pc w st (liftCore u arrive f false (pc + 1)) d
          | none =>
            match decodeV w with
            | none => floatI pc w st (liftCore u arrive f false (pc + 1))
            | some (.fix rd rn k) => fixI pc w st (liftCore u arrive f false (pc + 1)) rd rn k
            | some (.mask gt rd rn rm) => maskI pc w st (liftCore u arrive f false (pc + 1)) gt rd rn rm
            | some v => vecI u.zone pc w st (liftCore u arrive f false (pc + 1)) v
        | some i => instrIRo u pc st i (liftCore u arrive f false)

def lift (u : Fn) (arrive : Nat → Nat → St → Res) (f : Nat) (first : Bool) (pc : Nat) (st : St) : Res :=
  liftCore u.noRo arrive f first pc st

def entRV (i k : Nat) : Width → RV
  | .w => if k < 64 then .low (.var .w i) else .junk
  | .x => if k < 64 then .full (.var .x i) else .low (.var .x i)

def entryRegs (locs : List Nat) : List Width → Nat → List (Nat × RV)
  | [], _ => []
  | w :: t, i => (locs.getD i i, entRV i (locs.getD i i) w) :: entryRegs locs t (i + 1)

def heldArgs (g : Sig) : List (Nat × RV) :=
  (((List.range g.args.length).map g.key).filter fun r => g.keep.contains r).map fun r => (r + 128, .init r)

def entrySt (g : Sig) : St :=
  { n := g.args.length, regs := entryRegs g.locs g.args 0 ++ heldArgs g, fl := .junk, sp := g.depth, cells := [] }

def Fn.shapeOk (u : Fn) : Bool :=
  decide (u.heads[0]? = some ⟨0, u.sig.args, entrySt u.sig⟩) &&
  decide (u.sig.args.length ≤ 16) &&
  decide (u.sig.depth % 16 = 0) &&
  decide (u.sig.depth < 2 ^ 32) &&
  decide (u.lo + u.size ≤ u.sig.depth) &&
  decide (4 * u.code.length < 2 ^ 32) &&
  (!u.sig.exact || u.size == 0) &&
  u.heads.all fun h => h.st.fl == .junk && h.st.n == h.params.length

def Fn.block (u : Fn) (h : Nat) : Res :=
  match u.heads[h]? with
  | some t => lift u (jumpTo u.heads) (u.code.length + 1) true t.pc t.st
  | none => .error .fuel

def Fn.blockRo (u : Fn) (h : Nat) : Res :=
  match u.heads[h]? with
  | some t => liftCore u (jumpToRo u.heads) (u.code.length + 1) true t.pc t.st
  | none => .error .fuel

def Res.is (r : Res) (p : Prog) : Bool :=
  match r with
  | .ok q => decide (q = p)
  | .error _ => false

def body (ps : List Prog) (h : Nat) : Prog := ps.getD h (.ret (.lit 0))

def paramsAt (u : Fn) (h : Nat) : List Width :=
  match u.heads[h]? with
  | some t => t.params
  | none => []

def jumps : Prog → List (Nat × List Width)
  | .ret _ => []
  | .bind _ _ k => jumps k
  | .ite _ t f => jumps t ++ jumps f
  | .jump h as => [(h, as.map Prod.fst)]
  | .callT _ _ _ k => jumps k
  | .callP _ _ _ k => jumps k
  | .load _ _ k => jumps k
  | .store _ _ _ _ k => jumps k

def Fn.check (u : Fn) (ps : List Prog) : Bool :=
  u.shapeOk && ps.length == u.heads.length && (List.range u.heads.length).all fun h =>
    (u.block h).is (body ps h) && (jumps (body ps h)).all fun j => decide (j.2 = paramsAt u j.1)

def Fn.checkRo (u : Fn) (ps : List Prog) : Bool :=
  u.shapeOk && ps.length == u.heads.length && (List.range u.heads.length).all fun h =>
    (u.blockRo h).is (body ps h) && (jumps (body ps h)).all fun j => decide (j.2 = paramsAt u j.1)

end A64Run
