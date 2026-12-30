import A64

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def vreg (s : State) (r : Reg) : BitVec 128 := s.vregs ⟨r.toNat, r.isLt⟩

def putQ (s : State) (r : Reg) (v : BitVec 128) : State :=
  { s with vregs := fun i => if i.val = r.toNat then v else s.vregs i }

inductive VSz where
  | b
  | h
  | s
  | d
  | q
  deriving DecidableEq, Repr

def VSz.scale : VSz → Nat
  | .b => 0
  | .h => 1
  | .s => 2
  | .d => 3
  | .q => 4

structure Chunk where
  r : Reg
  hi : Bool
  mw : MemWidth
  deriving DecidableEq, Repr

def VSz.chunks (r : Reg) : VSz → List Chunk
  | .b => [⟨r, false, .b⟩]
  | .h => [⟨r, false, .h⟩]
  | .s => [⟨r, false, .w⟩]
  | .d => [⟨r, false, .x⟩]
  | .q => [⟨r, false, .x⟩, ⟨r, true, .x⟩]

inductive VAddr where
  | imm (rn : Reg) (off : BitVec 64)
  | pre (rn : Reg) (off : BitVec 64)
  | post (rn : Reg) (off : BitVec 64)
  | reg (rn rm : Reg) (ext : ExtendKind) (k : Nat)
  deriving DecidableEq, Repr

structure VM where
  st : Bool
  cs : List Chunk
  addr : VAddr
  deriving DecidableEq, Repr

def extOf (o : BitVec 3) : Option ExtendKind :=
  if o = 2#3 then some .uxtw
  else if o = 3#3 then some .uxtx
  else if o = 6#3 then some .sxtw
  else if o = 7#3 then some .sxtx
  else none

def soloSz (w : BitVec 32) : Option VSz :=
  match (w.extractLsb' 30 2).toNat, w.getLsbD 23 with
  | 0, true => some .q
  | 0, false => some .b
  | 1, false => some .h
  | 2, false => some .s
  | 3, false => some .d
  | _, _ => none

def pairSz (w : BitVec 32) : Option VSz :=
  match (w.extractLsb' 30 2).toNat with
  | 0 => some .s
  | 1 => some .d
  | 2 => some .q
  | _ => none

def soloAddr (w : BitVec 32) (k : Nat) : Option VAddr :=
  let rn := w.extractLsb' 5 5
  let s9 := (w.extractLsb' 12 9).signExtend 64
  if w.getLsbD 24 then some (.imm rn ((w.extractLsb' 10 12).setWidth 64 <<< k))
  else match w.getLsbD 21, (w.extractLsb' 10 2).toNat with
    | false, 0 => some (.imm rn s9)
    | false, 1 => some (.post rn s9)
    | false, 3 => some (.pre rn s9)
    | true, 2 => (extOf (w.extractLsb' 13 3)).map fun e => .reg rn (w.extractLsb' 16 5) e (if w.getLsbD 12 then k else 0)
    | _, _ => none

def pairAddr (w : BitVec 32) (k : Nat) : Option VAddr :=
  let rn := w.extractLsb' 5 5
  let off := (w.extractLsb' 15 7).signExtend 64 <<< k
  match (w.extractLsb' 23 2).toNat with
  | 1 => some (.post rn off)
  | 3 => some (.pre rn off)
  | _ => some (.imm rn off)

def decodeVM (w : BitVec 32) : Option VM :=
  let rt := w.extractLsb' 0 5
  let rt2 := w.extractLsb' 10 5
  let st := !w.getLsbD 22
  if w &&& 0x3e000000#32 = 0x3c000000#32 then
    (soloSz w).bind fun z => (soloAddr w z.scale).map fun a => ⟨st, z.chunks rt, a⟩
  else if w &&& 0x3e000000#32 = 0x2c000000#32 then
    if !st && rt == rt2 then none
    else (pairSz w).bind fun z => (pairAddr w z.scale).map fun a => ⟨st, z.chunks rt ++ z.chunks rt2, a⟩
  else none

def baseOf (s : State) (rn : Reg) : Option (BitVec 64) :=
  let b := s.readGprSp rn .x
  if rn == Reg.sp && !isAligned b 16 then none else some b

def VAddr.eval (s : State) : VAddr → Option (BitVec 64 × Option (Reg × BitVec 64))
  | .imm rn off => (baseOf s rn).map fun b => (b + off, none)
  | .pre rn off => (baseOf s rn).map fun b => (b + off, some (rn, b + off))
  | .post rn off => (baseOf s rn).map fun b => (b, some (rn, b + off))
  | .reg rn rm ext k => (baseOf s rn).map fun b => (b + applyExtend (s.readGpr rm .x) ext k, none)

def putC (s : State) (c : Chunk) (v : BitVec 64) : State :=
  putQ s c.r (if c.hi then v ++ (vreg s c.r).setWidth 64 else v.setWidth 128)

def getC (s : State) (c : Chunk) : BitVec 64 :=
  if c.hi then (vreg s c.r >>> 64).setWidth 64 else (vreg s c.r).setWidth 64

def loadC (s : State) (a : BitVec 64) : List Chunk → Option State
  | [] => some s
  | c :: cs => (readMem s c.mw a).bind fun v => loadC (putC s c v) (a + BitVec.ofNat 64 c.mw.bytes) cs

def storeC (s : State) (a : BitVec 64) : List Chunk → Option State
  | [] => some s
  | c :: cs =>
    if checkMapped s a c.mw.bytes then storeC (writeMem s c.mw a (getC s c)) (a + BitVec.ofNat 64 c.mw.bytes) cs else none

def execVM (s : State) (m : VM) : Option State :=
  (m.addr.eval s).bind fun (a, wb) =>
    let s1 := applyWb s wb
    (if m.st then storeC s1 a m.cs else loadC s1 a m.cs).map advance

end A64Run
