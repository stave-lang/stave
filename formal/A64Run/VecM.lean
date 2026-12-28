import A64
import Arm64.SimdFp

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

inductive VOp where
  | neg2d
  | addp
  | not
  deriving DecidableEq, Repr

def VOp.ev : VOp → BitVec 128 → BitVec 128
  | .neg2d, v => v ^^^ 0x80000000000000008000000000000000#128
  | .addp, v => (v.setWidth 64 + (v >>> 64).setWidth 64).setWidth 128
  | .not, v => ~~~v

def quad (a b c d : BitVec 32) : BitVec 128 := d ++ c ++ b ++ a

def lane (v : BitVec 128) (i : Nat) : BitVec 32 := v.extractLsb' (32 * i) 32

inductive VPair where
  | eq4
  | maxp4
  deriving DecidableEq, Repr

def umax (a b : BitVec 32) : BitVec 32 := if a.ult b then b else a

def VPair.ev : VPair → BitVec 128 → BitVec 128 → BitVec 128
  | .eq4, a, b =>
    let t (i : Nat) := if lane a i = lane b i then BitVec.allOnes 32 else 0#32
    quad (t 0) (t 1) (t 2) (t 3)
  | .maxp4, a, b =>
    quad (umax (lane a 0) (lane a 1)) (umax (lane a 2) (lane a 3)) (umax (lane b 0) (lane b 1)) (umax (lane b 2) (lane b 3))

inductive V where
  | imm (rd : Reg) (v : BitVec 128)
  | st (rs : List Reg) (q : Bool) (rn : Reg) (off : BitVec 64)
  | fold (op : VOp) (rd rn : Reg)
  | ldq (rt rn : Reg) (off : BitVec 64)
  | fix (rd rn : Reg) (k : Nat)
  | dup4 (rd rn : Reg)
  | pair (op : VPair) (rd rn rm : Reg)
  | mask (gt : Bool) (rd rn rm : Reg)
  deriving DecidableEq, Repr

def rep8 (b : BitVec 8) : BitVec 64 := b.setWidth 64 * 0x0101010101010101#64
def rep16 (b : BitVec 16) : BitVec 64 := b.setWidth 64 * 0x0001000100010001#64
def rep32 (b : BitVec 32) : BitVec 64 := b.setWidth 64 * 0x0000000100000001#64

def bitBytes (b : BitVec 8) : BitVec 64 :=
  (List.range 8).foldl (fun v i => if b.getLsbD i then v ||| (0xff#64 <<< (8 * i)) else v) 0#64

def expandImm (op : Bool) (cmode : Nat) (b : BitVec 8) : Option (BitVec 64) :=
  let inv (v : BitVec 64) : Option (BitVec 64) := some (if op then ~~~v else v)
  match cmode with
  | 0 => inv (rep32 (b.setWidth 32))
  | 2 => inv (rep32 (b.setWidth 32 <<< 8))
  | 4 => inv (rep32 (b.setWidth 32 <<< 16))
  | 6 => inv (rep32 (b.setWidth 32 <<< 24))
  | 8 => inv (rep16 (b.setWidth 16))
  | 10 => inv (rep16 (b.setWidth 16 <<< 8))
  | 12 => inv (rep32 ((b.setWidth 32 <<< 8) ||| 0xff#32))
  | 13 => inv (rep32 ((b.setWidth 32 <<< 16) ||| 0xffff#32))
  | 14 => some (if op then bitBytes b else rep8 b)
  | _ => none

def decodeV (w : BitVec 32) : Option V :=
  let rt := w.extractLsb' 0 5
  let rn := w.extractLsb' 5 5
  let rt2 := w.extractLsb' 10 5
  let u12 := (w.extractLsb' 10 12).setWidth 64
  let s9 := (w.extractLsb' 12 9).signExtend 64
  let s7 := (w.extractLsb' 15 7).signExtend 64
  if w &&& 0x9ff80c00#32 = 0x0f000400#32 then
    (expandImm (w.getLsbD 29) (w.extractLsb' 12 4).toNat (w.extractLsb' 16 3 ++ w.extractLsb' 5 5)).map fun v =>
      .imm rt (if w.getLsbD 30 then v ++ v else 0#64 ++ v)
  else if w &&& 0xffc00000#32 = 0x3d800000#32 then some (.st [rt] true rn (u12 <<< 4))
  else if w &&& 0xffc00000#32 = 0xfd000000#32 then some (.st [rt] false rn (u12 <<< 3))
  else if w &&& 0xffe00c00#32 = 0x3c800000#32 then some (.st [rt] true rn s9)
  else if w &&& 0xffe00c00#32 = 0xfc000000#32 then some (.st [rt] false rn s9)
  else if w &&& 0xffc00000#32 = 0xad000000#32 then some (.st [rt, rt2] true rn (s7 <<< 4))
  else if w &&& 0xffc00000#32 = 0x6d000000#32 then some (.st [rt, rt2] false rn (s7 <<< 3))
  else if w &&& 0xfffffc00#32 = 0x6ee0f800#32 then some (.fold .neg2d rt rn)
  else if w &&& 0xfffffc00#32 = 0x5ef1b800#32 then some (.fold .addp rt rn)
  else if w &&& 0xffc00000#32 = 0x3dc00000#32 then some (.ldq rt rn (u12 <<< 4))
  else if w &&& 0xfffffc00#32 = 0x6e205800#32 then some (.fold .not rt rn)
  else if w &&& 0xfffffc00#32 = 0x4e040c00#32 then some (.dup4 rt rn)
  else if w &&& 0xffe0fc00#32 = 0x6ea08c00#32 then some (.pair .eq4 rt rn (w.extractLsb' 16 5))
  else if w &&& 0xffe0fc00#32 = 0x6ea0a400#32 then some (.pair .maxp4 rt rn (w.extractLsb' 16 5))
  else if w &&& 0xffe0fc00#32 = 0x7e60e400#32 then some (.mask false rt rn (w.extractLsb' 16 5))
  else if w &&& 0xffe0fc00#32 = 0x7ee0e400#32 then some (.mask true rt rn (w.extractLsb' 16 5))
  else if w &&& 0xffff8000#32 = 0x1e438000#32 then some (.fix rt rn (64 - (w.extractLsb' 10 6).toNat))
  else none

def vreg (s : State) (r : Reg) : BitVec 128 := s.vregs ⟨r.toNat, r.isLt⟩

def halves (q : Bool) (v : BitVec 128) : List (BitVec 64) :=
  if q then [v.setWidth 64, (v >>> 64).setWidth 64] else [v.setWidth 64]

def putAll (s : State) (a : BitVec 64) : List (BitVec 64) → State
  | [] => s
  | v :: vs => putAll (writeMem s .x a v) (a + 8#64) vs

def putQ (s : State) (r : Reg) (v : BitVec 128) : State :=
  { s with vregs := fun i => if i.val = r.toNat then v else s.vregs i }

def fixD (k : Nat) (a : BitVec 32) : BitVec 64 :=
  if a.toNat == 0 then 0#64 else (Arm64.fpPackFinite .f64 false (-(k : Int)) a.toNat false 0#2 false).1

def maskD (gt : Bool) (a b : BitVec 64) : BitVec 64 :=
  let f := (Arm64.fpCompare .f64 false a b false).1
  if f.n == f.v && !(gt && f.z) then BitVec.allOnes 64 else 0#64

def execV (s : State) : V → Option State
  | .imm rd v => some (advance { s with vregs := fun i => if i.val = rd.toNat then v else s.vregs i })
  | .fold op rd rn => some (advance (putQ s rd (op.ev (vreg s rn))))
  | .ldq rt rn off =>
    let b := s.readGprSp rn .x
    if rn == Reg.sp && !isAligned b 16 then none
    else (readMem s .x (b + off)).bind fun lo => (readMem s .x (b + off + 8#64)).map fun hi => advance (putQ s rt (hi ++ lo))
  | .dup4 rd rn =>
    let x := (s.readGpr rn .w).setWidth 32
    some (advance (putQ s rd (quad x x x x)))
  | .pair op rd rn rm => some (advance (putQ s rd (op.ev (vreg s rn) (vreg s rm))))
  | .mask gt rd rn rm => some (advance (putQ s rd ((maskD gt ((vreg s rn).setWidth 64) ((vreg s rm).setWidth 64)).setWidth 128)))
  | .fix rd rn k => some (advance (putQ s rd ((fixD k ((s.readGpr rn .w).setWidth 32)).setWidth 128)))
  | .st rs q rn off =>
    let b := s.readGprSp rn .x
    let vs := rs.flatMap fun r => halves q (vreg s r)
    if rn == Reg.sp && !isAligned b 16 then none
    else if checkMapped s (b + off) (8 * vs.length) then some (advance (putAll s (b + off) vs))
    else none

end A64Run
