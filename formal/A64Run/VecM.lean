import A64

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

inductive V where
  | imm (rd : Reg) (v : BitVec 128)
  | st (rs : List Reg) (q : Bool) (rn : Reg) (off : BitVec 64)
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
  else none

def vreg (s : State) (r : Reg) : BitVec 128 := s.vregs ⟨r.toNat, r.isLt⟩

def halves (q : Bool) (v : BitVec 128) : List (BitVec 64) :=
  if q then [v.setWidth 64, (v >>> 64).setWidth 64] else [v.setWidth 64]

def putAll (s : State) (a : BitVec 64) : List (BitVec 64) → State
  | [] => s
  | v :: vs => putAll (writeMem s .x a v) (a + 8#64) vs

def execV (s : State) : V → Option State
  | .imm rd v => some (advance { s with vregs := fun i => if i.val = rd.toNat then v else s.vregs i })
  | .st rs q rn off =>
    let b := s.readGprSp rn .x
    let vs := rs.flatMap fun r => halves q (vreg s r)
    if rn == Reg.sp && !isAligned b 16 then none
    else if checkMapped s (b + off) (8 * vs.length) then some (advance (putAll s (b + off) vs))
    else none

end A64Run
