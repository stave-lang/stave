import A64.State

namespace A64

inductive VecInstr where
  | fmovSW (rd rn : Reg)
  | fmovDX (rd rn : Reg)
  | fmovWS (rd rn : Reg)
  | cnt8b (rd rn : Reg)
  | addv8b (rd rn : Reg)
  deriving DecidableEq, Repr

def decodeVec (w : BitVec 32) : Option VecInstr :=
  let rd := w.extractLsb' 0 5
  let rn := w.extractLsb' 5 5
  if w &&& 0xffff_fc00#32 = 0x1e27_0000#32 then some (.fmovSW rd rn)
  else if w &&& 0xffff_fc00#32 = 0x9e67_0000#32 then some (.fmovDX rd rn)
  else if w &&& 0xffff_fc00#32 = 0x1e26_0000#32 then some (.fmovWS rd rn)
  else if w &&& 0xffff_fc00#32 = 0x0e20_5800#32 then some (.cnt8b rd rn)
  else if w &&& 0xffff_fc00#32 = 0x0e31_b800#32 then some (.addv8b rd rn)
  else none

def countBits (v : BitVec 64) (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countBits v i k + (v.getLsbD (i + k)).toNat

def packBytes (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => f i % 256 + 256 * packBytes f (i + 1) k

def sumBytes (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => x % 256 + sumBytes (x / 256) k

def State.getV (s : State) (r : Reg) : BitVec 128 := s.vregs ⟨r.toNat, r.isLt⟩

def State.setV (s : State) (r : Reg) (v : BitVec 128) : State :=
  { s with vregs := fun i => if i.val = r.toNat then v else s.vregs i }

def cntBytes (v : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (packBytes (fun i => countBits v (8 * i) 8) 0 8)

def addBytes (v : BitVec 64) : BitVec 8 := BitVec.ofNat 8 (sumBytes v.toNat 8)

def execVec (s : State) : VecInstr → State
  | .fmovSW rd rn => s.setV rd ((s.readGpr rn .w).setWidth 128)
  | .fmovDX rd rn => s.setV rd ((s.readGpr rn .x).setWidth 128)
  | .fmovWS rd rn => s.writeGpr rd .w ((s.getV rn).setWidth 64)
  | .cnt8b rd rn => s.setV rd ((cntBytes ((s.getV rn).setWidth 64)).setWidth 128)
  | .addv8b rd rn => s.setV rd ((addBytes ((s.getV rn).setWidth 64)).setWidth 128)

end A64
