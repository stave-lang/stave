import A64.State

namespace A64

structure QuadInstr where
  store : Bool
  regs : List Reg
  base : Reg
  off : BitVec 64
  post : Bool
  deriving DecidableEq, Repr

def decodeQuad (w : BitVec 32) : Option QuadInstr :=
  let store := !w.getLsbD 22
  let rt := w.extractLsb' 0 5
  let rn := w.extractLsb' 5 5
  let rt2 := w.extractLsb' 10 5
  if w &&& 0xff80_0000#32 = 0x3d80_0000#32 then
    some { store := store, regs := [rt], base := rn, off := (w.extractLsb' 10 12).setWidth 64 <<< 4, post := false }
  else if w &&& 0xffa0_0c00#32 = 0x3c80_0000#32 then
    some { store := store, regs := [rt], base := rn, off := (w.extractLsb' 12 9).signExtend 64, post := false }
  else if w &&& 0xff80_0000#32 = 0xad00_0000#32 then
    if !store && rt == rt2 then none
    else some { store := store, regs := [rt, rt2], base := rn, off := (w.extractLsb' 15 7).signExtend 64 <<< 4, post := false }
  else if w &&& 0xff80_0000#32 = 0xac80_0000#32 then
    if !store && rt == rt2 then none
    else some { store := store, regs := [rt, rt2], base := rn, off := (w.extractLsb' 15 7).signExtend 64 <<< 4, post := true }
  else none

end A64
