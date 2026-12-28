import A64Leaf.Spec

set_option autoImplicit false

namespace A64Leaf.Descend

def follow (c : Code) : BitVec 64 → List A64.Instr → Option (BitVec 64)
  | pc, [] => some pc
  | pc, i :: is =>
    if pc.toNat % 4 = 0 ∧ c.inBounds pc 4 = true then
      match c.decodeAt pc with
      | some (_, j) => if j = i then follow c (pc + 4#64) is else none
      | none => none
    else none

namespace Asm

def push : A64.Instr := .stp .x 29#5 30#5 (.preIdx 31#5 (-2#7))
def link : A64.Instr := .addSubImm .add .x 29#5 31#5 0#12 false
def page : A64.Instr := .addSubImm .sub .x 31#5 31#5 1#12 true
def touch : A64.Instr := .str .x 31#5 (.unsignedOff 31#5 0#12)
def less (n : Nat) : A64.Instr := .addSubImm .sub .x 31#5 31#5 (BitVec.ofNat 12 n) false
def count (n : Nat) : A64.Instr := .movWide .movz .x 16#5 (BitVec.ofNat 16 n) 0#2
def down : A64.Instr := .addSubImm .subs .x 16#5 16#5 1#12 false
def again (d : BitVec 19) : A64.Instr := .bCond .ne d

def pages : Nat → List A64.Instr → List A64.Instr
  | 0, is => is
  | k + 1, is => page :: touch :: pages k is

def rest (n : Nat) : List A64.Instr := if n = 0 then [] else [less n]

def frame (locals : Nat) : List A64.Instr := push :: link :: pages (locals / 4096) (rest (locals % 4096))

end Asm

end A64Leaf.Descend
