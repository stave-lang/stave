import A64Safe.VarFind

set_option autoImplicit false
set_option maxRecDepth 100000

namespace A64Safe.VarTest

open A64 A64Run A64Safe.Var

def sum : List (BitVec 32) :=
  [0xd10183ff#32, 0x2a0003e8#32, 0x910183e0#32, 0xa90393e3#32, 0x910183e3#32, 0x52800004#32, 0xa90003e0#32, 0x910083e0#32, 0xa9049be5#32, 0xaa0303e6#32, 0xf9000be0#32, 0x52800000#32, 0xb9001fff#32, 0xa9028be1#32, 0x128006e1#32, 0xb9001be1#32, 0xf9002fe7#32, 0x6b08009f#32, 0x54000061#32, 0x910183ff#32, 0xd65f03c0#32, 0x37f80141#32, 0x91002c62#32, 0x2a0103e5#32, 0x927df042#32, 0xb9400061#32, 0x11000484#32, 0xaa0203e3#32, 0x0b010000#32, 0x2a0503e1#32, 0x17fffff3#32, 0x11002025#32, 0x710000bf#32, 0x5400008d#32, 0x91002c62#32, 0x927df042#32, 0x17fffff5#32, 0xaa0303e2#32, 0x8b21c0c3#32, 0x17fffff2#32]

def past : List (BitVec 32) :=
  [0xd10183ff#32, 0x2a0003e8#32, 0x910183e0#32, 0xa9028be1#32, 0x910183e2#32, 0x128006e1#32, 0xa90003e0#32, 0x910083e0#32, 0xa9049be5#32, 0xaa0203e6#32, 0xf9000be0#32, 0x52800000#32, 0xb9001be1#32, 0xb9001fff#32, 0xa90393e3#32, 0x52800003#32, 0xf9002fe7#32, 0x37f80141#32, 0xaa0203e4#32, 0x91002042#32, 0xb9400084#32, 0x11000463#32, 0x0b040000#32, 0x6b03011f#32, 0x54ffff22#32, 0x910183ff#32, 0xd65f03c0#32, 0x11002025#32, 0x710000bf#32, 0x5400006d#32, 0x2a0503e1#32, 0x17fffff3#32, 0x8b21c0c4#32, 0x2a0503e1#32, 0x17fffff2#32]

def wide : List (BitVec 32) := sum.set 25 0xf9400061#32

def two : List (BitVec 32) :=
  [0xd10103ff#32, 0xa9008be1#32, 0xa90193e3#32, 0xa9029be5#32, 0xf9001fe7#32, 0xb9400be0#32, 0xb94013e1#32, 0x0b010000#32, 0x910103ff#32, 0xd65f03c0#32]

def said (code : List (BitVec 32)) : Option Found := (find code.toArray).toOption

def held (code : List (BitVec 32)) (D : Nat) (r : Found) : Bool := if r.free.isSome then checkF D code r.fuel else checkV D code r.J r.fuel

#guard (said sum).any fun r => r.free == none && r.J.isSome && held sum r.D r
#guard (said sum).any fun r => !held past r.D r && !held wide r.D r
#guard (said sum).any fun r => !held sum (r.D - 16) r
#guard (said past).isNone
#guard (said wide).isNone
#guard (said two).any fun r => r.free == some 2 && held two r.D r
#guard (said (two.set 6 0xb94043e1#32)).isNone
#guard (said (two.set 6 0xb94007e1#32)).isNone
#guard (said (two.set 4 0x52800060#32)).any fun r => r.free == some 2
#guard (said (two.set 1 0xa90193e3#32)).isNone

def off (r : Found) (f : Var.St → Var.St) : Found := { r with J := r.J.map fun p => (p.1, f p.2) }

#guard (said sum).any fun r => !held sum r.D (off r fun A => { A with t := A.t + 1 })
#guard (said sum).any fun r => !held sum r.D (off r fun A => { A with sp := A.sp + 16 })
#guard (said sum).any fun r => !held sum r.D (off r fun A => { A with x := A.x.map fun v => match v with | .lin d a b c z => .lin d a b c (z - 8) | v => v })
#guard (said sum).any fun r => !held sum r.D { r with J := none }

#print axioms A64Safe.Var.walk_inside
#print axioms A64Safe.Var.walk_whole
#print axioms A64Safe.Var.free_inside
#print axioms A64Safe.Var.free_whole
#print axioms A64Safe.Var.own_only

end A64Safe.VarTest
