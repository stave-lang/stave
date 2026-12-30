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

def none_ : List (BitVec 32) :=
  [0xd10183ff#32, 0x2a0003e8#32, 0xa9028be1#32, 0xa90393e3#32, 0xa9049be5#32, 0xf9002fe7#32, 0x910183e0#32, 0xa90003e0#32, 0x910083e0#32, 0xf9000be0#32, 0x128006e0#32, 0x29037fe0#32, 0x350002a8#32, 0x2a0003e1#32, 0xf94003e0#32, 0x37f800e1#32, 0x91002c01#32, 0x927df021#32, 0xf90003e1#32, 0xb9400000#32, 0x910183ff#32, 0xd65f03c0#32, 0x11002022#32, 0xb9001be2#32, 0x7100005f#32, 0x540000ad#32, 0x91002c01#32, 0x927df021#32, 0xf90003e1#32, 0x17fffff6#32, 0xf94007e0#32, 0x8b21c000#32, 0x17fffff3#32, 0xf94007e5#32, 0x52800001#32, 0x52800000#32, 0x1400000d#32, 0x11002064#32, 0xb9001be4#32, 0x7100009f#32, 0x5400020d#32, 0x91002c43#32, 0x927df063#32, 0xf90003e3#32, 0xb9400042#32, 0x0b020000#32, 0x11000421#32, 0x6b01011f#32, 0x54fffc80#32, 0xb9401be3#32, 0xf94003e2#32, 0x37fffe43#32, 0x91002c43#32, 0x927df063#32, 0xf90003e3#32, 0x17fffff5#32, 0x8b23c0a2#32, 0x17fffff3#32]

def before : List (BitVec 32) :=
  [0xd10183ff#32, 0x2a0003e8#32, 0xa9028be1#32, 0xa90393e3#32, 0xa9049be5#32, 0xf9002fe7#32, 0x910183e0#32, 0xa90003e0#32, 0x910083e0#32, 0xf9000be0#32, 0x128005e0#32, 0x29037fe0#32, 0x7100001f#32, 0x5400016d#32, 0x910183e1#32, 0x91002020#32, 0xf90003e0#32, 0x2a0803e0#32, 0x340003c8#32, 0xb9400020#32, 0x7100051f#32, 0x54000369#32, 0xf94007e4#32, 0x14000010#32, 0xf94007e1#32, 0xd100e021#32, 0x17fffff7#32, 0x11002043#32, 0xb9001be3#32, 0x7100007f#32, 0x5400020d#32, 0x91002c22#32, 0x927df042#32, 0xf90003e2#32, 0xb9400021#32, 0x0b010000#32, 0x51000508#32, 0x7100051f#32, 0x54000140#32, 0xb9401be2#32, 0xf94003e1#32, 0x37fffe42#32, 0x91002c22#32, 0x927df042#32, 0xf90003e2#32, 0x17fffff5#32, 0x8b22c081#32, 0x17fffff3#32, 0x910183ff#32, 0xd65f03c0#32]

def head : List (BitVec 32) :=
  [0xd10183ff#32, 0x2a0003e8#32, 0xa9028be1#32, 0xa90393e3#32, 0xa9049be5#32, 0xf9002fe7#32, 0x910183e0#32, 0xa90003e0#32, 0x910083e0#32, 0xf9000be0#32, 0x128005e0#32, 0x29037fe0#32, 0x7100001f#32, 0x540001ed#32, 0x910183e1#32, 0x91002020#32, 0xf90003e0#32, 0xb9400020#32, 0x910183e1#32, 0xa90007e1#32, 0x910083e1#32, 0xf9000be1#32, 0x128006e1#32, 0x29037fe1#32, 0x34000388#32, 0xf94007e5#32, 0x52800001#32, 0x14000010#32, 0xf94007e1#32, 0xd100e021#32, 0x17fffff3#32, 0x11002064#32, 0xb9001be4#32, 0x7100009f#32, 0x5400020d#32, 0x91002c43#32, 0x927df063#32, 0xf90003e3#32, 0xb9400042#32, 0x0b020000#32, 0x11000421#32, 0x6b01011f#32, 0x54000140#32, 0xb9401be3#32, 0xf94003e2#32, 0x37fffe43#32, 0x91002c43#32, 0x927df063#32, 0xf90003e3#32, 0x17fffff5#32, 0x8b23c0a2#32, 0x17fffff3#32, 0x910183ff#32, 0xd65f03c0#32]

def pair : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9020be1#32, 0x9100c3e1#32, 0xa90007e1#32, 0x910083e1#32, 0xf9000be1#32, 0x128001e1#32, 0x29037fe1#32, 0x340001a0#32, 0x2a0103e2#32, 0xf94003e3#32, 0x37f80182#32, 0x91002c61#32, 0x927df021#32, 0xf90003e1#32, 0xb9400060#32, 0x91002c22#32, 0x927df042#32, 0xf90003e2#32, 0xb9400021#32, 0x0b010000#32, 0x9100c3ff#32, 0xd65f03c0#32, 0x11002041#32, 0xb9001be1#32, 0x7100003f#32, 0x5400008d#32, 0x91002c61#32, 0x927df021#32, 0x17fffff1#32, 0xf94007e4#32, 0xb862c880#32, 0x34000141#32, 0x11004042#32, 0xb9001be2#32, 0x7100005f#32, 0x5400010d#32, 0x91002c61#32, 0x927df021#32, 0xf90003e1#32, 0xaa0303e1#32, 0x17ffffea#32, 0xaa0303e1#32, 0x17ffffe5#32, 0x8b21c081#32, 0x17ffffe6#32]

def whole : List (BitVec 32) :=
  [0xd100c3ff#32, 0xf90017e1#32, 0x9100c3e1#32, 0xa90007e1#32, 0x910083e1#32, 0xf9000be1#32, 0x128000e1#32, 0x29037fe1#32, 0x340002a0#32, 0xf94003e0#32, 0x37f80101#32, 0x91003c01#32, 0x927df021#32, 0xf90003e1#32, 0xf9400000#32, 0xd360fc00#32, 0x9100c3ff#32, 0xd65f03c0#32, 0x11002022#32, 0xb9001be2#32, 0x7100005f#32, 0x540000ad#32, 0x91003c01#32, 0x927df021#32, 0xf90003e1#32, 0x17fffff5#32, 0xf94007e0#32, 0x8b21c000#32, 0x17fffff2#32, 0xd2800000#32, 0x17fffff1#32]

def one : List (BitVec 32) :=
  [0xd100c3ff#32, 0xf90017e1#32, 0x9100c3e1#32, 0xa90007e1#32, 0x910083e1#32, 0xf9000be1#32, 0x128000e1#32, 0x29037fe1#32, 0x340000e0#32, 0xf94003e0#32, 0x37f800e1#32, 0x91002c01#32, 0x927df021#32, 0xf90003e1#32, 0xb9400000#32, 0x9100c3ff#32, 0xd65f03c0#32, 0x11002022#32, 0xb9001be2#32, 0x7100005f#32, 0x540000ad#32, 0x91002c01#32, 0x927df021#32, 0xf90003e1#32, 0x17fffff6#32, 0xf94007e0#32, 0x8b21c000#32, 0x17fffff3#32]

def first : List (BitVec 32) :=
  [0xd10183ff#32, 0xa9028be1#32, 0xa90393e3#32, 0xa9049be5#32, 0xf9002fe7#32, 0x35000060#32, 0x910183ff#32, 0xd65f03c0#32, 0x910183e1#32, 0xa90007e1#32, 0x910083e1#32, 0xf9000be1#32, 0x910183e2#32, 0x128005e1#32, 0x29037fe1#32, 0x7100003f#32, 0x5400014d#32, 0x91002041#32, 0xf90003e1#32, 0xb9400042#32, 0x7100041f#32, 0x540003a9#32, 0xf94007e5#32, 0x2a0003e1#32, 0x2a0203e0#32, 0x14000010#32, 0xf94007e2#32, 0xd100e042#32, 0x17fffff7#32, 0x11002064#32, 0xb9001be4#32, 0x7100009f#32, 0x5400020d#32, 0x91002c43#32, 0x927df063#32, 0xf90003e3#32, 0xb9400042#32, 0x0b020000#32, 0x51000421#32, 0x7100043f#32, 0x54fffbc0#32, 0xb9401be3#32, 0xf94003e2#32, 0x37fffe43#32, 0x91002c43#32, 0x927df063#32, 0xf90003e3#32, 0x17fffff5#32, 0x8b23c0a2#32, 0x17fffff3#32, 0x2a0203e0#32, 0x17ffffd3#32]

def put : List (BitVec 32) :=
  [0xd100c3ff#32, 0x128000e3#32, 0x910083e4#32, 0x9100c3e5#32, 0x0b010420#32, 0xa90017e5#32, 0x0b020000#32, 0xf9000be4#32, 0x29037fe3#32, 0xa9020be1#32, 0x9100c3ff#32, 0xd65f03c0#32]

def said (code : List (BitVec 32)) : Option Found := (find code.toArray).toOption

def held (code : List (BitVec 32)) (D : Nat) (r : Found) : Bool := match r.free with | some k => checkF D code k r.fuel | none => checkV D code r.J r.fuel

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

def why (code : List (BitVec 32)) : String := match find code.toArray with | .error e => e | .ok _ => ""

def early (r : Nat) (at_ : String) : String := s!"word {r} of the list is read at +0x{at_}, and nothing shows that the caller passes so many"

#guard (said none_).isNone
#guard (said before).any fun r => r.free.isNone && r.J.isSome && held before r.D r
#guard why (before.set 18 0x2a0803e0#32) == early 1 "4c"
#guard why head == early 1 "44"
#guard why pair == early 2 "4c"
#guard (why whole).startsWith "bytes that neither the caller nor the function has set are read at +0x38"
#guard (said one).any fun r => r.free.isNone && r.J.isNone && held one r.D r
#guard (said first).any fun r => r.free.isNone && r.J.isSome && held first r.D r
#guard (said put).any fun r => r.free == some 2 && held put r.D r && !checkF r.D put 1 r.fuel && !checkF r.D put 0 r.fuel && !checkF r.D put 8 r.fuel && !checkV r.D put none r.fuel
#guard (said (put.set 4 0x8b010420#32)).isNone
#guard (said (put.set 4 0x0b090420#32)).isNone
#guard (said (put.set 4 0x0b000420#32)).isNone
#guard (said (two.set 5 0xb9400fe0#32)).isNone
#guard (said (two.set 5 0xf9400be0#32)).isNone
#guard (said (two.set 5 0xf9000be0#32)).any fun r => r.free == some 0
#guard (said (first.set 5 0xd503201f#32)).isNone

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
#print axioms A64Safe.Var.late_word
#print axioms A64Safe.Var.high_half

end A64Safe.VarTest
