import A64Safe.OutInv
import A64Safe.OutAllFind

set_option autoImplicit false

namespace A64Safe.CleanInvTest

open A64 A64Run A64Safe

def bytePtrArgs : List OutRow.Arg :=
  [{ wd := .x, size := 1, cnt := .arg 1 }, { wd := .w }]

def mkSample (a1 i : Nat) : OutRow.Cx × Array Val :=
  let base : BitVec 64 := 0x10000000#64
  let lim := 8 * min a1 4
  let cx : OutRow.Cx := {
    as := [.x base, .w (BitVec.ofNat 32 a1)]
    bufs := #[(0, base, a1)]
  }
  (cx, #[.x (base + BitVec.ofNat 64 i), .x (BitVec.ofNat 64 (8 * i)), .x (BitVec.ofNat 64 lim)])

def shbytesSamples : Array (OutRow.Cx × Array Val) :=
  (#[(1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (4, 0), (4, 2), (4, 3), (5, 0), (5, 3), (10, 2)] : Array (Nat × Nat)).map fun (a1, i) =>
    mkSample a1 i

def shbytesFacts : List OutRow.Fact := OutRow.guess bytePtrArgs 3 shbytesSamples

#guard shbytesFacts.contains (.le ⟨[(1, .par 2)], 0⟩ ⟨[(8, .arg 1)], 0⟩)
#guard shbytesFacts.contains (.le ⟨[(1, .par 1)], 8⟩ ⟨[(8, .arg 1)], 0⟩)

def upperOnlySamples : Array (OutRow.Cx × Array Val) :=
  (#[(1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)] : Array (Nat × Nat)).map fun (a1, i) =>
    let base : BitVec 64 := 0x10000000#64
    let cx : OutRow.Cx := {
      as := [.x base, .w (BitVec.ofNat 32 a1)]
      bufs := #[(0, base, a1)]
    }
    (cx, #[.x (BitVec.ofNat 64 (8 * a1 + i))])

def upperOnlyFacts : List OutRow.Fact := OutRow.guess bytePtrArgs 1 upperOnlySamples

#guard !upperOnlyFacts.contains (.le ⟨[(8, .arg 1)], 0⟩ ⟨[(1, .par 0)], 0⟩)

def shiftBlk : SBlk :=
  ⟨[.note 0 (.shift .w (.var .w 0))], .ret (.lit 0)⟩

def shiftTask : All.Task := ⟨[shiftBlk], [[.w]], {}⟩

#guard (shiftTask.lits false).contains 32
#guard (shiftTask.lits true).contains 32

def sdivBlk : SBlk :=
  ⟨[], .note 0 (.sdiv .w (.var .w 0) (.var .w 1)) (.ret (.lit 0))⟩

def sdivTask : All.Task := ⟨[sdivBlk], [[.w, .w]], {}⟩

#guard (sdivTask.lits false).contains (2 ^ 31)
#guard (sdivTask.lits true).contains (2 ^ 31)

def lslBlk : SBlk :=
  ⟨[.move (.bind .w (.sel (.cmp .ult .w (.var .w 0) (.lit 4)) (.var .w 0) (.lit 4))),
    .move (.bind .x (.val (.shi .lsl (.low (.var .w 1)) 3)))],
   .ret (.var .x 2)⟩

def lslTask : All.Task := ⟨[lslBlk], [[.w]], {}⟩

#guard (lslTask.lits false).contains 32
#guard (lslTask.lits true).contains 32

def lslOutOfRangeBlk : SBlk :=
  ⟨[.move (.bind .w (.sel (.cmp .ult .w (.var .w 0) (.lit 5)) (.var .w 0) (.lit 5))),
    .move (.bind .x (.val (.shi .lsl (.low (.var .w 1)) 7)))],
   .ret (.var .x 2)⟩

def lslOutOfRangeTask : All.Task := ⟨[lslOutOfRangeBlk], [[.w]], {}⟩

#guard !(lslOutOfRangeTask.lits true).contains (5 * 2 ^ 7)

end A64Safe.CleanInvTest
