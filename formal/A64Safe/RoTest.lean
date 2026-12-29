import A64Safe.OutEnd
import A64Safe.RoEnd

set_option autoImplicit false
set_option maxRecDepth 100000

open A64 A64Run A64Safe

namespace A64Safe.RoTest

def bytes : List (BitVec 8) := [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
def other : List (BitVec 8) := [31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]

def guarded : List Slot :=
  [.word 0x51000400#32, .word 0x71002c1f#32, .word 0x540000a8#32, .page 1 0, .addLo 1 1 0,
    .word 0x3860c820#32, .word 0xd65f03c0#32, .word 0x52800000#32, .word 0xd65f03c0#32]

def bare : List Slot := [.word 0x51000400#32, .page 1 0, .addLo 1 1 0, .word 0x3860c820#32, .word 0xd65f03c0#32]

def sig : Sig := ⟨[.w], .w, 0, calleeSaved, false, [], false⟩

def unit (code : List Slot) (bs : List (BitVec 8)) (off : Nat) : Fn where
  code := code
  sig := sig
  lo := 0
  size := 0
  heads := [⟨0, [.w], entrySt sig⟩]
  callees := []
  blobs := [bs]
  rmap := [(0, 0, off)]

def right : Fn := unit guarded bytes 0

def run (u : Fn) (bs : List (BitVec 8)) (m : BitVec 32) : Option (BitVec u.sig.ret.bits) := iter u (progsOf u) (roCalls [bs]) 1 0 [.w m] noMem

theorem right_checked : right.checkRo (progsOf right) = true := by kernel_rfl

theorem second : run right bytes 2#32 = some 28#32 := by kernel_rfl
theorem last : run right bytes 12#32 = some 31#32 := by kernel_rfl
theorem past : run right bytes 13#32 = some 0#32 := by kernel_rfl

theorem plain_no : right.check (progsOf right) = false := by kernel_rfl
theorem moved_no : (unit guarded bytes 1).checkRo (progsOf right) = false := by kernel_rfl
theorem unguarded_no : right.checkRo (progsOf (unit bare bytes 0)) = false := by kernel_rfl
theorem other_second : run right other 2#32 = some 29#32 := by kernel_rfl
theorem other_no : ¬ run right other 2#32 = some 28#32 :=
  fun h => absurd (Option.some.inj (other_second.symm.trans h)) (show ¬ (29#32 : BitVec 32) = 28#32 by decide)
theorem bare_checked : (unit bare bytes 0).checkRo (progsOf (unit bare bytes 0)) = true := by kernel_rfl
theorem bare_past : run (unit bare bytes 0) bytes 13#32 = none := by kernel_rfl
theorem bare_before : run (unit bare bytes 0) bytes 0#32 = none := by kernel_rfl

theorem machine {img : Mem} {base : BitVec 64} {rbase : Nat → BitVec 64} {s : State}
    (hl : ∃ data, Placed img base guarded (fun _ => 0#64) data ∧ A64Run.Holds img [] data ∧ RMapOk [bytes] img rbase [(0, 0, 0)] data)
    (hp : Pre img base 0 s) (ha : ArgsAt s [.w 2#32] []) : Returns 0 calleeSaved .w s 28#32 :=
  run_ok_ro (u := right) (C := roCalls [bytes]) right_checked hl (fun _ _ h => by cases h)
    (floatOk_of (by kernel_exact fop_refl .w) (by kernel_exact fop_refl .x)) (roOk_roCalls _ _ (by decide)) hp rfl ha second

theorem second_strict : Strict right (progsOf right) (roCalls [bytes]) [] [.w 2#32] := ⟨1, 28#32, by kernel_rfl⟩

theorem strict_machine {img : Mem} {base : BitVec 64} {rbase : Nat → BitVec 64} {s : State}
    (hl : ∃ data, Placed img base guarded (fun _ => 0#64) data ∧ A64Run.Holds img [] data ∧ RMapOk [bytes] img rbase [(0, 0, 0)] data)
    (hp : Pre img base 0 s) (ha : ArgsAt s [.w 2#32] []) : ∃ r, Returns 0 calleeSaved .w s r :=
  ro_returns (u := right) (C := roCalls [bytes]) right_checked (by kernel_rfl) second_strict hl (fun _ _ h => by cases h)
    (floatOk_of (by kernel_exact fop_refl .w) (by kernel_exact fop_refl .x)) (roOk_roCalls _ _ (by decide)) hp rfl ha

end A64Safe.RoTest

#print axioms A64Safe.RoTest.machine
