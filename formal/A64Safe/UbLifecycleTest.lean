import A64Safe.UbEscape
import A64Safe.UbBail
import A64Safe.UbWitness

set_option autoImplicit false
set_option maxRecDepth 100000

namespace A64Safe.Ub.LifecycleTest

open A64 A64Run A64Safe.Ub A64Safe.Ub.Witness

private def ret : BitVec 32 := 0xd65f03c0#32
private def bl0 : BitVec 32 := 0x94000000#32
private def adrpX8_100k : BitVec 32 := 0x90000808#32
private def adrpX8_101k : BitVec 32 := 0xf00007e8#32

private def storeBadSlots : List Slot :=
  [.call 0, .page 8#5 0, .addLo 8#5 8#5 0, .word 0xf9000100#32, .word ret]

private def storeOkSlots : List Slot :=
  [.call 0, .page 8#5 0, .addLo 8#5 8#5 0, .word 0xd2800009#32, .word 0xf9000109#32, .word ret]

private def arenaCfg (code : List Slot) : Cfg :=
  { code := code, D := 32, al := [(4 * 100000, 16, 0)], news := [(0, 100000)] }

private def arenaBanned : List Root := [symR 100000]
private def arenaOs : List (Root × Int × Int) := [(.num, 0, 0), (.sp, -32, 0)]

example : check (arenaCfg storeBadSlots) [] (escapeChk (arenaCfg storeBadSlots) 32 arenaBanned arenaOs false) 50 = false := by
  kernel_rfl

example : check (arenaCfg storeOkSlots) [] (escapeChk (arenaCfg storeOkSlots) 32 arenaBanned arenaOs false) 50 = true := by
  kernel_rfl

theorem storeOk_no_escape {W : World} (h : Starts (arenaCfg storeOkSlots) W) {t : State}
    (hg : Goes (arenaCfg storeOkSlots) W t) : NoEscape W 32 arenaBanned arenaOs false t :=
  no_arena_escape (fuel := 50) (inv := []) (chk := escapeChk (arenaCfg storeOkSlots) 32 arenaBanned arenaOs false)
    (by kernel_rfl) (fun _ _ hk => hk) h hg

private def storeBadWords : List (BitVec 32) :=
  [bl0, adrpX8_100k, 0xf9000100#32, ret]

private def readCacheWords : List (BitVec 32) :=
  [adrpX8_101k, 0xf9400100#32, 0xb4000040#32, 0xb9400000#32, ret]

theorem arena_uaf_witness :
    arenaUafChk
      (mkState 0x100000#64 [(0x100000, storeBadWords), (0x101000, readCacheWords)] [] [(0x200000, 16), (0x400000, 64)])
      [.arenaAlloc 0 0x100000#64 bl0 0x100004#64 0x400000#64 64 1]
      2 0x10000c#64 1
      0x101000#64 [] [] 3 0x10100c#64 = true := by
  kernel_rfl

private def initBadSlots : List Slot :=
  [.page 8#5 0, .addLo 8#5 8#5 0, .word 0xaa0803f4#32, .word 0xd2800029#32, .word 0xf9000289#32,
   .call 0, .word 0xf9000680#32, .word ret]

private def initOkSlots : List Slot :=
  [.page 8#5 0, .addLo 8#5 8#5 0, .word 0xaa0803f4#32, .call 0,
   .word 0xf9000680#32, .word 0xd2800029#32, .word 0xf9000289#32, .word ret]

private def initBothBeforeSlots : List Slot :=
  [.page 8#5 0, .addLo 8#5 8#5 0, .word 0xaa0803f4#32, .word 0xd2800029#32, .word 0xf9000289#32,
   .word 0xf9000689#32, .call 0, .word ret]

private def initCfg (code : List Slot) : Cfg :=
  { code := code, D := 32 }

private def initTargets : List (Nat × Nat) := [(0, 16)]

private def bailOk (code : List Slot) (bailPc : Nat) : Bool :=
  let c := initCfg code
  checkG c (Gb.init initTargets) [] (bailChk [bailPc]) (nextAB c initTargets) (fun a b => a == b) 50

example : bailOk initBadSlots 5 = false := by kernel_rfl
example : bailOk initOkSlots 3 = true := by kernel_rfl
example : bailOk initBothBeforeSlots 6 = true := by kernel_rfl

theorem initOk_bail_atomic {W : World} (h : Starts (initCfg initOkSlots) W)
    (hD : Disj W 32 initTargets) {t : State} {g : Bp}
    (hg : GoesG (initCfg initOkSlots) W Bp.empty nextB t g) :
    BailAtomic W initTargets [3] t g :=
  bail_atomic h initTargets hD (fun j hj => by simp at hj; subst hj; decide) (fuel := 50) (inv := []) (chk := bailChk [3])
    (by kernel_rfl) (fun _ _ _ hk => hk) hg

private def initBadWords : List (BitVec 32) :=
  [adrpX8_100k, 0xaa0803f4#32, 0xd2800029#32, 0xf9000289#32, bl0, 0xf9000680#32, ret]

private def modShutdownWords : List (BitVec 32) :=
  [adrpX8_101k, 0xf9400109#32, 0xb4000069#32, 0xf9400500#32, 0xb9400000#32, ret]

theorem bailout_init_witness :
    bailoutInitChk
      (mkState 0x100000#64 [(0x100000, initBadWords), (0x101000, modShutdownWords)] [] [(0x200000, 16)])
      [.bailout 4 0x100010#64 bl0]
      0x101000#64 [] [] 4 0x101010#64 = true := by
  kernel_rfl

end A64Safe.Ub.LifecycleTest

#print axioms A64Safe.Ub.LifecycleTest.storeOk_no_escape
#print axioms A64Safe.Ub.LifecycleTest.arena_uaf_witness
#print axioms A64Safe.Ub.LifecycleTest.initOk_bail_atomic
#print axioms A64Safe.Ub.LifecycleTest.bailout_init_witness
