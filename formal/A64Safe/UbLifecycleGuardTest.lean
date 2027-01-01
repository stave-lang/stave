import A64Safe.UbBailGuard
import A64Safe.UbEscapeGhost

set_option autoImplicit false
set_option maxRecDepth 100000

namespace A64Safe.Ub.LifecycleGuardTest

open A64 A64Run A64Safe.Ub

private def nop : BitVec 32 := 0xd503201f#32
private def ret : BitVec 32 := 0xd65f03c0#32

private def payloadFirstSlots : List Slot :=
  [.page 8#5 0, .addLo 8#5 8#5 0, .word 0xaa0803f4#32,
   .word 0xd2800029#32, .word 0xf9000689#32, .call 0,
   .word 0xf9000289#32, .word ret]

private def guardFirstBadSlots : List Slot :=
  [.page 8#5 0, .addLo 8#5 8#5 0, .word 0xaa0803f4#32,
   .word 0xd2800029#32, .word 0xf9000289#32, .call 0,
   .word 0xf9000689#32, .word ret]

private def guardCfg (code : List Slot) : Cfg :=
  { code := code, D := 32 }

private def guardSpecs : List GuardSpec := [⟨0, 16, 0, 8⟩]

private def bailGuardOk (code : List Slot) (bailPc : Nat) : Bool :=
  let c := guardCfg code
  checkG c (GbG.init guardSpecs) [] (bailGuardChk [bailPc]) (nextABG c guardSpecs) (fun a b => a == b) 50

example : bailGuardOk guardFirstBadSlots 5 = false := by kernel_rfl
example : bailGuardOk payloadFirstSlots 5 = true := by kernel_rfl

theorem payloadFirst_guard_atomic {W : World} (h : Starts (guardCfg payloadFirstSlots) W)
    (hD : Disj W 32 (guardSpecs.map fun s => (s.k, s.n))) {t : State} {g : Bp}
    (hg : GoesG (guardCfg payloadFirstSlots) W Bp.empty nextB t g) :
    BailGuardAtomic W guardSpecs [5] t g :=
  bail_guard_atomic h guardSpecs hD (fun j hj => by simp at hj; subst hj; decide)
    (fuel := 50) (inv := []) (chk := bailGuardChk [5])
    (by kernel_rfl) (fun _ _ _ hk => hk) hg

private def tempStoreOkSlots : List Slot :=
  [.call 0, .page 8#5 0, .addLo 8#5 8#5 0,
   .word 0xf9000100#32, .word nop, .word 0xd2800009#32, .word 0xf9000109#32, .word ret]

private def tempStoreBadSlots : List Slot :=
  [.call 0, .page 8#5 0, .addLo 8#5 8#5 0,
   .word 0xf9000100#32, .call 1, .word 0xd2800009#32, .word 0xf9000109#32, .word ret]

private def escapeCfg (code : List Slot) : Cfg :=
  { code := code, D := 32, al := [(4 * 100000, 16, 0)], news := [(0, 100000)] }

private def escapeBanned : List Root := [symR 100000]
private def escapeOs : List (Root × Int × Int) := [(.num, 0, 0), (.sp, -32, 0)]
private def escapeSlots : List SlotSpec := [(0, 0)]

private def escapeGhostOk (code : List Slot) (bails : List Nat) : Bool :=
  let c := escapeCfg code
  checkG c (Eb.init escapeSlots) [] (cleanChk bails c)
    (nextAE c escapeBanned escapeOs escapeSlots) (fun a b => a == b) 50

example : escapeGhostOk tempStoreBadSlots [4] = false := by kernel_rfl
example : escapeGhostOk tempStoreOkSlots [] = true := by kernel_rfl

theorem tempStore_clean {W : World} (h : Starts (escapeCfg tempStoreOkSlots) W)
    (hD : DisjSlot W 32 escapeSlots) {t : State} {e : Ep}
    (hg : GoesG (escapeCfg tempStoreOkSlots) W Ep.empty (nextE W escapeBanned escapeOs) t e) :
    CleanAtExitOrBail W escapeSlots [] (escapeCfg tempStoreOkSlots) t e :=
  clean_at_exit_or_bail h escapeBanned escapeOs escapeSlots hD (fun _ hj => by cases hj)
    (fuel := 50) (inv := []) (chk := cleanChk [] (escapeCfg tempStoreOkSlots))
    (by kernel_rfl) (fun _ _ _ hk => hk) hg

end A64Safe.Ub.LifecycleGuardTest

#print axioms A64Safe.Ub.LifecycleGuardTest.payloadFirst_guard_atomic
#print axioms A64Safe.Ub.LifecycleGuardTest.tempStore_clean
