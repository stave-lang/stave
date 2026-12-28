import A64Leaf.Agg
import Leaf.SlotSeat

set_option autoImplicit false

namespace A64Leaf.Slot

open Leaf (spotsOk)
open Leaf.SlotFn (slotFn lead seat)
open Leaf.Seat (seatAll holesOf movedAll)

def seatAt (locals : Nat) : Place → Option (Nat × Nat)
  | .slotSp off n => if off < locals then some (locals - off, n) else none
  | .slotFp off n => if off < 0 then some (off.natAbs, n) else none
  | _ => none

def savedAt (hint : FnHint) : List Nat := hint.saved.map (·.fpOff.natAbs)

def holed (hint : FnHint) (vs : List Ir.Vid) (ls : List Ir.Lay) (os : List Nat) : FnHint :=
  { hint with
    frame := { hint.frame with holes := holesOf hint.frame.locals ls os }
    locs := movedAll (seatAt hint.frame.locals) hint.frame.locals vs ls os hint.locs }

def slotsBy (core : Ir.Module → FnHint → Except Refusal Unit) (M : Ir.Module) (hint : FnHint) (f : Ir.FnId) :
    Except Refusal Unit :=
  match misplaced (bodyOf M f) hint.blocks with
  | some e => .error e
  | none =>
    match slotFn M f with
    | none => .error (.hasFrame "a slot without a thin address, a jump to the first block or an operation that does not split")
    | some (M1, b) =>
      match seatAll (seatAt hint.frame.locals) hint.locs ((lead b).map (seat · |>.1)) (Ir.slotLays M.tab.types b) with
      | none => .error (.hasFrame "the map has no place for a slot")
      | some os =>
        if !hint.frameless && hint.frame.holes.isEmpty && spotsOk hint.frame.locals (savedAt hint) (Ir.slotLays M.tab.types b) os then
          core M1 (holed hint ((lead b).map (seat · |>.1)) (Ir.slotLays M.tab.types b) os)
        else .error (.hasFrame "a slot outside the frame, on another slot or on a saved register")

def checkSlots (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit := slotsBy (fun M1 h => Agg.checkPlain cfg M1 c h tenv f) M hint f

def checkFn (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  match Agg.checkAll cfg M c hint tenv f with
  | .ok () => .ok ()
  | .error e => if ((M.block? f 0).map lead).any (!·.isEmpty) then checkSlots cfg M c hint tenv f else .error e

theorem checkFn_ok {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkFn cfg M c hint tenv f = .ok ()) :
    Agg.checkAll cfg M c hint tenv f = .ok () ∨ checkSlots cfg M c hint tenv f = .ok () := by
  unfold checkFn at h
  split at h
  · rename_i hk; exact .inl hk
  · split at h
    · exact .inr h
    · cases h

def frameSize (hint : FnHint) : Nat := hint.frameMode.totalSize

end A64Leaf.Slot
