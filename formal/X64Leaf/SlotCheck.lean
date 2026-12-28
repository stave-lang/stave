import X64Leaf.Agg
import Leaf.SlotSeat

set_option autoImplicit false

namespace X64Leaf.Slot

open A64Leaf (Code TrapEnv CheckConfig Place)
open Leaf (spotsOk)
open Leaf.SlotFn (slotFn lead seat)
open Leaf.Seat (seatAll holesOf movedAll)

def seatAt (locals : Nat) : Place → Option (Nat × Nat)
  | .slotSp off n => if off < locals then some (locals - off, n) else none
  | .slotFp off n => if off < 0 then some (off.natAbs, n) else none
  | _ => none

def savedAt (hint : A64Leaf.FnHint) : List Nat := (frameOfHint hint).saved.map (·.2)

def holed (hint : A64Leaf.FnHint) (vs : List Ir.Vid) (ls : List Ir.Lay) (os : List Nat) : A64Leaf.FnHint :=
  { hint with
    frame := { hint.frame with holes := holesOf (16 + hint.frame.locals) ls os }
    locs := movedAll (seatAt hint.frame.locals) (16 + hint.frame.locals) vs ls os hint.locs }

def slotsBy (core : Ir.Module → A64Leaf.FnHint → Except Refusal Unit) (M : Ir.Module) (hint : A64Leaf.FnHint) (f : Ir.FnId) :
    Except Refusal Unit :=
  match slotFn M f with
  | none => .error (.fn "slots" "a slot without a thin address, a jump to the first block or an operation that does not split")
  | some (M1, b) =>
    match seatAll (seatAt hint.frame.locals) hint.locs ((lead b).map (seat · |>.1)) (Ir.slotLays M.tab.types b) with
    | none => .error (.fn "slots" "the map has no place for a slot")
    | some os =>
      if hint.frame.holes.isEmpty && spotsOk hint.frame.locals (savedAt hint) (Ir.slotLays M.tab.types b) os &&
          (frameOfHint (holed hint ((lead b).map (seat · |>.1)) (Ir.slotLays M.tab.types b) os)).ok then
        core M1 (holed hint ((lead b).map (seat · |>.1)) (Ir.slotLays M.tab.types b) os)
      else .error (.fn "slots" "a slot outside the frame, on another slot or on a saved register")

def checkSlots (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit := slotsBy (fun M1 h => Agg.checkPlain cfg M1 c h tenv f) M hint f

def checkFn (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  match Agg.checkAll cfg M c hint tenv f with
  | .ok () => .ok ()
  | .error e => if ((M.block? f 0).map lead).any (!·.isEmpty) then checkSlots cfg M c hint tenv f else .error e

theorem checkFn_ok {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkFn cfg M c hint tenv f = .ok ()) :
    Agg.checkAll cfg M c hint tenv f = .ok () ∨ checkSlots cfg M c hint tenv f = .ok () := by
  unfold checkFn at h
  split at h
  · rename_i hk; exact .inl hk
  · split at h
    · exact .inr h
    · cases h

def frameSize (hint : A64Leaf.FnHint) : Nat := 24 + (frameOfHint hint).locals

end X64Leaf.Slot
