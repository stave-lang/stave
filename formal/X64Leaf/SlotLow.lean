import X64Leaf.SlotCheck
import X64Leaf.Low

set_option autoImplicit false

namespace X64Leaf.Slot

open A64Leaf (Code TrapEnv CheckConfig Place)
open Leaf.SlotFn (lead)

def slotHead (M : Ir.Module) (f : Ir.FnId) : Bool :=
  (M.head? f).all fun h => Leaf.Agg.flatArgs M.tab.types h && !Leaf.Agg.hidden M.tab.types 17 h

def lowCore (cfg : CheckConfig) (r : Array Nat) (c : Code) (tenv : TrapEnv) (f : Ir.FnId) (M1 : Ir.Module) (h : A64Leaf.FnHint) :
    Except Refusal Unit :=
  if slotHead M1 f then Low.checkLow cfg M1 r c h tenv f else .error (.fn "slots" "a value of this shape beside a slot")

def checkSlotsLow (cfg : CheckConfig) (M : Ir.Module) (r : Array Nat) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit := slotsBy (lowCore cfg r c tenv f) M hint f

def checkLowFn (cfg : CheckConfig) (M : Ir.Module) (rs : Option (Array Nat)) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv)
    (f : Ir.FnId) : Except Refusal Unit :=
  match Low.checkMore cfg M rs c hint tenv f with
  | .ok () => .ok ()
  | .error e =>
    if ((M.block? f 0).map lead).any (!·.isEmpty) then
      match checkSlots cfg M c hint tenv f, rs with
      | .ok (), _ => .ok ()
      | .error e, none => .error e
      | .error _, some r => checkSlotsLow cfg M r c hint tenv f
    else .error e

theorem checkLowFn_ok {cfg : CheckConfig} {M : Ir.Module} {rs : Option (Array Nat)} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} (h : checkLowFn cfg M rs c hint tenv f = .ok ()) :
    Low.checkMore cfg M rs c hint tenv f = .ok () ∨ checkSlots cfg M c hint tenv f = .ok () ∨
      ∃ r, rs = some r ∧ checkSlotsLow cfg M r c hint tenv f = .ok () := by
  unfold checkLowFn at h
  split at h
  · rename_i hk; exact .inl hk
  · split at h
    · split at h
      · exact .inr (.inl ‹_›)
      · cases h
      · exact .inr (.inr ⟨_, rfl, h⟩)
    · cases h

end X64Leaf.Slot
