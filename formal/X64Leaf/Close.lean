import X64Leaf.Shared
import Leaf.Live

set_option autoImplicit false

namespace X64Leaf

open Leaf.Live

def closeFn (M : Ir.Module) (f : Ir.FnId) : Except Refusal Ir.Module :=
  match Leaf.Live.closeFn M f with
  | .ok M' => .ok M'
  | .error (.body f) => .error (.ir (.missingBody f))
  | .error (.untyped i v) => .error (.block i "live" ("value without a type: " ++ toString v))
  | .error .first => .error (.fn "live" "values live into the first block or arguments that do not fit")

theorem close_live {M M' : Ir.Module} {f : Ir.FnId} (h : closeFn M f = .ok M') : Leaf.Live.closeFn M f = .ok M' := by
  unfold closeFn at h
  split at h <;> first | cases h; assumption | cases h

def CloseGoal : Prop :=
  ∀ (W : Ir.World) (M M' : Ir.Module) (f : Ir.FnId), closeFn M f = .ok M' → Closed W M M' f

theorem close_goal : CloseGoal := fun W M M' f h => Leaf.Live.close_goal W M M' f (close_live h)

theorem closed_entry {W : Ir.World} {M M' : Ir.Module} {f : Ir.FnId} (C : Closed W M M' f) {L : Layout}
    {c : A64Leaf.Code} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    (hE : EntryRelX64 M f L c args m0 a0) : EntryRelX64 M' f L c args m0 a0 := by
  obtain ⟨h, b, H⟩ := hE.head
  obtain ⟨b', hb', hp, hs⟩ := C.first b H.block
  refine ⟨⟨h, b', ?_⟩, hE.layout, hE.mem, hE.pc, hE.sp, hE.retOut, hE.fs⟩
  exact ⟨C.head.trans H.head, hb', H.variadic, H.altstack, H.hasBody, by rw [hp]; exact H.params,
    by rw [C.tab, hs]; exact H.slots, H.count, H.few, by rw [C.tab]; exact H.scalar,
    by rw [C.tab]; exact H.scalarRet, by rw [C.tab]; exact H.args⟩

theorem closed_exit {W : Ir.World} {M M' : Ir.Module} {f : Ir.FnId} (C : Closed W M M' f) {L : Layout}
    {c : A64Leaf.Code} {a0 a : X64.State} {v : Option Ir.Val} {m : Ir.Mem}
    (h : ExitRelX64 M' f L c a0 v m a) : ExitRelX64 M f L c a0 v m a := by
  refine ⟨h.pc, h.sp, h.regs, h.mem, ?_, h.fs⟩
  have hv := h.value
  rw [C.head, C.tab] at hv
  exact hv

end X64Leaf
