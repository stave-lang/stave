import WasmLeaf.CloseSet

set_option autoImplicit false

namespace WasmLeaf

open Ir (World FnId)

abbrev Answer := FnId → Except String (List FnId)

abbrev Table := Array (Except String (List FnId))

def Answer.table (c : Answer) (size : Nat) : Table := (Array.range size).map c

def Table.calls (t : Table) : Array (Array FnId) := t.map fun r => match r with | .ok gs => gs.toArray | .error _ => #[]

def Table.yes (t : Table) : Array Bool := t.map fun r => match r with | .ok _ => true | .error _ => false

structure Closed where
  calls : Array (Array FnId)
  yes : Array Bool
  shut : Array Bool

def Closed.of (calls : Array (Array FnId)) (yes : Array Bool) : Closed :=
  let shut := (keep calls (.replicate yes.size false) (yes.size + 1) yes).mapIdx fun f b => b && yes.getD f false
  ⟨calls, yes, if closedIn calls shut (.replicate yes.size false) then shut else .replicate yes.size false⟩

def Table.closed (t : Table) : Closed := .of t.calls t.yes

theorem table_at {c : Answer} {size f : Nat} (hf : f < size) : (c.table size)[f]? = some (c f) := by
  unfold Answer.table
  rw [Array.getElem?_map, Array.getElem?_range, ite_eq_left hf]
  rfl

theorem getD_replicate (n f : Nat) : (Array.replicate n false).getD f false = false := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem yes_ok {c : Answer} {size f : Nat} (h : (c.table size).yes.getD f false = true) : f < size ∧ ∃ gs, c f = .ok gs := by
  unfold Table.yes at h
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map] at h
  by_cases hf : f < size
  · rw [table_at hf] at h
    refine ⟨hf, ?_⟩
    cases hc : c f with
    | ok gs => exact ⟨gs, rfl⟩
    | error e => simp [hc] at h
  · rw [Array.getElem?_eq_none (by unfold Answer.table; rw [Array.size_map, Array.size_range]; omega)] at h
    simp at h

theorem calls_ok {c : Answer} {size f : Nat} {gs : List FnId} (hf : f < size) (hc : c f = .ok gs) :
    listed (c.table size).calls f = gs := by
  unfold listed Table.calls
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, table_at hf]
  simp [hc]

theorem closed_yes {calls : Array (Array FnId)} {yes : Array Bool} {f : FnId}
    (h : (Closed.of calls yes).shut.getD f false = true) :
    yes.getD f false = true ∧ closedIn calls (Closed.of calls yes).shut (.replicate yes.size false) = true := by
  have h0 := h
  unfold Closed.of at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hk
    rw [ite_eq_left hk]
    refine ⟨?_, hk⟩
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx] at h
    cases hq : (keep calls (.replicate yes.size false) (yes.size + 1) yes)[f]? with
    | none => simp [hq] at h
    | some b =>
      rw [hq] at h
      simp only [Option.map_some, Option.getD_some, Bool.and_eq_true] at h
      exact h.2
  · rw [getD_replicate] at h
    cases h

theorem closed_all {n size : Nat} {P : Prog} {W : World} {M : Ir.Module} {H : Type} {host : Host H} {c : Answer}
    (sound : ∀ f gs, c f = .ok gs → GoalAt n P W M (fun _ => gs) f) {f : FnId}
    (h : (c.table size).closed.shut.getD f false = true) : Meets P host W M f := by
  refine closed_meets (n := n) (calls := (c.table size).calls) (closed_yes h).2 (fun g hg => ?_) (fun g hg => ?_) f h
  · rw [getD_replicate] at hg; cases hg
  · obtain ⟨hz, gs, hc⟩ := yes_ok (closed_yes hg).1
    exact GoalAt.more (fun x hx => by rw [calls_ok hz hc]; exact hx) (sound g gs hc)

end WasmLeaf
