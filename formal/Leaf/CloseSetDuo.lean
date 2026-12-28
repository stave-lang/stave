import Leaf.CloseDuoA64
import Leaf.CloseStart

set_option autoImplicit false

namespace Leaf.CloseA.Duo

open Ir (World Mem FnId)
open A64Leaf (FnHint)
open Leaf.A Leaf.CloseSet
open Leaf.DuoA (duo code hint)

def hints : FnId → Option FnHint
  | 0 => some { hint 0 with textLo := 0, textHi := 92, vaddr := 0x401000#64 }
  | 1 => some { hint 1 with textLo := 96, textHi := 168, vaddr := 0x401060#64 }
  | _ => none

def linked : Linked where
  M := duo
  code := code
  hints := hints
  cfg := {}
  traps := {}
  whole := false
  wholeOk := fun h => nomatch h
  fits := by decide +kernel
  named := rfl

def item : FnId → Item
  | 0 => ⟨.calls, [0], 32, 32, 0⟩
  | _ => ⟨.calls, [0], 48, 48, 0⟩

theorem accepted {f : FnId} (hf : f = 0 ∨ f = 1) : accept linked f = .ok (item f) := by
  have h : ∀ f, f = 0 ∨ f = 1 → (match accept linked f with | .ok i => decide (i = item f) | .error _ => false) = true := by
    intro f hf
    rcases hf with rfl | rfl <;> decide +kernel
  have h := h f hf
  revert h
  cases accept linked f with
  | error e => exact fun h => nomatch h
  | ok i => exact fun h => congrArg _ (of_decide_eq_true h)

theorem rows_eq {names : List FnId} (h : ∀ f ∈ names, f = 0 ∨ f = 1) :
    rowsOf (acceptAll (accept linked) names) = names.map fun f => (f, item f) := by
  induction names with
  | nil => rfl
  | cons f l ih =>
    have h1 := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    have h2 : (Task.spawn fun _ => accept linked f).get = .ok (item f) := accepted (h f List.mem_cons_self)
    unfold rowsOf acceptAll at h1 ⊢
    simp only [List.map_cons, List.filterMap_cons, h2]
    rw [h1]

theorem row_in {gs names : List FnId} (h : ∀ f ∈ names, f = 0 ∨ f = 1) {f : FnId} {i : Item} (hr : (f, i) ∈ (closed linked gs names).rows) :
    f ∈ names ∧ i = item f := by
  have h1 := close_rows hr
  rw [rows_eq h] at h1
  obtain ⟨g, h2, h3⟩ := List.mem_map.mp h1
  cases h3
  exact ⟨h2, rfl⟩

theorem calls_down {f : FnId} (h : f = 0 ∨ f = 1) {g : FnId} (hg : g ∈ (item f).calls) : g = 0 := by
  rcases h with rfl | rfl <;> exact List.mem_singleton.mp hg

theorem both : ∀ f ∈ [0, 1], f = 0 ∨ f = 1 := by simp

theorem both_closed {f : FnId} (hf : f = 0 ∨ f = 1) : (f, item f) ∈ (closed linked [] [0, 1]).rows := by
  refine close_largest (T := fun r => ∃ f, (f = 0 ∨ f = 1) ∧ r = (f, item f)) (fun r hr => ?_) (fun r hr g hg => ?_) _ ⟨f, hf, rfl⟩
  · obtain ⟨g, hg, rfl⟩ := hr
    rw [rows_eq both]
    exact List.mem_map.mpr ⟨g, by rcases hg with rfl | rfl <;> simp, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := hr
    exact .inr ⟨(0, item 0), ⟨0, .inl rfl, rfl⟩, (calls_down hk hg).symm⟩

theorem both_alone : (closed linked [] [0, 1]).asked = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ h => nomatch asked_given h

theorem caller_open : (closed linked [] [1]).rows = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun r h => ?_
  obtain ⟨f, i⟩ := r
  obtain ⟨h1, rfl⟩ := row_in (by simp) h
  cases List.mem_singleton.mp h1
  rcases close_closed h (show 0 ∈ (item 1).calls from List.mem_singleton_self _) with ⟨⟨k, j⟩, h2, h3⟩ | h2
  · have h4 := (row_in (by simp) h2).1
    have h3 : k = 0 := h3
    rw [h3] at h4
    exact absurd (List.mem_singleton.mp h4) (by decide)
  · exact nomatch asked_given h2

theorem caller_given : (1, item 1) ∈ (closed linked [0] [1]).rows := by
  have h0 : usable linked 0 = true := by decide +kernel
  refine close_largest (T := fun r => r = (1, item 1)) (fun r hr => ?_) (fun r hr g hg => ?_) _ rfl
  · subst hr
    rw [rows_eq (by simp)]
    exact List.mem_singleton_self _
  · subst hr
    rw [calls_down (.inr rfl) hg]
    exact .inl (List.mem_filter.mpr ⟨List.mem_singleton_self _, h0⟩)

theorem duo_stack {lo hi guard : Nat} (h1 : 8256 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64) (h4 : 0x402000 + guard ≤ lo) (h5 : lo % 16 = 0) :
    Stack linked lo hi guard := by
  have h6 : linked.code.base.toNat = 0x401000 := by decide +kernel
  have h7 : linked.code.size = 168 := by decide +kernel
  exact ⟨h1, h2, h5, h3, by rw [h6, h7]; omega⟩

theorem duo_meets {lo hi guard : Nat} (S : Stack linked lo hi guard) {W : World} {f : FnId} (hf : f = 0 ∨ f = 1) :
    Meets (contract (prog linked lo hi guard) duo) W duo f :=
  set_alone S both_alone _ (both_closed hf)

end Leaf.CloseA.Duo
