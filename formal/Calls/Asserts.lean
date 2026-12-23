import Calls.Recursion

open Checked Model

namespace Calls.Examples

def assertBody (t : Term) : List Block := [
  ⟨[0], [], .cbr (.val 0) 1 [] 2 []⟩,
  ⟨[], [], .ret none⟩,
  ⟨[], [⟨.call, [.func 1], none, none⟩], t⟩]

def assertUser : List Block := [
  ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩, ⟨.lt, [.val 1, .val 2], some 3, none⟩,
    ⟨.call, [.func 0, .val 3], none, none⟩, ⟨.checkBounds, [.val 1, .val 2], none, none⟩], .ret none⟩]

def assertModule (t : Term) : Module := {
  fns := [
    { params := [1], ret := none, valTy := [1], consts := [], body := some (assertBody t), known := .none },
    { params := [], ret := none, valTy := [], consts := [], body := none, known := .other },
    { params := [3, 0], ret := none, valTy := [3, 0, 0, 1], consts := [], body := some assertUser, known := .none }],
  types := Checked.Examples.tys,
  cell := some 9 }

def assertUserCert : FnCert := {
  w := { bare 2 [0] [⟨ND_VAL, 1, 0, ND_VAL, 2, 0, W128.neg1, SRC_ASSERT, 2, 0, 1⟩] [] with rm := [⟨3, 0, 0, 1, 0, 0⟩] } }

def assertCerts : List FnCert := [{ w := bare 0 [0, 0, 0] [] [] }, assertUserCert]

def assertPlan : Plan
  | 2 => { checks := [3] }
  | _ => {}

theorem assert_accepted : AcceptedWith (assertModule .unreachable) assertCerts assertPlan := by
  intro g
  match g with
  | 0 => exact planEq_spec (by decide)
  | 1 => rfl
  | 2 => exact planEq_spec (by decide)
  | g + 3 => rfl

theorem an_assert_that_goes_on_is_refused :
    certPlanWith (assertModule (.ret none)) assertCerts assertUserCert = .error RJ_SOURCE := planErr_spec (by decide)

theorem assert_same_results (F : Foreign) {g : Nat} {ys : List Val} {f₀ : Frame}
    (h₀ : Enter (assertModule .unreachable) g ys f₀) (hn : NamedConf 3 (.run f₀ [])) (tr : List Event) :
    (∀ v, MReach 3 (assertModule .unreachable) F (.run f₀ []) tr (.ret v []) ↔
      MReach 3 (apply (assertModule .unreachable) assertPlan) F (.run f₀ []) tr (.ret v [])) ∧
    (∀ k, MReach 3 (assertModule .unreachable) F (.run f₀ []) tr (.trap k) ↔
      MReach 3 (apply (assertModule .unreachable) assertPlan) F (.run f₀ []) tr (.trap k)) := by
  refine accepted_with_same_results assert_accepted (closed_of (by decide)) (wellFormed_of (by decide)) ?_ h₀ hn tr
  intro g ys v hP _
  match g with
  | 0 => cases hP
  | 1 => trivial
  | 2 => cases hP
  | g + 3 => trivial

theorem assert_run : ∃ f₀, Enter (assertModule .unreachable) 2 [.slice 5, .int 2] f₀ ∧ NamedConf 3 (.run f₀ []) ∧
    MReach 3 (assertModule .unreachable) silent (.run f₀ []) [] (.ret none []) :=
  finish_sound (k := 8) (isAnswer_spec (by decide))

end Calls.Examples
