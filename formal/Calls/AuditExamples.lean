import Calls.Audit
import Calls.Found

open Checked Model W128

namespace Calls.Examples

def elemLeaf : List Block := [⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩, ⟨.checkBounds, [.val 1, .val 2], none, none⟩,
  ⟨.other ADDR_ELEM, [.val 0, .val 1], none, none⟩], .ret none⟩]

def elemModule : Module := {
  fns := [
    { params := [3, 0], ret := none, valTy := [3, 0, 0], consts := [], body := some elemLeaf, known := .none },
    { params := [3, 0], ret := none, valTy := [3, 0], consts := [], body := some middleBody, known := .none },
    { params := [3, 0], ret := none, valTy := [3, 0, 0, 1], consts := [], body := some topBody, known := .none }],
  types := Checked.Examples.tys,
  cell := some 9 }

def elemFinal : Module := apply elemModule deepPlan

theorem elem_unchecked_leaf_is_a_bare_access : (elemFinal.fns[3]?).bind (fun f => f.body.map
    (fun bs => bs.map (fun B => B.insts.map (·.op)))) = some [[.sliceLen, .nop, .other ADDR_ELEM]] := by decide

def elemTopCert (g : Nat) : FnCert := {
  w := bare g [0, 0, 0] [⟨ND_VAL, 1, 0, ND_VAL, 2, 0, W128.neg1, SRC_BRANCH, 1, 0, 1⟩,
    ⟨ND_VAL, 2, 0, ND_LEN, 0, 0, W128.zero, SRC_SLICE_LEN, 0, 0, 1⟩] [⟨0, 2⟩]
  insideCalls := [⟨2, 0, 0, 1⟩] }

def elemUncheckedLeaf : FnCert := {
  w := bare 3 [0] [requiresEdge] []
  inferred := [indexRow]
  inside := [⟨2, 0, 0, 1, 0, 0⟩] }

def elemUncheckedMiddle : FnCert := {
  w := bare 4 [0] [requiresEdge] [⟨0, 1⟩]
  inferred := [indexRow]
  insideCalls := [⟨0, 0, 0, 1⟩] }

def elemCheckedLeaf : FnCert := {
  w := bare 0 [0] [⟨ND_VAL, 1, 0, ND_VAL, 2, 0, W128.neg1, SRC_CHECK, 1, 0, 1⟩,
    ⟨ND_VAL, 2, 0, ND_LEN, 0, 0, W128.zero, SRC_SLICE_LEN, 0, 0, 1⟩] []
  inside := [⟨2, 0, 0, 2, 0, 0⟩] }

def elemCerts : List FnCert :=
  [elemCheckedLeaf, { w := bare 1 [0] [] [] }, elemTopCert 2, elemUncheckedLeaf, elemUncheckedMiddle, elemTopCert 5]

theorem elem_audit_accepts : auditModule 3 elemFinal elemCerts = true := by decide +kernel

theorem elem_accesses_stay_in_bounds {F : Foreign} {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter elemFinal g ys f₀)
    (hg : g < 3) (hn : NamedConf 3 (.run f₀ [])) {tr : List Event} {f : Frame} {fs : List Frame}
    (hr : Runs (GStep 3 elemFinal F) (.run f₀ []) tr (.run f fs)) {len : Nat} {i : Int} (ha : ElemAt elemFinal f len i) :
    0 ≤ i ∧ i < len := audited_access_stays_in_bounds elem_audit_accepts h₀ hg hn hr ha

def refuses (r : E Unit) (k : Nat) : Bool :=
  match r with
  | .ok _ => false
  | .error e => k == e

theorem a_bare_access_without_a_condition_is_refused :
    refuses (auditFn 3 elemFinal elemCerts { elemUncheckedLeaf with inferred := [] }) RJ_SOURCE = true := by decide +kernel

theorem a_bare_access_nobody_lists_is_refused :
    refuses (auditFn 3 elemFinal elemCerts { elemUncheckedLeaf with inside := [] }) RJ_GOAL = true := by decide +kernel

theorem a_call_of_an_unchecked_copy_needs_its_proof :
    refuses (auditFn 3 elemFinal elemCerts { elemTopCert 2 with insideCalls := [] }) RJ_GOAL = true := by decide +kernel

def bareMiddle : Fn := {
  params := [3, 0], ret := none, valTy := [3, 0], consts := [],
  body := some [⟨[0, 1], [⟨.call, [.func 3, .val 0, .val 1], none, none⟩], .ret none⟩], known := .none }

def callsBare : Module := { elemFinal with fns := elemFinal.fns.set 1 bareMiddle }

theorem an_entry_only_call_in_the_checked_copy_is_refused :
    refuses (auditFn 3 callsBare elemCerts { w := bare 1 [0] [requiresEdge] [⟨0, 1⟩], insideCalls := [⟨0, 0, 0, 1⟩] })
      RJ_SOURCE = true := by decide +kernel

def inPlace : Plan
  | 0 => { checks := [1] }
  | _ => {}

theorem in_place_removal_breaks_the_checked_caller :
    isBoundsTrap (finish 3 deepModule 1 [.slice 3, .int 10] 3) = true ∧
    isAnswer (finish 3 (apply deepModule inPlace) 1 [.slice 3, .int 10] 6) = true := by decide

theorem in_place_removal_is_refused : auditModule 3 (apply elemModule inPlace)
    [{ elemUncheckedLeaf with w := bare 0 [0] [requiresEdge] [] }, { w := bare 1 [0] [] [] }, elemTopCert 2,
     elemUncheckedLeaf, { w := bare 4 [0] [] [] }, elemTopCert 5] = false := by decide +kernel

end Calls.Examples
