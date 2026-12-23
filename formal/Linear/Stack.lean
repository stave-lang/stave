import Linear.Programs
import Linear.Post

open Checked Model

namespace Linear

def middleBody : List Block := [
  ⟨[0, 1, 2, 3, 4], [⟨.call, [.func 0, .val 0, .val 1, .val 2, .val 3, .val 4], none, none⟩], .ret none⟩]

def outerBody : List Block := [
  ⟨[0, 1, 2, 3], [⟨.sliceLen, [.val 0], some 4, none⟩, ⟨.add, [.val 1, .val 1], some 5, none⟩,
    ⟨.le, [.val 5, .val 4], some 6, none⟩], .cbr (.val 6) 1 [] 2 []⟩,
  ⟨[], [⟨.call, [.func 1, .val 0, .val 1, .val 1, .val 2, .val 3], none, none⟩], .ret none⟩,
  ⟨[], [], .ret none⟩]

def stackModule : Module where
  fns := [
    { params := [3, 0, 0, 0, 0], ret := none, valTy := [3, 0, 0, 0, 0, 0, 1, 1, 0], consts := [], body := some sumBody, known := .none },
    { params := [3, 0, 0, 0, 0], ret := none, valTy := [3, 0, 0, 0, 0], consts := [], body := some middleBody, known := .none },
    { params := [3, 0, 0, 0], ret := none, valTy := [3, 0, 0, 0, 0, 0, 1], consts := [], body := some outerBody, known := .none }]
  types := Checked.Examples.tys
  cell := some 9

def innerProg : Prog := ⟨stackModule, stackModule.fns[0], sumBody⟩
def middleProg : Prog := ⟨stackModule, stackModule.fns[1], middleBody⟩
def outerProg : Prog := ⟨stackModule, stackModule.fns[2], outerBody⟩

def middleCert : Cert where
  blocks := [{ inv := sumPre 0, proved := [{ place := 0, proofs := [[⟨1, 0⟩]] }] }]
  edges := []
  calls := [0]

def outerCert : Cert where
  blocks := [
    {},
    { up := some 0, inv := [⟨[(1, val 5), (-1, val 4)], 0⟩], proved := [{ place := 0, proofs := [[⟨1, 3⟩, ⟨1, 6⟩, ⟨1, 0⟩]] }] },
    {}]
  edges := [edge 0 1 [[⟨1, 6⟩]], edge 0 2 []]
  calls := [3]

def stackBook : Nat → Option (Prog × Cert) := fun g =>
  if g = 0 then some (innerProg, sumCert)
  else if g = 1 then some (middleProg, middleCert)
  else if g = 2 then some (outerProg, outerCert)
  else none

theorem inner_accepted : (acceptWith innerProg (promisesOf stackBook) sumCert).val = true := by decide

theorem middle_accepted : (acceptWith middleProg (promisesOf stackBook) middleCert).val = true := by decide

theorem outer_accepted : (acceptWith outerProg (promisesOf stackBook) outerCert).val = true := by decide

def stackPlan : Plan := fun g =>
  if g = 0 then sumCert.insideAll else if g = 1 then middleCert.insideAll else outerCert.alwaysAll

theorem stack_planOk : PlanOk stackModule (pactsOf stackBook) stackPlan := by
  intro g P hP
  match g with
  | 0 => cases hP; exact fnOk_of (inside_fnOk inner_accepted rfl (book_agreed _) rfl)
  | 1 => cases hP; exact fnOk_of (inside_fnOk middle_accepted rfl (book_agreed _) rfl)
  | 2 => cases hP; exact fnOk_of (own_fnOk outer_accepted rfl rfl (book_agreed _) rfl)
  | g + 3 => simp [progAt, stackModule] at hP

theorem stack_moves : (stackPlan 2).calls = [3] ∧ (stackPlan 1).entryCalls = [0] ∧ (stackPlan 0).entryChecks = [4] := by decide

theorem undischarged_call_refused : (acceptWith outerProg (promisesOf stackBook)
    { outerCert with blocks := outerCert.blocks.map (fun k => { k with proved := [] }) }).val = false := by decide

theorem unproved_need_refused : (acceptWith outerProg (promisesOf stackBook)
    { outerCert with blocks := outerCert.blocks.map (fun k =>
      { k with proved := k.proved.map (fun s => { s with proofs := [[⟨1, 3⟩, ⟨1, 0⟩]] }) }) }).val = false := by decide

end Linear
