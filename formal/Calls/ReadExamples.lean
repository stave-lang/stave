import Calls.Recursion
import Calls.ValueExamples

open Checked Model

namespace Calls.Examples

def cutBody : List Block := [
  ⟨[0, 1], [⟨.gt, [.val 0, .val 1], some 2, none⟩], .cbr (.val 2) 1 [] 2 []⟩,
  ⟨[], [], .ret (some (.const 0))⟩,
  ⟨[], [], .ret (some (.val 0))⟩]

def readBody : List Block := [
  ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩, ⟨.call, [.func 0, .val 1, .val 2], some 3, none⟩,
    ⟨.gt, [.val 3, .const 0], some 4, none⟩], .cbr (.val 4) 1 [] 2 []⟩,
  ⟨[], [⟨.sub, [.val 3, .const 1], some 5, none⟩, ⟨.checkBounds, [.val 5, .val 2], none, none⟩], .ret none⟩,
  ⟨[], [], .ret none⟩]

def readModule : Module := {
  fns := [
    { params := [0, 0], ret := some 0, valTy := [0, 0, 1], consts := [.int W128.zero], body := some cutBody, known := .none },
    { params := [3, 0], ret := none, valTy := [3, 0, 0, 0, 1, 0], consts := [.int W128.zero, .int W128.one],
      body := some readBody, known := .none }],
  types := Checked.Examples.tys,
  cell := some 9 }

def cutCert : FnCert := {
  w := { bare 0 [0, 0, 0] [⟨ND_ZERO, 0, 0, ND_VAL, 1, 0, W128.zero, SRC_RANGE, 1, 0, 1⟩,
      ⟨ND_VAL, 0, 0, ND_VAL, 1, 0, W128.zero, SRC_BRANCH, 2, 0, 1⟩] [] with
    post := [⟨TM_RESULT, 0, TM_PARAM, 1, W128.zero, NONE, 0⟩]
    pa := [⟨0, 1, 0, 1⟩, ⟨0, 2, 1, 1⟩] } }

def readCert : FnCert := {
  w := { bare 1 [0, 0, 0] [⟨ND_VAL, 5, 0, ND_VAL, 3, 0, W128.neg1, SRC_ARITH, 3, 0, 1⟩,
      ⟨ND_VAL, 3, 0, ND_VAL, 2, 0, W128.zero, SRC_ENSURES, 1, 0, 1⟩] [] with
    rm := [⟨4, 0, 0, 2, 0, 0⟩] } }

def readPlan : Plan
  | 1 => { checks := [4] }
  | _ => {}

theorem a_constant_return_keeps_the_promise : AcceptedWith readModule [cutCert, readCert] readPlan := by
  intro g
  match g with
  | 0 => exact planEq_spec (by decide)
  | 1 => exact planEq_spec (by decide)
  | g + 2 => rfl

theorem read_lockstep (F : Foreign) {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter readModule g ys f₀)
    (hn : NamedConf 2 (.run f₀ [])) :
    Lockstep 2 (GStep 2 readModule (tested (pactWith readModule [cutCert, readCert]) F))
      (GStep 2 (apply readModule readPlan) (tested (pactWith readModule [cutCert, readCert]) F)) (.run f₀ []) (.run f₀ []) :=
  tested_with_lockstep F a_constant_return_keeps_the_promise (closed_of (by decide)) (wellFormed_of (by decide)) h₀ hn

end Calls.Examples
