import Checked.Examples
import Checked.Fits

namespace Checked.Examples

open Checked

def addI : Inst := ⟨.add, [.val 1, .const 0], some 4, none⟩
def bsSum : List Block := bodyB [addI] []
def fnSum (bs : List Block) (c : UInt64) : Fn := ⟨[3, 0], none, [3, 0, 0, 1, 0], [.int ⟨0, c⟩], some bs, .none⟩
def MSum : Module := ⟨[fnSum bsSum 1], tys, some 9⟩
def MSumTwo : Module := ⟨[fnSum bsSum 2], tys, some 9⟩
def MSumElse : Module := ⟨[fnSum (bodyB [] [addI]) 1], tys, some 9⟩

def wSum : FnWitness := ⟨0, [0, 0, 0], [], [],
  [⟨ND_VAL, 1, 0, ND_VAL, 2, 0, W128.neg1, SRC_BRANCH, 1, 0, 1⟩,
   ⟨ND_VAL, 2, 0, NZERO.k, NZERO.a, NZERO.b, ⟨0, W128.ONES⟩, SRC_RANGE, 2, 0, 1⟩,
   ⟨NZERO.k, NZERO.a, NZERO.b, ND_VAL, 1, 0, W128.zero, SRC_RANGE, 1, 0, 1⟩], [], [], [], [], [], [], [], []⟩

def rowSum : FitRow := ⟨2, W128.one, W128.one, [(0, 2), (0, 0), (2, 1), (0, 0)]⟩

def fitEq (r : E Unit) (k : Option Nat) : Bool :=
  match r, k with
  | .ok _, none => true
  | .error e, some j => e == j
  | _, _ => false

theorem fitEq_ok {r : E Unit} (h : fitEq r none = true) : r = .ok () := by
  cases r with
  | ok u => rfl
  | error => simp [fitEq] at h

theorem sum_accepted : checkFitRow MSum wSum .add rowSum none = .ok () := fitEq_ok (by decide)

theorem bsSum_wf : WF bsSum := wf_of_wf0 (by decide)

theorem sum_never (C : CallRel) {args : List Val} {σ0 : Env} (h0 : Init ⟨MSum, fnSum bsSum 1, bsSum⟩ args σ0)
    {b j : Nat} {I : Inst} {σ : Env} {xs : List Val} (hq : (flat bsSum)[2]? = some (b, j, I))
    (hr : Reach ⟨MSum, fnSum bsSum 1, bsSum⟩ C σ0 (.run b j σ)) (hxs : evalArgs (fnSum bsSum 1) σ I.args = some xs)
    (k : StaveCore.Trap) : instSem MSum (fnSum bsSum 1) I xs ≠ .trap k :=
  checkFitRow_never sum_accepted rfl rfl bsSum_wf
    (fun b j I h => by have e : (flat bsSum)[2]? = some (1, 0, addI) := by decide
                       rw [show rowSum.inst = 2 from rfl, e] at h; cases h; rfl) C h0 hq hr hxs k

theorem sum_of_two_refused :
    fitEq (checkFitRow MSumTwo wSum .add { rowSum with u := ⟨0, 2⟩, v := ⟨0, 2⟩ } none) (some RJ_WEAK) = true := by decide

theorem sum_in_the_other_arm_refused : fitEq (checkFitRow MSumElse wSum .add rowSum none) (some RJ_REGION) = true := by
  decide

theorem sum_without_a_chain_refused :
    fitEq (checkFitRow MSum wSum .add { rowSum with spans := [(0, 1), (0, 0), (2, 1), (0, 0)] } none) (some RJ_CHAIN) = true := by
  decide

theorem sum_with_another_claim_refused :
    fitEq (checkFitRow MSum wSum .add { rowSum with v := W128.zero } none) (some RJ_WEAK) = true := by decide

end Checked.Examples
