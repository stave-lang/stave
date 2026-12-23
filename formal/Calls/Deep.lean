import Calls.Cert

open Checked Model

namespace Calls

section DeeperCalls

open Checked.Examples (tys)

def leafBody : List Block := [⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩, ⟨.checkBounds, [.val 1, .val 2], none, none⟩], .ret none⟩]

def middleBody : List Block := [⟨[0, 1], [⟨.call, [.func 0, .val 0, .val 1], none, none⟩], .ret none⟩]

def topBody : List Block := [
  ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩, ⟨.lt, [.val 1, .val 2], some 3, none⟩], .cbr (.val 3) 1 [] 2 []⟩,
  ⟨[], [⟨.call, [.func 1, .val 0, .val 1], none, none⟩], .ret none⟩,
  ⟨[], [], .ret none⟩]

def deepModule : Module := {
  fns := [
    { params := [3, 0], ret := none, valTy := [3, 0, 0], consts := [], body := some leafBody, known := .none },
    { params := [3, 0], ret := none, valTy := [3, 0], consts := [], body := some middleBody, known := .none },
    { params := [3, 0], ret := none, valTy := [3, 0, 0, 1], consts := [], body := some topBody, known := .none }],
  types := tys,
  cell := some 9 }

def deepPlan : Plan
  | 0 => { entryChecks := [1] }
  | 1 => { entryCalls := [0] }
  | 2 => { calls := [2] }
  | _ => {}

theorem deep_leaf_has_no_check : ((apply deepModule deepPlan).fns[3]?).bind (fun f => f.body.map
    (fun bs => bs.map (fun B => B.insts.map (·.op)))) = some [[.sliceLen, .nop]] := by decide

theorem deep_middle_calls_unchecked : ((apply deepModule deepPlan).fns[4]?).bind (fun f => f.body.map
    (fun bs => bs.map (fun B => B.insts.map (·.args)))) = some [[[.func 3, .val 0, .val 1]]] := by decide

theorem deep_top_calls_unchecked : ((apply deepModule deepPlan).fns[2]?).bind (fun f => f.body.map
    (fun bs => (blockAt bs 1).insts.map (·.args))) = some [[.func 4, .val 0, .val 1]] := by decide

def planEq : E FnPlan → FnPlan → Bool
  | .ok x, y => x == y
  | .error _, _ => false

theorem planEq_spec {r : E FnPlan} {o : FnPlan} (h : planEq r o = true) : r = .ok o := by
  cases r with
  | ok x => simp only [planEq, beq_iff_eq] at h; rw [h]
  | error => simp [planEq] at h

def planErr : E FnPlan → Nat → Bool
  | .ok _, _ => false
  | .error e, k => e == k

theorem planErr_spec {r : E FnPlan} {k : Nat} (h : planErr r k = true) : r = .error k := by
  cases r with
  | ok => simp [planErr] at h
  | error e => simp only [planErr, beq_iff_eq] at h; rw [h]

def bare (g : Nat) (dom : List Nat) (e : List WEdge) (cg : List CgRow) : FnWitness :=
  { func := g, dom := dom, rm := [], rf := [], e := e, pre := [], ent := [], sf := [], post := [], pa := [], cp := [],
    cg := cg, cr := [] }

def indexRow : SumRow := ⟨TM_PARAM, 1, TM_LENPARAM, 0, W128.neg1, NONE, 0⟩

def requiresEdge : WEdge := ⟨ND_VAL, 1, 0, ND_LEN, 0, 0, W128.neg1, SRC_REQUIRES, 0, 0, 1⟩

def lengthEdge (v q : Nat) : WEdge := ⟨ND_LEN, 0, 0, ND_VAL, v, 0, W128.zero, SRC_SLICE_LEN, q, 0, 1⟩

def leafCert : FnCert := {
  w := bare 0 [0] [requiresEdge, lengthEdge 2 0] []
  inferred := [indexRow]
  inside := [⟨1, 0, 0, 2, 0, 0⟩] }

def middleCert : FnCert := {
  w := bare 1 [0] [requiresEdge] [⟨0, 1⟩]
  inferred := [indexRow]
  insideCalls := [⟨0, 0, 0, 1⟩] }

def topCert : FnCert := {
  w := bare 2 [0, 0, 0] [⟨ND_VAL, 1, 0, ND_VAL, 2, 0, W128.neg1, SRC_BRANCH, 1, 0, 1⟩,
    ⟨ND_VAL, 2, 0, ND_LEN, 0, 0, W128.zero, SRC_SLICE_LEN, 0, 0, 1⟩] [⟨0, 2⟩]
  calls := [⟨2, 0, 0, 1⟩] }

def deepCerts : List FnCert := [leafCert, middleCert, topCert]

theorem deep_leaf_cert : certPlan deepModule deepCerts leafCert = .ok (deepPlan 0) := planEq_spec (by decide)

theorem deep_middle_cert : certPlan deepModule deepCerts middleCert = .ok (deepPlan 1) := planEq_spec (by decide)

theorem deep_top_cert : certPlan deepModule deepCerts topCert = .ok (deepPlan 2) := planEq_spec (by decide)

theorem deep_certs_accepted : Accepted deepModule deepCerts deepPlan := by
  intro g
  match g with
  | 0 => exact deep_leaf_cert
  | 1 => exact deep_middle_cert
  | 2 => exact deep_top_cert
  | g + 3 => rfl

theorem deep_accepted : ∃ cs, Accepted deepModule cs deepPlan := ⟨deepCerts, deep_certs_accepted⟩

end DeeperCalls

end Calls
