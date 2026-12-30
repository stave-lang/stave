import Lean
import A64Safe.OutEnd

set_option autoImplicit false

namespace A64Safe

def Tag (_ _ : Nat) (P : Prop) : Prop := P

namespace HeapTac

theorem sub_cut {w : Nat} (x k : BitVec w) :
    ∃ r : BitVec w, x - k = r ∧ (k.toNat ≤ x.toNat ∧ r.toNat + k.toNat = x.toNat ∨ x.toNat < k.toNat ∧ r.toNat + k.toNat = x.toNat + 2 ^ w) := by
  refine ⟨_, rfl, ?_⟩
  have h1 := x.isLt
  have h2 := k.isLt
  rw [BitVec.toNat_sub]
  by_cases h : k.toNat ≤ x.toNat
  · left
    have e : 2 ^ w - k.toNat + x.toNat = (x.toNat - k.toNat) + 2 ^ w := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h1)]
    exact ⟨h, Nat.sub_add_cancel h⟩
  · right
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem add_cut {w : Nat} (x k : BitVec w) :
    ∃ r : BitVec w, x + k = r ∧ (r.toNat = x.toNat + k.toNat ∨ 2 ^ w ≤ x.toNat + k.toNat ∧ r.toNat + 2 ^ w = x.toNat + k.toNat) := by
  refine ⟨_, rfl, ?_⟩
  have h1 := x.isLt
  have h2 := k.isLt
  rw [BitVec.toNat_add]
  by_cases h : x.toNat + k.toNat < 2 ^ w
  · exact .inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem and_mid (x m j : Nat) (hj : j ≤ m) : (x &&& (2 ^ m - 2 ^ j)) + x % 2 ^ j = x % 2 ^ m := by
  have e : 2 ^ m - 2 ^ j = (2 ^ (m - j) - 1) <<< j := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel hj]
  have e2 : x &&& ((2 ^ (m - j) - 1) <<< j) = ((x % 2 ^ m) >>> j) <<< j := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    by_cases h1 : i ≥ j
    · rw [decide_eq_true h1, Bool.true_and, Bool.true_and, show j + (i - j) = i by omega, Bool.and_comm]
      congr 1
      exact decide_eq_decide.2 (by omega)
    · rw [decide_eq_false h1, Bool.false_and, Bool.false_and, Bool.and_false]
  rw [e, e2, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, ← Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 hj), Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem mask_cut {w : Nat} (x k : BitVec w) (m j : Nat) (h : k.toNat = 2 ^ m - 2 ^ j ∧ j ≤ m) :
    ∃ r : BitVec w, x &&& k = r ∧ r.toNat + x.toNat % 2 ^ j = x.toNat % 2 ^ m :=
  ⟨_, rfl, by rw [BitVec.toNat_and, h.1]; exact and_mid x.toNat m j h.2⟩

open Lean Meta Elab Tactic

def middle (w k : Nat) : Option (Nat × Nat) := Id.run do
  if k == 0 then return none
  let mut j := 0
  while k / 2 ^ j % 2 == 0 && j < w do j := j + 1
  let top := k + 2 ^ j
  if j == 0 || top != 2 ^ top.log2 || top.log2 ≥ w then return none
  return some (top.log2, j)

def maskOf (e : Expr) : MetaM (Option Expr) := do
  let (``HAnd.hAnd, #[t, _, _, _, x, k]) := e.getAppFnArgs | return none
  if !t.isAppOf ``BitVec then return none
  let some ⟨w, v⟩ ← getBitVecValue? k | return none
  let some (m, j) := middle w v.toNat | return none
  let p := mkApp2 (.const ``And []) (← mkEq (← mkAppM ``BitVec.toNat #[k]) (← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit m], ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit j]]))
    (← mkAppM ``LE.le #[mkNatLit j, mkNatLit m])
  return some (mkApp6 (.const ``mask_cut []) (t.getArg! 0) x k (mkNatLit m) (mkNatLit j) (← mkDecideProof p))

elab "heap_tag" : tactic => withMainContext do
  let g ← getMainGoal
  match (← instantiateMVars (← g.getType)).getAppFnArgs with
  | (``A64Safe.Tag, #[h, k, p]) =>
    let some h := h.nat? | throwError "no tag"
    let some k := k.nat? | throwError "no tag"
    let g ← g.change p
    g.setTag (.mkSimple s!"fact_{h}_{k}")
    replaceMainGoal [g]
  | _ => throwError "no tag"

def moved (far : Bool) (e : Expr) : MetaM (Option Expr) := do
  let (add, t, x, k) ← match e.getAppFnArgs with
    | (``HSub.hSub, #[t, _, _, _, x, k]) => pure (false, t, x, k)
    | (``HAdd.hAdd, #[t, _, _, _, x, k]) => pure (true, t, x, k)
    | _ => return none
  if !t.isAppOf ``BitVec then return none
  if (← getBitVecValue? x).isSome || (← getBitVecValue? k).isNone && (add || !far) then return none
  return some (mkApp3 (.const (if add then ``add_cut else ``sub_cut) []) (t.getArg! 0) x k)

def cutStep (hyps : Bool) : TacticM Bool := withMainContext do
  let mut es := #[← instantiateMVars (← getMainTarget)]
  if hyps then
    for d in ← getLCtx do
      if !d.isImplementationDetail then
        let t ← instantiateMVars d.type
        if ← isProp t then es := es.push t
  let r ← IO.mkRef (none : Option Expr)
  for e in es do
    if (← r.get).isSome then break
    e.forEach fun x => do
      if (← r.get).isNone && !x.hasLooseBVars && !x.hasExprMVar then
        if let some p ← moved (!hyps) x then r.set (some p)
  let some p ← r.get | return false
  let t ← inferType p
  liftMetaTactic fun g => do
    let (_, g) ← (← g.assert `cut t p).intro1P
    return [g]
  evalTactic (← `(tactic| (rename_i cut; obtain ⟨r, hr, hr'⟩ := cut; (try rw [hr] at *); clear hr)))
  return true

def cutSteps (hyps : Bool) : Nat → TacticM Unit
  | 0 => return
  | n + 1 => do if ← cutStep hyps then cutSteps hyps n

elab "heap_cuts" : tactic => cutSteps false 4

elab "heap_cuts_all" : tactic => cutSteps true 6

end HeapTac

end A64Safe
