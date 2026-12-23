import Calls.Fine

open Checked Model W128

namespace Calls

def edgeOf (sk sa : Nat) (t : Triple) : WEdge := ⟨t.1.k, t.1.a, t.1.b, t.2.1.k, t.2.1.a, t.2.1.b, t.2.2, sk, sa, 0, 1⟩

def statedBy (cx : Cx) (w : FnWitness) (blk inst sk sa : Nat) : List WEdge :=
  match cx.stated w ⟨0, 0, 0, 0, 0, 0, zero, sk, sa, 0, 1⟩ blk inst with
  | .ok st => st.map (edgeOf sk sa)
  | .error _ => []

def sources (cx : Cx) (w : FnWitness) (blk inst : Nat) : List WEdge :=
  (List.range w.pre.length).flatMap (statedBy cx w blk inst SRC_REQUIRES) ++
  (List.range cx.nb).flatMap (statedBy cx w blk inst SRC_BRANCH) ++
  (List.range cx.ni).flatMap (fun q => [SRC_CHECK, SRC_ARITH, SRC_SLICE_LEN, SRC_SLICE_MAKE, SRC_SUB_SAT, SRC_BITS, SRC_CAST].flatMap
    (fun sk => statedBy cx w blk inst sk q)) ++
  (List.range cx.nv).flatMap (statedBy cx w blk inst SRC_RANGE)

def chain (es : List WEdge) (w : Int) : Nat → Node → Node → Int → Option (List WEdge)
  | 0, a, b, sum => if a == b && decide (sum ≤ w) then some [] else none
  | n + 1, a, b, sum =>
    if a == b && decide (sum ≤ w) then some []
    else es.findSome? (fun e => if e.frm == a then (chain es w n e.to b (sum + e.w.toInt)).map (e :: ·) else none)

def solve (cx : Cx) (w : FnWitness) (blk inst : Nat) (g : Goal) : Option (List WEdge) :=
  chain (sources cx w blk inst) g.w.toInt 4 g.a g.b 0

def solveAll (cx : Cx) (w : FnWitness) (blk inst : Nat) : List Goal → Option (List (List WEdge))
  | [] => some []
  | g :: gs => (solve cx w blk inst g).bind (fun es => (solveAll cx w blk inst gs).map (es :: ·))

def equalTo (cx : Cx) (v : Nat) (I : Inst) : Option (Node × W128) :=
  let pick := fun (r : E (List Triple)) => match r with
    | .ok st => (st.find? (fun t => t.1 == nodeVal v)).map (fun t => (t.2.1, t.2.2))
    | .error _ => none
  match pick (cx.stArith v I) with
  | some x => some x
  | none => match pick (cx.stSliceLen v I) with
    | some x => some x
    | none => pick (cx.stCast v I)

def paramTerm (cx : Cx) : Nat → Node → Option (Nat × Nat × W128)
  | 0, _ => none
  | n + 1, nd =>
    if nd.k == ND_ZERO then some (TM_ZERO, 0, zero)
    else match (blockAt cx.bs 0).params.findIdx? (· == nd.a) with
      | some i => if nd.k == ND_VAL then some (TM_PARAM, i, zero) else if nd.k == ND_LEN then some (TM_LENPARAM, i, zero) else none
      | none =>
        if nd.k == ND_VAL then
          ((cx.defInst nd.a).bind cx.instAt).bind (fun I => (equalTo cx nd.a I).bind (fun x =>
            (paramTerm cx n x.1).map (fun t => (t.1, t.2.1, addRaw t.2.2 x.2))))
        else none

def rowOf (cx : Cx) (g : Goal) : List SumRow :=
  match paramTerm cx 4 g.a, paramTerm cx 4 g.b with
  | some (ak, ai, oa), some (bk, bi, ob) =>
    if ak == bk && ai == bi then [] else [⟨ak, ai, bk, bi, addRaw (subRaw g.w oa) ob, NONE, 0⟩]
  | _, _ => []

def addRow (r : SumRow) : List SumRow → List SumRow
  | [] => [r]
  | s :: rest =>
    if s.ak == r.ak && s.ai == r.ai && s.bk == r.bk && s.bi == r.bi then
      (if lt r.w s.w then r else s) :: rest
    else s :: addRow r rest

def goalsOf (g : Goals) : List Goal := if g.n == 2 then [g.g0, g.g1] else [g.g0]

def dominates (bs : List Block) (d v : Nat) : Bool :=
  match reachWl (fun u => if u == d then [] else (blockAt bs u).term.succs) bs.length (bs.length + 1) [0] (upd (fun _ => false) 0 true) with
  | .ok r => d == 0 || !r v
  | .error _ => false

def domOf (bs : List Block) : List Nat :=
  (List.range bs.length).map (fun v =>
    let ds := (List.range bs.length).filter (fun d => d != v && dominates bs d v)
    (ds.find? (fun d => ds.all (fun e => dominates bs e d || e == d))).getD 0)

structure Point where
  row : Nat
  blk : Nat
  inst : Nat
  goals : List Goal

def checkPoint (cx : Cx) (q : Nat) : Option Point :=
  match cx.readCheck q with
  | .ok (blk, inst, goals, _) => some ⟨q, blk, inst, goalsOf goals⟩
  | .error _ => none

def callGoals (cx : Cx) (w : FnWitness) (g : Nat) (os : List Opnd) (rows : List SumRow) : Option (List Goal) :=
  (List.range rows.length).mapM (fun k => match cx.preGoal { w with pre := rows } true g os k with
    | .ok g => some g
    | .error _ => none)

def callPoint (cx : Cx) (w : FnWitness) (rows : List (List SumRow)) (q : Nat) : Option Point :=
  match cx.directCall q, cx.fl[q]? with
  | some (g, os, _), some (blk, _, _) =>
    let rs := rows.getD g []
    if rs.isEmpty || !cx.encloses blk blk || (progAt cx.M g).isNone then none
    else (callGoals cx w g os rs).map (fun gs => ⟨q, blk, q, gs⟩)
  | _, _ => none

def blank (M : Module) (g : Nat) : Option FnWitness :=
  ((M.fns[g]?).bind (·.body)).map (fun bs => bare g (domOf bs) [] [])

def wanted (M : Module) (rows : List (List SumRow)) (g : Nat) : List SumRow :=
  let old := rows.getD g []
  match blank M g with
  | none => old
  | some w₀ =>
    match newCx M w₀ with
    | .error _ => old
    | .ok cx =>
      let ax : Cx := { cx with assume := true }
      let points := (List.range cx.ni).filterMap (checkPoint ax) ++ (List.range cx.ni).filterMap (callPoint ax w₀ rows)
      points.foldl (fun acc p => p.goals.foldl (fun acc goal =>
        if (solve ax { w₀ with pre := acc } p.blk p.inst goal).isSome then acc
        else (rowOf ax goal).foldl (fun acc r => addRow r acc) acc) acc) old

def raise (M : Module) : Nat → List (List SumRow) → List (List SumRow)
  | 0, rows => rows
  | n + 1, rows => raise M n ((List.range M.fns.length).foldl (fun rows g => rows.set g (wanted M rows g)) rows)

def addCheck (cx ax : Cx) (pre : List SumRow) (c : FnCert) (p : Point) : FnCert :=
  let w := { c.w with pre := pre }
  let at' := c.w.e.length
  let row := fun (ess : List (List WEdge)) => match ess with
    | [e0] => some (⟨p.row, 0, at', e0.length, 0, 0⟩ : CheckRow)
    | [e0, e1] => some ⟨p.row, 0, at', e0.length, at' + e0.length, e1.length⟩
    | _ => none
  match solveAll cx w p.blk p.inst p.goals with
  | some ess => match row ess with
    | some r => { c with w := { c.w with e := c.w.e ++ ess.flatten, rm := c.w.rm ++ [r] } }
    | none => c
  | none => match solveAll ax w p.blk p.inst p.goals with
    | some ess => match row ess with
      | some r => { c with w := { c.w with e := c.w.e ++ ess.flatten }, inside := c.inside ++ [r] }
      | none => c
    | none => c

def spans : Nat → List (List WEdge) → List CgRow
  | _, [] => []
  | k, es :: rest => ⟨k, es.length⟩ :: spans (k + es.length) rest

def addCall (cx ax : Cx) (pre : List SumRow) (c : FnCert) (p : Point) : FnCert :=
  let w := { c.w with pre := pre }
  let row : CpRow := ⟨p.row, 0, c.w.cg.length, p.goals.length⟩
  let grow := fun (ess : List (List WEdge)) =>
    { c.w with e := c.w.e ++ ess.flatten, cg := c.w.cg ++ spans c.w.e.length ess }
  match solveAll cx w p.blk p.inst p.goals with
  | some ess => { c with w := grow ess, calls := c.calls ++ [row] }
  | none => match solveAll ax w p.blk p.inst p.goals with
    | some ess => { c with w := grow ess, insideCalls := c.insideCalls ++ [row] }
    | none => c

def certFor (M : Module) (rows : List (List SumRow)) (g : Nat) : Option FnCert :=
  (blank M g).bind (fun w₀ => match newCx M w₀ with
    | .error _ => none
    | .ok cx =>
      let ax : Cx := { cx with assume := true }
      let pre := rows.getD g []
      let c₀ : FnCert := { w := w₀, inferred := pre }
      let c₁ := ((List.range cx.ni).filterMap (checkPoint ax)).foldl (addCheck cx ax pre) c₀
      some (((List.range cx.ni).filterMap (callPoint ax w₀ rows)).foldl (addCall cx ax pre) c₁))

def guess (M : Module) (rounds : Nat) : List FnCert :=
  let rows := raise M rounds (M.fns.map (fun _ => []))
  (List.range M.fns.length).filterMap (certFor M rows)

def passes (M : Module) (cs : List FnCert) (c : FnCert) : Bool :=
  match certPlan M cs c with
  | .ok _ => true
  | .error _ => false

def prune (M : Module) : Nat → List FnCert → List FnCert
  | 0, cs => cs
  | n + 1, cs => prune M n (cs.filter (passes M cs))

def settle (M : Module) (cs : List FnCert) : List FnCert := if cs.all (passes M cs) then cs else []

def planOf (M : Module) (cs : List FnCert) : Plan := fun g =>
  match certOf cs g with
  | some c => (match certPlan M cs c with
    | .ok p => p
    | .error _ => {})
  | none => {}

theorem settle_accepted (M : Module) (cs : List FnCert) : Accepted M (settle M cs) (planOf M (settle M cs)) := by
  intro g
  unfold planOf
  cases hc : certOf (settle M cs) g with
  | none => rfl
  | some c =>
    simp only
    have hm : c ∈ settle M cs := List.mem_of_find?_eq_some hc
    have hp : passes M (settle M cs) c = true := by
      unfold settle at hm ⊢
      by_cases h : cs.all (passes M cs) = true
      · rw [iteT h] at hm ⊢; exact List.all_eq_true.mp h c hm
      · rw [iteF h] at hm; cases hm
    unfold passes at hp
    cases hr : certPlan M (settle M cs) c with
    | ok p => rfl
    | error e => rw [hr] at hp; cases hp

def infer (M : Module) (rounds : Nat) : List FnCert := settle M (prune M M.fns.length (guess M rounds))

def optimize (M : Module) (rounds : Nat) : Module := apply M (planOf M (infer M rounds))

theorem infer_accepted (M : Module) (rounds : Nat) : Accepted M (infer M rounds) (planOf M (infer M rounds)) :=
  settle_accepted M _

theorem optimize_lockstep {M : Module} (rounds : Nat) {F : Foreign} (hc : Closed M)
    (hwf : ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P) {g : Nat} {ys : List Val} {f₀ : Frame}
    (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) :
    Lockstep M.fns.length (GStep M.fns.length M F) (GStep M.fns.length (optimize M rounds) F) (.run f₀ []) (.run f₀ []) :=
  accepted_lockstep (infer_accepted M rounds) hc hwf h₀ hn

theorem optimize_same_results {M : Module} (rounds : Nat) {F : Foreign} (hc : Closed M)
    (hwf : ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P) {g : Nat} {ys : List Val} {f₀ : Frame}
    (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) (tr : List Event) :
    (∀ v, MReach M.fns.length M F (.run f₀ []) tr (.ret v []) ↔
      MReach M.fns.length (optimize M rounds) F (.run f₀ []) tr (.ret v [])) ∧
    (∀ k, MReach M.fns.length M F (.run f₀ []) tr (.trap k) ↔
      MReach M.fns.length (optimize M rounds) F (.run f₀ []) tr (.trap k)) :=
  accepted_same_results (infer_accepted M rounds) hc hwf h₀ hn tr

theorem optimize_same_forever {M : Module} (rounds : Nat) {F : Foreign} (hc : Closed M)
    (hwf : ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P) {g : Nat} {ys : List Val} {f₀ : Frame}
    (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) :
    Forever M.fns.length M F (.run f₀ []) ↔ Forever M.fns.length (optimize M rounds) F (.run f₀ []) :=
  accepted_same_forever (infer_accepted M rounds) hc hwf h₀ hn

end Calls
