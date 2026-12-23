import Calls.Avail

open Checked Model W128

namespace Calls

def termWith (args : List Val) (v : Option Val) (k i : Nat) : Int :=
  if k = TM_RESULT then (match v with | some (.int z) => z | _ => 0)
  else if k = TM_LENRESULT then (match v with | some x => (lenOf x : Int) | none => 0)
  else termOn args k i

def RowOut (args : List Val) (v : Option Val) (r : SumRow) : Prop :=
  termWith args v r.ak r.ai - termWith args v r.bk r.bi ≤ r.w.toInt

def outTerm (cx : Cx) (g : Nat) (os : List Opnd) (res : Option Nat) (tk ti : Nat) : E ValOff :=
  if tk == TM_PARAM && (progAt cx.M g).isNone then
    match (cx.M.fns[g]?).bind (fun gf => gf.params[ti]?), os[ti]? with
    | some t, some a =>
      let ty := intOfTy cx.M t
      if ty.1 then cx.tOp a ty.2.1 ty.2.2 else .error RJ_CALL
    | _, _ => .error RJ_CALL
  else cx.sumTerm true g os (res.map .val) tk ti

def outGoal (cx : Cx) (g : Nat) (os : List Opnd) (res : Option Nat) (row : SumRow) : E Goal := do
  let a ← outTerm cx g os res row.ak row.ai
  let b ← outTerm cx g os res row.bk row.bi
  let w1 ← addSub row.w b.k false RJ_OVERFLOW
  let w2 ← addSub w1 a.k true RJ_OVERFLOW
  pure ⟨a.n, b.n, w2⟩

def readsCheck (r : SumRow) : Bool := r.entry != NONE

def surelyTrue (cx : Cx) (k : Nat) : Bool :=
  match (blockAt cx.bs 0).params[k]? with
  | none => false
  | some p => cx.retBlocks.all (fun r => (List.range cx.nb).any (fun t =>
      t != 0 && cx.inCount t == 1 && cx.encloses t r && (match cx.inFrom t with
        | none => false
        | some u => match (blockAt cx.bs u).term with
          | .cbr (.val q) tt _ ff _ => q == p && tt == t && tt != ff
          | _ => false)))

def asserted (M : Module) (c : FnCert) (k : Nat) : Bool :=
  match newCx M c.w with
  | .ok cx => surelyTrue cx k
  | .error _ => false

def callStated (cs : List FnCert) (cx : Cx) (e : WEdge) (blk inst : Nat) : E (List Triple) :=
  match cx.directCall e.sa with
  | none => .error RJ_SOURCE
  | some (g, os, res) => do
    chk (cx.before e.sa blk inst) RJ_REGION
    chk (cx.M.fns[g]?).isSome RJ_SOURCE
    let some callee := certOf cs g | .error RJ_SOURCE
    if e.sk == SRC_ASSERT then do
      chk (asserted cx.M callee e.sb) RJ_SOURCE
      match os[e.sb]? with
      | some c => cx.cond c true []
      | none => .error RJ_SOURCE
    else if e.sk == SRC_ARG then
      match callee.w.pre[e.sb]? with
      | some row => do
        chk (readsCheck row) RJ_SOURCE
        let goal ← outGoal cx g os none row
        .ok [(goal.a, goal.b, goal.w)]
      | none => .error RJ_SOURCE
    else
      match callee.w.post[e.sb]? with
      | some row => do
        let goal ← outGoal cx g os res row
        .ok [(goal.a, goal.b, goal.w)]
      | none => .error RJ_SOURCE

def edgeIn (cs : List FnCert) (cx : Cx) (w : FnWitness) (ei blk inst : Nat) : E Unit :=
  match w.e[ei]? with
  | none => .error RJ_CHAIN
  | some e =>
    if e.sk == SRC_ENSURES || e.sk == SRC_ARG || e.sk == SRC_ASSERT then do
      let st ← callStated cs cx e blk inst
      chk (has st e.frm e.to e.w) RJ_EDGE
    else cx.edge w ei blk inst

def sumEdges (edge : Nat → E Unit) (w : FnWitness) : List Nat → W128 → List CTerm → E (W128 × List CTerm)
  | [], sum, ts => .ok (sum, ts)
  | ei :: rest, sum, ts =>
    match w.e[ei]? with
    | none => .error RJ_CHAIN
    | some e => do
      chk (e.mul != 0 && e.mul ≤ MAX_MUL) RJ_EDGE
      let mw ← mulU32 e.w e.mul RJ_OVERFLOW
      let s ← addSub sum mw false RJ_OVERFLOW
      edge ei
      sumEdges edge w rest s (ts ++ [(⟨e.frm, ⟨0, UInt64.ofNat e.mul⟩⟩ : CTerm), ⟨e.to, negRaw ⟨0, UInt64.ofNat e.mul⟩⟩])

def provesWith (edge : Nat → E Unit) (w : FnWitness) (g : Goal) (elo en : Nat) : E Unit := do
  chk (elo + en ≤ w.e.length && en < 2 ^ 32) RJ_CHAIN
  let (sum, ts) ← sumEdges edge w (List.range' elo en) zero []
  let sorted := sortTerms (ts ++ [(⟨g.a, neg1⟩ : CTerm), ⟨g.b, one⟩])
  chk (runsOk sorted.length sorted) RJ_CHAIN
  chk (!lt g.w sum) RJ_WEAK

abbrev Prover := Goal → Nat → Nat → Nat → Nat → E Unit

def proverIn (cs : List FnCert) (cx : Cx) (w : FnWitness) : Prover :=
  fun g elo en blk inst => provesWith (fun ei => edgeIn cs cx w ei blk inst) w g elo en

def checkWith (cx : Cx) (pf : Prover) (r : CheckRow) (prev : Option Nat) : E (Option Nat) := do
  chk (Cx.prevOk prev r.inst) RJ_NOT_A_CHECK
  let (blk, inst, goals, jump) ← cx.readCheck r.inst
  pf goals.g0 r.elo r.en blk inst
  if goals.n == 2 then pf goals.g1 r.alo r.an blk inst else chk (r.an == 0) RJ_GOAL
  .ok jump

def meetsWith (cs : List FnCert) (cx : Cx) (pf : Prover) (w : FnWitness) (r : CpRow) (prev : Option Nat) : E Unit := do
  chk (Cx.prevOk prev r.inst) RJ_CALL
  match cx.directCall r.inst, cx.fl[r.inst]? with
  | some (g, os, _), some (bk, _, _) => do
    chk (cx.encloses bk bk && (progAt cx.M g).isSome) RJ_CALL
    let some callee := certOf cs g | .error RJ_CALL
    chk (r.rn == callee.full.pre.length && r.rlo + r.rn ≤ w.cg.length) RJ_CALL
    let _ ← (List.range r.rn).mapM (fun p => do
      let some cg := w.cg[r.rlo + p]? | .error RJ_CALL
      let goal ← cx.preGoal callee.full true g os p
      pf goal cg.lo cg.n bk r.inst)
    .ok ()
  | _, _ => .error RJ_CALL

def postWith (cx : Cx) (pf : Prover) (w : FnWitness) (rets : List Nat) : List (Nat × SumRow) → E Unit
  | [] => .ok ()
  | (k, row) :: rest => do
    let _ ← (rets.zipIdx).mapM (fun p => do
      let some pa := w.pa[k * rets.length + p.2]? | .error RJ_SUMMARY
      chk (pa.row == k && pa.blk == p.1) RJ_SUMMARY
      let goal ← cx.sumGoal false 0 [] (cx.retOpnd p.1) row
      pf goal pa.elo pa.en p.1 END)
    postWith cx pf w rets rest

def certPlanWith (M : Module) (cs : List FnCert) (c : FnCert) : E FnPlan := do
  chk (c.w.cp.isEmpty && c.w.cr.isEmpty && c.w.rf.isEmpty && c.w.sf.isEmpty) RJ_CALL
  let cx ← newCx M c.w
  let ax : Cx := { cx with assume := true }
  let _ ← (List.range c.full.pre.length).mapM (fun k => cx.preGoal c.full false 0 [] k)
  let rs ← Cx.rows (·.inst) (checkWith cx (proverIn cs cx c.w)) c.w.rm none
  let es ← Cx.rows (·.inst) (checkWith ax (proverIn cs ax c.w)) c.w.ent none
  let _ ← (Cx.entryRows c.w).mapM (fun p => ax.exactEntry c.w p.1 p.2.entry p.2.half)
  let js ← Cx.rows (·.inst) (checkWith ax (proverIn cs ax c.full)) c.inside none
  postWith cx (proverIn cs cx c.w) c.w cx.retBlocks (c.w.post.zipIdx.map (fun p => (p.2, p.1)))
  let _ ← Cx.rows (·.inst) (meetsWith cs cx (proverIn cs cx c.w) c.w) c.calls none
  let _ ← Cx.rows (·.inst) (meetsWith cs ax (proverIn cs ax c.full) c.full) c.insideCalls none
  .ok { checks := c.w.rm.map (·.inst), jumps := rs.filterMap id, calls := c.calls.map (·.inst),
        entryChecks := c.w.ent.map (·.inst) ++ c.inside.map (·.inst), entryJumps := (es ++ js).filterMap id,
        entryCalls := c.insideCalls.map (·.inst) }

def pactWith (M : Module) (cs : List FnCert) (g : Nat) : Pact :=
  match certOf cs g with
  | some c => {
      pre := fun args => ∀ r ∈ c.full.pre, RowOn args r
      post := fun args v => (∀ r ∈ c.w.post, RowOut args v r) ∧ (∀ r ∈ c.w.pre, readsCheck r = true → RowOn args r) ∧
        ∀ k, asserted M c k = true → args[k]? = some (.bool true) }
  | none => {}

def AcceptedWith (M : Module) (cs : List FnCert) (pl : Plan) : Prop :=
  ∀ g, match certOf cs g, progAt M g with
    | some c, some _ => certPlanWith M cs c = .ok (pl g)
    | _, _ => pl g = {}

def tested (X : Nat → Pact) (F : Foreign) : Foreign := fun g ys a =>
  match a with
  | .ret v => F g ys (.ret v) ∧ (X g).post (ys.map seen) (v.map seen)
  | .trap k => F g ys (.trap k) ∨ (k = .contract ∧ ∃ v, F g ys (.ret v) ∧ ¬ (X g).post (ys.map seen) (v.map seen))

theorem tested_answers_keep (M : Module) (X : Nat → Pact) (F : Foreign) : ForeignKeeps M X (tested X F) :=
  fun _ _ _ _ h => h.2

end Calls
