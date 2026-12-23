import Calls.Ensures

open Checked Model W128

namespace Calls

theorem termWith_term {xs : List Val} {v : Option Val} {k i : Nat} (h1 : k ≠ TM_RESULT) (h2 : k ≠ TM_LENRESULT) :
    termWith xs v k i = termOn xs k i := by simp [termWith, h1, h2]

theorem termWith_seen (xs : List Val) (v : Option Val) (k i : Nat) :
    termWith (xs.map seen) (v.map seen) k i = termWith xs v k i := by
  unfold termWith
  rw [termOn_seen]
  cases v with
  | none => rfl
  | some x =>
    simp only [Option.map_some, lenOf_seen]
    split
    · cases x <;> rfl
    · rfl

theorem rowOut_seen (xs : List Val) (v : Option Val) (r : SumRow) :
    RowOut (xs.map seen) (v.map seen) r ↔ RowOut xs v r := by
  unfold RowOut; rw [termWith_seen, termWith_seen]

theorem directCall_res {cx : Cx} {q g : Nat} {os : List Opnd} {r : Option Nat} (h : cx.directCall q = some (g, os, r)) :
    ∃ I, cx.instAt q = some I ∧ I.op = .call ∧ I.args = .func g :: os ∧ I.res = r := by
  obtain ⟨I, hi, hop, ha⟩ := directCall_inst h
  refine ⟨I, hi, hop, ha, ?_⟩
  unfold Cx.directCall at h
  rw [hi] at h
  simp only at h
  rw [iteF (by simp [hop]), ha] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact h.2.2

section
variable {M : Module} {w : FnWitness} {cx : Cx} {σ₀ σ : Env} {args : List Val}

theorem seen_true {x : Val} (h : seen x = .bool true) : x = .bool true := by
  cases x <;> first | exact h | cases h

theorem get_true (xs : List Val) (k : Nat) : (xs.map seen)[k]? = some (.bool true) ↔ xs[k]? = some (.bool true) := by
  rw [List.getElem?_map]
  constructor
  · intro h
    obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.mp h
    rw [h1, seen_true h2]
  · intro h; rw [h]; rfl

theorem cond_of_true {fn : Fn} {σ : Env} {c : Opnd} (h : evalO fn σ c = some (.bool true)) : condVal fn σ c = some true := by
  cases c with
  | val v =>
    have h' : σ v = some (.bool true) := h
    unfold condVal; simp only [h']
  | const k => simp only [evalO] at h; split at h <;> cases h
  | func g => cases h
  | str n => cases h
  | _ => cases h

def Bound (res : Option Nat) (v : Option Val) (σ : Env) : Prop := ∀ r, res = some r → ∃ x, v = some x ∧ σ r = some x

theorem sumTerm_plain {g : Nat} {os : List Opnd} {o : Option Opnd} {tk ti : Nat}
    (h : tk = TM_ZERO ∨ tk = TM_PARAM ∨ tk = TM_LENPARAM) : cx.sumTerm true g os o tk ti = cx.sumTerm true g os none tk ti := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem sumTerm_result {isCall : Bool} {g : Nat} {os : List Opnd} {o : Option Opnd} {tk ti : Nat} {p : ValOff}
    (h : cx.sumTerm isCall g os o tk ti = .ok p) (h1 : tk ≠ TM_ZERO) (h2 : tk ≠ TM_PARAM) (h3 : tk ≠ TM_LENPARAM) :
    ∃ r, o = some r ∧ ((tk = TM_RESULT ∧ ((isCall = false ∧ cx.retOk = true ∧ cx.tOp r cx.retSigned cx.retBits = .ok p) ∨
      (isCall = true ∧ ∃ v, r = .val v ∧ (cx.intTyOf v).1 = true ∧ p = ⟨nodeVal v, zero⟩))) ∨
      (tk = TM_LENRESULT ∧ ∃ v, r = .val v ∧ p = ⟨nodeLen v, zero⟩)) := by
  unfold Cx.sumTerm at h
  simp only [beq_iff_eq, h1, ↓reduceIte, Bool.false_and, Bool.false_eq_true,
    show (tk == TM_PARAM) = false from by simp [h2], show (tk == TM_LENPARAM) = false from by simp [h3]] at h
  cases o with
  | none => cases h
  | some r =>
    refine ⟨r, rfl, ?_⟩
    simp only at h
    by_cases h4 : (tk != TM_RESULT && tk != TM_LENRESULT) = true
    · rw [iteT h4] at h; cases h
    rw [iteF h4] at h
    by_cases h5 : (tk == TM_RESULT && !isCall) = true
    · rw [iteT h5] at h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h5
      by_cases hr : cx.retOk = true
      · rw [iteT hr] at h; exact .inl ⟨h5.1, .inl ⟨h5.2, hr, h⟩⟩
      · rw [iteF hr] at h; cases h
    rw [iteF h5] at h
    by_cases h6 : tk = TM_RESULT
    · rw [iteT h6] at h
      have hc : isCall = true := by
        cases isCall with
        | true => rfl
        | false => exact absurd (by simp [h6]) h5
      cases r with
      | val v =>
        simp only at h
        by_cases ht : (cx.intTyOf v).1 = true
        · rw [iteT ht] at h; cases h; exact .inl ⟨h6, .inr ⟨hc, v, rfl, ht, rfl⟩⟩
        · rw [iteF ht] at h; cases h
      | _ => cases h
    · rw [iteF h6] at h
      have h7 : tk = TM_LENRESULT := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at h4
        exact h4 h6
      cases r with
      | val v => cases h; exact .inr ⟨h7, v, rfl, rfl⟩
      | _ => cases h

theorem out_term (hT : Typed cx.prog σ) {g : Nat} {os : List Opnd} {ys : List Val} (hys : evalArgs cx.fn σ os = some ys)
    {res : Option Nat} {v : Option Val} (hv : Bound res v σ) {tk ti : Nat} {p : ValOff}
    (h : outTerm cx g os res tk ti = .ok p) : nodeInt σ p.n + p.k.toInt = termWith ys v tk ti := by
  unfold outTerm at h
  by_cases hc : (tk == TM_PARAM && (progAt cx.M g).isNone) = true
  · rw [iteT hc] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, _⟩ := hc
    cases h1 : (cx.M.fns[g]?).bind (fun gf => gf.params[ti]?) with
    | none => rw [h1] at h; cases h
    | some t =>
      cases ha : os[ti]? with
      | none => rw [h1, ha] at h; cases h
      | some a =>
        rw [h1, ha] at h
        simp only at h
        by_cases ht : (intOfTy cx.M t).1 = true
        · rw [iteT ht] at h
          obtain ⟨x, hx, hxa⟩ := evalArgs_get hys ha
          obtain ⟨z, rfl, hz, _⟩ := (tOp_spec (σ := σ) hT (intOfTy_width ht) h).2.2 x hxa
          rw [termWith_term (by decide) (by decide), termOn_param hx]; exact hz.symm
        · rw [iteF ht] at h; cases h
  rw [iteF hc] at h
  by_cases hp : tk = TM_ZERO ∨ tk = TM_PARAM ∨ tk = TM_LENPARAM
  · rw [sumTerm_plain hp] at h
    rw [call_term hT hys h, termWith_term] <;> rcases hp with rfl | rfl | rfl <;> decide
  · simp only [not_or] at hp
    obtain ⟨r, hr, hcase⟩ := sumTerm_result h hp.1 hp.2.1 hp.2.2
    cases res with
    | none => cases hr
    | some r₀ =>
      simp only [Option.map_some, Option.some.injEq] at hr
      subst hr
      obtain ⟨x, rfl, hσ⟩ := hv r₀ rfl
      rcases hcase with ⟨rfl, ⟨e, _⟩ | ⟨_, u, e, ht, rfl⟩⟩ | ⟨rfl, u, e, rfl⟩
      · cases e
      · cases e
        obtain ⟨z, rfl, _⟩ := intTyOf_val hT ht hσ
        rw [nodeInt_val _ hσ, zero_toInt]; simp [termWith]
      · cases e
        rw [nodeInt_len _ hσ, zero_toInt]; simp [termWith, TM_RESULT, TM_LENRESULT]

theorem out_goal {g : Nat} {os : List Opnd} {res : Option Nat} {row : SumRow} {goal : Goal}
    (h : outGoal cx g os res row = .ok goal) (hT : Typed cx.prog σ) {ys : List Val}
    (hys : evalArgs cx.fn σ os = some ys) {v : Option Val} (hv : Bound res v σ) :
    GoalHolds σ goal ↔ RowOut ys v row := by
  unfold outGoal at h
  obtain ⟨a, ha, h⟩ := E.bind_ok h
  obtain ⟨b, hb, h⟩ := E.bind_ok h
  obtain ⟨w1, h1, h⟩ := E.bind_ok h
  obtain ⟨w2, h2, h⟩ := E.bind_ok h
  cases h
  rw [goal_arith₂ h1 h2, out_term hT hys hv ha, out_term hT hys hv hb]
  exact Iff.rfl

theorem rowOn_of_out {ys : List Val} {row : SumRow} {g : Nat} {os : List Opnd} {goal : Goal}
    (h : outGoal cx g os none row = .ok goal) (hr : RowOn ys row) : RowOut ys none row := by
  have hk : ∀ {tk ti : Nat} {p : ValOff}, outTerm cx g os none tk ti = .ok p → termWith ys none tk ti = termOn ys tk ti := by
    intro tk ti p hp
    apply termWith_term
    · intro e; subst e
      unfold outTerm at hp
      rw [iteF (by simp [TM_RESULT, TM_PARAM])] at hp
      obtain ⟨r, e, _⟩ := sumTerm_result hp (by decide) (by decide) (by decide)
      cases e
    · intro e; subst e
      unfold outTerm at hp
      rw [iteF (by simp [TM_LENRESULT, TM_PARAM])] at hp
      obtain ⟨r, e, _⟩ := sumTerm_result hp (by decide) (by decide) (by decide)
      cases e
  unfold outGoal at h
  obtain ⟨a, ha, h⟩ := E.bind_ok h
  obtain ⟨b, hb, _⟩ := E.bind_ok h
  unfold RowOut
  rw [hk ha, hk hb]; exact hr

structure At (M : Module) (cs : List FnCert) (cx : Cx) (w : FnWitness) (σ₀ : Env) (blk inst i : Nat) (σ : Env) : Prop where
  here : Here M w cx σ₀ blk inst i σ
  calls : ∀ d j I, d < cx.bs.length → (blockAt cx.bs d).insts[j]? = some I → AvailI cx.prog d j blk i →
    CallFact cx.prog (Keeps (pactWith M cs)) I σ

variable {cs : List FnCert} {blk inst i : Nat}

theorem callStated_sound (A : At M cs cx w σ₀ blk inst i σ) {e : WEdge} {st : List Triple}
    (h : callStated cs cx e blk inst = .ok st) : StOk σ st := by
  unfold callStated at h
  cases hd : cx.directCall e.sa with
  | none => rw [hd] at h; cases h
  | some t =>
    obtain ⟨g, os, res⟩ := t
    rw [hd] at h
    simp only at h
    obtain ⟨hbf, h⟩ := chk_ok h
    obtain ⟨hg, h⟩ := chk_ok h
    cases hc : certOf cs g with
    | none => rw [hc] at h; cases h
    | some callee =>
      rw [hc] at h
      simp only at h
      obtain ⟨I, hI, hop, ha, hres⟩ := directCall_res hd
      obtain ⟨d, j, hq⟩ := A.here.ok.instAt_some hI
      have ⟨hav, hIi, hdl⟩ := A.here.before hbf hq
      obtain ⟨xs, hx, hcall⟩ := A.calls d j I hdl hIi hav
      have hpf := A.here.post hav hdl hIi
      rw [ha] at hx
      obtain ⟨x, ys, rfl, h1, hys⟩ := evalArgs_cons hx
      cases h1
      have hxs : evalArgs cx.prog.fn σ I.args = some (.fn g :: ys) := by rw [ha]; exact hx
      obtain ⟨gf, hgf⟩ := Option.isSome_iff_exists.mp hg
      have hsem : instSem cx.prog.M cx.prog.fn I (.fn g :: ys) = .call g ys := by
        rw [instSem_call_fn hop, show cx.prog.M.fns[g]? = some gf from hgf]
        simp only
        cases hcf : gf.known.contractFailed with
        | false => rfl
        | true =>
          exfalso
          refine hpf.notTrap hxs .contract ?_
          rw [instSem_call_fn hop, show cx.prog.M.fns[g]? = some gf from hgf]
          simp [hcf]
      obtain ⟨v, hpost, hv⟩ := hcall g ys hsem
      have hp : (∀ r ∈ callee.w.post, RowOut ys v r) ∧ (∀ r ∈ callee.w.pre, readsCheck r = true → RowOn ys r) ∧
          ∀ k, asserted M callee k = true → ys[k]? = some (.bool true) := by
        have hpost' : (pactWith M cs g).post (ys.map seen) (v.map seen) := hpost
        unfold pactWith at hpost'
        rw [hc] at hpost'
        exact ⟨fun r hr => (rowOut_seen _ _ _).mp (hpost'.1 r hr), fun r hr hk => (rowOn_seen _ _).mp (hpost'.2.1 r hr hk),
          fun k hk => (get_true _ _).mp (hpost'.2.2 k hk)⟩
      have one : ∀ {goal : Goal}, GoalHolds σ goal → StOk σ [(goal.a, goal.b, goal.w)] := by
        intro goal hG t ht
        rcases List.mem_singleton.mp ht with rfl
        exact hG
      by_cases ht : (e.sk == SRC_ASSERT) = true
      · rw [iteT ht] at h
        obtain ⟨hk, h⟩ := chk_ok h
        cases ho : os[e.sb]? with
        | none => rw [ho] at h; cases h
        | some c =>
          rw [ho] at h
          simp only at h
          obtain ⟨x, hy, hc'⟩ := evalArgs_get hys ho
          rw [A.here.ok.hM] at hk
          rw [hp.2.2 _ hk] at hy
          cases hy
          refine cond_sound A.here h ?_ ?_ (StOk.nil σ)
          · intro u hu s hs
            have hdr : Reachable cx.bs d := hav.dom.reachable A.here.inv.reach
            have hmem : Opnd.val u ∈ I.args := by
              rw [ha, ← hu]; exact List.mem_cons_of_mem _ (List.mem_of_getElem? ho)
            obtain ⟨s', hs', hdu⟩ := A.here.wf.instUse d j I u hdr hdl hIi hmem
            rw [A.here.wf.uniqueDef u s s' hs hs']
            exact avail_of_domuse hav A.here.inv.reach hdu
          · exact cond_of_true hc'
      rw [iteF ht] at h
      by_cases hs : (e.sk == SRC_ARG) = true
      · rw [iteT hs] at h
        cases hr : callee.w.pre[e.sb]? with
        | none => rw [hr] at h; cases h
        | some row =>
          rw [hr] at h
          simp only at h
          obtain ⟨hk, h⟩ := chk_ok h
          obtain ⟨goal, hgoal, h⟩ := E.bind_ok h
          cases h
          refine one ((out_goal (v := none) hgoal A.here.inv.typed hys (fun _ e => by cases e)).mpr ?_)
          exact rowOn_of_out hgoal (hp.2.1 row (List.mem_of_getElem? hr) hk)
      · rw [iteF hs] at h
        cases hr : callee.w.post[e.sb]? with
        | none => rw [hr] at h; cases h
        | some row =>
          rw [hr] at h
          simp only at h
          obtain ⟨goal, hgoal, h⟩ := E.bind_ok h
          cases h
          refine one ((out_goal (v := v) hgoal A.here.inv.typed hys ?_).mpr (hp.1 row (List.mem_of_getElem? hr)))
          rw [← hres]; exact hv

theorem edgeIn_sound (A : At M cs cx w σ₀ blk inst i σ) {ei : Nat} {e : WEdge} (he : w.e[ei]? = some e)
    (h : edgeIn cs cx w ei blk inst = .ok ()) : nodeInt σ e.frm - nodeInt σ e.to ≤ e.w.toInt := by
  unfold edgeIn at h
  rw [he] at h
  simp only at h
  by_cases hs : (e.sk == SRC_ENSURES || e.sk == SRC_ARG || e.sk == SRC_ASSERT) = true
  · rw [iteT hs] at h
    obtain ⟨st, hst, h⟩ := E.bind_ok h
    have ht := callStated_sound A hst _ (has_mem (chk_eq h))
    unfold TripleHolds at ht
    exact ht
  · rw [iteF hs] at h
    exact edge_sound A.here he h

theorem sumEdges_sound {edge : Nat → E Unit}
    (hedge : ∀ ei e, w.e[ei]? = some e → edge ei = .ok () → nodeInt σ e.frm - nodeInt σ e.to ≤ e.w.toInt) :
    ∀ (eis : List Nat) (sum : W128) (ts : List CTerm) (sum' : W128) (ts' : List CTerm),
    sumEdges edge w eis sum ts = .ok (sum', ts') →
    lin σ ts' - sum'.toInt ≤ lin σ ts - sum.toInt
  | [], sum, ts, sum', ts', h => by
    unfold sumEdges at h; cases h; simp
  | ei :: rest, sum, ts, sum', ts', h => by
    unfold sumEdges at h
    cases he : w.e[ei]? with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      simp only at h
      obtain ⟨hm, h⟩ := chk_ok h
      obtain ⟨mw, hmw, h⟩ := E.bind_ok h
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      obtain ⟨u, hed, h⟩ := E.bind_ok h
      cases u
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hm
      have hm2 := hm.2
      have hmul : e.mul < 2 ^ 64 := by unfold MAX_MUL at hm2; omega
      have hmw' := mulU32_ok hmul hmw
      have hs' := addSub_ok hs
      simp only [Bool.false_eq_true, ↓reduceIte] at hs'
      have ih := sumEdges_sound hedge rest s _ sum' ts' h
      rw [lin_append, lin_two] at ih
      dsimp only at ih
      rw [small_toInt hm2, small_neg_toInt hm2] at ih
      have step := edge_arith (L := lin σ ts) (S := sum.toInt)
        (L' := lin σ ts + ((e.mul : Int) * nodeInt σ e.frm + -(e.mul : Int) * nodeInt σ e.to)) (S' := s.toInt)
        (hedge ei e he hed) (Int.natCast_nonneg e.mul) rfl (by rw [hs', hmw'])
      exact Int.le_trans ih step

theorem sumEdges_abs {edge : Nat → E Unit} :
    ∀ (eis : List Nat) (sum : W128) (ts : List CTerm) (sum' : W128) (ts' : List CTerm),
    sumEdges edge w eis sum ts = .ok (sum', ts') → absSum ts' ≤ absSum ts + 2 * MAX_MUL * eis.length
  | [], sum, ts, sum', ts', h => by
    unfold sumEdges at h; cases h; simp
  | ei :: rest, sum, ts, sum', ts', h => by
    unfold sumEdges at h
    cases he : w.e[ei]? with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      simp only at h
      obtain ⟨hm, h⟩ := chk_ok h
      obtain ⟨mw, _, h⟩ := E.bind_ok h
      obtain ⟨s, _, h⟩ := E.bind_ok h
      obtain ⟨_, _, h⟩ := E.bind_ok h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hm
      have hm2 := hm.2
      have ih := sumEdges_abs rest s _ sum' ts' h
      rw [absSum_append, absSum_two] at ih
      dsimp only at ih
      rw [small_toInt hm2, small_neg_toInt hm2] at ih
      have a1 : ((-(e.mul : Int)).natAbs : Int) = e.mul := by omega
      have a2 : (((e.mul : Int)).natAbs : Int) = e.mul := by omega
      rw [a1, a2] at ih
      rw [List.length_cons]
      exact loop_abs ih hm2

theorem provesWith_parts {edge : Nat → E Unit} {g : Goal} {elo en : Nat} (h : provesWith edge w g elo en = .ok ()) :
    ∃ sum ts, sumEdges edge w (List.range' elo en) zero [] = .ok (sum, ts) ∧ elo + en ≤ w.e.length ∧
      sum.toInt ≤ g.w.toInt ∧ ∀ σ : Env, lin σ ts + (nodeInt σ g.b - nodeInt σ g.a) = 0 := by
  unfold provesWith at h
  obtain ⟨hc, h⟩ := chk_ok h
  obtain ⟨⟨sum, ts⟩, hl, h⟩ := E.bind_ok h
  obtain ⟨hr, h⟩ := chk_ok h
  have hw := chk_eq h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have l2 := sumEdges_abs _ zero [] sum ts hl
  rw [List.length_range'] at l2
  refine ⟨sum, ts, hl, hc.1, (lt_false_iff _ _).mp (by simpa using hw), fun σ => ?_⟩
  have ⟨s1, s2⟩ := sortTerms_sums σ (ts ++ [⟨g.a, neg1⟩, ⟨g.b, one⟩])
  have habs : absSum (sortTerms (ts ++ [⟨g.a, neg1⟩, ⟨g.b, one⟩])) < 2 ^ 127 := by
    rw [s2, absSum_append, absSum_two]
    dsimp only
    rw [neg1_toInt, one_toInt]
    rw [absSum_nil] at l2
    have := hc.2
    unfold MAX_MUL at l2
    have e1 : ((-1 : Int).natAbs : Int) = 1 := rfl
    have e2 : ((1 : Int).natAbs : Int) = 1 := rfl
    rw [e1, e2]
    generalize absSum ts = A at *
    omega
  have hz := runsOk_lin σ _ _ hr habs
  rw [s1, lin_append, lin_two] at hz
  dsimp only at hz
  rw [neg1_toInt, one_toInt] at hz
  omega

theorem provesWith_sound {edge : Nat → E Unit}
    (hedge : ∀ ei e, w.e[ei]? = some e → edge ei = .ok () → nodeInt σ e.frm - nodeInt σ e.to ≤ e.w.toInt)
    {g : Goal} {elo en : Nat} (h : provesWith edge w g elo en = .ok ()) : GoalHolds σ g := by
  obtain ⟨sum, ts, hl, _, hw, hz⟩ := provesWith_parts h
  have l1 := sumEdges_sound hedge _ zero [] sum ts hl
  have := hz σ
  rw [lin_nil, zero_toInt] at l1
  unfold GoalHolds
  omega

theorem proverIn_sound (A : At M cs cx w σ₀ blk inst i σ) {g : Goal} {elo en : Nat}
    (h : proverIn cs cx w g elo en blk inst = .ok ()) : GoalHolds σ g :=
  provesWith_sound (fun _ _ he hed => edgeIn_sound A he hed) h

def Points (cx : Cx) (blk inst i : Nat) : Prop := ∀ q j I, cx.fl[q]? = some (blk, j, I) → q < inst → j < i

def Right (cx : Cx) (C : CallRel) (σ₀ : Env) (pf : Prover) : Prop :=
  ∀ blk inst i σ, Reach cx.prog C σ₀ (.run blk i σ) → Points cx blk inst i →
    ∀ g elo en, pf g elo en blk inst = .ok () → GoalHolds σ g

theorem at_of (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ₀)
    (h₀ : Init cx.prog args σ₀) (hr : Reach cx.prog (Keeps (pactWith M cs)) σ₀ (.run blk i σ)) (hp : Points cx blk inst i) :
    At M cs cx w σ₀ blk inst i σ :=
  ⟨here_of hok hwf hpre h₀ hr hp, fun d j I hd hI ha => call_facts (P := cx.prog) hwf h₀ hr d j I hd hI ha⟩

theorem proverIn_right (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ₀)
    (h₀ : Init cx.prog args σ₀) : Right cx (Keeps (pactWith M cs)) σ₀ (proverIn cs cx w) :=
  fun _ _ _ _ hr hp _ _ _ h => proverIn_sound (at_of hok hwf hpre h₀ hr hp) h

theorem checkWith_parts {pf : Prover} {r : CheckRow} {prev jump : Option Nat}
    (h : checkWith cx pf r prev = .ok jump) : ∃ blk inst goals, cx.readCheck r.inst = .ok (blk, inst, goals, jump) ∧
      pf goals.g0 r.elo r.en blk inst = .ok () ∧ (goals.n = 2 → pf goals.g1 r.alo r.an blk inst = .ok ()) := by
  unfold checkWith at h
  obtain ⟨_, h⟩ := chk_ok h
  obtain ⟨⟨blk, inst, goals, jmp⟩, hrc, h⟩ := E.bind_ok h
  simp only at h
  obtain ⟨u0, hp0, h⟩ := E.bind_ok h
  cases u0
  by_cases hn : (goals.n == 2) = true
  · rw [iteT hn] at h
    obtain ⟨u1, hp1, hj⟩ := E.bind_ok h
    cases u1; cases hj
    exact ⟨blk, inst, goals, hrc, hp0, fun _ => hp1⟩
  · rw [iteF hn] at h
    obtain ⟨_, _, hj⟩ := E.bind_ok h
    cases hj
    exact ⟨blk, inst, goals, hrc, hp0, fun e => absurd (by simpa using e) hn⟩

variable {C : CallRel}

theorem checkWith_cond (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ₀)
    (h₀ : Init cx.prog args σ₀) {pf : Prover} (hpf : Right cx C σ₀ pf) {r : CheckRow} {prev : Option Nat} {p : Nat}
    (h : checkWith cx pf r prev = .ok (some p)) :
    ∃ c t ta f fa, cx.contract r.inst = some (p, c) ∧ (blockAt cx.bs p).term = .cbr c t ta f fa ∧ t ≠ f ∧
      ∀ σ, Reach cx.prog C σ₀ (.run p (blockAt cx.bs p).insts.length σ) → condVal cx.fn σ c ≠ some false := by
  obtain ⟨blk, inst, goals, hrc, hp0, hp1⟩ := checkWith_parts h
  rcases readCheck_cases hrc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn⟩ | ⟨cond, hct, rfl, e, hcg⟩
  · cases hn
  · cases e
    obtain ⟨fb, j, I, _, _, _, _, t, ta, fa, ht, htf⟩ := contract_spec hct
    refine ⟨cond, t, ta, fb, fa, hct, ht, htf, fun σ hr hcv => ?_⟩
    have H := here_of hok hwf hpre h₀ hr (pt_end hok (p := p))
    have hG : GoalsHold σ goals := ⟨hpf _ _ _ _ hr (pt_end hok) _ _ _ hp0, fun e => hpf _ _ _ _ hr (pt_end hok) _ _ _ (hp1 e)⟩
    have := (condGoals_iff H hcg (cond_avail hok hwf h₀ hr ht) hcv).mp hG
    cases this

theorem checkWith_sound (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ₀)
    (h₀ : Init cx.prog args σ₀) {pf : Prover} (hpf : Right cx C σ₀ pf) {r : CheckRow} {prev jump : Option Nat}
    (h : checkWith cx pf r prev = .ok jump) : NeverFires cx.prog C σ₀ r.inst := by
  obtain ⟨blk, inst, goals, hrc, hp0, hp1⟩ := checkWith_parts h
  intro b j I σ xs hfl0 hr hxs
  have hfl : cx.fl[r.inst]? = some (b, j, I) := by rw [hok.hfl]; exact hfl0
  rcases readCheck_cases hrc with ⟨j', I', o0, o1, a, b', g, hq, hop, ha, hua, hub, hg, rfl, rfl, rfl⟩ |
    ⟨cond, hct, rfl, rfl, hcg⟩
  · rw [hq] at hfl; cases hfl
    have H := here_of hok hwf hpre h₀ hr (pt_inst hok hq)
    have hgh := hpf _ _ _ _ hr (pt_inst hok hq) _ _ _ hp0
    have ⟨_, da⟩ := uOp_spec H.inv.typed hua
    have ⟨_, db⟩ := uOp_spec H.inv.typed hub
    have hxs' : evalArgs cx.fn σ [o0, o1] = some xs := by rw [← ha]; exact hxs
    obtain ⟨x0, x1, rfl, e0, e1⟩ := evalArgs_two hxs'
    obtain ⟨z0, rfl, ez0, l0, _⟩ := da x0 e0
    obtain ⟨z1, rfl, ez1, l1, _⟩ := db x1 e1
    have hlt := (le_goal_iff hg ez0 ez1).mp hgh
    rw [one_toInt] at hlt
    have hs : instSem cx.prog.M cx.prog.fn I [.int z0, .int z1] = _ := instSem_checkBounds hop
    rw [hs, ite_eq_left ⟨l0, by omega⟩]
  · exfalso
    refine fb_unreach hok hwf h₀ hct ?_ hfl j σ hr
    intro σ' hr' hcv
    obtain ⟨_, _, _, _, _, _, _, t, ta, fa, ht, _⟩ := contract_spec hct
    have H := here_of hok hwf hpre h₀ hr' (pt_end hok (p := blk))
    have hG : GoalsHold σ' goals := ⟨hpf _ _ _ _ hr' (pt_end hok) _ _ _ hp0, fun e => hpf _ _ _ _ hr' (pt_end hok) _ _ _ (hp1 e)⟩
    have := (condGoals_iff H hcg (cond_avail hok hwf h₀ hr' ht) hcv).mp hG
    cases this

theorem meetsWith_sound (hok : CxOk M w cx) (hwf : WF cx.bs) (h₀ : Init cx.prog args σ₀) {pf : Prover}
    (hpf : Right cx C σ₀ pf) {r : CpRow} {prev : Option Nat} {u : Unit} (h : meetsWith cs cx pf w r prev = .ok u)
    {b j : Nat} {I : Inst} {σ : Env} (hq : (flat cx.bs)[r.inst]? = some (b, j, I)) (hr : Reach cx.prog C σ₀ (.run b j σ)) :
    ∃ g rest, I.op = .call ∧ I.args = .func g :: rest ∧ (progAt M g).isSome ∧
      ∀ ys, evalArgs cx.fn σ rest = some ys → ∀ c, certOf cs g = some c → ∀ r ∈ c.full.pre, RowOn ys r := by
  have hfl : cx.fl[r.inst]? = some (b, j, I) := by rw [hok.hfl]; exact hq
  unfold meetsWith at h
  obtain ⟨_, h⟩ := chk_ok h
  cases hd : cx.directCall r.inst with
  | none => rw [hd] at h; cases h
  | some t =>
    obtain ⟨g, os, res⟩ := t
    rw [hd, hfl] at h
    simp only at h
    obtain ⟨hs, h⟩ := chk_ok h
    simp only [Bool.and_eq_true] at hs
    obtain ⟨I', hI', hop, ha⟩ := directCall_inst hd
    have : cx.instAt r.inst = some I := by unfold Cx.instAt; rw [hfl]; rfl
    rw [this] at hI'; cases hI'
    refine ⟨g, os, hop, ha, by rw [← hok.hM]; exact hs.2, ?_⟩
    intro ys hys c hc
    rw [hc] at h
    simp only at h
    obtain ⟨hn, h⟩ := chk_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at hn
    obtain ⟨out, hm, _⟩ := E.bind_ok h
    refine rows_of_call (g := g) (inv_reach (P := cx.prog) hwf h₀ hr).typed hys ?_
    intro k hk
    obtain ⟨y, hy⟩ := mapM_ok hm k (List.mem_range.mpr (by omega))
    cases hcg : w.cg[r.rlo + k]? with
    | none => rw [hcg] at hy; cases hy
    | some cg =>
      rw [hcg] at hy
      simp only at hy
      obtain ⟨goal, hg, hp⟩ := E.bind_ok hy
      cases y
      exact ⟨goal, hg, hpf _ _ _ _ hr (pt_inst hok hfl) _ _ _ hp⟩

end

end Calls
