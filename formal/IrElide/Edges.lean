import Calls.EnsuresSound
import IrElide.Abs
set_option autoImplicit false

namespace Ir.Elide

open Checked Calls

def rel (S : List Vow) (g : Nat → Int) : CallRel := fun n xs v =>
  (∀ (j : Nat) (s : Vow), n = j + 1 → S[j]? = some s → (∀ k ∈ s.ks, xs[k]? = some (.bool true)) ∧ ∀ r ∈ s.rows, RowOut xs v r) ∧
    ∀ j, n = S.length + 1 + j → v = some (.int (g j))

def sideC (cx : Cx) (os : List Checked.Opnd) (res : Option Nat) (k i : Nat) : Option ValOff :=
  if k = TM_ZERO then some ⟨NZERO, W128.zero⟩
  else if k = TM_PARAM then match os[i]? with
    | some (.val v) => if (cx.intTyOf v).1 then some ⟨nodeVal v, W128.zero⟩ else none
    | some (.const c) => (cx.kst (.const c)).map (⟨NZERO, ·⟩)
    | _ => none
  else if k = TM_LENPARAM then match os[i]? with
    | some (.val v) => some ⟨nodeLen v, W128.zero⟩
    | some (.str n) => if (words n).toInt = n then some ⟨NZERO, words n⟩ else none
    | _ => none
  else if k = TM_RESULT then match res with
    | some r => if (cx.intTyOf r).1 then some ⟨nodeVal r, W128.zero⟩ else none
    | none => none
  else if k = TM_LENRESULT then res.map fun r => ⟨nodeLen r, W128.zero⟩
  else none

def joined (a b : Option ValOff) (w : W128) : Option Goal :=
  match a, b with
  | some a, some b => match W128.addSub w b.k false RJ_OVERFLOW with
    | .ok w1 => match W128.addSub w1 a.k true RJ_OVERFLOW with
      | .ok w2 => some ⟨a.n, b.n, w2⟩
      | .error _ => none
    | .error _ => none
  | _, _ => none

def goalC (cx : Cx) (os : List Checked.Opnd) (res : Option Nat) (r : SumRow) : Option Goal :=
  joined (sideC cx os res r.ak r.ai) (sideC cx os res r.bk r.bi) r.w

def vowEdge (S : List Vow) (cx : Cx) (e : WEdge) (blk inst : Nat) : E (List Triple) :=
  match cx.directCall e.sa with
  | none => .error RJ_SOURCE
  | some (n, os, res) => do
    chk (cx.before e.sa blk inst) RJ_REGION
    chk (((cx.M.fns[n]?).map fun f => f.known.contractFailed) == some false) RJ_SOURCE
    if e.sk == SRC_FIELD_LOAD then match cx.directCall e.sb, res with
      | some (m, _, some r), some q => do
        chk (cx.before e.sb blk inst) RJ_REGION
        chk (m == n && decide (S.length < n)) RJ_SOURCE
        .ok [(nodeVal q, nodeVal r, W128.zero), (nodeVal r, nodeVal q, W128.zero)]
      | _, _ => .error RJ_SOURCE
    else match n with
    | 0 => .error RJ_SOURCE
    | j + 1 => match S[j]? with
      | none => .error RJ_SOURCE
      | some s =>
        if e.sk == SRC_ASSERT then match os[e.sb]? with
          | some c => if s.ks.contains e.sb then cx.cond c true [] else .error RJ_SOURCE
          | none => .error RJ_SOURCE
        else match (s.rows[e.sb]?).bind (goalC cx os res) with
          | some g => .ok [(g.a, g.b, g.w)]
          | none => .error RJ_SOURCE

def edgeOf (S : List Vow) (cx : Cx) (w : FnWitness) (ei blk inst : Nat) : E Unit :=
  match w.e[ei]? with
  | none => .error RJ_CHAIN
  | some e =>
    if e.sk == SRC_ASSERT || e.sk == SRC_ENSURES || e.sk == SRC_FIELD_LOAD then do
      let st ← vowEdge S cx e blk inst
      chk (has st e.frm e.to e.w) RJ_EDGE
    else cx.edge w ei blk inst

def proverOf (S : List Vow) (cx : Cx) (w : FnWitness) : Prover :=
  fun g elo en blk inst => provesWith (fun ei => edgeOf S cx w ei blk inst) w g elo en

theorem joined_iff {a b : Option ValOff} {w : W128} {g : Goal} (h : joined a b w = some g) : ∃ x y, a = some x ∧ b = some y ∧
    ∀ σ, GoalHolds σ g ↔ (nodeInt σ x.n + x.k.toInt) - (nodeInt σ y.n + y.k.toInt) ≤ w.toInt := by
  unfold joined at h
  split at h
  · rename_i x y
    split at h
    · rename_i w1 h1
      split at h
      · rename_i w2 h2
        cases h
        exact ⟨x, y, rfl, rfl, fun σ => goal_arith₂ h1 h2⟩
      · cases h
    · cases h
  · cases h

section
variable {M : Checked.Module} {w : FnWitness} {cx : Cx} {σ₀ σ : Checked.Env} {S : List Vow} {g : Nat → Int} {args : List Checked.Val}

theorem sideC_ok (hT : Checked.Typed cx.prog σ) {os : List Checked.Opnd} {ys : List Checked.Val} (hys : evalArgs cx.fn σ os = some ys)
    {res : Option Nat} {v : Option Checked.Val} (hv : Bound res v σ) {k i : Nat} {p : ValOff}
    (h : sideC cx os res k i = some p) : nodeInt σ p.n + p.k.toInt = termWith ys v k i := by
  unfold sideC at h
  split at h
  · rename_i hk; cases h; subst hk
    rw [nodeInt_NZERO, W128.zero_toInt, termWith_term (by decide) (by decide), termOn_zero]; rfl
  split at h
  · rename_i hk; subst hk
    rw [termWith_term (by decide) (by decide)]
    split at h
    · rename_i u hu
      split at h
      · rename_i ht
        cases h
        obtain ⟨x, hx, hs⟩ := Model.evalArgs_get hys hu
        obtain ⟨z, rfl, _⟩ := intTyOf_val hT ht (show σ u = some x from hs)
        rw [termOn_param hx, nodeInt_val _ (show σ u = _ from hs), W128.zero_toInt]; exact Int.add_zero z
      · cases h
    · rename_i c hu
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x, hx, hs⟩ := Model.evalArgs_get hys hu
      obtain ⟨c', e, h1, _⟩ := konst_spec hw
      cases e
      simp only [evalO, h1, Option.some.injEq] at hs
      subst hs
      rw [termOn_param hx, nodeInt_NZERO]; exact Int.zero_add _
    · cases h
  split at h
  · rename_i hk; subst hk
    rw [termWith_term (by decide) (by decide)]
    split at h
    · rename_i u hu
      cases h
      obtain ⟨x, hx, hs⟩ := Model.evalArgs_get hys hu
      rw [termOn_len hx, nodeInt_len _ (show σ u = _ from hs), W128.zero_toInt]; exact Int.add_zero _
    · rename_i n hu
      split at h
      · rename_i hn
        cases h
        obtain ⟨x, hx, hs⟩ := Model.evalArgs_get hys hu
        cases hs
        rw [termOn_len hx, nodeInt_NZERO, hn]; exact Int.zero_add _
      · cases h
    · cases h
  split at h
  · rename_i hk; subst hk
    split at h
    · rename_i r
      split at h
      · rename_i ht
        cases h
        obtain ⟨x, rfl, hs⟩ := hv r rfl
        obtain ⟨z, rfl, _⟩ := intTyOf_val hT ht hs
        rw [nodeInt_val _ hs, W128.zero_toInt]; simp [termWith]
      · cases h
    · cases h
  split at h
  · rename_i hk; subst hk
    cases res with
    | none => cases h
    | some r =>
      cases h
      obtain ⟨x, rfl, hs⟩ := hv r rfl
      rw [nodeInt_len _ hs, W128.zero_toInt]; simp [termWith, TM_RESULT, TM_LENRESULT]
  · cases h

theorem goalC_ok (hT : Checked.Typed cx.prog σ) {os : List Checked.Opnd} {ys : List Checked.Val} (hys : evalArgs cx.fn σ os = some ys)
    {res : Option Nat} {v : Option Checked.Val} (hv : Bound res v σ) {r : SumRow} {p : Goal} (h : goalC cx os res r = some p)
    (hr : RowOut ys v r) : GoalHolds σ p := by
  obtain ⟨x, y, hx, hy, hg⟩ := joined_iff h
  rw [hg, sideC_ok hT hys hv hx, sideC_ok hT hys hv hy]
  exact hr

theorem vow_call {blk inst i : Nat} (H : Here M w cx σ₀ blk inst i σ)
    (calls : ∀ d j I, d < cx.bs.length → (blockAt cx.bs d).insts[j]? = some I → AvailI cx.prog d j blk i → CallFact cx.prog (rel S g) I σ)
    {q n : Nat} {os : List Checked.Opnd} {res : Option Nat} (hd : cx.directCall q = some (n, os, res)) (hbf : cx.before q blk inst = true)
    (hg : ((cx.M.fns[n]?).map fun f => f.known.contractFailed) = some false) :
    ∃ I ys v, I.args = .func n :: os ∧ evalArgs cx.fn σ os = some ys ∧ rel S g n ys v ∧ Bound res v σ ∧
      ∃ d j, d < cx.bs.length ∧ (blockAt cx.bs d).insts[j]? = some I ∧ AvailI cx.prog d j blk i := by
  obtain ⟨I, hI, hop, ha, hres⟩ := directCall_res hd
  obtain ⟨d, k, hq⟩ := H.ok.instAt_some hI
  have ⟨hav, hIi, hdl⟩ := H.before hbf hq
  obtain ⟨xs, hx, hcall⟩ := calls d k I hdl hIi hav
  rw [ha] at hx
  obtain ⟨x, ys, rfl, h1, hys⟩ := evalArgs_cons hx
  cases h1
  have sem : instSem cx.prog.M cx.prog.fn I (.fn n :: ys) = .call n ys := by
    cases hf : cx.M.fns[n]? with
    | none => rw [hf] at hg; cases hg
    | some gf =>
      rw [hf] at hg
      have hg : gf.known.contractFailed = false := by simpa using hg
      simp only [instSem, hop, show cx.prog.M.fns[n]? = some gf from hf, hg, Bool.false_eq_true, ite_false]
  obtain ⟨v, hv, hb⟩ := hcall _ _ sem
  exact ⟨I, ys, v, ha, hys, hv, fun r hr => hb r (hres.trans hr), d, k, hdl, hIi, hav⟩

theorem vowEdge_sound {blk inst i : Nat} (H : Here M w cx σ₀ blk inst i σ)
    (calls : ∀ d j I, d < cx.bs.length → (blockAt cx.bs d).insts[j]? = some I → AvailI cx.prog d j blk i → CallFact cx.prog (rel S g) I σ)
    {e : WEdge} {st : List Triple} (h : vowEdge S cx e blk inst = .ok st) : StOk σ st := by
  unfold vowEdge at h
  cases hd : cx.directCall e.sa with
  | none => rw [hd] at h; cases h
  | some t =>
    obtain ⟨n, os, res⟩ := t
    rw [hd] at h
    simp only at h
    obtain ⟨hbf, h⟩ := chk_ok h
    obtain ⟨hg, h⟩ := chk_ok h
    have hg := eq_of_beq hg
    obtain ⟨I, ys, v, ha, hys, hv, hb, d, k, hdl, hIi, hav⟩ := vow_call H calls hd hbf hg
    by_cases hk : (e.sk == SRC_FIELD_LOAD) = true
    · rw [iteT hk] at h
      cases hd' : cx.directCall e.sb with
      | none => rw [hd'] at h; cases h
      | some t =>
      obtain ⟨m, os', res'⟩ := t
      rw [hd'] at h
      cases res' with
      | none => cases h
      | some r =>
      cases res with
      | none => cases h
      | some q =>
      simp only at h
      obtain ⟨hbf', h⟩ := chk_ok h
      obtain ⟨hm, h⟩ := chk_ok h
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      obtain ⟨rfl, hn⟩ := hm
      obtain ⟨_, ys', v', _, _, hv', hb', _⟩ := vow_call H calls hd' hbf' hg
      obtain ⟨j, hj⟩ : ∃ j, m = S.length + 1 + j := ⟨m - (S.length + 1), by omega⟩
      have e1 := hv.2 j hj
      have e2 := hv'.2 j hj
      obtain ⟨x, h1, h2⟩ := hb q rfl
      obtain ⟨y, h3, h4⟩ := hb' r rfl
      rw [e1] at h1; cases h1
      rw [e2] at h3; cases h3
      have a1 := nodeInt_val _ h2
      have a2 := nodeInt_val _ h4
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · show nodeInt σ (nodeVal q) - nodeInt σ (nodeVal r) ≤ _
        rw [a1, a2, W128.zero_toInt]; omega
      · show nodeInt σ (nodeVal r) - nodeInt σ (nodeVal q) ≤ _
        rw [a1, a2, W128.zero_toInt]; omega
    rw [iteF hk] at h
    cases n with
    | zero => cases h
    | succ j =>
    simp only at h
    split at h
    · cases h
    rename_i s hs
    obtain ⟨h1, h2⟩ := hv.1 j s rfl hs
    split at h
    · split at h
      · rename_i c ho
        split at h
        · rename_i hk
          obtain ⟨x, hy, hc'⟩ := Model.evalArgs_get hys ho
          rw [h1 _ (List.contains_iff_mem.mp hk)] at hy
          cases hy
          refine cond_sound H h ?_ (cond_of_true hc') (StOk.nil σ)
          intro u hu s hs
          have hdr : Reachable cx.bs d := hav.dom.reachable H.inv.reach
          have hmem : Checked.Opnd.val u ∈ I.args := by
            rw [ha, ← hu]; exact List.mem_cons_of_mem _ (List.mem_of_getElem? ho)
          obtain ⟨s', hs', hdu⟩ := H.wf.instUse d k I u hdr hdl hIi hmem
          rw [H.wf.uniqueDef u s s' hs hs']
          exact avail_of_domuse hav H.inv.reach hdu
        · cases h
      · cases h
    · split at h
      · rename_i p hp
        cases h
        obtain ⟨r, hr, hp⟩ := Option.bind_eq_some_iff.mp hp
        have := goalC_ok H.inv.typed hys hb hp (h2 r (List.mem_of_getElem? hr))
        intro t ht
        rcases List.mem_singleton.mp ht with rfl
        exact this
      · cases h

theorem proverOf_right (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ₀) (h₀ : Init cx.prog args σ₀) :
    Right cx (rel S g) σ₀ (proverOf S cx w) := by
  intro blk inst i σ hr hp p elo en h
  have H : Here M w cx σ₀ blk inst i σ := here_of hok hwf hpre h₀ hr hp
  have calls := call_facts (P := cx.prog) hwf h₀ hr
  refine provesWith_sound (fun ei e he hed => ?_) h
  unfold edgeOf at hed
  rw [he] at hed
  simp only at hed
  cases hs : (e.sk == SRC_ASSERT || e.sk == SRC_ENSURES || e.sk == SRC_FIELD_LOAD) with
  | true =>
    rw [hs, ite_eq_left rfl] at hed
    obtain ⟨st, hst, hed⟩ := E.bind_ok hed
    have := vowEdge_sound H calls hst _ (has_mem (chk_eq hed))
    exact this
  | false =>
    rw [hs, ite_eq_right Bool.false_ne_true] at hed
    exact edge_sound H he hed

theorem never_of (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ₀) (h₀ : Init cx.prog args σ₀) {r : CheckRow}
    {jump : Option Nat} (h : checkWith cx (proverOf S cx w) r none = .ok jump) : NeverFires cx.prog (rel S g) σ₀ r.inst :=
  checkWith_sound hok hwf hpre h₀ (proverOf_right hok hwf hpre h₀) h

end

end Ir.Elide
