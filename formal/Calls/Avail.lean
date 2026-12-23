import Calls.Accepted

open Checked Model W128

namespace Calls

section
variable {P : Prog} {C : CallRel} {args : List Val} {σ₀ : Env}

def Framed (Φ : Inst → Env → Prop) : Prop :=
  ∀ I σ σ', (∀ v, Opnd.val v ∈ I.args → σ' v = σ v) → (∀ r, I.res = some r → σ' r = σ r) → Φ I σ → Φ I σ'

def Settled (P : Prog) (C : CallRel) (Φ : Inst → Env → Prop) : Prop :=
  ∀ b i I xs σ b' i' σ', evalArgs P.fn σ I.args = some xs → IStep P C b i σ I xs (.run b' i' σ') →
    (∀ v, Opnd.val v ∈ I.args → σ' v = σ v) → Φ I σ'

theorem avail_jump (hwf : WF P.bs) {Φ : Inst → Env → Prop} (hf : Framed Φ) {σ : Env} {b t : Nat} {B' : Block}
    {xs : List Val} (hI : Inv P σ₀ b (blockAt P.bs b).insts.length σ) (he : t ∈ (blockAt P.bs b).term.succs)
    (hB' : P.bs[t]? = some B')
    (h : ∀ d j I, d < P.bs.length → (blockAt P.bs d).insts[j]? = some I →
      AvailI P d j b (blockAt P.bs b).insts.length → Φ I σ) :
    ∀ d j I, d < P.bs.length → (blockAt P.bs d).insts[j]? = some I → AvailI P d j t 0 → Φ I (bindAll B'.params xs σ) := by
  have hedge : Edge P.bs b t := ⟨hI.blk, he⟩
  have htr : Reachable P.bs t := hI.reach.step hedge
  have hpar : ∀ v, v ∈ B'.params → ∃ k, IsDef P.bs v (.param t k) := fun v hv =>
    mem_params_def (lt_of_get hB') (by rw [blockAt_of hB']; exact hv)
  intro d j I hd hI' ha
  rcases ha with ⟨_, h⟩ | ⟨hne, hdom⟩
  · omega
  have hdb : Dom P.bs d b := hdom.edge hne hedge
  have hdr : Reachable P.bs d := hdom.reachable htr
  have ha' : AvailI P d j b (blockAt P.bs b).insts.length := by
    by_cases e : d = b
    · subst e; exact .inl ⟨rfl, get_lt hI'⟩
    · exact .inr ⟨e, hdb⟩
  refine hf I σ _ ?_ ?_ (h d j I hd hI' ha')
  · intro v hv
    apply bindAll_notin
    intro hm
    obtain ⟨k, hk⟩ := hpar v hm
    obtain ⟨s, hs, hu⟩ := hwf.instUse d j I v hdr hd hI' hv
    have := hwf.uniqueDef v _ _ hs hk
    subst this
    exact hne (Dom.antisymm hdr hdom hu)
  · intro v hv
    apply bindAll_notin
    intro hm
    obtain ⟨k, hk⟩ := hpar v hm
    have := hwf.uniqueDef v (.inst d j) _ ⟨hd, I, hI', hv⟩ hk
    cases this

theorem avail_reach (hwf : WF P.bs) {Φ : Inst → Env → Prop} (hf : Framed Φ) (hs : Settled P C Φ)
    (h₀ : Init P args σ₀) {b i : Nat} {σ : Env} (h : Reach P C σ₀ (.run b i σ)) :
    ∀ d j I, d < P.bs.length → (blockAt P.bs d).insts[j]? = some I → AvailI P d j b i → Φ I σ := by
  suffices ∀ s, Reach P C σ₀ s → ∀ b i σ, s = .run b i σ → ∀ d j I, d < P.bs.length →
      (blockAt P.bs d).insts[j]? = some I → AvailI P d j b i → Φ I σ from this _ h b i σ rfl
  intro s hr
  induction hr with
  | init =>
    intro b i σ e; cases e
    intro d j I _ _ ha
    rcases ha with ⟨_, h⟩ | ⟨e, h⟩
    · omega
    · exact absurd (Dom.zero h) e
  | @step s s' hr hst ih =>
    intro b' i' σ' e; subst e
    obtain ⟨b, i, σ, rfl⟩ := hst.from_run
    have ih := ih b i σ rfl
    have hI := inv_reach hwf h₀ hr
    cases hst with
    | @inst _ _ _ B I xs _ hB hIi hx his =>
      have hbB := blockAt_of hB
      have hIb : (blockAt P.bs b).insts[i]? = some I := by rw [hbB]; exact hIi
      obtain ⟨e1, e2, hcase⟩ := his.run_inv
      subst e1 e2
      have hkeep : ∀ v, Opnd.val v ∈ I.args → σ' v = σ v := by
        intro v hv
        rcases hcase with ⟨_, e3, _⟩ | ⟨r, x, hr', _, e3, _⟩
        · rw [e3]
        · rw [e3]
          apply upd_other
          intro e; subst e
          obtain ⟨s, hs, hu⟩ := hwf.instUse b' i I v hI.reach hI.blk hIb hv
          have := hwf.uniqueDef v s (.inst b' i) hs ⟨hI.blk, I, hIb, hr'⟩
          subst this
          rcases hu with ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact h rfl
      intro d j I' hd hI' ha
      by_cases hpos : d = b' ∧ j = i
      · obtain ⟨e1, e2⟩ := hpos
        rw [e1, e2, hIb] at hI'; cases hI'
        exact hs b' i I xs σ b' (i + 1) σ' hx his hkeep
      · have ha' : AvailI P d j b' i := by
          rcases ha with ⟨e, hj⟩ | h
          · exact .inl ⟨e, by subst e; omega⟩
          · exact .inr h
        rcases hcase with ⟨_, e3, _⟩ | ⟨r, x, hr', _, e3, _⟩
        · rw [e3]; exact ih d j I' hd hI' ha'
        · have ⟨h1, h2⟩ := avail_not_mention hwf hI.reach hI.blk hIb hr' hd hI' ha'
          rw [e3]
          exact hf I' σ _ (fun v hv => upd_other _ _ (h1 v hv)) (fun v hv => upd_other _ _ (h2 v hv)) (ih d j I' hd hI' ha')
    | @br _ _ B t as _ hB hterm hj =>
      obtain ⟨B', xs, hB', _, hp, he⟩ := hj
      cases he
      have hbB := blockAt_of hB
      rw [← hbB] at ih hI
      exact avail_jump hwf hf hI (by rw [hbB, hterm]; simp [Term.succs]) hB' ih
    | @cbrT _ _ B c t ta f fa _ hB hterm _ hj =>
      obtain ⟨B', xs, hB', _, hp, he⟩ := hj
      cases he
      have hbB := blockAt_of hB
      rw [← hbB] at ih hI
      exact avail_jump hwf hf hI (by rw [hbB, hterm]; simp [Term.succs]) hB' ih
    | @cbrF _ _ B c t ta f fa _ hB hterm _ hj =>
      obtain ⟨B', xs, hB', _, hp, he⟩ := hj
      cases he
      have hbB := blockAt_of hB
      rw [← hbB] at ih hI
      exact avail_jump hwf hf hI (by rw [hbB, hterm]; simp [Term.succs]) hB' ih
    | @sw _ _ B sc ts t as _ hB hterm hmem hj =>
      obtain ⟨B', xs, hB', _, hp, he⟩ := hj
      cases he
      have hbB := blockAt_of hB
      rw [← hbB] at ih hI
      exact avail_jump hwf hf hI (by rw [hbB, hterm]; simp [Term.succs]; exact ⟨_, hmem⟩) hB' ih

def CallFact (P : Prog) (C : CallRel) (I : Inst) (σ : Env) : Prop :=
  ∃ xs, evalArgs P.fn σ I.args = some xs ∧ ∀ g ys, instSem P.M P.fn I xs = .call g ys →
    ∃ v, C g ys v ∧ ∀ r, I.res = some r → ∃ x, v = some x ∧ σ r = some x

theorem callFact_framed : Framed (CallFact P C) := by
  intro I σ σ' h1 h2 ⟨xs, hx, h⟩
  refine ⟨xs, by rw [evalArgs_frame h1]; exact hx, fun g ys hs => ?_⟩
  obtain ⟨v, hc, hr⟩ := h g ys hs
  refine ⟨v, hc, fun r e => ?_⟩
  obtain ⟨x, hv, hσ⟩ := hr r e
  exact ⟨x, hv, by rw [h2 r e]; exact hσ⟩

theorem callFact_settled : Settled P C (CallFact P C) := by
  intro b i I xs σ b' i' σ' hx his hk
  refine ⟨xs, by rw [evalArgs_frame hk]; exact hx, fun g ys hs => ?_⟩
  cases his with
  | val h => rw [hs] at h; cases h
  | unit h => rw [hs] at h; cases h
  | anyVal h => rw [hs] at h; cases h
  | anyUnit h => rw [hs] at h; cases h
  | callVal h hc hr _ =>
    rw [hs] at h; cases h
    exact ⟨_, hc, fun r e => by rw [hr] at e; cases e; exact ⟨_, rfl, upd_same _ _ _⟩⟩
  | callUnit h hc hr =>
    rw [hs] at h; cases h
    exact ⟨_, hc, fun r e => by rw [hr] at e; cases e⟩

theorem call_facts (hwf : WF P.bs) (h₀ : Init P args σ₀) {b i : Nat} {σ : Env} (h : Reach P C σ₀ (.run b i σ)) :
    ∀ d j I, d < P.bs.length → (blockAt P.bs d).insts[j]? = some I → AvailI P d j b i → CallFact P C I σ :=
  avail_reach hwf callFact_framed callFact_settled h₀ h

theorem passed_branch (hwf : WF P.bs) (h₀ : Init P args σ₀) {t u : Nat} {c : Opnd} {f : Nat} {ta fa : List Opnd}
    (hu : UniqPred P t u) (ht : (blockAt P.bs u).term = .cbr c t ta f fa) (hne : t ≠ f) {b i : Nat} {σ : Env}
    (h : Reach P C σ₀ (.run b i σ)) (hd : Dom P.bs t b) :
    ∃ σ', Reach P C σ₀ (.run u (blockAt P.bs u).insts.length σ') ∧ condVal P.fn σ' c = some true := by
  suffices ∀ s, Reach P C σ₀ s → ∀ b i σ, s = .run b i σ → Dom P.bs t b →
      ∃ σ', Reach P C σ₀ (.run u (blockAt P.bs u).insts.length σ') ∧ condVal P.fn σ' c = some true from this _ h b i σ rfl hd
  intro s hr
  induction hr with
  | init =>
    intro b i σ e hd; cases e
    exact absurd (Dom.zero hd) hu.1
  | @step s s' hr hst ih =>
    intro b' i' σ' e hd; subst e
    obtain ⟨b, i, σ, rfl⟩ := hst.from_run
    have hI := inv_reach hwf h₀ hr
    have hjump : ∀ {B : Block}, P.bs[b]? = some B → b' ∈ B.term.succs →
        (t = b' → ∃ σ', Reach P C σ₀ (.run u (blockAt P.bs u).insts.length σ') ∧ condVal P.fn σ' c = some true) →
        ∃ σ', Reach P C σ₀ (.run u (blockAt P.bs u).insts.length σ') ∧ condVal P.fn σ' c = some true := by
      intro B hB hs hlast
      by_cases e : t = b'
      · exact hlast e
      · exact ih b i σ rfl (hd.edge e ⟨hI.blk, by rw [blockAt_of hB]; exact hs⟩)
    have hsame : ∀ {B : Block}, P.bs[b]? = some B → b' ∈ B.term.succs → t = b' → b = u := by
      intro B hB hs e
      subst e
      exact hu.2.2 b hI.reach ⟨hI.blk, by rw [blockAt_of hB]; exact hs⟩
    cases hst with
    | @inst _ _ _ B I xs _ hB hIi hx his =>
      obtain ⟨e1, _, _⟩ := his.run_inv
      subst e1
      exact ih b' i σ rfl hd
    | @br _ _ B t' as _ hB hterm hj =>
      obtain ⟨_, _, _, _, _, he⟩ := hj
      cases he
      have hs : b' ∈ B.term.succs := by rw [hterm]; simp [Term.succs]
      refine hjump hB hs (fun e => ?_)
      have := hsame hB hs e
      subst this
      rw [blockAt_of hB, hterm] at ht; cases ht
    | @cbrT _ _ B c' t' ta' f' fa' _ hB hterm hc hj =>
      obtain ⟨_, _, _, _, _, he⟩ := hj
      cases he
      have hs : b' ∈ B.term.succs := by rw [hterm]; simp [Term.succs]
      refine hjump hB hs (fun e => ?_)
      have := hsame hB hs e
      subst this
      have ht' := ht
      rw [blockAt_of hB, hterm] at ht'; cases ht'
      exact ⟨σ, by rw [blockAt_of hB]; exact hr, hc⟩
    | @cbrF _ _ B c' t' ta' f' fa' _ hB hterm hc hj =>
      obtain ⟨_, _, _, _, _, he⟩ := hj
      cases he
      have hs : b' ∈ B.term.succs := by rw [hterm]; simp [Term.succs]
      refine hjump hB hs (fun e => ?_)
      have := hsame hB hs e
      subst this
      have ht' := ht
      rw [blockAt_of hB, hterm] at ht'; cases ht'
      exact absurd e hne
    | @sw _ _ B sc ts t' as _ hB hterm hmem hj =>
      obtain ⟨_, _, _, _, _, he⟩ := hj
      cases he
      have hs : b' ∈ B.term.succs := by rw [hterm]; simp [Term.succs]; exact ⟨_, hmem⟩
      refine hjump hB hs (fun e => ?_)
      have := hsame hB hs e
      subst this
      rw [blockAt_of hB, hterm] at ht; cases ht

end

end Calls
