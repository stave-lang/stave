import Checked.OpSem

/-! # Each source states only true facts at the point (`BRANCH`, `CHECK`, `RANGE`, `REQUIRES`) -/

namespace Checked

open W128

def StOk (σ : Env) (st : List Triple) : Prop := ∀ t ∈ st, TripleHolds σ t

theorem StOk.nil (σ : Env) : StOk σ [] := fun _ h => by simp at h

theorem StOk.push {σ : Env} {st : List Triple} {f t : Node} {w' : W128} (h : StOk σ st)
    (hn : nodeInt σ f - nodeInt σ t ≤ w'.toInt) : StOk σ (push st f t w') := by
  intro x hx
  rcases push_mem hx with e | e
  · exact h x e
  · subst e; exact hn

theorem eqK_fact {σ : Env} {st : List Triple} {a : Node} {o : ValOff} {c : W128} {sub : Bool}
    (ho : B64 o.k.toInt) (hc : B64 c.toInt)
    (he : nodeInt σ a = nodeInt σ o.n + o.k.toInt + (if sub then -c.toInt else c.toInt))
    (hst : StOk σ st) : StOk σ (pushEqK st a o c sub) := by
  unfold pushEqK
  simp only
  have hk : (if sub then subRaw o.k c else addRaw o.k c).toInt = o.k.toInt + (if sub then -c.toInt else c.toInt) := by
    cases sub
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact addRaw_sm (b100 ho) (b100 hc)
    · simp only [↓reduceIte]; rw [subRaw_sm (b100 ho) (b100 hc)]; omega
  have hb : B100 (o.k.toInt + (if sub then -c.toInt else c.toInt)) := by
    cases sub
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact b100_add ho hc
    · simp only [↓reduceIte]; have := b100_sub ho hc; rw [Int.sub_eq_add_neg] at this; exact this
  have hn := negRaw_sm (a := if sub then subRaw o.k c else addRaw o.k c) (by rw [hk]; exact hb)
  generalize (if sub then subRaw o.k c else addRaw o.k c) = kc at hk hn
  generalize (if sub then -c.toInt else c.toInt) = C at he hk hb
  refine (hst.push ?_).push ?_
  · rw [hk]; clear hk hn hb ho hc; omega
  · rw [hn, hk]; clear hk hn hb ho hc; omega

theorem b64_zero : B64 zero.toInt := by rw [zero_toInt]; unfold B64; omega

theorem pairEq_fact {σ : Env} {st : List Triple} {a b : Node} (he : nodeInt σ a = nodeInt σ b) (hst : StOk σ st) :
    StOk σ (pushPairEq st a b) :=
  eqK_fact (o := ⟨b, zero⟩) (c := zero) (sub := false) b64_zero b64_zero
    (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [zero_toInt]; omega) hst

theorem nodeInt_congr {σ σ' : Env} {n : Node} (h : σ n.a = σ' n.a) : nodeInt σ n = nodeInt σ' n := by
  unfold nodeInt; rw [h]

/-- An int-typed value (or nothing) is in its type's range. -/
theorem nodeVal_range {cx : Cx} {σ : Env} {v : Nat} (hT : Typed cx.prog σ) (ht : (cx.intTyOf v).1 = true) :
    loZ (cx.intTyOf v).2.1 (cx.intTyOf v).2.2 ≤ nodeInt σ (nodeVal v) ∧
    nodeInt σ (nodeVal v) ≤ hiZ (cx.intTyOf v).2.1 (cx.intTyOf v).2.2 := by
  cases hv : σ v with
  | none =>
    have : nodeInt σ (nodeVal v) = 0 := by simp [nodeInt, nodeVal, hv]
    rw [this]
    exact ⟨loZ_le_zero _ _, zero_le_hiZ _ _ (intTyOf_width v ht)⟩
  | some x =>
    obtain ⟨z, rfl, h1, h2⟩ := intTyOf_val hT ht hv
    rw [nodeInt_val σ hv]; exact ⟨h1, h2⟩

theorem one_fact {σ : Env} {a b : ValOff} {g : Goal} {x y : Int} (hg : leGoal a b one = .ok g)
    (hx : x = nodeInt σ a.n + a.k.toInt) (hy : y = nodeInt σ b.n + b.k.toInt) (hxy : x < y) :
    nodeInt σ g.a - nodeInt σ g.b ≤ g.w.toInt := by
  have ⟨e1, e2, e3⟩ := leGoal_spec hg
  rw [e1, e2, e3, one_toInt]; omega

section
variable {M : Module} {w : FnWitness} {cx : Cx} {σ0 σ : Env} {blk inst i : Nat}

/-! ## BRANCH -/

theorem inEdges_one {bs : List Block} {reach : Nat → Bool} {t : Nat} (h : (inEdges bs reach t).length = 1) :
    ∃ u fl, inEdges bs reach t = [(u, fl)] := by
  match e : inEdges bs reach t, h with
  | [(u, fl)], _ => exact ⟨u, fl, rfl⟩

theorem stBranch_sound (H : Here M w cx σ0 blk inst i σ) {t : Nat} {st : List Triple}
    (h : cx.stBranch t blk = .ok st) : StOk σ st := by
  unfold Cx.stBranch at h
  simp only at h
  by_cases hc : (decide (0 < t) && decide (t < cx.nb) && cx.reach t && cx.inCount t == 1) = true
  · rw [iteT hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨ht0, htn⟩, htr⟩, hcnt⟩ := hc
    rw [H.ok.hinCount] at hcnt
    obtain ⟨u, fl, hL⟩ := inEdges_one hcnt
    have hfrom : cx.inFrom t = some u := by rw [H.ok.hinFrom, hL]; rfl
    have hthen : cx.inThen t = fl := by rw [H.ok.hinThen, hL]; rfl
    rw [hfrom] at h
    simp only at h
    have hmem : (u, fl) ∈ inEdges cx.bs cx.reach t := by rw [hL]; simp
    obtain ⟨hul, hur, hst⟩ := mem_inEdges.mp hmem
    cases hterm : (blockAt cx.bs u).term with
    | cbr c tt ta ff fa =>
      rw [hterm] at h
      simp only at h
      by_cases he : (!cx.encloses t blk) = true
      · rw [iteT he] at h; cases h
      rw [iteF he] at h
      have hdom : Dom cx.bs t blk := H.ok.enc t blk (by simpa using he)
      have htR : Reachable cx.bs t := hdom.reachable H.inv.reach
      rw [hterm] at hst
      simp only [Term.succsThen, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hst
      -- `u` is the only reachable predecessor
      have huniq : ∀ w', Reachable cx.bs w' → Edge cx.bs w' t → w' = u := by
        intro w' hw he'
        obtain ⟨fl', hfl'⟩ := mem_succs_iff.mp he'.2
        have := (H.ok.reachS w' hw).1
        have hm : (w', fl') ∈ inEdges cx.bs cx.reach t := mem_inEdges.mpr ⟨he'.1, this, hfl'⟩
        rw [hL] at hm; simp at hm; exact hm.1
      have hedge : Edge cx.bs u t := ⟨hul, by rw [hterm]; simp [Term.succs]; rcases hst with ⟨e, _⟩ | ⟨e, _⟩ <;> simp [e]⟩
      have hU : UniqPred cx.prog t u := ⟨by omega, hedge, huniq⟩
      have hne : tt ≠ ff := by
        intro e; subst e
        have h1 : (u, true) ∈ inEdges cx.bs cx.reach t :=
          mem_inEdges.mpr ⟨hul, hur, by rw [hterm]; simp [Term.succsThen]; rcases hst with ⟨e, _⟩ | ⟨e, _⟩ <;> simp [e]⟩
        have h2 : (u, false) ∈ inEdges cx.bs cx.reach t :=
          mem_inEdges.mpr ⟨hul, hur, by rw [hterm]; simp [Term.succsThen]; rcases hst with ⟨e, _⟩ | ⟨e, _⟩ <;> simp [e]⟩
        rw [hL] at h1 h2; cases fl <;> simp at h1 h2
      have ⟨hb1, hb2⟩ := H.inv.branch t u c tt ta ff fa hU hterm hne hdom
      have hβ : condVal cx.fn σ c = some (cx.inThen t) := by
        rw [hthen]
        rcases hst with ⟨e, rfl⟩ | ⟨e, rfl⟩
        · exact hb1 e
        · exact hb2 e
      refine cond_sound H h ?_ hβ (StOk.nil σ)
      intro v hv s hs
      have ⟨h1, h2⟩ := cond_site H.wf hU hterm htR hv hs
      cases s with
      | param d k => exact h1.trans hdom
      | inst d j =>
        refine .inr ⟨?_, h1.trans hdom⟩
        intro e; subst e
        exact h2 (Dom.antisymm (h1.reachable htR) h1 hdom)
    | _ => rw [hterm] at h; simp only at h; cases h
  · rw [iteF hc] at h; cases h

/-! ## CHECK -/

theorem stCheck_sound (H : Here M w cx σ0 blk inst i σ) {q : Nat} {st : List Triple}
    (h : cx.stCheck q blk inst = .ok st) : StOk σ st := by
  unfold Cx.stCheck at h
  cases hI : cx.instAt q with
  | none => rw [hI] at h; cases h
  | some I =>
    rw [hI] at h
    simp only at h
    by_cases hop : (I.op != .checkBounds) = true
    · rw [iteT hop] at h; cases h
    rw [iteF hop] at h
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hop
    match ha : I.args, h with
    | [o0, o1], h =>
      simp only at h
      by_cases hb : (!cx.before q blk inst) = true
      · rw [iteT hb] at h; cases h
      rw [iteF hb] at h
      obtain ⟨px, hpx, h⟩ := E.bind_ok h
      obtain ⟨py, hpy, h⟩ := E.bind_ok h
      obtain ⟨g, hg, h⟩ := E.bind_ok h
      obtain ⟨d, j, hq⟩ := H.ok.instAt_some hI
      have ⟨hav, hins, hd⟩ := H.before (by simpa using hb) hq
      have hpost := H.post hav hd hins
      obtain ⟨xs, hxs⟩ := hpost.args
      rw [ha] at hxs
      obtain ⟨x0, x1, rfl, h0, h1⟩ := evalArgs_two hxs
      rw [← ha] at hxs
      have ⟨hkx, dx⟩ := uOp_spec H.inv.typed hpx
      have ⟨hky, dy⟩ := uOp_spec H.inv.typed hpy
      obtain ⟨z0, rfl, ez0, l0, _⟩ := dx x0 h0
      obtain ⟨z1, rfl, ez1, l1, _⟩ := dy x1 h1
      have hlt : z0 < z1 := by
        have hs := instSem_checkBounds (M := cx.prog.M) (fn := cx.prog.fn) (a := z0) (b := z1) hop
        by_cases e : 0 ≤ z0 ∧ z0 < z1
        · exact e.2
        · rw [iteF e, iteT ⟨l0, l1⟩] at hs
          exact absurd hs (hpost.notTrap hxs _)
      have hst0 : StOk σ (push [] g.a g.b g.w) := (StOk.nil σ).push (one_fact hg ez0 ez1 hlt)
      cases hp : cx.pair o0 o1 with
      | error => rw [hp] at h; simp only at h; cases h; exact hst0
      | ok r =>
        obtain ⟨r1, r2, ut⟩ := r
        rw [hp] at h
        cases ut
        · simp only at h; cases h; exact hst0
        · simp only at h; cases h
          intro t ht
          have hav1 : ∀ v, o1 = .val v → AvailV cx.prog v blk i := fun v e =>
            availV_of_use H.wf hav H.inv.reach hd hins (by rw [ha, e]; simp)
          rcases pushSubsat_sound (isRhs := true) (py := px) H hkx hkx hav1 (by
            intro x hx
            have hx' : evalO cx.fn σ o1 = some x := hx
            have h1' : evalO cx.fn σ o1 = some (.int z1) := h1
            rw [h1'] at hx'; cases hx'
            exact ⟨z1, rfl, fun _ => ⟨by rw [← ez0]; exact l0, by rw [← ez0]; exact hlt⟩, by simp⟩) t ht with e | e
          · exact hst0 t e
          · exact e
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp only at h; cases h

/-! ## RANGE -/

theorem range_fact {σ : Env} {z lo hi : Int} {r : W128 × W128} (h1 : r.1.toInt = lo) (h2 : r.2.toInt = hi)
    (hlo : -(2 ^ 63 : Int) ≤ lo) (_hhi : hi ≤ 2 ^ 64 - 1) (hz : lo ≤ z ∧ z ≤ hi) {v : Nat}
    (hv : nodeInt σ (nodeVal v) = z) :
    StOk σ (push (push [] NZERO (nodeVal v) (negRaw r.1)) (nodeVal v) NZERO r.2) := by
  have hn : (negRaw r.1).toInt = -lo := by rw [negRaw_exact _ (by omega), h1]
  refine ((StOk.nil σ).push ?_).push ?_
  · rw [nodeInt_NZERO, hn, hv]; omega
  · rw [nodeInt_NZERO, h2, hv]; omega

theorem stRange_sound (H : Here M w cx σ0 blk inst i σ) {v : Nat} {st : List Triple}
    (h : cx.stRange v blk inst = .ok st) : StOk σ st := by
  unfold Cx.stRange at h
  by_cases ht : (!(cx.intTyOf v).1) = true
  · rw [iteT ht] at h; cases h
  rw [iteF ht] at h
  by_cases hav : (!cx.availAt v blk inst) = true
  · rw [iteT hav] at h; cases h
  rw [iteF hav] at h
  cases h
  have ht' : (cx.intTyOf v).1 = true := by simpa using ht
  have hw := intTyOf_width v ht'
  have ⟨r1, r2⟩ := intRange_toInt (cx.intTyOf v).2.1 _ hw
  have ⟨b1, b2, _⟩ := width_bounds (cx.intTyOf v).2.1 hw
  exact range_fact r1 r2 b1 b2 (nodeVal_range H.inv.typed ht') rfl

/-! ## REQUIRES -/

theorem sumTerm_entry {cx : Cx} {targ tk ti : Nat} {args : List Opnd} {vo : ValOff}
    (h : cx.sumTerm false targ args none tk ti = .ok vo) :
    vo.n.k = ND_ZERO ∨ vo.n.a ∈ (blockAt cx.bs 0).params := by
  unfold Cx.sumTerm at h
  simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h0 : (tk == TM_ZERO) = true
  · rw [iteT h0] at h; cases h; exact .inl rfl
  rw [iteF h0] at h
  by_cases h1 : (tk == TM_PARAM) = true
  · rw [iteT h1] at h
    cases hp : (blockAt cx.bs 0).params[ti]? with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h; simp only at h
      split at h
      · cases h; exact .inr (List.mem_of_getElem? hp)
      · cases h
  rw [iteF h1, iteF h1] at h
  by_cases h2 : (tk == TM_LENPARAM) = true
  · rw [iteT h2] at h
    cases hp : (blockAt cx.bs 0).params[ti]? with
    | none => rw [hp] at h; cases h
    | some p => rw [hp] at h; cases h; exact .inr (List.mem_of_getElem? hp)
  rw [iteF h2, iteF h2] at h
  cases h

theorem preGoal_entry {cx : Cx} {w : FnWitness} {k : Nat} {g : Goal} (h : cx.preGoal w false 0 [] k = .ok g) :
    (g.a.k = ND_ZERO ∨ g.a.a ∈ (blockAt cx.bs 0).params) ∧ (g.b.k = ND_ZERO ∨ g.b.a ∈ (blockAt cx.bs 0).params) := by
  unfold Cx.preGoal at h
  cases hr : w.pre[k]? with
  | none => rw [hr] at h; cases h
  | some row =>
    rw [hr] at h
    simp only at h
    unfold Cx.sumGoal at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨w1, _, h⟩ := E.bind_ok h
    obtain ⟨w2, _, h⟩ := E.bind_ok h
    cases h
    exact ⟨sumTerm_entry ha, sumTerm_entry hb⟩

theorem entry_node {P : Prog} {σ0 σ : Env} {b i : Nat} (hI : Inv P σ0 b i σ) {n : Node}
    (h : n.k = ND_ZERO ∨ n.a ∈ (blockAt P.bs 0).params) : nodeInt σ n = nodeInt σ0 n := by
  rcases h with h | h
  · rw [nodeInt_zeroK σ h, nodeInt_zeroK σ0 h]
  · exact nodeInt_congr (hI.entry _ h)

theorem stRequires_sound (H : Here M w cx σ0 blk inst i σ) {k : Nat} {st : List Triple}
    (h : cx.stRequires w k = .ok st) : StOk σ st := by
  unfold Cx.stRequires at h
  by_cases hc : (!cx.assume || decide (k ≥ w.pre.length)) = true
  · rw [iteT hc] at h; cases h
  rw [iteF hc] at h
  have has : cx.assume = true := by simp at hc; exact hc.1
  obtain ⟨g, hg, h⟩ := E.bind_ok h
  cases h
  have hpre := H.pre has k g hg
  have ⟨ea, eb⟩ := preGoal_entry hg
  refine (StOk.nil σ).push ?_
  rw [entry_node H.inv ea, entry_node H.inv eb]
  exact hpre

end

end Checked
