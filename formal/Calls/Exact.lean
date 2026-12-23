import Calls.EnsuresSound

open Checked Model W128

namespace Calls

def Paired (st : List Triple) : Prop :=
  ∀ x ∈ st, ∃ (a b : Node) (k : W128), (a, b, k) ∈ st ∧ (b, a, negRaw k) ∈ st ∧ (x = (a, b, k) ∨ x = (b, a, negRaw k))

theorem push_fits {st : List Triple} {f t : Node} {w : W128} (h : st.length < 4) : push st f t w = st ++ [(f, t, w)] := by
  unfold push; exact iteF (by omega)

theorem pushEqK_fits {st : List Triple} {a : Node} {o : ValOff} {c : W128} {sub : Bool} (h : st.length ≤ 2) :
    ∃ k, pushEqK st a o c sub = st ++ [(a, o.n, k), (o.n, a, negRaw k)] := by
  refine ⟨if sub then subRaw o.k c else addRaw o.k c, ?_⟩
  unfold pushEqK
  simp only
  rw [push_fits (st := st) (by omega), push_fits (by rw [List.length_append]; simp; omega), List.append_assoc]
  rfl

theorem Paired.pushEqK {st : List Triple} (h : Paired st) {a : Node} {o : ValOff} {c : W128} {sub : Bool}
    (hl : st.length ≤ 2) : Paired (Checked.pushEqK st a o c sub) := by
  obtain ⟨k, e⟩ := pushEqK_fits (a := a) (o := o) (c := c) (sub := sub) hl
  rw [e]
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨a', b', k', h1, h2, h3⟩ := h x hx
    exact ⟨a', b', k', List.mem_append_left _ h1, List.mem_append_left _ h2, h3⟩
  · refine ⟨a, o.n, k, List.mem_append_right _ (by simp), List.mem_append_right _ (by simp), ?_⟩
    simpa using hx

theorem Paired.nil : Paired [] := fun _ h => by cases h

theorem Paired.exact {σ : Env} {st : List Triple} (h : Paired st) (hs : StOk σ st) {f t : Node} {w : W128}
    (hm : (f, t, w) ∈ st) : nodeInt σ f - nodeInt σ t = w.toInt := by
  obtain ⟨a, b, k, h1, h2, h3⟩ := h _ hm
  have g1 := hs _ h1
  have g2 := hs _ h2
  unfold TripleHolds at g1 g2
  simp only at g1 g2
  have hk : k.toInt ≠ -(2 ^ 127 : Int) := by
    intro e
    have h5 := negRaw_mod k
    have h6 := toInt_lo (negRaw k); have h7 := toInt_hi (negRaw k)
    omega
  rw [negRaw_exact _ hk] at g2
  rcases h3 with e | e <;> cases e
  · omega
  · rw [negRaw_exact _ hk]; omega

def ExactSource (sk : Nat) : Prop := sk = SRC_ARITH ∨ sk = SRC_SLICE_LEN ∨ sk = SRC_SLICE_MAKE ∨ sk = SRC_CAST

section
variable {M : Module} {w : FnWitness} {cx : Cx} {σ₀ σ : Env} {blk inst i : Nat}

theorem stArith_paired {v : Nat} {I : Inst} {st : List Triple} (h : cx.stArith v I = .ok st) : Paired st := by
  unfold Cx.stArith at h
  by_cases ht : (!(cx.intTyOf v).1) = true
  · rw [iteT ht] at h; cases h
  rw [iteF ht] at h
  match ha : I.args, h with
  | [o0, o1], h =>
    simp only at h
    obtain ⟨st1, h1, h⟩ := E.bind_ok h
    obtain ⟨st2, h2, h⟩ := E.bind_ok h
    have hs1 : Paired st1 ∧ st1.length ≤ 2 := by
      unfold Cx.arithXC at h1
      split at h1
      · split at h1
        · obtain ⟨xo, _, h1⟩ := E.bind_ok h1
          cases h1
          refine ⟨Paired.nil.pushEqK (by simp), ?_⟩
          rename_i cy _ _ _
          obtain ⟨k, e⟩ := pushEqK_fits (st := []) (a := nodeVal v) (o := xo) (c := cy) (sub := I.op == .sub) (by simp)
          rw [e]; simp
        · cases h1; exact ⟨Paired.nil, by simp⟩
      · cases h1; exact ⟨Paired.nil, by simp⟩
    have hs2 : Paired st2 := by
      unfold Cx.arithCY at h2
      split at h2
      · obtain ⟨yo, _, h2⟩ := E.bind_ok h2
        cases h2
        exact hs1.1.pushEqK hs1.2
      · cases h2; exact hs1.1
    by_cases hz : (st2.length == 0) = true
    · rw [iteT hz] at h; cases h
    · rw [iteF hz] at h; cases h; exact hs2
  | [], h | [_], h | _ :: _ :: _ :: _, h => simp only at h; cases h

theorem stSliceLen_paired {v : Nat} {I : Inst} {st : List Triple} (h : cx.stSliceLen v I = .ok st) : Paired st := by
  unfold Cx.stSliceLen at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact Paired.nil.pushEqK (by simp)
  · cases h

theorem stSliceMake_paired {v : Nat} {I : Inst} {st : List Triple} (h : cx.stSliceMake v I = .ok st) : Paired st := by
  unfold Cx.stSliceMake at h
  split at h
  · split at h
    · cases h
    · obtain ⟨n, _, h⟩ := E.bind_ok h
      cases h; exact Paired.nil.pushEqK (by simp)
  · cases h

theorem stCast_paired {v : Nat} {I : Inst} {st : List Triple} (h : cx.stCast v I = .ok st) : Paired st := by
  unfold Cx.stCast at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact Paired.nil.pushEqK (by simp)
  · cases h

theorem stated_paired {e : WEdge} (hs : ExactSource e.sk) {st : List Triple} (h : cx.stated w e blk inst = .ok st) :
    Paired st := by
  unfold Cx.stated at h
  rcases hs with hs | hs | hs | hs <;> simp only [hs] at h
  · obtain ⟨⟨v, I⟩, _, h⟩ := E.bind_ok (m := cx.definedSpan e.sa blk inst) (f := fun p => cx.stArith p.1 p.2) h
    exact stArith_paired h
  · obtain ⟨⟨v, I⟩, _, h⟩ := E.bind_ok (m := cx.definedSpan e.sa blk inst) (f := fun p => cx.stSliceLen p.1 p.2) h
    exact stSliceLen_paired h
  · obtain ⟨⟨v, I⟩, _, h⟩ := E.bind_ok (m := cx.definedSpan e.sa blk inst) (f := fun p => cx.stSliceMake p.1 p.2) h
    exact stSliceMake_paired h
  · obtain ⟨⟨v, I⟩, _, h⟩ := E.bind_ok (m := cx.definedSpan e.sa blk inst) (f := fun p => cx.stCast p.1 p.2) h
    exact stCast_paired h

theorem stated_assume {e : WEdge} (hs : ExactSource e.sk) :
    ({ cx with assume := true } : Cx).stated w e blk inst = cx.stated w e blk inst := by
  unfold Cx.stated
  rcases hs with hs | hs | hs | hs <;> simp only [hs] <;> rfl

theorem edge_parts {ei : Nat} {e : WEdge} (he : w.e[ei]? = some e) (h : cx.edge w ei blk inst = .ok ()) :
    ∃ st, cx.stated w e blk inst = .ok st ∧ (e.frm, e.to, e.w) ∈ st := by
  unfold Cx.edge at h
  rw [he] at h
  simp only at h
  by_cases hs : e.sk > SRC_ARG
  · rw [iteT hs] at h; cases h
  rw [iteF hs] at h
  obtain ⟨st, hst, h⟩ := E.bind_ok h
  exact ⟨st, hst, has_mem (chk_eq h)⟩

theorem exact_edge (H : Here M w cx σ₀ blk inst i σ) {ei : Nat} {e : WEdge} (he : w.e[ei]? = some e)
    (hs : ExactSource e.sk) (h : ({ cx with assume := true } : Cx).edge w ei blk inst = .ok ()) :
    nodeInt σ e.frm - nodeInt σ e.to = e.w.toInt := by
  obtain ⟨st, hst, hm⟩ := edge_parts he h
  rw [stated_assume hs] at hst
  exact (stated_paired hs hst).exact (stated_sound H hst) hm

theorem requires_edge {ei : Nat} {e : WEdge} (he : w.e[ei]? = some e) (hs : e.sk = SRC_REQUIRES)
    (h : ({ cx with assume := true } : Cx).edge w ei blk inst = .ok ()) :
    ∃ g, cx.preGoal w false 0 [] e.sa = .ok g ∧ e.frm = g.a ∧ e.to = g.b ∧ e.w = g.w := by
  obtain ⟨st, hst, hm⟩ := edge_parts he h
  unfold Cx.stated at hst
  simp only [hs] at hst
  have hst' : ({ cx with assume := true } : Cx).stRequires w e.sa = .ok st := hst
  unfold Cx.stRequires at hst'
  split at hst'
  · cases hst'
  · obtain ⟨g, hg, hst'⟩ := E.bind_ok hst'
    cases hst'
    rw [push_fits (by simp)] at hm
    simp only [List.nil_append, List.mem_singleton, Prod.mk.injEq] at hm
    exact ⟨g, hg, hm.1, hm.2.1, hm.2.2⟩

theorem exact_arith {A F T W L S S' S₀ K Q m : Int} (hm : m = 1) (ih : A = L + (m * F + -m * T) + (S' - S) + Q)
    (hd : F - T = W + K) (he : S = S₀ + W) : A = L + (S' - S₀) + (Q + K) := by
  subst hm
  omega

theorem exact_sum {edge : Nat → E Unit} {clause : Nat} {Δ : Int}
    (hreq : ∀ ei e, w.e[ei]? = some e → edge ei = .ok () → e.sk = SRC_REQUIRES → e.sa = clause →
      nodeInt σ e.frm - nodeInt σ e.to = e.w.toInt + Δ)
    (hex : ∀ ei e, w.e[ei]? = some e → edge ei = .ok () → ExactSource e.sk →
      nodeInt σ e.frm - nodeInt σ e.to = e.w.toInt) :
    ∀ (eis : List Nat) (sum : W128) (ts : List CTerm) (sum' : W128) (ts' : List CTerm) (s₀ s₁ : W128) (c₀ c₁ : Nat),
    sumEdges edge w eis sum ts = .ok (sum', ts') → exactLoop w clause eis s₀ c₀ = .ok (s₁, c₁) →
    lin σ ts' = lin σ ts + (s₁.toInt - s₀.toInt) + ((c₁ : Int) - c₀) * Δ
  | [], sum, ts, sum', ts', s₀, s₁, c₀, c₁, h, h' => by
    unfold sumEdges at h; cases h
    unfold exactLoop at h'; cases h'
    simp
  | ei :: rest, sum, ts, sum', ts', s₀, s₁, c₀, c₁, h, h' => by
    unfold sumEdges at h
    unfold exactLoop at h'
    cases he : w.e[ei]? with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h h'
      simp only at h h'
      obtain ⟨hm, h⟩ := chk_ok h
      obtain ⟨mw, _, h⟩ := E.bind_ok h
      obtain ⟨s, _, h⟩ := E.bind_ok h
      obtain ⟨u, hed, h⟩ := E.bind_ok h
      cases u
      obtain ⟨hk, h'⟩ := chk_ok h'
      obtain ⟨hmul, h'⟩ := chk_ok h'
      obtain ⟨s2, hs2, h'⟩ := E.bind_ok h'
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hm
      rw [beq_iff_eq] at hmul
      have e2 := addSub_ok hs2
      simp only [Bool.false_eq_true, ↓reduceIte] at e2
      have ih := exact_sum hreq hex rest s _ sum' ts' s2 s₁ _ c₁ h h'
      rw [lin_append, lin_two] at ih
      dsimp only at ih
      rw [small_toInt hm.2, small_neg_toInt hm.2] at ih
      have hone : (e.mul : Int) = 1 := by rw [hmul]; rfl
      by_cases hr : (e.sk == SRC_REQUIRES && e.sa == clause) = true
      · rw [iteT hr] at ih
        simp only [Bool.and_eq_true, beq_iff_eq] at hr
        have e3 : ((c₁ : Int) - c₀) * Δ = ((c₁ : Int) - ((c₀ + 1 : Nat) : Int)) * Δ + Δ := by
          have : ((c₁ : Int) - c₀) = ((c₁ : Int) - ((c₀ + 1 : Nat) : Int)) + 1 := by omega
          rw [this, Int.add_mul, Int.one_mul]
        rw [e3]
        exact exact_arith hone ih (hreq ei e he hed hr.1 hr.2) e2
      · rw [iteF hr] at ih
        have hs : ExactSource e.sk := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hk
          rcases hk with (((hk | hk) | hk) | hk) | hk
          · exact absurd hk hr
          · exact .inl hk
          · exact .inr (.inl hk)
          · exact .inr (.inr (.inl hk))
          · exact .inr (.inr (.inr hk))
        have hd : nodeInt σ e.frm - nodeInt σ e.to = e.w.toInt + 0 := by
          rw [Int.add_zero]; exact hex ei e he hed hs
        have := exact_arith hone ih hd e2
        rw [Int.add_zero] at this
        exact this

theorem goal_exact {A B W K G H L : Int} (h1 : L = 0 + (W - 0) + ((1 : Int) - 0) * (A - B - K)) (h2 : L + (H - G) = 0)
    (h3 : G - H ≤ W) : A - B ≤ K := by omega

theorem exact_goal {edge : Nat → E Unit} {clause : Nat} {row g : Goal} {gw : W128}
    (hreq : ∀ ei e, w.e[ei]? = some e → edge ei = .ok () → e.sk = SRC_REQUIRES → e.sa = clause →
      e.frm = row.a ∧ e.to = row.b ∧ e.w = row.w)
    (hex : ∀ ei e, w.e[ei]? = some e → edge ei = .ok () → ExactSource e.sk →
      nodeInt σ e.frm - nodeInt σ e.to = e.w.toInt) {elo en : Nat} (h : provesWith edge w g elo en = .ok ())
    (h' : exactLoop w clause (List.range' elo en) zero 0 = .ok (gw, 1)) (hw : gw = g.w) (hG : GoalHolds σ g) :
    GoalHolds σ row := by
  obtain ⟨sum, ts, hl, _, _, hz⟩ := provesWith_parts h
  have hs := exact_sum (Δ := nodeInt σ row.a - nodeInt σ row.b - row.w.toInt) (fun ei e he hed h1 h2 => by
    obtain ⟨e1, e2, e3⟩ := hreq ei e he hed h1 h2
    rw [e1, e2, e3, Int.add_comm, Int.sub_add_cancel]) hex _ zero [] sum ts zero gw 0 1 hl h'
  rw [lin_nil, zero_toInt] at hs
  subst hw
  exact goal_exact hs (hz σ) hG

end

end Calls
