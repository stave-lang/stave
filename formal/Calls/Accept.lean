import Calls.Cert
import Calls.Removal

open Checked Model W128

namespace Calls

theorem mapM_ok {α β : Type} {f : α → E β} : ∀ {l : List α} {out : List β}, l.mapM f = .ok out →
    ∀ x ∈ l, ∃ y, f x = .ok y
  | [], _, _ => by simp
  | a :: l, out, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, _⟩ := E.bind_ok h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, hb⟩
    · exact mapM_ok hbs x hx

theorem lenOf_seen (x : Val) : lenOf (seen x) = lenOf x := by cases x <;> rfl

theorem termOn_seen (xs : List Val) (k i : Nat) : termOn (xs.map seen) k i = termOn xs k i := by
  unfold termOn
  rw [List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some, lenOf_seen]
    split
    · cases x <;> rfl
    · rfl

theorem rowOn_seen (xs : List Val) (r : SumRow) : RowOn (xs.map seen) r ↔ RowOn xs r := by
  unfold RowOn; rw [termOn_seen, termOn_seen]

theorem intOfTy_width {M : Module} {t : Nat} (h : (intOfTy M t).1 = true) :
    (intOfTy M t).2.2 = 8 ∨ (intOfTy M t).2.2 = 16 ∨ (intOfTy M t).2.2 = 32 ∨ (intOfTy M t).2.2 = 64 := by
  unfold intOfTy at *
  split at h
  · split at h
    · rename_i r hr ht
      simp only [ht, ↓reduceIte]; exact intWidth_cases _
    · cases h
  · cases h

theorem termOn_param {xs : List Val} {i : Nat} {z : Int} (h : xs[i]? = some (.int z)) : termOn xs TM_PARAM i = z := by
  simp [termOn, h]

theorem termOn_len {xs : List Val} {i : Nat} {x : Val} (h : xs[i]? = some x) : termOn xs TM_LENPARAM i = lenOf x := by
  simp [termOn, h, TM_PARAM, TM_LENPARAM]

theorem termOn_zero {xs : List Val} {i : Nat} : termOn xs TM_ZERO i = 0 := by
  simp [termOn, TM_ZERO, TM_PARAM, TM_LENPARAM]

section
variable {M : Module} {w : FnWitness} {cx : Cx} {σ₀ σ : Env} {args : List Val}

theorem entry_param (hwf : WF cx.bs) (h₀ : Init cx.prog args σ₀) {i p : Nat}
    (hp : (blockAt cx.bs 0).params[i]? = some p) : ∃ x, args[i]? = some x ∧ σ₀ p = some x := by
  obtain ⟨B, hB, hok, _, rfl⟩ := h₀
  have hB' : cx.bs[0]? = some B := hB
  have hbB := blockAt_of hB'
  rw [hbB] at hp
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (bindAll_mem (σ := fun _ => none) hok.1 (mem_of_get hp))
  refine ⟨x, ?_, hx⟩
  rcases bindAll_some hx with h | ⟨j, h₁, h₂⟩
  · cases h
  · have hl := lt_of_get hB'
    have := hwf.uniqueDef p (.param 0 i) (.param 0 j) ⟨hl, by rw [hbB]; exact hp⟩ ⟨hl, by rw [hbB]; exact h₁⟩
    cases this; exact h₂

theorem entry_term (hwf : WF cx.bs) (h₀ : Init cx.prog args σ₀) (hT : Typed cx.prog σ₀) {tk ti : Nat} {v : ValOff}
    (h : cx.sumTerm false 0 [] none tk ti = .ok v) : nodeInt σ₀ v.n = termOn args tk ti ∧ v.k = zero := by
  unfold Cx.sumTerm at h
  simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h1 : (tk == TM_ZERO) = true
  · rw [iteT h1] at h; cases h
    rw [beq_iff_eq] at h1; subst h1
    exact ⟨by rw [termOn_zero]; exact nodeInt_NZERO _, rfl⟩
  rw [iteF h1] at h
  by_cases h2 : (tk == TM_PARAM) = true
  · rw [iteT h2] at h
    rw [beq_iff_eq] at h2; subst h2
    cases hp : (blockAt cx.bs 0).params[ti]? with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h
      simp only at h
      by_cases ht : (cx.intTyOf p).1 = true
      · rw [iteT ht] at h; cases h
        obtain ⟨x, hx, hσ⟩ := entry_param hwf h₀ hp
        obtain ⟨z, rfl, _⟩ := intTyOf_val hT ht hσ
        exact ⟨by rw [nodeInt_val _ hσ, termOn_param hx], rfl⟩
      · rw [iteF ht] at h; cases h
  rw [iteF h2] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (tk == TM_LENPARAM) = true
  · rw [iteT h3] at h
    rw [beq_iff_eq] at h3; subst h3
    cases hp : (blockAt cx.bs 0).params[ti]? with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h; cases h
      obtain ⟨x, hx, hσ⟩ := entry_param hwf h₀ hp
      exact ⟨by rw [nodeInt_len _ hσ, termOn_len hx], rfl⟩
  · rw [iteF h3] at h
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
    cases h

theorem call_term (hT : Typed cx.prog σ) {g : Nat} {os : List Opnd} {ys : List Val} (hys : evalArgs cx.fn σ os = some ys)
    {tk ti : Nat} {v : ValOff} (h : cx.sumTerm true g os none tk ti = .ok v) :
    nodeInt σ v.n + v.k.toInt = termOn ys tk ti := by
  unfold Cx.sumTerm at h
  simp only [Bool.not_true, Bool.and_false, ↓reduceIte] at h
  by_cases h1 : (tk == TM_ZERO) = true
  · rw [iteT h1] at h; cases h
    rw [beq_iff_eq] at h1; subst h1
    rw [termOn_zero, nodeInt_NZERO, zero_toInt]; rfl
  rw [iteF h1] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (tk == TM_PARAM) = true
  · rw [iteT h2] at h
    rw [beq_iff_eq] at h2; subst h2
    cases hg : cx.M.fns[g]? with
    | none => rw [hg] at h; cases h
    | some gf =>
      rw [hg] at h
      simp only at h
      match hb : gf.body, h with
      | none, h => cases h
      | some [], h => cases h
      | some (gb :: _), h =>
        simp only at h
        cases hp : gb.params[ti]? with
        | none => rw [hp] at h; cases h
        | some cp =>
          rw [hp] at h
          simp only at h
          by_cases hc : cp ≥ gf.valTy.length
          · rw [iteT hc] at h; cases h
          rw [iteF hc] at h
          cases ha : os[ti]? with
          | none => rw [ha] at h; cases h
          | some a =>
            rw [ha] at h
            simp only at h
            by_cases ht : (intOfTy cx.M (gf.valTy.getD cp 0)).1 = true
            · rw [iteT ht] at h
              have hd := (tOp_spec (σ := σ) hT (intOfTy_width ht) h).2.2
              obtain ⟨x, hx, hxa⟩ := evalArgs_get hys ha
              obtain ⟨z, rfl, hz, _⟩ := hd x hxa
              rw [termOn_param hx]; exact hz.symm
            · rw [iteF ht] at h; cases h
  rw [iteF h2] at h
  by_cases h3 : (tk == TM_LENPARAM) = true
  · rw [iteT h3] at h
    rw [beq_iff_eq] at h3; subst h3
    cases ha : os[ti]? with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      cases a with
      | val u =>
        cases h
        obtain ⟨x, hx, hxa⟩ := evalArgs_get hys ha
        rw [termOn_len hx, zero_toInt]
        have : nodeInt σ (nodeLen u) = lenOf x := nodeInt_len _ hxa
        simp only; rw [this]; omega
      | _ => cases h
  · rw [iteF h3] at h
    cases h

theorem goal_arith₂ {a b : ValOff} {w w1 w2 : W128} {why : Nat} (h1 : addSub w b.k false why = .ok w1)
    (h2 : addSub w1 a.k true why = .ok w2) :
    GoalHolds σ ⟨a.n, b.n, w2⟩ ↔ (nodeInt σ a.n + a.k.toInt) - (nodeInt σ b.n + b.k.toInt) ≤ w.toInt := by
  have e1 := addSub_ok h1; have e2 := addSub_ok h2
  simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2
  unfold GoalHolds
  simp only
  rw [e2, e1]
  constructor <;> intro h <;> omega

theorem preGoal_row {s : FnWitness} {isCall : Bool} {g : Nat} {os : List Opnd} {k : Nat} {goal : Goal}
    (h : cx.preGoal s isCall g os k = .ok goal) : ∃ row a b, s.pre[k]? = some row ∧
      cx.sumTerm isCall g os none row.ak row.ai = .ok a ∧ cx.sumTerm isCall g os none row.bk row.bi = .ok b ∧
      ∀ σ, GoalHolds σ goal ↔ (nodeInt σ a.n + a.k.toInt) - (nodeInt σ b.n + b.k.toInt) ≤ row.w.toInt := by
  unfold Cx.preGoal at h
  cases hr : s.pre[k]? with
  | none => rw [hr] at h; cases h
  | some row =>
    rw [hr] at h
    simp only at h
    unfold Cx.sumGoal at h
    have hrest : ∀ {u : E Unit} {f : Unit → E Goal}, (u >>= f) = .ok goal → f () = .ok goal := by
      intro u f e; obtain ⟨a, _, e⟩ := E.bind_ok e; cases a; exact e
    have h' : (do
        let a ← cx.sumTerm isCall g os none row.ak row.ai
        let b ← cx.sumTerm isCall g os none row.bk row.bi
        let w1 ← addSub row.w b.k false RJ_OVERFLOW
        let w2 ← addSub w1 a.k true RJ_OVERFLOW
        pure ⟨a.n, b.n, w2⟩ : E Goal) = .ok goal := by
      cases isCall with
      | false => exact h
      | true =>
        simp only [↓reduceIte] at h
        cases hg : cx.M.fns[g]? with
        | none => rw [hg] at h; cases h
        | some gf => rw [hg] at h; exact hrest h
    obtain ⟨a, ha, h'⟩ := E.bind_ok h'
    obtain ⟨b, hb, h'⟩ := E.bind_ok h'
    obtain ⟨w1, h1, h'⟩ := E.bind_ok h'
    obtain ⟨w2, h2, h'⟩ := E.bind_ok h'
    cases h'
    exact ⟨row, a, b, rfl, ha, hb, fun σ => goal_arith₂ h1 h2⟩

theorem preHolds_of_rows (hwf : WF cx.bs) (h₀ : Init cx.prog args σ₀) {s : FnWitness}
    (h : ∀ r ∈ s.pre, RowOn args r) : PreHolds cx s σ₀ := by
  have hT : Typed cx.prog σ₀ := (inv_init hwf h₀).typed
  intro k g hg
  obtain ⟨row, a, b, hr, ha, hb, hiff⟩ := preGoal_row hg
  have ⟨ea, za⟩ := entry_term hwf h₀ hT ha
  have ⟨eb, zb⟩ := entry_term hwf h₀ hT hb
  rw [hiff, ea, eb, za, zb, zero_toInt]
  have := h row (List.mem_of_getElem? hr)
  unfold RowOn at this
  omega

theorem rows_of_call (hT : Typed cx.prog σ) {g : Nat} {os : List Opnd} {ys : List Val}
    (hys : evalArgs cx.fn σ os = some ys) {s : FnWitness}
    (h : ∀ k, k < s.pre.length → ∃ goal, cx.preGoal s true g os k = .ok goal ∧ GoalHolds σ goal) :
    ∀ r ∈ s.pre, RowOn ys r := by
  intro r hr
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨goal, hg, hh⟩ := h k hk
  obtain ⟨row, a, b, hr', ha, hb, hiff⟩ := preGoal_row hg
  rw [List.getElem?_eq_getElem hk, e] at hr'; cases hr'
  rw [hiff, call_term hT hys ha, call_term hT hys hb] at hh
  exact hh

end

end Calls
