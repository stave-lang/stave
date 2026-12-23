import Linear.Body

open Checked Model

namespace Linear

section
variable (ρ : Node → Int)

theorem eval_number (z : Int) : (number z).eval ρ = z := by simp [number, Affine.eval, Lin.eval]

theorem eval_one (n : Node) : (one n).eval ρ = ρ n := by simp [one, Affine.eval, Lin.eval]

theorem eval_plus (a b : Affine) : (a.plus b).eval ρ = a.eval ρ + b.eval ρ := by
  simp only [Affine.plus, Affine.eval, eval_append]; omega

theorem eval_scale (c : Int) (a : Affine) : (a.times c).eval ρ = c * a.eval ρ := by
  simp only [Affine.times, Affine.eval, eval_times, Int.mul_add]

theorem eval_minus (a b : Affine) : (a.minus b).eval ρ = a.eval ρ - b.eval ρ := by
  simp only [Affine.minus, eval_plus, eval_scale]; omega

theorem atMost_holds (a b : Affine) (w : Int) : (atMost a b w).Holds ρ ↔ a.eval ρ ≤ b.eval ρ + w := by
  simp only [Row.Holds, atMost, eval_append, eval_times, Affine.eval]; omega

theorem equal_hold (a b : Affine) : (∀ r ∈ equal a b, r.Holds ρ) ↔ a.eval ρ = b.eval ρ := by
  simp only [equal, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, atMost_holds]
  omega

theorem TRUE_holds : TRUE.Holds ρ := by simp [TRUE, Row.Holds, Lin.eval]

theorem exactlyTwo_hold {rs : List Row} (h : ∀ r ∈ rs, r.Holds ρ) : ∀ r ∈ exactlyTwo rs, r.Holds ρ := by
  match rs with
  | [] => simp [exactlyTwo, TRUE_holds]
  | [r] => simp only [exactlyTwo]; intro s hs; simp at hs; rcases hs with rfl | rfl; exact h _ (by simp); exact TRUE_holds ρ
  | r :: s :: _ => simp only [exactlyTwo]; intro t ht; simp at ht; rcases ht with rfl | rfl <;> exact h _ (by simp)

end

theorem exactlyTwo_length (rs : List Row) : (exactlyTwo rs).length = 2 := by
  match rs with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem substWith_eval {f : Node → Option Affine} {ρ ρ' : Node → Int} {ts : Lin} {a : Affine}
    (hf : ∀ t ∈ ts, ∀ b, f t.2 = some b → b.eval ρ = ρ' t.2) (h : substWith f ts = some a) :
    a.eval ρ = Lin.eval ρ' ts := by
  induction ts generalizing a with
  | nil => simp only [substWith, Option.some.injEq] at h; subst h; exact eval_number ρ 0
  | cons t ts ih =>
    obtain ⟨c, n⟩ := t
    simp only [substWith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [eval_plus, eval_scale, hf (c, n) (by simp) x hx, ih (fun t ht => hf t (by simp [ht])) hy]
    simp only [Lin.eval]

theorem through_holds {f : Node → Option Affine} {ρ ρ' : Node → Int} {r g : Row}
    (hf : ∀ t ∈ r.terms, ∀ b, f t.2 = some b → b.eval ρ = ρ' t.2) (h : r.through f = some g) :
    g.Holds ρ ↔ r.Holds ρ' := by
  simp only [Row.through, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  have := substWith_eval hf ha
  simp only [Affine.eval] at this
  simp only [Row.Holds]; omega

theorem nodeInt_congr {σ σ' : Env} {n : Node} (h : σ' n.a = σ n.a) : nodeInt σ' n = nodeInt σ n := by
  simp only [nodeInt, h]

theorem eval_congr {ρ ρ' : Node → Int} {ts : Lin} (h : ∀ t ∈ ts, ρ' t.2 = ρ t.2) :
    Lin.eval ρ' ts = Lin.eval ρ ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨c, n⟩ := t
    simp only [Lin.eval]
    rw [h (c, n) (by simp), ih (fun t ht => h t (by simp [ht]))]

theorem nodeInt_nodeVal {σ : Env} {v : Nat} {z : Int} (h : σ v = some (.int z)) : nodeInt σ (nodeVal v) = z :=
  nodeInt_val σ h

section
variable {P : Prog} {σ : Env}

theorem intType_val {v : Nat} {t : Bool × Nat} {x : Val} (hT : Typed P σ) (ht : intType P v = some t)
    (hv : σ v = some x) : ∃ z, x = .int z ∧ inR t z := by
  obtain ⟨u, hu, hok⟩ := hT v x hv
  unfold intType at ht
  rw [hu] at ht
  simp only [Option.bind_some] at ht
  unfold tyInt at ht
  unfold ValOk at hok
  split at ht
  · rename_i r hr
    rw [hr] at hok
    simp only at hok
    split at ht
    · rename_i htag
      rw [iteT htag] at hok
      cases ht
      exact hok
    · cases ht
  · cases ht

theorem intType_width {v : Nat} {t : Bool × Nat} (ht : intType P v = some t) :
    t.2 = 8 ∨ t.2 = 16 ∨ t.2 = 32 ∨ t.2 = 64 := by
  unfold intType at ht
  obtain ⟨u, _, ht⟩ := Option.bind_eq_some_iff.mp ht
  unfold tyInt at ht
  split at ht
  · split at ht
    · cases ht; exact W128.intWidth_cases _
    · cases ht
  · cases ht

theorem intType_range {v : Nat} {t : Bool × Nat} (hT : Typed P σ) (ht : intType P v = some t) :
    inR t (nodeInt σ (nodeVal v)) := by
  cases hv : σ v with
  | none =>
    have e : nodeInt σ (nodeVal v) = 0 := by simp [nodeInt, nodeVal, hv]
    rw [e]
    exact ⟨W128.loZ_le_zero _ _, W128.zero_le_hiZ _ _ (intType_width ht)⟩
  | some x =>
    obtain ⟨z, rfl, hz⟩ := intType_val hT ht hv
    rw [nodeInt_nodeVal hv]; exact hz

theorem rangeRows_hold (hT : Typed P σ) (n : Node) : ∀ r ∈ rangeRows P n, r.Holds (nodeInt σ) := by
  apply exactlyTwo_hold
  split
  · rename_i hk
    split
    · rename_i t ht
      have := intType_range hT ht
      have e : nodeInt σ n = nodeInt σ (nodeVal n.a) := by simp [nodeInt, nodeVal, hk]
      rw [← e] at this
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rw [atMost_holds, eval_number, eval_one] <;> have h1 := this.1 <;>
        have h2 := this.2 <;> omega
    · simp
  · split
    · rename_i hk _
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      rw [atMost_holds, eval_number, eval_one]
      rename_i hl
      simp only [nodeInt, hl, ND_LEN, ND_VAL]
      simp only [show ((2 : Nat) = 1) = False by simp, ↓reduceIte]
      split <;> omega
    · simp

theorem intOpnd_val {o : Opnd} {a : Affine} {x : Val} (hT : Typed P σ) (ha : intOpnd P o = some a)
    (hx : evalO P.fn σ o = some x) : x = .int (a.eval (nodeInt σ)) := by
  cases o with
  | val v =>
    simp only [intOpnd, Option.map_eq_some_iff] at ha
    obtain ⟨t, ht, rfl⟩ := ha
    obtain ⟨z, rfl, _⟩ := intType_val hT ht hx
    rw [eval_one, nodeInt_nodeVal hx]
  | const c =>
    simp only [intOpnd] at ha
    simp only [evalO] at hx
    split at ha
    · rename_i w hw
      rw [hw] at hx
      cases ha; cases hx
      rw [eval_number]
    · cases ha
  | str => cases ha
  | func => cases ha
  | type => cases ha

theorem rangeOf_val {o : Opnd} {lo hi z : Int} (hT : Typed P σ) (hr : rangeOf P o = some (lo, hi))
    (hx : evalO P.fn σ o = some (.int z)) : lo ≤ z ∧ z ≤ hi := by
  cases o with
  | val v =>
    simp only [rangeOf, Option.map_eq_some_iff, Prod.mk.injEq] at hr
    obtain ⟨t, ht, rfl, rfl⟩ := hr
    obtain ⟨y, hy, h⟩ := intType_val hT ht hx
    cases hy; exact h
  | const c =>
    simp only [rangeOf] at hr
    simp only [evalO] at hx
    split at hr
    · rename_i w hw
      rw [hw] at hx
      cases hr; cases hx
      exact ⟨Int.le_refl _, Int.le_refl _⟩
    · cases hr
  | str => cases hr
  | func => cases hr
  | type => cases hr

theorem natOpnd_val {o : Opnd} {a : Affine} {x : Val} (hT : Typed P σ) (ha : natOpnd P o = some a)
    (hx : evalO P.fn σ o = some x) : x = .int (a.eval (nodeInt σ)) ∧ 0 ≤ a.eval (nodeInt σ) := by
  unfold natOpnd at ha
  split at ha
  · rename_i lo hi hr
    split at ha
    · have e := intOpnd_val hT ha hx
      subst e
      have := rangeOf_val hT hr hx
      exact ⟨rfl, by omega⟩
    · cases ha
  · cases ha

end

theorem passed_eval {P : Prog} {σ : Env} (hT : Typed P σ) {n : Node} {o : Opnd} {x : Val} {a : Affine} (hx : evalO P.fn σ o = some x)
    (hk : n.k = ND_VAL ∨ n.k = ND_LEN) (h : passed P n true o = some a) :
    a.eval (nodeInt σ) = if n.k = ND_VAL then (match x with | .int z => z | _ => 0) else (lenOf x : Int) := by
  unfold passed at h
  split at h
  · cases h
    rw [eval_one]
    simp only [evalO] at hx
    rcases hk with hk | hk <;> simp only [nodeInt, hk, hx, ND_VAL, ND_LEN, ↓reduceIte]
    · cases x <;> rfl
    · rfl
  · split at h
    · rename_i hl
      cases h; cases hx
      rw [eval_number]
      simp [hl, ND_LEN, ND_VAL, lenOf]
    · cases h
  · split at h
    · rename_i hv
      have := intOpnd_val hT h hx
      subst this
      simp [hv.1]
    · cases h
  · cases h

theorem idxOf_some {ps : List Nat} {a i : Nat} (h : ps.idxOf? a = some i) : ps[i]? = some a := by
  obtain ⟨hl, he, _⟩ := List.idxOf?_eq_some_iff.mp h
  rw [List.getElem?_eq_getElem hl]
  simpa using he

structure After (m : Level) (P : Prog) (C : CallRel) (I : Inst) (σ : Env) : Prop where
  fact : PostFact P I σ
  product : ∀ x y t r, I.op = .other MUL → evalArgs P.fn σ I.args = some [.int x, .int y] →
    resInt P.M P.fn I = some t → I.res = some r → σ r = some (.int (x * y))
  answer : ∀ g args, I.op = .call → I.args = .func g :: args → (P.M.fns[g]?).any (fun fn => !fn.known.contractFailed) = true →
    ∃ ys v, evalArgs P.fn σ args = some ys ∧ C g ys v ∧ ∀ r, I.res = some r → ∃ x, v = some x ∧ σ r = some x
  word : m = .full → ∀ n x y t r d, I.op = .other n → evalArgs P.fn σ I.args = some [.int x, .int y] →
    resInt P.M P.fn I = some t → I.res = some r → wordOp n t x y = some d → ∃ z, d = .ok z ∧ σ r = some (.int z)

structure Shown (m : Level) (P : Prog) (S : Promises) (I : Inst) (σ : Env) : Prop where
  asked : ∀ g args ys, I.op = .call → I.args = .func g :: args → evalArgs P.fn σ args = some ys → Asked S g ys
  fits : ∀ e r, wrapped m P I = some e → I.res = some r → ∃ t, intType P r = some t ∧ inR t (e.eval (nodeInt σ))

section
variable {m : Level} {P : Prog} {σ : Env} {I : Inst} {C : CallRel}

theorem resInt_of {r : Nat} (hr : I.res = some r) : resInt P.M P.fn I = intType P r := by
  simp [resInt, resTy, hr, intType]

theorem After.value {x : Val} {xs : List Val} (h : After m P C I σ) (hx : evalArgs P.fn σ I.args = some xs)
    (hs : instSem P.M P.fn I xs = .val x) : ∃ r, I.res = some r ∧ σ r = some x := by
  obtain ⟨ys, hy, hm⟩ := h.fact
  rw [hx] at hy; cases hy
  rw [hs] at hm; exact hm

theorem After.noTrap {k : StaveCore.Trap} {xs : List Val} (h : After m P C I σ)
    (hx : evalArgs P.fn σ I.args = some xs) (hs : instSem P.M P.fn I xs = .trap k) : False := by
  obtain ⟨ys, hy, hm⟩ := h.fact
  rw [hx] at hy; cases hy
  rw [hs] at hm; exact hm

theorem After.args (h : After m P C I σ) : ∃ xs, evalArgs P.fn σ I.args = some xs := by
  obtain ⟨xs, hx, _⟩ := h.fact; exact ⟨xs, hx⟩

theorem arith_value {r : Nat} {e : Affine} {t : Bool × Nat} (hT : Typed P σ) (h : After m P C I σ)
    (hr : I.res = some r) (ht : intType P r = some t) (he : arith P I = some e) :
    σ r = some (.int (e.eval (nodeInt σ))) := by
  have hres := resInt_of (P := P) hr
  rw [ht] at hres
  obtain ⟨xs, hx⟩ := h.args
  unfold arith at he
  split at he
  · rename_i x y hargs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨a, ha, b, hb, he⟩ := he
    rw [hargs] at hx
    obtain ⟨u, v, rfl, hu, hv⟩ := evalArgs_two hx
    have eu := intOpnd_val hT ha hu
    have ev := intOpnd_val hT hb hv
    subst eu ev
    rw [← hargs] at hx
    split at he
    · rename_i hop
      cases he
      rw [eval_plus]
      have hs := instSem_add (M := P.M) (fn := P.fn) (a := a.eval (nodeInt σ)) (b := b.eval (nodeInt σ)) hop hres
      split at hs
      · obtain ⟨r', hr', h'⟩ := h.value hx hs
        rw [hr] at hr'; cases hr'; exact h'
      · exact (h.noTrap hx hs).elim
    · split at he
      · rename_i hop
        cases he
        rw [eval_minus]
        have hs := instSem_sub (M := P.M) (fn := P.fn) (a := a.eval (nodeInt σ)) (b := b.eval (nodeInt σ)) hop hres
        split at hs
        · obtain ⟨r', hr', h'⟩ := h.value hx hs
          rw [hr] at hr'; cases hr'; exact h'
        · exact (h.noTrap hx hs).elim
      · split at he
        · rename_i hop
          have hm := h.product _ _ _ _ hop hx hres hr
          rw [hm]
          split at he
          · rename_i hb0
            cases he
            rw [eval_scale]
            have : b.eval (nodeInt σ) = b.rest := by simp [Affine.eval, hb0, Lin.eval]
            rw [this, Int.mul_comm]
          · split at he
            · rename_i ha0
              cases he
              rw [eval_scale]
              have : a.eval (nodeInt σ) = a.rest := by simp [Affine.eval, ha0, Lin.eval]
              rw [this]
            · cases he
        · cases he
  · cases he

theorem copied_value {r : Nat} {e : Affine} {t : Bool × Nat} (hT : Typed P σ) (h : After m P C I σ)
    (hr : I.res = some r) (ht : intType P r = some t) (he : copied P I t = some e) :
    σ r = some (.int (e.eval (nodeInt σ))) := by
  have hres := resInt_of (P := P) hr
  rw [ht] at hres
  obtain ⟨xs, hx⟩ := h.args
  unfold copied at he
  split at he
  · rename_i hop
    split at he
    · rename_i s hargs
      cases he
      rw [hargs] at hx
      obtain ⟨x, rfl, hs⟩ := evalArgs_one hx
      rw [← hargs] at hx
      obtain ⟨r', hr', h'⟩ := h.value hx (instSem_sliceLen hop)
      rw [hr] at hr'; cases hr'
      rw [h', eval_one, nodeInt_len σ hs]
    · rename_i n hargs
      cases he
      rw [hargs] at hx
      obtain ⟨x, rfl, hs⟩ := evalArgs_one hx
      rw [← hargs] at hx
      obtain ⟨r', hr', h'⟩ := h.value hx (instSem_sliceLen hop)
      rw [hr] at hr'; cases hr'
      simp only [evalO, Option.some.injEq] at hs
      subst hs
      rw [h', eval_number]; rfl
    · cases he
  · split at he
    · rename_i hop
      split at he
      · rename_i o hargs
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨⟨lo, hi⟩, hrange, he⟩ := he
        simp only at he
        split at he
        · rename_i hfit
          rw [hargs] at hx
          obtain ⟨x, rfl, hs⟩ := evalArgs_one hx
          rw [← hargs] at hx
          have ex := intOpnd_val hT he hs
          subst ex
          have hin := rangeOf_val hT hrange hs
          obtain ⟨r', hr', h'⟩ := h.value hx
            (instSem_cast hop hres ⟨Int.le_trans hfit.1 hin.1, Int.le_trans hin.2 hfit.2⟩)
          rw [hr] at hr'; cases hr'
          exact h'
        · cases he
      · cases he
    · cases he

theorem and_le_left {a b : Int} (ha : 0 ≤ a) : ((a.toNat &&& b.toNat : Nat) : Int) ≤ a := by
  have : a.toNat &&& b.toNat ≤ a.toNat := Nat.and_le_left
  omega

theorem and_le_right {a b : Int} (hb : 0 ≤ b) : ((a.toNat &&& b.toNat : Nat) : Int) ≤ b := by
  have : a.toNat &&& b.toNat ≤ b.toNat := Nat.and_le_right
  omega

theorem bitRows_hold {r : Nat} {bits : Nat} {rows : List Row} (hT : Typed P σ) (h : After m P C I σ)
    (hr : I.res = some r) (ht : intType P r = some (false, bits))
    (he : bitRows m P I bits (one (nodeVal r)) = some rows) : ∀ row ∈ rows, row.Holds (nodeInt σ) := by
  have hres := resInt_of (P := P) hr
  rw [ht] at hres
  obtain ⟨xs, hx⟩ := h.args
  unfold bitRows at he
  split at he
  · rename_i x y hargs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨a, ha, b, hb, he⟩ := he
    rw [hargs] at hx
    obtain ⟨u, v, rfl, hu, hv⟩ := evalArgs_two hx
    obtain ⟨eu, a0⟩ := natOpnd_val hT ha hu
    obtain ⟨ev, b0⟩ := natOpnd_val hT hb hv
    subst eu ev
    rw [← hargs] at hx
    have hval : ∀ z, instSem P.M P.fn I [.int (a.eval (nodeInt σ)), .int (b.eval (nodeInt σ))] = .val (.int z) →
        nodeInt σ (nodeVal r) = z := by
      intro z hs
      obtain ⟨r', hr', h'⟩ := h.value hx hs
      rw [hr] at hr'; cases hr'; exact nodeInt_nodeVal h'
    split at he
    · rename_i hop
      cases he
      by_cases hin : inR (false, bits) (a.eval (nodeInt σ)) ∧ inR (false, bits) (b.eval (nodeInt σ))
      · have := hval _ (by simp [instSem, hop, hres, hin.1, hin.2]; rfl)
        have h1 := hin.1.2
        have h0 : W128.loZ false bits = 0 := by simp [W128.loZ]
        simp only [clamp, h0] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, atMost_holds, eval_one,
          eval_minus, this]
        simp only at h1
        omega
      · obtain ⟨ys, hy, hm⟩ := h.fact
        rw [hx] at hy; cases hy
        simp [instSem, hop, hres, hin] at hm
    · split at he
      · rename_i hop
        cases he
        have := hval _ (instSem_and hop hres a0 b0)
        have h1 := and_le_left (b := b.eval (nodeInt σ)) a0
        have h2 := and_le_right (a := a.eval (nodeInt σ)) b0
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, atMost_holds, eval_one, this]
        omega
      · split at he
        · rename_i hop
          cases he
          rcases Int.lt_or_eq_of_le b0 with hb1 | hb1
          · have := hval _ (instSem_rem hop hres a0 hb1)
            have h1 := Int.emod_lt_of_pos (a.eval (nodeInt σ)) hb1
            have h2 := Int.mul_nonneg b0 (Int.ediv_nonneg a0 b0)
            have h3 := Int.emod_def (a.eval (nodeInt σ)) (b.eval (nodeInt σ))
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, atMost_holds, eval_one, this]
            omega
          · rw [← hb1] at hx
            exact (h.noTrap hx (instSem_rem0 hop)).elim
        · split at he
          · rename_i hop
            have hs := instSem_shr (M := P.M) (fn := P.fn) (a := a.eval (nodeInt σ)) (k := b.eval (nodeInt σ)) hop hres
            split at hs
            · rename_i hk
              have hv := hval _ hs
              have hpos : (0 : Int) < 2 ^ (b.eval (nodeInt σ)).toNat := Int.pow_pos (by omega)
              have h1 := Int.ediv_mul_le (a.eval (nodeInt σ)) (Int.ne_of_gt hpos)
              have h2 := Int.lt_ediv_add_one_mul_self (a.eval (nodeInt σ)) hpos
              split at he
              · rename_i hc
                have eb : b.eval (nodeInt σ) = b.rest := by simp [Affine.eval, hc.1, Lin.eval]
                rw [eb] at h1 h2 hv
                cases he
                simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, atMost_holds,
                  eval_one, eval_scale, hv]
                rw [Int.add_mul] at h2
                rw [Int.mul_comm (2 ^ b.rest.toNat)]
                omega
              · cases he
                have h3 : a.eval (nodeInt σ) / 2 ^ (b.eval (nodeInt σ)).toNat ≤ a.eval (nodeInt σ) :=
                  Int.ediv_le_self _ a0
                simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, atMost_holds, eval_one, hv]
                omega
            · exact (h.noTrap hx hs).elim
          · split at he
            · rename_i hop
              have hword := h.word hop.1 _ _ _ _ _ _ hop.2 hx hres hr rfl
              obtain ⟨z, hz, hσ⟩ := hword
              rcases Int.lt_or_eq_of_le b0 with hb1 | hb1
              · have hv : nodeInt σ (nodeVal r) = a.eval (nodeInt σ) / b.eval (nodeInt σ) := by
                  rw [nodeInt_nodeVal hσ]
                  unfold quotient at hz
                  rw [iteF (Int.ne_of_gt hb1), Int.tdiv_eq_ediv_of_nonneg a0] at hz
                  split at hz
                  · cases hz; rfl
                  · cases hz
                have h1 := Int.ediv_mul_le (a.eval (nodeInt σ)) (Int.ne_of_gt hb1)
                have h2 := Int.lt_ediv_add_one_mul_self (a.eval (nodeInt σ)) hb1
                split at he
                · rename_i hc
                  have eb : b.eval (nodeInt σ) = b.rest := by simp [Affine.eval, hc, Lin.eval]
                  rw [eb] at h1 h2 hv
                  cases he
                  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, atMost_holds,
                    eval_one, eval_scale, hv]
                  rw [Int.add_mul] at h2
                  rw [Int.mul_comm b.rest]
                  omega
                · cases he
                  have h3 : a.eval (nodeInt σ) / b.eval (nodeInt σ) ≤ a.eval (nodeInt σ) := Int.ediv_le_self _ a0
                  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, atMost_holds, eval_one, hv]
                  omega
              · unfold quotient at hz
                rw [iteT hb1.symm] at hz
                cases hz
            · cases he
  · cases he

theorem wrapped_value {r : Nat} {e : Affine} {t : Bool × Nat} (hT : Typed P σ) (h : After m P C I σ)
    (hr : I.res = some r) (ht : intType P r = some t) (he : wrapped m P I = some e) (hin : inR t (e.eval (nodeInt σ))) :
    σ r = some (.int (e.eval (nodeInt σ))) := by
  have hres := resInt_of (P := P) hr
  rw [ht] at hres
  obtain ⟨xs, hx⟩ := h.args
  unfold wrapped at he
  split at he
  · rename_i hm
    split at he
    · rename_i x y hargs
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨a, ha, b, hb, he⟩ := he
      rw [hargs] at hx
      obtain ⟨u, v, rfl, hu, hv⟩ := evalArgs_two hx
      have eu := intOpnd_val hT ha hu
      have ev := intOpnd_val hT hb hv
      subst eu ev
      rw [← hargs] at hx
      split at he
      · rename_i hop
        cases he
        obtain ⟨z, hz, hσ⟩ := h.word hm _ _ _ _ _ _ hop hx hres hr rfl
        rw [eval_plus] at hin ⊢
        rw [wrap_fits (intType_width ht) hin] at hz
        cases hz; exact hσ
      · split at he
        · rename_i hop
          cases he
          obtain ⟨z, hz, hσ⟩ := h.word hm _ _ _ _ _ _ hop hx hres hr rfl
          rw [eval_minus] at hin ⊢
          rw [wrap_fits (intType_width ht) hin] at hz
          cases hz; exact hσ
        · cases he
    · cases he
  · cases he

theorem resultRows_hold {r : Nat} (hT : Typed P σ) (h : After m P C I σ) (hr : I.res = some r) :
    ∀ row ∈ resultRows m P I r, row.Holds (nodeInt σ) := by
  unfold resultRows
  split
  · rename_i hop
    split
    · rename_i x y hargs
      cases hn : natOpnd P y with
      | none => simp
      | some n =>
        simp only [Option.map_some, Option.getD_some]
        obtain ⟨xs, hx⟩ := h.args
        rw [hargs] at hx
        obtain ⟨u, v, rfl, hu, hv⟩ := evalArgs_two hx
        obtain ⟨ev, n0⟩ := natOpnd_val hT hn hv
        subst ev
        rw [← hargs] at hx
        obtain ⟨r', hr', h'⟩ := h.value hx (instSem_sliceMake hop n0)
        rw [hr] at hr'; cases hr'
        rw [equal_hold, eval_one, nodeInt_len σ h']
        simp only [lenOf]; omega
    · simp
  · split
    · simp
    · rename_i t ht
      split
      · rename_i e _ he
        rw [equal_hold, eval_one]
        exact nodeInt_nodeVal (arith_value hT h hr ht he)
      · rename_i e _ he
        rw [equal_hold, eval_one]
        exact nodeInt_nodeVal (copied_value hT h hr ht he)
      · split
        · simp
        · rename_i hs
          cases hb : bitRows m P I t.2 (one (nodeVal r)) with
          | none => simp
          | some rows =>
            have e : t = (false, t.2) := by
              obtain ⟨s, w⟩ := t; simp at hs; subst hs; rfl
            rw [e] at ht
            exact bitRows_hold hT h hr ht hb

def Product.Holds (σ : Env) (p : Product) : Prop :=
  nodeInt σ (nodeVal p.res) = nodeInt σ (nodeVal p.left) * nodeInt σ (nodeVal p.right)

theorem productOf_holds {p : Product} (hT : Typed P σ) (h : I.args.length ≤ WIDTH → After m P C I σ)
    (hp : productOf P I = some p) : p.Holds σ := by
  unfold productOf at hp
  split at hp
  · rename_i a b r hargs hres
    split at hp
    · rename_i hc
      obtain ⟨hop, ha, hb, hr⟩ := hc
      cases hp
      have h := h (by simp [hargs, WIDTH])
      obtain ⟨ta, hta⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨tb, htb⟩ := Option.isSome_iff_exists.mp hb
      obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.mp hr
      obtain ⟨xs, hx⟩ := h.args
      rw [hargs] at hx
      obtain ⟨u, v, rfl, hu, hv⟩ := evalArgs_two hx
      rw [← hargs] at hx
      obtain ⟨x, rfl, _⟩ := intType_val hT hta hu
      obtain ⟨y, rfl, _⟩ := intType_val hT htb hv
      have := h.product x y tr r hop hx (by rw [resInt_of hres]; exact htr) hres
      unfold Product.Holds
      rw [nodeInt_nodeVal this, nodeInt_nodeVal hu, nodeInt_nodeVal hv]
    · cases hp
  · cases hp

theorem passedRows_hold (hT : Typed P σ) (h : After m P C I σ) : ∀ row ∈ passedRows P I, row.Holds (nodeInt σ) := by
  unfold passedRows
  split
  · rename_i x y hargs
    split
    · rename_i i n hi hn
      split
      · rename_i hop
        obtain ⟨xs, hx⟩ := h.args
        rw [hargs] at hx
        obtain ⟨u, v, rfl, hu, hv⟩ := evalArgs_two hx
        obtain ⟨eu, i0⟩ := natOpnd_val hT hi hu
        obtain ⟨ev, n0⟩ := natOpnd_val hT hn hv
        subst eu ev
        rw [← hargs] at hx
        have hs := instSem_checkBounds (M := P.M) (fn := P.fn) (a := i.eval (nodeInt σ)) (b := n.eval (nodeInt σ)) hop
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, atMost_holds]
        rw [iteT (And.intro i0 n0)] at hs
        split at hs
        · omega
        · exact (h.noTrap hx hs).elim
      · simp
    · simp
  · simp

theorem onArgs_eval {ps : List Nat} {args : List Opnd} {ys : List Val} (hT : Typed P σ) (hys : evalArgs P.fn σ args = some ys)
    {n : Node} {a : Affine} (h : onArgs P ps args n = some a) : a.eval (nodeInt σ) = paramNode ys ps n := by
  unfold onArgs at h
  split at h
  · rename_i hk
    obtain ⟨i, hi, hn⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, hn⟩ := Option.bind_eq_some_iff.mp hn
    obtain ⟨x, hx, hev⟩ := evalArgs_get hys ho
    rw [passed_eval hT hev hk hn]
    unfold paramNode
    simp only [hi, hx]
    rcases hk with hk | hk
    · simp only [hk, ↓reduceIte]; cases x <;> rfl
    · simp [hk, ND_LEN, ND_VAL]
  · cases h

theorem callRows_hold {S : Promises} (hC : Promised S C) (hT : Typed P σ) (h : I.args.length ≤ WIDTH → After m P C I σ)
    (hA : ∀ g args ys, I.op = .call → I.args = .func g :: args → evalArgs P.fn σ args = some ys → Asked S g ys) :
    ∀ row ∈ callRows P S I, row.Holds (nodeInt σ) := by
  unfold callRows
  split
  · rename_i g args hop hargs
    split
    · rename_i hc
      obtain ⟨ys, v, hys, hans, hres⟩ := (h hc.1).answer g args hop hargs hc.2
      intro row hrow
      obtain ⟨r, hr, hthrough⟩ := List.mem_filterMap.mp hrow
      have hold := hC g ys v hans (hA g args ys hop hargs hys) r (List.mem_of_mem_take hr)
      split at hthrough
      · rename_i hkinds
        refine (through_holds (fun t ht a hn => ?_) hthrough).mpr hold
        have hk : t.2.k = ND_VAL ∨ t.2.k = ND_LEN := by
          have := List.all_eq_true.mp hkinds.2 t ht
          simpa using this
        unfold onCall at hn
        unfold resultNode
        split at hn
        · rename_i hR
          rw [iteT hR]
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hn
          obtain ⟨x, rfl, hx⟩ := hres q hq
          have := passed_eval (P := P) (o := .val q) (n := t.2) hT (by exact hx) hk rfl
          rw [this]
          rcases hk with hk | hk
          · simp only [hk, ↓reduceIte]; cases x <;> rfl
          · simp [hk, ND_LEN, ND_VAL]
        · rename_i hR
          rw [iteF hR]
          exact onArgs_eval hT hys hn
      · cases hthrough
    · simp
  · simp

theorem wrapped_short {e : Affine} (h : wrapped m P I = some e) : I.args.length ≤ WIDTH := by
  unfold wrapped at h
  split at h
  · split at h
    · rename_i hargs; simp [hargs, WIDTH]
    · cases h
  · cases h

theorem instRows_hold {S : Promises} {shown : Bool} (hC : Promised S C) (hT : Typed P σ)
    (h : I.args.length ≤ WIDTH → After m P C I σ) (hs : shown = true → Shown m P S I σ) :
    ∀ row ∈ instRows m P S shown I, row.Holds (nodeInt σ) := by
  apply exactlyTwo_hold
  split
  · split
    · rename_i hc
      refine callRows_hold hC hT h (fun g args ys hop hargs hys => ?_)
      cases shown with
      | true => exact (hs rfl).asked g args ys hop hargs hys
      | false =>
        simp only [needless, hargs, Bool.false_or, decide_eq_true_eq] at hc
        intro r hr; rw [hc] at hr; cases hr
    · simp
  by_cases hl : I.args.length ≤ WIDTH
  · split
    · rename_i r hr
      split
      · rename_i e he
        obtain ⟨t, ht, hin⟩ := (hs rfl).fits e r he hr
        rw [equal_hold, eval_one]
        exact nodeInt_nodeVal (wrapped_value hT (h hl) hr ht he hin)
      · exact resultRows_hold hT (h hl) hr
    · exact passedRows_hold hT (h hl)
  · have h2 : ∀ x y, I.args ≠ [x, y] := fun x y e => by simp [e, WIDTH] at hl
    have h1 : ∀ x, I.args ≠ [x] := fun x e => by simp [e, WIDTH] at hl
    have ha : arith P I = none := by
      unfold arith; split
      · rename_i e; exact absurd e (h2 _ _)
      · rfl
    have hc : ∀ t, copied P I t = none := by
      intro t; unfold copied; split
      · split
        · rename_i e; exact absurd e (h1 _)
        · rename_i e; exact absurd e (h1 _)
        · rfl
      · split
        · split
          · rename_i e; exact absurd e (h1 _)
          · rfl
        · rfl
    have hb : ∀ n v, bitRows m P I n v = none := by
      intro n v; unfold bitRows; split
      · rename_i e; exact absurd e (h2 _ _)
      · rfl
    split
    · split
      · rename_i he; exact absurd (wrapped_short he) hl
      unfold resultRows
      split
      · split
        · rename_i e; exact absurd e (h2 _ _)
        · simp
      · split
        · simp
        · simp [ha, hc, hb]
    · unfold passedRows
      split
      · rename_i e; exact absurd e (h2 _ _)
      · simp

end

end Linear
