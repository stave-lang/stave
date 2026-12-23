import Boundary.Imports

open Model

namespace Boundary

section Wrapper

open Checked

structure Clause where
  code : List Inst
  flag : Nat
deriving DecidableEq, Repr

def callImport (g k : Nat) : Inst := ⟨.call, .func g :: (List.range k).map .val, some k, none⟩

def clauseBlock (n j : Nat) (c : Clause) : Checked.Block := ⟨[], c.code, .cbr (.val c.flag) (j + 2) [] (n + 2) []⟩

def wrapBlocks (g fail k : Nat) (cs : List Clause) : List Checked.Block :=
  ⟨List.range k, [callImport g k], .br 1 []⟩ :: (cs.mapIdx (clauseBlock cs.length) ++
    [⟨[], [], .ret (some (.val k))⟩, ⟨[], [⟨.call, [.func fail], none, none⟩], .unreachable⟩])

inductive Ran (P : Prog) (C : CallRel) : List Inst → Env → Env → Prop
  | nil {σ : Env} : Ran P C [] σ σ
  | snoc {L : List Inst} {I : Inst} {xs : List Val} {b i : Nat} {σ σ₁ σ₂ : Env} : Ran P C L σ σ₁ →
      evalArgs P.fn σ₁ I.args = some xs → IStep P C b i σ₁ I xs (.run b (i + 1) σ₂) → Ran P C (L ++ [I]) σ σ₂

structure Holding (σ : Env) (k : Nat) (ys : List Val) (r : Val) : Prop where
  count : ys.length = k
  args : ∀ i, i < k → σ i = ys[i]?
  answer : σ k = some r

def Clause.Local (c : Clause) (k : Nat) : Prop := ∀ I ∈ c.code, ∀ r, I.res = some r → k < r

def Clause.Proves (P : Prog) (C : CallRel) (k : Nat) (c : Clause) (E : List Val → Option Val → Prop) : Prop :=
  ∀ σ σ' ys r, Holding σ k ys r → Ran P C c.code σ σ' → σ' c.flag = some (.bool true) →
    E (ys.map seen) (some (seen r))

theorem istep_shape {P : Prog} {C : CallRel} {b i : Nat} {σ : Env} {I : Inst} {xs : List Val} {s' : St}
    (h : IStep P C b i σ I xs s') : (∃ k, s' = .trap k) ∨ (∃ x r, I.res = some r ∧ s' = .run b (i + 1) (upd σ r (some x))) ∨
      (I.res = none ∧ s' = .run b (i + 1) σ) := by
  cases h with
  | val _ h2 _ => exact .inr (.inl ⟨_, _, h2, rfl⟩)
  | unit _ h2 => exact .inr (.inr ⟨h2, rfl⟩)
  | trap => exact .inl ⟨_, rfl⟩
  | anyVal _ h2 _ => exact .inr (.inl ⟨_, _, h2, rfl⟩)
  | anyUnit _ h2 => exact .inr (.inr ⟨h2, rfl⟩)
  | anyTrap => exact .inl ⟨_, rfl⟩
  | callVal _ _ h2 _ => exact .inr (.inl ⟨_, _, h2, rfl⟩)
  | callUnit _ _ h2 => exact .inr (.inr ⟨h2, rfl⟩)
  | callTrap => exact .inl ⟨_, rfl⟩

theorem Holding.step {P : Prog} {C : CallRel} {b i k : Nat} {σ σ' : Env} {I : Inst} {xs ys : List Val} {r : Val}
    (h : Holding σ k ys r) (hs : IStep P C b i σ I xs (.run b (i + 1) σ')) (hl : ∀ v, I.res = some v → k < v) :
    Holding σ' k ys r := by
  rcases istep_shape hs with ⟨_, h1⟩ | ⟨x, v, h1, h2⟩ | ⟨_, h2⟩
  · cases h1
  · cases h2
    have := hl v h1
    exact ⟨h.count, fun j hj => by rw [upd_other _ _ (by omega)]; exact h.args j hj,
      by rw [upd_other _ _ (by omega)]; exact h.answer⟩
  · cases h2; exact h

theorem wrap_clause {g fail k j : Nat} {cs : List Clause} (h : j < cs.length) :
    (wrapBlocks g fail k cs)[j + 1]? = some (clauseBlock cs.length j cs[j]) := by
  simp [wrapBlocks, List.getElem?_append_left, h]

theorem wrap_done {g fail k : Nat} {cs : List Clause} :
    (wrapBlocks g fail k cs)[cs.length + 1]? = some ⟨[], [], .ret (some (.val k))⟩ := by
  simp [wrapBlocks]

theorem wrap_fail {g fail k : Nat} {cs : List Clause} :
    (wrapBlocks g fail k cs)[cs.length + 2]? = some ⟨[], [⟨.call, [.func fail], none, none⟩], .unreachable⟩ := by
  simp [wrapBlocks]

inductive WrapState (P : Prog) (C : CallRel) (k : Nat) (cs : List Clause) (E : Clause → List Val → Option Val → Prop)
    (ys : List Val) : St → Prop
  | start {σ : Env} : ys.length = k → (∀ i, i < k → σ i = ys[i]?) → WrapState P C k cs E ys (.run 0 0 σ)
  | answered {σ : Env} {r : Val} : Holding σ k ys r → WrapState P C k cs E ys (.run 0 1 σ)
  | testing {σ σ₁ : Env} {r : Val} {j i : Nat} (hj : j < cs.length) : Holding σ₁ k ys r → Holding σ k ys r →
      (∀ c ∈ cs.take j, E c (ys.map seen) (some (seen r))) → i ≤ cs[j].code.length →
      Ran P C (cs[j].code.take i) σ₁ σ → WrapState P C k cs E ys (.run (j + 1) i σ)
  | passed {σ : Env} {r : Val} : Holding σ k ys r → (∀ c ∈ cs, E c (ys.map seen) (some (seen r))) →
      WrapState P C k cs E ys (.run (cs.length + 1) 0 σ)
  | failed {σ : Env} {i : Nat} : WrapState P C k cs E ys (.run (cs.length + 2) i σ)
  | done {r : Val} : (∀ c ∈ cs, E c (ys.map seen) (some (seen r))) → WrapState P C k cs E ys (.ret (some r))
  | ended {t : StaveCore.Trap} : WrapState P C k cs E ys (.trap t)

theorem next_clause {P : Prog} {C : CallRel} {k : Nat} {cs : List Clause} {E : Clause → List Val → Option Val → Prop}
    {ys : List Val} {σ : Env} {r : Val} {j : Nat} (hj : j ≤ cs.length) (hh : Holding σ k ys r)
    (he : ∀ c ∈ cs.take j, E c (ys.map seen) (some (seen r))) : WrapState P C k cs E ys (.run (j + 1) 0 σ) := by
  by_cases h : j < cs.length
  · exact .testing h hh hh he (Nat.zero_le _) (by rw [List.take_zero]; exact .nil)
  · have : j = cs.length := by omega
    subst this
    exact .passed hh (by rw [List.take_length] at he; exact he)

theorem wrap_step {P : Prog} {C : CallRel} {g fail k : Nat} {cs : List Clause}
    {E : Clause → List Val → Option Val → Prop} {ys : List Val} {s s' : St} (hb : P.bs = wrapBlocks g fail k cs)
    (hl : ∀ c ∈ cs, c.Local k) (hm : ∀ c ∈ cs, c.Proves P C k (E c)) (h : WrapState P C k cs E ys s)
    (hs : Step P C s s') : WrapState P C k cs E ys s' := by
  have hclause : ∀ j (hj : j < cs.length), P.bs[j + 1]? = some (clauseBlock cs.length j cs[j]) :=
    fun j hj => by rw [hb]; exact wrap_clause hj
  have hdone : P.bs[cs.length + 1]? = some ⟨[], [], .ret (some (.val k))⟩ := by rw [hb]; exact wrap_done
  have hfail : P.bs[cs.length + 2]? = some ⟨[], [⟨.call, [.func fail], none, none⟩], .unreachable⟩ := by rw [hb]; exact wrap_fail
  have hto : ∀ {j σ s'}, j ≤ cs.length → Jump P σ (j + 1) [] s' → s' = .run (j + 1) 0 σ := by
    intro j σ s' hj h
    by_cases hlt : j < cs.length
    · exact jump_plain h (hclause j hlt) rfl
    · have : j = cs.length := by omega
      subst this; exact jump_plain h hdone rfl
  cases h with
  | start h1 h2 =>
    obtain ⟨B, hB, hc⟩ := step_cases hs
    rw [hb] at hB; cases hB
    rcases hc with ⟨I, xs, hI, _, hi⟩ | ⟨hi, _⟩
    · cases hI
      rcases istep_shape hi with ⟨_, rfl⟩ | ⟨x, r, hr, rfl⟩ | ⟨hr, _⟩
      · exact .ended
      · cases hr
        exact .answered ⟨h1, fun i hi => by rw [upd_other _ _ (by omega)]; exact h2 i hi, upd_same _ _ _⟩
      · cases hr
    · cases hi
  | answered hh =>
    obtain ⟨B, hB, hc⟩ := step_cases hs
    rw [hb] at hB; cases hB
    rcases hc with ⟨I, xs, hI, _⟩ | ⟨_, hj⟩
    · cases hI
    · rw [hto (Nat.zero_le _) hj]
      exact next_clause (Nat.zero_le _) hh (fun c hc => by cases hc)
  | testing hj hh₁ hh he hle hran =>
    rename_i σ σ₁ r j i
    obtain ⟨B, hB, hc⟩ := step_cases hs
    rw [hclause j hj] at hB; cases hB
    have hmem : cs[j] ∈ cs := List.getElem_mem hj
    rcases hc with ⟨I, xs, hI, hx, hi⟩ | ⟨hi, hle'⟩
    · have hI' : cs[j].code[i]? = some I := hI
      obtain ⟨hlt, hIe⟩ := List.getElem?_eq_some_iff.mp hI'
      have hIm : I ∈ cs[j].code := by rw [← hIe]; exact List.getElem_mem hlt
      have hran' : ∀ {σ'}, IStep P C (j + 1) i σ I xs (.run (j + 1) (i + 1) σ') →
          WrapState P C k cs E ys (.run (j + 1) (i + 1) σ') := by
        intro σ' h'
        refine .testing hj hh₁ (hh.step h' (hl _ hmem I hIm)) he hlt ?_
        rw [List.take_succ_eq_append_getElem hlt, hIe]
        exact .snoc hran hx h'
      rcases istep_shape hi with ⟨_, rfl⟩ | ⟨x, r, _, rfl⟩ | ⟨_, rfl⟩
      · exact .ended
      · exact hran' hi
      · exact hran' hi
    · have hi' : i = cs[j].code.length := hi
      subst hi'
      rw [List.take_length] at hran
      rcases hle' with ⟨hc, hj'⟩ | ⟨_, hj'⟩
      · rw [hto (j := j + 1) hj hj']
        have hflag : σ cs[j].flag = some (.bool true) := by
          unfold condVal at hc
          split at hc
          · rename_i b hv; cases hc; exact hv
          · cases hc
        refine next_clause hj hh ?_
        intro c hc
        rw [List.take_succ_eq_append_getElem hj, List.mem_append] at hc
        rcases hc with hc | hc
        · exact he c hc
        · rw [List.mem_singleton.mp hc]
          exact hm _ hmem _ _ _ _ hh₁ hran hflag
      · rw [jump_plain hj' hfail rfl]
        exact .failed
  | passed hh he =>
    obtain ⟨B, hB, hc⟩ := step_cases hs
    rw [hdone] at hB; cases hB
    rcases hc with ⟨I, xs, hI, _⟩ | ⟨_, v, hv, rfl⟩
    · cases hI
    · simp only [evalRet, evalO, hh.answer, Option.map_some] at hv
      cases hv
      exact .done he
  | failed =>
    obtain ⟨B, hB, hc⟩ := step_cases hs
    rw [hfail] at hB; cases hB
    rcases hc with ⟨I, xs, hI, _, hi⟩ | ⟨_, hl⟩
    · rcases istep_shape hi with ⟨_, rfl⟩ | ⟨x, r, _, rfl⟩ | ⟨_, rfl⟩
      · exact .ended
      · exact .failed
      · exact .failed
    · exact hl.elim
  | done => cases hs
  | ended => cases hs

theorem bindAll_range : ∀ (xs : List Val) (a : Nat) (σ : Env) (i : Nat),
    bindAll (List.range' a xs.length) xs σ i = if a ≤ i ∧ i < a + xs.length then xs[i - a]? else σ i
  | [], a, σ, i => by simp only [List.length_nil, List.range'_zero, bindAll]; rw [ite_eq_right (by omega)]
  | x :: xs, a, σ, i => by
    simp only [List.length_cons, List.range'_succ, bindAll]
    rw [bindAll_range xs (a + 1)]
    by_cases h1 : i = a
    · subst h1
      rw [ite_eq_right (by omega), ite_eq_left (by omega), upd_same, Nat.sub_self]; rfl
    · rw [upd_other _ _ h1]
      by_cases h2 : a ≤ i ∧ i < a + (xs.length + 1)
      · rw [ite_eq_left (by omega), ite_eq_left h2, show i - a = (i - (a + 1)) + 1 by omega]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right h2]

theorem wrapper_post {P : Prog} {C : CallRel} {g fail k : Nat} {cs : List Clause}
    {E : Clause → List Val → Option Val → Prop} (hb : P.bs = wrapBlocks g fail k cs) (hl : ∀ c ∈ cs, c.Local k)
    (hm : ∀ c ∈ cs, c.Proves P C k (E c)) {args : List Val} {σ₀ : Env} {v : Option Val} (hi : Init P args σ₀)
    (hr : Reach P C σ₀ (.ret v)) : ∃ r, v = some r ∧ ∀ c ∈ cs, E c (args.map seen) (some (seen r)) := by
  have key : ∀ s, Reach P C σ₀ s → WrapState P C k cs E args s := by
    intro s hs
    induction hs with
    | init =>
      obtain ⟨B, hB, ⟨hlen, _⟩, _, hσ⟩ := hi
      rw [hb] at hB; cases hB
      have hk : args.length = k := by simpa using hlen.symm
      refine .start hk ?_
      intro i hik
      rw [hσ]
      show bindAll (List.range k) args _ i = _
      rw [List.range_eq_range', ← hk, bindAll_range, ite_eq_left (by omega), Nat.sub_zero]
    | step _ hs ih => exact wrap_step hb hl hm ih hs
  generalize hs : St.ret v = s at hr
  have := key s hr
  subst hs
  cases this with
  | done h => exact ⟨_, rfl, h⟩

end Wrapper

end Boundary
