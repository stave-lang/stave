import Boundary.Guard

open Model

namespace Boundary

section Whole

open Checked

theorem call_sem {M : Module} {fn : Checked.Fn} {I : Inst} {xs ys : List Val} {g : Nat}
    (h : instSem M fn I xs = .call g ys) : I.op = .call ∧ xs = .fn g :: ys := by
  unfold instSem at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; exact ⟨by assumption, rfl⟩)
    | cases h

theorem other_sem {M : Module} {fn : Checked.Fn} {I : Inst} {xs : List Val} {t : Nat} (h : I.op = .other t) :
    instSem M fn I xs = .any := by
  simp [instSem, h]

def OnlyImports (P : Prog) : Prop :=
  ∀ (b : Nat) (B : Checked.Block) (I : Inst), P.bs[b]? = some B → I ∈ B.insts → I.op = .call →
    ∃ h rest, I.args = .func h :: rest ∧ progAt P.M h = none

theorem only_imports_call {P : Prog} {f : Frame} {g : Nat} {ys : List Val} (h : OnlyImports P) (hc : CallAt P f g ys) :
    progAt P.M g = none := by
  obtain ⟨B, I, xs, hB, hI, hx, hs⟩ := hc
  obtain ⟨hop, rfl⟩ := call_sem hs
  obtain ⟨g', rest, ha, hn⟩ := h _ B I hB (List.mem_of_getElem? hI) hop
  rw [ha] at hx
  unfold evalArgs at hx
  simp only [List.mapM_cons, evalO] at hx
  cases h1 : rest.mapM (evalO P.fn f.env) with
  | none => simp [h1] at hx
  | some zs =>
    simp only [h1] at hx
    have : g' = g := by
      have h2 : some (Val.fn g' :: zs) = some (Val.fn g :: ys) := hx
      cases h2; rfl
    rw [← this]; exact hn

theorem step_any {P : Prog} {C : CallRel} {s s' : St} (h : Step P noCall s s') : Step P C s s' := by
  cases h with
  | inst h1 h2 h3 h4 =>
    refine .inst h1 h2 h3 ?_
    cases h4 with
    | val a b c => exact .val a b c
    | unit a b => exact .unit a b
    | trap a => exact .trap a
    | anyVal a b c => exact .anyVal a b c
    | anyUnit a b => exact .anyUnit a b
    | anyTrap a => exact .anyTrap a
    | callVal _ hc => exact hc.elim
    | callUnit _ hc => exact hc.elim
    | callTrap a => exact .callTrap a
  | br h1 h2 h3 => exact .br h1 h2 h3
  | cbrT h1 h2 h3 h4 => exact .cbrT h1 h2 h3 h4
  | cbrF h1 h2 h3 h4 => exact .cbrF h1 h2 h3 h4
  | sw h1 h2 h3 h4 => exact .sw h1 h2 h3 h4
  | ret h1 h2 h3 => exact .ret h1 h2 h3

theorem call_exact {P : Prog} {f : Frame} {g : Nat} {ys : List Val} (h : CallAt P f g ys) (s' : St) :
    Exact P (.run f.blk f.ix f.env) s' := by
  intro b i σ B I n x y t r d hs hB hI hop hx
  cases hs
  have := callAt_args h hB hI hx
  rw [other_sem hop] at this
  cases this

theorem alone_reach {n g : Nat} {M : Module} {F : Foreign} {X : Nat → Pact} {P : Prog} {σ₀ : Env}
    (hp : progAt M g = some P) (hM : P.M = M) (hi : OnlyImports P) (hk : ForeignKeeps M X F) {tr : List Event}
    {c : Conf} (hr : MReach n M F (.run ⟨g, 0, 0, σ₀⟩ []) tr c) :
    ∃ s, c = put g [] s ∧ XReach P (Keeps X) σ₀ s := by
  induction hr with
  | init => exact ⟨.run 0 0 σ₀, rfl, .init⟩
  | step _ hm ih =>
    obtain ⟨s, rfl, hs⟩ := ih
    have hm := hm.1
    cases s with
    | ret v => cases hm
    | trap k => cases hm
    | run b i σ =>
      have hP : ∀ {P'}, progAt M g = some P' → P' = P := fun h => by rw [hp] at h; exact (Option.some.inj h).symm
      cases hm with
      | inner hp' _ hst =>
        cases hP hp'
        exact ⟨_, rfl, .step hs ⟨step_any hst.1, hst.2⟩⟩
      | enter hp' hc he =>
        cases hP hp'
        obtain ⟨P', _, hP', _⟩ := he
        have := only_imports_call hi hc
        rw [hM, hP'] at this; cases this
      | foreign hp' hc hn hF hres =>
        cases hP hp'
        have hx := call_exact hc
        obtain ⟨B, I, xs, hB, hI, hargs, hsem⟩ := hc
        obtain ⟨B', I', hB', hI', hres⟩ := hres
        rw [hB] at hB'; cases hB'
        rw [hI] at hI'; cases hI'
        have hpost := hk _ _ _ hn hF
        cases hre : I.res with
        | none =>
          rw [hre] at hres
          cases hres
          exact ⟨_, rfl, .step hs ⟨.inst hB hI hargs (.callUnit hsem hpost hre), hx _⟩⟩
        | some r =>
          rw [hre] at hres
          obtain ⟨x, rfl, hb, rfl⟩ := hres
          refine ⟨.run b (i + 1) (upd σ r (some (seen x))), rfl, .step hs ⟨.inst hB hI hargs (.callVal hsem ?_ hre hb), hx _⟩⟩
          unfold Keeps
          simpa [seen_seen] using hpost
      | foreignTrap hp' hc _ _ =>
        cases hP hp'
        have hx := call_exact hc
        obtain ⟨B, I, xs, hB, hI, hargs, hsem⟩ := hc
        exact ⟨.trap _, rfl, .step hs ⟨.inst hB hI hargs (.callTrap hsem), hx _⟩⟩

def testClauses (k : Nat) (ts : List Test) : List Clause := ts.mapIdx (fun j t => t.clause k (k + 1 + j))

theorem test_clause_mem {k : Nat} {ts : List Test} {c : Clause} (h : c ∈ testClauses k ts) :
    ∃ t ∈ ts, ∃ d, k < d ∧ c = t.clause k d := by
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp h
  exact ⟨ts[j], List.getElem_mem hj, k + 1 + j, by omega, rfl⟩

theorem guarded_only_imports {M : Module} {w fail : Nat} {fn : Checked.Fn} {ts : List Test} {locals : List Nat}
    {consts : List Checked.Const} (hn : fn.body = none)
    (hf : progAt (guardImport M w fail fn (testClauses fn.params.length ts) locals consts) fail = none) :
    OnlyImports (guardProg M w fail fn (testClauses fn.params.length ts) locals consts) := by
  intro b B I hB hI hop
  have hmem : B ∈ wrapBlocks M.fns.length fail fn.params.length (testClauses fn.params.length ts) := List.mem_of_getElem? hB
  unfold wrapBlocks at hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · cases List.mem_singleton.mp hI
    refine ⟨_, _, rfl, ?_⟩
    rw [progAt_none]
    show ((guardImport M w fail fn (testClauses fn.params.length ts) locals consts).fns[M.fns.length]?).bind (·.body) = none
    simp [guardImport, hn]
  · rcases List.mem_append.mp hmem with hmem | hmem
    · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hmem
      obtain ⟨t, _, d, _, hc⟩ := test_clause_mem (List.getElem_mem hj)
      have hI' : I ∈ (testClauses fn.params.length ts)[j].code := hI
      rw [hc] at hI'
      cases List.mem_singleton.mp hI'
      cases t with | mk c l r => cases c <;> cases hop
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · cases hI
      · cases List.mem_singleton.mp hmem
        cases List.mem_singleton.mp hI
        exact ⟨_, _, rfl, hf⟩

theorem guarded_result {n : Nat} {M : Module} {w fail : Nat} {fn : Checked.Fn} {ts : List Test} {locals : List Nat}
    {consts : List Checked.Const} (hw : w < M.fns.length) (hn : fn.body = none)
    (hf : progAt (guardImport M w fail fn (testClauses fn.params.length ts) locals consts) fail = none)
    (ht : ∀ t ∈ ts, t.left.Within fn.params.length ∧ t.right.Within fn.params.length) (F : Foreign)
    {ys : List Val} {f₀ : Frame}
    (h₀ : Enter (guardImport M w fail fn (testClauses fn.params.length ts) locals consts) w ys f₀)
    {tr : List Event} {v : Option Val}
    (hr : MReach n (guardImport M w fail fn (testClauses fn.params.length ts) locals consts) F (.run f₀ []) tr (.ret v [])) :
    ∃ r, v = some r ∧ ∀ t ∈ ts, t.Holds (guardFn M fail fn (testClauses fn.params.length ts) locals consts)
      (ys.map seen) (some (seen r)) := by
  obtain ⟨P, args, hP, ha, hi, h1, h2, h3⟩ := h₀
  rw [guard_prog hw] at hP; cases hP
  obtain ⟨g, b, i, σ⟩ := f₀
  cases h1; cases h2; cases h3
  obtain ⟨s, hs, hx⟩ := alone_reach (X := fun _ => {}) (guard_prog hw) rfl (guarded_only_imports hn hf)
    (unconstrained_imports (fun _ _ _ _ => trivial) F) hr
  cases s with
  | run => cases hs
  | trap => cases hs
  | ret v' =>
    cases hs
    obtain ⟨r, rfl, hE⟩ := wrapper_post (g := M.fns.length) (fail := fail) (k := fn.params.length)
      (cs := testClauses fn.params.length ts)
      (E := fun c ys v => ∀ t ∈ ts, (∃ d, c = t.clause fn.params.length d) →
        t.Holds (guardFn M fail fn (testClauses fn.params.length ts) locals consts) ys v)
      rfl (by
        intro c hc I hI r hr
        obtain ⟨t, _, d, hd, rfl⟩ := test_clause_mem hc
        cases List.mem_singleton.mp hI; cases hr; exact hd)
      (by
        intro c hc σ σ' ys r hh hran hflag t ht' ⟨d, hcd⟩
        subst hcd
        exact test_proves t (ht t ht').1 (ht t ht').2 σ σ' ys r hh hran hflag) hi hx.reach
    refine ⟨r, rfl, fun t ht' => ?_⟩
    obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem ht'
    rw [ha] at hE
    exact hE (t.clause fn.params.length (fn.params.length + 1 + j))
      (List.mem_mapIdx.mpr ⟨j, hj, by rw [hjt]⟩) t ht' ⟨_, rfl⟩

end Whole

end Boundary
