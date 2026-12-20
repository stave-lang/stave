import Checked.Main

/-! # Deleting checks that never fire preserves every run

Replacing each instruction at a listed flat index by a `nop` with the same operands gives a
program with exactly the same reachable states, hence the same traps and returns, when every
listed instruction never fires. -/

namespace Checked

def nopOf (I : Inst) : Inst := { I with op := .nop }

def delSite (bs : List Block) (Q : List Nat) (b j : Nat) : Bool :=
  Q.any (fun q => ((flat bs)[q]?.map (fun x => (x.1, x.2.1))) == some (b, j))

def delBlock (bs : List Block) (Q : List Nat) (b : Nat) (B : Block) : Block :=
  { B with insts := B.insts.mapIdx (fun j I => if delSite bs Q b j then nopOf I else I) }

def deleteP (P : Prog) (Q : List Nat) : Prog := { P with bs := P.bs.mapIdx (delBlock P.bs Q) }

section
variable {P : Prog} {Q : List Nat} {C : CallRel} {σ0 : Env}

theorem del_get {b : Nat} : (deleteP P Q).bs[b]? = (P.bs[b]?).map (delBlock P.bs Q b) := List.getElem?_mapIdx

theorem del_insts {b j : Nat} {B : Block} :
    (delBlock P.bs Q b B).insts[j]? = (B.insts[j]?).map (fun I => if delSite P.bs Q b j then nopOf I else I) :=
  List.getElem?_mapIdx

theorem del_len {bs : List Block} {Q : List Nat} {b : Nat} {B : Block} :
    (delBlock bs Q b B).insts.length = B.insts.length := List.length_mapIdx

theorem delSite_flat {b j : Nat} {B : Block} {I : Inst} (hB : P.bs[b]? = some B) (hI : B.insts[j]? = some I)
    (h : delSite P.bs Q b j = true) : ∃ q ∈ Q, (flat P.bs)[q]? = some (b, j, I) := by
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  cases hf : (flat P.bs)[q]? with
  | none => rw [hf] at e; cases e
  | some x =>
    obtain ⟨b', j', I'⟩ := x
    rw [hf] at e
    simp only [Option.map_some, beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have ⟨_, hI', _⟩ := flat_get hf
    rw [blockAt_get hB, hI] at hI'
    cases hI'
    exact ⟨q, hq, hf⟩

theorem IStep.move {P' : Prog} (hM : P'.M = P.M) (hfn : P'.fn = P.fn) {b i : Nat} {σ : Env} {I : Inst}
    {xs : List Val} {s : St} (h : IStep P C b i σ I xs s) : IStep P' C b i σ I xs s := by
  have hb : ∀ r x, BindOk P r x → BindOk P' r x := by
    intro r x hx; obtain ⟨t, h1, h2⟩ := hx; exact ⟨t, by rw [hfn]; exact h1, by rw [hM]; exact h2⟩
  cases h with
  | val h1 h2 h3 => exact .val (by rw [hM, hfn]; exact h1) h2 (hb _ _ h3)
  | unit h1 h2 => exact .unit (by rw [hM, hfn]; exact h1) h2
  | trap h1 => exact .trap (by rw [hM, hfn]; exact h1)
  | anyVal h1 h2 h3 => exact .anyVal (by rw [hM, hfn]; exact h1) h2 (hb _ _ h3)
  | anyUnit h1 h2 => exact .anyUnit (by rw [hM, hfn]; exact h1) h2
  | anyTrap h1 => exact .anyTrap (by rw [hM, hfn]; exact h1)
  | callVal h1 h2 h3 h4 => exact .callVal (by rw [hM, hfn]; exact h1) h2 h3 (hb _ _ h4)
  | callUnit h1 h2 h3 => exact .callUnit (by rw [hM, hfn]; exact h1) h2 h3
  | callTrap h1 => exact .callTrap (by rw [hM, hfn]; exact h1)

theorem IStep.unit_inv {P : Prog} {b i : Nat} {σ : Env} {I : Inst} {xs : List Val} {s : St}
    (hs : instSem P.M P.fn I xs = .unit) (h : IStep P C b i σ I xs s) : I.res = none ∧ s = .run b (i + 1) σ := by
  cases h <;> simp_all

theorem instSem_nopOf (M : Module) (fn : Fn) (I : Inst) (xs : List Val) : instSem M fn (nopOf I) xs = .unit := by
  simp [instSem, nopOf]

theorem paramsOk_move {P' : Prog} (hM : P'.M = P.M) (hfn : P'.fn = P.fn) {ps : List Nat} {xs : List Val}
    (h : ParamsOk P ps xs) : ParamsOk P' ps xs := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun i p x hp hx => ?_⟩
  obtain ⟨t, e1, e2⟩ := h2 i p x hp hx
  exact ⟨t, by rw [hfn]; exact e1, by rw [hM]; exact e2⟩

theorem jump_del {σ : Env} {t : Nat} {as : List Opnd} {s : St} (h : Jump P σ t as s) : Jump (deleteP P Q) σ t as s := by
  obtain ⟨B, xs, hB, hx, hp, rfl⟩ := h
  exact ⟨delBlock P.bs Q t B, xs, by rw [del_get, hB]; rfl, hx, paramsOk_move rfl rfl hp, rfl⟩

theorem jump_undel {σ : Env} {t : Nat} {as : List Opnd} {s : St} (h : Jump (deleteP P Q) σ t as s) : Jump P σ t as s := by
  obtain ⟨B', xs, hB', hx, hp, rfl⟩ := h
  rw [del_get] at hB'
  cases hB : P.bs[t]? with
  | none => rw [hB] at hB'; cases hB'
  | some B =>
    rw [hB] at hB'; cases hB'
    exact ⟨B, xs, hB, hx, paramsOk_move rfl rfl hp, rfl⟩

theorem step_del (hQ : ∀ q ∈ Q, NeverFires P C σ0 q) {s s' : St} (hr : Reach P C σ0 s) :
    Step P C s s' ↔ Step (deleteP P Q) C s s' := by
  have hgB : ∀ {b B}, P.bs[b]? = some B → (deleteP P Q).bs[b]? = some (delBlock P.bs Q b B) := by
    intro b B hB; rw [del_get, hB]; rfl
  constructor
  · intro h
    cases h with
    | @inst b i σ B I xs _ hB hI hx his =>
      have hI' : (delBlock P.bs Q b B).insts[i]? = some (if delSite P.bs Q b i then nopOf I else I) := by
        rw [del_insts, hI]; rfl
      by_cases hd : delSite P.bs Q b i = true
      · rw [ite_eq_left hd] at hI'
        obtain ⟨q, hq, hf⟩ := delSite_flat hB hI hd
        have hs := hQ q hq b i I σ xs hf hr hx
        obtain ⟨hres, rfl⟩ := his.unit_inv hs
        exact .inst (hgB hB) hI' hx (.unit (instSem_nopOf _ _ _ _) hres)
      · rw [ite_eq_right hd] at hI'
        exact .inst (hgB hB) hI' hx (IStep.move (P := P) (P' := deleteP P Q) rfl rfl his)
    | br hB ht hj => have e := Step.br (C := C) (hgB hB) ht (jump_del hj); rw [del_len] at e; exact e
    | cbrT hB ht hc hj => have e := Step.cbrT (C := C) (hgB hB) ht hc (jump_del hj); rw [del_len] at e; exact e
    | cbrF hB ht hc hj => have e := Step.cbrF (C := C) (hgB hB) ht hc (jump_del hj); rw [del_len] at e; exact e
    | sw hB ht hm hj => have e := Step.sw (C := C) (hgB hB) ht hm (jump_del hj); rw [del_len] at e; exact e
    | ret hB ht he => have e := Step.ret (C := C) (hgB hB) ht he; rw [del_len] at e; exact e
  · intro h
    have hback : ∀ {b B'}, (deleteP P Q).bs[b]? = some B' → ∃ B, P.bs[b]? = some B ∧ B' = delBlock P.bs Q b B := by
      intro b B' hB'
      rw [del_get] at hB'
      cases hB : P.bs[b]? with
      | none => rw [hB] at hB'; cases hB'
      | some B => rw [hB] at hB'; cases hB'; exact ⟨B, rfl, rfl⟩
    cases h with
    | @inst b i σ B' I' xs _ hB' hI' hx his =>
      obtain ⟨B, hB, rfl⟩ := hback hB'
      rw [del_insts] at hI'
      cases hI : B.insts[i]? with
      | none => rw [hI] at hI'; cases hI'
      | some I =>
        rw [hI] at hI'
        simp only [Option.map_some, Option.some.injEq] at hI'
        by_cases hd : delSite P.bs Q b i = true
        · rw [ite_eq_left hd] at hI'
          subst hI'
          obtain ⟨q, hq, hf⟩ := delSite_flat hB hI hd
          have hs := hQ q hq b i I σ xs hf hr hx
          obtain ⟨hres, rfl⟩ := his.unit_inv (instSem_nopOf _ _ _ _)
          exact .inst hB hI hx (.unit hs hres)
        · rw [ite_eq_right hd] at hI'
          subst hI'
          exact .inst hB hI hx (IStep.move (P := deleteP P Q) (P' := P) rfl rfl his)
    | br hB' ht hj =>
      obtain ⟨B, hB, rfl⟩ := hback hB'
      rw [del_len]; exact .br hB ht (jump_undel hj)
    | cbrT hB' ht hc hj =>
      obtain ⟨B, hB, rfl⟩ := hback hB'
      rw [del_len]; exact .cbrT hB ht hc (jump_undel hj)
    | cbrF hB' ht hc hj =>
      obtain ⟨B, hB, rfl⟩ := hback hB'
      rw [del_len]; exact .cbrF hB ht hc (jump_undel hj)
    | sw hB' ht hm hj =>
      obtain ⟨B, hB, rfl⟩ := hback hB'
      rw [del_len]; exact .sw hB ht hm (jump_undel hj)
    | ret hB' ht he =>
      obtain ⟨B, hB, rfl⟩ := hback hB'
      rw [del_len]; exact .ret hB ht he

/-- Deleting never-firing instructions keeps exactly the same reachable states. -/
theorem reach_del (hQ : ∀ q ∈ Q, NeverFires P C σ0 q) (s : St) :
    Reach P C σ0 s ↔ Reach (deleteP P Q) C σ0 s := by
  constructor
  · intro h
    induction h with
    | init => exact .init
    | step hs hst ih => exact .step ih ((step_del hQ hs).mp hst)
  · intro h
    induction h with
    | init => exact .init
    | step _ hst ih => exact .step ih ((step_del hQ ih).mpr hst)

end

/-- **Deletion theorem.** For an accepted witness, replacing its removable checks by `nop`s keeps
every reachable state, return and trap, for every entry state and callee behaviour. -/
theorem checkFunc_delete {M : Module} {w : FnWitness} {out : Checked} {fn : Fn} {bs : List Block}
    (h : checkFunc M w = .ok out) (hfn : M.fns[w.func]? = some fn) (hb : fn.body = some bs) (hwf : WF bs)
    (C : CallRel) {args : List Val} {σ0 : Env} (h0 : Init ⟨M, fn, bs⟩ args σ0) (s : St) :
    Reach ⟨M, fn, bs⟩ C σ0 s ↔ Reach (deleteP ⟨M, fn, bs⟩ out.insts) C σ0 s :=
  reach_del (checkFunc_sound h hfn hb hwf C h0).1 s

end Checked
