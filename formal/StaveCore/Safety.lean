import StaveCore.ValTyping
import StaveCore.Safety.Basic
import StaveCore.Safety.Diverge

/-!
# Stave Core: type safety

A well-typed program never reaches `stuck`: each result is a value of its static type, one of
the four traps, or fuel exhaustion. The facts about `hasBreaks` and `dvs` need no typing.

These statements do not exclude traps or timeouts, and say nothing about stack overflow.
-/

namespace StaveCore

theorem execS_not_brk {P : Prog} (n : Nat) {E E' : Env} {s : Stmt} {σ : Sig}
    (h : execS P n E s = .ok (σ, E')) (hb : hasBreak s = false) : σ ≠ .brk :=
  (Safety.notBrk P n).1 E s hb (σ, E') h

theorem exec_not_brk {P : Prog} (n : Nat) {E E' : Env} {ss : List Stmt} {σ : Sig}
    (h : exec P n E ss = .ok (σ, E')) (hb : hasBreaks ss = false) : σ ≠ .brk :=
  (Safety.notBrk P n).2 E ss hb (σ, E') h

theorem execS_dv {P : Prog} (n : Nat) {E E' : Env} {s : Stmt} {σ : Sig}
    (h : execS P n E s = .ok (σ, E')) (hd : dv s = true) : σ ≠ .normal :=
  (Safety.divergent P n).1 E s hd (σ, E') h

theorem exec_dvs {P : Prog} (n : Nat) {E E' : Env} {ss : List Stmt} {σ : Sig}
    (h : exec P n E ss = .ok (σ, E')) (hd : dvs ss = true) : σ ≠ .normal :=
  (Safety.divergent P n).2 E ss hd (σ, E') h

namespace Safety

/-- What a statement result must satisfy: the environment extends the entry shape, `normal`
leaves the output shape, `ret` carries a value of the return type, and outside a loop no
`brk` or `cont` escapes. -/
def StOk (ρ : Ty) (lp : Bool) (Γ Γ' : TyEnv) (p : Sig × Env) : Prop :=
  (∃ Δ : TyEnv, EnvTy p.2 (Δ ++ Γ)) ∧ (p.1 = .normal → EnvTy p.2 Γ') ∧
    (∀ v : Val, p.1 = .ret v → ValTy v ρ) ∧ (lp = false → p.1 ≠ .brk ∧ p.1 ≠ .cont)

theorem stOk_same {ρ : Ty} {lp : Bool} {Γ : TyEnv} {E : Env} (hE : EnvTy E Γ) :
    StOk ρ lp Γ Γ (.normal, E) := by
  refine ⟨⟨[], hE⟩, fun _ => hE, ?_, fun _ => ⟨?_, ?_⟩⟩
  · intro v h
    cases h
  · intro h
    cases h
  · intro h
    cases h

theorem stOk_ret {ρ : Ty} {lp : Bool} {Γ Γ' : TyEnv} {E : Env} {v : Val} (hE : EnvTy E Γ)
    (hv : ValTy v ρ) : StOk ρ lp Γ Γ' (.ret v, E) := by
  refine ⟨⟨[], hE⟩, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩
  · intro h
    cases h
  · intro w h
    cases h
    exact hv
  · intro h
    cases h
  · intro h
    cases h

theorem stOk_let {ρ : Ty} {lp : Bool} {Γ : TyEnv} {E : Env} {x : VarId} {v : Val} {τ : Ty}
    {m : Bool} (hE : EnvTy E Γ) (hv : ValTy v τ) :
    StOk ρ lp Γ ((x, τ, m) :: Γ) (.normal, (x, v) :: E) := by
  refine ⟨⟨[(x, τ, m)], EnvTy.cons hv hE⟩, fun _ => EnvTy.cons hv hE, ?_, fun _ => ⟨?_, ?_⟩⟩
  · intro w h
    cases h
  · intro h
    cases h
  · intro h
    cases h

/-- In scope `Γ`, a result that is not `normal` satisfies `StOk` for any output shape. -/
theorem stOk_out {ρ : Ty} {lp : Bool} {Γ Γ1 Γ2 : TyEnv} {σ : Sig} {E : Env}
    (h : StOk ρ lp Γ Γ1 (σ, E)) (hn : σ ≠ .normal) : StOk ρ lp Γ Γ2 (σ, E) :=
  ⟨h.1, fun h' => absurd h' hn, h.2.2.1, h.2.2.2⟩

theorem stOk_extend {ρ : Ty} {lp : Bool} {Γ Δ1 Γ2 : TyEnv} {p : Sig × Env}
    (h : StOk ρ lp (Δ1 ++ Γ) Γ2 p) : StOk ρ lp Γ Γ2 p := by
  obtain ⟨⟨Δ, hΔ⟩, h2, h3, h4⟩ := h
  refine ⟨⟨Δ ++ Δ1, ?_⟩, h2, h3, h4⟩
  rw [List.append_assoc]
  exact hΔ

theorem safe_inScope {ρ : Ty} {lp : Bool} {Γ Γ1 : TyEnv} {E : Env} {r : Res (Sig × Env)}
    (hE : EnvTy E Γ) (hr : Safe r (StOk ρ lp Γ Γ1)) : Safe (inScope E r) (StOk ρ lp Γ Γ) := by
  unfold inScope
  refine safe_bind hr fun p hp => safe_ok ?_
  obtain ⟨⟨Δ, hΔ⟩, _, h3, h4⟩ := hp
  have hR := envTy_restore hE hΔ
  exact ⟨⟨[], hR⟩, fun _ => hR, h3, h4⟩

theorem safe_loopNext {ρ : Ty} {lp : Bool} {Γ Γ1 : TyEnv} {E : Env} {r : Sig × Env}
    {again : Env → Res (Sig × Env)} (hE : EnvTy E Γ) (hr : StOk ρ true Γ Γ1 r)
    (hag : ∀ E' : Env, EnvTy E' Γ → Safe (again E') (StOk ρ lp Γ Γ)) :
    Safe (loopNext E r again) (StOk ρ lp Γ Γ) := by
  obtain ⟨σ, E1⟩ := r
  obtain ⟨⟨Δ, hΔ⟩, _, h3, _⟩ := hr
  have hR := envTy_restore hE hΔ
  cases σ with
  | normal =>
    simp only [loopNext]
    exact hag _ hR
  | cont =>
    simp only [loopNext]
    exact hag _ hR
  | brk =>
    simp only [loopNext]
    exact safe_ok (stOk_same hR)
  | ret v =>
    simp only [loopNext]
    exact safe_ok (stOk_ret hR (h3 v rfl))

theorem safe_seqNext {ρ : Ty} {lp : Bool} {Γ Δ1 Γ2 : TyEnv} {r : Sig × Env}
    {k : Env → Res (Sig × Env)} (hr : StOk ρ lp Γ (Δ1 ++ Γ) r)
    (hk : ∀ E' : Env, EnvTy E' (Δ1 ++ Γ) → Safe (k E') (StOk ρ lp (Δ1 ++ Γ) Γ2)) :
    Safe (seqNext r k) (StOk ρ lp Γ Γ2) := by
  obtain ⟨σ, E1⟩ := r
  cases σ with
  | normal =>
    simp only [seqNext]
    exact safe_mono (hk E1 (hr.2.1 rfl)) fun p hp => stOk_extend hp
  | brk =>
    simp only [seqNext]
    exact safe_ok (stOk_out hr (by intro h; cases h))
  | cont =>
    simp only [seqNext]
    exact safe_ok (stOk_out hr (by intro h; cases h))
  | ret v =>
    simp only [seqNext]
    exact safe_ok (stOk_out hr (by intro h; cases h))

/-- A body that cannot fall through in a non-unit fn, run outside any loop, finishes the call. -/
theorem safe_finish {ρ : Ty} {Γ Γ' : TyEnv} {σ : Sig} {E' : Env}
    (hok : StOk ρ false Γ Γ' (σ, E')) (hdv : ρ ≠ .unit → σ ≠ .normal) :
    Safe (finishCall ρ σ) (fun v => ValTy v ρ) := by
  cases σ with
  | normal =>
    by_cases hρ : ρ = .unit
    · subst hρ
      simp only [finishCall]
      exact safe_ok ValTy.unit
    · exact absurd rfl (hdv hρ)
  | brk => exact absurd rfl (hok.2.2.2 rfl).1
  | cont => exact absurd rfl (hok.2.2.2 rfl).2
  | ret v =>
    simp only [finishCall]
    exact safe_ok (hok.2.2.1 v rfl)

theorem safe_assignVal {P : Prog} {ρ : Ty} {lp : Bool} {Γ : TyEnv} {E : Env} {x : VarId}
    {idx : List Expr} {ks : List Val} {v : Val} {τ0 τ : Ty} (hE : EnvTy E Γ)
    (hx : lookupTy Γ x = some (τ0, true)) (hp : PlaceTy P Γ τ0 idx τ)
    (hks : ValsTy ks (List.replicate idx.length (.int .usize))) (hv : ValTy v τ) :
    Safe (assignVal E x ks v) (StOk ρ lp Γ Γ) := by
  obtain ⟨old, hold, holdt⟩ := envTy_get hE hx
  unfold assignVal
  rw [hold]
  exact safe_bind (writeAt_safe hp holdt hks hv) fun nw hnw =>
    safe_ok (stOk_same (envTy_set hE hx hnw))

/-- The six claims at one fuel. -/
structure AllSafe (P : Prog) (n : Nat) : Prop where
  ev : ∀ {Γ : TyEnv} {E : Env} {e : Expr} {τ : Ty}, HasTy P Γ e τ → EnvTy E Γ →
    Safe (eval P n E e) (fun v => ValTy v τ)
  args : ∀ {Γ : TyEnv} {E : Env} {es : List Expr} {τs : List Ty}, HasTys P Γ es τs →
    EnvTy E Γ → Safe (evalArgs P n E es) (fun vs => ValsTy vs τs)
  reqs : ∀ {Γ : TyEnv} {E : Env} {cs : List Expr}, (∀ c : Expr, c ∈ cs → HasTy P Γ c .bool) →
    EnvTy E Γ → Safe (checkReqs P n E cs) (fun _ => True)
  call : ∀ {f : FnId} {fd : Fn} {vs : List Val}, P.find? f = some fd →
    ValsTy vs (fd.params.map Prod.snd) → Safe (callFn P n f vs) (fun v => ValTy v fd.ret)
  stmt : ∀ {ρ : Ty} {lp : Bool} {Γ Γ' : TyEnv} {E : Env} {s : Stmt}, StmtTy P ρ lp Γ s Γ' →
    EnvTy E Γ → Safe (execS P n E s) (StOk ρ lp Γ Γ')
  stmts : ∀ {ρ : Ty} {lp : Bool} {Γ Γ' : TyEnv} {E : Env} {ss : List Stmt},
    StmtsTy P ρ lp Γ ss Γ' → EnvTy E Γ → Safe (exec P n E ss) (StOk ρ lp Γ Γ')

theorem allSafe_zero (P : Prog) : AllSafe P 0 where
  ev := by
    intros
    simp only [eval]
    exact safe_timeout
  args := by
    intros
    simp only [evalArgs]
    exact safe_timeout
  reqs := by
    intros
    simp only [checkReqs]
    exact safe_timeout
  call := by
    intros
    simp only [callFn]
    exact safe_timeout
  stmt := by
    intros
    simp only [execS]
    exact safe_timeout
  stmts := by
    intros
    simp only [exec]
    exact safe_timeout

theorem allSafe_succ {P : Prog} (hP : ProgTy P) (n : Nat) (ih : AllSafe P n) :
    AllSafe P (n + 1) where
  ev := by
    intro Γ E e τ he hE
    cases he with
    | lit _ =>
      simp only [eval]
      exact safe_ok (ValTy.int _ _)
    | blit =>
      simp only [eval]
      exact safe_ok (ValTy.bool _)
    | var hx =>
      obtain ⟨v, hv, hvt⟩ := envTy_get hE hx
      simp only [eval, varVal, hv]
      exact safe_ok hvt
    | neg h1 _ =>
      simp only [eval]
      exact safe_bind (ih.ev h1 hE) fun v hv => by
        cases hv
        simp only [evalUn]
        exact safe_intRes _ _
    | bnot h1 =>
      simp only [eval]
      exact safe_bind (ih.ev h1 hE) fun v hv => by
        cases hv
        simp only [evalUn]
        exact safe_ok (ValTy.int _ _)
    | lnot h1 =>
      simp only [eval]
      exact safe_bind (ih.ev h1 hE) fun v hv => by
        cases hv
        simp only [evalUn]
        exact safe_ok (ValTy.bool _)
    | bin h1 h2 =>
      simp only [eval]
      exact safe_bind (ih.ev h1 hE) fun v1 hv1 =>
        safe_bind (ih.ev h2 hE) fun v2 hv2 => safe_evalBin _ hv1 hv2
    | cmpInt h1 h2 =>
      simp only [eval]
      exact safe_bind (ih.ev h1 hE) fun v1 hv1 =>
        safe_bind (ih.ev h2 hE) fun v2 hv2 => safe_evalCmpInt _ hv1 hv2
    | cmpBool h1 h2 hop =>
      simp only [eval]
      exact safe_bind (ih.ev h1 hE) fun v1 hv1 =>
        safe_bind (ih.ev h2 hE) fun v2 hv2 => safe_evalCmpBool hop hv1 hv2
    | land h1 h2 =>
      simp only [eval]
      exact safe_bind (ih.ev h1 hE) fun v hv => by
        cases hv with
        | bool b =>
          cases b
          · simp only [branch_false]
            exact safe_ok (ValTy.bool _)
          · simp only [branch_true]
            exact ih.ev h2 hE
    | lor h1 h2 =>
      simp only [eval]
      exact safe_bind (ih.ev h1 hE) fun v hv => by
        cases hv with
        | bool b =>
          cases b
          · simp only [branch_false]
            exact ih.ev h2 hE
          · simp only [branch_true]
            exact safe_ok (ValTy.bool _)
    | castInt h1 _ =>
      simp only [eval]
      exact safe_bind (ih.ev h1 hE) fun v hv => by
        cases hv
        simp only [evalCast]
        exact safe_ok (ValTy.int _ _)
    | castBool h1 _ =>
      simp only [eval]
      exact safe_bind (ih.ev h1 hE) fun v hv => by
        cases hv
        simp only [evalCast]
        exact safe_ok (ValTy.int _ _)
    | ifte hc h1 h2 =>
      simp only [eval]
      exact safe_bind (ih.ev hc hE) fun v hv => by
        cases hv with
        | bool b =>
          cases b
          · simp only [branch_false]
            exact ih.ev h2 hE
          · simp only [branch_true]
            exact ih.ev h1 hE
    | call hf hes =>
      simp only [eval]
      exact safe_bind (ih.args hes hE) fun vs hvs => ih.call hf hvs
    | arrLit _ _ hes =>
      simp only [eval]
      exact safe_bind (ih.args hes hE) fun vs hvs => safe_ok (valTy_arr_of_valsTy hvs)
    | arrRep h1 _ =>
      simp only [eval]
      exact safe_bind (ih.ev h1 hE) fun v hv => safe_ok (valTy_replicate _ hv)
    | index ha hi =>
      obtain ⟨τ0, h0, hp⟩ := chain_ty (HasTy.index ha hi)
      simp only [eval]
      exact safe_bind (ih.ev h0 hE) fun vb hvb =>
        safe_bind (evalPath_safe (fun hi => ih.ev hi hE) hp hvb) fun ks hks =>
          readAt_safe hp hvb hks
    | len ha _ =>
      simp only [eval]
      exact safe_bind (ih.ev ha hE) fun va hva => safe_lenVal hva
  args := by
    intro Γ E es τs hes hE
    cases hes with
    | nil =>
      simp only [evalArgs]
      exact safe_ok ValsTy.nil
    | cons h1 h2 =>
      simp only [evalArgs]
      exact safe_bind (ih.ev h1 hE) fun v hv =>
        safe_bind (ih.args h2 hE) fun vs hvs => safe_ok (ValsTy.cons hv hvs)
  reqs := by
    intro Γ E cs hcs hE
    cases cs with
    | nil =>
      simp only [checkReqs]
      exact safe_ok trivial
    | cons c cs =>
      simp only [checkReqs]
      exact safe_bind (ih.ev (hcs c (List.mem_cons.2 (Or.inl rfl))) hE) fun v hv => by
        cases hv with
        | bool b =>
          cases b
          · simp only [branch_false]
            exact safe_trap _
          · simp only [branch_true]
            exact ih.reqs (fun c' hc' => hcs c' (List.mem_cons.2 (Or.inr hc'))) hE
  call := by
    intro f fd vs hf hvs
    have hfd : FnTy P fd := hP.fns_ok fd (findFn_mem hf)
    obtain ⟨E, hb, hET⟩ := bindParams_ok hvs
    obtain ⟨Γ', hbody⟩ := hfd.body_ty
    simp only [callFn, enterFn, hf, hb]
    exact safe_bind (ih.reqs hfd.req_bool hET) fun _ _ =>
      safe_bindEq (ih.stmts hbody hET) fun r hr hok => by
        obtain ⟨σ, E'⟩ := r
        exact safe_finish hok fun hne => exec_dvs n hr (hfd.body_dv hne)
  stmt := by
    intro ρ lp Γ Γ' E s hs hE
    cases hs with
    | letS he _ =>
      simp only [execS]
      exact safe_bind (ih.ev he hE) fun v hv => safe_ok (stOk_let hE hv)
    | assign hx hp he =>
      obtain ⟨old, hold, holdt⟩ := envTy_get hE hx
      simp only [execS, varVal, hold, Res.bind_ok]
      exact safe_bind (evalPath_safe (fun hi => ih.ev hi hE) hp holdt) fun ks hks =>
        safe_bind (ih.ev he hE) fun v hv => safe_assignVal hE hx hp hks hv
    | expr hc =>
      simp only [execS]
      exact safe_bind (ih.ev hc hE) fun _ _ => safe_ok (stOk_same hE)
    | discard he =>
      simp only [execS]
      exact safe_bind (ih.ev he hE) fun _ _ => safe_ok (stOk_same hE)
    | ifte hc h1 h2 =>
      simp only [execS]
      exact safe_bind (ih.ev hc hE) fun v hv => by
        cases hv with
        | bool b =>
          cases b
          · simp only [branch_false]
            exact safe_inScope hE (ih.stmts h2 hE)
          · simp only [branch_true]
            exact safe_inScope hE (ih.stmts h1 hE)
    | whileS hc hb =>
      simp only [execS]
      exact safe_bind (ih.ev hc hE) fun v hv => by
        cases hv with
        | bool b =>
          cases b
          · simp only [branch_false]
            exact safe_ok (stOk_same hE)
          · simp only [branch_true]
            exact safe_bind (ih.stmts hb hE) fun r hr =>
              safe_loopNext hE hr fun E' hE' => ih.stmt (StmtTy.whileS hc hb) hE'
    | loopS hb =>
      simp only [execS]
      exact safe_bind (ih.stmts hb hE) fun r hr =>
        safe_loopNext hE hr fun E' hE' => ih.stmt (StmtTy.loopS hb) hE'
    | brk =>
      simp only [execS]
      refine safe_ok ⟨⟨[], hE⟩, ?_, ?_, ?_⟩
      · intro h
        cases h
      · intro w h
        cases h
      · intro h
        cases h
    | cont =>
      simp only [execS]
      refine safe_ok ⟨⟨[], hE⟩, ?_, ?_, ?_⟩
      · intro h
        cases h
      · intro w h
        cases h
      · intro h
        cases h
    | retSome he _ =>
      simp only [execS]
      exact safe_bind (ih.ev he hE) fun v hv => safe_ok (stOk_ret hE hv)
    | retNone hρ =>
      simp only [execS]
      subst hρ
      exact safe_ok (stOk_ret hE ValTy.unit)
    | block h1 =>
      simp only [execS]
      exact safe_inScope hE (ih.stmts h1 hE)
  stmts := by
    intro ρ lp Γ Γ' E ss hss hE
    cases hss with
    | nil =>
      simp only [exec]
      exact safe_ok (stOk_same hE)
    | cons h1 h2 =>
      simp only [exec]
      obtain ⟨Δ1, rfl⟩ := stmtTy_ext h1
      exact safe_bind (ih.stmt h1 hE) fun r hr =>
        safe_seqNext hr fun E' hE' => ih.stmts h2 hE'

theorem allSafe {P : Prog} (hP : ProgTy P) : ∀ n : Nat, AllSafe P n
  | 0 => allSafe_zero P
  | n + 1 => allSafe_succ hP n (allSafe hP n)

end Safety

open Safety

theorem eval_safe {P : Prog} (hP : ProgTy P) (n : Nat) {Γ : TyEnv} {E : Env} {e : Expr}
    {τ : Ty} (he : HasTy P Γ e τ) (hE : EnvTy E Γ) :
    eval P n E e ≠ .stuck ∧ ∀ v : Val, eval P n E e = .ok v → ValTy v τ :=
  (allSafe hP n).ev he hE

theorem evalArgs_safe {P : Prog} (hP : ProgTy P) (n : Nat) {Γ : TyEnv} {E : Env}
    {es : List Expr} {τs : List Ty} (hes : HasTys P Γ es τs) (hE : EnvTy E Γ) :
    evalArgs P n E es ≠ .stuck ∧
      ∀ vs : List Val, evalArgs P n E es = .ok vs → ValsTy vs τs :=
  (allSafe hP n).args hes hE

theorem checkReqs_safe {P : Prog} (hP : ProgTy P) (n : Nat) {Γ : TyEnv} {E : Env}
    {cs : List Expr} (hcs : ∀ c : Expr, c ∈ cs → HasTy P Γ c .bool) (hE : EnvTy E Γ) :
    checkReqs P n E cs ≠ .stuck :=
  ((allSafe hP n).reqs hcs hE).1

theorem callFn_safe {P : Prog} (hP : ProgTy P) (n : Nat) {f : FnId} {fd : Fn}
    {vs : List Val} (hf : P.find? f = some fd) (hvs : ValsTy vs (fd.params.map Prod.snd)) :
    callFn P n f vs ≠ .stuck ∧ ∀ v : Val, callFn P n f vs = .ok v → ValTy v fd.ret :=
  (allSafe hP n).call hf hvs

/-- Every result environment extends the entry one's shape (`Δ ++ Γ`), whatever the signal;
leaving a scope relies on that. -/
theorem execS_safe {P : Prog} (hP : ProgTy P) (n : Nat) {ρ : Ty} {lp : Bool} {Γ Γ' : TyEnv}
    {E : Env} {s : Stmt} (hs : StmtTy P ρ lp Γ s Γ') (hE : EnvTy E Γ) :
    execS P n E s ≠ .stuck ∧
      ∀ (σ : Sig) (E' : Env), execS P n E s = .ok (σ, E') →
        (∃ Δ : TyEnv, EnvTy E' (Δ ++ Γ)) ∧
        (σ = .normal → EnvTy E' Γ') ∧
        (∀ v : Val, σ = .ret v → ValTy v ρ) ∧
        (lp = false → σ ≠ .brk ∧ σ ≠ .cont) :=
  let h := (allSafe hP n).stmt hs hE
  ⟨h.1, fun σ E' he => h.2 (σ, E') he⟩

theorem exec_safe {P : Prog} (hP : ProgTy P) (n : Nat) {ρ : Ty} {lp : Bool} {Γ Γ' : TyEnv}
    {E : Env} {ss : List Stmt} (hss : StmtsTy P ρ lp Γ ss Γ') (hE : EnvTy E Γ) :
    exec P n E ss ≠ .stuck ∧
      ∀ (σ : Sig) (E' : Env), exec P n E ss = .ok (σ, E') →
        (∃ Δ : TyEnv, EnvTy E' (Δ ++ Γ)) ∧
        (σ = .normal → EnvTy E' Γ') ∧
        (∀ v : Val, σ = .ret v → ValTy v ρ) ∧
        (lp = false → σ ≠ .brk ∧ σ ≠ .cont) :=
  let h := (allSafe hP n).stmts hss hE
  ⟨h.1, fun σ E' he => h.2 (σ, E') he⟩

/-- Headline: a well-typed program exits, panics with one of the four kinds, or runs out of
fuel. -/
theorem run_safe {P : Prog} (hP : ProgTy P) (n : Nat) : run n P ≠ .stuck := by
  obtain ⟨m, hm, hps, hret⟩ := hP.main_ok
  have hvs : ValsTy [] (m.params.map Prod.snd) := by
    rw [hps]
    exact ValsTy.nil
  have h := callFn_safe hP n hm hvs
  unfold run
  cases hc : callFn P n P.main [] with
  | ok v =>
    have hv := h.2 v hc
    rcases hret with hr | hr
    · rw [hr] at hv
      cases hv
      simp
    · rw [hr] at hv
      cases hv
      simp
  | trap k => simp
  | stuck => exact absurd hc h.1
  | timeout => simp

end StaveCore
