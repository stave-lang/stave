import StaveCore.ValTyping

/-!
# Type safety: result predicates and lemmas about values and environments

`Safe r p`: `r` is not `stuck` and every `ok` result satisfies `p`. `OkP r p` keeps only the
second half; the divergence facts need no typing, so they cannot rule out `stuck`.
-/

namespace StaveCore.Safety

def Safe {α : Type} (r : Res α) (p : α → Prop) : Prop :=
  r ≠ .stuck ∧ ∀ a : α, r = .ok a → p a

def OkP {α : Type} (r : Res α) (p : α → Prop) : Prop :=
  ∀ a : α, r = .ok a → p a

theorem safe_ok {α : Type} {p : α → Prop} {a : α} (h : p a) : Safe (.ok a) p := by
  refine ⟨?_, ?_⟩
  · intro h'
    cases h'
  · intro b hb
    cases hb
    exact h

theorem safe_trap {α : Type} {p : α → Prop} (k : Trap) : Safe (.trap k : Res α) p := by
  refine ⟨?_, ?_⟩
  · intro h'
    cases h'
  · intro b hb
    cases hb

theorem safe_timeout {α : Type} {p : α → Prop} : Safe (.timeout : Res α) p := by
  refine ⟨?_, ?_⟩
  · intro h'
    cases h'
  · intro b hb
    cases hb

theorem safe_bindEq {α β : Type} {r : Res α} {f : α → Res β} {p : α → Prop} {q : β → Prop}
    (hr : Safe r p) (hf : ∀ a : α, r = .ok a → p a → Safe (f a) q) : Safe (r.bind f) q := by
  cases r with
  | ok a => exact hf a rfl (hr.2 a rfl)
  | trap k => exact safe_trap k
  | stuck => exact absurd rfl hr.1
  | timeout => exact safe_timeout

theorem safe_bind {α β : Type} {r : Res α} {f : α → Res β} {p : α → Prop} {q : β → Prop}
    (hr : Safe r p) (hf : ∀ a : α, p a → Safe (f a) q) : Safe (r.bind f) q :=
  safe_bindEq hr fun a _ h => hf a h

theorem safe_mono {α : Type} {r : Res α} {p q : α → Prop} (h : Safe r p)
    (hpq : ∀ a : α, p a → q a) : Safe r q :=
  ⟨h.1, fun a ha => hpq a (h.2 a ha)⟩

theorem okP_ok {α : Type} {p : α → Prop} {a : α} (h : p a) : OkP (.ok a) p := by
  intro b hb
  cases hb
  exact h

theorem okP_trap {α : Type} {p : α → Prop} {k : Trap} : OkP (.trap k : Res α) p := by
  intro b hb
  cases hb

theorem okP_stuck {α : Type} {p : α → Prop} : OkP (.stuck : Res α) p := by
  intro b hb
  cases hb

theorem okP_timeout {α : Type} {p : α → Prop} : OkP (.timeout : Res α) p := by
  intro b hb
  cases hb

theorem okP_bind {α β : Type} {r : Res α} {f : α → Res β} {p : α → Prop} {q : β → Prop}
    (hr : OkP r p) (hf : ∀ a : α, p a → OkP (f a) q) : OkP (r.bind f) q := by
  cases r with
  | ok a => exact hf a (hr a rfl)
  | trap k => exact okP_trap
  | stuck => exact okP_stuck
  | timeout => exact okP_timeout

theorem okP_bind_any {α β : Type} {r : Res α} {f : α → Res β} {q : β → Prop}
    (hf : ∀ a : α, OkP (f a) q) : OkP (r.bind f) q :=
  okP_bind (p := fun _ => True) (fun _ _ => trivial) (fun a _ => hf a)

theorem okP_mono {α : Type} {r : Res α} {p q : α → Prop} (h : OkP r p)
    (hpq : ∀ a : α, p a → q a) : OkP r q :=
  fun a ha => hpq a (h a ha)

theorem okP_branch {α : Type} {v : Val} {t f : Res α} {q : α → Prop} (ht : OkP t q)
    (hf : OkP f q) : OkP (branch v t f) q := by
  cases v with
  | bool b =>
    cases b
    · exact hf
    · exact ht
  | int _ _ => exact okP_stuck
  | unit => exact okP_stuck
  | arr _ => exact okP_stuck

/-- `inScope` keeps the signal. -/
theorem okP_inScope {E : Env} {r : Res (Sig × Env)} (q : Sig → Prop)
    (h : OkP r (fun p => q p.1)) : OkP (inScope E r) (fun p => q p.1) := by
  unfold inScope
  exact okP_bind h fun a ha => okP_ok ha

theorem okP_seqNext {σ : Sig} {E1 : Env} {k : Env → Res (Sig × Env)} (q : Sig → Prop)
    (hr : σ ≠ .normal → q σ) (hk : σ = .normal → ∀ E' : Env, OkP (k E') (fun p => q p.1)) :
    OkP (seqNext (σ, E1) k) (fun p => q p.1) := by
  cases σ with
  | normal => exact hk rfl E1
  | brk => exact okP_ok (hr (by intro h; cases h))
  | cont => exact okP_ok (hr (by intro h; cases h))
  | ret v => exact okP_ok (hr (by intro h; cases h))

/-! Lists. -/

theorem nth?_mem {α : Type} : ∀ {l : List α} {k : Nat} {a : α}, nth? l k = some a → a ∈ l
  | [], _, _, h => by simp [nth?] at h
  | x :: xs, 0, a, h => by
    simp only [nth?, Option.some.injEq] at h
    subst h
    exact List.mem_cons.2 (Or.inl rfl)
  | x :: xs, k + 1, a, h => by
    simp only [nth?] at h
    exact List.mem_cons.2 (Or.inr (nth?_mem h))

theorem length_setNth {α : Type} : ∀ (l : List α) (k : Nat) (b : α),
    (setNth l k b).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, b => by simp [setNth, length_setNth xs k b]

theorem mem_setNth {α : Type} : ∀ {l : List α} {k : Nat} {b a : α},
    a ∈ setNth l k b → a ∈ l ∨ a = b
  | [], _, _, _, h => by simp [setNth] at h
  | _ :: xs, 0, b, a, h => by
    simp only [setNth, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl (List.mem_cons.2 (Or.inr h))
  | x :: xs, k + 1, b, a, h => by
    simp only [setNth, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inl (List.mem_cons.2 (Or.inl h))
    · rcases mem_setNth h with h' | h'
      · exact Or.inl (List.mem_cons.2 (Or.inr h'))
      · exact Or.inr h'

theorem findFn_mem : ∀ {fs : List Fn} {f : FnId} {fd : Fn}, findFn fs f = some fd → fd ∈ fs
  | [], _, _, h => by simp [findFn] at h
  | g :: fs, f, fd, h => by
    simp only [findFn] at h
    split at h
    · cases h
      exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons.2 (Or.inr (findFn_mem h))

/-! Values. -/

theorem asInt_self (t : IntTy) (v : BitVec (bits t)) : Val.asInt t (.int t v) = some v := by
  simp [Val.asInt]

theorem valsTy_replicate : ∀ {k : Nat} {vs : List Val} {τ : Ty},
    ValsTy vs (List.replicate k τ) → vs.length = k ∧ ∀ v : Val, v ∈ vs → ValTy v τ
  | 0, _, _, h => by
    simp only [List.replicate] at h
    cases h
    exact ⟨rfl, fun v hv => by cases hv⟩
  | k + 1, _, _, h => by
    simp only [List.replicate] at h
    cases h with
    | cons hv hvs =>
      obtain ⟨hl, ha⟩ := valsTy_replicate hvs
      refine ⟨by simp [hl], fun w hw => ?_⟩
      rcases List.mem_cons.1 hw with h | h
      · rw [h]
        exact hv
      · exact ha w h

theorem valTy_arr_of_valsTy {k : Nat} {vs : List Val} {τ : Ty}
    (h : ValsTy vs (List.replicate k τ)) : ValTy (.arr vs) (.arr τ k) :=
  ValTy.arr (valsTy_replicate h).1 (valsTy_replicate h).2

theorem valTy_replicate {v : Val} {τ : Ty} (k : Nat) (h : ValTy v τ) :
    ValTy (.arr (List.replicate k v)) (.arr τ k) := by
  refine ValTy.arr (by simp) (fun w hw => ?_)
  rw [List.eq_of_mem_replicate hw]
  exact h

theorem valTy_setNth {vs : List Val} {τ : Ty} {n k : Nat} {w : Val} (hlen : vs.length = n)
    (hall : ∀ v : Val, v ∈ vs → ValTy v τ) (hw : ValTy w τ) :
    ValTy (.arr (setNth vs k w)) (.arr τ n) := by
  refine ValTy.arr (by rw [length_setNth]; exact hlen) (fun u hu => ?_)
  rcases mem_setNth hu with h | h
  · exact hall u h
  · rw [h]
    exact hw

theorem safe_intRes (t : IntTy) (r : Except Trap (BitVec (bits t))) :
    Safe (intRes t r) (fun v => ValTy v (.int t)) := by
  cases r with
  | error k => exact safe_trap k
  | ok b => exact safe_ok (ValTy.int t b)

theorem safe_evalBin (op : BinOp) {t : IntTy} {v1 v2 : Val} (h1 : ValTy v1 (.int t))
    (h2 : ValTy v2 (.int t)) : Safe (evalBin op v1 v2) (fun v => ValTy v (.int t)) := by
  cases h1 with
  | int _ a =>
    cases h2 with
    | int _ b =>
      simp only [evalBin, asInt_self]
      exact safe_intRes t _

theorem safe_evalCmpInt (op : CmpOp) {t : IntTy} {v1 v2 : Val} (h1 : ValTy v1 (.int t))
    (h2 : ValTy v2 (.int t)) : Safe (evalCmp op v1 v2) (fun v => ValTy v .bool) := by
  cases h1 with
  | int _ a =>
    cases h2 with
    | int _ b =>
      simp only [evalCmp, asInt_self]
      exact safe_ok (ValTy.bool _)

theorem safe_evalCmpBool {op : CmpOp} {v1 v2 : Val} (hop : op.isEq = true)
    (h1 : ValTy v1 .bool) (h2 : ValTy v2 .bool) :
    Safe (evalCmp op v1 v2) (fun v => ValTy v .bool) := by
  cases h1 with
  | bool a =>
    cases h2 with
    | bool b =>
      cases op
      · simp only [evalCmp, boolCmp]
        exact safe_ok (ValTy.bool _)
      · simp only [evalCmp, boolCmp]
        exact safe_ok (ValTy.bool _)
      all_goals exact absurd hop (by decide)

theorem safe_indexVal {va vi : Val} {τ : Ty} {n : Nat} (ha : ValTy va (.arr τ n))
    (hi : ValTy vi (.int .usize)) : Safe (indexVal va vi) (fun v => ValTy v τ) := by
  cases ha with
  | @arr vs _ _ hlen hall =>
    cases hi with
    | int _ b =>
      simp only [indexVal, Val.asIdx, asInt_self]
      cases hk : nth? vs b.toNat with
      | none => exact safe_trap _
      | some v => exact safe_ok (hall v (nth?_mem hk))

theorem safe_lenVal {va : Val} {τ : Ty} {n : Nat} (ha : ValTy va (.arr τ n)) :
    Safe (lenVal va) (fun v => ValTy v (.int .usize)) := by
  cases ha with
  | arr _ _ =>
    simp only [lenVal]
    exact safe_ok (ValTy.int _ _)

/-! Environments. -/

theorem envTy_length {E : Env} {Γ : TyEnv} (h : EnvTy E Γ) : E.length = Γ.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem envTy_get {E : Env} {Γ : TyEnv} {x : VarId} {τ : Ty} {m : Bool} (h : EnvTy E Γ)
    (hx : lookupTy Γ x = some (τ, m)) : ∃ v : Val, envGet E x = some v ∧ ValTy v τ := by
  revert hx
  induction h with
  | nil =>
    intro hx
    simp [lookupTy] at hx
  | @cons y v τ' m' E Γ hv _ ih =>
    intro hx
    by_cases hxy : x = y
    · subst hxy
      simp [lookupTy] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨v, by simp [envGet], hv⟩
    · simp only [lookupTy, ite_eq_right hxy] at hx
      simp only [envGet, ite_eq_right hxy]
      exact ih hx

theorem envTy_set {E : Env} {Γ : TyEnv} {x : VarId} {τ : Ty} {m : Bool} {w : Val}
    (h : EnvTy E Γ) (hx : lookupTy Γ x = some (τ, m)) (hw : ValTy w τ) :
    EnvTy (envSet E x w) Γ := by
  revert hx
  induction h with
  | nil =>
    intro hx
    simp [lookupTy] at hx
  | @cons y v τ' m' E Γ hv hE ih =>
    intro hx
    by_cases hxy : x = y
    · subst hxy
      simp [lookupTy] at hx
      obtain ⟨rfl, rfl⟩ := hx
      simp only [envSet]
      exact EnvTy.cons hw hE
    · simp only [lookupTy, ite_eq_right hxy] at hx
      simp only [envSet, ite_eq_right hxy]
      exact EnvTy.cons hv (ih hx)

theorem envTy_dropApp : ∀ (Δ : TyEnv) {E' : Env} {Γ : TyEnv},
    EnvTy E' (Δ ++ Γ) → EnvTy (E'.drop Δ.length) Γ
  | [], _, _, h => by simpa using h
  | ⟨y, τ, m⟩ :: Δ, _, _, h => by
    rw [List.cons_append] at h
    cases h with
    | cons _ h' => simpa using envTy_dropApp Δ h'

/-- Leaving a scope: the outer bindings are the last `|Γ|` entries. -/
theorem envTy_restore {E E' : Env} {Γ Δ : TyEnv} (hE : EnvTy E Γ) (h : EnvTy E' (Δ ++ Γ)) :
    EnvTy (restore E E') Γ := by
  have h1 := envTy_length hE
  have h2 := envTy_length h
  have h3 : E'.length - E.length = Δ.length := by
    simp at h2
    omega
  unfold restore
  rw [h3]
  exact envTy_dropApp Δ h

theorem bindParams_ok : ∀ {ps : List (VarId × Ty)} {vs : List Val},
    ValsTy vs (ps.map Prod.snd) → ∃ E : Env, bindParams ps vs = some E ∧ EnvTy E (paramEnv ps)
  | [], [], _ => ⟨[], rfl, EnvTy.nil⟩
  | [], _ :: _, h => by
    simp only [List.map_nil] at h
    cases h
  | _ :: _, [], h => by
    simp only [List.map_cons] at h
    cases h
  | (x, τ) :: ps, v :: vs, h => by
    simp only [List.map_cons] at h
    cases h with
    | cons hv hvs =>
      obtain ⟨E, hE, hET⟩ := bindParams_ok hvs
      refine ⟨(x, v) :: E, by simp [bindParams, hE], ?_⟩
      show EnvTy ((x, v) :: E) ((x, τ, false) :: paramEnv ps)
      exact EnvTy.cons hv hET

/-! Typing derivations. -/

theorem stmtTy_ext {P : Prog} {ρ : Ty} {lp : Bool} {Γ Γ' : TyEnv} {s : Stmt}
    (h : StmtTy P ρ lp Γ s Γ') : ∃ Δ : TyEnv, Γ' = Δ ++ Γ := by
  cases h <;> first | exact ⟨[], rfl⟩ | exact ⟨[_], rfl⟩

theorem placeTy_idx {P : Prog} {Γ : TyEnv} {τ0 τ : Ty} {idx : List Expr}
    (h : PlaceTy P Γ τ0 idx τ) : HasTys P Γ idx (List.replicate idx.length (.int .usize)) := by
  induction h with
  | nil => exact HasTys.nil
  | cons hi _ ih =>
    simp only [List.length_cons, List.replicate]
    exact HasTys.cons hi ih

theorem placeTy_snoc {P : Prog} {Γ : TyEnv} {τ0 σ : Ty} {idx : List Expr} {i : Expr}
    (hp : PlaceTy P Γ τ0 idx σ) :
    ∀ {τ : Ty} {n : Nat}, σ = .arr τ n → HasTy P Γ i (.int .usize) →
      PlaceTy P Γ τ0 (idx ++ [i]) τ := by
  induction hp with
  | nil =>
    intro τ n h hi
    subst h
    exact PlaceTy.cons hi PlaceTy.nil
  | cons hj _ ih =>
    intro τ n h hi
    exact PlaceTy.cons hj (ih h hi)

/-- A well-typed index chain is a well-typed base indexed along a well-typed place. -/
theorem chain_ty {P : Prog} {Γ : TyEnv} :
    ∀ {e : Expr} {τ : Ty}, HasTy P Γ e τ →
      ∃ τ0 : Ty, HasTy P Γ (idxChain e).1 τ0 ∧ PlaceTy P Γ τ0 (idxChain e).2 τ
  | .index _ _, _, h => by
    cases h with
    | index ha hi =>
      obtain ⟨τ0, h0, hp⟩ := chain_ty ha
      exact ⟨τ0, h0, placeTy_snoc hp rfl hi⟩
  | .lit _ _, τ, h | .blit _, τ, h | .var _, τ, h | .un _ _, τ, h | .bin _ _ _, τ, h
  | .cmp _ _ _, τ, h | .land _ _, τ, h | .lor _ _, τ, h | .cast _ _ _, τ, h
  | .ifte _ _ _, τ, h | .call _ _, τ, h | .arrLit _, τ, h | .arrRep _ _, τ, h
  | .len _, τ, h => ⟨τ, h, PlaceTy.nil⟩

/-- The indices of a well-typed place evaluate to `usize` values, one per index. -/
theorem evalPath_safe {P : Prog} {Γ : TyEnv} {ev : Expr → Res Val}
    (hev : ∀ {i : Expr}, HasTy P Γ i (.int .usize) → Safe (ev i) (fun k => ValTy k (.int .usize)))
    {τ0 τ : Ty} {idx : List Expr} (hp : PlaceTy P Γ τ0 idx τ) :
    ∀ {v : Val}, ValTy v τ0 →
      Safe (evalPath ev v idx) (fun ks => ValsTy ks (List.replicate idx.length (.int .usize))) := by
  induction hp with
  | nil =>
    intro v _
    simp only [evalPath, List.length_nil, List.replicate]
    exact safe_ok ValsTy.nil
  | cons hi _ ih =>
    intro v hv
    simp only [evalPath, List.length_cons, List.replicate]
    exact safe_bind (hev hi) fun k hk => safe_bind (safe_indexVal hv hk) fun w hw =>
      safe_bind (ih hw) fun ks hks => safe_ok (ValsTy.cons hk hks)

/-- A read through a well-typed place yields a value of the element type. -/
theorem readAt_safe {P : Prog} {Γ : TyEnv} {τ0 τ : Ty} {idx : List Expr}
    (hp : PlaceTy P Γ τ0 idx τ) :
    ∀ {v : Val} {ks : List Val}, ValTy v τ0 →
      ValsTy ks (List.replicate idx.length (.int .usize)) →
      Safe (readAt v ks) (fun w => ValTy w τ) := by
  induction hp with
  | nil =>
    intro v ks hv hks
    simp only [List.length_nil, List.replicate] at hks
    cases hks
    simp only [readAt]
    exact safe_ok hv
  | cons _ _ ih =>
    intro v ks hv hks
    simp only [List.length_cons, List.replicate] at hks
    cases hks with
    | cons hk hks' =>
      simp only [readAt]
      exact safe_bind (safe_indexVal hv hk) fun w hw => ih hw hks'

/-- A write through a well-typed place keeps the root's type. -/
theorem writeAt_safe {P : Prog} {Γ : TyEnv} {τ0 τ : Ty} {idx : List Expr}
    (hp : PlaceTy P Γ τ0 idx τ) :
    ∀ {old w : Val} {ks : List Val}, ValTy old τ0 →
      ValsTy ks (List.replicate idx.length (.int .usize)) → ValTy w τ →
      Safe (writeAt old ks w) (fun nw => ValTy nw τ0) := by
  induction hp with
  | nil =>
    intro old w ks _ hks hw
    simp only [List.length_nil, List.replicate] at hks
    cases hks
    simp only [writeAt]
    exact safe_ok hw
  | cons _ _ ih =>
    intro old w ks hold hks hw
    simp only [List.length_cons, List.replicate] at hks
    cases hks with
    | cons hk hks' =>
      cases hk with
      | int _ b =>
        cases hold with
        | @arr vs _ _ hlen hall =>
          simp only [writeAt, Val.asIdx, asInt_self]
          cases hn : nth? vs b.toNat with
          | none => exact safe_trap _
          | some old' =>
            exact safe_bind (ih (hall old' (nth?_mem hn)) hks' hw) fun nw hnw =>
              safe_ok (valTy_setNth hlen hall hnw)

end StaveCore.Safety
