import StaveCore.Typing

/-!
# Stave Core: checking `ProgTy` of closed programs

`ProgTy` quantifies over list membership, which `constructor` cannot unfold. `AllFns` and
`AllBool` state the same thing as inductive predicates, one constructor per list cell, so a
derivation for a concrete program is built constructor by constructor.

`HasTy.call` states its result type as `fd.ret`, a projection of a variable that unification
cannot solve for; `HasTy.call'` takes the result type as an equation instead.
-/

namespace StaveCore

inductive AllFns (P : Prog) : List Fn → Prop where
  | nil : AllFns P []
  | cons {fd : Fn} {fs : List Fn} : FnTy P fd → AllFns P fs → AllFns P (fd :: fs)

theorem AllFns.mem {P : Prog} {fs : List Fn} (h : AllFns P fs) :
    ∀ fd : Fn, fd ∈ fs → FnTy P fd := by
  induction h with
  | nil => intro _ hm; cases hm
  | cons h1 _ ih =>
    intro fd hm
    cases hm with
    | head => exact h1
    | tail _ hm => exact ih fd hm

inductive AllBool (P : Prog) (Γ : TyEnv) : List Expr → Prop where
  | nil : AllBool P Γ []
  | cons {c : Expr} {cs : List Expr} :
      HasTy P Γ c .bool → AllBool P Γ cs → AllBool P Γ (c :: cs)

theorem AllBool.mem {P : Prog} {Γ : TyEnv} {cs : List Expr} (h : AllBool P Γ cs) :
    ∀ c : Expr, c ∈ cs → HasTy P Γ c .bool := by
  induction h with
  | nil => intro _ hm; cases hm
  | cons h1 _ ih =>
    intro c hm
    cases hm with
    | head => exact h1
    | tail _ hm => exact ih c hm

theorem HasTy.call' {P : Prog} {Γ : TyEnv} {f : FnId} {es : List Expr} {fd : Fn} {τ : Ty}
    (hf : P.find? f = some fd) (hr : fd.ret = τ) (hes : HasTys P Γ es (fd.params.map Prod.snd)) :
    HasTy P Γ (.call f es) τ := by
  subst hr
  exact HasTy.call hf hes

/-- Builds a typing derivation for a closed program. The constructors that share a conclusion
shape (`castInt`/`castBool`, `cmpInt`/`cmpBool`) are tried with backtracking; everything else
has one constructor per syntactic form. -/
syntax "prog_ty" : tactic

macro_rules
  | `(tactic| prog_ty) => `(tactic| first
      | rfl
      | decide
      | exact List.cons_ne_nil _ _
      | exact ⟨_, rfl, rfl, by decide⟩
      | (apply AllFns.mem <;> prog_ty)
      | (apply AllBool.mem <;> prog_ty)
      | (apply HasTy.call' <;> prog_ty)
      | (apply HasTy.castInt <;> prog_ty)
      | (apply HasTy.castBool <;> prog_ty)
      | (apply HasTy.cmpInt <;> prog_ty)
      | (apply HasTy.cmpBool <;> prog_ty)
      | (constructor <;> prog_ty))

end StaveCore
