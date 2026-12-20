import StaveCore.Typing
import StaveCore.Semantics

/-!
# Stave Core: run-time typing

The invariants the safety theorems carry: a value fits its static type (arrays have the
declared length), and an environment matches its static environment binding by binding.
-/

namespace StaveCore

inductive ValTy : Val → Ty → Prop where
  | int (t : IntTy) (v : BitVec (bits t)) : ValTy (.int t v) (.int t)
  | bool (b : Bool) : ValTy (.bool b) .bool
  | unit : ValTy .unit .unit
  | arr {vs : List Val} {τ : Ty} {n : Nat} :
      List.length vs = n → (∀ v : Val, v ∈ vs → ValTy v τ) → ValTy (.arr vs) (.arr τ n)

inductive ValsTy : List Val → List Ty → Prop where
  | nil : ValsTy [] []
  | cons {v : Val} {vs : List Val} {τ : Ty} {τs : List Ty} :
      ValTy v τ → ValsTy vs τs → ValsTy (v :: vs) (τ :: τs)

/-- Same names in the same order, each value of its static type. -/
inductive EnvTy : Env → TyEnv → Prop where
  | nil : EnvTy [] []
  | cons {x : VarId} {v : Val} {τ : Ty} {m : Bool} {E : Env} {Γ : TyEnv} :
      ValTy v τ → EnvTy E Γ → EnvTy ((x, v) :: E) ((x, τ, m) :: Γ)

end StaveCore
