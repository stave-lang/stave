import WasmLeaf.Simp

set_option autoImplicit false

namespace WasmLeaf

def subst (σ : Nat → Tm) (τ : Nat → Nat) : Tm → Tm
  | .atom n => σ n
  | .const v => .const v
  | .bin t op a b => mkBin t op (subst σ τ a) (subst σ τ b)
  | .rel t op a b => mkRel t op (subst σ τ a) (subst σ τ b)
  | .un t op a => mkUn t op (subst σ τ a)
  | .low a => mkLow (subst σ τ a)
  | .sext n a => mkSext n (subst σ τ a)
  | .load op v a => .load op (τ v) (subst σ τ a)
  | .ite c a b => mkIte (subst σ τ c) (subst σ τ a) (subst σ τ b)

def Env.sub (θ : Env) (σ : Nat → Tm) (τ : Nat → Nat) : Env := ⟨fun n => eval θ (σ n), fun v => θ.mem (τ v)⟩

theorem subst_eval (θ : Env) (σ : Nat → Tm) (τ : Nat → Nat) : ∀ t : Tm, eval θ (subst σ τ t) = eval (θ.sub σ τ) t := by
  intro t
  induction t with
  | atom n => rfl
  | const c => rfl
  | bin t op a b ha hb => simp only [subst, mkBin_eval, eval, ha, hb]
  | rel t op a b ha hb => simp only [subst, mkRel_eval, eval, ha, hb]
  | un t op a ha => simp only [subst, mkUn_eval, eval, ha]
  | low a ha => simp only [subst, mkLow_eval, eval, ha]
  | sext n a ha => simp only [subst, mkSext_eval, eval, ha]
  | load op v a ha => simp only [subst, eval, ha]; rfl
  | ite c a b hc ha hb => simp only [subst, mkIte_eval, eval, hc, ha, hb]

def renorm (t : Tm) : Tm := subst .atom id t

theorem renorm_eval (θ : Env) (t : Tm) : eval θ (renorm t) = eval θ t := subst_eval θ .atom id t

def eqT (a b : Tm) : Bool := a == b || renorm a == renorm b

theorem eqT_eval {a b : Tm} (h : eqT a b = true) (θ : Env) : eval θ a = eval θ b := by
  unfold eqT at h
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  rcases h with rfl | h
  · rfl
  · rw [← renorm_eval θ a, h, renorm_eval]

def adr (a : Tm) : Tm := renorm (mkLow a)

theorem adr_eval (θ : Env) (a : Tm) : eval θ (adr a) = up (lo (eval θ a)) := by rw [adr, renorm_eval, mkLow_eval]

end WasmLeaf
