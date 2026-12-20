import StaveCore.ValTyping
import StaveCore.IntOps

/-!
# Stave Core: checked arithmetic is exact or traps

Over literals, variables, checked `+ - *`, `/`, `%`, unary `-` and `as`, a successful
evaluation yields exactly the value the expression has over unbounded integers (truncating
division). Comparisons of such expressions agree with integer comparison.

This does not say evaluation succeeds: it may trap or run out of fuel.
-/

namespace StaveCore

def valZ : Option Val → Option Int
  | some (.int t v) => some (toZ t v)
  | _ => none

/-- Meaning over unbounded integers; `none` outside the fragment. -/
def zden (E : Env) : Expr → Option Int
  | .lit _ z => some z
  | .var x => valZ (envGet E x)
  | .un .neg e => (zden E e).map fun z => -z
  | .bin (.arith o .chk) e1 e2 =>
    (zden E e1).bind fun x => (zden E e2).bind fun y => some (arithZ o x y)
  | .bin .div e1 e2 => (zden E e1).bind fun x => (zden E e2).bind fun y => some (tdivZ x y)
  | .bin .rem e1 e2 => (zden E e1).bind fun x => (zden E e2).bind fun y => some (tmodZ x y)
  | .cast .exact e _ => zden E e
  | _ => none

private theorem bind_eq_ok {α β : Type} {r : Res α} {f : α → Res β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | trap _ => exact nomatch h
  | stuck => exact nomatch h
  | timeout => exact nomatch h

private theorem asInt_self (t : IntTy) (w : BitVec (bits t)) : Val.asInt t (.int t w) = some w := by
  simp [Val.asInt]

private theorem intRes_ok {t : IntTy} {x : Except Trap (BitVec (bits t))} {v : Val}
    (h : intRes t x = .ok v) : ∃ r, x = .ok r ∧ v = .int t r := by
  cases x with
  | ok r =>
    cases h
    exact ⟨r, rfl, rfl⟩
  | error _ => exact nomatch h

private theorem envTy_get {E : Env} {Γ : TyEnv} {x : VarId} {τ : Ty} {m : Bool}
    (hE : EnvTy E Γ) (hl : lookupTy Γ x = some (τ, m)) :
    ∃ v, envGet E x = some v ∧ ValTy v τ := by
  revert hl
  induction hE with
  | nil => intro hl; simp [lookupTy] at hl
  | cons hv hE' ih =>
    clear hE'
    rename_i y u τ' m' _ _
    intro hl
    simp only [lookupTy] at hl
    simp only [envGet]
    by_cases hxy : x = y
    · rw [ite_eq_left hxy] at hl ⊢
      cases hl
      exact ⟨u, rfl, hv⟩
    · rw [ite_eq_right hxy] at hl ⊢
      exact ih hl

/-- The core induction: in the fragment, a value is an integer of the static type whose
reading is the unbounded meaning. -/
private theorem exact_val {P : Prog} {Γ : TyEnv} {E : Env} (hE : EnvTy E Γ) :
    ∀ (n : Nat) {e : Expr} {τ : Ty} {z : Int} {v : Val}, HasTy P Γ e τ → zden E e = some z →
      eval P n E e = .ok v → ∃ t w, τ = .int t ∧ v = .int t w ∧ toZ t w = z := by
  intro n
  induction n with
  | zero =>
    intro e τ z v _ _ hv
    simp [eval] at hv
  | succ n ih =>
    intro e τ z v he hz hv
    cases e with
    | lit t z' =>
      cases he with
      | lit hr =>
        simp only [zden, Option.some.injEq] at hz
        subst hz
        simp only [eval, Res.ok.injEq] at hv
        subst hv
        exact ⟨t, _, rfl, rfl, toZ_ofZ t _ hr⟩
    | blit _ => simp [zden] at hz
    | var x =>
      cases he with
      | var hl =>
        obtain ⟨u, hu, hut⟩ := envTy_get hE hl
        simp only [zden, hu] at hz
        simp only [eval, varVal, hu, Res.ok.injEq] at hv
        subst hv
        cases hut with
        | int t w =>
          simp only [valZ, Option.some.injEq] at hz
          exact ⟨t, w, rfl, rfl, hz⟩
        | bool _ => simp [valZ] at hz
        | unit => simp [valZ] at hz
        | arr _ _ => simp [valZ] at hz
    | un op e' =>
      cases op with
      | neg =>
        cases he with
        | neg he' hs =>
          clear hs
          rename_i t
          cases hz' : zden E e' with
          | none => simp [zden, hz'] at hz
          | some z' =>
            simp only [zden, hz', Option.map_some, Option.some.injEq] at hz
            subst hz
            simp only [eval] at hv
            obtain ⟨v', hv', hu⟩ := bind_eq_ok hv
            obtain ⟨t', w, ht, rfl, hw⟩ := ih he' hz' hv'
            cases ht
            simp only [evalUn] at hu
            obtain ⟨r, hr, rfl⟩ := intRes_ok hu
            exact ⟨t, r, rfl, rfl, by rw [neg_ok t w r hr, hw]⟩
      | bnot => simp [zden] at hz
      | lnot => simp [zden] at hz
    | bin op e1 e2 =>
      cases he with
      | bin he1 he2 =>
        rename_i t
        have step : ∀ x y, zden E e1 = some x → zden E e2 = some y →
            ∃ w1 w2 r, toZ t w1 = x ∧ toZ t w2 = y ∧ binOp op t w1 w2 = .ok r ∧
              v = .int t r := by
          intro x y hx hy
          simp only [eval] at hv
          obtain ⟨v1, hv1, hv'⟩ := bind_eq_ok hv
          obtain ⟨v2, hv2, hv''⟩ := bind_eq_ok hv'
          obtain ⟨t1, w1, ht1, rfl, hw1⟩ := ih he1 hx hv1
          obtain ⟨t2, w2, ht2, rfl, hw2⟩ := ih he2 hy hv2
          cases ht1
          cases ht2
          simp only [evalBin, asInt_self] at hv''
          obtain ⟨r, hr, rfl⟩ := intRes_ok hv''
          exact ⟨w1, w2, r, hw1, hw2, hr, rfl⟩
        cases hx : zden E e1 with
        | none =>
          cases op with
          | arith o m => cases m <;> simp [zden, hx] at hz
          | _ => simp [zden, hx] at hz
        | some x =>
          cases hy : zden E e2 with
          | none =>
            cases op with
            | arith o m => cases m <;> simp [zden, hx, hy] at hz
            | _ => simp [zden, hx, hy] at hz
          | some y =>
            obtain ⟨w1, w2, r, hw1, hw2, hr, rfl⟩ := step x y hx hy
            cases op with
            | arith o m =>
              cases m with
              | chk =>
                simp only [zden, hx, hy, Option.bind_some, Option.some.injEq] at hz
                subst hz
                exact ⟨t, r, rfl, rfl, by rw [(chk_ok o t w1 w2 r hr).1, hw1, hw2]⟩
              | wrap => simp [zden] at hz
              | sat => simp [zden] at hz
            | div =>
              simp only [zden, hx, hy, Option.bind_some, Option.some.injEq] at hz
              subst hz
              exact ⟨t, r, rfl, rfl, by rw [div_ok t w1 w2 r hr, hw1, hw2]⟩
            | rem =>
              simp only [zden, hx, hy, Option.bind_some, Option.some.injEq] at hz
              subst hz
              exact ⟨t, r, rfl, rfl, by rw [rem_ok t w1 w2 r hr, hw1, hw2]⟩
            | _ => simp [zden] at hz
    | cmp _ _ _ => simp [zden] at hz
    | land _ _ => simp [zden] at hz
    | lor _ _ => simp [zden] at hz
    | cast k e' t' =>
      cases k with
      | exact =>
        simp only [zden] at hz
        simp only [eval] at hv
        obtain ⟨v', hv', hc⟩ := bind_eq_ok hv
        cases he with
        | castInt he' hok =>
          rename_i s
          obtain ⟨s', w, hs, rfl, hw⟩ := ih he' hz hv'
          cases hs
          simp only [evalCast, Res.ok.injEq] at hc
          subst hc
          exact ⟨t', _, rfl, rfl, by rw [cast_exact_lossless s t' w hok, hw]⟩
        | castBool he' _ =>
          obtain ⟨_, _, hs, _, _⟩ := ih he' hz hv'
          cases hs
      | wrap => simp [zden] at hz
      | sat => simp [zden] at hz
    | ifte _ _ _ => simp [zden] at hz
    | call _ _ => simp [zden] at hz
    | arrLit _ => simp [zden] at hz
    | arrRep _ _ => simp [zden] at hz
    | index _ _ => simp [zden] at hz
    | len _ => simp [zden] at hz

theorem exact_int {P : Prog} (n : Nat) {Γ : TyEnv} {E : Env} {e : Expr} {t : IntTy} {z : Int}
    {v : BitVec (bits t)} (he : HasTy P Γ e (.int t)) (hE : EnvTy E Γ)
    (hz : zden E e = some z) (hv : eval P n E e = .ok (.int t v)) :
    toZ t v = z := by
  obtain ⟨t', w, ht, hvw, hw⟩ := exact_val hE n he hz hv
  cases ht
  cases hvw
  exact hw

theorem exact_cmp {P : Prog} (n : Nat) {Γ : TyEnv} {E : Env} {op : CmpOp} {e1 e2 : Expr}
    {t : IntTy} {x y : Int} {b : Bool} (h1 : HasTy P Γ e1 (.int t)) (h2 : HasTy P Γ e2 (.int t))
    (hE : EnvTy E Γ) (hx : zden E e1 = some x) (hy : zden E e2 = some y)
    (hv : eval P n E (.cmp op e1 e2) = .ok (.bool b)) :
    b = cmpZ op x y := by
  cases n with
  | zero => simp [eval] at hv
  | succ n =>
    simp only [eval] at hv
    obtain ⟨v1, hv1, hv'⟩ := bind_eq_ok hv
    obtain ⟨v2, hv2, hv''⟩ := bind_eq_ok hv'
    obtain ⟨t1, w1, ht1, rfl, hw1⟩ := exact_val hE n h1 hx hv1
    obtain ⟨t2, w2, ht2, rfl, hw2⟩ := exact_val hE n h2 hy hv2
    cases ht1
    cases ht2
    simp only [evalCmp, asInt_self, cmpOp, Res.ok.injEq, Val.bool.injEq] at hv''
    rw [← hv'', hw1, hw2]

end StaveCore
