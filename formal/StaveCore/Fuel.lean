import StaveCore.Semantics

/-!
# Stave Core: fuel

More fuel never changes a finished result. So the meaning of a program is well defined: any two
runs that do not time out agree, and a result observed at some fuel is the result at all
larger fuel.

The proof is one induction on the smaller fuel for all six interpreter functions at once. Each
step only passes results through `Res.bind` and the non-recursive helpers, and every helper
returns `timeout` only when the continuation it calls does, so the induction hypothesis applies
to exactly the sub-results that the finished run used.
-/

namespace StaveCore

theorem Res.ne_timeout_of_bind {α β : Type} {r : Res α} {f : α → Res β}
    (h : r.bind f ≠ .timeout) : r ≠ .timeout := by
  intro hr
  subst hr
  exact h rfl

/-- A bind that did not time out is unchanged when its first step and, at the value that step
produced, its continuation are. -/
theorem Res.bind_mono {α β : Type} {r r' : Res α} {f g : α → Res β}
    (h : r.bind g ≠ .timeout) (hr : r ≠ .timeout → r' = r)
    (hf : ∀ a, g a ≠ .timeout → f a = g a) : r'.bind f = r.bind g := by
  rw [hr (Res.ne_timeout_of_bind h)]
  cases r with
  | ok a => exact hf a h
  | trap k => rfl
  | stuck => rfl
  | timeout => exact absurd rfl h

theorem branch_mono {α : Type} {v : Val} {t t' f f' : Res α} (h : branch v t f ≠ .timeout)
    (ht : t ≠ .timeout → t' = t) (hf : f ≠ .timeout → f' = f) :
    branch v t' f' = branch v t f := by
  cases v with
  | bool b =>
    cases b with
    | true => exact ht h
    | false => exact hf h
  | int _ _ => rfl
  | unit => rfl
  | arr _ => rfl

theorem seqNext_mono {r : Sig × Env} {k k' : Env → Res (Sig × Env)}
    (h : seqNext r k ≠ .timeout) (hk : ∀ E, k E ≠ .timeout → k' E = k E) :
    seqNext r k' = seqNext r k := by
  obtain ⟨σ, E⟩ := r
  cases σ with
  | normal => exact hk E h
  | brk => rfl
  | cont => rfl
  | ret _ => rfl

theorem loopNext_mono {E0 : Env} {r : Sig × Env} {k k' : Env → Res (Sig × Env)}
    (h : loopNext E0 r k ≠ .timeout) (hk : ∀ E, k E ≠ .timeout → k' E = k E) :
    loopNext E0 r k' = loopNext E0 r k := by
  obtain ⟨σ, E⟩ := r
  cases σ with
  | normal => exact hk _ h
  | cont => exact hk _ h
  | brk => rfl
  | ret _ => rfl

theorem inScope_mono {E : Env} {r r' : Res (Sig × Env)} (h : inScope E r ≠ .timeout)
    (hr : r ≠ .timeout → r' = r) : inScope E r' = inScope E r :=
  Res.bind_mono h hr fun _ _ => rfl

theorem enterFn_mono {P : Prog} {f : FnId} {vs : List Val} {k k' : Fn → Env → Res Val}
    (h : enterFn P f vs k ≠ .timeout) (hk : ∀ fd E, k fd E ≠ .timeout → k' fd E = k fd E) :
    enterFn P f vs k' = enterFn P f vs k := by
  unfold enterFn at h ⊢
  revert h
  cases P.find? f with
  | none => intro _; rfl
  | some fd =>
    dsimp only
    cases bindParams fd.params vs with
    | none => intro _; rfl
    | some E => exact hk fd E

theorem evalPath_mono {ev ev' : Expr → Res Val} (hev : ∀ e, ev e ≠ .timeout → ev' e = ev e) :
    ∀ {v : Val} {is : List Expr}, evalPath ev v is ≠ .timeout →
      evalPath ev' v is = evalPath ev v is
  | _, [], _ => rfl
  | v, i :: is, h => by
    simp only [evalPath] at h ⊢
    exact Res.bind_mono h (hev i) fun _ h1 =>
      Res.bind_mono h1 (fun _ => rfl) fun _ h2 =>
        Res.bind_mono h2 (evalPath_mono hev) fun _ _ => rfl

/-- All six functions at once, by induction on the smaller fuel `n`. -/
theorem mono_all (P : Prog) (n : Nat) :
    (∀ m E e, n ≤ m → eval P n E e ≠ .timeout → eval P m E e = eval P n E e) ∧
    (∀ m E es, n ≤ m → evalArgs P n E es ≠ .timeout →
      evalArgs P m E es = evalArgs P n E es) ∧
    (∀ m E cs, n ≤ m → checkReqs P n E cs ≠ .timeout →
      checkReqs P m E cs = checkReqs P n E cs) ∧
    (∀ m f vs, n ≤ m → callFn P n f vs ≠ .timeout → callFn P m f vs = callFn P n f vs) ∧
    (∀ m E s, n ≤ m → execS P n E s ≠ .timeout → execS P m E s = execS P n E s) ∧
    (∀ m E ss, n ≤ m → exec P n E ss ≠ .timeout → exec P m E ss = exec P n E ss) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ _ _ _ h <;> exact absurd rfl h
  | succ n ih =>
    obtain ⟨ihE, ihA, ihR, ihC, ihS, ihX⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m E e hnm h
      cases m with
      | zero => omega
      | succ m =>
        have IE := fun E e => ihE m E e (by omega)
        have IA := fun E es => ihA m E es (by omega)
        have IC := fun f vs => ihC m f vs (by omega)
        cases e with
        | lit t z => rfl
        | blit b => rfl
        | var x => rfl
        | un op e =>
          exact Res.bind_mono h (IE E e) fun _ _ => rfl
        | bin op e1 e2 =>
          exact Res.bind_mono h (IE E e1) fun _ h1 =>
            Res.bind_mono h1 (IE E e2) fun _ _ => rfl
        | cmp op e1 e2 =>
          exact Res.bind_mono h (IE E e1) fun _ h1 =>
            Res.bind_mono h1 (IE E e2) fun _ _ => rfl
        | land e1 e2 =>
          exact Res.bind_mono h (IE E e1) fun _ h1 =>
            branch_mono h1 (IE E e2) fun _ => rfl
        | lor e1 e2 =>
          exact Res.bind_mono h (IE E e1) fun _ h1 =>
            branch_mono h1 (fun _ => rfl) (IE E e2)
        | cast k e t =>
          exact Res.bind_mono h (IE E e) fun _ _ => rfl
        | ifte c e1 e2 =>
          exact Res.bind_mono h (IE E c) fun _ h1 => branch_mono h1 (IE E e1) (IE E e2)
        | call f es =>
          exact Res.bind_mono h (IA E es) fun vs h1 => IC f vs h1
        | arrLit es =>
          exact Res.bind_mono h (IA E es) fun _ _ => rfl
        | arrRep e k =>
          exact Res.bind_mono h (IE E e) fun _ _ => rfl
        | index a i =>
          exact Res.bind_mono h (IE E _) fun _ h1 =>
            Res.bind_mono h1 (evalPath_mono (IE E)) fun _ _ => rfl
        | len a =>
          exact Res.bind_mono h (IE E a) fun _ _ => rfl
    · intro m E es hnm h
      cases m with
      | zero => omega
      | succ m =>
        have IE := fun E e => ihE m E e (by omega)
        have IA := fun E es => ihA m E es (by omega)
        cases es with
        | nil => rfl
        | cons e es =>
          exact Res.bind_mono h (IE E e) fun _ h1 =>
            Res.bind_mono h1 (IA E es) fun _ _ => rfl
    · intro m E cs hnm h
      cases m with
      | zero => omega
      | succ m =>
        have IE := fun E e => ihE m E e (by omega)
        have IR := fun E cs => ihR m E cs (by omega)
        cases cs with
        | nil => rfl
        | cons c cs =>
          exact Res.bind_mono h (IE E c) fun _ h1 =>
            branch_mono h1 (IR E cs) fun _ => rfl
    · intro m f vs hnm h
      cases m with
      | zero => omega
      | succ m =>
        have IR := fun E cs => ihR m E cs (by omega)
        have IX := fun E ss => ihX m E ss (by omega)
        exact enterFn_mono h fun fd E h1 =>
          Res.bind_mono h1 (IR E fd.req) fun _ h2 =>
            Res.bind_mono h2 (IX E fd.body) fun _ _ => rfl
    · intro m E s hnm h
      cases m with
      | zero => omega
      | succ m =>
        have IE := fun E e => ihE m E e (by omega)
        have IA := fun E es => ihA m E es (by omega)
        have IS := fun E s => ihS m E s (by omega)
        have IX := fun E ss => ihX m E ss (by omega)
        cases s with
        | letS x mu τ e =>
          exact Res.bind_mono h (IE E e) fun _ _ => rfl
        | assign x idx e =>
          exact Res.bind_mono h (fun _ => rfl) fun _ h1 =>
            Res.bind_mono h1 (evalPath_mono (IE E)) fun _ h2 =>
              Res.bind_mono h2 (IE E e) fun _ _ => rfl
        | expr e =>
          exact Res.bind_mono h (IE E e) fun _ _ => rfl
        | discard e =>
          exact Res.bind_mono h (IE E e) fun _ _ => rfl
        | ifte c s1 s2 =>
          exact Res.bind_mono h (IE E c) fun _ h1 =>
            branch_mono h1 (fun h2 => inScope_mono h2 (IX E s1))
              (fun h2 => inScope_mono h2 (IX E s2))
        | whileS c body =>
          exact Res.bind_mono h (IE E c) fun _ h1 =>
            branch_mono h1
              (fun h2 => Res.bind_mono h2 (IX E body) fun _ h3 =>
                loopNext_mono h3 fun E' h4 => IS E' _ h4)
              (fun _ => rfl)
        | loopS body =>
          exact Res.bind_mono h (IX E body) fun _ h1 =>
            loopNext_mono h1 fun E' h2 => IS E' _ h2
        | brk => rfl
        | cont => rfl
        | ret e =>
          cases e with
          | none => rfl
          | some e => exact Res.bind_mono h (IE E e) fun _ _ => rfl
        | block ss =>
          exact inScope_mono h (IX E ss)
    · intro m E ss hnm h
      cases m with
      | zero => omega
      | succ m =>
        have IS := fun E s => ihS m E s (by omega)
        have IX := fun E ss => ihX m E ss (by omega)
        cases ss with
        | nil => rfl
        | cons s ss =>
          exact Res.bind_mono h (IS E s) fun _ h1 =>
            seqNext_mono h1 fun E' h2 => IX E' ss h2

theorem eval_mono {P : Prog} {n m : Nat} {E : Env} {e : Expr}
    (h : eval P n E e ≠ .timeout) (hnm : n ≤ m) : eval P m E e = eval P n E e :=
  (mono_all P n).1 m E e hnm h

theorem evalArgs_mono {P : Prog} {n m : Nat} {E : Env} {es : List Expr}
    (h : evalArgs P n E es ≠ .timeout) (hnm : n ≤ m) :
    evalArgs P m E es = evalArgs P n E es :=
  (mono_all P n).2.1 m E es hnm h

theorem checkReqs_mono {P : Prog} {n m : Nat} {E : Env} {cs : List Expr}
    (h : checkReqs P n E cs ≠ .timeout) (hnm : n ≤ m) :
    checkReqs P m E cs = checkReqs P n E cs :=
  (mono_all P n).2.2.1 m E cs hnm h

theorem callFn_mono {P : Prog} {n m : Nat} {f : FnId} {vs : List Val}
    (h : callFn P n f vs ≠ .timeout) (hnm : n ≤ m) : callFn P m f vs = callFn P n f vs :=
  (mono_all P n).2.2.2.1 m f vs hnm h

theorem execS_mono {P : Prog} {n m : Nat} {E : Env} {s : Stmt}
    (h : execS P n E s ≠ .timeout) (hnm : n ≤ m) : execS P m E s = execS P n E s :=
  (mono_all P n).2.2.2.2.1 m E s hnm h

theorem exec_mono {P : Prog} {n m : Nat} {E : Env} {ss : List Stmt}
    (h : exec P n E ss ≠ .timeout) (hnm : n ≤ m) : exec P m E ss = exec P n E ss :=
  (mono_all P n).2.2.2.2.2 m E ss hnm h

theorem run_mono {P : Prog} {n m : Nat} (h : run n P ≠ .timeout) (hnm : n ≤ m) :
    run m P = run n P := by
  have hc : callFn P n P.main [] ≠ .timeout := by
    intro hc
    apply h
    unfold run
    rw [hc]
  unfold run
  rw [callFn_mono hc hnm]

theorem run_det {P : Prog} {n m : Nat} (hn : run n P ≠ .timeout) (hm : run m P ≠ .timeout) :
    run n P = run m P := by
  cases Nat.le_total n m with
  | inl hnm => exact (run_mono hn hnm).symm
  | inr hmn => exact run_mono hm hmn

/-- A result observed at some fuel, other than `timeout`, is the result at every larger fuel. -/
theorem run_stable {P : Prog} {n m : Nat} {o : Obs} (h : run n P = o) (ho : o ≠ .timeout)
    (hnm : n ≤ m) : run m P = o := by
  subst h
  exact run_mono ho hnm

end StaveCore
