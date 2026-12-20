import StaveCore.Semantics

/-!
# Stave Core: `requires`

With the arguments evaluated, a call traps `contract` only when some clause is false (or a
clause's own evaluation trapped `contract`) and every clause before it held. If the body runs,
every clause held at entry. When every clause holds, the call is exactly the body run in the
parameter environment, whatever the body does: removing a check that is proved true preserves
behaviour.
-/

namespace StaveCore

private theorem bind_eq_ok {α β : Type} {r : Res α} {f : α → Res β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | trap _ => exact nomatch h
  | stuck => exact nomatch h
  | timeout => exact nomatch h

private theorem bind_eq_trap {α β : Type} {r : Res α} {f : α → Res β} {k : Trap}
    (h : r.bind f = .trap k) : r = .trap k ∨ ∃ a, r = .ok a ∧ f a = .trap k := by
  cases r with
  | ok a => exact Or.inr ⟨a, rfl, h⟩
  | trap _ =>
    simp only [Res.bind_trap] at h
    cases h
    exact Or.inl rfl
  | stuck => exact nomatch h
  | timeout => exact nomatch h

private theorem finishCall_no_trap (ρ : Ty) (s : Sig) (k : Trap) : finishCall ρ s ≠ .trap k := by
  intro h
  cases s with
  | normal =>
    simp only [finishCall] at h
    split at h <;> exact nomatch h
  | brk => exact nomatch h
  | cont => exact nomatch h
  | ret _ => exact nomatch h

theorem checkReqs_true_step (P : Prog) (n : Nat) (E : Env) (c : Expr) (cs : List Expr)
    (h : eval P n E c = .ok (.bool true)) :
    checkReqs P (n + 1) E (c :: cs) = checkReqs P n E cs := by
  simp only [checkReqs, h, Res.bind_ok, branch_true]

theorem checkReqs_false_step (P : Prog) (n : Nat) (E : Env) (c : Expr) (cs : List Expr)
    (h : eval P n E c = .ok (.bool false)) :
    checkReqs P (n + 1) E (c :: cs) = .trap .contract := by
  simp only [checkReqs, h, Res.bind_ok, branch_false]

theorem checkReqs_ok {P : Prog} {n : Nat} {E : Env} {cs : List Expr}
    (h : checkReqs P n E cs = .ok ()) :
    ∀ c : Expr, c ∈ cs → ∃ j : Nat, eval P j E c = .ok (.bool true) := by
  induction cs generalizing n with
  | nil =>
    intro c hc
    exact absurd hc (List.not_mem_nil)
  | cons c0 cs ih =>
    cases n with
    | zero => exact nomatch h
    | succ n =>
      simp only [checkReqs] at h
      obtain ⟨v, hv, hb⟩ := bind_eq_ok h
      cases v with
      | bool b =>
        cases b with
        | true =>
          simp only [branch_true] at hb
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ⟨n, hv⟩
          · exact ih hb c hc
        | false => exact nomatch hb
      | int _ _ => exact nomatch hb
      | unit => exact nomatch hb
      | arr _ => exact nomatch hb

theorem checkReqs_trap {P : Prog} {n : Nat} {E : Env} {cs : List Expr} {k : Trap}
    (h : checkReqs P n E cs = .trap k) :
    ∃ (pre : List Expr) (c : Expr) (post : List Expr), cs = pre ++ c :: post ∧
      (∀ c' : Expr, c' ∈ pre → ∃ j : Nat, eval P j E c' = .ok (.bool true)) ∧
      ((k = .contract ∧ ∃ j : Nat, eval P j E c = .ok (.bool false)) ∨
        ∃ j : Nat, eval P j E c = .trap k) := by
  induction cs generalizing n with
  | nil =>
    cases n with
    | zero => exact nomatch h
    | succ n => exact nomatch h
  | cons c0 cs ih =>
    cases n with
    | zero => exact nomatch h
    | succ n =>
      simp only [checkReqs] at h
      rcases bind_eq_trap h with h1 | ⟨v, hv, hb⟩
      · exact ⟨[], c0, cs, rfl, fun c' hc' => absurd hc' List.not_mem_nil, Or.inr ⟨n, h1⟩⟩
      · cases v with
        | bool b =>
          cases b with
          | false =>
            simp only [branch_false] at hb
            cases hb
            exact ⟨[], c0, cs, rfl, fun c' hc' => absurd hc' List.not_mem_nil,
              Or.inl ⟨rfl, n, hv⟩⟩
          | true =>
            simp only [branch_true] at hb
            obtain ⟨pre, c, post, hcs, hpre, hc⟩ := ih hb
            refine ⟨c0 :: pre, c, post, by rw [hcs]; rfl, ?_, hc⟩
            intro c' hc'
            rcases List.mem_cons.mp hc' with rfl | hc'
            · exact ⟨n, hv⟩
            · exact hpre c' hc'
        | int _ _ => exact nomatch hb
        | unit => exact nomatch hb
        | arr _ => exact nomatch hb

theorem callFn_entry {P : Prog} {n : Nat} {f : FnId} {vs : List Val} {v : Val}
    (h : callFn P (n + 1) f vs = .ok v) :
    ∃ (fd : Fn) (E : Env), P.find? f = some fd ∧ bindParams fd.params vs = some E ∧
      checkReqs P n E fd.req = .ok () := by
  simp only [callFn, enterFn] at h
  split at h
  · exact nomatch h
  · rename_i fd hfd
    split at h
    · exact nomatch h
    · rename_i E hE
      obtain ⟨u, hu, _⟩ := bind_eq_ok h
      exact ⟨fd, E, hfd, hE, hu⟩

theorem callFn_reqs_ok {P : Prog} {n : Nat} {f : FnId} {vs : List Val} {fd : Fn} {E : Env}
    (hf : P.find? f = some fd) (hb : bindParams fd.params vs = some E)
    (hr : checkReqs P n E fd.req = .ok ()) :
    callFn P (n + 1) f vs = (exec P n E fd.body).bind fun r => finishCall fd.ret r.1 := by
  simp only [callFn, enterFn, hf, hb, hr, Res.bind_ok]

theorem callFn_contract {P : Prog} {n : Nat} {f : FnId} {vs : List Val}
    (h : callFn P (n + 1) f vs = .trap .contract) :
    ∃ (fd : Fn) (E : Env), P.find? f = some fd ∧ bindParams fd.params vs = some E ∧
      (checkReqs P n E fd.req = .trap .contract ∨
        (checkReqs P n E fd.req = .ok () ∧ exec P n E fd.body = .trap .contract)) := by
  simp only [callFn, enterFn] at h
  split at h
  · exact nomatch h
  · rename_i fd hfd
    split at h
    · exact nomatch h
    · rename_i E hE
      rcases bind_eq_trap h with h1 | ⟨u, hu, h2⟩
      · exact ⟨fd, E, hfd, hE, Or.inl h1⟩
      · rcases bind_eq_trap h2 with h3 | ⟨r, _, h4⟩
        · exact ⟨fd, E, hfd, hE, Or.inr ⟨hu, h3⟩⟩
        · exact absurd h4 (finishCall_no_trap _ _ _)

end StaveCore
