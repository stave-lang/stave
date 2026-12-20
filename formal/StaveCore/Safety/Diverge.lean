import StaveCore.Safety.Basic

/-!
# Type safety: what `hasBreaks` and `dvs` guarantee, without typing

A statement list without a `break` that leaves it never ends with `brk`; one that passes the
every-path-returns check never ends `normal`. Both hold for every fuel and environment.
-/

namespace StaveCore.Safety

theorem okP_loopNext_nb {E : Env} {r : Sig × Env} {again : Env → Res (Sig × Env)}
    (h : ∀ E' : Env, OkP (again E') (fun p => p.1 ≠ .brk)) :
    OkP (loopNext E r again) (fun p => p.1 ≠ .brk) := by
  obtain ⟨σ, E1⟩ := r
  cases σ with
  | normal =>
    simp only [loopNext]
    exact h _
  | brk =>
    simp only [loopNext]
    exact okP_ok (by simp)
  | cont =>
    simp only [loopNext]
    exact h _
  | ret v =>
    simp only [loopNext]
    exact okP_ok (by simp)

theorem okP_assignVal (E : Env) (x : VarId) (ks : List Val) (v : Val) :
    OkP (assignVal E x ks v) (fun p => p.1 = .normal) := by
  unfold assignVal
  split
  · exact okP_stuck
  · exact okP_bind_any fun _ => okP_ok rfl

theorem notBrk (P : Prog) : ∀ n : Nat,
    (∀ (E : Env) (s : Stmt), hasBreak s = false → OkP (execS P n E s) (fun p => p.1 ≠ .brk)) ∧
    (∀ (E : Env) (ss : List Stmt), hasBreaks ss = false →
      OkP (exec P n E ss) (fun p => p.1 ≠ .brk)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ _ => ?_, fun _ _ _ => ?_⟩
    · simp only [execS]
      exact okP_timeout
    · simp only [exec]
      exact okP_timeout
  | succ n ih =>
    refine ⟨fun E s hb => ?_, fun E ss hb => ?_⟩
    · cases s with
      | letS x m τ e =>
        simp only [execS]
        exact okP_bind_any fun _ => okP_ok (by simp)
      | assign x idx e =>
        simp only [execS]
        exact okP_bind_any fun _ => okP_bind_any fun _ => okP_bind_any fun _ =>
          okP_mono (okP_assignVal _ _ _ _) fun p hp => by rw [hp]; simp
      | expr e =>
        simp only [execS]
        exact okP_bind_any fun _ => okP_ok (by simp)
      | discard e =>
        simp only [execS]
        exact okP_bind_any fun _ => okP_ok (by simp)
      | ifte c s1 s2 =>
        simp only [hasBreak, Bool.or_eq_false_iff] at hb
        simp only [execS]
        exact okP_bind_any fun _ =>
          okP_branch (okP_inScope (fun σ => σ ≠ .brk) (ih.2 E s1 hb.1))
            (okP_inScope (fun σ => σ ≠ .brk) (ih.2 E s2 hb.2))
      | whileS c body =>
        simp only [execS]
        exact okP_bind_any fun _ =>
          okP_branch (okP_bind_any fun _ => okP_loopNext_nb fun E' => ih.1 E' _ rfl)
            (okP_ok (by simp))
      | loopS body =>
        simp only [execS]
        exact okP_bind_any fun _ => okP_loopNext_nb fun E' => ih.1 E' _ rfl
      | brk => simp [hasBreak] at hb
      | cont =>
        simp only [execS]
        exact okP_ok (by simp)
      | ret e =>
        cases e with
        | none =>
          simp only [execS]
          exact okP_ok (by simp)
        | some e =>
          simp only [execS]
          exact okP_bind_any fun _ => okP_ok (by simp)
      | block ss =>
        simp only [hasBreak] at hb
        simp only [execS]
        exact okP_inScope (fun σ => σ ≠ .brk) (ih.2 E ss hb)
    · cases ss with
      | nil =>
        simp only [exec]
        exact okP_ok (by simp)
      | cons s ss =>
        simp only [hasBreaks, Bool.or_eq_false_iff] at hb
        simp only [exec]
        exact okP_bind (ih.1 E s hb.1) fun r hr => by
          obtain ⟨σ, E1⟩ := r
          exact okP_seqNext (fun σ => σ ≠ .brk) (fun _ => hr) (fun _ E' => ih.2 E' ss hb.2)

theorem divergent (P : Prog) : ∀ n : Nat,
    (∀ (E : Env) (s : Stmt), dv s = true → OkP (execS P n E s) (fun p => p.1 ≠ .normal)) ∧
    (∀ (E : Env) (ss : List Stmt), dvs ss = true →
      OkP (exec P n E ss) (fun p => p.1 ≠ .normal)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ _ => ?_, fun _ _ _ => ?_⟩
    · simp only [execS]
      exact okP_timeout
    · simp only [exec]
      exact okP_timeout
  | succ n ih =>
    refine ⟨fun E s hd => ?_, fun E ss hd => ?_⟩
    · cases s with
      | letS x m τ e => simp [dv] at hd
      | assign x idx e => simp [dv] at hd
      | expr e => simp [dv] at hd
      | discard e => simp [dv] at hd
      | whileS c body => simp [dv] at hd
      | ifte c s1 s2 =>
        simp only [dv, Bool.and_eq_true] at hd
        simp only [execS]
        exact okP_bind_any fun _ =>
          okP_branch (okP_inScope (fun σ => σ ≠ .normal) (ih.2 E s1 hd.1))
            (okP_inScope (fun σ => σ ≠ .normal) (ih.2 E s2 hd.2))
      | loopS body =>
        have hb : hasBreaks body = false := by simpa [dv] using hd
        simp only [execS]
        exact okP_bind ((notBrk P n).2 E body hb) fun r hr => by
          obtain ⟨σ, E1⟩ := r
          cases σ with
          | normal =>
            simp only [loopNext]
            exact ih.1 _ _ hd
          | cont =>
            simp only [loopNext]
            exact ih.1 _ _ hd
          | brk => exact absurd rfl hr
          | ret v =>
            simp only [loopNext]
            exact okP_ok (by simp)
      | brk =>
        simp only [execS]
        exact okP_ok (by simp)
      | cont =>
        simp only [execS]
        exact okP_ok (by simp)
      | ret e =>
        cases e with
        | none =>
          simp only [execS]
          exact okP_ok (by simp)
        | some e =>
          simp only [execS]
          exact okP_bind_any fun _ => okP_ok (by simp)
      | block ss =>
        simp only [dv] at hd
        simp only [execS]
        exact okP_inScope (fun σ => σ ≠ .normal) (ih.2 E ss hd)
    · cases ss with
      | nil => simp [dvs] at hd
      | cons s ss =>
        simp only [dvs] at hd
        simp only [exec]
        cases h1 : dv s with
        | true =>
          exact okP_bind (ih.1 E s h1) fun r hr => by
            obtain ⟨σ, E1⟩ := r
            exact okP_seqNext (fun σ => σ ≠ .normal) (fun h => h) (fun h => absurd h hr)
        | false =>
          rw [h1, Bool.false_or] at hd
          exact okP_bind_any fun r => by
            obtain ⟨σ, E1⟩ := r
            exact okP_seqNext (fun σ => σ ≠ .normal) (fun h => h) (fun _ E' => ih.2 E' ss hd)

end StaveCore.Safety
