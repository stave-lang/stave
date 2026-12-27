import A64Stave.Test.RefineOwnCode

set_option autoImplicit false
set_option maxRecDepth 10000

open A64 A64Run
set_option linter.unusedVariables false

open A64Stave (U I Gives Goes bit_nat)

theorem digit_sum_loop (W : Ir.World) (n : Nat) : ∀ sum left : BitVec 32, left ≠ 0#32 → left.toNat ≤ n →
    ∃ r, old_digit_sum.L20 sum left = some r ∧ ∀ m e, Gives W Ir.Code.own Ir.Code.own.at.ops.digit_sum (U r) 1 [U left, U sum] e m := by
  induction n with
  | zero => intro sum left h1 h2; words_omega
  | succ n ih =>
    intro sum left h1 h2
    rw [old_digit_sum.L20]
    words_norm
    by_cases h : (9#32).ult left = true
    · obtain ⟨r, hr, k⟩ := ih (sum + left % 10#32) (left / 10#32) (by words_omega) (by words_omega)
      refine ⟨r, by words_norm [h, hr], fun m e => ?_⟩
      refine_run [1] 5
      refine_cases c
    · refine ⟨sum + left % 10#32, by words_norm [h], fun m e => ?_⟩
      have h0 : left / 10#32 = 0#32 := by words_omega
      refine_run [1] 5
      refine_cases c
      refine_run [1] 5

refine_port old_digit_sum := Ir.Code.own.at.ops.digit_sum (w0 : u32) : u32 by
  refine_ends
  rw [old_digit_sum]
  by_cases h : w0 = 0#32
  · refine ⟨0#32, by words_norm [h], fun m => ?_⟩
    subst h
    refine_start [] 10
  · obtain ⟨r, hr, k⟩ := digit_sum_loop W w0.toNat 0#32 w0 h (Nat.le_refl _)
    refine ⟨r, by words_norm [h, hr], fun m => ?_⟩
    refine_start [1] 10
    refine_from k

#print axioms old_digit_sum.port_joined

theorem collatz_ends (W : Ir.World) (w : BitVec 32) (x : BitVec 64) (r : BitVec 32) (h : old_collatz.L18 w x = some r) :
    x ≠ 1#64 → ∀ m e, Gives W Ir.Code.own Ir.Code.own.at.ops.collatz (U r) 1 [U x, U w] e m := by
  refine old_collatz.L18.partial_correctness (fun w x r => x ≠ 1#64 → ∀ m e, Gives W Ir.Code.own Ir.Code.own.at.ops.collatz (U r) 1 [U x, U w] e m) ?_ w x r h
  intro L ih w x r h hx m e
  words_norm at h
  refine_run [1] 5
  refine_cases c
  · words_norm [c] at h
    refine_run [1] 5
    refine_cases d
    · rw [bit_nat _ rfl] at c d
      words_omega
    · split at h
      · have : (3#64 * x + 1#64) / 2#64 = 1#64 := by words_omega
        refine_run [1] 5
        exact Option.some.inj h
      · refine_from ih _ _ _ h (by assumption)
    · rw [bit_nat _ rfl] at c
      words_omega
  · words_norm [c] at h
    split at h
    · have : x / 2#64 = 1#64 := by words_omega
      refine_run [1] 5
      exact Option.some.inj h
    · refine_from ih _ _ _ h (by assumption)

theorem collatz_never (W : Ir.World) (k : Nat) : ∀ (w : BitVec 32) (x : BitVec 64), old_collatz.L18 w x = none → x ≠ 1#64 →
    ∀ m e, Goes W Ir.Code.own Ir.Code.own.at.ops.collatz k 1 [U x, U w] e m := by
  induction k with
  | zero => intro w x h hx m e; refine_out
  | succ k ih =>
    intro w x h hx m e
    rw [old_collatz.L18] at h
    words_norm at h
    refine_goes [1] 5
    refine_cases c
    · words_norm [c] at h
      refine_goes_on [1] 5
      refine_cases d
      · rw [bit_nat _ rfl] at c d
        words_omega
      · split at h
        · contradiction
        · refine_from ih _ _ h (by assumption)
      · rw [bit_nat _ rfl] at c
        words_omega
    · words_norm [c] at h
      split at h
      · contradiction
      · refine_from ih _ _ h (by assumption)

refine_port old_collatz := Ir.Code.own.at.ops.collatz (x0 : u64) : u32 by
  refine_both r h <;> rw [old_collatz] at h <;> words_norm at h <;> by_cases c : x0 = 1#64
  · subst c
    refine_start [] 10
    exact Option.some.inj h
  · words_norm [c] at h
    refine_start [1] 10
    refine_from collatz_ends W _ _ _ h c
  · words_norm [c] at h
    contradiction
  · words_norm [c] at h
    refine_endless
    refine_goes_on [1] 5
    refine_from collatz_never W _ _ _ h c

#print axioms old_collatz.port_joined

refine_port old_mix := Ir.Code.own.at.ops.mix (w0 : u32) (w1 : u32) : u32 by
  refine_total
  refine_start [] 10
  words_done [old_mix]

refine_port old_pair := Ir.Code.own.at.ops.pair (w0 : u32) (w1 : u32) : u64 by
  refine_total
  refine_start [] 10 [old_mix.port_call]
  words_done [old_pair]

#print axioms old_pair.port_joined

refine_port old_gap := Ir.Code.own.at.ops.gap (w0 : i32) (w1 : i32) : u32 by
  refine_total
  refine_start [] 10
  refine_split h <;> words_done [old_gap]

#print axioms old_gap.port_joined

refine_port old_scale := Ir.Code.own.at.ops.scale (x0 : u64) : u64 by
  refine_total
  refine_start [] 10
  words_done [old_scale]

#print axioms old_scale.port_joined

refine_port old_quot := Ir.Code.own.at.ops.quot (w0 : i32) (w1 : i32) : i32 by
  refine_total
  refine_start [] 10
  refine_cases h
  all_goals try words_norm [old_quot]
  all_goals words

#print axioms old_quot.port_joined

refine_port old_left := Ir.Code.own.at.ops.left (w0 : i32) (w1 : i32) : i32 by
  refine_total
  refine_start [] 10
  refine_cases h
  all_goals try words_norm [old_left]
  all_goals words

#print axioms old_left.port_joined

refine_port old_line := Ir.Code.own.at.ops.line (x0 : i64) : i64 by
  refine_total
  refine_start [] 10
  refine_cases h
  all_goals try words_norm [old_line]
  all_goals words

#print axioms old_line.port_joined

refine_port old_size := Ir.Code.own.at.ops.size (w0 : i32) : i32 by
  refine_total
  refine_start [] 10
  refine_cases h
  all_goals try words_norm [old_size]
  all_goals words

#print axioms old_size.port_joined

theorem gcd_ends (W : Ir.World) (b a : BitVec 32) (r : BitVec 32) (h : old_gcd.L8 b a = some r) :
    b ≠ 0#32 → ∀ m e, Gives W Ir.Code.own Ir.Code.own.at.ops.gcd (U r) 1 [U a, U b] e m := by
  refine old_gcd.L8.partial_correctness (fun b a r => b ≠ 0#32 → ∀ m e, Gives W Ir.Code.own Ir.Code.own.at.ops.gcd (U r) 1 [U a, U b] e m) ?_ b a r h
  intro L ih b a r h hb m e
  words_norm at h
  refine_run [1] 5
  refine_cases c
  split at h
  · refine_run [1] 5
    exact Option.some.inj h
  · refine_from ih _ _ _ h (by assumption)

theorem gcd_never (W : Ir.World) (k : Nat) : ∀ b a : BitVec 32, old_gcd.L8 b a = none → b ≠ 0#32 →
    ∀ m e, Goes W Ir.Code.own Ir.Code.own.at.ops.gcd k 1 [U a, U b] e m := by
  induction k with
  | zero => intro b a h hb m e; refine_out
  | succ k ih =>
    intro b a h hb m e
    rw [old_gcd.L8] at h
    words_norm at h
    refine_goes [1] 5
    refine_cases c
    split at h
    · contradiction
    · refine_from ih _ _ h (by assumption)

refine_port old_gcd := Ir.Code.own.at.ops.gcd (w0 : u32) (w1 : u32) : u32 by
  refine_both r h <;> rw [old_gcd] at h <;> words_norm at h <;> by_cases c : w1 = 0#32 <;> words_norm [c] at h
  · refine_start [] 10
    refine_cases d
    exact Option.some.inj h
  · refine_start [1] 10
    refine_from gcd_ends W _ _ _ h c
  · contradiction
  · refine_endless
    refine_goes_on [1] 5
    refine_from gcd_never W _ _ _ h c

#print axioms old_gcd.port_joined
