import A64Stave.Test.RefineCorpusCode

set_option autoImplicit false
set_option maxRecDepth 10000

open A64 A64Run
set_option linter.unusedVariables false

open A64Stave (U I Gives Goes and7)

refine_port old_f_12_2 := Ir.Code.clean.at.ops.f_12_2 (x0 : u64) (w1 : u32) (x2 : u64) (x3 : u64) : u64 by
  refine_total
  refine_start [] 10
  constructor <;> intro h <;> words_norm [old_f_12_2, h] <;> words

#print axioms old_f_12_2.port_joined

theorem f_29_49_loop (W : Ir.World) (x0 : BitVec 64) (w1 : BitVec 32) (n : Nat) : ∀ i acc : BitVec 64, i.toNat + n = 5 →
    ∃ r, old_f_29_49.L18 x0 w1 acc i = some r ∧ ∀ m e, e.val 0 = U x0 → e.val 1 = U w1 →
      Gives W Ir.Code.clean Ir.Code.clean.at.ops.f_29_49 (U r) 1 [U i, U acc] e m := by
  induction n with
  | zero =>
    intro i acc hi
    obtain rfl : i = 5#64 := by bv_omega
    refine ⟨_, by rw [old_f_29_49.L18]; words_norm; rfl, fun m e h0 h1 => ?_⟩
    refine_run [1] 5
    refine_run [1] 5
  | succ n ih =>
    intro i acc hi
    obtain ⟨r, h, k⟩ := ih (i + 1#64) (((x0 % ((acc + 817#64) ||| 1#64) &&& i) ^^^ acc) * 9655#64) (by bv_omega)
    refine ⟨r, ?_, fun m e h0 h1 => ?_⟩
    · rw [old_f_29_49.L18]
      words_norm [show i + 1#64 ≠ 6#64 by bv_omega, h]
    · refine_run [1] 5
      refine_cases c
      words_omega

refine_port old_f_29_49 := Ir.Code.clean.at.ops.f_29_49 (x0 : u64) (w1 : u32) : u32 by
  refine_ends
  obtain ⟨r, h, k⟩ := f_29_49_loop W x0 w1 4 1#64 ((w1.setWidth 64 ^^^ x0) ^^^ 0x717#64) (by decide)
  refine ⟨r, h, fun m => ?_⟩
  refine_start [1] 10
  refine_from k

#print axioms old_f_29_49.port_joined
#print axioms old_f_29_49.port_bytes

refine_port old_f_1_19 := Ir.Code.clean.at.ops.f_1_19 (x0 : u64) (x1 : u64) (x2 : u64) (w3 : u32) : u64 by
  refine_total
  refine_start [] 10
  constructor <;> intro h <;> words_norm [old_f_1_19] <;> words

#print axioms old_f_1_19.port_joined

refine_port old_f_21_7 := Ir.Code.clean.at.ops.f_21_7 (x0 : u64) : u32 by
  refine_total
  refine_start [] 10
  refine_cases h <;> words_done [old_f_21_7]

#print axioms old_f_21_7.port_joined

refine_port old_f_15_5 := Ir.Code.clean.at.ops.f_15_5 (x0 : u64) : u64 by
  refine_ends
  refine ⟨_, by words_norm [old_f_15_5, old_f_15_5.L24]; rfl, fun m => ?_⟩
  refine_start [] 20

#print axioms old_f_15_5.port_joined

theorem below8 (y : BitVec 32) (h : y.toNat < 8) : y = 0#32 ∨ y = 1#32 ∨ y = 2#32 ∨ y = 3#32 ∨ y = 4#32 ∨ y = 5#32 ∨ y = 6#32 ∨ y = 7#32 := by words_omega

set_option maxHeartbeats 2000000 in
refine_port old_f_20_9 := Ir.Code.clean.at.ops.f_20_9 (x0 : u64) (x1 : u64) (w2 : u32) : u32 by
  refine_ends
  rcases below8 (w2 &&& 7#32) (by rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) with e | e | e | e | e | e | e | e
  all_goals
    refine ⟨_, by words_mem [old_f_20_9, old_f_20_9.start, e, old_f_20_9.L38, old_f_20_9.L50]; rfl, fun m => ?_⟩
    refine_start [] 10
    words_done [e]

#print axioms old_f_20_9.port_joined

refine_port old_f_52_23 := Ir.Code.clean.at.ops.f_52_23 (x0 : u64) (w1 : u32) : u32 by
  refine_total
  refine_start [] 10
  refine_cases h <;> words_done [old_f_52_23]

#print axioms old_f_52_23.port_joined

theorem f_35_18_ends (W : Ir.World) (w0 w1 : BitVec 32) (s : BitVec 64) (x : BitVec 64) (i o : BitVec 32) (r : BitVec 64) (h : old_f_35_18.L44 w0 w1 x i s o = some r) :
    o = w0 ||| w1 → i.toNat < 4 → ∀ m e, e.val 0 = U w0 → e.val 1 = U w1 → e.val 4 = U s → Gives W Ir.Code.clean Ir.Code.clean.at.ops.f_35_18 (U r) 1 [U (i + 1#32), U x] e m := by
  refine old_f_35_18.L44.partial_correctness w0 w1 s o (fun x i r => o = w0 ||| w1 → i.toNat < 4 → ∀ m e, e.val 0 = U w0 → e.val 1 = U w1 → e.val 4 = U s →
    Gives W Ir.Code.clean Ir.Code.clean.at.ops.f_35_18 (U r) 1 [U (i + 1#32), U x] e m) ?_ x i r h
  intro L ih x i r h ho hi m e h0 h1 h4
  subst ho
  have hn : (i + 1#32).ult 5#32 = true := by words_omega
  words_norm at h
  refine_run [1] 12
  refine_cases c
  all_goals try subst c
  all_goals words_norm [*] at h
  · exact Option.some.inj h
  all_goals
    split at h
    · refine_run [1] 12
      refine_words
      words_done
    · refine_from ih _ _ _ h rfl (by words_omega)

theorem f_35_18_never (W : Ir.World) (w0 w1 : BitVec 32) (s : BitVec 64) (k : Nat) : ∀ (x : BitVec 64) (i : BitVec 32), old_f_35_18.L44 w0 w1 x i s (w0 ||| w1) = none →
    i.toNat < 4 → ∀ m e, e.val 0 = U w0 → e.val 1 = U w1 → e.val 4 = U s → Goes W Ir.Code.clean Ir.Code.clean.at.ops.f_35_18 k 1 [U (i + 1#32), U x] e m := by
  induction k with
  | zero => intro x i h hi m e h0 h1 h4; refine_out
  | succ k ih =>
    intro x i h hi m e h0 h1 h4
    have hn : (i + 1#32).ult 5#32 = true := by words_omega
    rw [old_f_35_18.L44] at h
    words_norm at h
    refine_goes [1] 12
    refine_cases c
    all_goals try subst c
    all_goals words_norm [*] at h
    · contradiction
    all_goals
      split at h
      · contradiction
      · refine_from ih _ _ h (by words_omega)

refine_port old_f_35_18 := Ir.Code.clean.at.ops.f_35_18 (w0 : u32) (w1 : u32) : u64 by
  refine_both r h
  · refine_start [1] 20
    refine_from f_35_18_ends W w0 w1 _ _ 0#32 _ r h rfl (by decide)
  · refine_endless
    refine_goes_on [1] 5
    refine_from f_35_18_never W w0 w1 _ _ _ 0#32 h (by decide)

#print axioms old_f_35_18.port_joined

refine_helper finish_is := Ir.Code.clean.at.ops.finish (a : u32) (x : u64) (d : u32) (y : u64) (c : u32) : u64 => old_f_39_37.L64 a x d y c by
  refine_start [] 5
  words_done [old_f_39_37.L64]

refine_port old_f_39_37 := Ir.Code.clean.at.ops.f_39_37 (w0 : u32) (x1 : u64) (w2 : u32) (w3 : u32) : u64 by
  refine_total
  refine_start [] 10 [finish_is.call]
  refine_cases h <;> words_done [old_f_39_37]

#print axioms old_f_39_37.port_joined

refine_port old_f_2_18 := Ir.Code.clean.at.ops.f_2_18 (w0 : u32) : u32 by
  refine_ends
  have e1 : w0 + 0xffffec19#32 = w0 - 5095#32 := by words_omega
  rcases and7 (w0 - 5095#32) with e | e | e | e | e | e | e | e
  all_goals
    refine ⟨_, by words_norm [old_f_2_18, e1, e, old_f_2_18.L20]; rfl, fun m => ?_⟩
    refine_start [] 20 [e]
    try words

#print axioms old_f_2_18.port_joined

theorem f_66_48_shift (a : BitVec 32) : ((a &&& 63#32).setWidth 64).toNat = (a.setWidth 64).toNat % 64 := by
  have h : (a &&& 63#32).toNat = a.toNat % 64 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show 63 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h]
  omega

theorem f_66_48_out (W : Ir.World) (x : BitVec 64) (o out : BitVec 32) (r : BitVec 64) (m : Ir.Mem) (e : Ir.Code.Names)
    (h15 : e.val 15 = U out) (h : o.ult out = false) (hr : x &&& 18446744073709542255#64 = r) :
    Gives W Ir.Code.clean Ir.Code.clean.at.ops.f_66_48 (U r) 7 [U o, U x] e m := by
  refine_run [] 5
  try exact hr

set_option maxHeartbeats 400000 in
theorem f_66_48_ends (W : Ir.World) (out : BitVec 32) (ho : out.ult 8#32 = true) (x : BitVec 64) (w : BitVec 32) (r : BitVec 64)
    (hr : old_f_66_48.L74 x w (out + 4343#32) = some r) : ∀ o, w = o + 4343#32 → o.ult out = true → ∀ m e, e.val 15 = U out →
      Gives W Ir.Code.clean Ir.Code.clean.at.ops.f_66_48 (U r) 7 [U o, U x] e m := by
  refine old_f_66_48.L74.partial_correctness (out + 4343#32)
    (fun x w r => ∀ o, w = o + 4343#32 → o.ult out = true → ∀ m e, e.val 15 = U out →
      Gives W Ir.Code.clean Ir.Code.clean.at.ops.f_66_48 (U r) 7 [U o, U x] e m)
    (fun x j n w r => ∀ o, w = o + 4343#32 → o.ult out = true → j.ult n = true → ∀ m e, e.val 15 = U out → e.val 23 = U o → e.val 35 = U n →
      Gives W Ir.Code.clean Ir.Code.clean.at.ops.f_66_48 (U r) 10 [U j, U x] e m) ?_ ?_ x w r hr
  · intro L K ihL ihK x w r h o hw hi m e h15
    subst hw
    have hb : (4343#32 + o).toNat = 4343 + o.toNat := by words_omega
    have hc : 4343#32 + o = o + 4343#32 := BitVec.add_comm _ _
    words_norm at h
    refine_run [7, 10] 12
    rw [f_66_48_shift]
    refine ⟨by omega, by words_omega, ?_⟩
    split at h
    · rename_i hn
      split at h
      · obtain rfl : out = o + 1#32 := by words_omega
        have hq : (o + 1#32).ult (o + 1#32) = false := by words_omega
        refine_run [7] 5 [hn]
        have hv := Option.some.inj h
        refine_from f_66_48_out W
      · refine_run [7] 5 [hn]
        refine_from ihL _ _ _ h (o + 1#32) (by words_omega) (by words_omega)
    · refine_from ihK _ _ _ _ _ h o rfl hi (by words_omega)
  · intro L K ihL ihK x j n w r h o hw hi hj m e h15 h23 h35
    subst hw
    words_norm at h
    refine_run [10] 12
    split at h
    · rename_i hn
      subst hn
      have hq : (j + 1#32).ult (j + 1#32) = false := by words_omega
      split at h
      · obtain rfl : out = o + 1#32 := by words_omega
        have hp : (o + 1#32).ult (o + 1#32) = false := by words_omega
        refine_run [7] 5
        have hv := Option.some.inj h
        refine_from f_66_48_out W
      · refine_run [7] 5
        refine_from ihL _ _ _ h (o + 1#32) (by words_omega) (by words_omega)
    · refine_from ihK _ _ _ _ _ h o rfl hi (by words_omega)

set_option maxHeartbeats 400000 in
theorem f_66_48_never (W : Ir.World) (out : BitVec 32) (ho : out.ult 8#32 = true) (k : Nat) :
    (∀ x o, old_f_66_48.L74 x (o + 4343#32) (out + 4343#32) = none → o.ult out = true → ∀ m e, e.val 15 = U out →
      Goes W Ir.Code.clean Ir.Code.clean.at.ops.f_66_48 k 7 [U o, U x] e m) ∧
    (∀ x j n o, old_f_66_48.L94 x j n (o + 4343#32) (out + 4343#32) = none → o.ult out = true → j.ult n = true → ∀ m e, e.val 15 = U out → e.val 23 = U o →
      e.val 35 = U n → Goes W Ir.Code.clean Ir.Code.clean.at.ops.f_66_48 k 10 [U j, U x] e m) := by
  induction k with
  | zero => exact ⟨fun x o h hi m e h15 => by refine_out, fun x j n o h hi hj m e h15 h23 h35 => by refine_out⟩
  | succ k ih =>
    obtain ⟨ihL, ihK⟩ := ih
    refine ⟨fun x o h hi m e h15 => ?_, fun x j n o h hi hj m e h15 h23 h35 => ?_⟩
    · have hb : (4343#32 + o).toNat = 4343 + o.toNat := by words_omega
      have hc : 4343#32 + o = o + 4343#32 := BitVec.add_comm _ _
      rw [old_f_66_48.L74] at h
      words_norm at h
      refine_goes [7, 10] 12
      rw [f_66_48_shift]
      refine ⟨by omega, by words_omega, ?_⟩
      split at h
      · rename_i hn
        split at h
        · contradiction
        · refine_goes_on [7] 5 [hn]
          refine_from ihL _ (o + 1#32) (by rw [← h]; words) (by words_omega)
      · refine_from ihK _ _ _ o h hi (by words_omega)
    · rw [old_f_66_48.L94] at h
      words_norm at h
      refine_goes [10] 12
      split at h
      · rename_i hn
        subst hn
        have hq : (j + 1#32).ult (j + 1#32) = false := by words_omega
        split at h
        · contradiction
        · refine_goes_on [7] 5
          refine_from ihL _ (o + 1#32) (by rw [← h]; words) (by words_omega)
      · refine_from ihK _ _ _ o h hi (by words_omega)

theorem f_66_48_small (a b : BitVec 32) (h : b.ult 8#32 = true) : (a &&& b).ult 8#32 = true := by
  have k : (a &&& b).toNat ≤ b.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  words_omega

theorem f_66_48_tail (W : Ir.World) (out : BitVec 32) (ho : out.ult 8#32 = true) (x : BitVec 64) (m : Ir.Mem) (e : Ir.Code.Names) (h15 : e.val 15 = U out) :
    (∀ r, (if out = 0#32 then some (x &&& 18446744073709542255#64) else old_f_66_48.L74 x 4343#32 (out + 4343#32)) = some r →
      Gives W Ir.Code.clean Ir.Code.clean.at.ops.f_66_48 (U r) 7 [U 0#32, U x] e m) ∧
    ((if out = 0#32 then some (x &&& 18446744073709542255#64) else old_f_66_48.L74 x 4343#32 (out + 4343#32)) = none → ∀ k,
      Goes W Ir.Code.clean Ir.Code.clean.at.ops.f_66_48 k 7 [U 0#32, U x] e m) := by
  refine ⟨fun r h => ?_, fun h k => ?_⟩ <;> split at h
  · rename_i d
    subst d
    have hv := Option.some.inj h
    refine_from f_66_48_out W _ 0#32 0#32 r _ _ h15 (by decide) hv
  · refine_from f_66_48_ends W out ho x 4343#32 r h 0#32 (by words_omega) (by words_omega)
  · contradiction
  · refine_from (f_66_48_never W out ho k).1 x 0#32 h (by words_omega)

set_option maxHeartbeats 400000 in
theorem f_66_48_rounds (W : Ir.World) (w n : BitVec 32) (hn : n.ult 8#32 = true) (x : BitVec 64) (i : BitVec 32) (r : BitVec 64)
    (hr : old_f_66_48.L34 w x i n = some r) : i.ult n = true → ∀ m e, e.val 0 = U w → e.val 8 = U n →
      Gives W Ir.Code.clean Ir.Code.clean.at.ops.f_66_48 (U r) 1 [U i, U x] e m := by
  refine old_f_66_48.L34.partial_correctness w n (fun x i r => i.ult n = true → ∀ m e, e.val 0 = U w → e.val 8 = U n →
    Gives W Ir.Code.clean Ir.Code.clean.at.ops.f_66_48 (U r) 1 [U i, U x] e m) ?_ x i r hr
  intro L ih x i r h hi m e h0 h8
  words_norm at h
  refine_run [1] 12
  refine_cases c <;> words_norm at c h <;> simp only [c, ite_true, Bool.false_eq_true, ite_false] at h <;> split at h
  · rename_i d
    subst d
    have hq : (i + 1#32).ult (i + 1#32) = false := by words_omega
    refine_run [7] 5
    refine_from (f_66_48_tail W _ (f_66_48_small w _ hn) _ _ _ rfl).1 r h
  · refine_from ih _ _ _ h (by words_omega)
  · rename_i d
    subst d
    have hq : (i + 1#32).ult (i + 1#32) = false := by words_omega
    refine_run [7] 5
    refine_from (f_66_48_tail W _ (f_66_48_small w _ hn) _ _ _ rfl).1 r h
  · refine_from ih _ _ _ h (by words_omega)

set_option maxHeartbeats 400000 in
theorem f_66_48_rounds_never (W : Ir.World) (w n : BitVec 32) (hn : n.ult 8#32 = true) (k : Nat) : ∀ x i,
    old_f_66_48.L34 w x i n = none → i.ult n = true → ∀ m e, e.val 0 = U w → e.val 8 = U n →
      Goes W Ir.Code.clean Ir.Code.clean.at.ops.f_66_48 k 1 [U i, U x] e m := by
  induction k with
  | zero => intro x i h hi m e h0 h8; refine_out
  | succ k ih =>
    intro x i h hi m e h0 h8
    rw [old_f_66_48.L34] at h
    words_norm at h
    refine_goes [1] 12
    refine_cases c <;> words_norm at c h <;> simp only [c, ite_true, Bool.false_eq_true, ite_false] at h <;> split at h
    · rename_i d
      subst d
      have hq : (i + 1#32).ult (i + 1#32) = false := by words_omega
      refine_goes_on [7] 5
      refine_from (f_66_48_tail W _ (f_66_48_small w _ hn) _ _ _ rfl).2 h _
    · refine_from ih _ _ h (by words_omega)
    · rename_i d
      subst d
      have hq : (i + 1#32).ult (i + 1#32) = false := by words_omega
      refine_goes_on [7] 5
      refine_from (f_66_48_tail W _ (f_66_48_small w _ hn) _ _ _ rfl).2 h _
    · refine_from ih _ _ h (by words_omega)

set_option maxHeartbeats 400000 in
refine_port old_f_66_48 := Ir.Code.clean.at.ops.f_66_48 (w0 : u32) : u64 by
  have hn := f_66_48_small ((3651#32 - w0) ^^^ (w0 <<< 2)) 7#32 (by decide)
  have hc : (3651#32 - w0 ^^^ w0 <<< 2) &&& 7#32 = (3651#32 - w0 ^^^ w0 * 4#32) &&& 7#32 := by words
  refine_both r h <;> rw [old_f_66_48] at h <;> words_norm at h hn
  · refine_start [1] 5
    rw [hc]
    split at h
    · rename_i d
      rw [d]
      refine_run [7] 5
      refine_from f_66_48_out W _ 0#32 (w0 &&& 0#32) r _ _ rfl (by rw [BitVec.and_zero]; decide) (Option.some.inj h)
    · refine_from f_66_48_rounds W w0 _ hn _ _ r h (by words_omega)
  · refine_endless
    refine_goes_on [1] 5
    split at h
    · contradiction
    · refine_from f_66_48_rounds_never W w0 _ hn _ _ _ h (by words_omega)

#print axioms old_f_66_48.port_joined
