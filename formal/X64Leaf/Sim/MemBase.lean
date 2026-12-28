import X64Leaf.Sym.Mem
import X64Leaf.Shared

set_option autoImplicit false

namespace X64Leaf

open X64 (MemFn Width)
open A64Leaf (SymExpr SymEnv evalSymExpr evalSymBin evalSymUn simpConst applyMemWrite readMemFromFn zextBv sextBv
  Span)

theorem mwOf_bytes (wd : Width) : (mwOf wd).bytes = wd.bytes := by cases wd <;> rfl

theorem bytes_le (wd : Width) : wd.bytes ≤ 8 := by cases wd <;> decide

theorem bytes_pos (wd : Width) : 0 < wd.bytes := by cases wd <;> decide

theorem storeRaw_eq (m : MemFn) (wd : Width) (a v : BitVec 64) :
    X64.storeRaw m wd a v = applyMemWrite m (mwOf wd) a v := by cases wd <;> rfl

theorem trunc_eq_zext (wd : Width) (v : BitVec 64) : X64.trunc wd v = zextBv wd.bits v := by
  cases wd <;> simp [X64.trunc, zextBv, Width.bits]

theorem sext_eq_sext (wd : Width) (v : BitVec 64) : X64.sext wd v = sextBv wd.bits v := by
  cases wd <;> simp [X64.sext, sextBv, Width.bits]

theorem trunc_getLsbD (wd : Width) (v : BitVec 64) (i : Nat) :
    (X64.trunc wd v).getLsbD i = (decide (i < wd.bits) && v.getLsbD i) := by
  by_cases h : i < 64
  · cases wd <;> simp only [X64.trunc, Width.bits, BitVec.getLsbD_setWidth, h, decide_true, Bool.true_and] <;> rfl
  · have h0 : v.getLsbD i = false := BitVec.getLsbD_of_ge v i (by omega)
    have h1 : (X64.trunc wd v).getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
    rw [h0, h1, Bool.and_false]

theorem trunc_eq_of_low {wd : Width} {a b : BitVec 64}
    (h : ∀ i, i < wd.bits → a.getLsbD i = b.getLsbD i) : X64.trunc wd a = X64.trunc wd b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [trunc_getLsbD, trunc_getLsbD]
  by_cases hi : i < wd.bits
  · rw [h i hi]
  · simp [hi]

theorem low_of_trunc_eq {wd : Width} {a b : BitVec 64} (h : X64.trunc wd a = X64.trunc wd b) (i : Nat)
    (hi : i < wd.bits) : a.getLsbD i = b.getLsbD i := by
  have := congrArg (·.getLsbD i) h
  simpa [trunc_getLsbD, hi] using this

theorem trunc_trunc (wd : Width) (v : BitVec 64) : X64.trunc wd (X64.trunc wd v) = X64.trunc wd v :=
  trunc_eq_of_low fun i hi => by rw [trunc_getLsbD]; simp [hi]

theorem setWidth_of_low {k : Nat} {a b : BitVec 64} (h : ∀ i, i < k → a.getLsbD i = b.getLsbD i) :
    a.setWidth k = b.setWidth k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, h i hi]

theorem sext_of_trunc {wd : Width} {a b : BitVec 64} (h : X64.trunc wd a = X64.trunc wd b) :
    X64.sext wd a = X64.sext wd b := by
  have hl := low_of_trunc_eq h
  cases wd <;> simp only [X64.sext]
  case q => exact h
  case b => rw [setWidth_of_low (k := 8) hl]
  case w => rw [setWidth_of_low (k := 16) hl]
  case d => rw [setWidth_of_low (k := 32) hl]

theorem merge_of_trunc {wd : Width} {old a b : BitVec 64} (h : X64.trunc wd a = X64.trunc wd b) :
    X64.merge wd old a = X64.merge wd old b := by
  cases wd <;> simp only [X64.merge]
  case q => exact h
  all_goals rw [h]

theorem apply_of_trunc {wd : Width} {a b : BitVec 64} (m : MemFn) (p : BitVec 64)
    (h : X64.trunc wd a = X64.trunc wd b) :
    applyMemWrite m (mwOf wd) p a = applyMemWrite m (mwOf wd) p b := by
  have hl := low_of_trunc_eq h
  cases wd <;> simp only [mwOf, applyMemWrite]
  case q => change a = b at h; rw [h]
  case b => rw [setWidth_of_low (k := 8) hl]
  case w => rw [setWidth_of_low (k := 16) hl]
  case d => rw [setWidth_of_low (k := 32) hl]

theorem load_eq_read (m : MemFn) (wd : Width) (a : BitVec 64) :
    X64.load m wd a = readMemFromFn m (mwOf wd) false .x a := by
  cases wd <;> rfl

theorem load_congr {m m' : MemFn} {wd : Width} {a : BitVec 64}
    (h : ∀ j : Nat, j < wd.bytes → m (a + BitVec.ofNat 64 j) = m' (a + BitVec.ofNat 64 j)) :
    X64.load m wd a = X64.load m' wd a := by
  rw [load_eq_read, load_eq_read,
    A64Leaf.readMemFromFn_eq_readMem { A64.State.empty with mem := m } m _ _ _ _ (fun _ _ => rfl),
    A64Leaf.readMemFromFn_eq_readMem { A64.State.empty with mem := m } m' _ _ _ _
      (fun j hj => h j (by rw [← mwOf_bytes]; exact hj))]

theorem load_write_same (m : MemFn) (wd : Width) (a v : BitVec 64) :
    X64.load (applyMemWrite m (mwOf wd) a v) wd a = some (X64.trunc wd v) := by
  rw [load_eq_read, A64Leaf.readMemFromFn_eq_readMem (A64.writeMem { A64.State.empty with mem := m } (mwOf wd) a v)
    (applyMemWrite m (mwOf wd) a v) _ _ _ _ (fun _ _ => by rw [A64Leaf.writeMem_mem_eq])]
  rw [A64Leaf.readMem_writeMem_same _ _ _ _ false .x (fun _ => rfl)]
  cases wd <;> simp [evalSymUn, A64.State.maskWidth, zextBv, X64.trunc, mwOf, A64.MemWidth.bytes]

theorem load_of_bytes {m : MemFn} {wd : Width} {a v : BitVec 64}
    (h : ∀ j : Nat, j < wd.bytes → m (a + BitVec.ofNat 64 j) = some ((v >>> (8 * j)).setWidth 8)) :
    X64.load m wd a = some (X64.trunc wd v) := by
  rw [← load_write_same m wd a v]
  refine load_congr fun j hj => ?_
  rw [h j hj, A64Leaf.applyMemWrite_byte_at _ _ _ _ _ (by rw [mwOf_bytes]; exact hj)]

theorem load_some {m : MemFn} {wd : Width} {a : BitVec 64}
    (h : ∀ j : Nat, j < wd.bytes → ∃ b : BitVec 8, m (a + BitVec.ofNat 64 j) = some b) :
    ∃ v, X64.load m wd a = some v ∧ X64.trunc wd v = v := by
  have h0 := h 0 (bytes_pos wd)
  obtain ⟨b0, h0⟩ := h0
  rw [BitVec.add_zero] at h0
  cases wd with
  | b => exact ⟨b0.setWidth 64, by simp [X64.load, h0], by simp [X64.trunc]⟩
  | w =>
    obtain ⟨b1, h1⟩ := h 1 (by decide)
    refine ⟨((b1.setWidth 16 <<< 8) ||| b0.setWidth 16).setWidth 64, ?_, by simp [X64.trunc]⟩
    simp [X64.load, X64.load16, h0, h1]
  | d =>
    obtain ⟨b1, h1⟩ := h 1 (by decide)
    obtain ⟨b2, h2⟩ := h 2 (by decide)
    obtain ⟨b3, h3⟩ := h 3 (by decide)
    refine ⟨((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) |||
        (b1.setWidth 32 <<< 8) ||| b0.setWidth 32).setWidth 64, ?_, by simp [X64.trunc]⟩
    simp [X64.load, X64.load32, h0, h1, h2, h3]
  | q =>
    obtain ⟨b1, h1⟩ := h 1 (by decide)
    obtain ⟨b2, h2⟩ := h 2 (by decide)
    obtain ⟨b3, h3⟩ := h 3 (by decide)
    obtain ⟨b4, h4⟩ := h 4 (by decide)
    obtain ⟨b5, h5⟩ := h 5 (by decide)
    obtain ⟨b6, h6⟩ := h 6 (by decide)
    obtain ⟨b7, h7⟩ := h 7 (by decide)
    have e5 : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
    have e6 : a + 4#64 + 2#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
    have e7 : a + 4#64 + 3#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
    simp only [X64.load, X64.load64, X64.load32, X64.trunc, e5, e6, e7, h0, h1, h2, h3, h4, h5, h6, h7,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, and_true]
    exact ⟨_, rfl⟩

theorem mapped_iff {m : MemFn} {a : BitVec 64} {n : Nat} :
    X64.mapped m a n = true ↔ ∀ j : Nat, j < n → ∃ b : BitVec 8, m (a + BitVec.ofNat 64 j) = some b := by
  simp only [X64.mapped, List.all_eq_true, List.mem_range, Option.isSome_iff_exists]

theorem apply_at_congr {m m' : MemFn} (mw : A64.MemWidth) (a v : BitVec 64) {x : BitVec 64} (h : m x = m' x) :
    applyMemWrite m mw a v x = applyMemWrite m' mw a v x := by
  cases mw <;> simp only [applyMemWrite, A64Leaf.applyByteAt, h]

theorem apply_mapped {m : MemFn} (mw : A64.MemWidth) (a v : BitVec 64) {x : BitVec 64}
    (h : ∃ b : BitVec 8, m x = some b) : ∃ b : BitVec 8, applyMemWrite m mw a v x = some b := by
  by_cases hx : ∃ j : Nat, j < mw.bytes ∧ x = a + BitVec.ofNat 64 j
  · obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨_, A64Leaf.applyMemWrite_byte_at _ _ _ _ _ hj⟩
  · rw [A64Leaf.applyMemWrite_byte_other _ _ _ _ _ (fun j hj he => hx ⟨j, hj, he⟩)]
    exact h

theorem ofNat_add_sub {a : BitVec 64} {j k : Nat} : a + BitVec.ofNat 64 j + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (j + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem lowZero_bit {k : Nat} {v : BitVec 64} (h : lowZero k v = true) (i : Nat) (hi : i < k) : v.getLsbD i = false := by
  simp only [lowZero, beq_iff_eq] at h
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have h1 := (Nat.testBit_mod_two_pow v.toNat k i)
  rw [h] at h1
  simp only [Nat.zero_testBit, hi, decide_true, Bool.true_and] at h1
  rw [← Nat.testBit_eq_decide_div_mod_eq]
  exact h1.symm

theorem lowZeroE_bit {ρ : SymEnv} {k : Nat} {e : SymExpr} (h : lowZeroE k e = true) (i : Nat) (hi : i < k) :
    (evalSymExpr ρ e).getLsbD i = false := by
  unfold lowZeroE at h
  split at h
  · exact lowZero_bit h i hi
  · simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.getLsbD_and, lowZero_bit h i hi, Bool.and_false]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.getLsbD_shiftLeft]
    rw [Nat.mod_eq_of_lt h.2]
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq, decide_eq_false_iff_not]
    exact .inl (.inr (Nat.lt_of_lt_of_le hi h.1))
  · cases h

theorem load16_def (m : MemFn) (p : BitVec 64) (signed : Bool) (wd : A64.Width) :
    readMemFromFn m .h signed wd p = (X64.load16 m p).map
      (fun v => if signed then A64.State.maskWidth wd (v.signExtend 64) else v.setWidth 64) := rfl

theorem load32_def (m : MemFn) (p : BitVec 64) (signed : Bool) (wd : A64.Width) :
    readMemFromFn m .w signed wd p = (X64.load32 m p).map
      (fun v => if signed then A64.State.maskWidth wd (v.signExtend 64) else v.setWidth 64) := rfl

theorem load8_def (m : MemFn) (p : BitVec 64) (signed : Bool) (wd : A64.Width) :
    readMemFromFn m .b signed wd p = (m p).map
      (fun v => if signed then A64.State.maskWidth wd (v.signExtend 64) else v.setWidth 64) := rfl

theorem mask_low {wd : A64.Width} {v : BitVec 64} {i : Nat} (hi : i < 32) :
    (A64.State.maskWidth wd v).getLsbD i = v.getLsbD i := by
  cases wd
  · simp [A64.State.maskWidth, hi, show i < 64 by omega]
  · rfl

theorem ext_low {n : Nat} (hn : n ≤ 32) (signed : Bool) (wd : A64.Width) (o : Option (BitVec n)) (i : Nat) (hi : i < n) :
    ((o.map (fun v => if signed then A64.State.maskWidth wd (v.signExtend 64) else v.setWidth 64)).getD 0#64).getLsbD i =
      ((o.map (fun v => v.setWidth 64)).getD 0#64).getLsbD i := by
  cases o with
  | none => rfl
  | some v =>
    cases signed
    · rfl
    · simp only [Option.map_some, Option.getD_some, ite_true]
      rw [mask_low (by omega), BitVec.getLsbD_signExtend]
      simp [hi, show i < 64 by omega]

theorem plainLoad_low (ρ : SymEnv) (id : Nat) (mw : A64.MemWidth) (s : Bool) (wd : A64.Width) (addr : SymExpr)
    (i : Nat) (hi : i < 8 * mw.bytes) :
    (evalSymExpr ρ (plainLoad id mw addr)).getLsbD i = (evalSymExpr ρ (.load id mw s wd addr)).getLsbD i := by
  cases mw with
  | x => rfl
  | b =>
    simp only [plainLoad, evalSymExpr, load8_def]
    exact (ext_low (n := 8) (by decide) s wd _ i hi).symm
  | h =>
    simp only [plainLoad, evalSymExpr, load16_def]
    exact (ext_low (n := 16) (by decide) s wd _ i hi).symm
  | w =>
    simp only [plainLoad, evalSymExpr, load32_def]
    exact (ext_low (n := 32) (by decide) s wd _ i hi).symm

theorem ext_lt {n k : Nat} (hk : n ≤ k) (o : Option (BitVec n)) :
    ((o.map (fun v => v.setWidth 64)).getD 0#64).toNat < 2 ^ k := by
  cases o with
  | none => exact Nat.two_pow_pos k
  | some v =>
    simp only [Option.map_some, Option.getD_some, BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hk))

theorem load_lt (ρ : SymEnv) (id : Nat) (mw : A64.MemWidth) (wd : A64.Width) (addr : SymExpr) (k : Nat)
    (hk : 8 * mw.bytes ≤ k) : (evalSymExpr ρ (.load id mw false wd addr)).toNat < 2 ^ k := by
  cases mw with
  | x => exact Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) hk)
  | b => simp only [evalSymExpr, load8_def]; exact ext_lt (n := 8) hk _
  | h => simp only [evalSymExpr, load16_def]; exact ext_lt (n := 16) hk _
  | w => simp only [evalSymExpr, load32_def]; exact ext_lt (n := 32) hk _

theorem lowE_bit (ρ : SymEnv) (k : Nat) (e : SymExpr) (i : Nat) (hi : i < k) :
    (evalSymExpr ρ (lowE k e)).getLsbD i = (evalSymExpr ρ e).getLsbD i := by
  fun_induction lowE k e with
  | case1 a b h ih =>
    rw [ih]
    simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.getLsbD_or, lowZeroE_bit h i hi, Bool.false_or]
  | case2 a b _ h ih =>
    rw [ih]
    simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.getLsbD_or, lowZeroE_bit h i hi, Bool.or_false]
  | case3 => rfl
  | case4 j e h ih =>
    rw [ih]
    simp only [evalSymExpr, evalSymUn, A64.State.maskWidth, zextBv]
    split
    · rfl
    · simp [show i < 64 by omega, show i < j by omega]
  | case5 => rfl
  | case6 j e h ih =>
    rw [ih]
    simp only [evalSymExpr, evalSymUn, A64.State.maskWidth, sextBv]
    split
    · rfl
    · rw [BitVec.getLsbD_signExtend]
      simp [show i < 64 by omega, show i < j by omega]
  | case7 => rfl
  | case8 id mw s wd addr h => exact plainLoad_low ρ id mw s wd addr i (by omega)
  | case9 => rfl
  | case10 => rfl

theorem fitsE_lt {ρ : SymEnv} {k : Nat} {e : SymExpr} (h : fitsE k e = true) : (evalSymExpr ρ e).toNat < 2 ^ k := by
  fun_induction fitsE k e with
  | case1 v => simp only [evalSymExpr]; simpa using h
  | case2 c t f ih1 ih2 =>
    simp only [Bool.and_eq_true] at h
    simp only [evalSymExpr]
    split
    · exact ih1 h.1
    · exact ih2 h.2
  | case3 j e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [evalSymExpr, evalSymUn, A64.State.maskWidth, zextBv, show ¬ j ≥ 64 by omega, ite_false,
      BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _)
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos j)) (Nat.pow_le_pow_right (by omega) h.1))
  | case4 _ mw _ _ => exact load_lt ρ _ mw _ _ k (by simpa using h)
  | case5 => cases h

theorem high_zero {k : Nat} {v : BitVec 64} (h : v.toNat < 2 ^ k) (i : Nat) (hi : k ≤ i) : v.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hi))

theorem trunc_of_fits {wd : Width} {v : BitVec 64} (h : v.toNat < 2 ^ wd.bits) : X64.trunc wd v = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [trunc_getLsbD]
  by_cases hi : i < wd.bits
  · simp [hi]
  · simp [hi, high_zero h i (by omega)]

theorem sext_of_fits {wd : Width} {v : BitVec 64} (h : v.toNat < 2 ^ (wd.bits - 1)) : X64.sext wd v = v := by
  have key : ∀ k : Nat, 0 < k → k ≤ 32 → v.toNat < 2 ^ (k - 1) → (v.setWidth k).signExtend 64 = v := by
    intro k h0 hk hv
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_signExtend]
    by_cases hik : i < k
    · simp [hik, hi]
    · have hm : (v.setWidth k).msb = false := by
        rw [BitVec.msb_eq_getLsbD_last]
        simp [high_zero hv (k - 1) (by omega)]
      simp [hik, hm, high_zero hv i (by omega)]
  cases wd <;> simp only [X64.sext]
  · exact key 8 (by omega) (by omega) h
  · exact key 16 (by omega) (by omega) h
  · exact key 32 (by omega) (by omega) h

theorem bits_le (wd : Width) : wd.bits ≤ 64 := by cases wd <;> decide

theorem trunc_lowE (ρ : SymEnv) (wd : Width) (e : SymExpr) :
    X64.trunc wd (evalSymExpr ρ (lowE wd.bits (simpConst e))) = X64.trunc wd (evalSymExpr ρ e) :=
  trunc_eq_of_low fun i hi => by rw [lowE_bit ρ _ _ i hi, A64Leaf.eval_simpConst]

theorem eval_narrowE (ρ : SymEnv) (wd : Width) (e : SymExpr) :
    evalSymExpr ρ (narrowE wd e) = X64.trunc wd (evalSymExpr ρ e) := by
  have key : evalSymExpr ρ (if fitsE wd.bits (lowE wd.bits (simpConst e)) then lowE wd.bits (simpConst e)
      else simpConst (zextE wd (lowE wd.bits (simpConst e)))) = X64.trunc wd (evalSymExpr ρ e) := by
    rw [← trunc_lowE]
    split
    · rename_i h; exact (trunc_of_fits (fitsE_lt h)).symm
    · rw [A64Leaf.eval_simpConst, eval_zextE]
  cases wd with
  | q => exact A64Leaf.eval_simpConst ρ e
  | b => exact key
  | w => exact key
  | d => exact key

theorem sign_ext_map {n : Nat} (hn : n ≤ 64) (o : Option (BitVec n)) :
    (o.map (fun v => v.signExtend 64)).getD 0#64 =
      (((o.map (fun v => v.setWidth 64)).getD 0#64).setWidth n).signExtend 64 := by
  cases o with
  | none =>
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [BitVec.getLsbD_signExtend]
  | some v => simp [hn]

theorem signLoad_eval {ρ : SymEnv} {wd : Width} {e y : SymExpr} (h : signLoad wd.bits e = some y) :
    evalSymExpr ρ y = X64.sext wd (evalSymExpr ρ e) := by
  unfold signLoad at h
  split at h
  · rename_i id mw _ addr
    split at h
    · rename_i hb
      cases h
      cases wd <;> cases mw <;> simp only [Width.bits, A64.MemWidth.bytes] at hb <;> first | omega | skip
      · simp only [evalSymExpr, load8_def, X64.sext]; exact sign_ext_map (by omega) _
      · simp only [evalSymExpr, load16_def, X64.sext]; exact sign_ext_map (by omega) _
      · simp only [evalSymExpr, load32_def, X64.sext]; exact sign_ext_map (by omega) _
      · rfl
    · cases h
  · cases h

theorem eval_widenE (ρ : SymEnv) (wd : Width) (e : SymExpr) :
    evalSymExpr ρ (widenE wd e) = X64.sext wd (evalSymExpr ρ e) := by
  have key : evalSymExpr ρ (if fitsE (wd.bits - 1) (lowE wd.bits (simpConst e)) then lowE wd.bits (simpConst e)
      else
        match signLoad wd.bits (lowE wd.bits (simpConst e)) with
        | some y => y
        | none => simpConst (sextE wd (lowE wd.bits (simpConst e)))) = X64.sext wd (evalSymExpr ρ e) := by
    rw [← sext_of_trunc (trunc_lowE ρ wd e)]
    split
    · rename_i h; exact (sext_of_fits (fitsE_lt h)).symm
    · split
      · rename_i y hy; exact signLoad_eval hy
      · rw [A64Leaf.eval_simpConst, eval_sextE]
  cases wd with
  | q => exact A64Leaf.eval_simpConst ρ e
  | b => exact key
  | w => exact key
  | d => exact key

theorem eval_extNorm (ρ : SymEnv) (op : A64Leaf.SymUn) (wd : A64.Width) (e : SymExpr) :
    evalSymExpr ρ (extNorm op wd e) = evalSymUn op wd (evalSymExpr ρ e) := by
  unfold extNorm
  split
  · rw [eval_narrowE]; rfl
  · rw [eval_narrowE]; rfl
  · rw [eval_narrowE]; rfl
  · rw [eval_widenE]; rfl
  · rw [eval_widenE]; rfl
  · rw [eval_widenE]; rfl
  · rfl

theorem eval_loadNorm (ρ : SymEnv) (id : Nat) (mw : A64.MemWidth) (s : Bool) (wd : A64.Width) (addr : SymExpr) :
    evalSymExpr ρ (loadNorm id mw s wd addr) = evalSymExpr ρ (.load id mw s wd addr) := by
  cases mw <;> cases s <;> rfl

theorem eval_slotE (ρ : SymEnv) (rel : Int) :
    evalSymExpr ρ (slotE rel) = ρ.vars entryVar + BitVec.ofInt 64 rel := by
  unfold slotE
  rw [A64Leaf.eval_simpConst]
  rfl

theorem eval_cutE (ρ : SymEnv) (sh : Nat) (hsh : sh < 8) (wd : Width) (e : SymExpr) :
    evalSymExpr ρ (cutE sh wd e) = X64.trunc wd (evalSymExpr ρ e >>> (8 * sh)) := by
  unfold cutE
  split
  · rename_i h; subst h; rw [eval_narrowE]; simp
  · rw [eval_narrowE]
    have : (BitVec.ofNat 64 (8 * sh)).toNat % 64 = 8 * sh := by rw [BitVec.toNat_ofNat]; omega
    simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, this]

theorem frameOff_eval {ρ : SymEnv} {e : SymExpr} {d : Int} (h : frameOff e = some d) :
    evalSymExpr ρ e = ρ.vars entryVar + BitVec.ofInt 64 d := A64Leaf.isConstSpDelta_eval_eq h

theorem frameOff_range {e : SymExpr} {d : Int} (h : frameOff e = some d) : -(2 ^ 63) ≤ d ∧ d ≤ 2 ^ 63 := by
  have hr : ∀ c : BitVec 64, -(2 ^ 63) ≤ c.toInt ∧ c.toInt < 2 ^ 63 := fun c => by
    have h1 := BitVec.toInt_lt (x := c)
    have h2 := BitVec.le_toInt (x := c)
    exact ⟨by simpa using h2, by simpa using h1⟩
  unfold frameOff A64Leaf.isConstSpDelta at h
  split at h
  · split at h
    · cases h; omega
    · cases h
  · rename_i c _
    split at h
    · cases h; have := hr c; omega
    · cases h
  · rename_i c _
    split at h
    · cases h; have := hr c; omega
    · cases h
  · cases h

theorem at_toNat {L : Layout} {c : A64Leaf.Code} (h : L.Ok c) {rel : Int} (h1 : L.frame.low ≤ rel) (h2 : rel < L.frame.high) :
    ((L.at rel).toNat : Int) = (L.entrySp.toNat : Int) + rel := by
  have hb := h.base
  have ht := h.top
  simp only [Frame.low] at h1
  simp only [Frame.high] at h2
  simp only [Layout.at, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

theorem at_rel_of_contains {L : Layout} {c : A64Leaf.Code} (h : L.Ok c) {rel : Int} {n : Nat} (hn : 0 < n)
    (hr : -(2 ^ 63) ≤ rel ∧ rel ≤ 2 ^ 63) (hc : L.frameSpan.contains (L.at rel) n = true) :
    L.frame.low ≤ rel ∧ rel + (n : Int) ≤ L.frame.high ∧ L.frame.clear rel n = true := by
  have hb := h.base
  have ht := h.top
  have hs := h.size
  have hl := (frame_ok_locals h.frame).2
  simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hap := hc.2.2
  simp only [Frame.bytes] at hs
  have hi := frame_ok_inn h.frame
  simp only [Frame.high]
  simp only [Layout.at, BitVec.toNat_add, BitVec.toNat_ofInt] at hc
  have h1 : L.frame.low ≤ rel := by simp only [Frame.low]; omega
  have h2 : rel + (n : Int) ≤ ((8 + L.frame.inn : Nat) : Int) := by omega
  refine ⟨h1, h2, ?_⟩
  have hg := at_toNat h h1 (by simp only [Frame.high]; omega)
  rw [h.holes] at hap
  refine A64Leaf.Holes.apart_move hap ?_
  simp only [Frame.low] at h1 ⊢
  omega

theorem at_contains {L : Layout} {c : A64Leaf.Code} (h : L.Ok c) {rel : Int} {n : Nat} (hn : 0 < n)
    (h1 : L.frame.low ≤ rel) (h2 : rel + (n : Int) ≤ L.frame.high) (h3 : L.frame.clear rel n = true) : L.frameSpan.contains (L.at rel) n = true := by
  have hb := h.base
  have ht := h.top
  have hs := h.size
  have ha := at_toNat h h1 (by omega)
  simp only [Frame.bytes] at hs
  simp only [Frame.high] at h2
  simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Frame.low] at h1
    omega
  · omega
  · rw [h.holes]
    refine A64Leaf.Holes.apart_move h3 ?_
    simp only [Frame.low] at h1 ⊢
    omega

theorem at_add (L : Layout) (rel : Int) (j : Nat) : L.at rel + BitVec.ofNat 64 j = L.at (rel + (j : Int)) := by
  simp only [Layout.at]
  rw [BitVec.add_assoc, BitVec.ofInt_add]
  rfl

theorem at_inj {L : Layout} {c : A64Leaf.Code} (h : L.Ok c) {r1 r2 : Int} (h1 : L.frame.low ≤ r1) (h1' : r1 < L.frame.high)
    (h2 : L.frame.low ≤ r2) (h2' : r2 < L.frame.high) (he : L.at r1 = L.at r2) : r1 = r2 := by
  have a1 := at_toNat h h1 h1'
  have a2 := at_toNat h h2 h2'
  rw [he] at a1
  omega

theorem contains_byte {s : Span} {a : BitVec 64} {n j : Nat} (h : s.contains a n = true) (hj : j < n) :
    s.contains (a + BitVec.ofNat 64 j) 1 = true := Span.contains_byte h hj

theorem code_not_frame {L : Layout} {c : A64Leaf.Code} (h : L.Ok c) {i : Nat} (hi : i < c.size) :
    L.frameSpan.contains (c.base + BitVec.ofNat 64 i) 1 = false := by
  have hd := h.codeFrame
  have hf := h.codeFits
  rw [h.code] at hd hf
  simp only [Span.fits64, decide_eq_true_eq] at hf
  rw [Bool.eq_false_iff]
  intro hc
  refine absurd rfl (A64Leaf.span_disjoint_ne hd (Span.contains_byte (n := c.size) ?_ hi) hc)
  simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, hf, rfl⟩

theorem in_frame_offset {s : Span} {x : BitVec 64} (h : s.contains x 1 = true) :
    ∃ i : Nat, i < s.size ∧ x = s.base + BitVec.ofNat 64 i := by
  simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨x.toNat - s.base.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end X64Leaf
