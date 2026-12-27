import A64Run.Lift

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def zx : (w : Width) → BitVec w.bits → BitVec 64
  | .w, v => v.setWidth 64
  | .x, v => v

@[simp] theorem of64_zx (w : Width) (v : BitVec w.bits) : of64 w (zx w v) = v := by
  cases w
  · have h (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
      apply BitVec.eq_of_toNat_eq
      have := v.isLt
      simp only [BitVec.toNat_setWidth]
      omega
    exact h v
  · rfl

theorem maskWidth_eq (w : Width) (v : BitVec 64) : State.maskWidth w v = zx w (of64 w v) := by
  cases w <;> rfl

@[simp] theorem mask_zx (w : Width) (v : BitVec w.bits) : State.maskWidth w (zx w v) = zx w v := by
  rw [maskWidth_eq, of64_zx]

theorem of64_add (w : Width) (a b : BitVec 64) : of64 w (a + b) = of64 w a + of64 w b := by
  cases w
  · exact BitVec.setWidth_add a b (by decide)
  · rfl

theorem of64_mul (w : Width) (a b : BitVec 64) : of64 w (a * b) = of64 w a * of64 w b := by
  cases w
  · exact BitVec.setWidth_mul a b (by decide)
  · rfl

theorem of64_sub (w : Width) (a b : BitVec 64) : of64 w (a - b) = of64 w a - of64 w b := by
  cases w
  · show (a - b).setWidth 32 = a.setWidth 32 - b.setWidth 32
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
    omega
  · rfl

theorem of64_and (w : Width) (a b : BitVec 64) : of64 w (a &&& b) = of64 w a &&& of64 w b := by
  cases w
  · exact BitVec.setWidth_and
  · rfl

theorem of64_or (w : Width) (a b : BitVec 64) : of64 w (a ||| b) = of64 w a ||| of64 w b := by
  cases w
  · exact BitVec.setWidth_or
  · rfl

theorem of64_xor (w : Width) (a b : BitVec 64) : of64 w (a ^^^ b) = of64 w a ^^^ of64 w b := by
  cases w
  · exact BitVec.setWidth_xor
  · rfl

theorem of64_not (w : Width) (a : BitVec 64) : of64 w (~~~a) = ~~~(of64 w a) := by
  cases w
  · exact BitVec.setWidth_not (by decide)
  · rfl

theorem of64_lit (w : Width) (n : Nat) : of64 w (BitVec.ofNat 64 n) = BitVec.ofNat w.bits n := by
  cases w
  · apply BitVec.eq_of_toNat_eq
    simp only [of64, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  · rfl

theorem lit_toNat (w : Width) (v : BitVec 64) : BitVec.ofNat w.bits v.toNat = of64 w v := by
  rw [← of64_lit, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lit_mask (w : Width) (v : BitVec 64) : BitVec.ofNat w.bits (State.maskWidth w v).toNat = of64 w v := by
  rw [lit_toNat, maskWidth_eq, of64_zx]

theorem zx_toNat (w : Width) (v : BitVec w.bits) : (zx w v).toNat = v.toNat := by
  cases w
  · simp only [zx, BitVec.toNat_setWidth]
    have := v.isLt
    simp only [Width.bits] at *
    omega
  · rfl

theorem zx_inj (w : Width) (a b : BitVec w.bits) (h : zx w a = zx w b) : a = b := by
  rw [← of64_zx w a, h, of64_zx]

theorem gpr_ge (s : State) (r : Nat) (h : ¬ r < 31) : gpr s r = 0#64 := by
  simp [gpr, h]

theorem reg31 (r : Reg) : r = 31#5 ↔ ¬ r.toNat < 31 := by
  constructor
  · rintro rfl; decide
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := r.isLt
    simp
    omega

theorem readGpr_eq (s : State) (r : Reg) (w : Width) : s.readGpr r w = zx w (of64 w (gpr s r.toNat)) := by
  unfold State.readGpr gpr
  split
  · exact maskWidth_eq w _
  · cases w <;> rfl

theorem readGprSp_eq (s : State) (r : Reg) (w : Width) (h : r ≠ 31#5) : s.readGprSp r w = s.readGpr r w := by
  have h' : r.toNat < 31 := by
    apply Classical.byContradiction
    intro c
    exact h ((reg31 r).2 c)
  simp [State.readGprSp, State.readGpr, h']

theorem writeGprSp_eq (s : State) (r : Reg) (w : Width) (v : BitVec 64) (h : r ≠ 31#5) :
    s.writeGprSp r w v = s.writeGpr r w v := by
  have h' : r.toNat < 31 := by
    apply Classical.byContradiction
    intro c
    exact h ((reg31 r).2 c)
  simp [State.writeGprSp, State.writeGpr, h']

theorem gpr_write (s : State) (r : Reg) (w : Width) (v : BitVec 64) (k : Nat) :
    gpr (s.writeGpr r w v) k = if k = r.toNat ∧ k < 31 then State.maskWidth w v else gpr s k := by
  unfold State.writeGpr gpr
  by_cases hk : k < 31
  · by_cases hr : r.toNat < 31
    · by_cases e : k = r.toNat <;> simp [hk, hr, e]
    · have : k ≠ r.toNat := by omega
      simp [hk, hr, this]
  · simp [hk]

theorem gpr_write_self (s : State) (r : Reg) (w : Width) (v : BitVec 64) (h : r ≠ 31#5) :
    gpr (s.writeGpr r w v) r.toNat = State.maskWidth w v := by
  rw [gpr_write, ite_eq_left]
  exact ⟨rfl, Classical.byContradiction fun c => h ((reg31 r).2 c)⟩

theorem gpr_write_ne (s : State) (r : Reg) (w : Width) (v : BitVec 64) (k : Nat) (h : k ≠ r.toNat) :
    gpr (s.writeGpr r w v) k = gpr s k := by
  rw [gpr_write, ite_eq_right]
  exact fun c => h c.1

private abbrev addWC := priv_step% addWithCarry

private theorem addW (a b : BitVec 32) : addWC .w (a.setWidth 64) (b.setWidth 64) false = ((a + b).setWidth 64, addFlags a b) := by
  have h1 : (a.setWidth 64).setWidth 32 = a := of64_zx .w a
  have h2 : (b.setWidth 64).setWidth 32 = b := of64_zx .w b
  have e : BitVec.ofNat 32 (a.toNat + b.toNat + 0) = a + b := by
    apply BitVec.eq_of_toNat_eq; simp
  delta addWC
  priv_delta addWithCarry
  dsimp only
  rw [h1, h2]
  simp only [Bool.false_eq_true, ite_false, e, addFlags, Prod.mk.injEq, true_and, Nzcv.mk.injEq]
  constructor
  · rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, BitVec.uaddOverflow, decide_eq_true_eq, BitVec.toNat_add]
    have := a.isLt; have := b.isLt
    omega
  · rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq, BitVec.toInt_add, Int.bmod_def]
    have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
    split <;> omega

private theorem addX (a b : BitVec 64) : addWC .x a b false = (a + b, addFlags a b) := by
  have e : BitVec.ofNat 64 (a.toNat + b.toNat + 0) = a + b := by
    apply BitVec.eq_of_toNat_eq; simp
  delta addWC
  priv_delta addWithCarry
  dsimp only
  simp only [Bool.false_eq_true, ite_false, e, addFlags, Prod.mk.injEq, true_and, Nzcv.mk.injEq]
  constructor
  · rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, BitVec.uaddOverflow, decide_eq_true_eq, BitVec.toNat_add]
    have := a.isLt; have := b.isLt
    omega
  · rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq, BitVec.toInt_add, Int.bmod_def]
    have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
    split <;> omega

private theorem toInt_not32 (y : BitVec 32) : (~~~y).toInt = -y.toInt - 1 := by
  have hy := y.isLt
  have h1 : (~~~y).toNat + y.toNat = 2^32 - 1 := by
    rw [BitVec.toNat_not]; omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> omega

private theorem toInt_not64 (y : BitVec 64) : (~~~y).toInt = -y.toInt - 1 := by
  have hy := y.isLt
  have h1 : (~~~y).toNat + y.toNat = 2^64 - 1 := by
    rw [BitVec.toNat_not]; omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> omega

private theorem subW (a b : BitVec 32) : addWC .w (a.setWidth 64) (~~~(b.setWidth 64)) true = ((a - b).setWidth 64, subFlags a b) := by
  have h1 : (a.setWidth 64).setWidth 32 = a := of64_zx .w a
  have h2 : (~~~(b.setWidth 64)).setWidth 32 = ~~~b := by
    rw [BitVec.setWidth_not (by decide)]
    exact congrArg _ (of64_zx .w b)
  have ha := a.isLt; have hb := b.isLt
  have e : BitVec.ofNat 32 (a.toNat + (~~~b).toNat + 1) = a - b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not]
    omega
  delta addWC
  priv_delta addWithCarry
  dsimp only
  rw [h1, h2]
  simp only [ite_true, e, subFlags, Prod.mk.injEq, true_and, Nzcv.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, BitVec.ule, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_not]
    omega
  · rw [Bool.eq_iff_iff, toInt_not32]
    simp only [bne_iff_ne, BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq, BitVec.toInt_sub, Int.bmod_def]
    have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
    split <;> omega

private theorem subX (a b : BitVec 64) : addWC .x a (~~~b) true = (a - b, subFlags a b) := by
  have ha := a.isLt; have hb := b.isLt
  have e : BitVec.ofNat 64 (a.toNat + (~~~b).toNat + 1) = a - b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not]
    omega
  delta addWC
  priv_delta addWithCarry
  dsimp only
  simp only [ite_true, e, subFlags, Prod.mk.injEq, true_and, Nzcv.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, BitVec.ule, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_not]
    omega
  · rw [Bool.eq_iff_iff, toInt_not64]
    simp only [bne_iff_ne, BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq, BitVec.toInt_sub, Int.bmod_def]
    have := a.toInt_lt; have := b.toInt_lt; have := a.le_toInt; have := b.le_toInt
    split <;> omega

theorem awc_add (w : Width) (a b : BitVec w.bits) :
    (priv_step% addWithCarry) w (zx w a) (zx w b) false = (zx w (a + b), addFlags a b) := by
  cases w
  · exact addW a b
  · exact addX a b

theorem awc_sub (w : Width) (a b : BitVec w.bits) :
    (priv_step% addWithCarry) w (zx w a) (~~~(zx w b)) true = (zx w (a - b), subFlags a b) := by
  cases w
  · exact subW a b
  · exact subX a b

private theorem shiftW (o : ShiftKind) (a : BitVec 32) (k : Nat) :
    (priv_step% applyShift) .w o (a.setWidth 64) k = (if k % 32 = 0 then a else evShi o a (k % 32)).setWidth 64 := by
  have h1 : (a.setWidth 64).setWidth 32 = a := of64_zx .w a
  priv_delta applyShift
  dsimp only
  rw [h1]
  by_cases hk : k % 32 = 0
  · cases o <;> simp [hk]
  · cases o <;> simp [hk, evShi, ror]

private theorem shiftX (o : ShiftKind) (a : BitVec 64) (k : Nat) :
    (priv_step% applyShift) .x o a k = if k % 64 = 0 then a else evShi o a (k % 64) := by
  priv_delta applyShift
  dsimp only
  by_cases hk : k % 64 = 0
  · cases o <;> simp [hk]
  · cases o <;> simp [hk, evShi, ror]

theorem shift_eq (w : Width) (o : ShiftKind) (a : BitVec w.bits) (k : Nat) :
    (priv_step% applyShift) w o (zx w a) k = zx w (if k % w.bits = 0 then a else evShi o a (k % w.bits)) := by
  cases w
  · exact shiftW o a k
  · exact shiftX o a k

theorem shift_var (w : Width) (a : BitVec w.bits) (k : Nat) :
    (priv_step% applyShift) w .lsl (zx w a) k = zx w (a <<< (k % w.bits)) ∧
    (priv_step% applyShift) w .lsr (zx w a) k = zx w (a >>> (k % w.bits)) ∧
    (priv_step% applyShift) w .asr (zx w a) k = zx w (a.sshiftRight (k % w.bits)) := by
  have h (o : ShiftKind) (c : BitVec w.bits) (hc : (if k % w.bits = 0 then a else evShi o a (k % w.bits)) = c) :
      (priv_step% applyShift) w o (zx w a) k = zx w c := by rw [← hc]; exact shift_eq w o a k
  refine ⟨h .lsl _ ?_, h .lsr _ ?_, h .asr _ ?_⟩ <;> split <;> simp_all [evShi]

theorem udiv_eq (w : Width) (a b : BitVec w.bits) : (priv_step% evalUdiv) w (zx w a) (zx w b) = zx w (a / b) := by
  priv_delta evalUdiv
  dsimp only
  rw [mask_zx, mask_zx, zx_toNat, zx_toNat]
  by_cases h : b.toNat = 0
  · have : b = 0#w.bits := BitVec.eq_of_toNat_eq (by simpa using h)
    subst this
    simp
    cases w <;> rfl
  · simp only [beq_iff_eq, h, ite_false]
    rw [maskWidth_eq, of64_lit]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_udiv, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt

private theorem sdivW (a b : BitVec 32) :
    (priv_step% evalSdiv) .w (a.setWidth 64) (b.setWidth 64) = (sdiv a b).setWidth 64 := by
  have h1 : (a.setWidth 64).setWidth 32 = a := of64_zx .w a
  have h2 : (b.setWidth 64).setWidth 32 = b := of64_zx .w b
  priv_delta evalSdiv
  dsimp only
  rw [h1, h2, sdiv]
  split <;> simp

theorem sdiv_eq (w : Width) (a b : BitVec w.bits) : (priv_step% evalSdiv) w (zx w a) (zx w b) = zx w (sdiv a b) := by
  cases w
  · exact sdivW a b
  · rfl

def rorr {n : Nat} (a : BitVec n) (r : Nat) : BitVec n :=
  if r % n = 0 then a else ror a (r % n)

def bfMask (n r s : Nat) : Nat :=
  if r ≤ s then 2 ^ (s - r + 1) - 1 else (2 ^ (s + 1) - 1) * 2 ^ (n - r)

theorem bf_bits {n : Nat} (a : BitVec n) (r s i : Nat) (hr : r < n) (hs : s < n) (hi : i < n) :
    (rorr a r &&& BitVec.ofNat n (bfMask n r s)).getLsbD i =
      if r ≤ s then decide (i + r ≤ s) && a.getLsbD (i + r)
      else decide (n - r ≤ i ∧ i ≤ n - r + s) && a.getLsbD (i - (n - r)) := by
  have hm : r % n = r := Nat.mod_eq_of_lt hr
  have hrot : (rorr a r).getLsbD i = if i + r < n then a.getLsbD (i + r) else a.getLsbD (i - (n - r)) := by
    unfold rorr
    rw [hm]
    by_cases h0 : r = 0
    · subst h0
      simp [hi]
    · simp only [h0, ite_false, ror, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases h : i + r < n
      · have : i < n - r := by omega
        simp only [h, this, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, ite_true, Nat.add_comm r i]
      · have h2 : ¬ i < n - r := by omega
        have h3 : a.getLsbD (r + i) = false := BitVec.getLsbD_of_ge a (r + i) (by omega)
        simp [h, h2, h3]
  rw [BitVec.getLsbD_and, hrot, BitVec.getLsbD_ofNat]
  unfold bfMask
  by_cases h : r ≤ s
  · simp only [h, ite_true, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
    by_cases h1 : i + r ≤ s
    · have : i + r < n := by omega
      have h3 : i < s - r + 1 := by omega
      simp [h1, this, h3]
    · have h3 : ¬ i < s - r + 1 := by omega
      simp [h1, h3]
  · simp only [h, ite_false, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
    by_cases h1 : n - r ≤ i ∧ i ≤ n - r + s
    · have h2 : ¬ i + r < n := by omega
      have h3 : i - (n - r) < s + 1 := by omega
      simp [h1, h2, h3]
    · have h4 : (decide (i ≥ n - r) && decide (i - (n - r) < s + 1)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      rw [h4, decide_eq_false h1, Bool.false_and, Bool.and_false]

theorem bf_low (a b : BitVec 64) (r s : Nat) (hr : r < 64) (hs : s < 32)
    (h : ∀ i, i < 32 → a.getLsbD i = b.getLsbD i) :
    rorr a r &&& BitVec.ofNat 64 (bfMask 64 r s) = rorr b r &&& BitVec.ofNat 64 (bfMask 64 r s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bf_bits a r s i hr (by omega) hi, bf_bits b r s i hr (by omega) hi]
  split
  · by_cases h1 : i + r ≤ s
    · rw [h (i + r) (by omega)]
    · simp [h1]
  · by_cases h1 : 64 - r ≤ i ∧ i ≤ 64 - r + s
    · rw [h (i - (64 - r)) (by omega)]
    · rw [decide_eq_false h1, Bool.false_and, Bool.false_and]

theorem shE_ev (ρ : Env) (w : Width) (o : ShiftKind) (e : E) (k : Nat) :
    (shE w o e k).ev ρ w = if k % w.bits = 0 then e.ev ρ w else evShi o (e.ev ρ w) (k % w.bits) := by
  unfold shE
  split <;> rfl

theorem ubfmE_ev (ρ : Env) (w : Width) (e : E) (r s : Nat) (hr : r < w.bits) (hs : s < w.bits) :
    (ubfmE w e r s).ev ρ w = rorr (e.ev ρ w) r &&& BitVec.ofNat w.bits (bfMask w.bits r s) := by
  have hm : r % w.bits = r := Nat.mod_eq_of_lt hr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bf_bits _ r s i hr hs hi]
  have hlsr : ((shE w .lsr e r).ev ρ w).getLsbD i = (e.ev ρ w).getLsbD (i + r) := by
    rw [shE_ev, hm]
    split
    · simp [*]
    · simp [evShi, Nat.add_comm]
  unfold ubfmE
  split
  · rename_i h
    rw [hlsr]
    have h1 : r ≤ s := by omega
    simp only [h1, ite_true]
    by_cases h2 : i + r ≤ s
    · simp [h2]
    · have : (e.ev ρ w).getLsbD (i + r) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [this]
  · split
    · rename_i h1
      simp only [E.ev, evBin, BitVec.getLsbD_and, hlsr, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, hi,
        decide_true, Bool.true_and]
      have : decide (i < s - r + 1) = decide (i + r ≤ s) := by
        rw [decide_eq_decide]; omega
      rw [this, Bool.and_comm]
    · split
      · simp only [E.ev, evShi, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
        by_cases h3 : i < w.bits - r
        · have h4 : ¬ (w.bits - r ≤ i ∧ i ≤ w.bits - r + s) := by omega
          rw [decide_eq_true h3, decide_eq_false h4, Bool.not_true, Bool.false_and]
        · have h4 : (w.bits - r ≤ i ∧ i ≤ w.bits - r + s) := by omega
          rw [decide_eq_false h3, decide_eq_true h4, Bool.not_false]
      · simp only [E.ev, evShi, evBin, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, BitVec.getLsbD_and,
          BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
        by_cases h3 : i < w.bits - r
        · have h4 : ¬ (w.bits - r ≤ i ∧ i ≤ w.bits - r + s) := by omega
          rw [decide_eq_true h3, decide_eq_false h4, Bool.not_true, Bool.false_and, Bool.false_and]
        · have h7 : i - (w.bits - r) < w.bits := by omega
          by_cases h4 : i ≤ w.bits - r + s
          · have h5 : (w.bits - r ≤ i ∧ i ≤ w.bits - r + s) := by omega
            have h6 : i - (w.bits - r) < s + 1 := by omega
            rw [decide_eq_false h3, decide_eq_true h5, decide_eq_true h6, decide_eq_true h7, Bool.not_false, Bool.true_and,
              Bool.true_and, Bool.true_and, Bool.and_true]
          · have h5 : ¬ (w.bits - r ≤ i ∧ i ≤ w.bits - r + s) := by omega
            have h6 : ¬ i - (w.bits - r) < s + 1 := by omega
            rw [decide_eq_false h3, decide_eq_false h5, decide_eq_false h6, Bool.and_false, Bool.and_false, Bool.and_false,
              Bool.false_and]

end A64Run
