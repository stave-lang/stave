import A64Leaf.FrameSound

set_option autoImplicit false

namespace A64Leaf

private theorem maskWidth_w_ofNat_mod (k : Nat) (hk : k < 32) :
    (A64.State.maskWidth .w (BitVec.ofNat 64 k)).toNat % 32 = k := by
  simp only [A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem one_shift_sub_one (k : Nat) (hk : k < 64) :
    ((1#64 : BitVec 64) <<< k) - 1#64 = BitVec.ofNat 64 (2 ^ k - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  change (2 ^ 64 - 1 + 1 <<< k % 2 ^ 64) % 2 ^ 64 = (2 ^ k - 1) % 2 ^ 64
  have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt]
  omega

private theorem getLsbD_lowMask_w (k i : Nat) (hi : i < 64) :
    (A64.State.maskWidth .w (if k ≥ 64 then ~~~0#64 else (1#64 <<< k) - 1#64)).getLsbD i =
      decide (i < min k 32) := by
  simp only [A64.State.maskWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hk : k ≥ 64
  · rw [ite_eq_left hk, show min k 32 = 32 by omega, BitVec.getLsbD_not, BitVec.getLsbD_zero]
    simp [hi]
  · rw [ite_eq_right hk, one_shift_sub_one k (by omega), BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h1 : i < 32 <;> by_cases h2 : i < k <;> simp [h1, h2, hi, Nat.lt_min]

private theorem getLsbD_lowMask_x (k i : Nat) (hi : i < 64) :
    (A64.State.maskWidth .x (if k ≥ 64 then ~~~0#64 else (1#64 <<< k) - 1#64)).getLsbD i =
      decide (i < min k 64) := by
  simp only [A64.State.maskWidth]
  by_cases hk : k ≥ 64
  · rw [ite_eq_left hk, show min k 64 = 64 by omega, BitVec.getLsbD_not, BitVec.getLsbD_zero]
    simp [hi]
  · rw [ite_eq_right hk, one_shift_sub_one k (by omega), BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi, show min k 64 = k by omega]

private theorem getLsbD_lowMask (wd : A64.Width) (k i : Nat) (hi : i < 64) :
    (A64.State.maskWidth wd (if k ≥ 64 then ~~~0#64 else (1#64 <<< k) - 1#64)).getLsbD i =
      decide (i < min k wd.bits) := by
  cases wd
  · exact getLsbD_lowMask_w k i hi
  · exact getLsbD_lowMask_x k i hi

private theorem getLsbD_fullMask (wd : A64.Width) (i : Nat) (hi : i < 64) :
    (A64.State.maskWidth wd (~~~0#64)).getLsbD i = decide (i < wd.bits) := by
  cases wd
  · simp only [A64.State.maskWidth, A64.Width.bits, BitVec.getLsbD_setWidth, BitVec.getLsbD_not,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, Bool.not_false, Bool.and_true]
    exact rfl
  · simp only [A64.State.maskWidth, A64.Width.bits, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      hi, decide_true, Bool.not_false]
    exact rfl

private theorem getLsbD_ror_src (wd : A64.Width) (src : BitVec 64) (ir : Nat) (hir : ir < wd.bits)
    (i : Nat) (hi : i < wd.bits) :
    (evalSymBin .ror wd src (BitVec.ofNat 64 ir)).getLsbD i = src.getLsbD ((i + ir) % wd.bits) := by
  cases wd with
  | w =>
    change i < 32 at hi
    change ir < 32 at hir
    unfold evalSymBin; dsimp only
    rw [maskWidth_w_ofNat_mod ir hir]
    by_cases h0 : ir = 0
    · subst h0
      simp only [beq_self_eq_true, ite_true, A64.State.maskWidth, BitVec.getLsbD_setWidth,
        show i < 64 by omega, hi, decide_true, Bool.true_and, Nat.add_zero, Nat.mod_eq_of_lt hi,
        A64.Width.bits]
    · have hne : (ir == 0) = false := beq_false_of_ne h0
      rw [ite_eq_right (by simp [hne])]
      simp only [A64.State.maskWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, show i < 64 by omega, hi,
        decide_true, Bool.true_and, A64.Width.bits]
      by_cases hlt : i + ir < 32
      · simp [show i < 32 - ir by omega, show i + ir < 32 by omega,
          show i + ir < 64 by omega, Nat.mod_eq_of_lt hlt, show ir + i = i + ir by omega]
      · simp [show ¬(i < 32 - ir) by omega, show ¬(ir + i < 32) by omega,
          show i - (32 - ir) = (i + ir) % 32 by omega, show (i + ir) % 32 < 32 by omega,
          show (i + ir) % 32 < 64 by omega]
  | x =>
    change i < 64 at hi
    change ir < 64 at hir
    have hir_mod : (BitVec.ofNat 64 ir).toNat % 64 = ir := by rw [BitVec.toNat_ofNat]; omega
    unfold evalSymBin; dsimp only [A64.State.maskWidth]
    rw [hir_mod]
    by_cases h0 : ir = 0
    · subst h0
      simp [A64.Width.bits, Nat.mod_eq_of_lt hi]
    · have hne : (ir == 0) = false := beq_false_of_ne h0
      rw [ite_eq_right (by simp [hne])]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        hi, decide_true, Bool.true_and, A64.Width.bits]
      by_cases hlt : i + ir < 64
      · simp [show i < 64 - ir by omega, Nat.mod_eq_of_lt hlt, show ir + i = i + ir by omega]
      · simp [show ¬(i < 64 - ir) by omega, show i - (64 - ir) = (i + ir) % 64 by omega,
          BitVec.getLsbD_of_ge src (ir + i) (by omega)]

theorem eval_bitfield_zext_eq (wd : A64.Width) (src : BitVec 64) (is : Nat)
    (hbits : wd = .w → is < 32) :
    let m := A64.State.maskWidth wd (if is + 1 ≥ 64 then ~~~0#64 else (1#64 <<< (is + 1)) - 1#64)
    let bot := (0#64 &&& ~~~m) ||| (src &&& m)
    A64.State.maskWidth wd (bot &&& m) = evalSymUn (.zext (is + 1)) wd src := by
  intro m bot
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm := getLsbD_lowMask wd (is + 1) i hi
  cases wd with
  | w =>
    have his : is < 32 := hbits rfl
    change (A64.State.maskWidth .w ((0#64 &&& ~~~m ||| src &&& m) &&& m)).getLsbD i =
      (A64.State.maskWidth .w (zextBv (is + 1) src)).getLsbD i
    simp only [A64.State.maskWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_zero, zextBv,
      show ¬(is + 1 ≥ 64) by omega, ite_false, hi, decide_true, Bool.true_and,
      Bool.false_and, Bool.false_or]
    have hm' : m.getLsbD i = decide (i < min (is + 1) 32) := hm
    rw [hm', show min (is + 1) 32 = is + 1 by omega]
    by_cases hlt32 : i < 32 <;> by_cases hltis : i < is + 1 <;>
      simp only [hlt32, hltis, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false]
  | x =>
    change ((0#64 &&& ~~~m ||| src &&& m) &&& m).getLsbD i = (zextBv (is + 1) src).getLsbD i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero,
      zextBv, Bool.false_and, Bool.false_or]
    have hm' : m.getLsbD i = decide (i < min (is + 1) 64) := hm
    rw [hm']
    by_cases his : is + 1 ≥ 64
    · simp only [his, ite_true, show min (is + 1) 64 = 64 by omega, hi, decide_true, Bool.and_true]
    · simp only [his, ite_false, show min (is + 1) 64 = is + 1 by omega,
        BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases hltis : i < is + 1 <;>
        simp only [hltis, decide_true, decide_false, Bool.true_and, Bool.false_and,
          Bool.and_true, Bool.and_false]

theorem eval_bitfield_sext_eq (wd : A64.Width) (src : BitVec 64) (is : Nat)
    (hbits : wd = .w → is < 32) (hbitsX : wd = .x → is < 64) :
    let fullMask := A64.State.maskWidth wd (~~~0#64)
    let m := A64.State.maskWidth wd (if is + 1 ≥ 64 then ~~~0#64 else (1#64 <<< (is + 1)) - 1#64)
    let topBit := match wd with | .w => (src.setWidth 32).getLsbD is | .x => src.getLsbD is
    let top := if topBit then fullMask else 0#64
    let bot := (0#64 &&& ~~~m) ||| (src &&& m)
    A64.State.maskWidth wd ((top &&& ~~~m) ||| (bot &&& m)) = evalSymUn (.sext (is + 1)) wd src := by
  intro fullMask m topBit top bot
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : m.getLsbD i = decide (i < min (is + 1) wd.bits) := getLsbD_lowMask wd (is + 1) i hi
  have hf : fullMask.getLsbD i = decide (i < wd.bits) := getLsbD_fullMask wd i hi
  cases wd with
  | w =>
    have his : is < 32 := hbits rfl
    change (A64.State.maskWidth .w ((top &&& ~~~m) ||| ((0#64 &&& ~~~m ||| src &&& m) &&& m))).getLsbD i =
      (A64.State.maskWidth .w (sextBv (is + 1) src)).getLsbD i
    simp only [A64.State.maskWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, sextBv,
      show ¬(is + 1 ≥ 64) by omega, ite_false, hi, decide_true, Bool.true_and,
      Bool.false_and, Bool.false_or]
    rw [hm, show min (is + 1) A64.Width.w.bits = is + 1 by simp only [A64.Width.bits]; omega]
    by_cases hlt32 : i < 32
    · by_cases hltis : i < is + 1
      · simp only [hlt32, hltis, decide_true, Bool.true_and, Bool.and_true,
          Bool.not_true, Bool.and_false, Bool.false_or, BitVec.getLsbD_signExtend, hi, ite_true,
          BitVec.getLsbD_setWidth]
      · simp only [hlt32, hltis, decide_true, decide_false, Bool.true_and, Bool.and_false,
          Bool.or_false, Bool.not_false, Bool.and_true, BitVec.getLsbD_signExtend, hi, ite_false]
        have hmsb : (src.setWidth (is + 1)).msb = src.getLsbD is := by
          rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
          simp only [Nat.add_sub_cancel, show is < is + 1 by omega, decide_true, Bool.true_and]
        have htop_bit : topBit = src.getLsbD is := by
          change (src.setWidth 32).getLsbD is = src.getLsbD is
          rw [BitVec.getLsbD_setWidth]; simp only [his, decide_true, Bool.true_and]
        have htop_eq : top.getLsbD i = src.getLsbD is := by
          change (if topBit then fullMask else 0#64).getLsbD i = src.getLsbD is
          rw [htop_bit]
          cases src.getLsbD is
          · simp only [Bool.false_eq_true, ite_false, BitVec.getLsbD_zero]
          · simp only [ite_true]; simpa [A64.Width.bits, hlt32] using hf
        rw [hmsb, htop_eq]
    · simp only [hlt32, decide_false, Bool.false_and]
  | x =>
    have his : is < 64 := hbitsX rfl
    change ((top &&& ~~~m) ||| ((0#64 &&& ~~~m ||| src &&& m) &&& m)).getLsbD i =
      (sextBv (is + 1) src).getLsbD i
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      sextBv, Bool.false_and, Bool.false_or]
    rw [hm]
    by_cases hge : is + 1 ≥ 64
    · simp only [hge, ite_true, show min (is + 1) A64.Width.x.bits = 64 by simp only [A64.Width.bits]; omega,
        hi, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true]
    · simp only [hge, ite_false, show min (is + 1) A64.Width.x.bits = is + 1 by simp only [A64.Width.bits]; omega]
      by_cases hltis : i < is + 1
      · simp only [hltis, decide_true, Bool.true_and, Bool.and_true, Bool.not_true,
          Bool.and_false, Bool.false_or, BitVec.getLsbD_signExtend, hi, ite_true,
          BitVec.getLsbD_setWidth]
      · simp only [hltis, decide_false, Bool.and_false, Bool.or_false, Bool.not_false,
          Bool.and_true, BitVec.getLsbD_signExtend, hi, ite_false]
        have hmsb : (src.setWidth (is + 1)).msb = src.getLsbD is := by
          rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
          simp only [Nat.add_sub_cancel, show is < is + 1 by omega, decide_true, Bool.true_and]
        have htop_eq : top.getLsbD i = src.getLsbD is := by
          change (if src.getLsbD is then fullMask else 0#64).getLsbD i = src.getLsbD is
          cases src.getLsbD is
          · simp only [Bool.false_eq_true, ite_false, BitVec.getLsbD_zero]
          · simp only [ite_true]; simpa [A64.Width.bits, hi] using hf
        rw [hmsb, htop_eq]; simp

private theorem fullMask_ushiftRight_bit_w (ir i : Nat) (hi : i < 64) :
    (A64.State.maskWidth .w (A64.State.maskWidth .w (~~~0#64) >>> ir)).getLsbD i =
      decide (i < 32 ∧ ir + i < 32) := by
  simp only [A64.State.maskWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hi, decide_true, Bool.true_and]
  by_cases hlt32 : i < 32
  · by_cases hlt : ir + i < 32
    · have h64 : ir + i < 64 := by omega
      simp only [hlt32, hlt, h64, and_self, decide_true, Bool.true_and,
        BitVec.getLsbD_not, BitVec.getLsbD_zero, Bool.not_false]
    · simp only [hlt32, hlt, and_false, decide_false, Bool.false_and]
      by_cases h64 : ir + i < 64
      · simp [h64]
      · simp [show ¬(ir + i < 64) by omega]
  · simp only [hlt32, false_and, decide_false, Bool.false_and]

private theorem fullMask_ushiftRight_bit_x (ir i : Nat) :
    (A64.State.maskWidth .x (A64.State.maskWidth .x (~~~0#64) >>> ir)).getLsbD i =
      decide (ir + i < 64) := by
  simp only [A64.State.maskWidth, BitVec.getLsbD_ushiftRight]
  by_cases hlt : ir + i < 64
  · simp only [hlt, decide_true, Bool.true_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, Bool.not_false]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp only [hlt, decide_false]

theorem rbitLoop_go_eq (v : BitVec 64) (bits : Nat) : ∀ (k i : Nat) (acc : BitVec 64), bits - i ≤ k →
    A64.rbitLoop.go v bits i acc = rbitBv.go v bits i acc
  | 0, i, acc, h => by
    unfold A64.rbitLoop.go rbitBv.go
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  | k + 1, i, acc, h => by
    unfold A64.rbitLoop.go rbitBv.go
    split
    · rfl
    · exact rbitLoop_go_eq v bits k (i + 1) _ (by omega)

theorem rbitLoop_eq (v : BitVec 64) (bits : Nat) : A64.rbitLoop v bits = rbitBv v bits :=
  rbitLoop_go_eq v bits bits 0 _ (by omega)

theorem clzLoop_go_eq (v : BitVec 64) (bits : Nat) : ∀ (k i acc : Nat), bits - i ≤ k →
    A64.clzLoop.go v bits i acc = clzBv.go v bits i acc
  | 0, i, acc, h => by
    unfold A64.clzLoop.go clzBv.go
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  | k + 1, i, acc, h => by
    unfold A64.clzLoop.go clzBv.go
    split
    · rfl
    · split
      · rfl
      · exact clzLoop_go_eq v bits k (i + 1) _ (by omega)

theorem clzLoop_eq (v : BitVec 64) (bits : Nat) : A64.clzLoop v bits = clzBv v bits :=
  clzLoop_go_eq v bits bits 0 _ (by omega)

theorem eval_bitfield_lsr_eq (wd : A64.Width) (src : BitVec 64) (ir : Nat) (hir : ir < wd.bits) :
    let fullMask := A64.State.maskWidth wd (~~~0#64)
    let m := A64.State.maskWidth wd (fullMask >>> ir)
    let rorSrc := evalSymBin .ror wd src (BitVec.ofNat 64 ir)
    let bot := (0#64 &&& ~~~m) ||| (rorSrc &&& m)
    A64.State.maskWidth wd (bot &&& fullMask) = evalSymBin .lsr wd src (BitVec.ofNat 64 ir) := by
  intro fullMask m rorSrc bot
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hf : fullMask.getLsbD i = decide (i < wd.bits) := getLsbD_fullMask wd i hi
  cases wd with
  | w =>
    change ir < 32 at hir
    change (A64.State.maskWidth .w (((0#64 &&& ~~~m) ||| (rorSrc &&& m)) &&& fullMask)).getLsbD i =
      (evalSymBin .lsr .w src (BitVec.ofNat 64 ir)).getLsbD i
    unfold evalSymBin; dsimp only
    rw [maskWidth_w_ofNat_mod ir hir]
    simp only [A64.State.maskWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_and, Bool.false_or,
      BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    rw [fullMask_ushiftRight_bit_w ir i hi, hf]
    by_cases hlt32 : i < 32
    · by_cases hlt : ir + i < 32
      · have hror := getLsbD_ror_src .w src ir hir i hlt32
        simp only [A64.Width.bits] at hror
        simp [hlt32, hlt, show ir + i < 64 by omega, A64.Width.bits, rorSrc]
        exact hror.trans (by rw [show (i + ir) % 32 = ir + i by omega, BitVec.getLsbD_eq_getElem])
      · simp [hlt32, hlt, A64.Width.bits]
    · simp [hlt32, show ¬(ir + i < 32) by omega]
  | x =>
    change ir < 64 at hir
    have hir_mod : (BitVec.ofNat 64 ir).toNat % 64 = ir := by rw [BitVec.toNat_ofNat]; omega
    change (((0#64 &&& ~~~m) ||| (rorSrc &&& m)) &&& fullMask).getLsbD i =
      (evalSymBin .lsr .x src (BitVec.ofNat 64 ir)).getLsbD i
    unfold evalSymBin; dsimp only [A64.State.maskWidth]
    rw [hir_mod]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero,
      Bool.false_and, Bool.false_or, BitVec.getLsbD_ushiftRight]
    rw [fullMask_ushiftRight_bit_x ir i, hf]
    by_cases hlt : ir + i < 64
    · have hror := getLsbD_ror_src .x src ir hir i hi
      simp only [A64.Width.bits] at hror
      simp [hlt, hi, A64.Width.bits, rorSrc]
      exact hror.trans (by rw [show (i + ir) % 64 = ir + i by omega, BitVec.getLsbD_eq_getElem])
    · simp [hlt, hi, A64.Width.bits, BitVec.getLsbD_of_ge src (ir + i) (by omega)]

theorem eval_bitfield_asr_eq (wd : A64.Width) (src : BitVec 64) (ir : Nat) (hir : ir < wd.bits) :
    let fullMask := A64.State.maskWidth wd (~~~0#64)
    let m := A64.State.maskWidth wd (fullMask >>> ir)
    let topBit := match wd with | .w => (src.setWidth 32).getLsbD (wd.bits - 1) | .x => src.getLsbD (wd.bits - 1)
    let top := if topBit then fullMask else 0#64
    let rorSrc := evalSymBin .ror wd src (BitVec.ofNat 64 ir)
    let bot := (0#64 &&& ~~~m) ||| (rorSrc &&& m)
    A64.State.maskWidth wd ((top &&& ~~~m) ||| (bot &&& m)) = evalSymBin .asr wd src (BitVec.ofNat 64 ir) := by
  intro fullMask m topBit top rorSrc bot
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hf : fullMask.getLsbD i = decide (i < wd.bits) := getLsbD_fullMask wd i hi
  cases wd with
  | w =>
    change ir < 32 at hir
    change (A64.State.maskWidth .w ((top &&& ~~~m) ||| (((0#64 &&& ~~~m) ||| (rorSrc &&& m)) &&& m))).getLsbD i =
      (evalSymBin .asr .w src (BitVec.ofNat 64 ir)).getLsbD i
    unfold evalSymBin; dsimp only
    rw [maskWidth_w_ofNat_mod ir hir]
    simp only [A64.State.maskWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero, Bool.false_and, Bool.false_or,
      BitVec.getLsbD_sshiftRight, hi, decide_true, Bool.true_and]
    rw [fullMask_ushiftRight_bit_w ir i hi]
    by_cases hlt32 : i < 32
    · by_cases hlt : ir + i < 32
      · have hror := getLsbD_ror_src .w src ir hir i hlt32
        simp only [A64.Width.bits] at hror
        simp [hlt32, hlt, show ir + i < 64 by omega, show ¬(32 ≤ i) by omega, rorSrc]
        exact hror.trans (by rw [show (i + ir) % 32 = ir + i by omega, BitVec.getLsbD_eq_getElem])
      · have htop_eq : topBit = src.getLsbD 31 := by
          change (src.setWidth 32).getLsbD 31 = src.getLsbD 31
          rw [BitVec.getLsbD_setWidth]; simp
        have hmsb_eq : (src.setWidth 32).msb = src.getLsbD 31 := by
          rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]; simp
        have htop_bit : top.getLsbD i = src.getLsbD 31 := by
          change (if topBit then fullMask else 0#64).getLsbD i = src.getLsbD 31
          rw [htop_eq]
          cases src.getLsbD 31
          · simp
          · simp only [ite_true]; simpa [A64.Width.bits, hlt32] using hf
        simp [hlt32, hlt, htop_bit, show ¬(32 ≤ i) by omega, hmsb_eq]
    · simp [hlt32, show ¬(ir + i < 32) by omega]
  | x =>
    change ir < 64 at hir
    have hir_mod : (BitVec.ofNat 64 ir).toNat % 64 = ir := by rw [BitVec.toNat_ofNat]; omega
    change ((top &&& ~~~m) ||| (((0#64 &&& ~~~m) ||| (rorSrc &&& m)) &&& m)).getLsbD i =
      (evalSymBin .asr .x src (BitVec.ofNat 64 ir)).getLsbD i
    unfold evalSymBin; dsimp only [A64.State.maskWidth]
    rw [hir_mod]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      Bool.false_and, Bool.false_or, BitVec.getLsbD_sshiftRight]
    rw [fullMask_ushiftRight_bit_x ir i]
    by_cases hlt : ir + i < 64
    · have hror := getLsbD_ror_src .x src ir hir i hi
      simp only [A64.Width.bits] at hror
      simp [hlt, show ¬(64 ≤ i) by omega, rorSrc]
      exact hror.trans (by rw [show (i + ir) % 64 = ir + i by omega, BitVec.getLsbD_eq_getElem])
    · have htop_bit : top.getLsbD i = src.getLsbD 63 := by
        change (if src.getLsbD 63 then fullMask else 0#64).getLsbD i = src.getLsbD 63
        cases src.getLsbD 63
        · simp
        · simp only [ite_true]; simpa [A64.Width.bits, hi] using hf
      simp [hlt, BitVec.msb_eq_getLsbD_last, show ¬(64 ≤ i) by omega, hi]
      rw [BitVec.getLsbD_eq_getElem] at htop_bit
      simpa [BitVec.getLsbD_eq_getElem, hi] using htop_bit

theorem eval_bitfield_lsl_eq (wd : A64.Width) (src : BitVec 64) (ir : Nat)
    (h0 : 0 < ir) (hir : ir < wd.bits) :
    let fullMask := A64.State.maskWidth wd (~~~0#64)
    let m := A64.State.maskWidth wd (fullMask <<< (wd.bits - ir))
    let rorSrc := evalSymBin .ror wd src (BitVec.ofNat 64 ir)
    let bot := (0#64 &&& ~~~m) ||| (rorSrc &&& m)
    A64.State.maskWidth wd (bot &&& fullMask) = evalSymBin .lsl wd src (BitVec.ofNat 64 (wd.bits - ir)) := by
  intro fullMask m rorSrc bot
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hf : fullMask.getLsbD i = decide (i < wd.bits) := getLsbD_fullMask wd i hi
  cases wd with
  | w =>
    change ir < 32 at hir
    have hm_bit : m.getLsbD i = decide (i < 32 ∧ 32 - ir ≤ i) := by
      simp only [m, A64.State.maskWidth, A64.Width.bits, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases hlt32 : i < 32
      · by_cases hlt : i < 32 - ir
        · simp [hlt32, hlt, show ¬(32 - ir ≤ i) by omega]
        · have hf' : fullMask.getLsbD (i - (32 - ir)) = true := by
            have := getLsbD_fullMask .w (i - (32 - ir)) (by omega)
            rw [show A64.Width.w.bits = 32 from rfl] at this
            simpa [fullMask, show i - (32 - ir) < 32 by omega] using this
          simp [hlt32, hlt, hf', show 32 - ir ≤ i by omega]
      · simp [hlt32]
    change (A64.State.maskWidth .w (((0#64 &&& ~~~m) ||| (rorSrc &&& m)) &&& fullMask)).getLsbD i =
      (evalSymBin .lsl .w src (BitVec.ofNat 64 (32 - ir))).getLsbD i
    unfold evalSymBin; dsimp only
    rw [maskWidth_w_ofNat_mod (32 - ir) (by omega)]
    simp only [A64.State.maskWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_and, Bool.false_or,
      BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    rw [hm_bit, hf]
    by_cases hlt32 : i < 32
    · by_cases hlt : i < 32 - ir
      · simp [hlt32, hlt, A64.Width.bits, show ¬(32 - ir ≤ i) by omega]
      · have hror := getLsbD_ror_src .w src ir hir i hlt32
        simp only [A64.Width.bits] at hror
        simp [hlt32, hlt, show 32 - ir ≤ i by omega, A64.Width.bits,
          show i - (32 - ir) < 32 by omega, show i - (32 - ir) < 64 by omega, rorSrc]
        exact hror.trans (by rw [show (i + ir) % 32 = i - (32 - ir) by omega, BitVec.getLsbD_eq_getElem])
    · simp [hlt32, A64.Width.bits]
  | x =>
    change ir < 64 at hir
    have hk_mod : (BitVec.ofNat 64 (64 - ir)).toNat % 64 = 64 - ir := by rw [BitVec.toNat_ofNat]; omega
    have hm_bit : m.getLsbD i = decide (64 - ir ≤ i) := by
      simp only [m, A64.State.maskWidth, A64.Width.bits, BitVec.getLsbD_shiftLeft,
        hi, decide_true, Bool.true_and]
      by_cases hlt : i < 64 - ir
      · simp [hlt, show ¬(64 - ir ≤ i) by omega]
      · have hf' : fullMask.getLsbD (i - (64 - ir)) = true := by
          have := getLsbD_fullMask .x (i - (64 - ir)) (by omega)
          rw [show A64.Width.x.bits = 64 from rfl] at this
          simpa [fullMask, show i - (64 - ir) < 64 by omega] using this
        simp [hlt, hf', show 64 - ir ≤ i by omega]
    change (((0#64 &&& ~~~m) ||| (rorSrc &&& m)) &&& fullMask).getLsbD i =
      (evalSymBin .lsl .x src (BitVec.ofNat 64 (64 - ir))).getLsbD i
    unfold evalSymBin; dsimp only [A64.State.maskWidth]
    rw [hk_mod]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero,
      Bool.false_and, Bool.false_or, BitVec.getLsbD_shiftLeft]
    rw [hm_bit, hf]
    by_cases hlt : i < 64 - ir
    · simp [hlt, hi, A64.Width.bits, show ¬(64 - ir ≤ i) by omega]
    · have hror := getLsbD_ror_src .x src ir hir i hi
      simp only [A64.Width.bits] at hror
      simp [hlt, hi, show 64 - ir ≤ i by omega, A64.Width.bits, rorSrc]
      exact hror.trans (by rw [show (i + ir) % 64 = i - (64 - ir) by omega, BitVec.getLsbD_eq_getElem]; omega)

end A64Leaf