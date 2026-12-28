import IrCode.Words
import StaveExtracted.StaveStdIr
import StaveSpecs.StdBytesSpec

set_option autoImplicit false

namespace StdBytesProof

open Ir Ir.Code StdBytesSpec

private theorem runAddWrapSize {T : Types} {t u : Ty} (h : T.key t = .int false .size)
    (x y : UInt64) :
    Total.run T t u .addWrap (word x) (word y) = word (x + y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) + (y.toNat : Int))) = _
  rw [h]
  show Val.int ((IT.mk false 64).wrap _) = Val.int _
  rw [wrap64 _ (x + y)]
  rw [UInt64.toNat_add]
  omega

private theorem runSubWrapSize {T : Types} {t u : Ty} (h : T.key t = .int false .size)
    (x y : UInt64) :
    Total.run T t u .subWrap (word x) (word y) = word (x - y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) - (y.toNat : Int))) = _
  rw [h]
  show Val.int ((IT.mk false 64).wrap _) = Val.int _
  rw [wrap64 _ (x - y)]
  rw [UInt64.toNat_sub]
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [Nat.reducePow] at hx hy ⊢
  omega

private theorem runNotSize {T : Types} {t u : Ty} (h : T.key t = .int false .size)
    (x : UInt64) (b : Val) :
    Total.run T t u .not (word x) b = word (~~~x) := by
  show (T.key t).val ((T.key t).it.wrap (2 ^ (T.key t).it.bits - 1 - ((T.key t).it.rep x.toNat : Int))) = _
  rw [h]
  show Val.int ((IT.mk false 64).wrap (2 ^ 64 - 1 - (((IT.mk false 64).rep x.toNat : Nat) : Int))) = Val.int _
  have := x.toNat_lt
  have e : (IT.mk false 64).rep x.toNat = x.toNat := by
    unfold IT.rep
    simp only [Nat.reducePow]
    omega
  rw [e, wrap64 _ (~~~x)]
  rw [UInt64.toNat_not]
  simp only [UInt64.size, Nat.reducePow] at *
  omega

private theorem runAndSize {T : Types} {t u : Ty} (h : T.key t = .int false .size)
    (x y : UInt64) :
    Total.run T t u .and (word x) (word y) = word (x &&& y) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.land ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  show Val.int ((IT.mk false 64).wrap (Nat.land ((IT.mk false 64).rep x.toNat) ((IT.mk false 64).rep y.toNat))) = Val.int _
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have ex : (IT.mk false 64).rep x.toNat = x.toNat := by
    unfold IT.rep
    simp only [Nat.reducePow]
    omega
  have ey : (IT.mk false 64).rep y.toNat = y.toNat := by
    unfold IT.rep
    simp only [Nat.reducePow]
    omega
  rw [ex, ey, wrap64 _ (x &&& y)]
  rw [UInt64.toNat_and]
  have hand : (x.toNat &&& y.toNat) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt Nat.and_le_left hx
  change ((x.toNat &&& y.toNat : Nat) : Int) = ((Nat.land x.toNat y.toNat : Nat) : Int) % 2 ^ 64
  rw [show Nat.land x.toNat y.toNat = x.toNat &&& y.toNat from rfl]
  omega

private theorem wrapByte (z : Int) (n : UInt8) (h : (n.toNat : Int) = z % 2 ^ 8) :
    (IT.mk false 8).wrap z = n.toNat := by
  unfold IT.wrap IT.rep
  simp only [Bool.false_eq_true, false_and, ite_false, Nat.reducePow]
  omega

private theorem runSubWrapU8 {T : Types} {t u : Ty} (h : T.key t = .int false .w8)
    (x y : UInt8) :
    Total.run T t u .subWrap (.int (x.toNat : Int)) (.int (y.toNat : Int)) = .int ((x - y).toNat : Int) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) - (y.toNat : Int))) = _
  rw [h]
  show Val.int ((IT.mk false 8).wrap _) = Val.int _
  rw [wrapByte _ (x - y)]
  rw [UInt8.toNat_sub]
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [Nat.reducePow] at hx hy ⊢
  omega

private theorem runOrU8 {T : Types} {t u : Ty} (h : T.key t = .int false .w8)
    (x y : UInt8) :
    Total.run T t u .or (.int (x.toNat : Int)) (.int (y.toNat : Int)) = .int ((x ||| y).toNat : Int) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.lor ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  show Val.int ((IT.mk false 8).wrap (Nat.lor ((IT.mk false 8).rep x.toNat) ((IT.mk false 8).rep y.toNat))) = Val.int _
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have ex : (IT.mk false 8).rep x.toNat = x.toNat := by
    unfold IT.rep
    simp only [Nat.reducePow]
    omega
  have ey : (IT.mk false 8).rep y.toNat = y.toNat := by
    unfold IT.rep
    simp only [Nat.reducePow]
    omega
  rw [ex, ey, wrapByte _ (x ||| y)]
  rw [UInt8.toNat_or]
  have hor : (x.toNat ||| y.toNat) < 2 ^ 8 :=
    Nat.or_lt_two_pow hx hy
  change ((x.toNat ||| y.toNat : Nat) : Int) = ((Nat.lor x.toNat y.toNat : Nat) : Int) % 2 ^ 8
  rw [show Nat.lor x.toNat y.toNat = x.toNat ||| y.toNat from rfl]
  omega

private theorem runLeBool {T : Types} {t u : Ty} (h : T.key t = .bool) (x y : Int) :
    Total.run T t u .le (.int x) (.int y) = .bool (decide (x ≤ y)) := by
  show (T.key t).val (if x ≤ y then 1 else 0) = _
  rw [h]
  by_cases k : x ≤ y
  · rw [ite_eq_left k, decide_eq_true k]; rfl
  · rw [ite_eq_right k, decide_eq_false k]; rfl

private theorem natLor32 (n : Nat) :
    n ||| 32 = if (n / 32) % 2 = 1 then n else n + 32 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have h32 : (32 : Nat) = 2 ^ 5 := by decide
  rw [h32, Nat.testBit_two_pow]
  by_cases hp : (n / 32) % 2 = 1
  · simp only [hp, ite_true]
    by_cases hi : 5 = i
    · subst hi
      have : n.testBit 5 = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp [hp]
      simp [this]
    · simp [hi]
  · simp only [hp, ite_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hi : i < 5
    · have hne : ¬ (5 = i) := by omega
      simp only [hne, decide_false, Bool.or_false]
      congr 2
      have hsplit : 32 = 2 ^ (5 - i) * 2 ^ i := by
        rw [← Nat.pow_add, show 5 - i + i = 5 from by omega]
      rw [show (n + 32) / 2 ^ i = n / 2 ^ i + 2 ^ (5 - i) from by
        rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]]
      have heven : 2 ∣ 2 ^ (5 - i) := by
        cases h : 5 - i with
        | zero => omega
        | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      obtain ⟨k, hk⟩ := heven
      rw [hk]
      have : (n / 2 ^ i + 2 * k) % 2 = (n / 2 ^ i) % 2 := by omega
      rw [this]
    · by_cases hi5 : 5 = i
      · subst hi5
        simp only [decide_true, Bool.or_true]
        symm
        rw [decide_eq_true_eq]
        have : (n + 2 ^ 5) / 2 ^ 5 = n / 32 + 1 := by
          change (n + 32) / 32 = n / 32 + 1
          omega
        rw [this]
        omega
      · have hgt : 6 ≤ i := by omega
        have hne : ¬ (5 = i) := hi5
        simp only [hne, decide_false, Bool.or_false]
        congr 2
        have hsplit : 2 ^ i = 64 * 2 ^ (i - 6) := by
          have : 2 ^ i = 2 ^ (6 + (i - 6)) := congrArg (2 ^ ·) (by omega)
          rw [this, Nat.pow_add]
        rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hdiv64 : (n + 2 ^ 5) / 64 = n / 64 := by
          change (n + 32) / 64 = n / 64
          omega
        rw [hdiv64]

private theorem u8Or32Eq (b : UInt8) :
    (b ||| 32).toNat = if (b.toNat / 32) % 2 = 1 then b.toNat else b.toNat + 32 := by
  rw [UInt8.toNat_or]
  exact natLor32 b.toNat

private theorem u8Sub48Lt10 (b : UInt8) :
    (b - 48).toNat < 10 ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  have hb := b.toNat_lt
  rw [UInt8.toNat_sub]
  simp only [Nat.reducePow] at hb ⊢
  change (256 - 48 + b.toNat) % 256 < 10 ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57
  omega

private theorem u8Or32Sub97Lt26 (b : UInt8) :
    ((b ||| 32) - 97).toNat < 26 ↔ (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 122) := by
  have hb := b.toNat_lt
  have hor := u8Or32Eq b
  rw [UInt8.toNat_sub]
  simp only [Nat.reducePow] at hb ⊢
  change (256 - 97 + (b ||| 32).toNat) % 256 < 26 ↔ _
  rw [hor]
  by_cases hp : (b.toNat / 32) % 2 = 1 <;> simp only [hp, ite_true, ite_false] <;> omega

private theorem u8Or32Sub97Lt6 (b : UInt8) :
    ((b ||| 32) - 97).toNat < 6 ↔ (65 ≤ b.toNat ∧ b.toNat ≤ 70) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 102) := by
  have hb := b.toNat_lt
  have hor := u8Or32Eq b
  rw [UInt8.toNat_sub]
  simp only [Nat.reducePow] at hb ⊢
  change (256 - 97 + (b ||| 32).toNat) % 256 < 6 ↔ _
  rw [hor]
  by_cases hp : (b.toNat / 32) % 2 = 1 <;> simp only [hp, ite_true, ite_false] <;> omega

private theorem takesU8 (b : UInt8) :
    takes staveStdIr.tables.types [6] [.int (b.toNat : Int)] = true := by
  have hb := b.toNat_lt
  have h : takes staveStdIr.tables.types [6] [.int (b.toNat : Int)] =
      (decide (0 ≤ (b.toNat : Int)) && decide ((b.toNat : Int) ≤ 255)) := by
    simp only [takes, Types.has, Types.depth, Types.key, staveStdIr.tables, staveStdIr.types,
      show (#[Key.int true .w32, .int false .w32, .bool, .int true .w64, .int false .w64,
        .int false .size, .int false .w8, .int false .w16] : Array Key).size = 8 from rfl,
      IT.fits, IT.lo, IT.hi, IntW.bits, Bool.and_true]
    rfl
  rw [h, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Nat.reducePow] at hb
  omega

private theorem valU8Lit (z : Int) : (staveStdIr.tables.types.key 6).val z = .int z := rfl
private theorem valSizeLit (z : Int) : (staveStdIr.tables.types.key 5).val z = .int z := rfl
private theorem valBoolLit (z : Int) : (staveStdIr.tables.types.key 2).val z = .bool (z != 0) := rfl

theorem align_to_spec {W : World} {m : Mem} (n al : UInt64) :
    Spec W staveStdIr staveStdIr.at.std.mem.align_to
      [word n, word al] m
      fun v n' => v = some (word (alignTo n al)) ∧ n' = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.std.mem.align_to).getD #[]) rfl rfl rfl (Nat.le_refl _) 1 ?_
  have hsub : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .subWrap) (some 5) [some 5, some 5]
      [word al, word 1] = .val (some (word (al - 1))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .subWrap) (some 5) [some 5, some 5] = true)]
    show Act.val (some (Total.run staveStdIr.types 5 5 .subWrap (word al) (word 1))) m = _
    rw [runSubWrapSize rfl]
  have hadd : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .addWrap) (some 5) [some 5, some 5]
      [word n, word (al - 1)] = .val (some (word (n + (al - 1)))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .addWrap) (some 5) [some 5, some 5] = true)]
    show Act.val (some (Total.run staveStdIr.types 5 5 .addWrap (word n) (word (al - 1)))) m = _
    rw [runAddWrapSize rfl]
  have hnot : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .not) (some 5) [some 5]
      [word (al - 1)] = .val (some (word (~~~(al - 1)))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .not) (some 5) [some 5] = true)]
    show Act.val (some (Total.run staveStdIr.types 5 5 .not (word (al - 1)) (.int 0))) m = _
    rw [runNotSize rfl]
  have hand : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .and) (some 5) [some 5, some 5]
      [word (n + (al - 1)), word (~~~(al - 1))] = .val (some (word ((n + (al - 1)) &&& ~~~(al - 1)))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .and) (some 5) [some 5, some 5] = true)]
    show Act.val (some (Total.run staveStdIr.types 5 5 .and (word (n + (al - 1))) (word (~~~(al - 1))))) m = _
    rw [runAndSize rfl]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr.std.mem.align_to, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, opnd_int]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, opnd_int, Nat.reduceEqDiff, ite_false, ite_true]
  rw [show staveStdIr.tab = staveStdIr.tables from rfl, valSizeLit, show (Val.int 1) = word 1 from rfl, hsub fill1]
  dsimp only [wpAct, Names.set, Names.val, wpInsts]
  refine ⟨by decide, fun fill2 => ?_⟩
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  rw [hadd fill2]
  dsimp only [wpAct, Names.set, Names.val, wpInsts]
  refine ⟨by decide, fun fill3 => ?_⟩
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  rw [hnot fill3]
  dsimp only [wpAct, Names.set, Names.val, wpInsts]
  refine ⟨by decide, fun fill4 => ?_⟩
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  rw [hand fill4]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Option.map_some]
  exact ⟨rfl, rfl⟩

theorem align_to_gives {W : World} {m : Mem} (n al : UInt64) :
    Gives W staveStdIr staveStdIr.at.std.mem.align_to
      [word n, word al] m
      fun v n' => v = some (word (alignTo n al)) ∧ n' = m :=
  (align_to_spec n al).gives

theorem align_to_aligned_gives {W : World} {m : Mem} (n al : UInt64) :
    Gives W staveStdIr staveStdIr.at.std.mem.align_to
      [word n, word al] m
      fun v n' => ∃ r : UInt64, v = some (word r) ∧ r = alignTo n al ∧ r &&& (al - 1) = 0 ∧ n' = m := by
  refine (align_to_gives n al).mono fun _ _ ⟨hv, hn⟩ =>
    ⟨alignTo n al, hv, rfl, alignToMaskZero n al, hn⟩

theorem is_ascii_digit_spec {W : World} {m : Mem} (b : UInt8) :
    Spec W staveStdIr staveStdIr.at.std.string.is_ascii_digit
      [.int (b.toNat : Int)] m
      fun v n => v = some (.bool (isAsciiDigit b)) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.std.string.is_ascii_digit).getD #[]) rfl rfl rfl (Nat.le_refl _) 1 ?_
  have hsub : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .subWrap) (some 6) [some 6, some 6]
      [.int (b.toNat : Int), .int 48] = .val (some (.int ((b - 48).toNat : Int))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .subWrap) (some 6) [some 6, some 6] = true)]
    show Act.val (some (Total.run staveStdIr.types 6 6 .subWrap (.int (b.toNat : Int)) (.int ((48 : UInt8).toNat : Int)))) m = _
    rw [runSubWrapU8 rfl]
  have hlt : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .lt) (some 2) [some 6, some 6]
      [.int ((b - 48).toNat : Int), .int 10] =
      .val (some (.bool (decide (((b - 48).toNat : Int) < 10)))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .lt) (some 2) [some 6, some 6] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 6 .lt (.int ((b - 48).toNat : Int)) (.int 10))) m = _
    rw [run_lt_int rfl]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr.std.string.is_ascii_digit, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, opnd_int]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, opnd_int, ite_true]
  simp only [show staveStdIr.tab = staveStdIr.tables from rfl, valU8Lit]
  rw [hsub fill1]
  dsimp only [wpAct, Names.set, Names.val, wpInsts]
  refine ⟨by decide, fun fill2 => ?_⟩
  simp only [ite_true]
  rw [hlt fill2]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Option.map_some]
  simp only [ite_true, and_true]
  congr 2
  unfold isAsciiDigit
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← u8Sub48Lt10]
  omega

theorem is_ascii_digit_gives {W : World} {m : Mem} (b : UInt8) :
    Gives W staveStdIr staveStdIr.at.std.string.is_ascii_digit
      [.int (b.toNat : Int)] m
      fun v n => v = some (.bool (isAsciiDigit b)) ∧ n = m :=
  (is_ascii_digit_spec b).gives

theorem is_ascii_alpha_spec {W : World} {m : Mem} (b : UInt8) :
    Spec W staveStdIr staveStdIr.at.std.string.is_ascii_alpha
      [.int (b.toNat : Int)] m
      fun v n => v = some (.bool (isAsciiAlpha b)) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.std.string.is_ascii_alpha).getD #[]) rfl rfl rfl (Nat.le_refl _) 1 ?_
  have hor : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .or) (some 6) [some 6, some 6]
      [.int (b.toNat : Int), .int 32] = .val (some (.int ((b ||| 32).toNat : Int))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .or) (some 6) [some 6, some 6] = true)]
    show Act.val (some (Total.run staveStdIr.types 6 6 .or (.int (b.toNat : Int)) (.int ((32 : UInt8).toNat : Int)))) m = _
    rw [runOrU8 rfl]
  have hsub : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .subWrap) (some 6) [some 6, some 6]
      [.int ((b ||| 32).toNat : Int), .int 97] = .val (some (.int (((b ||| 32) - 97).toNat : Int))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .subWrap) (some 6) [some 6, some 6] = true)]
    show Act.val (some (Total.run staveStdIr.types 6 6 .subWrap (.int ((b ||| 32).toNat : Int)) (.int ((97 : UInt8).toNat : Int)))) m = _
    rw [runSubWrapU8 rfl]
  have hlt : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .lt) (some 2) [some 6, some 6]
      [.int (((b ||| 32) - 97).toNat : Int), .int 26] =
      .val (some (.bool (decide ((((b ||| 32) - 97).toNat : Int) < 26)))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .lt) (some 2) [some 6, some 6] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 6 .lt (.int (((b ||| 32) - 97).toNat : Int)) (.int 26))) m = _
    rw [run_lt_int rfl]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr.std.string.is_ascii_alpha, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, opnd_int]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, opnd_int, ite_true]
  simp only [show staveStdIr.tab = staveStdIr.tables from rfl, valU8Lit]
  rw [hor fill1]
  dsimp only [wpAct, Names.set, Names.val, wpInsts]
  refine ⟨by decide, fun fill2 => ?_⟩
  simp only [ite_true]
  rw [hsub fill2]
  dsimp only [wpAct, Names.set, Names.val, wpInsts]
  refine ⟨by decide, fun fill3 => ?_⟩
  simp only [ite_true]
  rw [hlt fill3]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Option.map_some]
  simp only [ite_true, and_true]
  congr 2
  unfold isAsciiAlpha
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← u8Or32Sub97Lt26]
  omega

theorem is_ascii_alpha_gives {W : World} {m : Mem} (b : UInt8) :
    Gives W staveStdIr staveStdIr.at.std.string.is_ascii_alpha
      [.int (b.toNat : Int)] m
      fun v n => v = some (.bool (isAsciiAlpha b)) ∧ n = m :=
  (is_ascii_alpha_spec b).gives

theorem is_ascii_whitespace_spec {W : World} {m : Mem} (b : UInt8) :
    Spec W staveStdIr staveStdIr.at.std.string.is_ascii_whitespace
      [.int (b.toNat : Int)] m
      fun v n => v = some (.bool (isAsciiWhitespace b)) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.std.string.is_ascii_whitespace).getD #[]) rfl rfl rfl (Nat.le_refl _) 7 ?_
  have heq32 : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .eq) (some 2) [some 6, some 6]
      [.int (b.toNat : Int), .int 32] = .val (some (.bool ((b.toNat : Int) == 32))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .eq) (some 2) [some 6, some 6] = true)]
    rfl
  have hge9 : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .ge) (some 2) [some 6, some 6]
      [.int (b.toNat : Int), .int 9] = .val (some (.bool (decide ((9 : Int) ≤ (b.toNat : Int))))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .ge) (some 2) [some 6, some 6] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 6 .ge (.int (b.toNat : Int)) (.int 9))) m = _
    rw [run_ge_int rfl]
  have hle13 : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .le) (some 2) [some 6, some 6]
      [.int (b.toNat : Int), .int 13] = .val (some (.bool (decide ((b.toNat : Int) ≤ 13)))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .le) (some 2) [some 6, some 6] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 6 .le (.int (b.toNat : Int)) (.int 13))) m = _
    rw [runLeBool rfl]
  have hne11 : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .ne) (some 2) [some 6, some 6]
      [.int (b.toNat : Int), .int 11] = .val (some (.bool (!((b.toNat : Int) == 11)))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .ne) (some 2) [some 6, some 6] = true)]
    rfl
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr.std.string.is_ascii_whitespace, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, opnd_int, Val.isTrue]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, opnd_int, ite_true]
  simp only [show staveStdIr.tab = staveStdIr.tables from rfl, valU8Lit, valBoolLit]
  rw [heq32 fill1]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.opnd, opnd_int, Val.isTrue]
  simp only [ite_true]
  refine ⟨fun h32 => ?_, fun h32 => ?_⟩
  · have hb32 : b.toNat = 32 := by
      have : ((b.toNat : Int) == 32) = true := h32
      have := beq_iff_eq.mp this
      omega
    simp [isAsciiWhitespace, hb32]
    rfl
  · have hb32 : b.toNat ≠ 32 := by
      intro heq
      rw [heq] at h32
      cases h32
    refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false]
    rw [hge9 fill2]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.opnd, opnd_int, Val.isTrue]
    simp only [ite_true]
    refine ⟨fun h9 => ?_, fun h9 => ?_⟩
    · have hb9 : 9 ≤ b.toNat := by
        have : decide ((9 : Int) ≤ (b.toNat : Int)) = true := h9
        have := of_decide_eq_true this
        omega
      refine ⟨by decide, fun fill3 => ?_⟩
      simp only [Nat.reduceEqDiff, ite_false]
      rw [hle13 fill3]
      dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.opnd, opnd_int, Val.isTrue]
      simp only [ite_true]
      refine ⟨fun h13 => ?_, fun h13 => ?_⟩
      · have hb13 : b.toNat ≤ 13 := by
          have : decide ((b.toNat : Int) ≤ 13) = true := h13
          have := of_decide_eq_true this
          omega
        refine ⟨by decide, fun fill4 => ?_⟩
        dsimp only [Names.bind, Names.val]
        simp only [Nat.reduceEqDiff, ite_false, ite_true]
        rw [hne11 fill4]
        dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.opnd, opnd_int, Option.map_some]
        simp only [ite_true, and_true]
        congr 2
        unfold isAsciiWhitespace
        rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
        omega
      · have hb13 : 13 < b.toNat := by
          have : decide ((b.toNat : Int) ≤ 13) = false := h13
          have := of_decide_eq_false this
          omega
        have hfalse : isAsciiWhitespace b = false := by
          unfold isAsciiWhitespace
          rw [decide_eq_false_iff_not]
          omega
        rw [hfalse]
        exact ⟨rfl, trivial⟩
    · have hb9 : b.toNat < 9 := by
        have : decide ((9 : Int) ≤ (b.toNat : Int)) = false := h9
        have := of_decide_eq_false this
        omega
      have hfalse : isAsciiWhitespace b = false := by
        unfold isAsciiWhitespace
        rw [decide_eq_false_iff_not]
        omega
      refine ⟨fun h => (by cases h), fun _ => ?_⟩
      rw [hfalse]
      exact ⟨rfl, trivial⟩

theorem is_ascii_whitespace_gives {W : World} {m : Mem} (b : UInt8) :
    Gives W staveStdIr staveStdIr.at.std.string.is_ascii_whitespace
      [.int (b.toNat : Int)] m
      fun v n => v = some (.bool (isAsciiWhitespace b)) ∧ n = m :=
  (is_ascii_whitespace_spec b).gives

theorem is_ascii_hexdigit_spec {W : World} {m : Mem} (b : UInt8) :
    Spec W staveStdIr staveStdIr.at.std.string.is_ascii_hexdigit
      [.int (b.toNat : Int)] m
      fun v n => v = some (.bool (isAsciiHexDigit b)) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.std.string.is_ascii_hexdigit).getD #[]) rfl rfl rfl (Nat.le_refl _) 3 ?_
  have hcall : ∀ K, Callee W staveStdIr (some 2) 6 [.int (b.toNat : Int)] m K ↔
      K (some (.bool (isAsciiDigit b))) m :=
    fun K => Callee.iff (is_ascii_digit_spec b) (x := staveStdIr.std.string.is_ascii_digit)
      rfl rfl (takesU8 b) rfl
  have hor : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .or) (some 6) [some 6, some 6]
      [.int (b.toNat : Int), .int 32] = .val (some (.int ((b ||| 32).toNat : Int))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .or) (some 6) [some 6, some 6] = true)]
    show Act.val (some (Total.run staveStdIr.types 6 6 .or (.int (b.toNat : Int)) (.int ((32 : UInt8).toNat : Int)))) m = _
    rw [runOrU8 rfl]
  have hsub : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .subWrap) (some 6) [some 6, some 6]
      [.int ((b ||| 32).toNat : Int), .int 97] = .val (some (.int (((b ||| 32) - 97).toNat : Int))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .subWrap) (some 6) [some 6, some 6] = true)]
    show Act.val (some (Total.run staveStdIr.types 6 6 .subWrap (.int ((b ||| 32).toNat : Int)) (.int ((97 : UInt8).toNat : Int)))) m = _
    rw [runSubWrapU8 rfl]
  have hlt : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .lt) (some 2) [some 6, some 6]
      [.int (((b ||| 32) - 97).toNat : Int), .int 6] =
      .val (some (.bool (decide ((((b ||| 32) - 97).toNat : Int) < 6)))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .lt) (some 2) [some 6, some 6] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 6 .lt (.int (((b ||| 32) - 97).toNat : Int)) (.int 6))) m = _
    rw [run_lt_int rfl]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr.std.string.is_ascii_hexdigit, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, opnd_int]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, ite_true]
  rw [act_call, wpAct, hcall]
  dsimp only [Names.give, Option.getD_some, wpInsts, wpTerm, Names.opnd, Names.val,
    opnd_int, Val.isTrue]
  simp only [ite_true]
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · simp [isAsciiHexDigit, hd]
    rfl
  · refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false, show staveStdIr.tab = staveStdIr.tables from rfl, valU8Lit]
    rw [hor fill2]
    dsimp only [wpAct, Names.set, Names.val, wpInsts]
    refine ⟨by decide, fun fill3 => ?_⟩
    simp only [ite_true]
    rw [hsub fill3]
    dsimp only [wpAct, Names.set, Names.val, wpInsts]
    refine ⟨by decide, fun fill4 => ?_⟩
    simp only [ite_true]
    rw [hlt fill4]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.bind, Names.val, Option.map_some]
    simp only [ite_true, and_true]
    congr 2
    simp only [isAsciiHexDigit, hd, Bool.false_or]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← u8Or32Sub97Lt6]
    omega

theorem is_ascii_hexdigit_gives {W : World} {m : Mem} (b : UInt8) :
    Gives W staveStdIr staveStdIr.at.std.string.is_ascii_hexdigit
      [.int (b.toNat : Int)] m
      fun v n => v = some (.bool (isAsciiHexDigit b)) ∧ n = m :=
  (is_ascii_hexdigit_spec b).gives

theorem is_ascii_alphanumeric_spec {W : World} {m : Mem} (b : UInt8) :
    Spec W staveStdIr staveStdIr.at.std.string.is_ascii_alphanumeric
      [.int (b.toNat : Int)] m
      fun v n => v = some (.bool (isAsciiAlphanumeric b)) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.std.string.is_ascii_alphanumeric).getD #[]) rfl rfl rfl (Nat.le_refl _) 3 ?_
  have halpha : ∀ K, Callee W staveStdIr (some 2) 7 [.int (b.toNat : Int)] m K ↔
      K (some (.bool (isAsciiAlpha b))) m :=
    fun K => Callee.iff (is_ascii_alpha_spec b) (x := staveStdIr.std.string.is_ascii_alpha)
      rfl rfl (takesU8 b) rfl
  have hdigit : ∀ K, Callee W staveStdIr (some 2) 6 [.int (b.toNat : Int)] m K ↔
      K (some (.bool (isAsciiDigit b))) m :=
    fun K => Callee.iff (is_ascii_digit_spec b) (x := staveStdIr.std.string.is_ascii_digit)
      rfl rfl (takesU8 b) rfl
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr.std.string.is_ascii_alphanumeric, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, opnd_int]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, ite_true]
  rw [act_call, wpAct, halpha]
  dsimp only [Names.give, Option.getD_some, wpInsts, wpTerm, Names.opnd, Names.val,
    opnd_int, Val.isTrue]
  simp only [ite_true]
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · simp [isAsciiAlphanumeric, ha]
    rfl
  · refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false]
    rw [act_call, wpAct, hdigit]
    dsimp only [Names.give, Option.getD_some, wpInsts, wpTerm, Names.opnd, Names.val,
      Names.bind, opnd_int, Option.map_some]
    simp only [ite_true, isAsciiAlphanumeric, ha, Bool.false_or, and_self]

theorem is_ascii_alphanumeric_gives {W : World} {m : Mem} (b : UInt8) :
    Gives W staveStdIr staveStdIr.at.std.string.is_ascii_alphanumeric
      [.int (b.toNat : Int)] m
      fun v n => v = some (.bool (isAsciiAlphanumeric b)) ∧ n = m :=
  (is_ascii_alphanumeric_spec b).gives

end StdBytesProof
