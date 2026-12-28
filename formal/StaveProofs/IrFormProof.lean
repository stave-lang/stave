import IrCode.Words
import StaveExtracted.StaveStdIr
import StaveSpecs.IrFormSpec

set_option autoImplicit false

namespace IrFormProof

open Ir Ir.Code IrFormSpec

private theorem runLeBool {T : Types} {t u : Ty} (h : T.key t = .bool) (x y : Int) :
    Total.run T t u .le (.int x) (.int y) = .bool (decide (x ≤ y)) := by
  show (T.key t).val (if x ≤ y then 1 else 0) = _
  rw [h]
  by_cases k : x ≤ y
  · rw [ite_eq_left k, decide_eq_true k]; rfl
  · rw [ite_eq_right k, decide_eq_false k]; rfl

private theorem actGeU8 {W : World} {m : Mem} (fill : Raw) (x y : Int) :
    act W.toFixed staveStdIr.tables m fill (.total .ge) (some 2) [some 6, some 6]
      [.int x, .int y] =
      .val (some (.bool (decide (y ≤ x)))) m := by
  rw [act_total (by rfl : exactOp staveStdIr.tables (.total .ge) (some 2) [some 6, some 6] = true)]
  show Act.val (some (Total.run staveStdIr.types 2 6 .ge (.int x) (.int y))) m = _
  rw [run_ge_int rfl]

private theorem actLeU8 {W : World} {m : Mem} (fill : Raw) (x y : Int) :
    act W.toFixed staveStdIr.tables m fill (.total .le) (some 2) [some 6, some 6]
      [.int x, .int y] =
      .val (some (.bool (decide (x ≤ y)))) m := by
  rw [act_total (by rfl : exactOp staveStdIr.tables (.total .le) (some 2) [some 6, some 6] = true)]
  show Act.val (some (Total.run staveStdIr.types 2 6 .le (.int x) (.int y))) m = _
  rw [runLeBool rfl]

private theorem actEqU8 {W : World} {m : Mem} (fill : Raw) (x y : Int) :
    act W.toFixed staveStdIr.tables m fill (.total .eq) (some 2) [some 6, some 6]
      [.int x, .int y] =
      .val (some (.bool (x == y))) m := by
  rw [act_total (by rfl : exactOp staveStdIr.tables (.total .eq) (some 2) [some 6, some 6] = true)]
  show Act.val (some (Total.run staveStdIr.types 2 6 .eq (.int x) (.int y))) m = _
  rw [run_eq, int_same]

private theorem actEqU32 {W : World} {m : Mem} (fill : Raw) (x y : Int) :
    act W.toFixed staveStdIr.tables m fill (.total .eq) (some 2) [some 1, some 1]
      [.int x, .int y] =
      .val (some (.bool (x == y))) m := by
  rw [act_total (by rfl : exactOp staveStdIr.tables (.total .eq) (some 2) [some 1, some 1] = true)]
  show Act.val (some (Total.run staveStdIr.types 2 1 .eq (.int x) (.int y))) m = _
  rw [run_eq, int_same]

private theorem valK1 (z : Int) : (staveStdIr.tables.types.key 1).val z = .int z := rfl
private theorem valK6 (z : Int) : (staveStdIr.tables.types.key 6).val z = .int z := rfl
private theorem valK2 (z : Int) : (staveStdIr.tables.types.key 2).val z = .bool (z != 0) := rfl
private theorem staveStdIrTab : staveStdIr.tab = staveStdIr.tables := rfl

private theorem takesU8 (c : UInt8) :
    takes staveStdIr.types [6] [.int (c.toNat : Int)] = true := by
  have hc := c.toNat_lt
  unfold takes
  rw [show staveStdIr.types.depth = 9 from rfl]
  simp only [Types.has]
  rw [show staveStdIr.types.key 6 = .int false .w8 from rfl]
  simp only [IT.fits, IT.lo, IT.hi, Bool.false_eq_true, ite_false, decide_eq_true_eq, Bool.and_eq_true]
  change (0 ≤ (c.toNat : Int) ∧ (c.toNat : Int) ≤ 2 ^ 8 - 1) ∧ takes staveStdIr.types [] [] = true
  exact ⟨⟨by omega, by omega⟩, rfl⟩

theorem is_alpha_spec {W : World} {m : Mem} (c : UInt8) :
    Spec W staveStdIr staveStdIr.at.ir.bytes.is_alpha [.int (c.toNat : Int)] m
      fun v n => v = some (.bool (decide ((65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122)))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.ir.bytes.is_alpha).getD #[]) rfl rfl rfl (Nat.le_refl _) 7 ?_
  rw [staveStdIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr.ir.bytes.is_alpha, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, ite_true, opnd_int, valK6, valK2]
  rw [actGeU8 fill1 (c.toNat : Int) 65]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
  simp only [ite_true]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h65 : 65 ≤ c.toNat := by
      simp only [decide_eq_true_eq] at h1; omega
    refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false]
    rw [actLeU8 fill2 (c.toNat : Int) 90]
    dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
    simp only [ite_true, ite_false, Nat.reduceEqDiff]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have h90 : c.toNat ≤ 90 := by
        simp only [decide_eq_true_eq] at h2; omega
      simp [h65, h90]
    · have h90 : 90 < c.toNat := by
        simp only [decide_eq_false_iff_not] at h2; omega
      refine ⟨by decide, fun fill3 => ?_⟩
      rw [actGeU8 fill3 (c.toNat : Int) 97]
      dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
      simp only [ite_true, ite_false, Nat.reduceEqDiff]
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩
      · have h97 : 97 ≤ c.toNat := by
          simp only [decide_eq_true_eq] at h3; omega
        refine ⟨by decide, fun fill4 => ?_⟩
        rw [actLeU8 fill4 (c.toNat : Int) 122]
        dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Option.map_some]
        simp only [ite_true, Option.some.injEq, Val.bool.injEq, and_true]
        by_cases h122 : c.toNat ≤ 122 <;> simp [Nat.not_le_of_lt h90, h97, h122] <;> omega
      · have h97 : c.toNat < 97 := by
          simp only [decide_eq_false_iff_not] at h3; omega
        simp only [Option.some.injEq, Val.bool.injEq, and_true]
        have hn90 : ¬ c.toNat ≤ 90 := by omega
        have hn97 : ¬ 97 ≤ c.toNat := by omega
        simp [hn90, hn97]
  · have h65 : c.toNat < 65 := by
      simp only [decide_eq_false_iff_not] at h1; omega
    dsimp only [Names.bind, Names.val]
    simp only [ite_true, bne_self_eq_false]
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false]
    rw [actGeU8 fill2 (c.toNat : Int) 97]
    dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
    simp only [ite_true, ite_false, Nat.reduceEqDiff]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · simp only [decide_eq_true_eq] at h2; omega
    · simp only [Option.some.injEq, Val.bool.injEq, and_true]
      have hn65 : ¬ 65 ≤ c.toNat := by omega
      have hn97 : ¬ 97 ≤ c.toNat := by omega
      simp [hn65, hn97]

theorem is_alpha_gives {W : World} {m : Mem} (c : UInt8) :
    Gives W staveStdIr staveStdIr.at.ir.bytes.is_alpha [.int (c.toNat : Int)] m
      fun v n => v = some (.bool (decide ((65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122)))) ∧ n = m :=
  (is_alpha_spec c).gives

theorem is_digit_spec {W : World} {m : Mem} (c : UInt8) :
    Spec W staveStdIr staveStdIr.at.ir.bytes.is_digit [.int (c.toNat : Int)] m
      fun v n => v = some (.bool (decide (48 ≤ c.toNat ∧ c.toNat ≤ 57))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.ir.bytes.is_digit).getD #[]) rfl rfl rfl (Nat.le_refl _) 3 ?_
  rw [staveStdIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr.ir.bytes.is_digit, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, ite_true, opnd_int, valK6, valK2]
  rw [actGeU8 fill1 (c.toNat : Int) 48]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
  simp only [ite_true]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h48 : 48 ≤ c.toNat := by
      simp only [decide_eq_true_eq] at h1; omega
    refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false]
    rw [actLeU8 fill2 (c.toNat : Int) 57]
    dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Option.map_some]
    simp only [ite_true, Option.some.injEq, Val.bool.injEq, and_true]
    by_cases h57 : c.toNat ≤ 57 <;> simp [h48, h57] <;> omega
  · have h48 : c.toNat < 48 := by
      simp only [decide_eq_false_iff_not] at h1; omega
    dsimp only [Names.bind, Names.val]
    simp only [ite_true, Option.some.injEq, Val.bool.injEq, and_true]
    have hn48 : ¬ 48 ≤ c.toNat := by omega
    simp [hn48]

theorem is_digit_gives {W : World} {m : Mem} (c : UInt8) :
    Gives W staveStdIr staveStdIr.at.ir.bytes.is_digit [.int (c.toNat : Int)] m
      fun v n => v = some (.bool (decide (48 ≤ c.toNat ∧ c.toNat ≤ 57))) ∧ n = m :=
  (is_digit_spec c).gives

theorem is_lower_hex_spec {W : World} {m : Mem} (c : UInt8) :
    Spec W staveStdIr staveStdIr.at.ir.bytes.is_lower_hex [.int (c.toNat : Int)] m
      fun v n => v = some (.bool (decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102)))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.ir.bytes.is_lower_hex).getD #[]) rfl rfl rfl (Nat.le_refl _) 5 ?_
  rw [staveStdIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr.ir.bytes.is_lower_hex, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int]
  refine ⟨by decide, fun _ => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, ite_true, opnd_int, valK6, valK2]
  rw [act_call]
  dsimp only [wpAct]
  rw [Callee.iff (is_digit_spec c) (x := staveStdIr.ir.bytes.is_digit) rfl rfl (takesU8 c) rfl]
  dsimp only [Names.give, Names.bind, Option.getD_some, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
  simp only [ite_true]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · simp only [decide_eq_true_eq] at h1
    simp [h1]
  · have hnd : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
      simp only [decide_eq_false_iff_not] at h1; exact h1
    refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false]
    rw [actGeU8 fill2 (c.toNat : Int) 97]
    dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
    simp only [ite_true, ite_false, Nat.reduceEqDiff]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have h97 : 97 ≤ c.toNat := by
        simp only [decide_eq_true_eq] at h2; omega
      refine ⟨by decide, fun fill3 => ?_⟩
      rw [actLeU8 fill3 (c.toNat : Int) 102]
      dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Option.map_some]
      simp only [ite_true, Option.some.injEq, Val.bool.injEq, and_true]
      by_cases h102 : c.toNat ≤ 102 <;> simp [hnd, h97, h102] <;> omega
    · have h97 : c.toNat < 97 := by
        simp only [decide_eq_false_iff_not] at h2; omega
      simp only [Option.some.injEq, Val.bool.injEq, and_true]
      have hn97 : ¬ 97 ≤ c.toNat := by omega
      simp [hnd, hn97]

theorem is_lower_hex_gives {W : World} {m : Mem} (c : UInt8) :
    Gives W staveStdIr staveStdIr.at.ir.bytes.is_lower_hex [.int (c.toNat : Int)] m
      fun v n => v = some (.bool (decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102)))) ∧ n = m :=
  (is_lower_hex_spec c).gives

theorem is_ws_byte_spec {W : World} {m : Mem} (b : UInt8) :
    Spec W staveStdIr staveStdIr.at.ir.bytes.is_ws_byte [.int (b.toNat : Int)] m
      fun v n => v = some (.bool (decide (b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.ir.bytes.is_ws_byte).getD #[]) rfl rfl rfl (Nat.le_refl _) 5 ?_
  rw [staveStdIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr.ir.bytes.is_ws_byte, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, ite_true, opnd_int, valK6, valK2]
  rw [actEqU8 fill1 (b.toNat : Int) 32]
  dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
  simp only [ite_true]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h32 : b.toNat = 32 := by
      simp only [beq_iff_eq] at h1; omega
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    simp [h32]
  · have h32 : b.toNat ≠ 32 := by
      intro heq; simp [heq] at h1
    refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false]
    rw [actEqU8 fill2 (b.toNat : Int) 9]
    dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
    simp only [ite_true, ite_false, Nat.reduceEqDiff]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have h9 : b.toNat = 9 := by
        simp only [beq_iff_eq] at h2; omega
      simp [h9]
    · have h9 : b.toNat ≠ 9 := by
        intro heq; simp [heq] at h2
      refine ⟨by decide, fun fill3 => ?_⟩
      rw [actEqU8 fill3 (b.toNat : Int) 13]
      dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Option.map_some]
      simp only [ite_true, Option.some.injEq, Val.bool.injEq, and_true]
      by_cases h13 : b.toNat = 13 <;> simp [h32, h9, h13]
      exact_mod_cast h13

theorem is_ws_byte_gives {W : World} {m : Mem} (b : UInt8) :
    Gives W staveStdIr staveStdIr.at.ir.bytes.is_ws_byte [.int (b.toNat : Int)] m
      fun v n => v = some (.bool (decide (b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13))) ∧ n = m :=
  (is_ws_byte_spec b).gives

theorem is_word_byte_spec {W : World} {m : Mem} (c : UInt8) :
    Spec W staveStdIr staveStdIr.at.ir.bytes.is_word_byte [.int (c.toNat : Int)] m
      fun v n => v = some (.bool (isWordByteSpec c)) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.ir.bytes.is_word_byte).getD #[]) rfl rfl rfl (Nat.le_refl _) 7 ?_
  rw [staveStdIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr.ir.bytes.is_word_byte, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int]
  refine ⟨by decide, fun _ => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, ite_true, opnd_int, valK6, valK2]
  rw [act_call]
  dsimp only [wpAct]
  rw [Callee.iff (is_alpha_spec c) (x := staveStdIr.ir.bytes.is_alpha) rfl rfl (takesU8 c) rfl]
  dsimp only [Names.give, Names.bind, Option.getD_some, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
  simp only [ite_true]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have ha : isAlphaSpec c = true := h1
    refine ⟨fun _ => ⟨fun _ => ?_, fun h => by cases h⟩, fun h => by cases h⟩
    simp [isWordByteSpec, ha]
  · have ha : isAlphaSpec c = false := h1
    refine ⟨by decide, fun _ => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false]
    rw [act_call]
    dsimp only [wpAct]
    rw [Callee.iff (is_digit_spec c) (x := staveStdIr.ir.bytes.is_digit) rfl rfl (takesU8 c) rfl]
    dsimp only [Names.give, Names.bind, Option.getD_some, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have hd : isDigitSpec c = true := h2
      refine ⟨fun _ => ?_, fun h => by cases h⟩
      simp [isWordByteSpec, ha, hd]
    · have hd : isDigitSpec c = false := h2
      refine ⟨by decide, fun fill3 => ?_⟩
      rw [actEqU8 fill3 (c.toNat : Int) 95]
      dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
      simp only [ite_true, ite_false, Nat.reduceEqDiff]
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩
      · have h95 : c = 95 := by
          apply UInt8.toNat_inj.mp
          simp only [beq_iff_eq] at h3
          change c.toNat = 95
          omega
        simp [isWordByteSpec, h95]
      · have h95 : c ≠ 95 := by
          intro heq
          have : c.toNat = 95 := congrArg UInt8.toNat heq
          simp [this] at h3
        refine ⟨by decide, fun fill4 => ?_⟩
        rw [actEqU8 fill4 (c.toNat : Int) 46]
        dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Option.map_some]
        simp only [ite_true, Option.some.injEq, Val.bool.injEq, and_true]
        have h46 : ((c.toNat : Int) == 46) = (c == 46) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
          constructor
          · intro h; apply UInt8.toNat_inj.mp; change c.toNat = 46; omega
          · intro h; rw [h]; rfl
        rw [h46]
        simp [isWordByteSpec, ha, hd, h95]

theorem is_word_byte_gives {W : World} {m : Mem} (c : UInt8) :
    Gives W staveStdIr staveStdIr.at.ir.bytes.is_word_byte [.int (c.toNat : Int)] m
      fun v n => v = some (.bool (isWordByteSpec c)) ∧ n = m :=
  (is_word_byte_spec c).gives

theorem int_width_spec {W : World} {m : Mem} (bits : UInt32) :
    Spec W staveStdIr staveStdIr.at.int_width [.int (bits.toNat : Int)] m
      fun v n => v = some (.int (intWidthSpec bits : Int)) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.int_width).getD #[]) rfl rfl rfl (Nat.le_refl _) 4 ?_
  rw [staveStdIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr.int_width, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, ite_true, opnd_int, valK1]
  rw [actEqU32 fill1 (bits.toNat : Int) 0]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
  simp only [ite_true]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have hb0 : bits.toNat = 0 := by
      simp only [beq_iff_eq] at h0; omega
    simp [intWidthSpec, hb0]
  · have hb0 : bits.toNat ≠ 0 := by
      intro heq; simp [heq] at h0
    refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false]
    rw [actEqU32 fill2 (bits.toNat : Int) 1]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
    simp only [ite_true]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have hb1 : bits.toNat = 1 := by
        simp only [beq_iff_eq] at h1; omega
      simp [intWidthSpec, hb1]
    · have hb1 : bits.toNat ≠ 1 := by
        intro heq; simp [heq] at h1
      refine ⟨by decide, fun fill3 => ?_⟩
      simp only [Nat.reduceEqDiff, ite_false]
      rw [actEqU32 fill3 (bits.toNat : Int) 2]
      dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Option.map_some]
      simp only [ite_true]
      refine ⟨fun h2 => ?_, fun h2 => ?_⟩
      · have hb2 : bits.toNat = 2 := by
          simp only [beq_iff_eq] at h2; omega
        simp [intWidthSpec, hb2]
      · have hb2 : bits.toNat ≠ 2 := by
          intro heq; simp [heq] at h2
        simp [intWidthSpec, hb0, hb1, hb2]

theorem int_width_gives {W : World} {m : Mem} (bits : UInt32) :
    Gives W staveStdIr staveStdIr.at.int_width [.int (bits.toNat : Int)] m
      fun v n => v = some (.int (intWidthSpec bits : Int)) ∧ n = m :=
  (int_width_spec bits).gives

end IrFormProof
