import IrCode.Words
import StaveExtracted.StaveStdIr
import StaveSpecs.StdNumSpec

set_option autoImplicit false

namespace StdNumProof

open Ir Ir.Code StdNumSpec

private theorem wrapCastUnsigned {n : Nat} (z : Int) (h : 0 ≤ z ∧ z < 2 ^ n) :
    (IT.mk false n).wrap ((IT.mk true n).wrap z) = z := by
  unfold IT.wrap IT.rep
  have hmod : z % (2 ^ n : Nat) = z := Int.emod_eq_of_lt h.1 h.2
  simp only [Bool.false_eq_true, false_and, ite_false, true_and, hmod]
  by_cases hs : 2 ^ (n - 1) ≤ z.toNat
  · rw [ite_eq_left hs]
    have hsub : ((z.toNat : Int) - (2 ^ n : Nat)) % (2 ^ n : Nat) = z := by
      have : (z.toNat : Int) - (2 ^ n : Nat) = z + (-1) * (2 ^ n : Nat) := by omega
      rw [this, Int.add_mul_emod_self_right, hmod]
    rw [hsub]
    omega
  · rw [ite_eq_right hs]
    have hzt : (z.toNat : Int) = z := by omega
    rw [hzt, hmod]
    omega

private theorem runSubWrapWrapCast {T : Types} {t1 t2 u : Ty} {n : Nat}
    (h1 : T.key t1 = .int true .w32 ∧ n = 32 ∨ T.key t1 = .int true .w64 ∧ n = 64)
    (h2 : T.key t2 = .int false .w32 ∧ n = 32 ∨ T.key t2 = .int false .w64 ∧ n = 64)
    (x y : Int) (hr : 0 ≤ x - y ∧ x - y < 2 ^ n) :
    Cast.run T t2 .wrap (Total.run T t1 u .subWrap (.int x) (.int y)) = .int (x - y) := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ <;> rcases h2 with ⟨ht2, hn2⟩ | ⟨ht2, hn2⟩
  · show (T.key t2).val ((T.key t2).it.wrap ((T.key t1).val ((T.key t1).it.wrap (x - y))).toInt) = _
    rw [ht1, ht2]
    show Val.int ((IT.mk false 32).wrap ((IT.mk true 32).wrap (x - y))) = Val.int (x - y)
    exact congrArg Val.int (wrapCastUnsigned (x - y) hr)
  · omega
  · omega
  · show (T.key t2).val ((T.key t2).it.wrap ((T.key t1).val ((T.key t1).it.wrap (x - y))).toInt) = _
    rw [ht1, ht2]
    show Val.int ((IT.mk false 64).wrap ((IT.mk true 64).wrap (x - y))) = Val.int (x - y)
    exact congrArg Val.int (wrapCastUnsigned (x - y) hr)

private theorem runCastExactU64 {T : Types} {t : Ty}
    (h : T.key t = .int false .w64 ∨ T.key t = .int false .size) (x : UInt64) :
    Cast.run T t .exact (word x) = word x := by
  have hx := x.toNat_lt
  rcases h with h | h <;>
  · unfold Cast.run
    rw [h]
    show Val.int ((IT.mk false 64).wrap (x.toNat : Int)) = Val.int (x.toNat : Int)
    rw [wrap64 (x.toNat : Int) x (by omega)]

private theorem doSubU32 {m : Mem} (a b : UInt32) :
    Res.act (.int false .w32) m
      (Arith.run (Key.int false .w32).it .sub (Val.int (a.toNat : Int)).toInt (Val.int (b.toNat : Int)).toInt) =
    if b ≤ a then .val (some (.int ((a - b).toNat : Int))) m else .trap .overflow := by
  rw [do_sub32]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  by_cases h : b ≤ a
  · rw [ite_eq_left h]
    have h' := UInt32.le_iff_toNat_le.mp h
    rw [ite_eq_left (by omega)]
    rw [UInt32.toNat_sub_of_le a b h]
    congr 3
    omega
  · rw [ite_eq_right h]
    have h' := mt UInt32.le_iff_toNat_le.mpr h
    rw [ite_eq_right (by omega)]

theorem abs_diff_i32_spec {W : World} {m : Mem} (a b : Int32) :
    Spec W staveStdIr staveStdIr.at.std.math.abs_diff_i32
      [.int a.toInt, .int b.toInt] m
      fun v n => v = some (.int ((absDiffI32Spec a b).toNat : Int)) ∧ n = m := by
  have ha1 : (-2147483648 : Int) ≤ a.toInt := Int32.le_toInt a
  have ha2 : a.toInt ≤ 2147483647 := Int32.toInt_le a
  have hb1 : (-2147483648 : Int) ≤ b.toInt := Int32.le_toInt b
  have hb2 : b.toInt ≤ 2147483647 := Int32.toInt_le b
  refine Spec.of_wp (bs := (Fn.body staveStdIr.std.math.abs_diff_i32).getD #[]) rfl rfl rfl (Nat.le_refl _) 4 ?_
  have hge : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .ge) (some 2) [some 0, some 0]
      [.int a.toInt, .int b.toInt] =
      .val (some (.bool (decide (b.toInt ≤ a.toInt)))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .ge) (some 2) [some 0, some 0] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 0 .ge (.int a.toInt) (.int b.toInt))) m = _
    rw [run_ge_int rfl]
  have hsub : ∀ fill x y, act W.toFixed staveStdIr.tables m fill (.total .subWrap) (some 0) [some 0, some 0]
      [.int x, .int y] =
      .val (some (Total.run staveStdIr.types 0 0 .subWrap (.int x) (.int y))) m := by
    intro fill x y
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .subWrap) (some 0) [some 0, some 0] = true)]
    rfl
  have hwrap : ∀ fill x, act W.toFixed staveStdIr.tables m fill (.cast .wrap) (some 1) [some 0] [x] =
      .val (some (Cast.run staveStdIr.types 1 .wrap x)) m := by
    intro fill x
    rw [act_cast (by rfl : exactOp staveStdIr.tables (.cast .wrap) (some 1) [some 0] = true)]
    rfl
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr, staveStdIr.std.math.abs_diff_i32, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue]
  refine ⟨by decide, fun fill => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
  rw [hge fill]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Option.map_some, Names.bind]
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle : b.toInt ≤ a.toInt := by simpa [decide_eq_true_eq] using h
    refine ⟨by decide, fun fill2 => ?_⟩
    rw [hsub fill2 a.toInt b.toInt]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm]
    refine ⟨by decide, fun fill3 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [hwrap fill3]
    rw [runSubWrapWrapCast (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) a.toInt b.toInt (by omega)]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.bind, Option.map_some]
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    refine ⟨?_, trivial⟩
    rw [absDiffI32SpecToInt, ite_eq_left hle]
  · have hn : ¬ b.toInt ≤ a.toInt := by simpa [decide_eq_false_iff_not] using h
    refine ⟨by decide, fun fill2 => ?_⟩
    rw [hsub fill2 b.toInt a.toInt]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm]
    refine ⟨by decide, fun fill3 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [hwrap fill3]
    rw [runSubWrapWrapCast (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) b.toInt a.toInt (by omega)]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.bind, Option.map_some]
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    refine ⟨?_, trivial⟩
    rw [absDiffI32SpecToInt, ite_eq_right hn]

theorem abs_diff_i32_gives {W : World} {m : Mem} (a b : Int32) :
    Gives W staveStdIr staveStdIr.at.std.math.abs_diff_i32
      [.int a.toInt, .int b.toInt] m
      fun v n => v = some (.int ((absDiffI32Spec a b).toNat : Int)) ∧ n = m :=
  (abs_diff_i32_spec a b).gives

theorem abs_diff_i64_spec {W : World} {m : Mem} (a b : Int64) :
    Spec W staveStdIr staveStdIr.at.std.math.abs_diff_i64
      [.int a.toInt, .int b.toInt] m
      fun v n => v = some (word (absDiffI64Spec a b)) ∧ n = m := by
  have ha1 : (-9223372036854775808 : Int) ≤ a.toInt := Int64.le_toInt a
  have ha2 : a.toInt ≤ 9223372036854775807 := Int64.toInt_le a
  have hb1 : (-9223372036854775808 : Int) ≤ b.toInt := Int64.le_toInt b
  have hb2 : b.toInt ≤ 9223372036854775807 := Int64.toInt_le b
  refine Spec.of_wp (bs := (Fn.body staveStdIr.std.math.abs_diff_i64).getD #[]) rfl rfl rfl (Nat.le_refl _) 4 ?_
  have hge : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .ge) (some 2) [some 3, some 3]
      [.int a.toInt, .int b.toInt] =
      .val (some (.bool (decide (b.toInt ≤ a.toInt)))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .ge) (some 2) [some 3, some 3] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 3 .ge (.int a.toInt) (.int b.toInt))) m = _
    rw [run_ge_int rfl]
  have hsub : ∀ fill x y, act W.toFixed staveStdIr.tables m fill (.total .subWrap) (some 3) [some 3, some 3]
      [.int x, .int y] =
      .val (some (Total.run staveStdIr.types 3 3 .subWrap (.int x) (.int y))) m := by
    intro fill x y
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .subWrap) (some 3) [some 3, some 3] = true)]
    rfl
  have hwrap : ∀ fill x, act W.toFixed staveStdIr.tables m fill (.cast .wrap) (some 4) [some 3] [x] =
      .val (some (Cast.run staveStdIr.types 4 .wrap x)) m := by
    intro fill x
    rw [act_cast (by rfl : exactOp staveStdIr.tables (.cast .wrap) (some 4) [some 3] = true)]
    rfl
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr, staveStdIr.std.math.abs_diff_i64, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue]
  refine ⟨by decide, fun fill => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
  rw [hge fill]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Option.map_some, Names.bind]
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle : b.toInt ≤ a.toInt := by simpa [decide_eq_true_eq] using h
    refine ⟨by decide, fun fill2 => ?_⟩
    rw [hsub fill2 a.toInt b.toInt]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm]
    refine ⟨by decide, fun fill3 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [hwrap fill3]
    rw [runSubWrapWrapCast (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) a.toInt b.toInt (by omega)]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.bind, Option.map_some]
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    refine ⟨?_, trivial⟩
    unfold word
    rw [absDiffI64SpecToInt, ite_eq_left hle]
  · have hn : ¬ b.toInt ≤ a.toInt := by simpa [decide_eq_false_iff_not] using h
    refine ⟨by decide, fun fill2 => ?_⟩
    rw [hsub fill2 b.toInt a.toInt]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm]
    refine ⟨by decide, fun fill3 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [hwrap fill3]
    rw [runSubWrapWrapCast (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) b.toInt a.toInt (by omega)]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.bind, Option.map_some]
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    refine ⟨?_, trivial⟩
    unfold word
    rw [absDiffI64SpecToInt, ite_eq_right hn]

theorem abs_diff_i64_gives {W : World} {m : Mem} (a b : Int64) :
    Gives W staveStdIr staveStdIr.at.std.math.abs_diff_i64
      [.int a.toInt, .int b.toInt] m
      fun v n => v = some (word (absDiffI64Spec a b)) ∧ n = m :=
  (abs_diff_i64_spec a b).gives

theorem abs_diff_u32_spec {W : World} {m : Mem} (a b : UInt32) :
    Spec W staveStdIr staveStdIr.at.std.math.abs_diff_u32
      [.int (a.toNat : Int), .int (b.toNat : Int)] m
      fun v n => v = some (.int ((absDiffU32Spec a b).toNat : Int)) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.std.math.abs_diff_u32).getD #[]) rfl rfl rfl (Nat.le_refl _) 4 ?_
  have hge : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .ge) (some 2) [some 1, some 1]
      [.int (a.toNat : Int), .int (b.toNat : Int)] =
      .val (some (.bool (decide ((b.toNat : Int) ≤ (a.toNat : Int))))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .ge) (some 2) [some 1, some 1] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 1 .ge (.int (a.toNat : Int)) (.int (b.toNat : Int)))) m = _
    rw [run_ge_int rfl]
  have hsub : ∀ fill (x y : UInt32), act W.toFixed staveStdIr.tables m fill (.arith .sub) (some 1) [some 1, some 1]
      [.int (x.toNat : Int), .int (y.toNat : Int)] =
      if y ≤ x then .val (some (.int ((x - y).toNat : Int))) m else .trap .overflow := by
    intro fill x y
    rw [act_arith (by rfl : exactOp staveStdIr.tables (.arith .sub) (some 1) [some 1, some 1] = true)]
    exact doSubU32 x y
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr, staveStdIr.std.math.abs_diff_u32, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue]
  refine ⟨by decide, fun fill => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
  rw [hge fill]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Option.map_some, Names.bind]
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle : b ≤ a := UInt32.le_iff_toNat_le.mpr (by
      have : (b.toNat : Int) ≤ (a.toNat : Int) := by simpa [decide_eq_true_eq] using h
      omega)
    refine ⟨by decide, fun fill2 => ?_⟩
    rw [hsub fill2 a b, ite_eq_left hle]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.bind, Option.map_some]
    refine ⟨?_, rfl⟩
    unfold absDiffU32Spec
    simp [hle]
  · have hlt : a.toNat < b.toNat := by
      have hn : ¬ (b.toNat : Int) ≤ (a.toNat : Int) := by simpa [decide_eq_false_iff_not] using h
      omega
    have hle : a ≤ b := UInt32.le_iff_toNat_le.mpr (by omega)
    have hnot : ¬ b ≤ a := fun hba => by have := UInt32.le_iff_toNat_le.mp hba; omega
    refine ⟨by decide, fun fill2 => ?_⟩
    rw [hsub fill2 b a, ite_eq_left hle]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.bind, Option.map_some]
    refine ⟨?_, rfl⟩
    unfold absDiffU32Spec
    simp [hnot]

theorem abs_diff_u32_gives {W : World} {m : Mem} (a b : UInt32) :
    Gives W staveStdIr staveStdIr.at.std.math.abs_diff_u32
      [.int (a.toNat : Int), .int (b.toNat : Int)] m
      fun v n => v = some (.int ((absDiffU32Spec a b).toNat : Int)) ∧ n = m :=
  (abs_diff_u32_spec a b).gives

theorem abs_diff_u64_spec {W : World} {m : Mem} (a b : UInt64) :
    Spec W staveStdIr staveStdIr.at.std.math.abs_diff_u64
      [word a, word b] m
      fun v n => v = some (word (absDiffU64Spec a b)) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.std.math.abs_diff_u64).getD #[]) rfl rfl rfl (Nat.le_refl _) 4 ?_
  have hge : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .ge) (some 2) [some 4, some 4]
      [word a, word b] =
      .val (some (.bool (decide ((b.toNat : Int) ≤ (a.toNat : Int))))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .ge) (some 2) [some 4, some 4] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 4 .ge (.int (a.toNat : Int)) (.int (b.toNat : Int)))) m = _
    rw [run_ge_int rfl]
  have hsub : ∀ fill (x y : UInt64), act W.toFixed staveStdIr.tables m fill (.arith .sub) (some 4) [some 4, some 4]
      [word x, word y] =
      if y ≤ x then .val (some (word (x - y))) m else .trap .overflow := by
    intro fill x y
    rw [act_arith (by rfl : exactOp staveStdIr.tables (.arith .sub) (some 4) [some 4, some 4] = true)]
    exact do_sub
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr, staveStdIr.std.math.abs_diff_u64, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue]
  refine ⟨by decide, fun fill => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
  rw [hge fill]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Option.map_some, Names.bind]
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle : b ≤ a := UInt64.le_iff_toNat_le.mpr (by
      have : (b.toNat : Int) ≤ (a.toNat : Int) := by simpa [decide_eq_true_eq] using h
      omega)
    refine ⟨by decide, fun fill2 => ?_⟩
    rw [hsub fill2 a b, ite_eq_left hle]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.bind, Option.map_some]
    refine ⟨?_, rfl⟩
    unfold absDiffU64Spec
    simp [hle]
  · have hlt : a.toNat < b.toNat := by
      have hn : ¬ (b.toNat : Int) ≤ (a.toNat : Int) := by simpa [decide_eq_false_iff_not] using h
      omega
    have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (by omega)
    have hnot : ¬ b ≤ a := fun hba => by have := UInt64.le_iff_toNat_le.mp hba; omega
    refine ⟨by decide, fun fill2 => ?_⟩
    rw [hsub fill2 b a, ite_eq_left hle]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.bind, Option.map_some]
    refine ⟨?_, rfl⟩
    unfold absDiffU64Spec
    simp [hnot]

theorem abs_diff_u64_gives {W : World} {m : Mem} (a b : UInt64) :
    Gives W staveStdIr staveStdIr.at.std.math.abs_diff_u64
      [word a, word b] m
      fun v n => v = some (word (absDiffU64Spec a b)) ∧ n = m :=
  (abs_diff_u64_spec a b).gives

theorem abs_diff_usize_spec {W : World} {m : Mem} (a b : UInt64) :
    Spec W staveStdIr staveStdIr.at.std.math.abs_diff_usize
      [word a, word b] m
      fun v n => v = some (word (absDiffUsizeSpec a b)) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.std.math.abs_diff_usize).getD #[]) rfl rfl rfl (Nat.le_refl _) 1 ?_
  have hcast_u64 : ∀ fill (x : UInt64),
      act W.toFixed staveStdIr.tables m fill (.cast .exact) (some 4) [some 5] [word x] =
      .val (some (word x)) m := by
    intro fill x
    rw [act_cast (by rfl : exactOp staveStdIr.tables (.cast .exact) (some 4) [some 5] = true)]
    exact congrArg (fun v => Act.val (some v) m) (runCastExactU64 (Or.inl rfl) x)
  have hcast_sz : ∀ fill (x : UInt64),
      act W.toFixed staveStdIr.tables m fill (.cast .exact) (some 5) [some 4] [word x] =
      .val (some (word x)) m := by
    intro fill x
    rw [act_cast (by rfl : exactOp staveStdIr.tables (.cast .exact) (some 5) [some 4] = true)]
    exact congrArg (fun v => Act.val (some v) m) (runCastExactU64 (Or.inr rfl) x)
  have hhas_u64 : ∀ (x : UInt64), staveStdIr.tab.types.has staveStdIr.tab.types.depth 4 (word x) = true := by
    intro x
    have hx := x.toNat_lt
    show (IT.mk false 64).fits (x.toNat : Int) = true
    simp only [IT.fits, IT.lo, IT.hi, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have htakes : takes staveStdIr.tab.types staveStdIr.std.math.abs_diff_u64.head.params [word a, word b] = true := by
    show (staveStdIr.tab.types.has staveStdIr.tab.types.depth 4 (word a) &&
      (staveStdIr.tab.types.has staveStdIr.tab.types.depth 4 (word b) && true)) = true
    rw [hhas_u64 a, hhas_u64 b]
    rfl
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr.std.math.abs_diff_usize, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
  rw [show staveStdIr.tab = staveStdIr.tables from rfl, hcast_u64 fill1 a]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm]
  refine ⟨by decide, fun fill2 => ?_⟩
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  rw [hcast_u64 fill2 b]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm]
  refine ⟨by decide, fun fill3 => ?_⟩
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  rw [act_call]
  dsimp only [wpAct]
  rw [Callee.iff (abs_diff_u64_spec a b) (rfl : staveStdIr.fn? 3 = some staveStdIr.std.math.abs_diff_u64)
    rfl htakes (by decide)]
  dsimp only [Names.give, Names.val, Option.getD_some, wpInsts, wpTerm]
  refine ⟨by decide, fun fill4 => ?_⟩
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  rw [hcast_sz fill4 (absDiffU64Spec a b)]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Option.map_some]
  exact ⟨rfl, rfl⟩

theorem abs_diff_usize_gives {W : World} {m : Mem} (a b : UInt64) :
    Gives W staveStdIr staveStdIr.at.std.math.abs_diff_usize
      [word a, word b] m
      fun v n => v = some (word (absDiffUsizeSpec a b)) ∧ n = m :=
  (abs_diff_usize_spec a b).gives

end StdNumProof
