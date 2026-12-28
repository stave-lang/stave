import IrCode.Words
import StaveExtracted.StaveStdIr
import StaveSpecs.IrTypesSpec

set_option autoImplicit false

namespace IrTypesProof

open Ir Ir.Code IrTypesSpec

private theorem valU32 (z : Int) : (staveStdIr.tables.types.key 1).val z = .int z := rfl
private theorem valU64 (z : Int) : (staveStdIr.tables.types.key 4).val z = .int z := rfl
private theorem valU16 (z : Int) : (staveStdIr.tables.types.key 7).val z = .int z := rfl
private theorem valBoolF : (staveStdIr.tables.types.key 2).val 0 = .bool false := rfl

private theorem runLeInt {T : Types} {t u : Ty} (h : T.key t = .bool) (a b : Int) :
    Total.run T t u .le (.int a) (.int b) = .bool (decide (a ≤ b)) := by
  show (T.key t).val (if a ≤ b then 1 else 0) = _
  rw [h]
  by_cases k : a ≤ b
  · rw [ite_eq_left k, decide_eq_true k]; rfl
  · rw [ite_eq_right k, decide_eq_false k]; rfl

private theorem runAndU32 {T : Types} {t u : Ty} (h : T.key t = .int false .w32)
    (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hland : Nat.land a b < 2 ^ 32) :
    Total.run T t u .and (.int a) (.int b) = .int (Nat.land a b : Nat) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.land ((T.key t).it.rep a) ((T.key t).it.rep b))) = _
  rw [h]
  simp only [Key.it, IntW.bits]
  have hra : (IT.mk false 32).rep a = a := by
    unfold IT.rep
    simp only [Nat.reducePow]
    omega
  have hrb : (IT.mk false 32).rep b = b := by
    unfold IT.rep
    simp only [Nat.reducePow]
    omega
  rw [hra, hrb]
  unfold IT.wrap IT.rep
  simp only [Bool.false_eq_true, false_and, ite_false, Nat.reducePow]
  change Val.int _ = Val.int _
  congr 1
  omega

private theorem pow2LandLt (k : Nat) (hhi : k ≤ 64) : Nat.land k (k - 1) < 2 ^ 32 := by
  have h : ∀ i : Fin 65, Nat.land i.val (i.val - 1) < 2 ^ 32 := by decide
  exact h ⟨k, Nat.lt_succ_of_le hhi⟩

private theorem pow2RangeIff (k : Nat) (hlo : 2 ≤ k) (hhi : k ≤ 64) :
    (Nat.land k (k - 1) == 0) = decide (k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64) := by
  have h : ∀ i : Fin 65, 2 ≤ i.val →
      (Nat.land i.val (i.val - 1) == 0) =
        decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 8 ∨ i.val = 16 ∨ i.val = 32 ∨ i.val = 64) := by
    decide
  exact h ⟨k, Nat.lt_succ_of_le hhi⟩ hlo

theorem is_char_spec {W : World} {m : Mem} (hi lo : UInt64) :
    Spec W staveStdIr staveStdIr.at.ir.vtypes.is_char [word hi, word lo] m
      fun v n => v = some (.bool (decide (hi = 0 ∧ lo.toNat ≤ 0x10FFFF ∧ ¬(0xD800 ≤ lo.toNat ∧ lo.toNat ≤ 0xDFFF)))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.ir.vtypes.is_char).getD #[]) rfl rfl rfl (Nat.le_refl _) 7 ?_
  have heq0 : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .eq) (some 2) [some 4, some 4]
      [word hi, .int 0] = .val (some (.bool (hi == 0))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .eq) (some 2) [some 4, some 4] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 4 .eq (word hi) (word 0))) m = _
    rw [run_eq, word_same]
  have hle1 : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .le) (some 2) [some 4, some 4]
      [word lo, .int 1114111] = .val (some (.bool (decide ((lo.toNat : Int) ≤ 1114111)))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .le) (some 2) [some 4, some 4] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 4 .le (.int (lo.toNat : Int)) (.int 1114111))) m = _
    rw [runLeInt rfl]
  have hge : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .ge) (some 2) [some 4, some 4]
      [word lo, .int 55296] = .val (some (.bool (decide (55296 ≤ (lo.toNat : Int))))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .ge) (some 2) [some 4, some 4] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 4 .ge (.int (lo.toNat : Int)) (.int 55296))) m = _
    rw [run_ge_int rfl]
  have hle2 : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .le) (some 2) [some 4, some 4]
      [word lo, .int 57343] = .val (some (.bool (decide ((lo.toNat : Int) ≤ 57343)))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .le) (some 2) [some 4, some 4] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 4 .le (.int (lo.toNat : Int)) (.int 57343))) m = _
    rw [runLeInt rfl]
  have hnot : ∀ fill (b : Bool), act W.toFixed staveStdIr.tables m fill (.total .not) (some 2) [some 2]
      [.bool b] = .val (some (.bool (!b))) m := by
    intro fill b
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .not) (some 2) [some 2] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 2 .not (.bool b) (.int 0))) m = _
    rw [run_bool_not rfl]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr, staveStdIr.ir.vtypes.is_char, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int]
  refine ⟨by decide, fun fill => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, opnd_int, valU64, Nat.reduceEqDiff, ite_false, ite_true]
  rw [heq0 fill]
  dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
  refine ⟨fun hhi => ?_, fun hhi => ?_⟩
  · have hhi' : hi = 0 := beq_iff_eq.mp hhi
    refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [hle1 fill2]
    dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
    refine ⟨fun hlo1 => ?_, fun hlo1 => ?_⟩
    · have hlo1' : lo.toNat ≤ 0x10FFFF := by
        have := of_decide_eq_true hlo1
        omega
      refine ⟨by decide, fun fill3 => ?_⟩
      simp only [Nat.reduceEqDiff, ite_false, ite_true]
      rw [hge fill3]
      dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
      refine ⟨fun hsur1 => ?_, fun hsur1 => ?_⟩
      · have hsur1' : 0xD800 ≤ lo.toNat := by
          have := of_decide_eq_true hsur1
          omega
        refine ⟨by decide, fun fill4 => ?_⟩
        simp only [Nat.reduceEqDiff, ite_false, ite_true]
        rw [hle2 fill4]
        dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Option.map_some]
        refine ⟨by decide, fun fill5 => ?_⟩
        simp only [ite_true]
        rw [hnot fill5 (decide ((lo.toNat : Int) ≤ 57343))]
        simp only [Names.val, ite_true, and_true]
        by_cases hsur2 : lo.toNat ≤ 0xDFFF
        · have ht : decide ((lo.toNat : Int) ≤ 57343) = true := decide_eq_true (by omega)
          simp [ht, hhi', hlo1', hsur1', hsur2]
        · have hf : decide ((lo.toNat : Int) ≤ 57343) = false := decide_eq_false (by omega)
          simp [hf, hhi', hlo1', hsur1', hsur2]
      · have hsur1' : ¬ 0xD800 ≤ lo.toNat := by
          have := of_decide_eq_false hsur1
          omega
        refine ⟨by decide, fun fill4 => ?_⟩
        simp only [valBoolF]
        rw [hnot fill4 false]
        simp only [Names.val, ite_true, and_true]
        simp [hhi', hlo1', hsur1']
    · have hlo1' : ¬ lo.toNat ≤ 0x10FFFF := by
        have := of_decide_eq_false hlo1
        omega
      simp [valBoolF, hhi', hlo1']
  · have hhi' : hi ≠ 0 := by
      intro hc
      simp [hc] at hhi
    simp only [valBoolF, ite_true]
    refine ⟨(fun hc => nomatch hc), (fun _ => ?_)⟩
    simp only [hhi', false_and, decide_false, and_true]

theorem is_char_gives {W : World} {m : Mem} (hi lo : UInt64) :
    Gives W staveStdIr staveStdIr.at.ir.vtypes.is_char [word hi, word lo] m
      fun v n => v = some (.bool (decide (hi = 0 ∧ lo.toNat ≤ 0x10FFFF ∧ ¬(0xD800 ≤ lo.toNat ∧ lo.toNat ≤ 0xDFFF)))) ∧ n = m :=
  (is_char_spec hi lo).gives

theorem valid_lanes_spec {W : World} {m : Mem} (n : UInt32) :
    Spec W staveStdIr staveStdIr.at.ir.vtypes.valid_lanes [.int (n.toNat : Int)] m
      fun v r => v = some (.bool (decide (n.toNat = 2 ∨ n.toNat = 4 ∨ n.toNat = 8 ∨ n.toNat = 16 ∨ n.toNat = 32 ∨ n.toNat = 64))) ∧ r = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.ir.vtypes.valid_lanes).getD #[]) rfl rfl rfl (Nat.le_refl _) 5 ?_
  have hge2 : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .ge) (some 2) [some 1, some 1]
      [.int (n.toNat : Int), .int 2] = .val (some (.bool (decide (2 ≤ (n.toNat : Int))))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .ge) (some 2) [some 1, some 1] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 1 .ge (.int (n.toNat : Int)) (.int 2))) m = _
    rw [run_ge_int rfl]
  have hle64 : ∀ fill, act W.toFixed staveStdIr.tables m fill (.total .le) (some 2) [some 1, some 1]
      [.int (n.toNat : Int), .int 64] = .val (some (.bool (decide ((n.toNat : Int) ≤ 64)))) m := by
    intro fill
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .le) (some 2) [some 1, some 1] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 1 .le (.int (n.toNat : Int)) (.int 64))) m = _
    rw [runLeInt rfl]
  have hsub : ∀ fill, act W.toFixed staveStdIr.tables m fill (.arith .sub) (some 1) [some 1, some 1]
      [.int (n.toNat : Int), .int 1] =
      Res.act (.int false .w32) m (Arith.run (Key.int false .w32).it .sub (Val.int (n.toNat : Int)).toInt (Val.int 1).toInt) := by
    intro fill
    rw [act_arith (by rfl : exactOp staveStdIr.tables (.arith .sub) (some 1) [some 1, some 1] = true)]
    rfl
  have hand : ∀ fill (hlo : 2 ≤ n.toNat) (hhi : n.toNat ≤ 64),
      act W.toFixed staveStdIr.tables m fill (.total .and) (some 1) [some 1, some 1]
        [.int (n.toNat : Int), .int ((n.toNat : Int) - 1)] =
      .val (some (.int (Nat.land n.toNat (n.toNat - 1) : Nat))) m := by
    intro fill hlo hhi
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .and) (some 1) [some 1, some 1] = true)]
    have heq : (n.toNat : Int) - 1 = ((n.toNat - 1 : Nat) : Int) := by omega
    rw [heq]
    show Act.val (some (Total.run staveStdIr.types 1 1 .and (.int n.toNat) (.int (n.toNat - 1 : Nat)))) m = _
    rw [runAndU32 rfl n.toNat (n.toNat - 1) (by omega) (by omega) (pow2LandLt n.toNat hhi)]
  have heq0 : ∀ fill (z : Int), act W.toFixed staveStdIr.tables m fill (.total .eq) (some 2) [some 1, some 1]
      [.int z, .int 0] = .val (some (.bool (z == 0))) m := by
    intro fill z
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .eq) (some 2) [some 1, some 1] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 1 .eq (.int z) (.int 0))) m = _
    rw [run_eq, int_same]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr, staveStdIr.ir.vtypes.valid_lanes, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int]
  refine ⟨by decide, fun fill => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, opnd_int, valU32, ite_true]
  rw [hge2 fill]
  dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
  refine ⟨fun hge => ?_, fun hge => ?_⟩
  · have hlo : 2 ≤ n.toNat := by
      have := of_decide_eq_true hge
      omega
    refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [hle64 fill2]
    dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
    refine ⟨fun hle => ?_, fun hle => ?_⟩
    · have hhi : n.toNat ≤ 64 := by
        have := of_decide_eq_true hle
        omega
      refine ⟨by decide, fun fill3 => ?_⟩
      simp only [Nat.reduceEqDiff, ite_false, ite_true]
      rw [hsub fill3, do_sub32]
      have hfit : (1 : Int) ≤ (n.toNat : Int) ∧ (n.toNat : Int) - 1 < 2 ^ 32 := by omega
      rw [ite_eq_left hfit]
      dsimp only [Res.act, Key.val, wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm]
      refine ⟨by decide, fun fill4 => ?_⟩
      simp only [Nat.reduceEqDiff, ite_false, ite_true]
      rw [hand fill4 hlo hhi]
      dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm]
      refine ⟨by decide, fun fill5 => ?_⟩
      simp only [ite_true]
      rw [heq0 fill5 (Nat.land n.toNat (n.toNat - 1) : Nat)]
      simp only [Names.val, ite_true, and_true]
      have hbeq : (((Nat.land n.toNat (n.toNat - 1) : Nat) : Int) == 0) = (Nat.land n.toNat (n.toNat - 1) == 0) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        omega
      rw [hbeq, pow2RangeIff n.toNat hlo hhi]
    · have hhi : ¬ n.toNat ≤ 64 := by
        have := of_decide_eq_false hle
        omega
      have hf : ¬(n.toNat = 2 ∨ n.toNat = 4 ∨ n.toNat = 8 ∨ n.toNat = 16 ∨ n.toNat = 32 ∨ n.toNat = 64) := by omega
      simp only [valBoolF, hf, decide_false, and_true]
  · have hlo : ¬ 2 ≤ n.toNat := by
      have := of_decide_eq_false hge
      omega
    have hf : ¬(n.toNat = 2 ∨ n.toNat = 4 ∨ n.toNat = 8 ∨ n.toNat = 16 ∨ n.toNat = 32 ∨ n.toNat = 64) := by omega
    simp only [valBoolF, ite_true]
    refine ⟨(fun hc => nomatch hc), (fun _ => ?_)⟩
    simp only [hf, decide_false, and_true]

theorem valid_lanes_gives {W : World} {m : Mem} (n : UInt32) :
    Gives W staveStdIr staveStdIr.at.ir.vtypes.valid_lanes [.int (n.toNat : Int)] m
      fun v r => v = some (.bool (decide (n.toNat = 2 ∨ n.toNat = 4 ∨ n.toNat = 8 ∨ n.toNat = 16 ∨ n.toNat = 32 ∨ n.toNat = 64))) ∧ r = m :=
  (valid_lanes_spec n).gives

theorem to_bits_width_spec {W : World} {m : Mem} (n : UInt32) :
    Spec W staveStdIr staveStdIr.at.ir.vtypes.to_bits_width [.int (n.toNat : Int)] m
      fun v r => v = some (.int ((if n.toNat ≤ 8 then 8 else if n.toNat ≤ 16 then 16 else if n.toNat ≤ 32 then 32 else 64) : Int)) ∧ r = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.ir.vtypes.to_bits_width).getD #[]) rfl rfl rfl (Nat.le_refl _) 7 ?_
  have hle : ∀ fill (k : Int), act W.toFixed staveStdIr.tables m fill (.total .le) (some 2) [some 1, some 1]
      [.int (n.toNat : Int), .int k] = .val (some (.bool (decide ((n.toNat : Int) ≤ k)))) m := by
    intro fill k
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .le) (some 2) [some 1, some 1] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 1 .le (.int (n.toNat : Int)) (.int k))) m = _
    rw [runLeInt rfl]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr, staveStdIr.ir.vtypes.to_bits_width, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int]
  refine ⟨by decide, fun fill => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, opnd_int, valU32, ite_true]
  rw [hle fill 8]
  dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
  refine ⟨fun h8 => ?_, fun h8 => ?_⟩
  · have h8' : n.toNat ≤ 8 := by
      have := of_decide_eq_true h8
      omega
    simp [h8']
  · have h8' : ¬ n.toNat ≤ 8 := by
      have := of_decide_eq_false h8
      omega
    refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [hle fill2 16]
    dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
    refine ⟨fun h16 => ?_, fun h16 => ?_⟩
    · have h16' : n.toNat ≤ 16 := by
        have := of_decide_eq_true h16
        omega
      simp [h8', h16']
    · have h16' : ¬ n.toNat ≤ 16 := by
        have := of_decide_eq_false h16
        omega
      refine ⟨by decide, fun fill3 => ?_⟩
      simp only [Nat.reduceEqDiff, ite_false, ite_true]
      rw [hle fill3 32]
      dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
      refine ⟨fun h32 => ?_, fun h32 => ?_⟩
      · have h32' : n.toNat ≤ 32 := by
          have := of_decide_eq_true h32
          omega
        simp [h8', h16', h32']
      · have h32' : ¬ n.toNat ≤ 32 := by
          have := of_decide_eq_false h32
          omega
        simp [h8', h16', h32']

theorem to_bits_width_gives {W : World} {m : Mem} (n : UInt32) :
    Gives W staveStdIr staveStdIr.at.ir.vtypes.to_bits_width [.int (n.toNat : Int)] m
      fun v r => v = some (.int ((if n.toNat ≤ 8 then 8 else if n.toNat ≤ 16 then 16 else if n.toNat ≤ 32 then 32 else 64) : Int)) ∧ r = m :=
  (to_bits_width_spec n).gives

theorem cast_kind_spec {W : World} {m : Mem} (op : UInt16) :
    Spec W staveStdIr staveStdIr.at.ir.vtypes.cast_kind [.int (op.toNat : Int)] m
      fun v r => v = some (.int (castKindSpec op : Int)) ∧ r = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.ir.vtypes.cast_kind).getD #[]) rfl rfl rfl (Nat.le_refl _) 6 ?_
  have heq : ∀ fill (k : Int), act W.toFixed staveStdIr.tables m fill (.total .eq) (some 2) [some 7, some 7]
      [.int (op.toNat : Int), .int k] = .val (some (.bool ((op.toNat : Int) == k))) m := by
    intro fill k
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .eq) (some 2) [some 7, some 7] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 7 .eq (.int (op.toNat : Int)) (.int k))) m = _
    rw [run_eq, int_same]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr, staveStdIr.ir.vtypes.cast_kind, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, opnd_int, valU16, ite_true]
  rw [heq fill1 56]
  dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
  refine ⟨fun h56 => ?_, fun h56 => ?_⟩
  · have h56' : op.toNat = 56 := by have := beq_iff_eq.mp h56; omega
    simp only [castKindSpec, h56', ite_true, and_true]; rfl
  · have h56' : op.toNat ≠ 56 := by intro hc; simp [hc] at h56
    refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [heq fill2 60]
    dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
    refine ⟨fun h60 => ?_, fun h60 => ?_⟩
    · have h60' : op.toNat = 60 := by have := beq_iff_eq.mp h60; omega
      simp only [castKindSpec, h60', ite_true, and_true]; rfl
    · have h60' : op.toNat ≠ 60 := by intro hc; simp [hc] at h60
      refine ⟨by decide, fun fill3 => ?_⟩
      simp only [Nat.reduceEqDiff, ite_false, ite_true]
      rw [heq fill3 58]
      dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
      refine ⟨fun h58 => ?_, fun h58 => ?_⟩
      · have h58' : op.toNat = 58 := by have := beq_iff_eq.mp h58; omega
        simp only [castKindSpec, h58', ite_true, and_true]; rfl
      · have h58' : op.toNat ≠ 58 := by intro hc; simp [hc] at h58
        refine ⟨by decide, fun fill4 => ?_⟩
        simp only [Nat.reduceEqDiff, ite_false, ite_true]
        rw [heq fill4 57]
        dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
        refine ⟨fun h57 => ?_, fun h57 => ?_⟩
        · have h57' : op.toNat = 57 := by have := beq_iff_eq.mp h57; omega
          simp only [castKindSpec, h57', ite_true, and_true]; rfl
        · have h57' : op.toNat ≠ 57 := by intro hc; simp [hc] at h57
          refine ⟨by decide, fun fill5 => ?_⟩
          simp only [Nat.reduceEqDiff, ite_false, ite_true]
          rw [heq fill5 59]
          dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
          refine ⟨fun h59 => ?_, fun h59 => ?_⟩
          · have h59' : op.toNat = 59 := by have := beq_iff_eq.mp h59; omega
            simp only [castKindSpec, h59', ite_true, and_true]; rfl
          · have h59' : op.toNat ≠ 59 := by intro hc; simp [hc] at h59
            simp only [castKindSpec, h56', h60', h58', h57', h59', ite_false, and_true]; rfl

theorem cast_kind_gives {W : World} {m : Mem} (op : UInt16) :
    Gives W staveStdIr staveStdIr.at.ir.vtypes.cast_kind [.int (op.toNat : Int)] m
      fun v r => v = some (.int (castKindSpec op : Int)) ∧ r = m :=
  (cast_kind_spec op).gives

theorem digits_spec {W : World} {m : Mem} (f : UInt32) :
    Spec W staveStdIr staveStdIr.at.ir.vtypes.digits [.int (f.toNat : Int)] m
      fun v r => v = some (.int (digitsSpec f : Int)) ∧ r = m := by
  refine Spec.of_wp (bs := (Fn.body staveStdIr.ir.vtypes.digits).getD #[]) rfl rfl rfl (Nat.le_refl _) 7 ?_
  have heq : ∀ fill (k : Int), act W.toFixed staveStdIr.tables m fill (.total .eq) (some 2) [some 1, some 1]
      [.int (f.toNat : Int), .int k] = .val (some (.bool ((f.toNat : Int) == k))) m := by
    intro fill k
    rw [act_total (by rfl : exactOp staveStdIr.tables (.total .eq) (some 2) [some 1, some 1] = true)]
    show Act.val (some (Total.run staveStdIr.types 2 1 .eq (.int (f.toNat : Int)) (.int k))) m = _
    rw [run_eq, int_same]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    staveStdIr, staveStdIr.ir.vtypes.digits, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, opnd_int, valU32, ite_true]
  rw [heq fill1 0]
  dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have h0' : f.toNat = 0 := by have := beq_iff_eq.mp h0; omega
    simp [digitsSpec, h0']
  · have h0' : f.toNat ≠ 0 := by intro hc; simp [hc] at h0
    refine ⟨by decide, fun fill2 => ?_⟩
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [heq fill2 3]
    dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · have h3' : f.toNat = 3 := by have := beq_iff_eq.mp h3; omega
      simp [digitsSpec, h3']
    · have h3' : f.toNat ≠ 3 := by intro hc; simp [hc] at h3
      refine ⟨by decide, fun fill3 => ?_⟩
      simp only [Nat.reduceEqDiff, ite_false, ite_true]
      rw [heq fill3 1]
      dsimp only [wpAct, Names.set, Names.bind, Names.val, wpInsts, wpTerm, Val.isTrue, Names.opnd, opnd_int]
      refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · have h1' : f.toNat = 1 := by have := beq_iff_eq.mp h1; omega
        simp [digitsSpec, h1']
      · have h1' : f.toNat ≠ 1 := by intro hc; simp [hc] at h1
        simp [digitsSpec, h0', h3', h1']

theorem digits_gives {W : World} {m : Mem} (f : UInt32) :
    Gives W staveStdIr staveStdIr.at.ir.vtypes.digits [.int (f.toNat : Int)] m
      fun v r => v = some (.int (digitsSpec f : Int)) ∧ r = m :=
  (digits_spec f).gives

end IrTypesProof
