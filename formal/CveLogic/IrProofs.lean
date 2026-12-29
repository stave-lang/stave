import IrCode.Words
import CveLogic.Extracted
import CveLogic.Lane1Spec
import CveLogic.Lane2Spec
import CveLogic.Lane3Spec
import CveLogic.Lane4Spec
import CveLogic.Lane5Spec
import CveLogic.Lane6Spec

set_option autoImplicit false

namespace CveLogic.IrProofs

open Ir Ir.Code

private theorem cveLogicIrTab : cveLogicIr.tab = cveLogicIr.tables := rfl
private theorem valK0 (z : Int) : (cveLogicIr.tables.types.key 0).val z = .int z := rfl
private theorem valK1 (z : Int) : (cveLogicIr.tables.types.key 1).val z = .bool (z != 0) := rfl

private theorem ui32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  exact UInt32.toNat_inj.mp h

private theorem ui64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  exact UInt64.toNat_inj.mp h

private theorem actAndU32 {W : World} {m : Mem} (fill : Raw) (a b : UInt32) :
    act W.toFixed cveLogicIr.tables m fill (.total .and) (some 0) [some 0, some 0]
      [.int (a.toNat : Int), .int (b.toNat : Int)] =
      .val (some (.int ((a &&& b).toNat : Int))) m := by
  rw [act_total (by rfl : exactOp cveLogicIr.tables (.total .and) (some 0) [some 0, some 0] = true)]
  show Act.val (some ((Key.int false .w32).val ((IT.mk false 32).wrap
    (Nat.land ((IT.mk false 32).rep (a.toNat : Int)) ((IT.mk false 32).rep (b.toNat : Int)))))) m = _
  have ha : (IT.mk false 32).rep (a.toNat : Int) = a.toNat := by
    unfold IT.rep
    have hlt := a.toNat_lt
    have hmod : (a.toNat : Int) % (2 ^ 32 : Nat) = a.toNat :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    exact Int.toNat_natCast a.toNat
  have hb : (IT.mk false 32).rep (b.toNat : Int) = b.toNat := by
    unfold IT.rep
    have hlt := b.toNat_lt
    have hmod : (b.toNat : Int) % (2 ^ 32 : Nat) = b.toNat :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    exact Int.toNat_natCast b.toNat
  rw [ha, hb]
  have hland : Nat.land a.toNat b.toNat = (a &&& b).toNat := by
    change a.toNat &&& b.toNat = (a &&& b).toNat
    exact (UInt32.toNat_and a b).symm
  rw [hland]
  have hlt := (a &&& b).toNat_lt
  have hwrap : (IT.mk false 32).wrap ((a &&& b).toNat : Int) = ((a &&& b).toNat : Int) := by
    unfold IT.wrap IT.rep
    simp only [Bool.false_eq_true, false_and, ite_false]
    have hmod : ((a &&& b).toNat : Int) % (2 ^ 32 : Nat) = ((a &&& b).toNat : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod, Int.toNat_natCast]
  rw [hwrap]
  rfl

private theorem actNeU32 {W : World} {m : Mem} (fill : Raw) (x y : Int) :
    act W.toFixed cveLogicIr.tables m fill (.total .ne) (some 1) [some 0, some 0]
      [.int x, .int y] =
      .val (some (.bool (x != y))) m := by
  rw [act_total (by rfl : exactOp cveLogicIr.tables (.total .ne) (some 1) [some 0, some 0] = true)]
  show Act.val (some (.bool (!(x == y)))) m = Act.val (some (.bool (x != y))) m
  rfl

private theorem actEqU32 {W : World} {m : Mem} (fill : Raw) (x y : Int) :
    act W.toFixed cveLogicIr.tables m fill (.total .eq) (some 1) [some 0, some 0]
      [.int x, .int y] =
      .val (some (.bool (x == y))) m := by
  rw [act_total (by rfl : exactOp cveLogicIr.tables (.total .eq) (some 1) [some 0, some 0] = true)]
  show Act.val (some (.bool (x == y))) m = Act.val (some (.bool (x == y))) m
  rfl

private theorem actLtU64 {W : World} {m : Mem} (fill : Raw) (x y : Int) :
    act W.toFixed cveLogicIr.tables m fill (.total .lt) (some 1) [some 2, some 2]
      [.int x, .int y] =
      .val (some (.bool (decide (x < y)))) m := by
  rw [act_total (by rfl : exactOp cveLogicIr.tables (.total .lt) (some 1) [some 2, some 2] = true)]
  show Act.val (some ((Key.bool).val (if x < y then 1 else 0))) m = _
  by_cases h : x < y
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

private theorem actLeU64 {W : World} {m : Mem} (fill : Raw) (x y : Int) :
    act W.toFixed cveLogicIr.tables m fill (.total .le) (some 1) [some 2, some 2]
      [.int x, .int y] =
      .val (some (.bool (decide (x ≤ y)))) m := by
  rw [act_total (by rfl : exactOp cveLogicIr.tables (.total .le) (some 1) [some 2, some 2] = true)]
  show Act.val (some ((Key.bool).val (if x ≤ y then 1 else 0))) m = _
  by_cases h : x ≤ y
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

private theorem actNeU64 {W : World} {m : Mem} (fill : Raw) (x y : Int) :
    act W.toFixed cveLogicIr.tables m fill (.total .ne) (some 1) [some 2, some 2]
      [.int x, .int y] =
      .val (some (.bool (x != y))) m := by
  rw [act_total (by rfl : exactOp cveLogicIr.tables (.total .ne) (some 1) [some 2, some 2] = true)]
  show Act.val (some (.bool (!(x == y)))) m = Act.val (some (.bool (x != y))) m
  rfl

private theorem actAddWrapU64 {W : World} {m : Mem} (fill : Raw) (a b : UInt64) :
    act W.toFixed cveLogicIr.tables m fill (.total .addWrap) (some 2) [some 2, some 2]
      [.int (a.toNat : Int), .int (b.toNat : Int)] =
      .val (some (.int ((a + b).toNat : Int))) m := by
  rw [act_total (by rfl : exactOp cveLogicIr.tables (.total .addWrap) (some 2) [some 2, some 2] = true)]
  show Act.val (some ((Key.int false .w64).val ((IT.mk false 64).wrap ((a.toNat : Int) + (b.toNat : Int))))) m = _
  have hwrap : (IT.mk false 64).wrap ((a.toNat : Int) + (b.toNat : Int)) = ((a + b).toNat : Int) := by
    unfold IT.wrap IT.rep
    simp only [Bool.false_eq_true, false_and, ite_false]
    have hnat : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
    have hmod : (((a.toNat : Int) + (b.toNat : Int)) % (2 ^ 64 : Nat)) = (((a.toNat + b.toNat) % 2 ^ 64 : Nat) : Int) := by
      omega
    rw [hmod, Int.toNat_natCast, hnat]
  rw [hwrap]
  rfl

private theorem actNotBool {W : World} {m : Mem} (fill : Raw) (b : Bool) :
    act W.toFixed cveLogicIr.tables m fill (.total .not) (some 1) [some 1] [.bool b] =
      .val (some (.bool (!b))) m := by
  rw [act_total (by rfl : exactOp cveLogicIr.tables (.total .not) (some 1) [some 1] = true)]
  cases b <;> rfl

theorem cve_2022_0492_vuln_ir_spec {W : World} {m : Mem}
    (flags requiredMask : UInt32) (inInitNs : Bool) :
    Spec W cveLogicIr cveLogicIr.at.lane1.cve_2022_0492_vuln
      [.int (flags.toNat : Int), .int (requiredMask.toNat : Int), .bool inInitNs] m
      fun v n => v = some (.bool (Lane1.cve_2022_0492_vuln_model (flags, requiredMask, inInitNs))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body cveLogicIr.lane1.cve_2022_0492_vuln).getD #[]) rfl rfl rfl (Nat.le_refl _) 2 ?_
  rw [cveLogicIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    cveLogicIr.lane1.cve_2022_0492_vuln, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, opnd_int]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
  rw [actAndU32 fill1 flags requiredMask]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm]
  refine ⟨by decide, fun fill2 => ?_⟩
  simp only [Nat.reduceEqDiff, ite_false, ite_true, opnd_int, valK0]
  rw [actNeU32 fill2 ((flags &&& requiredMask).toNat : Int) 0]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Option.map_some,
    Lane1.cve_2022_0492_vuln_model, CveLogic.AnyBitSet]
  refine ⟨?_, rfl⟩
  have heq : (((flags &&& requiredMask).toNat : Int) != 0) = (flags &&& requiredMask != 0) := by
    by_cases hz : flags &&& requiredMask = 0
    · rw [hz]; rfl
    · have hnz : (flags &&& requiredMask).toNat ≠ 0 := fun h => hz (ui32_eq_of_toNat h)
      have h1 : (((flags &&& requiredMask).toNat : Int) != 0) = true := by
        simp only [bne_iff_ne, ne_eq, Int.natCast_eq_zero, hnz, not_false_eq_true]
      have h2 : (flags &&& requiredMask != 0) = true := by
        simp [bne_iff_ne, hz]
      rw [h1, h2]
  simp only [Nat.reduceEqDiff, ite_false, ite_true, heq]

theorem cve_2022_0492_vuln_ir_gives {W : World} {m : Mem}
    (flags requiredMask : UInt32) (inInitNs : Bool) :
    Gives W cveLogicIr cveLogicIr.at.lane1.cve_2022_0492_vuln
      [.int (flags.toNat : Int), .int (requiredMask.toNat : Int), .bool inInitNs] m
      fun v n => v = some (.bool (Lane1.cve_2022_0492_vuln_model (flags, requiredMask, inInitNs))) ∧ n = m :=
  (cve_2022_0492_vuln_ir_spec flags requiredMask inInitNs).gives

theorem cve_2022_0492_fixed_ir_spec {W : World} {m : Mem}
    (flags requiredMask : UInt32) (inInitNs : Bool) :
    Spec W cveLogicIr cveLogicIr.at.lane1.cve_2022_0492_fixed
      [.int (flags.toNat : Int), .int (requiredMask.toNat : Int), .bool inInitNs] m
      fun v n => v = some (.bool (Lane1.cve_2022_0492_fixed_model (flags, requiredMask, inInitNs))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body cveLogicIr.lane1.cve_2022_0492_fixed).getD #[]) rfl rfl rfl (Nat.le_refl _) 4 ?_
  rw [cveLogicIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    cveLogicIr.lane1.cve_2022_0492_fixed, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, opnd_int]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
  rw [actAndU32 fill1 flags requiredMask]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm]
  refine ⟨by decide, fun fill2 => ?_⟩
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  rw [actEqU32 fill2 ((flags &&& requiredMask).toNat : Int) (requiredMask.toNat : Int)]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Names.bind, Option.map_some,
    Lane1.cve_2022_0492_fixed_model, CveLogic.AllBitsSet]
  simp only [Nat.reduceEqDiff, ite_false, opnd_int, valK1]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have heq : flags &&& requiredMask = requiredMask := by
      have : ((flags &&& requiredMask).toNat : Int) = (requiredMask.toNat : Int) := by
        simpa [beq_iff_eq] using h
      exact ui32_eq_of_toNat (by omega)
    simp [heq]
  · have hne : flags &&& requiredMask ≠ requiredMask := by
      intro heq
      have hnat : ((flags &&& requiredMask).toNat : Int) = (requiredMask.toNat : Int) := by
        rw [heq]
      have hf : (((flags &&& requiredMask).toNat : Int) == (requiredMask.toNat : Int)) = true := by
        exact beq_iff_eq.mpr hnat
      rw [hf] at h
      cases h
    simp [hne]

theorem cve_2022_0492_fixed_ir_gives {W : World} {m : Mem}
    (flags requiredMask : UInt32) (inInitNs : Bool) :
    Gives W cveLogicIr cveLogicIr.at.lane1.cve_2022_0492_fixed
      [.int (flags.toNat : Int), .int (requiredMask.toNat : Int), .bool inInitNs] m
      fun v n => v = some (.bool (Lane1.cve_2022_0492_fixed_model (flags, requiredMask, inInitNs))) ∧ n = m :=
  (cve_2022_0492_fixed_ir_spec flags requiredMask inInitNs).gives

theorem cve_2021_3156_vuln_ir_spec {W : World} {m : Mem}
    (idx argLen : UInt64) (isBackslash : Bool) :
    Spec W cveLogicIr cveLogicIr.at.lane2.cve_2021_3156_vuln
      [.int (idx.toNat : Int), .int (argLen.toNat : Int), .bool isBackslash] m
      fun v n => v = some (.bool (Lane2.cve_2021_3156_vuln_model (idx, argLen, isBackslash))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body cveLogicIr.lane2.cve_2021_3156_vuln).getD #[]) rfl rfl rfl (Nat.le_refl _) 3 ?_
  rw [cveLogicIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    cveLogicIr.lane2.cve_2021_3156_vuln, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, Lane2.cve_2021_3156_vuln_model]
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · refine ⟨by decide, fun fill => ?_⟩
    simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
    rw [actLeU64 fill (idx.toNat : Int) (argLen.toNat : Int)]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Option.map_some]
    refine ⟨?_, rfl⟩
    rw [hb, ite_eq_left rfl]
    have heq : decide ((idx.toNat : Int) ≤ (argLen.toNat : Int)) = decide (idx ≤ argLen) := by
      by_cases h : idx ≤ argLen
      · have h' := UInt64.le_iff_toNat_le.mp h
        rw [decide_eq_true (by omega), decide_eq_true h]
      · have h' : ¬ idx.toNat ≤ argLen.toNat := fun hl => h (UInt64.le_iff_toNat_le.mpr hl)
        rw [decide_eq_false (by omega), decide_eq_false h]
    simp only [ite_true, heq]
  · refine ⟨by decide, fun fill => ?_⟩
    simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
    rw [actLtU64 fill (idx.toNat : Int) (argLen.toNat : Int)]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Option.map_some]
    refine ⟨?_, rfl⟩
    rw [hb]
    have heq : decide ((idx.toNat : Int) < (argLen.toNat : Int)) = decide (idx < argLen) := by
      by_cases h : idx < argLen
      · have h' := UInt64.lt_iff_toNat_lt.mp h
        rw [decide_eq_true (by omega), decide_eq_true h]
      · have h' : ¬ idx.toNat < argLen.toNat := fun hl => h (UInt64.lt_iff_toNat_lt.mpr hl)
        rw [decide_eq_false (by omega), decide_eq_false h]
    simp only [Bool.false_eq_true, ite_false, ite_true, heq]

theorem cve_2021_3156_vuln_ir_gives {W : World} {m : Mem}
    (idx argLen : UInt64) (isBackslash : Bool) :
    Gives W cveLogicIr cveLogicIr.at.lane2.cve_2021_3156_vuln
      [.int (idx.toNat : Int), .int (argLen.toNat : Int), .bool isBackslash] m
      fun v n => v = some (.bool (Lane2.cve_2021_3156_vuln_model (idx, argLen, isBackslash))) ∧ n = m :=
  (cve_2021_3156_vuln_ir_spec idx argLen isBackslash).gives

theorem cve_2021_3156_fixed_ir_spec {W : World} {m : Mem}
    (idx argLen : UInt64) (isBackslash : Bool) :
    Spec W cveLogicIr cveLogicIr.at.lane2.cve_2021_3156_fixed
      [.int (idx.toNat : Int), .int (argLen.toNat : Int), .bool isBackslash] m
      fun v n => v = some (.bool (Lane2.cve_2021_3156_fixed_model (idx, argLen, isBackslash))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body cveLogicIr.lane2.cve_2021_3156_fixed).getD #[]) rfl rfl rfl (Nat.le_refl _) 4 ?_
  rw [cveLogicIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    cveLogicIr.lane2.cve_2021_3156_fixed, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, Lane2.cve_2021_3156_fixed_model]
  refine ⟨by decide, fun fill => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
  rw [actLtU64 fill (idx.toNat : Int) (argLen.toNat : Int)]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Option.map_some, opnd_int, valK1]
  simp only [Nat.reduceEqDiff, ite_false]
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · have hlt' : idx < argLen := UInt64.lt_iff_toNat_lt.mpr (by
      have := of_decide_eq_true hlt; omega)
    rw [ite_eq_left hlt']
    cases isBackslash <;> simp
  · have hnlt : ¬ idx < argLen := by
      intro h
      have hnat := UInt64.lt_iff_toNat_lt.mp h
      have hd : decide ((idx.toNat : Int) < (argLen.toNat : Int)) = true := decide_eq_true (by omega)
      rw [hd] at hlt; cases hlt
    rw [ite_eq_right hnlt]
    exact ⟨rfl, trivial⟩

theorem cve_2021_3156_fixed_ir_gives {W : World} {m : Mem}
    (idx argLen : UInt64) (isBackslash : Bool) :
    Gives W cveLogicIr cveLogicIr.at.lane2.cve_2021_3156_fixed
      [.int (idx.toNat : Int), .int (argLen.toNat : Int), .bool isBackslash] m
      fun v n => v = some (.bool (Lane2.cve_2021_3156_fixed_model (idx, argLen, isBackslash))) ∧ n = m :=
  (cve_2021_3156_fixed_ir_spec idx argLen isBackslash).gives

theorem cve_2026_53217_vuln_ir_spec {W : World} {m : Mem}
    (dmaAddr headroom rxBytes mhSize : UInt64) :
    Spec W cveLogicIr cveLogicIr.at.lane3.cve_2026_53217_vuln
      [.int (dmaAddr.toNat : Int), .int (headroom.toNat : Int), .int (rxBytes.toNat : Int), .int (mhSize.toNat : Int)] m
      fun v n => v = some (.int ((Lane3.cve_2026_53217_vuln_model ⟨dmaAddr, headroom, rxBytes, mhSize⟩).toNat : Int)) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body cveLogicIr.lane3.cve_2026_53217_vuln).getD #[]) rfl rfl rfl (Nat.le_refl _) 2 ?_
  rw [cveLogicIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    cveLogicIr.lane3.cve_2026_53217_vuln, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
  rw [actAddWrapU64 fill1 rxBytes mhSize]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm]
  refine ⟨by decide, fun fill2 => ?_⟩
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  rw [actAddWrapU64 fill2 dmaAddr (rxBytes + mhSize)]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Option.map_some]
  exact ⟨rfl, rfl⟩

theorem cve_2026_53217_vuln_ir_gives {W : World} {m : Mem}
    (dmaAddr headroom rxBytes mhSize : UInt64) :
    Gives W cveLogicIr cveLogicIr.at.lane3.cve_2026_53217_vuln
      [.int (dmaAddr.toNat : Int), .int (headroom.toNat : Int), .int (rxBytes.toNat : Int), .int (mhSize.toNat : Int)] m
      fun v n => v = some (.int ((Lane3.cve_2026_53217_vuln_model ⟨dmaAddr, headroom, rxBytes, mhSize⟩).toNat : Int)) ∧ n = m :=
  (cve_2026_53217_vuln_ir_spec dmaAddr headroom rxBytes mhSize).gives

theorem cve_2026_53217_fixed_ir_spec {W : World} {m : Mem}
    (dmaAddr headroom rxBytes mhSize : UInt64) :
    Spec W cveLogicIr cveLogicIr.at.lane3.cve_2026_53217_fixed
      [.int (dmaAddr.toNat : Int), .int (headroom.toNat : Int), .int (rxBytes.toNat : Int), .int (mhSize.toNat : Int)] m
      fun v n => v = some (.int ((Lane3.cve_2026_53217_fixed_model ⟨dmaAddr, headroom, rxBytes, mhSize⟩).toNat : Int)) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body cveLogicIr.lane3.cve_2026_53217_fixed).getD #[]) rfl rfl rfl (Nat.le_refl _) 2 ?_
  rw [cveLogicIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    cveLogicIr.lane3.cve_2026_53217_fixed, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
  rw [actAddWrapU64 fill1 rxBytes mhSize]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm]
  refine ⟨by decide, fun fill2 => ?_⟩
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  rw [actAddWrapU64 fill2 headroom (rxBytes + mhSize)]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm]
  refine ⟨by decide, fun fill3 => ?_⟩
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  rw [actAddWrapU64 fill3 dmaAddr (headroom + (rxBytes + mhSize))]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Option.map_some]
  exact ⟨rfl, rfl⟩

theorem cve_2026_53217_fixed_ir_gives {W : World} {m : Mem}
    (dmaAddr headroom rxBytes mhSize : UInt64) :
    Gives W cveLogicIr cveLogicIr.at.lane3.cve_2026_53217_fixed
      [.int (dmaAddr.toNat : Int), .int (headroom.toNat : Int), .int (rxBytes.toNat : Int), .int (mhSize.toNat : Int)] m
      fun v n => v = some (.int ((Lane3.cve_2026_53217_fixed_model ⟨dmaAddr, headroom, rxBytes, mhSize⟩).toNat : Int)) ∧ n = m :=
  (cve_2026_53217_fixed_ir_spec dmaAddr headroom rxBytes mhSize).gives

theorem cve_2021_44228_vuln_ir_spec {W : World} {m : Mem}
    (lookupsEnabled isTrustedSource protoAllowlisted : Bool) :
    Spec W cveLogicIr cveLogicIr.at.lane4.cve_2021_44228_vuln
      [.bool lookupsEnabled, .bool isTrustedSource, .bool protoAllowlisted] m
      fun v n => v = some (.bool (Lane4.cve_2021_44228_vuln_model (lookupsEnabled, isTrustedSource, protoAllowlisted))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body cveLogicIr.lane4.cve_2021_44228_vuln).getD #[]) rfl rfl rfl (Nat.le_refl _) 2 ?_
  rw [cveLogicIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    cveLogicIr.lane4.cve_2021_44228_vuln, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Lane4.cve_2021_44228_vuln_model]
  exact ⟨rfl, rfl⟩

theorem cve_2021_44228_vuln_ir_gives {W : World} {m : Mem}
    (lookupsEnabled isTrustedSource protoAllowlisted : Bool) :
    Gives W cveLogicIr cveLogicIr.at.lane4.cve_2021_44228_vuln
      [.bool lookupsEnabled, .bool isTrustedSource, .bool protoAllowlisted] m
      fun v n => v = some (.bool (Lane4.cve_2021_44228_vuln_model (lookupsEnabled, isTrustedSource, protoAllowlisted))) ∧ n = m :=
  (cve_2021_44228_vuln_ir_spec lookupsEnabled isTrustedSource protoAllowlisted).gives

theorem cve_2021_44228_fixed_ir_spec {W : World} {m : Mem}
    (lookupsEnabled isTrustedSource protoAllowlisted : Bool) :
    Spec W cveLogicIr cveLogicIr.at.lane4.cve_2021_44228_fixed
      [.bool lookupsEnabled, .bool isTrustedSource, .bool protoAllowlisted] m
      fun v n => v = some (.bool (Lane4.cve_2021_44228_fixed_model (lookupsEnabled, isTrustedSource, protoAllowlisted))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body cveLogicIr.lane4.cve_2021_44228_fixed).getD #[]) rfl rfl rfl (Nat.le_refl _) 6 ?_
  rw [cveLogicIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    cveLogicIr.lane4.cve_2021_44228_fixed, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int, valK1,
    Lane4.cve_2021_44228_fixed_model]
  cases lookupsEnabled <;> cases isTrustedSource <;> cases protoAllowlisted <;>
    simp [Names.bind, Names.opnd, Names.val, opnd_int, valK1]

theorem cve_2021_44228_fixed_ir_gives {W : World} {m : Mem}
    (lookupsEnabled isTrustedSource protoAllowlisted : Bool) :
    Gives W cveLogicIr cveLogicIr.at.lane4.cve_2021_44228_fixed
      [.bool lookupsEnabled, .bool isTrustedSource, .bool protoAllowlisted] m
      fun v n => v = some (.bool (Lane4.cve_2021_44228_fixed_model (lookupsEnabled, isTrustedSource, protoAllowlisted))) ∧ n = m :=
  (cve_2021_44228_fixed_ir_spec lookupsEnabled isTrustedSource protoAllowlisted).gives

theorem cve_2018_8611_vuln_ir_spec {W : World} {m : Mem}
    (state : UInt32) (isFreed : Bool) (callerGen objGen : UInt32) :
    Spec W cveLogicIr cveLogicIr.at.lane5.cve_2018_8611_vuln
      [.int (state.toNat : Int), .bool isFreed, .int (callerGen.toNat : Int), .int (objGen.toNat : Int)] m
      fun v n => v = some (.bool (Lane5.cve_2018_8611_vuln_model (state, isFreed, callerGen, objGen))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body cveLogicIr.lane5.cve_2018_8611_vuln).getD #[]) rfl rfl rfl (Nat.le_refl _) 2 ?_
  rw [cveLogicIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    cveLogicIr.lane5.cve_2018_8611_vuln, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, opnd_int]
  refine ⟨by decide, fun fill => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true, opnd_int, valK0]
  rw [actNeU32 fill (state.toNat : Int) 0]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Option.map_some, Lane5.cve_2018_8611_vuln_model]
  refine ⟨?_, rfl⟩
  have heq : ((state.toNat : Int) != 0) = (state != 0) := by
    by_cases hs : state = 0
    · rw [hs]; rfl
    · have hns : state.toNat ≠ 0 := fun h => hs (ui32_eq_of_toNat h)
      have h1 : ((state.toNat : Int) != 0) = true := by simp [bne_iff_ne, hns]
      have h2 : (state != 0) = true := by simp [bne_iff_ne, hs]
      rw [h1, h2]
  simp only [Nat.reduceEqDiff, ite_false, ite_true, heq]

theorem cve_2018_8611_vuln_ir_gives {W : World} {m : Mem}
    (state : UInt32) (isFreed : Bool) (callerGen objGen : UInt32) :
    Gives W cveLogicIr cveLogicIr.at.lane5.cve_2018_8611_vuln
      [.int (state.toNat : Int), .bool isFreed, .int (callerGen.toNat : Int), .int (objGen.toNat : Int)] m
      fun v n => v = some (.bool (Lane5.cve_2018_8611_vuln_model (state, isFreed, callerGen, objGen))) ∧ n = m :=
  (cve_2018_8611_vuln_ir_spec state isFreed callerGen objGen).gives

theorem cve_2018_8611_fixed_ir_spec {W : World} {m : Mem}
    (state : UInt32) (isFreed : Bool) (callerGen objGen : UInt32) :
    Spec W cveLogicIr cveLogicIr.at.lane5.cve_2018_8611_fixed
      [.int (state.toNat : Int), .bool isFreed, .int (callerGen.toNat : Int), .int (objGen.toNat : Int)] m
      fun v n => v = some (.bool (Lane5.cve_2018_8611_fixed_model (state, isFreed, callerGen, objGen))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body cveLogicIr.lane5.cve_2018_8611_fixed).getD #[]) rfl rfl rfl (Nat.le_refl _) 6 ?_
  rw [cveLogicIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    cveLogicIr.lane5.cve_2018_8611_fixed, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int, valK1,
    Lane5.cve_2018_8611_fixed_model]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
  rw [actNotBool fill1 isFreed]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Names.bind, Option.map_some, opnd_int, valK1]
  simp only [Nat.reduceEqDiff, ite_false]
  cases isFreed
  · refine ⟨fun _ => ?_, fun h => by cases h⟩
    refine ⟨by decide, fun fill2 => ?_⟩
    simp only [ite_true, valK0]
    rw [actEqU32 fill2 (state.toNat : Int) 1]
    dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Names.bind, Option.map_some, opnd_int, valK1]
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    refine ⟨fun hs1 => ?_, fun hs1 => ?_⟩
    · have hstate : state = 1 := by
        have : (state.toNat : Int) = 1 := by simpa [beq_iff_eq] using hs1
        exact ui32_eq_of_toNat (show state.toNat = 1 by omega)
      refine ⟨by decide, fun fill3 => ?_⟩
      rw [actEqU32 fill3 (callerGen.toNat : Int) (objGen.toNat : Int)]
      dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Names.bind, Option.map_some]
      refine ⟨?_, rfl⟩
      rw [hstate]
      congr 2
      by_cases hg : callerGen = objGen
      · rw [hg]; simp
      · have hng : callerGen.toNat ≠ objGen.toNat := fun h => hg (ui32_eq_of_toNat h)
        have h1 : ((callerGen.toNat : Int) == (objGen.toNat : Int)) = false := by
          exact beq_eq_false_iff_ne.mpr (by omega)
        have h2 : (callerGen == objGen) = false := by simp [beq_eq_false_iff_ne, hg]
        simp [h1, h2]
    · have hns1 : state ≠ 1 := by
        intro heq
        rw [heq] at hs1
        cases hs1
      have : (state == 1) = false := by simp [beq_eq_false_iff_ne, hns1]
      simp [this]
  · simp

theorem cve_2018_8611_fixed_ir_gives {W : World} {m : Mem}
    (state : UInt32) (isFreed : Bool) (callerGen objGen : UInt32) :
    Gives W cveLogicIr cveLogicIr.at.lane5.cve_2018_8611_fixed
      [.int (state.toNat : Int), .bool isFreed, .int (callerGen.toNat : Int), .int (objGen.toNat : Int)] m
      fun v n => v = some (.bool (Lane5.cve_2018_8611_fixed_model (state, isFreed, callerGen, objGen))) ∧ n = m :=
  (cve_2018_8611_fixed_ir_spec state isFreed callerGen objGen).gives

theorem cve_2025_38352_vuln_ir_spec {W : World} {m : Mem}
    (checkedEpoch currentEpoch : UInt64) (checkAllowed taskReaped : Bool) :
    Spec W cveLogicIr cveLogicIr.at.lane6.cve_2025_38352_vuln
      [.int (checkedEpoch.toNat : Int), .int (currentEpoch.toNat : Int), .bool checkAllowed, .bool taskReaped] m
      fun v n => v = some (.bool (Lane6.cve_2025_38352_vuln_model (checkedEpoch, currentEpoch, checkAllowed, taskReaped))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body cveLogicIr.lane6.cve_2025_38352_vuln).getD #[]) rfl rfl rfl (Nat.le_refl _) 2 ?_
  rw [cveLogicIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    cveLogicIr.lane6.cve_2025_38352_vuln, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Lane6.cve_2025_38352_vuln_model]
  exact ⟨rfl, rfl⟩

theorem cve_2025_38352_vuln_ir_gives {W : World} {m : Mem}
    (checkedEpoch currentEpoch : UInt64) (checkAllowed taskReaped : Bool) :
    Gives W cveLogicIr cveLogicIr.at.lane6.cve_2025_38352_vuln
      [.int (checkedEpoch.toNat : Int), .int (currentEpoch.toNat : Int), .bool checkAllowed, .bool taskReaped] m
      fun v n => v = some (.bool (Lane6.cve_2025_38352_vuln_model (checkedEpoch, currentEpoch, checkAllowed, taskReaped))) ∧ n = m :=
  (cve_2025_38352_vuln_ir_spec checkedEpoch currentEpoch checkAllowed taskReaped).gives

theorem cve_2025_38352_fixed_ir_spec {W : World} {m : Mem}
    (checkedEpoch currentEpoch : UInt64) (checkAllowed taskReaped : Bool) :
    Spec W cveLogicIr cveLogicIr.at.lane6.cve_2025_38352_fixed
      [.int (checkedEpoch.toNat : Int), .int (currentEpoch.toNat : Int), .bool checkAllowed, .bool taskReaped] m
      fun v n => v = some (.bool (Lane6.cve_2025_38352_fixed_model (checkedEpoch, currentEpoch, checkAllowed, taskReaped))) ∧ n = m := by
  refine Spec.of_wp (bs := (Fn.body cveLogicIr.lane6.cve_2025_38352_fixed).getD #[]) rfl rfl rfl (Nat.le_refl _) 5 ?_
  rw [cveLogicIrTab]
  dsimp only [wpBlock, wpOpen, blockAt, wpInsts, wpTerm, Names.bind, Names.opnd, Names.val,
    cveLogicIr.lane6.cve_2025_38352_fixed, Ir.Code.fn, Fn.body,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.map_some, Val.isTrue, opnd_int, valK1,
    Lane6.cve_2025_38352_fixed_model, CveLogic.EpochConsistent]
  refine ⟨by decide, fun fill1 => ?_⟩
  simp only [List.map_cons, List.map_nil, Names.opnd, Names.val, Nat.reduceEqDiff, ite_false, ite_true]
  rw [actNotBool fill1 checkAllowed]
  dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Option.map_some, opnd_int, valK1]
  cases checkAllowed
  · simp
  · refine ⟨fun h => (by cases h), fun _ => ?_⟩
    cases taskReaped
    · refine ⟨fun h => (by cases h), fun _ => ?_⟩
      refine ⟨by decide, fun fill2 => ?_⟩
      simp only [Nat.reduceEqDiff, ite_false, ite_true]
      rw [actNeU64 fill2 (checkedEpoch.toNat : Int) (currentEpoch.toNat : Int)]
      dsimp only [wpAct, Names.set, Names.val, wpInsts, wpTerm, Val.isTrue, Option.map_some, opnd_int, valK1]
      refine ⟨fun hne => ?_, fun hne => ?_⟩
      · have hneq : checkedEpoch ≠ currentEpoch := by
          intro heq
          rw [heq] at hne
          simp at hne
        simp [beq_eq_false_iff_ne, hneq]
      · have heq : checkedEpoch = currentEpoch := by
          have : ¬ ((checkedEpoch.toNat : Int) ≠ (currentEpoch.toNat : Int)) := by
            intro h
            have hb : ((checkedEpoch.toNat : Int) != (currentEpoch.toNat : Int)) = true := by
              simp [bne_iff_ne, h]
            rw [hb] at hne; cases hne
          exact ui64_eq_of_toNat (by omega)
        simp [heq]
    · simp

theorem cve_2025_38352_fixed_ir_gives {W : World} {m : Mem}
    (checkedEpoch currentEpoch : UInt64) (checkAllowed taskReaped : Bool) :
    Gives W cveLogicIr cveLogicIr.at.lane6.cve_2025_38352_fixed
      [.int (checkedEpoch.toNat : Int), .int (currentEpoch.toNat : Int), .bool checkAllowed, .bool taskReaped] m
      fun v n => v = some (.bool (Lane6.cve_2025_38352_fixed_model (checkedEpoch, currentEpoch, checkAllowed, taskReaped))) ∧ n = m :=
  (cve_2025_38352_fixed_ir_spec checkedEpoch currentEpoch checkAllowed taskReaped).gives

theorem cve_2022_0492_vuln_ir_violates_spec {W : World} {m : Mem} :
    Gives W cveLogicIr cveLogicIr.at.lane1.cve_2022_0492_vuln
      [.int (1 : Int), .int (3 : Int), .bool false] m
      fun v n => ∃ b, v = some (.bool b) ∧ n = m ∧ ¬ Lane1.cve_2022_0492_spec (1, 3, false) b := by
  refine (cve_2022_0492_vuln_ir_gives 1 3 false).mono ?_
  intro v n ⟨hv, hn⟩
  exact ⟨true, hv, hn, by unfold Lane1.cve_2022_0492_spec; decide⟩

theorem cve_2022_0492_fixed_ir_satisfies_spec {W : World} {m : Mem}
    (flags requiredMask : UInt32) (inInitNs : Bool) :
    Gives W cveLogicIr cveLogicIr.at.lane1.cve_2022_0492_fixed
      [.int (flags.toNat : Int), .int (requiredMask.toNat : Int), .bool inInitNs] m
      fun v n => ∃ b, v = some (.bool b) ∧ n = m ∧ Lane1.cve_2022_0492_spec (flags, requiredMask, inInitNs) b := by
  refine (cve_2022_0492_fixed_ir_gives flags requiredMask inInitNs).mono ?_
  intro v n ⟨hv, hn⟩
  refine ⟨Lane1.cve_2022_0492_fixed_model (flags, requiredMask, inInitNs), hv, hn, ?_⟩
  unfold Lane1.cve_2022_0492_spec Lane1.cve_2022_0492_fixed_model
  simp

theorem cve_2021_3156_vuln_ir_violates_spec {W : World} {m : Mem} :
    Gives W cveLogicIr cveLogicIr.at.lane2.cve_2021_3156_vuln
      [.int (4 : Int), .int (4 : Int), .bool true] m
      fun v n => ∃ b, v = some (.bool b) ∧ n = m ∧ ¬ Lane2.cve_2021_3156_spec (4, 4, true) b := by
  refine (cve_2021_3156_vuln_ir_gives 4 4 true).mono ?_
  intro v n ⟨hv, hn⟩
  exact ⟨true, hv, hn, by unfold Lane2.cve_2021_3156_spec; decide⟩

theorem cve_2021_3156_fixed_ir_satisfies_spec {W : World} {m : Mem}
    (idx argLen : UInt64) (isBackslash : Bool) :
    Gives W cveLogicIr cveLogicIr.at.lane2.cve_2021_3156_fixed
      [.int (idx.toNat : Int), .int (argLen.toNat : Int), .bool isBackslash] m
      fun v n => ∃ b, v = some (.bool b) ∧ n = m ∧ Lane2.cve_2021_3156_spec (idx, argLen, isBackslash) b := by
  refine (cve_2021_3156_fixed_ir_gives idx argLen isBackslash).mono ?_
  intro v n ⟨hv, hn⟩
  refine ⟨Lane2.cve_2021_3156_fixed_model (idx, argLen, isBackslash), hv, hn, ?_⟩
  unfold Lane2.cve_2021_3156_spec Lane2.cve_2021_3156_fixed_model
  dsimp only
  intro h
  by_cases hlt : idx < argLen
  · exact UInt64.lt_iff_toNat_lt.mp hlt
  · rw [ite_eq_right hlt] at h; cases h

theorem cve_2026_53217_vuln_ir_violates_spec {W : World} {m : Mem} :
    Gives W cveLogicIr cveLogicIr.at.lane3.cve_2026_53217_vuln
      [.int (4096 : Int), .int (64 : Int), .int (1500 : Int), .int (2 : Int)] m
      fun v n => ∃ r, v = some (.int (r.toNat : Int)) ∧ n = m ∧
        ¬ Lane3.cve_2026_53217_spec ⟨4096, 64, 1500, 2⟩ r := by
  refine (cve_2026_53217_vuln_ir_gives 4096 64 1500 2).mono ?_
  intro v n ⟨hv, hn⟩
  exact ⟨5598, hv, hn, by unfold Lane3.cve_2026_53217_spec; decide⟩

theorem cve_2026_53217_fixed_ir_satisfies_spec {W : World} {m : Mem}
    (dmaAddr headroom rxBytes mhSize : UInt64)
    (hpre : Lane3.cve_2026_53217_pre ⟨dmaAddr, headroom, rxBytes, mhSize⟩) :
    Gives W cveLogicIr cveLogicIr.at.lane3.cve_2026_53217_fixed
      [.int (dmaAddr.toNat : Int), .int (headroom.toNat : Int), .int (rxBytes.toNat : Int), .int (mhSize.toNat : Int)] m
      fun v n => ∃ r, v = some (.int (r.toNat : Int)) ∧ n = m ∧
        Lane3.cve_2026_53217_spec ⟨dmaAddr, headroom, rxBytes, mhSize⟩ r := by
  refine (cve_2026_53217_fixed_ir_gives dmaAddr headroom rxBytes mhSize).mono ?_
  intro v n ⟨hv, hn⟩
  refine ⟨Lane3.cve_2026_53217_fixed_model ⟨dmaAddr, headroom, rxBytes, mhSize⟩, hv, hn, ?_⟩
  unfold Lane3.cve_2026_53217_spec Lane3.cve_2026_53217_fixed_model
  unfold Lane3.cve_2026_53217_pre at hpre
  dsimp only at hpre ⊢
  have h1 : (rxBytes + mhSize).toNat = rxBytes.toNat + mhSize.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (show rxBytes.toNat + mhSize.toNat < 2 ^ 64 by omega)
  have h2 : (headroom + (rxBytes + mhSize)).toNat = headroom.toNat + rxBytes.toNat + mhSize.toNat := by
    rw [UInt64.toNat_add, h1]
    have hm := Nat.mod_eq_of_lt (show headroom.toNat + (rxBytes.toNat + mhSize.toNat) < 2 ^ 64 by omega)
    omega
  rw [UInt64.toNat_add, h2]
  have hm := Nat.mod_eq_of_lt (show dmaAddr.toNat + (headroom.toNat + rxBytes.toNat + mhSize.toNat) < 2 ^ 64 by omega)
  omega

theorem cve_2021_44228_vuln_ir_violates_spec {W : World} {m : Mem} :
    Gives W cveLogicIr cveLogicIr.at.lane4.cve_2021_44228_vuln
      [.bool true, .bool false, .bool false] m
      fun v n => ∃ b, v = some (.bool b) ∧ n = m ∧ ¬ Lane4.cve_2021_44228_spec (true, false, false) b := by
  refine (cve_2021_44228_vuln_ir_gives true false false).mono ?_
  intro v n ⟨hv, hn⟩
  exact ⟨true, hv, hn, by unfold Lane4.cve_2021_44228_spec; decide⟩

theorem cve_2021_44228_fixed_ir_satisfies_spec {W : World} {m : Mem}
    (lookupsEnabled isTrustedSource protoAllowlisted : Bool) :
    Gives W cveLogicIr cveLogicIr.at.lane4.cve_2021_44228_fixed
      [.bool lookupsEnabled, .bool isTrustedSource, .bool protoAllowlisted] m
      fun v n => ∃ b, v = some (.bool b) ∧ n = m ∧
        Lane4.cve_2021_44228_spec (lookupsEnabled, isTrustedSource, protoAllowlisted) b := by
  refine (cve_2021_44228_fixed_ir_gives lookupsEnabled isTrustedSource protoAllowlisted).mono ?_
  intro v n ⟨hv, hn⟩
  refine ⟨Lane4.cve_2021_44228_fixed_model (lookupsEnabled, isTrustedSource, protoAllowlisted), hv, hn, ?_⟩
  unfold Lane4.cve_2021_44228_spec Lane4.cve_2021_44228_fixed_model
  cases lookupsEnabled <;> cases isTrustedSource <;> cases protoAllowlisted <;> simp

theorem cve_2018_8611_vuln_ir_violates_spec {W : World} {m : Mem} :
    Gives W cveLogicIr cveLogicIr.at.lane5.cve_2018_8611_vuln
      [.int (1 : Int), .bool true, .int (7 : Int), .int (8 : Int)] m
      fun v n => ∃ b, v = some (.bool b) ∧ n = m ∧ ¬ Lane5.cve_2018_8611_spec (1, true, 7, 8) b := by
  refine (cve_2018_8611_vuln_ir_gives 1 true 7 8).mono ?_
  intro v n ⟨hv, hn⟩
  exact ⟨true, hv, hn, by unfold Lane5.cve_2018_8611_spec; decide⟩

theorem cve_2018_8611_fixed_ir_satisfies_spec {W : World} {m : Mem}
    (state : UInt32) (isFreed : Bool) (callerGen objGen : UInt32) :
    Gives W cveLogicIr cveLogicIr.at.lane5.cve_2018_8611_fixed
      [.int (state.toNat : Int), .bool isFreed, .int (callerGen.toNat : Int), .int (objGen.toNat : Int)] m
      fun v n => ∃ b, v = some (.bool b) ∧ n = m ∧
        Lane5.cve_2018_8611_spec (state, isFreed, callerGen, objGen) b := by
  refine (cve_2018_8611_fixed_ir_gives state isFreed callerGen objGen).mono ?_
  intro v n ⟨hv, hn⟩
  refine ⟨Lane5.cve_2018_8611_fixed_model (state, isFreed, callerGen, objGen), hv, hn, ?_⟩
  unfold Lane5.cve_2018_8611_spec Lane5.cve_2018_8611_fixed_model
  cases isFreed <;> simp [beq_iff_eq]

theorem cve_2025_38352_vuln_ir_violates_spec {W : World} {m : Mem} :
    Gives W cveLogicIr cveLogicIr.at.lane6.cve_2025_38352_vuln
      [.int (10 : Int), .int (11 : Int), .bool true, .bool true] m
      fun v n => ∃ b, v = some (.bool b) ∧ n = m ∧ ¬ Lane6.cve_2025_38352_spec (10, 11, true, true) b := by
  refine (cve_2025_38352_vuln_ir_gives 10 11 true true).mono ?_
  intro v n ⟨hv, hn⟩
  exact ⟨true, hv, hn, by unfold Lane6.cve_2025_38352_spec; decide⟩

theorem cve_2025_38352_fixed_ir_satisfies_spec {W : World} {m : Mem}
    (checkedEpoch currentEpoch : UInt64) (checkAllowed taskReaped : Bool) :
    Gives W cveLogicIr cveLogicIr.at.lane6.cve_2025_38352_fixed
      [.int (checkedEpoch.toNat : Int), .int (currentEpoch.toNat : Int), .bool checkAllowed, .bool taskReaped] m
      fun v n => ∃ b, v = some (.bool b) ∧ n = m ∧
        Lane6.cve_2025_38352_spec (checkedEpoch, currentEpoch, checkAllowed, taskReaped) b := by
  refine (cve_2025_38352_fixed_ir_gives checkedEpoch currentEpoch checkAllowed taskReaped).mono ?_
  intro v n ⟨hv, hn⟩
  refine ⟨Lane6.cve_2025_38352_fixed_model (checkedEpoch, currentEpoch, checkAllowed, taskReaped), hv, hn, ?_⟩
  unfold Lane6.cve_2025_38352_spec Lane6.cve_2025_38352_fixed_model CveLogic.EpochConsistent
  cases checkAllowed <;> cases taskReaped <;> simp [beq_iff_eq]

end CveLogic.IrProofs
