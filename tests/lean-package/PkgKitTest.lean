import IrCode.Scalar
import IrCode.Link
import IrAudit.Axioms
import StaveExtracted.StaveStdIr
import StaveSpecs.StdNumSpec
import StaveSpecs.StdCmpSpec
import StaveProofs.StdNumProof

set_option autoImplicit false

namespace PkgKitTest

open Ir Ir.Code StdCmpSpec StdNumSpec

def kitTypes : Types where
  keys := #[.int false .w32, .bool, .int false .w64, .int false .size]
  shapes := #[none, none, none, none]
  lays := #[⟨4, 4, []⟩, ⟨1, 1, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩]

def kitTables : Tables where
  target := "x86_64-linux-v2"
  release := true
  types := kitTypes
  decls := []
  strs := #[]
  sites := #[]
  statics := #[]
  main := none
  init := none
  cell := none

private def kitFn (id : FnId) (path : String) (params : List Ty) (ret : Option Ty) (body : Array Block) : Fn :=
  ⟨⟨⟨[id], false⟩, path, [], params, ret, [], none, none, false, false, false, false, none, true⟩, [], some body⟩

def pkgDemo.abs_diff_u64 : Fn :=
  kitFn 2 "std.math.abs_diff_u64" [2, 2] (some 2) #[
    ⟨[(0, 2), (1, 2)], #[
      ⟨some 2, .total .ge, some 1, [.val 0, .val 1], [some 2, some 2], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 3, .arith .sub, some 2, [.val 0, .val 1], [some 2, some 2], none⟩], .br ⟨3, [.val 3]⟩⟩,
    ⟨[], #[
      ⟨some 4, .arith .sub, some 2, [.val 1, .val 0], [some 2, some 2], none⟩], .br ⟨3, [.val 4]⟩⟩,
    ⟨[(5, 2)], #[], .ret (some (.val 5))⟩]

def pkgDemo.abs_diff_usize : Fn :=
  kitFn 4 "std.math.abs_diff_usize" [3, 3] (some 3) #[
    ⟨[(0, 3), (1, 3)], #[
      ⟨some 2, .cast .exact, some 2, [.val 0], [some 3], none⟩,
      ⟨some 3, .cast .exact, some 2, [.val 1], [some 3], none⟩,
      ⟨some 4, .call 2, some 2, [.val 2, .val 3], [some 2, some 2], none⟩,
      ⟨some 5, .cast .exact, some 3, [.val 4], [some 2], none⟩], .ret (some (.val 5))⟩]

def pkgDemo.clamp_u32 : Fn :=
  kitFn 0 "demo.clamp_u32" [0, 0] (some 0) #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .total .gt, some 1, [.val 0, .val 1], [some 0, some 0], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.val 1))⟩,
    ⟨[], #[], .ret (some (.val 0))⟩]

def pkgDemo.window_fit_u64 : Fn :=
  kitFn 1 "demo.window_fit_u64" [2, 2, 2] (some 1) #[
    ⟨[(0, 2), (1, 2), (2, 2)], #[
      ⟨some 3, .total .gt, some 1, [.val 0, .val 2], [some 2, some 2], none⟩], .cbr (.val 3) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[
      ⟨some 4, .arith .sub, some 2, [.val 2, .val 0], [some 2, some 2], none⟩,
      ⟨some 5, .total .le, some 1, [.val 1, .val 4], [some 2, some 2], none⟩], .ret (some (.val 5))⟩]

def pkgDemo.double_diff_u64 : Fn :=
  kitFn 3 "demo.double_diff_u64" [2, 2] (some 2) #[
    ⟨[(0, 2), (1, 2)], #[
      ⟨some 2, .call 2, some 2, [.val 0, .val 1], [some 2, some 2], none⟩,
      ⟨some 3, .total .addWrap, some 2, [.val 2, .val 2], [some 2, some 2], none⟩], .ret (some (.val 3))⟩]

def pkgDemo : Module := ⟨kitTables, .checked, #[
  some pkgDemo.clamp_u32,
  some pkgDemo.window_fit_u64,
  some pkgDemo.abs_diff_u64,
  some pkgDemo.double_diff_u64,
  some pkgDemo.abs_diff_usize]⟩

def demoEmbed : EmbedMap := ⟨#[0, 1, 2, 2, 4], #[0, 0, 1, 0, 2, 3], #[], #[]⟩

def demoStd : List FnId := Embed.reach staveStdIr [staveStdIr.at.std.math.abs_diff_usize]

theorem demoStd_eq : demoStd = [staveStdIr.at.std.math.abs_diff_usize, staveStdIr.at.std.math.abs_diff_u64] := by decide

theorem demoEmbed_ok : Embed.check staveStdIr pkgDemo demoEmbed demoStd = true := by decide

theorem demoEmbed_callee_missing :
    Embed.check staveStdIr pkgDemo demoEmbed [staveStdIr.at.std.math.abs_diff_usize] = false := by decide

theorem demoEmbed_wrong_body :
    Embed.check staveStdIr pkgDemo ⟨#[0, 1, 2, 3], #[0, 0, 1, 0, 2], #[], #[]⟩ [staveStdIr.at.std.math.abs_diff_u64] = false := by
  decide

private theorem clampU32_of_gt {x limit : UInt32} (h : limit.toNat < x.toNat) :
    clampU32 x limit = limit := by
  have hlt : limit < x := UInt32.lt_iff_toNat_lt.mpr h
  have hgt : x > limit := hlt
  have hnotle : ¬ x ≤ limit := fun e => by
    have := UInt32.le_iff_toNat_le.mp e
    omega
  simp [clampU32, hnotle]

private theorem clampU32_of_le {x limit : UInt32} (h : x.toNat ≤ limit.toNat) :
    clampU32 x limit = x := by
  have hnotlt : ¬ limit < x := fun e => by
    have := UInt32.lt_iff_toNat_lt.mp e
    omega
  simp [clampU32, hnotlt]

private theorem windowFitU64_of_gt {offset len cap : UInt64} (h : cap.toNat < offset.toNat) :
    windowFitU64 offset len cap = false := by
  have hnotle : ¬ offset ≤ cap := fun e => by
    have := UInt64.le_iff_toNat_le.mp e
    omega
  rw [Bool.eq_iff_iff]
  simp [windowFitU64, hnotle] <;> omega

private theorem windowFitU64_of_le {offset len cap : UInt64} (h : offset.toNat ≤ cap.toNat) :
    windowFitU64 offset len cap = decide (len ≤ cap - offset) := by
  have hle : offset ≤ cap := UInt64.le_iff_toNat_le.mpr h
  have hsub : (cap - offset).toNat = cap.toNat - offset.toNat :=
    UInt64.toNat_sub_of_le cap offset hle
  rw [Bool.eq_iff_iff]
  simp [windowFitU64, hle, UInt64.le_iff_toNat_le, hsub] <;> omega

theorem clamp_u32_spec {W : World} {m : Mem} (x limit : UInt32) :
    Spec W pkgDemo 0 [u32 x, u32 limit] m
      fun v n => v = some (u32 (clampU32 x limit)) ∧ n = m := by
  ir_open pkgDemo.clamp_u32 3
  ir_scalar
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hlt : limit.toNat < x.toNat := by
      simp only [decide_eq_true_eq, UInt32.lt_iff_toNat_lt] at h
      omega
    simp [clampU32_of_gt hlt]
  · have hle : x.toNat ≤ limit.toNat := by
      simp only [decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt] at h
      omega
    simp [clampU32_of_le hle]

theorem clamp_u32_gives {W : World} {m : Mem} (x limit : UInt32) :
    Gives W pkgDemo 0 [u32 x, u32 limit] m
      fun v n => v = some (u32 (clampU32 x limit)) ∧ n = m :=
  (clamp_u32_spec x limit).gives

theorem window_fit_u64_spec {W : World} {m : Mem} (offset len cap : UInt64) :
    Spec W pkgDemo 1 [word offset, word len, word cap] m
      fun v n => v = some (.bool (windowFitU64 offset len cap)) ∧ n = m := by
  ir_open pkgDemo.window_fit_u64 3
  ir_scalar
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hgt : cap.toNat < offset.toNat := by
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h
      omega
    simp [windowFitU64_of_gt hgt]
  · have hle : offset ≤ cap := UInt64.le_iff_toNat_le.mpr (by
      simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt] at h
      omega)
    have hleNat : offset.toNat ≤ cap.toNat := UInt64.le_iff_toNat_le.mp hle
    simp only [hle, ite_true]
    ir_scalar
    have hsub : (cap - offset).toNat = cap.toNat - offset.toNat :=
      UInt64.toNat_sub_of_le cap offset hle
    simp [windowFitU64_of_le hleNat, UInt64.le_iff_toNat_le, hsub]

theorem window_fit_u64_gives {W : World} {m : Mem} (offset len cap : UInt64) :
    Gives W pkgDemo 1 [word offset, word len, word cap] m
      fun v n => v = some (.bool (windowFitU64 offset len cap)) ∧ n = m :=
  (window_fit_u64_spec offset len cap).gives

theorem double_diff_u64_spec {W : World} {m : Mem} (a b : UInt64) :
    Spec W pkgDemo 3 [word a, word b] m
      fun v n => v = some (word (absDiffU64Spec a b + absDiffU64Spec a b)) ∧ n = m := by
  have htakes : takes pkgDemo.tab.types pkgDemo.abs_diff_u64.head.params [word a, word b] = true := by
    simp only [pkgDemo.abs_diff_u64, kitFn, pkgDemo, kitTables, takes, Types.has, ↓keyOf, ↓depthOf,
      word, IntW.bits, fits_word, Bool.and_true]
  ir_open pkgDemo.double_diff_u64 1
  ir_scalar
  change Callee W pkgDemo (some 2) (demoEmbed.fnAt staveStdIr.at.std.math.abs_diff_u64) [word a, word b] m _
  rw [Embed.callee demoEmbed_ok (by decide) (fun _ => StdNumProof.abs_diff_u64_spec a b)
    (rfl : pkgDemo.fn? (demoEmbed.fnAt staveStdIr.at.std.math.abs_diff_u64) = some pkgDemo.abs_diff_u64) rfl htakes (by decide) W]
  ir_scalar

theorem double_diff_u64_gives {W : World} {m : Mem} (a b : UInt64) :
    Gives W pkgDemo 3 [word a, word b] m
      fun v n => v = some (word (absDiffU64Spec a b + absDiffU64Spec a b)) ∧ n = m :=
  (double_diff_u64_spec a b).gives

theorem abs_diff_usize_gives {W : World} {m : Mem} (a b : UInt64) :
    Gives W pkgDemo 4 [word a, word b] m
      fun v n => v = some (word (absDiffU64Spec a b)) ∧ n = m :=
  Embed.gives demoEmbed_ok (by decide) (fun _ => StdNumProof.abs_diff_usize_spec a b) W

#stave_check_axioms [PkgKitTest, StaveSpecs, StaveProofs] 10

end PkgKitTest
