import CveLogic.Base
import CveLogic.Lane3Spec
import StaveCore
import Oracle

set_option autoImplicit false

namespace CveLogic.Lane3

theorem cve_2026_94029_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2026_94029_vuln_model, cve_2026_94029_fixed_model⟩
      cve_2026_94029_pre
      cve_2026_94029_spec := by
  refine CveLogic.exhibits_of_witness ⟨1152921504606846976, 1, 32, 1024⟩ ?_ ?_ ?_
  · constructor <;> decide
  · intro h
    have hv : cve_2026_94029_vuln_model ⟨1152921504606846976, 1, 32, 1024⟩ = true := by decide
    have hle := h hv
    simp at hle
  · intro y hy hallow
    dsimp only at hallow
    unfold cve_2026_94029_fixed_model at hallow
    have hbne : y.block_size ≠ 0 := by
      intro hb
      have := UInt64.lt_iff_toNat_lt.mp hy.1
      rw [hb] at this
      simp at this
    have hdne : y.digest_bytes ≠ 0 := by
      intro hd
      have := UInt64.lt_iff_toNat_lt.mp hy.2
      rw [hd] at this
      simp at this
    have hcond : (y.block_size == 0 || y.digest_bytes == 0) = false := by
      simp [hbne, hdne]
    rw [hcond] at hallow
    simp only [Bool.false_eq_true, ↓reduceIte] at hallow
    have hq := CveLogic.quotaAddOk_no_overflow
      (y.file_size / y.block_size)
      (if y.file_size % y.block_size != 0 then (1 : UInt64) else 0)
      (y.max_reply_bytes / y.digest_bytes)
      hallow
    have hdiv_b : (y.file_size / y.block_size).toNat = y.file_size.toNat / y.block_size.toNat :=
      UInt64.toNat_div y.file_size y.block_size
    have hmod_b : (y.file_size % y.block_size).toNat = y.file_size.toNat % y.block_size.toNat :=
      UInt64.toNat_mod y.file_size y.block_size
    have hdiv_d : (y.max_reply_bytes / y.digest_bytes).toNat = y.max_reply_bytes.toNat / y.digest_bytes.toNat :=
      UInt64.toNat_div y.max_reply_bytes y.digest_bytes
    have hextra :
        (if y.file_size % y.block_size != 0 then (1 : UInt64) else 0).toNat =
        (if y.file_size.toNat % y.block_size.toNat ≠ 0 then 1 else 0) := by
      by_cases hrem : y.file_size.toNat % y.block_size.toNat = 0
      · have hzero : y.file_size % y.block_size = 0 :=
          UInt64.toNat_inj.mp (by rw [hmod_b, hrem]; rfl)
        simp [hrem, hzero]
      · have hnz : y.file_size % y.block_size ≠ 0 := by
          intro hzero
          apply hrem
          rw [← hmod_b, hzero]
          rfl
        simp [hrem, hnz]
    rw [hdiv_b, hdiv_d, hextra] at hq
    exact Nat.le_trans (Nat.mul_le_mul_right y.digest_bytes.toNat hq)
      (Nat.div_mul_le_self y.max_reply_bytes.toNat y.digest_bytes.toNat)

theorem cve_2026_137904_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2026_137904_vuln_model, cve_2026_137904_fixed_model⟩
      cve_2026_137904_pre
      cve_2026_137904_spec := by
  refine CveLogic.exhibits_of_witness ⟨50, 100, 100⟩ trivial ?_ ?_
  · intro h
    have hv : cve_2026_137904_vuln_model ⟨50, 100, 100⟩ = true := by decide
    have hle := h hv
    simp at hle
  · intro y _ hallow
    exact CveLogic.quotaAddOk_no_overflow y.client_resets y.server_local_resets y.limit hallow

theorem cve_2026_53217_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2026_53217_vuln_model, cve_2026_53217_fixed_model⟩
      cve_2026_53217_pre
      cve_2026_53217_spec := by
  refine CveLogic.exhibits_of_witness ⟨4096, 64, 1500, 2⟩ ?_ ?_ ?_
  · unfold cve_2026_53217_pre
    decide
  · unfold cve_2026_53217_spec cve_2026_53217_vuln_model
    decide
  · intro y hy
    unfold cve_2026_53217_spec cve_2026_53217_fixed_model
    unfold cve_2026_53217_pre at hy
    have h1 : (y.rx_bytes + y.mh_size).toNat = y.rx_bytes.toNat + y.mh_size.toNat := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : (y.headroom + (y.rx_bytes + y.mh_size)).toNat =
        y.headroom.toNat + (y.rx_bytes + y.mh_size).toNat := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by rw [h1]; omega)
    have h3 : (y.dma_addr + (y.headroom + (y.rx_bytes + y.mh_size))).toNat =
        y.dma_addr.toNat + (y.headroom + (y.rx_bytes + y.mh_size)).toNat := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by rw [h2, h1]; omega)
    rw [h3, h2, h1]
    omega

theorem cve_2026_45569_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2026_45569_vuln_model, cve_2026_45569_fixed_model⟩
      cve_2026_45569_pre
      cve_2026_45569_spec := by
  refine CveLogic.exhibits_of_witness ⟨false, true⟩ ?_ ?_ ?_
  · intro h; cases h
  · intro h
    have hv := h rfl
    simp [cve_2026_45569_vuln_model] at hv
  · intro y _ hc
    unfold cve_2026_45569_fixed_model
    simp [hc]

def cve_2026_137904_vuln_fn : StaveCore.Fn :=
  { name := 0
    isRec := false
    params := [(0, .int .u64), (1, .int .u64), (2, .int .u64)]
    ret := .bool
    req := []
    body := [.ret (some (.cmp .le (.var 0) (.var 2)))] }

def cve_2026_137904_fixed_fn : StaveCore.Fn :=
  { name := 0
    isRec := false
    params := [(0, .int .u64), (1, .int .u64), (2, .int .u64)]
    ret := .bool
    req := []
    body :=
      [ .ifte (.cmp .gt (.var 0) (.var 2))
          [.ret (some (.blit false))]
          []
      , .ret (some (.cmp .le (.var 1) (.bin (.arith .sub .chk) (.var 2) (.var 0)))) ] }

def cve_2026_137904_main_fn : StaveCore.Fn :=
  { name := 1
    isRec := false
    params := []
    ret := .int .i32
    req := []
    body :=
      [ .ifte (.call 0 [.lit .u64 50, .lit .u64 100, .lit .u64 100])
          [.ret (some (.lit .i32 1))]
          [.ret (some (.lit .i32 0))] ] }

def cve_2026_137904_vuln_prog : StaveCore.Prog :=
  { fns := [cve_2026_137904_vuln_fn, cve_2026_137904_main_fn]
    main := 1 }

def cve_2026_137904_fixed_prog : StaveCore.Prog :=
  { fns := [cve_2026_137904_fixed_fn, cve_2026_137904_main_fn]
    main := 1 }

theorem cve_2026_137904_vuln_prog_check :
    Oracle.checkProg cve_2026_137904_vuln_prog = true := by
  decide

theorem cve_2026_137904_fixed_prog_check :
    Oracle.checkProg cve_2026_137904_fixed_prog = true := by
  decide

theorem cve_2026_137904_vuln_prog_safe (n : Nat) :
    StaveCore.run n cve_2026_137904_vuln_prog ≠ .stuck :=
  Oracle.checkProg_run_safe cve_2026_137904_vuln_prog_check n

theorem cve_2026_137904_fixed_prog_safe (n : Nat) :
    StaveCore.run n cve_2026_137904_fixed_prog ≠ .stuck :=
  Oracle.checkProg_run_safe cve_2026_137904_fixed_prog_check n

theorem cve_2026_137904_vuln_prog_run :
    StaveCore.run 32 cve_2026_137904_vuln_prog = .exit 1 := by
  decide

theorem cve_2026_137904_fixed_prog_run :
    StaveCore.run 32 cve_2026_137904_fixed_prog = .exit 0 := by
  decide

theorem cve_2026_137904_vuln_prog_eval_matches_model :
    StaveCore.callFn cve_2026_137904_vuln_prog 32 0
      [.int .u64 50, .int .u64 100, .int .u64 100] =
    .ok (.bool (cve_2026_137904_vuln_model ⟨50, 100, 100⟩)) := by
  rfl

theorem cve_2026_137904_fixed_prog_eval_matches_model :
    StaveCore.callFn cve_2026_137904_fixed_prog 32 0
      [.int .u64 50, .int .u64 100, .int .u64 100] =
    .ok (.bool (cve_2026_137904_fixed_model ⟨50, 100, 100⟩)) := by
  rfl

end CveLogic.Lane3
