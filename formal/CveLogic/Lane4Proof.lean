import CveLogic.Base
import CveLogic.Lane4Spec
import Boundary.Guard
import Buffers

set_option autoImplicit false

namespace CveLogic.Lane4

theorem cve_2018_0172_fixed_sound (x : UInt64 × UInt64 × UInt64 × UInt64)
    (hpre : cve_2018_0172_pre x) :
    cve_2018_0172_spec x (cve_2018_0172_fixed_model x) := by
  rcases x with ⟨opt_len, sub_off, sub_len, min_sub_hdr⟩
  intro hacc
  unfold cve_2018_0172_fixed_model at hacc
  dsimp only at hacc
  by_cases hoff : sub_off > opt_len
  · rw [ite_eq_left hoff] at hacc
    cases hacc
  · rw [ite_eq_right hoff] at hacc
    by_cases hlen : (sub_len == 0 || decide (sub_len < min_sub_hdr)) = true
    · rw [ite_eq_left hlen] at hacc
      cases hacc
    · rw [ite_eq_right hlen] at hacc
      simp only [decide_eq_true_eq] at hacc
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hlen
      have hle : sub_off ≤ opt_len :=
        UInt64.le_iff_toNat_le.mpr (by
          have : ¬ opt_len.toNat < sub_off.toNat :=
            fun hlt => hoff (UInt64.lt_iff_toNat_lt.mpr hlt)
          omega)
      have hnz : sub_len ≠ 0 := hlen.1
      have hpos : 0 < sub_len.toNat := by
        cases h0 : sub_len.toNat with
        | zero =>
          exfalso
          apply hnz
          exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
        | succ k => exact Nat.zero_lt_succ k
      have hhdr : min_sub_hdr.toNat ≤ sub_len.toNat := by
        cases Nat.lt_or_ge sub_len.toNat min_sub_hdr.toNat with
        | inl hlt => exact absurd (UInt64.lt_iff_toNat_lt.mpr hlt) hlen.2
        | inr hge => exact hge
      have hsub : sub_len.toNat ≤ (opt_len - sub_off).toNat :=
        UInt64.le_iff_toNat_le.mp hacc
      rw [UInt64.toNat_sub_of_le opt_len sub_off hle] at hsub
      have hleNat : sub_off.toNat ≤ opt_len.toNat := UInt64.le_iff_toNat_le.mp hle
      exact ⟨hpos, hhdr, by omega⟩

theorem cve_2018_0172_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2018_0172_vuln_model, cve_2018_0172_fixed_model⟩
      cve_2018_0172_pre cve_2018_0172_spec :=
  CveLogic.exhibits_of_witness (16, 12, 8, 2) trivial (by
    intro hspec
    have hacc : cve_2018_0172_vuln_model (16, 12, 8, 2) = true := by decide
    have hbound := (hspec hacc).2.2
    exact absurd hbound (by decide))
    cve_2018_0172_fixed_sound

theorem cve_2021_44228_fixed_sound (x : Bool × Bool × Bool)
    (hpre : cve_2021_44228_pre x) :
    cve_2021_44228_spec x (cve_2021_44228_fixed_model x) := by
  rcases x with ⟨lookups_enabled, is_trusted_source, proto_allowlisted⟩
  intro hacc
  unfold cve_2021_44228_fixed_model at hacc
  cases lookups_enabled <;> cases is_trusted_source <;> cases proto_allowlisted <;>
    simp_all

theorem cve_2021_44228_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2021_44228_vuln_model, cve_2021_44228_fixed_model⟩
      cve_2021_44228_pre cve_2021_44228_spec :=
  CveLogic.exhibits_of_witness (true, false, false) trivial (by
    intro hspec
    have hacc : cve_2021_44228_vuln_model (true, false, false) = true := rfl
    have h := hspec hacc
    cases h.2.1)
    cve_2021_44228_fixed_sound

theorem cve_2022_41328_fixed_sound (x : UInt32 × UInt32 × UInt32 × Bool)
    (hpre : cve_2022_41328_pre x) :
    cve_2022_41328_spec x (cve_2022_41328_fixed_model x) := by
  rcases x with ⟨root_depth, raw_depth, canon_depth, has_encoded_dotdot⟩
  intro hacc
  unfold cve_2022_41328_fixed_model at hacc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
  exact ⟨hacc.1, UInt32.le_iff_toNat_le.mp hacc.2⟩

theorem cve_2022_41328_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2022_41328_vuln_model, cve_2022_41328_fixed_model⟩
      cve_2022_41328_pre cve_2022_41328_spec :=
  CveLogic.exhibits_of_witness (3, 4, 2, true) trivial (by
    intro hspec
    have hacc : cve_2022_41328_vuln_model (3, 4, 2, true) = true := by decide
    have h := hspec hacc
    cases h.1)
    cve_2022_41328_fixed_sound

theorem cve_2024_32113_fixed_sound (x : Bool × Bool × Bool × Bool)
    (hpre : cve_2024_32113_pre x) :
    cve_2024_32113_spec x (cve_2024_32113_fixed_model x) := by
  rcases x with ⟨raw_norm_ok, canon_ok, prefix_match, has_null_or_backslash⟩
  intro hacc
  unfold cve_2024_32113_fixed_model at hacc
  cases canon_ok <;> cases prefix_match <;> cases has_null_or_backslash <;>
    simp_all

theorem cve_2024_32113_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2024_32113_vuln_model, cve_2024_32113_fixed_model⟩
      cve_2024_32113_pre cve_2024_32113_spec :=
  CveLogic.exhibits_of_witness (true, false, false, true) trivial (by
    intro hspec
    have hacc : cve_2024_32113_vuln_model (true, false, false, true) = true := rfl
    have h := hspec hacc
    cases h.1)
    cve_2024_32113_fixed_sound

def canonDepthTest : Boundary.Test :=
  ⟨.le, .arg 0, .arg 2⟩

theorem canonDepthTest_clause_proves (P : Checked.Prog) (C : Checked.CallRel) (d : Nat) :
    (canonDepthTest.clause 4 d).Proves P C 4 (canonDepthTest.Holds P.fn) :=
  Boundary.test_proves canonDepthTest (by decide) (by decide)

theorem cve_2022_41328_fixed_implies_guard_holds (fn : Checked.Fn)
    (root_depth raw_depth canon_depth : UInt32) (has_encoded_dotdot : Bool)
    (h : cve_2022_41328_fixed_model (root_depth, raw_depth, canon_depth, has_encoded_dotdot) = true) :
    canonDepthTest.Holds fn
      [.int root_depth.toNat, .int raw_depth.toNat, .int canon_depth.toNat,
       .int (if has_encoded_dotdot then 1 else 0)]
      none := by
  have hbound := (cve_2022_41328_fixed_sound
    (root_depth, raw_depth, canon_depth, has_encoded_dotdot) trivial h).2
  intro a b ha hb
  simp only [canonDepthTest, Boundary.Side.value, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, Checked.Val.int.injEq] at ha hb
  subst ha
  subst hb
  change (root_depth.toNat : Int) ≤ (canon_depth.toNat : Int)
  exact Int.ofNat_le.mpr hbound

theorem cve_2018_0172_fixed_takeN_in_arena
    (opt_len sub_off sub_len min_sub_hdr : UInt64)
    (h : cve_2018_0172_fixed_model (opt_len, sub_off, sub_len, min_sub_hdr) = true) :
    ∃ a' : Buffers.Arena,
      Buffers.takeN ⟨0, opt_len.toNat, sub_off.toNat⟩ 1 sub_len.toNat =
        some (sub_off.toNat, a') ∧
      sub_off.toNat ≤ a'.used ∧
      a'.used = sub_off.toNat + sub_len.toNat ∧
      a'.used ≤ a'.cap ∧
      a'.cap = opt_len.toNat := by
  have hbound := (cve_2018_0172_fixed_sound
    (opt_len, sub_off, sub_len, min_sub_hdr) trivial h).2.2
  have hpad : Buffers.pad ⟨0, opt_len.toNat, sub_off.toNat⟩ 1 = 0 := by
    simp [Buffers.pad, Nat.mod_one]
  have hacc :
      Buffers.takeN ⟨0, opt_len.toNat, sub_off.toNat⟩ 1 sub_len.toNat =
        some (sub_off.toNat, ⟨0, opt_len.toNat, sub_off.toNat + sub_len.toNat⟩) := by
    have := (Buffers.takeN_accepts ⟨0, opt_len.toNat, sub_off.toNat⟩ 1 sub_len.toNat).mpr (by
      rw [hpad]
      dsimp only
      omega)
    simpa [hpad] using this
  have hbounds := Buffers.takeN_bounds (a := ⟨0, opt_len.toNat, sub_off.toNat⟩)
    (by dsimp only; omega) hacc
  exact ⟨⟨0, opt_len.toNat, sub_off.toNat + sub_len.toNat⟩, hacc,
    by dsimp only; omega, rfl, hbounds.2.2.1, hbounds.2.2.2.1⟩

theorem cve_2018_0172_fixed_part_subset
    (opt_len sub_off sub_len min_sub_hdr : UInt64)
    (blk : Nat) (tag : Model.Tag) (o : Nat)
    (h : cve_2018_0172_fixed_model (opt_len, sub_off, sub_len, min_sub_hdr) = true)
    (hc : (⟨⟨blk, sub_off.toNat, tag⟩, sub_len.toNat⟩ : Buffers.Part).covers blk o) :
    (⟨⟨blk, 0, tag⟩, opt_len.toNat⟩ : Buffers.Part).covers blk o := by
  have hbound := (cve_2018_0172_fixed_sound
    (opt_len, sub_off, sub_len, min_sub_hdr) trivial h).2.2
  rcases hc with ⟨hblk, hlo, hhi⟩
  dsimp only at hlo hhi
  exact ⟨hblk, Nat.zero_le o, by dsimp only; omega⟩

theorem cve_2018_0172_fixed_framed_range
    (opt_len sub_off sub_len min_sub_hdr : UInt64)
    (h : cve_2018_0172_fixed_model (opt_len, sub_off, sub_len, min_sub_hdr) = true) :
    CveLogic.FramedRangeOk opt_len opt_len sub_off sub_len = true := by
  have hbound := (cve_2018_0172_fixed_sound
    (opt_len, sub_off, sub_len, min_sub_hdr) trivial h).2.2
  have hoff : sub_off ≤ opt_len := UInt64.le_iff_toNat_le.mpr (by omega)
  have hsub : sub_len ≤ opt_len - sub_off := by
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [UInt64.toNat_sub_of_le opt_len sub_off hoff]
    omega
  unfold CveLogic.FramedRangeOk
  simp only [decide_eq_true_eq]
  exact ⟨UInt64.le_refl opt_len, hoff, hsub⟩

end CveLogic.Lane4
