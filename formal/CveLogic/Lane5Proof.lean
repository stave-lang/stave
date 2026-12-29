import CveLogic.Base
import CveLogic.Lane5Spec
import Core.HandlesMisuse
import Core.HashMisuse
import Core.NodeMisuse

set_option autoImplicit false

namespace CveLogic.Lane5

private theorem clear_can_merge_and_flag (flags : UInt32) :
    ((flags &&& pipeBufClearCanMergeMask) &&& pipeBufFlagCanMerge) = 0 := by
  have hm : pipeBufClearCanMergeMask &&& pipeBufFlagCanMerge = 0 := by decide
  rw [UInt32.and_assoc, hm, UInt32.and_zero]

theorem cve_2022_0847_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug ⟨cve_2022_0847_vuln_model, cve_2022_0847_fixed_model⟩
      cve_2022_0847_pre cve_2022_0847_spec := by
  refine CveLogic.exhibits_of_witness (0x11, true, false) trivial ?_ ?_
  · unfold cve_2022_0847_spec cve_2022_0847_vuln_model
    decide
  · intro y _
    unfold cve_2022_0847_spec cve_2022_0847_fixed_model
    by_cases h : (y.2.1 || y.2.2) = true
    · simp only [h, ↓reduceIte, beq_iff_eq]
      exact clear_can_merge_and_flag y.1
    · simp only [h, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true]

theorem cve_2018_8611_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug ⟨cve_2018_8611_vuln_model, cve_2018_8611_fixed_model⟩
      cve_2018_8611_pre cve_2018_8611_spec := by
  refine CveLogic.exhibits_of_witness (1, true, 7, 8) trivial ?_ ?_
  · intro h
    have hfalse := (h rfl).1
    cases hfalse
  · intro y _ hok
    unfold cve_2018_8611_fixed_model at hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2⟩

theorem cve_2018_8405_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug ⟨cve_2018_8405_vuln_model, cve_2018_8405_fixed_model⟩
      cve_2018_8405_pre cve_2018_8405_spec := by
  refine CveLogic.exhibits_of_witness (2, true, false) trivial ?_ ?_
  · intro h
    have heq := (h rfl).2.2
    have hne : (2 : UInt32) ≠ 1 := by decide
    exact hne heq
  · intro y _ hok
    unfold cve_2018_8405_fixed_model at hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2⟩

theorem cve_2020_27950_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug ⟨cve_2020_27950_vuln_model, cve_2020_27950_fixed_model⟩
      cve_2020_27950_pre cve_2020_27950_spec := by
  refine CveLogic.exhibits_of_witness (8, 64, false) trivial ?_ ?_
  · intro h
    have hle : (64 : UInt64).toNat ≤ (8 : UInt64).toNat := h.2 rfl
    have h64 : (64 : UInt64).toNat = 64 := by decide
    have h8 : (8 : UInt64).toNat = 8 := by decide
    rw [h64, h8] at hle
    omega
  · intro y _
    unfold cve_2020_27950_spec cve_2020_27950_fixed_model
    dsimp only
    cases hz : y.2.2
    · by_cases hle : y.2.1 ≤ y.1
      · simp only [Bool.false_or, decide_eq_true hle, ↓reduceIte]
        exact ⟨Nat.le_refl _, fun _ => UInt64.le_iff_toNat_le.mp hle⟩
      · simp only [Bool.false_or, decide_eq_false hle, ↓reduceIte, Bool.false_eq_true]
        have hlt : y.1.toNat < y.2.1.toNat := by
          have hnot : ¬ y.2.1.toNat ≤ y.1.toNat := fun h => hle (UInt64.le_iff_toNat_le.mpr h)
          omega
        exact ⟨Nat.le_of_lt hlt, fun _ => Nat.le_refl _⟩
    · simp only [Bool.true_or, ↓reduceIte]
      exact ⟨Nat.le_refl _, fun hf => by cases hf⟩

theorem cve_2018_8405_bridges_handles_double_free :
    (∃ w v, Core.Handles.Steps Core.Handles.exits Core.Handles.begun
        [.make 0, .begin 0 .kept, .intoRaw 0] w ∧
      Core.Handles.Steps Core.Handles.exits (Core.Handles.copied w 0)
        (Core.Handles.join 0 ++ Core.Handles.join 0) v ∧
      (v.recs 0).frees = 2) ∧
    cve_2018_8405_vuln_model (0, true, true) = true ∧
    cve_2018_8405_fixed_model (0, true, true) = false :=
  ⟨Core.Handles.two_handles_of_one_number_free_the_record_twice, by decide, by decide⟩

theorem cve_2018_8611_bridges_handles_stale_record :
    (∃ w v u, Core.Handles.Steps Core.Handles.exits Core.Handles.begun
        [.make 0, .begin 0 .kept, .intoRaw 0] w ∧
      Core.Handles.Steps Core.Handles.exits (Core.Handles.copied w 0)
        (Core.Handles.join 0) v ∧
      Core.Handles.Steps Core.Handles.exits v [.fromRaw 0, .ask 0] u ∧
      (u.recs 0).mapped = false ∧
      ∃ t, Core.Handles.Step Core.Handles.exits u [.look 0] (some 0) t) ∧
    cve_2018_8611_vuln_model (1, true, 7, 8) = true ∧
    cve_2018_8611_fixed_model (1, true, 7, 8) = false :=
  ⟨Core.Handles.a_second_join_reads_a_record_that_is_gone, by decide, by decide⟩

theorem cve_2022_0847_bridges_hash_stale_slot :
    (¬ ∀ (t u : Core.Hash.Small) (i h : Nat),
      Core.Hash.Good t → t.own = true → i ≤ t.mask → t.hash i = 0 → h ≠ 0 →
      t.mark i h = .ok u → Core.Hash.Sound u) ∧
    (cve_2022_0847_vuln_model (0x11, true, false) &&& pipeBufFlagCanMerge) ≠ 0 ∧
    (cve_2022_0847_fixed_model (0x11, true, false) &&& pipeBufFlagCanMerge) = 0 :=
  ⟨Core.Hash.hash_first_is_not_sound, by decide, by decide⟩

theorem cve_2020_27950_bridges_hash_uninit_entry :
    (∃ t u, Core.Hash.addAll [(1, 1)] Core.Hash.empty = .ok t ∧
      t.mark 2 2 = .ok u ∧
      Core.Hash.get u 2 (Core.Hash.same 2) = .error .undefined ∧
      ∃ w, t.put 2 (2, 20) = .ok w ∧
        Core.Hash.get w 2 (Core.Hash.same 2) = .ok none) ∧
    ¬ cve_2020_27950_spec (8, 64, false) (cve_2020_27950_vuln_model (8, 64, false)) ∧
    cve_2020_27950_spec (8, 64, false) (cve_2020_27950_fixed_model (8, 64, false)) := by
  refine ⟨Core.Hash.a_cut_after_the_hash_leaves_a_slot_without_an_entry, ?_, ?_⟩
  · intro h
    have hle : (64 : UInt64).toNat ≤ (8 : UInt64).toNat := h.2 rfl
    have h64 : (64 : UInt64).toNat = 64 := by decide
    have h8 : (8 : UInt64).toNat = 8 := by decide
    rw [h64, h8] at hle
    omega
  · unfold cve_2020_27950_spec cve_2020_27950_fixed_model
    decide

theorem cve_2020_27950_bridges_node_open_slot :
    (¬ ∀ (p : Core.Node.Flat Nat Nat Nat) es cs (i : Nat),
      p.Is es cs → p.leaf = false → i ≤ es.length → es.length < Core.Node.MAX →
      ∃ p' x, Core.Node.openSlot p i = .ok p' ∧ Core.Node.setVal p' i 0 = .ok x) ∧
    cve_2020_27950_vuln_model (8, 64, false) = 64 ∧
    cve_2020_27950_fixed_model (8, 64, false) = 8 :=
  ⟨Core.Node.open_alone_breaks, by decide, by decide⟩

end CveLogic.Lane5
