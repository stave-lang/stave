import PtxLeaf.Steps
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

theorem sext_keep {m n : Nat} (h : m ≤ n) (v : BitVec 64) : sext m (keep n v) = sext m v := by
  have : (keep n v).setWidth m = v.setWidth m := by
    unfold keep; ext i hi
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
    by_cases h64 : i < 64
    · have : i < n := by omega
      simp [h64, this]
    · have : v.getLsbD i = false := BitVec.getLsbD_of_ge v i (by omega)
      simp [this]
  unfold sext; rw [this]

theorem ofNat_ofInt (n : Nat) : BitVec.ofNat 64 n = BitVec.ofInt 64 (n : Int) := (ofInt_natCast n).symm

theorem and_low (v : BitVec 64) : BinOp.and.run 16 (keep 16 v) 255#64 = keep 16 (keep 8 v) := by
  simp only [BinOp.run]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_keep, BitVec.getLsbD_and]
  by_cases h : i < 8
  · have h' : i < 16 := by omega
    have : (255#64).getLsbD i = true := by
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega
    simp [hi, h, h', this]
  · have : (255#64).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat]
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
    simp [h, this]

theorem int_val {s : Bool} {w : Ir.IntW} {mt : Ptx.Ty} (h1 : mt.bits = w.bits) (h2 : mt.signed = s ∨ 16 ≤ w.bits) (N : Nat) :
    keep (regW w.bits) (mt.ext (BitVec.ofNat 64 N)) = W (regW w.bits) ((Ir.IT.mk s w.bits).wrap N) := by
  rw [ext_eq, h1, ofNat_ofInt]
  by_cases h8 : w.bits = 8
  · rw [h8] at h2 ⊢
    have hs : mt.signed = s := by rcases h2 with h2 | h2; exact h2; omega
    rw [hs]
    cases s
    · show keep 16 (keep 8 _) = _
      rw [← and_low]; exact wrap8U N
    · show keep 16 (sext 8 _) = _
      rw [← sext_keep (m := 8) (n := 16) (by decide)]; exact wrap8S N
  · have hr : regW w.bits = w.bits := by cases w <;> first | rfl | exact absurd rfl h8
    have hw : Wide w.bits := hr ▸ regW_wide (w := w)
    rw [hr, wrap_W hw]
    split
    · exact keep_sext (Nat.le_refl _) _
    · exact keep_self _ _

theorem nat_one (r : Ir.Raw) : r.nat 0 1 = (r 0).toNat := by rw [raw_nat]; rfl

theorem size_pos (t : Ptx.Ty) : 0 < t.bytes := by cases t <;> decide

theorem kind_size {c : Cx} {t : Ir.Ty} {mt : Ptx.Ty} {k : Cx.MemKind} (h : c.memKind t mt = some k) : (c.K.T.lay t).size = mt.bytes := by
  unfold Cx.memKind at h
  split at h
  · cases h
  · rename_i h'; simpa using h'

theorem load_num {c : Cx} {t : Ir.Ty} {mt : Ptx.Ty} {n : Nat} (h : c.memKind t mt = some (.num n)) (raw : Ir.Raw) :
    keep n (mt.ext (BitVec.ofNat 64 (raw.nat 0 mt.bytes))) = keep n (wordOf (c.K.T.load t raw)) := by
  unfold Cx.memKind at h
  split at h
  · cases h
  unfold Ir.Types.load Ir.Types.depth Ir.Types.decode
  split at h
  · rename_i s w hk
    rw [hk]
    split at h
    · rename_i hc
      cases h
      have hb : mt.bytes = w.bits / 8 := by unfold Ptx.Ty.bytes; rw [hc.1]; cases w <;> rfl
      rw [hb, int_val hc.1 hc.2.2]
      rfl
    · cases h
  · split at h <;> cases h
  · rename_i hk
    rw [hk]
    split at h
    · rename_i hc; subst hc; cases h
      show keep 32 (keep 32 _) = keep 32 (BitVec.ofNat 64 (Ir.nat (raw.at 0 4)))
      rw [keep_self]; rfl
    · cases h
  · rename_i hk
    rw [hk]
    split at h
    · rename_i hc; subst hc; cases h
      show keep 64 (keep 64 _) = keep 64 (BitVec.ofNat 64 (Ir.nat (raw.at 0 8)))
      rw [keep_self]; rfl
    · cases h
  · rename_i u hk
    rw [hk]
    split at h
    · rename_i hc; cases h
      have hb : mt.bytes = 8 := by unfold Ptx.Ty.bytes; rw [hc.1]
      simp only [hc.2.2, Bool.false_eq_true, ite_false, hb]
      have he := keep_ext mt (BitVec.ofNat 64 (raw.nat 0 8))
      rw [hc.1] at he
      exact he
    · cases h
  · rename_i u hk
    rw [hk]
    split at h
    · rename_i hc; cases h
      have hb : mt.bytes = 8 := by unfold Ptx.Ty.bytes; rw [hc.1]
      simp only [hc.2.2, Bool.false_eq_true, ite_false, hb]
      have he := keep_ext mt (BitVec.ofNat 64 (raw.nat 0 8))
      rw [hc.1] at he
      exact he
    · cases h
  · cases h

theorem load_flag {c : Cx} {t : Ir.Ty} {mt : Ptx.Ty} (h : c.memKind t mt = some .flag) (raw : Ir.Raw) :
    mt = .u8 ∧ c.K.T.load t raw = .bool (raw 0 != 0) := by
  unfold Cx.memKind at h
  split at h
  · cases h
  split at h
  · split at h <;> cases h
  · rename_i hk
    split at h
    · rename_i hc
      refine ⟨hc, ?_⟩
      unfold Ir.Types.load Ir.Types.depth Ir.Types.decode
      rw [hk]
    · cases h
  all_goals first | (split at h <;> cases h) | cases h

end PtxLeaf
