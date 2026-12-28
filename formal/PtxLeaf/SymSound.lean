import PtxLeaf.Sym
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

theorem ext_eq (t : Ptx.Ty) (v : BitVec 64) : t.ext v = if t.signed then sext t.bits v else keep t.bits v := rfl

theorem keep_sext {m n : Nat} (h : n ≤ m) (v : BitVec 64) : keep n (sext m v) = keep n v := by
  unfold keep sext
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  by_cases h1 : i < n
  · have : i < m := by omega
    simp [h1, this, hi]
  · simp [h1]

theorem keep_ext (t : Ptx.Ty) (v : BitVec 64) : keep t.bits (t.ext v) = keep t.bits v := by
  rw [ext_eq]
  split
  · exact keep_sext (Nat.le_refl _) v
  · exact keep_self _ v

theorem keep_and (n : Nat) (a b : BitVec 64) : keep n (keep n a &&& keep n b) = keep n (a &&& b) := by
  unfold keep; ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  by_cases h : i < n <;> simp [h, hi]

theorem keep_or (n : Nat) (a b : BitVec 64) : keep n (keep n a ||| keep n b) = keep n (a ||| b) := by
  unfold keep; ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
  by_cases h : i < n <;> simp [h, hi]

theorem keep_xor (n : Nat) (a b : BitVec 64) : keep n (keep n a ^^^ keep n b) = keep n (a ^^^ b) := by
  unfold keep; ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor]
  by_cases h : i < n <;> simp [h, hi]

theorem keep_not (n : Nat) (a : BitVec 64) : keep n (a ^^^ keep n (BitVec.allOnes 64)) = keep n (~~~a) := by
  unfold keep; ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes]
  by_cases h : i < n <;> simp [h, hi]

theorem sext_eq_iff (n : Nat) (a b : BitVec 64) : (sext n a == sext n b) = (keep n a == keep n b) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor
  · intro h
    have := congrArg (keep n) h
    rwa [keep_sext (Nat.le_refl n), keep_sext (Nat.le_refl n)] at this
  · intro h
    have h2 : a.setWidth n = b.setWidth n := by
      ext i hi
      have := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      by_cases h64 : i < 64
      · simpa [keep, BitVec.getLsbD_setWidth, hi, h64] using this
      · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h64)]
    unfold sext
    rw [h2]

theorem ext_beq (t : Ptx.Ty) (a b : BitVec 64) : (t.ext a == t.ext b) = (keep t.bits a == keep t.bits b) := by
  rw [ext_eq, ext_eq]
  split
  · exact sext_eq_iff _ a b
  · rfl

theorem binE_ok {ρ : Rho} {op : Ptx.Bin} {t : Ptx.Ty} {a b e : E} (ht : op.okTy t = true) (h : binE op t a b = some e) :
    ∃ v, Ptx.evalBin op t (a.eval ρ) (b.eval ρ) = some v ∧ keep t.bits v = e.eval ρ := by
  cases op <;> simp only [binE, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [Ptx.Bin.okTy] at ht <;> simp only [Ptx.evalBin, ht, ite_true, Option.some.injEq, exists_eq_left'] <;>
    simp only [E.eval, BinOp.run]
  · exact keep_ext t _
  · exact keep_ext t _
  · exact keep_ext t _
  · rw [keep_ext, Ptx.mulHigh]
    by_cases hs : t.signed = true <;> simp only [hs, ite_true, ite_false, Bool.false_eq_true, ext_eq]
  · have : t.signed = false := by cases t <;> simp_all [Ptx.Ty.logic, Ptx.Ty.signed]
    simp only [ext_eq, this, Bool.false_eq_true, ite_false, keep_and]
  · have : t.signed = false := by cases t <;> simp_all [Ptx.Ty.logic, Ptx.Ty.signed]
    simp only [ext_eq, this, Bool.false_eq_true, ite_false, keep_or]
  · have : t.signed = false := by cases t <;> simp_all [Ptx.Ty.logic, Ptx.Ty.signed]
    simp only [ext_eq, this, Bool.false_eq_true, ite_false, keep_xor]
  · exact keep_ext t _
  · by_cases hs : t.signed = true <;> simp only [hs, ite_true, ite_false, Bool.false_eq_true, ext_eq] <;> rfl

theorem count_or {t : Ptx.Ty} (h : t.count = true) : t = .b32 ∨ t = .b64 := by cases t <;> simp_all [Ptx.Ty.count]

theorem small_keep {n z : Nat} (h : z < 2 ^ n) : keep n (BitVec.ofNat 64 z) = BitVec.ofNat 64 z := by
  apply BitVec.eq_of_toNat_eq
  unfold keep
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h1 : z % 2 ^ 64 % 2 ^ n = z % 2 ^ 64 := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) h)
  rw [h1, Nat.mod_mod]

theorem popCount_le (n : Nat) (v : BitVec 64) : Ptx.popCount n v ≤ n := by
  unfold Ptx.popCount
  exact Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)

theorem leadZeros_le (n : Nat) (v : BitVec 64) : Ptx.leadZeros n v ≤ n := by
  unfold Ptx.leadZeros
  exact Nat.le_trans (List.takeWhile_prefix _).length_le (Nat.le_of_eq List.length_range)

theorem unE_ok {ρ : Rho} {op : Ptx.Un} {t : Ptx.Ty} {a e : E} (ht : op.okTy t = true) (h : unE op t a = some e) :
    ∃ v, Ptx.evalUn op t (a.eval ρ) = some v ∧ keep (op.dst t).bits v = e.eval ρ := by
  cases op <;> simp only [unE, Option.some.injEq, reduceCtorEq, Option.ite_none_left_eq_some] at h
  · obtain ⟨hf, rfl⟩ := h
    have hi : (t.int && t.signed) = true := by
      simp only [Ptx.Un.okTy, Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · exact ht
      · exact absurd ht hf
    refine ⟨_, by simp only [Ptx.evalUn, hi, ite_true]; rfl, ?_⟩
    show keep t.bits _ = _
    rw [keep_ext]
    simp only [E.eval, BinOp.run, BitVec.zero_sub]
  · subst h
    simp only [Ptx.Un.okTy] at ht
    refine ⟨_, by simp only [Ptx.evalUn, ht, ite_true]; rfl, ?_⟩
    show keep t.bits _ = _
    rw [keep_ext]
    simp only [E.eval, BinOp.run, ones, keep_not]
  · subst h
    simp only [Ptx.Un.okTy] at ht
    refine ⟨_, by simp only [Ptx.evalUn, ht, ite_true]; rfl, ?_⟩
    rcases count_or ht with rfl | rfl
    · rfl
    · exact (small_keep (n := 32) (Nat.lt_of_le_of_lt (popCount_le 64 _) (by decide))).trans
        (small_keep (n := 64) (Nat.lt_of_le_of_lt (popCount_le 64 _) (by decide))).symm
  · subst h
    simp only [Ptx.Un.okTy] at ht
    refine ⟨_, by simp only [Ptx.evalUn, ht, ite_true]; rfl, ?_⟩
    rcases count_or ht with rfl | rfl
    · rfl
    · exact (small_keep (n := 32) (Nat.lt_of_le_of_lt (leadZeros_le 64 _) (by decide))).trans
        (small_keep (n := 64) (Nat.lt_of_le_of_lt (leadZeros_le 64 _) (by decide))).symm
  · subst h
    simp only [Ptx.Un.okTy] at ht
    refine ⟨_, by simp only [Ptx.evalUn, ht, ite_true]; rfl, ?_⟩
    rcases count_or ht with rfl | rfl <;> rfl

theorem cvtE_ok {ρ : Rho} {dt st : Ptx.Ty} {a : E} : keep dt.bits (dt.ext (st.ext (a.eval ρ))) = (cvtE st dt.bits a).eval ρ := by
  rw [keep_ext, ext_eq]
  unfold cvtE
  by_cases hs : st.signed = true
  · by_cases hb : st.bits < dt.bits
    · simp [hs, hb, E.eval]
    · simp only [hs, ite_true, hb, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, mkZx_ok]
      exact keep_sext (by omega) _
  · simp only [hs, Bool.false_eq_true, ite_false, Bool.false_and, mkZx_ok]
    rw [keep_min, Nat.min_comm]

theorem cmpE_ok {ρ : Rho} {c : Ptx.Cmp} {t : Ptx.Ty} {a b e : E} (ht : c.okTy t = true) (hf : t.float = false)
    (h : cmpE c t a b = some e) :
    ∃ v, Ptx.evalCmp c t (a.eval ρ) (b.eval ρ) = some v ∧ bit v = e.eval ρ := by
  have hi : ∃ v, Ptx.cmpInt c t (t.ext (a.eval ρ)) (t.ext (b.eval ρ)) = some v ∧ bit v = e.eval ρ := by
    cases c <;> simp only [cmpE, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp only [Ptx.cmpInt, Option.some.injEq, exists_eq_left', mkCmp_ok]
    · simp only [CmpOp.run, ext_beq]
    · simp only [CmpOp.run, bne, ext_beq]
    all_goals
      by_cases hs : t.signed = true <;>
      simp only [hs, ite_true, ite_false, Bool.false_eq_true, Ptx.less, ext_eq, CmpOp.run]
  have he : Ptx.evalCmp c t (a.eval ρ) (b.eval ρ) = Ptx.cmpInt c t (t.ext (a.eval ρ)) (t.ext (b.eval ρ)) := by
    unfold Ptx.evalCmp
    cases c <;> cases t <;> first | rfl | (exact absurd ht (by decide)) | (exact absurd hf (by decide))
  rw [he]; exact hi

theorem Sy.canon_ok {ρ : Rho} {s : Ptx.State} {y : Sy} (h : Holds ρ s y) (e : E) : (y.canon e).eval ρ = e.eval ρ := by
  unfold Sy.canon
  cases hc : find y.eqs e with
  | none => rfl
  | some b => exact (h.eqs _ _ (find_mem hc)).symm

theorem Sy.opnd_ok {ρ : Rho} {e : Ptx.Env} {s : Ptx.State} {y : Sy} (h : Holds ρ s y) {t : Ptx.Ty} {o : Opnd} {x : E}
    (k : y.opnd t o = some x) : s.opnd e t o = some (x.eval ρ) := by
  cases o with
  | reg r => exact h.regs _ _ (find_mem k)
  | imm i =>
    simp only [Sy.opnd, Option.map_eq_some_iff] at k
    obtain ⟨c, hc, rfl⟩ := k
    exact hc
  | sreg r => cases k
  | sym n => cases k

theorem bits_of_fits {t : Ptx.Ty} {c : Ptx.Cls} (h : t.fits c = true) : c.bits = t.bits := by
  cases t <;> cases c <;> simp_all [Ptx.Ty.fits, Ptx.Ty.bits, Ptx.Cls.bits, Ptx.Cls.bare, Ptx.Ty.bit, Ptx.Ty.float]

theorem withOpnd_ok {e : Ptx.Env} {s : Ptx.State} {t : Ptx.Ty} {o : Opnd} {v : BitVec 64} (h : s.opnd e t o = some v)
    (k : BitVec 64 → Ptx.Out) : Ptx.withOpnd e s t o k = k v := by
  unfold Ptx.withOpnd; rw [h]

theorem Sy.nonzero_ok {ρ : Rho} {s : Ptx.State} {y : Sy} (h : Holds ρ s y) {n : Nat} {b : E} (k : y.nonzero n b = true) :
    keep n (b.eval ρ) ≠ 0#64 := by
  have go : y.canon (.cmp .eq n b (.k 0#64)) = .k 0#64 → keep n (b.eval ρ) ≠ 0#64 := fun k hb => by
    have h1 := Sy.canon_ok h (.cmp .eq n b (.k 0#64))
    rw [k] at h1
    have h2 : (0#64 : BitVec 64) = bit (keep n (b.eval ρ) == keep n 0#64) := h1
    rw [hb] at h2
    have h3 : keep n 0#64 = 0#64 := by unfold keep; simp
    rw [h3] at h2
    exact absurd h2 (by decide)
  unfold Sy.nonzero at k
  split at k
  · rename_i c
    have k' : ¬keep n c = 0#64 := by simpa using k
    exact k'
  · exact go (by simpa using k)

theorem Sy.divE_ok {ρ : Rho} {s : Ptx.State} {y : Sy} (h : Holds ρ s y) {op : Ptx.Bin} {t : Ptx.Ty} {a b e : E}
    (k : y.divE op t a b = some e) :
    (∃ v, Ptx.evalBin op t (a.eval ρ) (b.eval ρ) = some v ∧ keep t.bits v = e.eval ρ) ∧ (op.dst t).bits = t.bits := by
  unfold Sy.divE at k
  split at k
  · rename_i hc
    obtain ⟨h1, h2, h3⟩ := hc
    have h4 := Sy.nonzero_ok h h3
    have ex : ∀ v, t.ext v = keep t.bits v := fun v => by rw [ext_eq, h1]; rfl
    have hr : ∀ x z, Ptx.roundsBothWays t x z = true := fun x z => by unfold Ptx.roundsBothWays; rw [h1]; rfl
    split at k
    · cases k
      refine ⟨⟨_, by simp only [Ptx.evalBin, h2, ite_true, Ptx.divide, hr, Ptx.truncDiv, ex, h4, ite_false, h1, Bool.false_eq_true, Option.map_some]; rfl, ?_⟩, rfl⟩
      rw [keep_self]; rfl
    · cases k
      refine ⟨⟨_, by simp only [Ptx.evalBin, h2, ite_true, Ptx.divide, hr, Ptx.truncDiv, ex, h4, ite_false, h1, Bool.false_eq_true, Option.map_some]; rfl, ?_⟩, rfl⟩
      rw [keep_self]; rfl
    · cases k
  · cases k

theorem Sy.binary_ok {ρ : Rho} {s : Ptx.State} {y : Sy} (h : Holds ρ s y) {op : Ptx.Bin} {t : Ptx.Ty} {a b e : E} (ht : op.okTy t = true)
    (k : y.binary op t a b = some e) :
    (∃ v, Ptx.evalBin op t (a.eval ρ) (b.eval ρ) = some v ∧ keep t.bits v = e.eval ρ) ∧ (op.dst t).bits = t.bits := by
  unfold Sy.binary at k
  split at k
  · rename_i e' hb
    cases k
    exact ⟨binE_ok ht hb, by cases op <;> simp_all [binE, Ptx.Bin.dst]⟩
  · exact Sy.divE_ok h k

theorem Sy.pure_ok {ρ : Rho} {e : Ptx.Env} {s : Ptx.State} {y : Sy} (h : Holds ρ s y) (hx : Fixed ρ s) {i : Instr} {d : Reg} {x : E}
    (ht : i.typed = true) (k : y.pure i = some (d, x)) :
    ∃ v, Ptx.run e s i = .next (s.setReg d v).advance ∧ keep d.cls.bits v = x.eval ρ := by
  unfold Sy.pure at k
  split at k
  · rename_i t d' r
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨⟨hv, hb⟩, rfl, rfl⟩ := k
    refine ⟨ρ.sr r, ?_, by rw [hb]; rfl⟩
    simp only [Ptx.run, hv, Bool.false_eq_true, ite_false]
    rw [withOpnd_ok (v := ρ.sr r)]
    · rfl
    · simp only [Ptx.State.opnd, hv, Bool.false_eq_true, ite_false, hx r hv]
  · rename_i t d' a hn
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨u, hu, rfl, rfl⟩ := k
    simp only [Instr.typed, Bool.and_eq_true] at ht
    refine ⟨t.ext (u.eval ρ), ?_, by rw [bits_of_fits ht.1.2, keep_ext, mkZx_ok]⟩
    cases a with
    | sreg r => cases hu
    | _ => simp only [Ptx.run]; rw [withOpnd_ok (Sy.opnd_ok h hu)]; rfl
  · rename_i d' lo hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨u, hu, w, hw, rfl, rfl⟩ := k
    simp only [Instr.typed, Bool.and_eq_true, beq_iff_eq] at ht
    refine ⟨Ptx.pair32 (u.eval ρ) (w.eval ρ), ?_, ?_⟩
    · simp only [Ptx.run]; rw [withOpnd_ok (Sy.opnd_ok h hu), withOpnd_ok (Sy.opnd_ok h hw)]
      simp only [Ptx.State.set]
    · rw [ht.1.1]
      simp only [E.eval, mkZx_ok]
      show keep 64 (keep 32 (u.eval ρ) ||| (w.eval ρ <<< 32)) = keep 64 (keep 32 (u.eval ρ) ||| keep 64 (w.eval ρ <<< amount 64 32#64))
      rw [Ptx.keep_64 (w.eval ρ <<< _)]; rfl
  · rename_i op t d' a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨u, hu, w, hw, rfl, rfl⟩ := k
    simp only [Instr.typed, Bool.and_eq_true] at ht
    obtain ⟨v, hv, hk⟩ := unE_ok (ρ := ρ) ht.1.1 hw
    refine ⟨v, ?_, ?_⟩
    · simp only [Ptx.run]; rw [withOpnd_ok (Sy.opnd_ok h hu)]; simp only [hv, Ptx.State.put, Ptx.State.set]
    · have hb := bits_of_fits ht.1.2
      rw [hb, hk]
  · rename_i op t d' a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨u, hu, w, hw, z, hz, rfl, rfl⟩ := k
    simp only [Instr.typed, Bool.and_eq_true] at ht
    obtain ⟨⟨v, hv, hk⟩, this⟩ := Sy.binary_ok h ht.1.1.1 hz
    refine ⟨v, ?_, ?_⟩
    · simp only [Ptx.run]; rw [withOpnd_ok (Sy.opnd_ok h hu), withOpnd_ok (Sy.opnd_ok h hw)]
      simp only [hv, Ptx.State.put, Ptx.State.set]
    · have hb := bits_of_fits ht.1.1.2
      rw [hb, this, hk]
  · rename_i t d' a b c
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨u, hu, w, hw, z, hz, rfl, rfl⟩ := k
    simp only [Instr.typed, Bool.and_eq_true, Ptx.Tern.okTy] at ht
    refine ⟨t.ext (u.eval ρ * w.eval ρ + z.eval ρ), ?_, ?_⟩
    · simp only [Ptx.run]; rw [withOpnd_ok (Sy.opnd_ok h hu), withOpnd_ok (Sy.opnd_ok h hw),
        withOpnd_ok (t := Ptx.Tern.madLo.third t) (Sy.opnd_ok h hz)]
      simp only [Ptx.evalTern, ht.1.1.1.1, ite_true, Ptx.State.put, Ptx.State.set]
    · rw [bits_of_fits ht.1.1.1.2, keep_ext]
      simp only [E.eval, BinOp.run]
      generalize u.eval ρ * w.eval ρ = p
      unfold keep
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
      have hb : t.bits ≤ 64 := by cases t <;> decide
      have h2 : 2 ^ 64 = 2 ^ t.bits * 2 ^ (64 - t.bits) := by rw [← Nat.pow_add]; congr 1; omega
      have hd : ∀ x : Nat, x % 2 ^ 64 % 2 ^ t.bits = x % 2 ^ t.bits := fun x => by
        rw [h2]; exact Nat.mod_mul_right_mod _ _ _
      have hlt : ∀ x : Nat, x % 2 ^ t.bits % 2 ^ 64 = x % 2 ^ t.bits := fun x => by
        apply Nat.mod_eq_of_lt
        exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hb)
      rw [hd, hlt, hlt, hd, hlt, Nat.mod_add_mod]
  · rename_i d' a b c
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨u, hu, k⟩ := k
    split at k
    · rename_i hw
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k
      obtain ⟨z, hz, rfl, rfl⟩ := k
      simp only [Instr.typed, Bool.and_eq_true] at ht
      refine ⟨(Ptx.pair32 (u.eval ρ) (u.eval ρ) <<< ((z.eval ρ).setWidth 5).toNat) >>> 32, ?_, ?_⟩
      · simp only [Ptx.run]; rw [withOpnd_ok (Sy.opnd_ok h hu), withOpnd_ok (Sy.opnd_ok h hw),
          withOpnd_ok (t := Ptx.Tern.shfL.third .b32) (Sy.opnd_ok h hz)]
        simp only [Ptx.evalTern, ite_true, Ptx.State.put, Ptx.State.set]
      · rw [bits_of_fits ht.1.1.1.2]; rfl
    · cases k
  · rename_i d' a b c
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨u, hu, k⟩ := k
    split at k
    · rename_i hw
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k
      obtain ⟨z, hz, rfl, rfl⟩ := k
      simp only [Instr.typed, Bool.and_eq_true] at ht
      refine ⟨keep 32 (Ptx.pair32 (u.eval ρ) (u.eval ρ) >>> ((z.eval ρ).setWidth 5).toNat), ?_, ?_⟩
      · simp only [Ptx.run]; rw [withOpnd_ok (Sy.opnd_ok h hu), withOpnd_ok (Sy.opnd_ok h hw),
          withOpnd_ok (t := Ptx.Tern.shfR.third .b32) (Sy.opnd_ok h hz)]
        simp only [Ptx.evalTern, ite_true, Ptx.State.put, Ptx.State.set]
      · rw [bits_of_fits ht.1.1.1.2]; exact keep_self _ _
    · cases k
  · rename_i d' a b c
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨u, hu, k⟩ := k
    split at k
    · rename_i hw
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k
      obtain ⟨z, hz, rfl, rfl⟩ := k
      simp only [Instr.typed, Bool.and_eq_true] at ht
      refine ⟨permute (u.eval ρ) (z.eval ρ), ?_, ?_⟩
      · simp only [Ptx.run]; rw [withOpnd_ok (Sy.opnd_ok h hu), withOpnd_ok (Sy.opnd_ok h hw),
          withOpnd_ok (t := Ptx.Tern.prmt.third .b32) (Sy.opnd_ok h hz)]
        simp only [Ptx.evalTern, ite_true, Ptx.State.put, Ptx.State.set]
        rfl
      · rw [bits_of_fits ht.1.1.1.2]; rfl
    · cases k
  · rename_i d' n o
    simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, Prod.mk.injEq] at k
    obtain ⟨⟨hc, ho⟩, ⟨q, x'⟩, hq, rfl, rfl⟩ := k
    have hm := List.mem_of_find?_eq_some hq
    have he := List.find?_some hq
    simp only [beq_iff_eq] at he
    subst he
    obtain ⟨a, a1, a2, a3⟩ := h.slots _ _ hm
    refine ⟨x'.eval ρ, ?_, by rw [hc]; exact keep_top (Nat.le_refl _) _⟩
    have ho' : ¬2 ^ 31 ≤ o := by omega
    simp only [Ptx.run, Ptx.execLd, Ptx.place, ite_eq_right ho', Ptx.State.base, Ptx.State.symbol, a1]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one, show Ptx.Ty.bytes .u64 = 8 from rfl, a2, ite_true,
      Ptx.Place.mem, Ptx.State.space, Ptx.Place.addr, Ptx.loads, a3, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Ptx.setRegs]
    rfl
  · rename_i dt st d' a
    simp only [Option.ite_none_right_eq_some] at k
    obtain ⟨⟨hb, hd, hs⟩, k⟩ := k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨u, hu, rfl, rfl⟩ := k
    refine ⟨dt.ext (st.ext (u.eval ρ)), ?_, by rw [← hb]; exact cvtE_ok⟩
    simp only [Ptx.run]; rw [withOpnd_ok (Sy.opnd_ok h hu)]
    simp only [Ptx.evalCvt, hd, hs, Bool.and_self, ite_true, Ptx.State.put, Ptx.State.set]
  · rename_i c t p a b
    simp only [Option.ite_none_left_eq_some] at k
    obtain ⟨hf, k⟩ := k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨u, hu, w, hw, z, hz, rfl, rfl⟩ := k
    simp only [Instr.typed, Bool.and_eq_true] at ht
    obtain ⟨v, hv, hk⟩ := cmpE_ok (ρ := ρ) ht.1.1.1 (by simpa using hf) hz
    refine ⟨bit v, ?_, ?_⟩
    · simp only [Ptx.run]; rw [withOpnd_ok (Sy.opnd_ok h hu), withOpnd_ok (Sy.opnd_ok h hw)]
      simp only [hv]; rfl
    · rw [keep_bit, hk]
      cases p.cls <;> decide
  · rename_i t d' a b p
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨q, hq, u, hu, w, hw, rfl, rfl⟩ := k
    simp only [Instr.typed, Bool.and_eq_true] at ht
    have hp : s.pred p = some (q.eval ρ != 0#64) := by
      unfold Ptx.State.pred; rw [h.regs _ _ (find_mem hq)]; rfl
    refine ⟨t.ext (if q.eval ρ = 0#64 then w.eval ρ else u.eval ρ), ?_, ?_⟩
    · simp only [Ptx.run, Ptx.withPred, hp]
      by_cases hz : q.eval ρ = 0#64
      · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
        rw [withOpnd_ok (Sy.opnd_ok h hw)]; rfl
      · have : (q.eval ρ != 0#64) = true := by simpa using hz
        simp only [this, ite_true, hz, ite_false]
        rw [withOpnd_ok (Sy.opnd_ok h hu)]; rfl
    · rw [bits_of_fits ht.1.1.1.2, keep_ext]
      simp only [E.eval, mkZx_ok]
      split <;> rfl
  · cases k

theorem step_instr {e : Ptx.Env} {s : Ptx.State} {i : Instr} (hf : s.fn.body[s.pc]? = some (.instr none i)) (ht : i.typed = true) :
    Ptx.step e s = Ptx.run e s i := by
  unfold Ptx.step Ptx.State.fetch Ptx.Func.fetch
  rw [hf]
  simp only [Ptx.exec, ht, ite_true]

theorem Holds.set {ρ : Rho} {s : Ptx.State} {y : Sy} (h : Holds ρ s y) {d : Reg} {v : BitVec 64} {x : E}
    (hv : keep d.cls.bits v = x.eval ρ) : Holds ρ (s.setReg d v).advance (y.set d x) := by
  refine ⟨congrArg (· + 1) h.pc, ?_, h.eqs, h.slots⟩
  intro r z hz
  simp only [Sy.set, List.mem_cons, Prod.mk.injEq, List.mem_filter, bne_iff_ne, ne_eq] at hz
  rcases hz with ⟨rfl, rfl⟩ | ⟨hm, hn⟩
  · show (s.setReg r v).reg r = _
    rw [Ptx.State.reg_setReg, hv, Sy.canon_ok h]
  · show (s.setReg d v).reg r = _
    rw [Ptx.State.reg_setReg_other _ _ _ _ hn]
    exact h.regs _ _ hm

theorem guard_step {e : Ptx.Env} {s : Ptx.State} {f : Func} {g : Ptx.Guard} {l : String} {b : Bool} {t : Nat} (hf : s.fn = f)
    (hb : f.body[s.pc]? = some (.instr (some g) (.bra l))) (hg : g.typed = true) (hp : s.pred g.p = some b) (ht : f.target l = some t) :
    Ptx.step e s = .next (if b != g.neg then s.goto t else s.advance) := by
  unfold Ptx.step Ptx.State.fetch Ptx.Func.fetch
  rw [hf, hb]
  simp only [hg, ite_true, Ptx.withPred, hp]
  by_cases hc : (b != g.neg) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    show Ptx.run e s (.bra l) = _
    simp only [Ptx.run, hf, ht]
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem guard_past {e : Ptx.Env} {s : Ptx.State} {f : Func} {g : Ptx.Guard} {i : Instr} {b : Bool} (hf : s.fn = f)
    (hb : f.body[s.pc]? = some (.instr (some g) i)) (hg : g.typed = true) (hp : s.pred g.p = some b) (hn : (b != g.neg) = false) :
    Ptx.step e s = .next s.advance := by
  unfold Ptx.step Ptx.State.fetch Ptx.Func.fetch
  rw [hf, hb]
  simp only [hg, ite_true, Ptx.withPred, hp, hn, Bool.false_eq_true, ite_false]

theorem Sy.two_ok {ρ : Rho} {e : Ptx.Env} {s : Ptx.State} {y : Sy} (h : Holds ρ s y) (_hx : Fixed ρ s) {i : Instr} {d d' : Reg} {x x' : E}
    (ht : i.typed = true) (k : y.two i = some (d, x, d', x')) :
    ∃ v v', Ptx.run e s i = .next ((s.setReg d v).setReg d' v').advance ∧ Holds ρ ((s.setReg d v).setReg d' v').advance (y.set2 d x d' x') := by
  unfold Sy.two at k
  split at k
  · rename_i lo hi a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨u, hu, rfl, rfl, rfl, rfl⟩ := k
    simp only [Instr.typed, Bool.and_eq_true] at ht
    have b1 : lo.cls.bits = 32 := by
      have : lo.cls = .b32 := by simpa [Reg.is32] using ht.1.1.2
      rw [this]; rfl
    have b2 : hi.cls.bits = 32 := by
      have : hi.cls = .b32 := by simpa [Reg.is32] using ht.1.2
      rw [this]; rfl
    refine ⟨u.eval ρ, u.eval ρ >>> 32, ?_, ?_⟩
    · simp only [Ptx.run]; rw [withOpnd_ok (Sy.opnd_ok h hu)]
    · have h1 := h.set (d := lo) (v := u.eval ρ) (x := mkZx 32 u) (by rw [b1, mkZx_ok])
      have h2 := h1.set (d := hi) (v := u.eval ρ >>> 32) (x := .zx 32 (.bin .shrU 64 u (.k 32#64))) (by
        rw [b2]
        show _ = keep 32 (keep 64 (keep 64 (u.eval ρ) >>> amount 64 32#64))
        rw [Ptx.keep_64, Ptx.keep_64]; rfl)
      exact ⟨congrArg (· + 1) h.pc, h2.regs, h2.eqs, h2.slots⟩
  · cases k

theorem advance_ok {ρ : Rho} {e : Ptx.Env} {stop : Nat → Bool} : ∀ {f : Nat} {s : Ptx.State} {y z : Sy},
    Holds ρ s y → Fixed ρ s → advance s.fn stop f y = some z →
    ∃ t, Solo e s t ∧ Holds ρ t z ∧ Same s t
  | 0, _, _, _, _, _, h => by cases h
  | f + 1, s, y, z, h, hx, k => by
    unfold advance at k
    split at k
    · cases k; exact ⟨s, .here s, h, .refl s⟩
    · split at k
      · rename_i l hl
        have hs : Ptx.step e s = .next (s.goto (y.pc + 1)) := by
          unfold Ptx.step Ptx.State.fetch Ptx.Func.fetch
          rw [h.pc, hl]
          show Ptx.Out.next (s.goto (s.pc + 1)) = _
          rw [h.pc]
        have h' : Holds ρ (s.goto (y.pc + 1)) { y with pc := y.pc + 1 } := ⟨rfl, h.regs, h.eqs, h.slots⟩
        obtain ⟨t, h1, h2, h3⟩ := advance_ok (s := s.goto (y.pc + 1)) h' hx k
        exact ⟨t, .next hs h1, h2, (Same.go s _).trans h3⟩
      · rename_i l hl
        split at k
        · rename_i pc hpc
          have hs : Ptx.step e s = .next (s.goto pc) := by
            rw [step_instr (by rw [h.pc]; exact hl) rfl]
            simp only [Ptx.run, hpc]
          have h' : Holds ρ (s.goto pc) { y with pc := pc } := ⟨rfl, h.regs, h.eqs, h.slots⟩
          obtain ⟨t, h1, h2, h3⟩ := advance_ok (s := s.goto pc) h' hx k
          exact ⟨t, .next hs h1, h2, (Same.go s _).trans h3⟩
        · cases k
      · rename_i g l hl
        have hl : s.fn.body[s.pc]? = some (.instr (some g) (.bra l)) := by rw [h.pc]; exact hl
        split at k
        · rename_i c hc
          have hp : s.pred g.p = some (c != 0#64) := by
            unfold Ptx.State.pred; rw [h.regs _ _ (find_mem hc)]; rfl
          split at k
          · rename_i ht
            split at k
            · rename_i hn
              split at k
              · rename_i pc hpc
                have hs := guard_step (e := e) rfl hl ht hp hpc
                rw [ite_eq_left hn] at hs
                have h' : Holds ρ (s.goto pc) { y with pc := pc } := ⟨rfl, h.regs, h.eqs, h.slots⟩
                obtain ⟨t, h1, h2, h3⟩ := advance_ok (s := s.goto pc) h' hx k
                exact ⟨t, .next hs h1, h2, (Same.go s _).trans h3⟩
              · cases k
            · rename_i hn
              have hs := guard_past (e := e) rfl hl ht hp (by simpa using hn)
              have h' : Holds ρ s.advance { y with pc := y.pc + 1 } := ⟨congrArg (· + 1) h.pc, h.regs, h.eqs, h.slots⟩
              obtain ⟨t, h1, h2, h3⟩ := advance_ok (s := s.advance) h' hx k
              exact ⟨t, .next hs h1, h2, (Same.go s _).trans h3⟩
          · cases k
        · cases k; exact ⟨s, .here s, h, .refl s⟩
      · rename_i i _ hi
        split at k
        · rename_i ht
          split at k
          · rename_i d x hd
            obtain ⟨v, h1, h2⟩ := Sy.pure_ok (e := e) h hx ht hd
            have hs : Ptx.step e s = .next (s.setReg d v).advance := by
              rw [step_instr (by rw [h.pc]; exact hi) ht, h1]
            obtain ⟨t, k1, k2, k3⟩ := advance_ok (s := (s.setReg d v).advance) (h.set h2) hx k
            exact ⟨t, .next hs k1, k2, (Same.set s d v _).trans k3⟩
          · split at k
            · rename_i d x d' x' hd
              obtain ⟨v, v', h1, h2⟩ := Sy.two_ok (e := e) h hx ht hd
              have hs : Ptx.step e s = .next ((s.setReg d v).setReg d' v').advance := by
                rw [step_instr (by rw [h.pc]; exact hi) ht, h1]
              obtain ⟨t, k1, k2, k3⟩ := advance_ok (s := ((s.setReg d v).setReg d' v').advance) h2 hx k
              exact ⟨t, .next hs k1, k2, ((Same.set s d v s.pc).trans (Same.set _ d' v' _)).trans k3⟩
            · cases k; exact ⟨s, .here s, h, .refl s⟩
        · cases k
      · cases k; exact ⟨s, .here s, h, .refl s⟩

end PtxLeaf
