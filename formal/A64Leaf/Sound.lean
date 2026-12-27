import A64Leaf.PrologueSound

set_option autoImplicit false

namespace A64Leaf

def nopWord : BitVec 32 := 0xd503_201f#32

theorem checkPrologue_frameless_nop_step {c : Code} {a : A64.State}
    (hL : CodeLoaded c a)
    (hal : a.pc.toNat % 4 = 0) (hin : c.inBounds a.pc 4 = true)
    (hdec : c.decodeAt a.pc = some (nopWord, .hint .nop)) :
    A64.step a = .next (A64.advance a) := by
  rw [code_step_eq_execInstr hL hal hin hdec]
  rfl

private theorem add_offset_eq_sub16 (base sp : BitVec 64) (locals k : Nat)
    (hfb : base.toNat + 16 + locals = sp.toNat) (hk : k < 16) :
    base + BitVec.ofNat 64 (locals + k) = sp - 16#64 + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have hsp := sp.isLt
  have hloc : locals + k < 2 ^ 64 := by omega
  have hkv : k < 2 ^ 64 := by omega
  have h16v : (16#64 : BitVec 64).toNat = 16 := by decide
  have hsub : (sp - 16#64).toNat = sp.toNat - 16 := by
    rw [BitVec.toNat_sub, h16v]; omega
  have hl : (base + BitVec.ofNat 64 (locals + k)).toNat = base.toNat + locals + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hm1 : (locals + k) % 2 ^ 64 = locals + k := Nat.mod_eq_of_lt hloc
    rw [hm1]; omega
  have hr : (sp - 16#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 16 + k := by
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat]
    have hm2 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt hkv
    rw [hm2]; omega
  rw [hl, hr]; omega

private theorem add_off_1 (x : BitVec 64) (b : Nat) (_hb : b < 16) :
    x + BitVec.ofNat 64 b + 1#64 = x + BitVec.ofNat 64 (b + 1) := by
  rw [BitVec.add_assoc]
  apply congrArg (fun t => x + t)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (b % 2 ^ 64 + 1 % 2 ^ 64) % 2 ^ 64 = (b + 1) % 2 ^ 64
  omega

private theorem add_8_k (x : BitVec 64) (k : Nat) (_hk : k < 8) :
    x + 8#64 + BitVec.ofNat 64 k = x + BitVec.ofNat 64 (8 + k) := by
  rw [BitVec.add_assoc]
  apply congrArg (fun t => x + t)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (8 % 2 ^ 64 + k % 2 ^ 64) % 2 ^ 64 = (8 + k) % 2 ^ 64
  omega

private theorem mov_fp_sp_exec_eq (s : A64.State) (w : BitVec 32) :
    A64.execInstr s w (.addSubImm .add .x 29#5 31#5 0#12 false) =
      .next (A64.advance (s.writeGprSp 29#5 .x s.sp)) := by
  unfold A64.execInstr
  have hrsp : s.readGprSp 31#5 .x = s.sp := rfl
  simp only [A64.AddSubOp.setsFlags, hrsp,
    show (0#12 : BitVec 12).setWidth 64 = 0#64 from rfl,
    Bool.false_eq_true, ↓reduceIte]
  have hadd0 : BitVec.ofNat 64 (s.sp.toNat + 0 + 0) = s.sp := by
    apply BitVec.eq_of_toNat_eq
    have := s.sp.isLt
    rw [BitVec.toNat_ofNat]; omega
  exact congrArg (fun v => A64.StepOut.next (A64.advance (s.writeGprSp 29#5 .x v))) hadd0

private theorem stp_state_fields (a : A64.State) (eff : BitVec 64) :
    let m0 := A64.applyWb a (some (31#5, eff))
    let m1 := A64.writeMem m0 .x eff (a.readGpr 29#5 .x)
    let s1 := A64.advance (A64.writeMem m1 .x (eff + 8#64) (a.readGpr 30#5 .x))
    s1.pc = a.pc + 4#64 ∧
    s1.sp = eff ∧
    s1.gprs = a.gprs ∧
    ∀ addr : BitVec 64,
      (∀ j : Nat, j < 8 → addr ≠ eff + BitVec.ofNat 64 j) →
      (∀ j : Nat, j < 8 → addr ≠ eff + 8#64 + BitVec.ofNat 64 j) →
      s1.mem addr = a.mem addr := by
  intro m0 m1 s1
  have hadv_pc : ∀ st : A64.State, (A64.advance st).pc = st.pc + 4#64 := fun _ => rfl
  have hadv_sp : ∀ st : A64.State, (A64.advance st).sp = st.sp := fun _ => rfl
  have hadv_gprs : ∀ st : A64.State, (A64.advance st).gprs = st.gprs := fun _ => rfl
  have hadv_mem : ∀ st : A64.State, (A64.advance st).mem = st.mem := fun _ => rfl
  have hm0_pc : m0.pc = a.pc := rfl
  have hm0_sp : m0.sp = eff := by
    change (a.writeGprSp 31#5 .x eff).sp = eff
    simp [A64.State.writeGprSp, A64.State.maskWidth]
  have hm0_gprs : m0.gprs = a.gprs := by
    change (a.writeGprSp 31#5 .x eff).gprs = a.gprs
    simp [A64.State.writeGprSp]
  have hm0_mem : m0.mem = a.mem := rfl
  refine ⟨?_, ?_, ?_, fun addr h1 h2 => ?_⟩
  · exact (hadv_pc _).trans (congrArg (· + 4#64) ((writeMem_preserves_pc m1 .x _ _).trans ((writeMem_preserves_pc m0 .x _ _).trans hm0_pc)))
  · exact (hadv_sp _).trans ((writeMem_preserves_sp m1 .x _ _).trans ((writeMem_preserves_sp m0 .x _ _).trans hm0_sp))
  · exact (hadv_gprs _).trans ((writeMem_preserves_gprs m1 .x _ _).trans ((writeMem_preserves_gprs m0 .x _ _).trans hm0_gprs))
  · have e1 := congrFun (writeMem_mem_eq m1 .x (eff + 8#64) (a.readGpr 30#5 .x)) addr
    have e2 := writeMem_mem_other m1.mem .x (eff + 8#64) (a.readGpr 30#5 .x) addr h2
    have e3 := congrFun (writeMem_mem_eq m0 .x eff (a.readGpr 29#5 .x)) addr
    have e4 := writeMem_mem_other m0.mem .x eff (a.readGpr 29#5 .x) addr h1
    exact (congrFun (hadv_mem _) addr).trans (e1.trans (e2.trans (e3.trans (e4.trans (congrFun hm0_mem addr)))))

private theorem checkMapped_of_mem_some (s : A64.State) (addr : BitVec 64) :
    ∀ (n : Nat),
      (∀ j : Nat, j < n → ∃ b : BitVec 8, s.mem (addr + BitVec.ofNat 64 j) = some b) →
      A64.checkMapped s addr n = true
  | 0, _ => rfl
  | n + 1, h => by
    unfold A64.checkMapped
    obtain ⟨b0, hb0⟩ := h 0 (Nat.zero_lt_succ n)
    have h0 : s.mem addr = some b0 := by simpa using hb0
    rw [h0, Option.isSome_some, Bool.true_and]
    apply checkMapped_of_mem_some s (addr + 1#64) n
    intro j hj
    obtain ⟨bj, hbj⟩ := h (j + 1) (Nat.succ_lt_succ hj)
    refine ⟨bj, ?_⟩
    have heq : (addr + 1#64) + BitVec.ofNat 64 j = addr + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [heq]; exact hbj

private theorem stp_preIdx_x_step_eq (a0 : A64.State) (w0 : BitVec 32)
    (halSp : a0.sp.toNat % 16 = 0)
    (hmap0 : A64.checkMapped a0 (a0.sp + (-16#64)) 8 = true)
    (hmap1 : A64.checkMapped a0 (a0.sp + (-16#64) + 8#64) 8 = true) :
    A64.execInstr a0 w0 (.stp .x 29#5 30#5 (.preIdx 31#5 (-2#7))) =
      .next (A64.advance (A64.writeMem
        (A64.writeMem (A64.applyWb a0 (some (31#5, a0.sp + (-16#64))))
          .x (a0.sp + (-16#64)) (a0.readGpr 29#5 .x))
        .x (a0.sp + (-16#64) + 8#64) (a0.readGpr 30#5 .x))) := by
  have hepa : A64.evalPairAddr a0 .x (.preIdx 31#5 (-2#7)) =
      .ok (a0.sp + (-16#64), some (31#5, a0.sp + (-16#64))) := by
    unfold A64.evalPairAddr A64.isAligned
    have hb : (a0.sp.toNat % 16 == 0) = true := by simp [halSp]
    have hrsp : a0.readGprSp 31#5 .x = a0.sp := rfl
    have hoff : ((-2#7 : BitVec 7).signExtend 64 <<< 3) = (-16#64 : BitVec 64) := by decide
    simp only [hrsp, hb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, hoff]
  have hwba29 : A64.wbHasAlias 29#5 (some (31#5, a0.sp + (-16#64))) = false := rfl
  have hwba30 : A64.wbHasAlias 30#5 (some (31#5, a0.sp + (-16#64))) = false := rfl
  unfold A64.execInstr
  rw [hepa]
  simp only [hwba29, hwba30, Bool.or_self, Bool.false_eq_true, ite_false, A64.MemWidth.bytes, hmap0, hmap1]

private theorem applyByteAt_isSome {mem : BitVec 64 → Option (BitVec 8)} {a addr : BitVec 64}
    {b : BitVec 8} (h : (mem a).isSome = true) :
    (applyByteAt mem addr b a).isSome = true := by
  unfold applyByteAt
  by_cases he : a = addr
  · rw [ite_eq_left he]; rfl
  · rw [ite_eq_right he]; exact h

private theorem writeMem_preserves_frameMapped {L : Layout} {a : A64.State}
    (hFM : FrameMapped L a) (mw : A64.MemWidth) (addr val : BitVec 64) :
    FrameMapped L (A64.writeMem a mw addr val) := by
  intro i hi
  obtain ⟨b, hb⟩ := hFM i hi
  have hs0 : (a.mem (L.frameSpan.base + BitVec.ofNat 64 i)).isSome = true := by rw [hb]; rfl
  have hres : ((A64.writeMem a mw addr val).mem (L.frameSpan.base + BitVec.ofNat 64 i)).isSome = true := by
    rw [writeMem_mem_eq]
    cases mw with
    | b => exact applyByteAt_isSome hs0
    | h => exact applyByteAt_isSome (applyByteAt_isSome hs0)
    | w => exact applyByteAt_isSome (applyByteAt_isSome (applyByteAt_isSome (applyByteAt_isSome hs0)))
    | x =>
      exact applyByteAt_isSome (applyByteAt_isSome (applyByteAt_isSome (applyByteAt_isSome
        (applyByteAt_isSome (applyByteAt_isSome (applyByteAt_isSome (applyByteAt_isSome hs0)))))))
  exact Option.isSome_iff_exists.mp hres

private theorem bv64_add_left_cancel {a b c : BitVec 64} (h : a + b = a + c) : b = c := by
  apply BitVec.eq_of_toNat_eq
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add] at ht
  omega

private theorem applyByteAt_other {mem : BitVec 64 → Option (BitVec 8)} {a addr : BitVec 64}
    {b : BitVec 8} (h : a ≠ addr) :
    applyByteAt mem addr b a = mem a := by
  unfold applyByteAt
  rw [ite_eq_right h]

private theorem applyByteAt_self (mem : BitVec 64 → Option (BitVec 8)) (addr : BitVec 64)
    (b : BitVec 8) :
    applyByteAt mem addr b addr = some b := by
  unfold applyByteAt
  rw [ite_eq_left rfl]

private theorem readU64_writeMem_x_eq (s : A64.State) (addr val : BitVec 64) :
    (A64.writeMem s .x addr val).readU64 addr = some val := by
  have hne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := by
    intro i j hi hj hij heq
    have hc : BitVec.ofNat 64 i = BitVec.ofNat 64 j := bv64_add_left_cancel heq
    have ht := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at ht
    omega
  have hb0 : (A64.writeMem s .x addr val).mem addr = some ((val.setWidth 32).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    have h0 : ∀ j : Nat, 1 ≤ j → j < 8 → addr ≠ addr + BitVec.ofNat 64 j := fun j h1 h2 he =>
      hne 0 j (by omega) h2 (by omega) (by simpa using he)
    rw [applyByteAt_other (h0 7 (by omega) (by omega)),
        applyByteAt_other (h0 6 (by omega) (by omega)),
        applyByteAt_other (h0 5 (by omega) (by omega)),
        applyByteAt_other (h0 4 (by omega) (by omega)),
        applyByteAt_other (h0 3 (by omega) (by omega)),
        applyByteAt_other (h0 2 (by omega) (by omega)),
        applyByteAt_other (h0 1 (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb1 : (A64.writeMem s .x addr val).mem (addr + 1#64) = some (((val.setWidth 32) >>> 8).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (hne 1 _ (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb2 : (A64.writeMem s .x addr val).mem (addr + 2#64) = some (((val.setWidth 32) >>> 16).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (hne 2 _ (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb3 : (A64.writeMem s .x addr val).mem (addr + 3#64) = some (((val.setWidth 32) >>> 24).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (hne 3 _ (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb4 : (A64.writeMem s .x addr val).mem (addr + 4#64) = some (((val >>> 32).setWidth 32).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (hne 4 _ (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb5 : (A64.writeMem s .x addr val).mem (addr + 4#64 + 1#64) = some ((((val >>> 32).setWidth 32) >>> 8).setWidth 8) := by
    rw [writeMem_mem_eq, BitVec.add_assoc, show (4#64 + 1#64 : BitVec 64) = 5#64 from rfl]
    unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (hne 5 _ (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb6 : (A64.writeMem s .x addr val).mem (addr + 4#64 + 2#64) = some ((((val >>> 32).setWidth 32) >>> 16).setWidth 8) := by
    rw [writeMem_mem_eq, BitVec.add_assoc, show (4#64 + 2#64 : BitVec 64) = 6#64 from rfl]
    unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (hne 6 _ (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb7 : (A64.writeMem s .x addr val).mem (addr + 4#64 + 3#64) = some ((((val >>> 32).setWidth 32) >>> 24).setWidth 8) := by
    rw [writeMem_mem_eq, BitVec.add_assoc, show (4#64 + 3#64 : BitVec 64) = 7#64 from rfl]
    unfold applyMemWrite; dsimp only
    exact applyByteAt_self _ _ _
  unfold A64.State.readU64 A64.State.readU32
  simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, Bind.bind, Option.bind, Pure.pure]
  change some _ = some val
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have hi_cases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hi_cases with h | h | h | h | h | h | h | h
  · simp [show i < 8 by omega, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · simp [show ¬(i < 8) by omega, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
      show i - 8 < 8 by omega, show i - 8 < 32 by omega, show 8 + (i - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show i < 24 by omega, show i < 32 by omega,
      show i - 16 < 8 by omega, show i - 16 < 32 by omega, show 16 + (i - 16) = i by omega,
      show ¬(i - 8 < 8) by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega, show i < 32 by omega,
      show i - 24 < 8 by omega, show i - 24 < 32 by omega, show 24 + (i - 24) = i by omega,
      show ¬(i - 16 < 8) by omega, show ¬(i - 8 < 8) by omega]
  · simp [show ¬(i < 32) by omega, show i - 32 < 8 by omega, show i - 32 < 16 by omega,
      show i - 32 < 24 by omega, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
      show 32 + (i - 32) = i by omega]
  · simp [show ¬(i < 32) by omega, show ¬(i - 32 < 8) by omega, show i - 32 < 16 by omega,
      show i - 32 < 24 by omega, show i - 32 < 32 by omega, show i - 32 - 8 < 8 by omega,
      show i - 32 - 8 < 32 by omega, show 8 + (i - 32 - 8) = i - 32 by omega, show i - 32 < 64 by omega,
      show 32 + (i - 32) = i by omega]
  · simp [show ¬(i < 32) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 32 < 16) by omega,
      show i - 32 < 24 by omega, show i - 32 < 32 by omega, show i - 32 - 16 < 8 by omega,
      show i - 32 - 16 < 32 by omega, show ¬(i - 32 - 8 < 8) by omega,
      show 16 + (i - 32 - 16) = i - 32 by omega, show i - 32 < 64 by omega,
      show 32 + (i - 32) = i by omega]
  · simp [show ¬(i < 32) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 32 < 16) by omega,
      show ¬(i - 32 < 24) by omega, show i - 32 < 32 by omega, show i - 32 - 24 < 8 by omega,
      show i - 32 - 24 < 32 by omega, show ¬(i - 32 - 16 < 8) by omega, show ¬(i - 32 - 8 < 8) by omega,
      show 24 + (i - 32 - 24) = i - 32 by omega, show i - 32 < 64 by omega,
      show 32 + (i - 32) = i by omega]

private theorem readU64_eq_of_mem_eq (s1 s2 : A64.State) (addr : BitVec 64)
    (h : ∀ j : Nat, j < 8 → s1.mem (addr + BitVec.ofNat 64 j) = s2.mem (addr + BitVec.ofNat 64 j)) :
    s1.readU64 addr = s2.readU64 addr := by
  have h0 : s1.mem addr = s2.mem addr := by simpa using h 0 (by omega)
  have h1 : s1.mem (addr + 1#64) = s2.mem (addr + 1#64) := h 1 (by omega)
  have h2 : s1.mem (addr + 2#64) = s2.mem (addr + 2#64) := h 2 (by omega)
  have h3 : s1.mem (addr + 3#64) = s2.mem (addr + 3#64) := h 3 (by omega)
  have h4 : s1.mem (addr + 4#64) = s2.mem (addr + 4#64) := h 4 (by omega)
  have h5 : s1.mem (addr + 4#64 + 1#64) = s2.mem (addr + 4#64 + 1#64) := by
    rw [BitVec.add_assoc, show (4#64 + 1#64 : BitVec 64) = 5#64 from rfl]; exact h 5 (by omega)
  have h6 : s1.mem (addr + 4#64 + 2#64) = s2.mem (addr + 4#64 + 2#64) := by
    rw [BitVec.add_assoc, show (4#64 + 2#64 : BitVec 64) = 6#64 from rfl]; exact h 6 (by omega)
  have h7 : s1.mem (addr + 4#64 + 3#64) = s2.mem (addr + 4#64 + 3#64) := by
    rw [BitVec.add_assoc, show (4#64 + 3#64 : BitVec 64) = 7#64 from rfl]; exact h 7 (by omega)
  unfold A64.State.readU64 A64.State.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem checkPrologue_leafFrame_stp_mov {c : Code} {L : Layout} {locals : Nat} {a0 : A64.State}
    (hfm : L.frameMode = .leafFrame locals)
    (hLOk : L.Ok c)
    (hpc : a0.pc = c.base)
    (hsp : a0.sp = L.entrySp)
    (hL : CodeLoaded c a0)
    (hFM : FrameMapped L a0)
    (w0 w1 : BitVec 32)
    (hd0 : c.decodeAt c.base = some (w0, .stp .x 29#5 30#5 (.preIdx 31#5 (-2#7))))
    (hd1 : c.decodeAt (c.base + 4#64) = some (w1, .addSubImm .add .x 29#5 31#5 0#12 false))
    (hin0 : c.inBounds c.base 4 = true)
    (hin1 : c.inBounds (c.base + 4#64) 4 = true) :
    ∃ a1 : A64.State,
      A64StepsUntil (fun _ => False) 2 a0 a1 ∧
      CodeLoaded c a1 ∧
      FrameMapped L a1 ∧
      a1.pc = c.base + 8#64 ∧
      a1.sp = L.entrySp - 16#64 ∧
      readReg a1 A64.Reg.fp = L.entrySp - 16#64 ∧
      a1.readU64 L.savedFpAddr = some (readReg a0 A64.Reg.fp) ∧
      a1.readU64 L.savedLrAddr = some (readReg a0 A64.Reg.lr) ∧
      (∀ m0, m0.Ok → DisjointMem L m0 → MemAgree m0 a0 → MemAgree m0 a1) ∧
      (∀ i : Fin 31, i.val ≠ 29 → a1.gprs i = a0.gprs i) := by
  have hal0 : a0.pc.toNat % 4 = 0 := by
    rw [hpc]; have := hLOk.2.1; rw [hLOk.1] at this; exact this
  have hLsize : L.frameSpan.size = 16 + locals ∧
      L.frameSpan.base.toNat + 16 + locals = L.entrySp.toNat ∧
      16 + locals ≤ L.entrySp.toNat := by
    have hm := hLOk.2.2.2.2.2.2.2.2.2.2
    rw [hfm] at hm
    exact ⟨hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
  have hsavedFp : L.savedFpAddr = L.entrySp - 16#64 := by
    have h0 := add_offset_eq_sub16 L.frameSpan.base L.entrySp locals 0 hLsize.2.1 (by omega)
    unfold Layout.savedFpAddr
    rw [hfm]
    simpa [FrameMode.locals] using h0
  have hsavedLr : L.savedLrAddr = L.entrySp - 16#64 + 8#64 := by
    unfold Layout.savedLrAddr; rw [hsavedFp]
  have heff : a0.sp + (-16#64 : BitVec 64) = L.entrySp - 16#64 := by
    rw [hsp]; apply BitVec.eq_of_toNat_eq
    have h16 := hLsize.2.2
    have hm16 : (-16#64 : BitVec 64).toNat = 2 ^ 64 - 16 := rfl
    have hp16 : (16#64 : BitVec 64).toNat = 16 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_sub, hm16, hp16]; omega
  have halSp : a0.sp.toNat % 16 = 0 := by
    rw [hsp]; exact hLOk.2.2.2.2.2.2.2.2.1
  have hmap0 : A64.checkMapped a0 (a0.sp + (-16#64)) 8 = true := by
    apply checkMapped_of_mem_some
    intro j hj
    rw [heff, ← add_offset_eq_sub16 L.frameSpan.base L.entrySp locals j hLsize.2.1 (by omega)]
    exact hFM (locals + j) (by omega)
  have hmap1 : A64.checkMapped a0 (a0.sp + (-16#64) + 8#64) 8 = true := by
    apply checkMapped_of_mem_some
    intro j hj
    rw [add_8_k (a0.sp + (-16#64)) j hj, heff,
      ← add_offset_eq_sub16 L.frameSpan.base L.entrySp locals (8 + j) hLsize.2.1 (by omega)]
    exact hFM (locals + (8 + j)) (by omega)
  have hstp := stp_preIdx_x_step_eq a0 w0 halSp hmap0 hmap1
  obtain ⟨hfp_pc, hfp_sp, hfp_gprs, hfp_mem⟩ := stp_state_fields a0 (a0.sp + (-16#64))
  generalize hs1_eq : A64.advance (A64.writeMem (A64.writeMem (A64.applyWb a0 (some (31#5, a0.sp + (-16#64))))
    .x (a0.sp + (-16#64)) (a0.readGpr 29#5 .x))
    .x (a0.sp + (-16#64) + 8#64) (a0.readGpr 30#5 .x)) = s1 at hfp_pc hfp_sp hfp_gprs hfp_mem hstp
  have hs1_step : A64.step a0 = .next s1 := by
    rw [code_step_eq_execInstr hL hal0 (by rw [hpc]; exact hin0) (by rw [hpc]; exact hd0)]
    exact hstp
  have hs1_pc : s1.pc = c.base + 4#64 := by rw [hfp_pc, hpc]
  have hs1_sp : s1.sp = L.entrySp - 16#64 := hfp_sp.trans heff
  have hfm_s1 : FrameMapped L s1 := by
    have h0 : FrameMapped L (A64.applyWb a0 (some (31#5, a0.sp + (-16#64)))) :=
      fun i hi => by simpa [A64.applyWb, A64.State.writeGprSp] using hFM i hi
    have h1 := writeMem_preserves_frameMapped h0 .x (a0.sp + (-16#64)) (a0.readGpr 29#5 .x)
    have h2 := writeMem_preserves_frameMapped h1 .x (a0.sp + (-16#64) + 8#64) (a0.readGpr 30#5 .x)
    intro i hi
    have hmeq : s1.mem = (A64.writeMem (A64.writeMem (A64.applyWb a0 (some (31#5, a0.sp + (-16#64))))
        .x (a0.sp + (-16#64)) (a0.readGpr 29#5 .x))
        .x (a0.sp + (-16#64) + 8#64) (a0.readGpr 30#5 .x)).mem := by
      rw [← hs1_eq]; rfl
    rw [hmeq]
    exact h2 i hi
  have hcode_s1 : CodeLoaded c s1 := by
    intro i hi
    have hdisj := hLOk.2.2.2.2.2.1
    rw [hLOk.1] at hdisj
    unfold Span.disjoint at hdisj
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdisj
    have hfits := hLOk.2.2.1; rw [hLOk.1] at hfits
    unfold Span.fits64 at hfits; simp only [decide_eq_true_eq] at hfits
    have hno : ∀ k < 16, c.base + BitVec.ofNat 64 i ≠ a0.sp + (-16#64) + BitVec.ofNat 64 k := by
      intro k hk heq
      rw [heff] at heq
      have htn := congrArg BitVec.toNat heq
      have h16 := hLsize.2.2
      have hfb := hLsize.2.1
      have hfs := hLsize.1
      have hl : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hr : (L.entrySp - 16#64 + BitVec.ofNat 64 k).toNat = L.entrySp.toNat - 16 + k := by
        have hsub : (L.entrySp - 16#64).toNat = L.entrySp.toNat - 16 := by
          rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]
          have := L.entrySp.isLt; omega
        have hklt : (BitVec.ofNat 64 k).toNat = k := by
          rw [BitVec.toNat_ofNat]; omega
        rw [BitVec.toNat_add, hsub, hklt]; omega
      rw [hl, hr] at htn
      rcases hdisj with ((h0 | h0) | hle) | hle <;> omega
    have hmem_eq := hfp_mem (c.base + BitVec.ofNat 64 i)
      (fun j hj => hno j (by omega))
      (fun j hj => by rw [add_8_k (a0.sp + (-16#64)) j (by omega)]; exact hno (8 + j) (by omega))
    rw [hmem_eq]; exact hL i hi
  have hal1 : s1.pc.toNat % 4 = 0 := by
    rw [hs1_pc]
    have hcb : c.base.toNat % 4 = 0 := by have := hLOk.2.1; rw [hLOk.1] at this; exact this
    have hadd : (c.base + 4#64).toNat = (c.base.toNat + 4) % 2 ^ 64 := by
      rw [BitVec.toNat_add]; rfl
    rw [hadd]; omega
  have hs2_step : A64.step s1 = .next (A64.advance (s1.writeGprSp 29#5 .x s1.sp)) := by
    rw [code_step_eq_execInstr hcode_s1 hal1 (by rw [hs1_pc]; exact hin1) (by rw [hs1_pc]; exact hd1)]
    exact mov_fp_sp_exec_eq s1 w1
  let a2 := A64.advance (s1.writeGprSp 29#5 .x s1.sp)
  have ha2_mem : a2.mem = s1.mem := rfl
  have hreadFp : a2.readU64 L.savedFpAddr = some (readReg a0 A64.Reg.fp) := by
    have hmeq : a2.readU64 L.savedFpAddr =
        (A64.writeMem (A64.applyWb a0 (some (31#5, a0.sp + (-16#64))))
          .x (a0.sp + (-16#64)) (a0.readGpr 29#5 .x)).readU64 (a0.sp + (-16#64)) := by
      rw [hsavedFp, ← heff]
      apply readU64_eq_of_mem_eq
      intro j hj
      rw [ha2_mem, ← hs1_eq]
      change (A64.writeMem (A64.writeMem (A64.applyWb a0 (some (31#5, a0.sp + (-16#64))))
        .x (a0.sp + (-16#64)) (a0.readGpr 29#5 .x))
        .x (a0.sp + (-16#64) + 8#64) (a0.readGpr 30#5 .x)).mem (a0.sp + (-16#64) + BitVec.ofNat 64 j) = _
      rw [writeMem_mem_eq]
      apply writeMem_mem_other
      intro k hk heq'
      have hk8 : k < 8 := hk
      rw [add_8_k (a0.sp + (-16#64)) k hk8] at heq'
      have hc := bv64_add_left_cancel heq'
      have ht := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 + k < 2 ^ 64 by omega)] at ht
      omega
    rw [hmeq, readU64_writeMem_x_eq]
    rfl
  have hreadLr : a2.readU64 L.savedLrAddr = some (readReg a0 A64.Reg.lr) := by
    have hmeq : a2.readU64 L.savedLrAddr =
        (A64.writeMem (A64.writeMem (A64.applyWb a0 (some (31#5, a0.sp + (-16#64))))
          .x (a0.sp + (-16#64)) (a0.readGpr 29#5 .x))
          .x (a0.sp + (-16#64) + 8#64) (a0.readGpr 30#5 .x)).readU64 (a0.sp + (-16#64) + 8#64) := by
      rw [hsavedLr, ← heff]
      apply readU64_eq_of_mem_eq
      intro j hj
      rw [ha2_mem, ← hs1_eq]
      rfl
    rw [hmeq, readU64_writeMem_x_eq]
    rfl
  have hmemAgree : ∀ m0, m0.Ok → DisjointMem L m0 → MemAgree m0 a0 → MemAgree m0 a2 := by
    intro m0 hMOk hDisj hAg r hr i hi
    have hrf := (hDisj r hr).1
    unfold Span.disjoint regionSpan at hrf
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hrf
    have hno : ∀ k < 16, r.base + BitVec.ofNat 64 i ≠ a0.sp + (-16#64) + BitVec.ofNat 64 k := by
      intro k hk heq'
      rw [heff] at heq'
      have htn := congrArg BitVec.toNat heq'
      have h16 := hLsize.2.2
      have hfb := hLsize.2.1
      have hfs := hLsize.1
      have h1 : (r.base + BitVec.ofNat 64 i).toNat = r.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := hMOk.fits r hr; omega
      have h2 : (L.entrySp - 16#64 + BitVec.ofNat 64 k).toNat = L.entrySp.toNat - 16 + k := by
        have hsub : (L.entrySp - 16#64).toNat = L.entrySp.toNat - 16 := by
          rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]
          have := L.entrySp.isLt; omega
        have hklt : (BitVec.ofNat 64 k).toNat = k := by
          rw [BitVec.toNat_ofNat]; omega
        rw [BitVec.toNat_add, hsub, hklt]; omega
      rw [h1, h2] at htn
      rcases hrf with ((h0 | h0) | hle) | hle <;> omega
    have hmeq : a2.mem (r.base + BitVec.ofNat 64 i) = a0.mem (r.base + BitVec.ofNat 64 i) := by
      rw [ha2_mem]
      exact hfp_mem (r.base + BitVec.ofNat 64 i)
        (fun j hj => hno j (by omega))
        (fun j hj => by rw [add_8_k (a0.sp + (-16#64)) j (by omega)]; exact hno (8 + j) (by omega))
    dsimp only
    rw [hmeq]
    exact hAg r hr i hi
  refine ⟨a2,
    .succ (fun h => h) hs1_step (.succ (fun h => h) hs2_step .zero),
    hcode_s1, hfm_s1, ?_, ?_, ?_, hreadFp, hreadLr, hmemAgree, ?_⟩
  · simp [a2, A64.advance, A64.State.setPc, A64.State.writeGprSp, hs1_pc]
    rw [BitVec.add_assoc]; rfl
  · simp [a2, A64.advance, A64.State.setPc, A64.State.writeGprSp, hs1_sp]
  · simp [a2, readReg, A64.State.readGpr, A64.advance, A64.State.setPc, A64.State.writeGprSp, A64.State.maskWidth, hs1_sp]
    rfl
  · intro i hi
    simp [a2, A64.advance, A64.State.setPc, A64.State.writeGprSp, hi, hfp_gprs]

theorem witness_leafFrame_stp_mov_exec :
    let a0 : A64.State := {
      gprs := fun _ => 0#64
      sp := 0x4000#64
      pc := 0x1000#64
      nzcv := A64.Nzcv.zero
      mem := fun _ => some 0#8
      sysregs := fun _ => 0#64 }
    (match A64.execInstr a0 0xa9bf_7bfd#32 (.stp .x 29#5 30#5 (.preIdx 31#5 (-2#7))) with
     | .next s1 =>
       match A64.execInstr s1 0x9100_03fd#32 (.addSubImm .add .x 29#5 31#5 0#12 false) with
       | .next s2 => decide (s2.sp = 0x3ff0#64 ∧ readReg s2 A64.Reg.fp = 0x3ff0#64)
       | _ => false
     | _ => false) = true := by
  decide

private def mkTestTypes : Ir.Types where
  keys := #[.int true .w64, .int false .w32, .ptr true 1]
  shapes := #[none, none, none]
  lays := #[⟨8, 8, []⟩, ⟨4, 4, []⟩, ⟨8, 8, []⟩]

private def mkAddI64Module : Ir.Module where
  tab := {
    target := "aarch64-none"
    release := true
    types := mkTestTypes
    decls := []
    strs := #[]
    sites := #[]
    statics := #[]
    main := none
    init := none
    cell := none
  }
  level := .opt
  fns := #[some {
    head := {
      name := { id := [0], unchecked := false }
      path := "add_i64"
      gargs := []
      params := [0, 0]
      ret := some 0
      needs := []
      symbol := none
      library := none
      variadic := false
      known := false
      altstack := false
      unbuilt := false
      site := none
      hasBody := true
    }
    claims := []
    body := some #[{
      params := [(0, 0), (1, 0)]
      insts := #[{
        res := some 2
        op := .total .addWrap
        ty := some 0
        tys := [some 0, some 0]
        args := [.val 0, .val 1]
        site := none
      }]
      term := .ret (some (.val 2))
    }]
  }]

private def encodeBytes (words : List (BitVec 32)) : ByteArray :=
  ByteArray.mk (words.flatMap (fun w =>
    [UInt8.ofNat (w.toNat % 256),
     UInt8.ofNat ((w.toNat / 256) % 256),
     UInt8.ofNat ((w.toNat / 65536) % 256),
     UInt8.ofNat ((w.toNat / 16777216) % 256)])).toArray

def addI64Code : Code where
  base := 0x1000#64
  bytes := encodeBytes [0x8b01_0000#32, 0xd65f_03c0#32]

def addI64Layout : Layout where
  codeSpan := ⟨0x1000#64, 8⟩
  frameSpan := ⟨0x2000#64, 0⟩
  guardSpan := ⟨0x3000#64, 4096⟩
  entrySp := 0x4000#64
  frameMode := .frameless

def addI64InitState : A64.State where
  gprs := fun i => if i.val = 0 then 3#64 else if i.val = 1 then 4#64 else if i.val = 30 then 0x5000#64 else 0#64
  sp := 0x4000#64
  pc := 0x1000#64
  nzcv := A64.Nzcv.zero
  mem := fun a => addI64Code.readU8 a
  sysregs := fun _ => 0#64

private theorem empty_mem_ok : Ir.Mem.empty.Ok :=
  ⟨List.Pairwise.nil, (fun _ h => nomatch h),
   (fun _ _ h => by simp [Ir.Mem.empty, Ir.Mem.byte] at h)⟩

theorem witness_add_i64_entry :
    EntryRel mkAddI64Module 0 addI64Layout addI64Code [.int 3, .int 4] Ir.Mem.empty addI64InitState := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_, by decide, empty_mem_ok, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  · intro t ht
    simp only [Option.some.injEq] at ht
    subst ht; rfl
  · exact ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
  · intro _ h; nomatch h
  · intro _ _; rfl
  · intro _ h; nomatch h
  · intro _ hi; simp [addI64Layout] at hi
  · intro _ h; nomatch h
  · intro k t v ht hv
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hv
      subst ht; subst hv
      exact ⟨by decide, rfl⟩
    | succ k =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ht hv
        subst ht; subst hv
        exact ⟨by decide, rfl⟩
      | succ k => simp at ht

theorem witness_add_i64_exec :
    ∃ a' : A64.State,
      A64StepsUntil (fun s => s.pc = 0x5000#64) 2 addI64InitState a' ∧
      ExitRel mkAddI64Module 0 addI64Layout addI64Code addI64InitState (some (.int 7)) Ir.Mem.empty a' := by
  have hd0 : addI64Code.decodeAt 0x1000#64 = some (0x8b01_0000#32, .addSubReg .add .x 0#5 0#5 1#5 .lsl 0#6) := by decide
  have hd1 : addI64Code.decodeAt 0x1004#64 = some (0xd65f_03c0#32, .ret 30#5) := by decide
  have hcl0 : CodeLoaded addI64Code addI64InitState := fun _ _ => rfl
  have hstep0 : A64.step addI64InitState = .next (A64.advance (addI64InitState.writeGpr 0#5 .x 7#64)) := by
    rw [code_step_eq_execInstr hcl0 (by decide) (by decide) hd0]
    rfl
  let s1 := A64.advance (addI64InitState.writeGpr 0#5 .x 7#64)
  have hcl1 : CodeLoaded addI64Code s1 := fun _ _ => rfl
  have hstep1 : A64.step s1 = .next (s1.setPc 0x5000#64) := by
    rw [code_step_eq_execInstr hcl1 (by decide) (by decide) hd1]
    rfl
  refine ⟨s1.setPc 0x5000#64, .succ (by decide) hstep0 (.succ (by decide) hstep1 .zero), ?_⟩
  refine ⟨_, rfl, rfl, rfl, ?_, empty_mem_ok, (fun _ h => nomatch h), (fun _ _ => rfl),
    (fun _ h => nomatch h), (fun _ hi => by simp [addI64Layout] at hi), (fun _ h => nomatch h), ⟨by decide, rfl⟩⟩
  intro r hr
  simp only [calleeSavedRegs, calleeSavedNoLr, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨n, hn, rfl⟩ | rfl
  · rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl

theorem witness_add_i64_checks :
    (checkLeaf {} mkAddI64Module addI64Code (FnHint.empty 0) TrapEnv.bytesOnly 0).isOk = true := by
  decide +kernel

theorem witness_corrupted_hint_refused :
    let badHint : FnHint := { FnHint.empty 0 with entryOff := 0x9999 }
    (checkLeaf {} mkAddI64Module addI64Code badHint TrapEnv.bytesOnly 0).isOk = false := by
  decide +kernel

def witnessHighSpLayout : Layout :=
  { codeSpan := ⟨0x1000#64, 8⟩
    frameSpan := ⟨0x2000#64, 0⟩
    guardSpan := ⟨0x3000#64, 4096⟩
    entrySp := 0xFFFF_0000_0000_0000#64
    frameMode := .frameless }

def witnessHighSpState : A64.State :=
  { addI64InitState with sp := 0xFFFF_0000_0000_0000#64 }

theorem witness_high_half_sp_cutrel :
    CutRel mkTestTypes witnessHighSpLayout addI64Code 0
      { blk := 0, pc := 0x1000#64, spDelta := 0, bindings := [] }
      witnessHighSpState
      ⟨[⟨0, 0, 0, ∅, [], .none⟩], Ir.Mem.empty⟩
      witnessHighSpState := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, ?_, empty_mem_ok,
    (fun _ h => nomatch h), (fun _ _ => rfl), (fun _ h => nomatch h),
    (fun _ hi => by simp [witnessHighSpLayout] at hi), (fun _ h => nomatch h),
    (fun _ _ => rfl), (fun _ hb => nomatch hb)⟩
  unfold Layout.Ok witnessHighSpLayout addI64Code Code.size Span.fits64 Span.disjoint
  decide

def heapTestMem : Ir.Mem where
  bytes := (((∅ : Ir.Bytes).insert 0x8000 10).insert 0x8001 0).insert 0x8002 0 |>.insert 0x8003 0
  live := [⟨0x8000#64, 4, .heap⟩]
  thread := 0

def heapTestState : A64.State where
  gprs := fun i => if i.val = 0 then 0x8000#64 else if i.val = 1 then 5#64 else if i.val = 30 then 0x5000#64 else 0#64
  sp := 0x4000#64
  pc := 0x1000#64
  nzcv := A64.Nzcv.zero
  mem := fun a =>
    if a = 0x8000#64 then some 10#8
    else if a = 0x8001#64 then some 0#8
    else if a = 0x8002#64 then some 0#8
    else if a = 0x8003#64 then some 0#8
    else addI64Code.readU8 a
  sysregs := fun _ => 0#64

theorem witness_nonempty_mem_agree :
    heapTestMem.Ok ∧ DisjointMem addI64Layout heapTestMem ∧ MemAgree heapTestMem heapTestState := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil, ?_, ?_⟩
    · intro r hr; simp [heapTestMem] at hr; subst hr; decide
    · intro a b h
      refine ⟨⟨0x8000#64, 4, .heap⟩, by simp [heapTestMem], ?_⟩
      simp only [heapTestMem, Ir.Mem.byte] at h
      have hcases : a = 0x8000#64 ∨ a = 0x8001#64 ∨ a = 0x8002#64 ∨ a = 0x8003#64 := by
        apply Classical.byContradiction
        intro hnone
        have hn : a.toNat ≠ 0x8000 ∧ a.toNat ≠ 0x8001 ∧ a.toNat ≠ 0x8002 ∧ a.toNat ≠ 0x8003 :=
          ⟨fun e => hnone (.inl (BitVec.eq_of_toNat_eq e)),
           fun e => hnone (.inr (.inl (BitVec.eq_of_toNat_eq e))),
           fun e => hnone (.inr (.inr (.inl (BitVec.eq_of_toNat_eq e)))),
           fun e => hnone (.inr (.inr (.inr (BitVec.eq_of_toNat_eq e))))⟩
        change Ir.Bytes.get? ((((∅ : Ir.Bytes).insert 0x8000 10).insert 0x8001 0).insert 0x8002 0 |>.insert 0x8003 0) a.toNat = some b at h
        simp only [Ir.Bytes.get?_insert, hn.1.symm, hn.2.1.symm, hn.2.2.1.symm, hn.2.2.2.symm, ite_false] at h
        have hempty : (∅ : Ir.Bytes).get? a.toNat = none := by
          change ((∅ : Std.TreeMap Nat (Option UInt8))[a.toNat]?).getD (if (([] : List Ir.Span).any (·.has a.toNat)) then some 0 else none) = none
          simp
        rw [hempty] at h; cases h
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
  · intro r hr; simp [heapTestMem] at hr; subst hr
    exact ⟨by decide, by decide, fun _ => by decide⟩
  · intro r hr i hi
    simp [heapTestMem] at hr; subst hr
    change i < 4 at hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · refine ⟨⟨10#8, by decide⟩, fun b hb => ?_⟩
      have h0 : heapTestMem.byte 0x8000#64 = some 10 := by decide
      have : b = 10 := Option.some.inj (hb.symm.trans h0)
      subst this; rfl
    · refine ⟨⟨0#8, by decide⟩, fun b hb => ?_⟩
      have h0 : heapTestMem.byte 0x8001#64 = some 0 := by decide
      have : b = 0 := Option.some.inj (hb.symm.trans h0)
      subst this; rfl
    · refine ⟨⟨0#8, by decide⟩, fun b hb => ?_⟩
      have h0 : heapTestMem.byte 0x8002#64 = some 0 := by decide
      have : b = 0 := Option.some.inj (hb.symm.trans h0)
      subst this; rfl
    · refine ⟨⟨0#8, by decide⟩, fun b hb => ?_⟩
      have h0 : heapTestMem.byte 0x8003#64 = some 0 := by decide
      have : b = 0 := Option.some.inj (hb.symm.trans h0)
      subst this; rfl

def brkStubCode : Code where
  base := 0x1000#64
  bytes := encodeBytes [0xd420_2020#32]

def brkStubTenv : TrapEnv where
  handlerPc := none
  siteAt := fun pc => if pc == 0x1000#64 then some (.overflow, some 0) else none

def brkStubState : A64.State where
  gprs := fun _ => 0#64
  sp := 0x4000#64
  pc := 0x1000#64
  nzcv := A64.Nzcv.zero
  mem := fun a => brkStubCode.readU8 a
  sysregs := fun _ => 0#64

theorem witness_brk_trap_stub_sound :
    decodeTrapStub brkStubCode brkStubTenv 0x1000#64 = some (.brkSite 0x101#16 .overflow (some 0)) ∧
    runTrapStub brkStubCode brkStubTenv 0x1000#64 brkStubState = some (.brk 0x101#16 brkStubState) ∧
    TrapRel brkStubTenv addI64Layout brkStubCode brkStubState .overflow (some 0) Ir.Mem.empty (.brk 0x101#16 brkStubState) := by
  have hd : decodeTrapStub brkStubCode brkStubTenv 0x1000#64 = some (.brkSite 0x101#16 .overflow (some 0)) := rfl
  have hcl : CodeLoaded brkStubCode brkStubState := fun _ _ => rfl
  have ⟨hr, _, himm, hsa⟩ := runTrapStub_brk_sound hcl rfl hd
  refine ⟨hd, hr, empty_mem_ok, (fun _ h => nomatch h), himm, hsa, hcl,
    (fun _ h => nomatch h), (fun _ hi => by simp [addI64Layout] at hi), (fun _ h => nomatch h)⟩

def udfStubCode : Code where
  base := 0x1000#64
  bytes := encodeBytes [0x0000_0000#32]

def udfStubState : A64.State where
  gprs := fun _ => 0#64
  sp := 0x4000#64
  pc := 0x1000#64
  nzcv := A64.Nzcv.zero
  mem := fun a => udfStubCode.readU8 a
  sysregs := fun _ => 0#64

theorem witness_udf_trap_stub_sound :
    decodeTrapStub udfStubCode brkStubTenv 0x1000#64 = some (.udfSite 0#16 .overflow (some 0)) ∧
    runTrapStub udfStubCode brkStubTenv 0x1000#64 udfStubState = some (.udf 0#16 udfStubState) ∧
    TrapRel brkStubTenv addI64Layout udfStubCode udfStubState .overflow (some 0) Ir.Mem.empty (.udf 0#16 udfStubState) := by
  have hd : decodeTrapStub udfStubCode brkStubTenv 0x1000#64 = some (.udfSite 0#16 .overflow (some 0)) := rfl
  have hcl : CodeLoaded udfStubCode udfStubState := fun _ _ => rfl
  have ⟨hr, _, himm, hsa⟩ := runTrapStub_udf_sound hcl rfl hd
  refine ⟨hd, hr, empty_mem_ok, (fun _ h => nomatch h), himm, hsa, hcl,
    (fun _ h => nomatch h), (fun _ hi => by simp [addI64Layout] at hi), (fun _ h => nomatch h)⟩

def witnessStubMovzCode : Code where
  base := 0x1000#64
  bytes := encodeBytes [0x5280_0020#32, 0x5280_0081#32, 0x9400_03fe#32]

def witnessStubMovnCode : Code where
  base := 0x1000#64
  bytes := encodeBytes [0x5280_0000#32, 0x1280_0001#32, 0x9400_03fe#32]

def witnessStubOrrCode : Code where
  base := 0x1000#64
  bytes := encodeBytes [0x5280_0020#32, 0x3200_03e1#32, 0x9400_03fe#32]

def witnessCallTenv : TrapEnv where
  handlerPc := some 0x2000#64
  siteAt := fun _ => none

theorem witness_stub_movz_ok :
    decodeTrapStub witnessStubMovzCode witnessCallTenv 0x1000#64 =
      some (.callHandler 0x2000#64 .overflow 4) := by
  decide

theorem witness_stub_movn_ok :
    decodeTrapStub witnessStubMovnCode witnessCallTenv 0x1000#64 =
      some (.callHandler 0x2000#64 .bounds 0xFFFF_FFFF) := by
  decide

theorem witness_stub_orr_ok :
    decodeTrapStub witnessStubOrrCode witnessCallTenv 0x1000#64 =
      some (.callHandler 0x2000#64 .overflow 1) := by
  decide

private theorem int_bmod_self_small (z : Int) (n : Nat) (hn : 0 < n)
    (hlo : -(2 ^ (n - 1) : Int) ≤ z) (hhi : z < (2 ^ (n - 1) : Int)) :
    z.bmod (2 ^ n) = z := by
  have hpow : (2 ^ n : Nat) = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have hdiv : (((2 ^ n : Nat) : Int) + 1) / 2 = (2 ^ (n - 1) : Int) := by
    have hp : ((2 ^ n : Nat) : Int) = 2 * (2 ^ (n - 1) : Int) := by
      rw [hpow]; simp [Int.natCast_mul, Int.natCast_pow]
    rw [hp]
    omega
  unfold Int.bmod
  by_cases hneg : z < 0
  · have hm : z % ((2 ^ n : Nat) : Int) = z + (2 ^ n : Nat) := by
      have hz : z = (z + (2 ^ n : Nat)) + (-1) * ((2 ^ n : Nat) : Int) := by omega
      calc z % ((2 ^ n : Nat) : Int)
          = ((z + (2 ^ n : Nat)) + (-1) * ((2 ^ n : Nat) : Int)) % ((2 ^ n : Nat) : Int) := by rw [← hz]
        _ = (z + (2 ^ n : Nat)) % ((2 ^ n : Nat) : Int) := Int.add_mul_emod_self_right _ _ _
        _ = z + (2 ^ n : Nat) := Int.emod_eq_of_lt (by rw [hpow]; omega) (by omega)
    dsimp only
    rw [hm, hdiv]
    split <;> omega
  · have hm : z % ((2 ^ n : Nat) : Int) = z := Int.emod_eq_of_lt (by omega) (by rw [hpow]; omega)
    dsimp only
    rw [hm, hdiv]
    split <;> omega

theorem valRep_int_sext_eq (T : Ir.Types) (t : Ir.Ty) (bw : Ir.IntW) (z : Int) (w : BitVec 64)
    (hk : T.key t = .int true bw) (hbw : bw.bits < 64)
    (hv : ValRep T t (.int z) w) :
    sextBv bw.bits w = w := by
  unfold ValRep at hv
  rw [hk] at hv
  obtain ⟨hfit, rfl⟩ := hv
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfit
  simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at hfit
  have hpos : 0 < bw.bits := by cases bw <;> decide
  have hlo : -(2 ^ (bw.bits - 1) : Int) ≤ z := hfit.1
  have hhi : z < (2 ^ (bw.bits - 1) : Int) := by
    have : z ≤ (2 ^ (bw.bits - 1) : Int) - 1 := hfit.2
    omega
  have h64 : -(2 ^ 63 : Int) ≤ z ∧ z < (2 ^ 63 : Int) := by
    have hle : (2 ^ (bw.bits - 1) : Int) ≤ 2 ^ 63 := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    omega
  simp only [sextBv, show ¬(bw.bits ≥ 64) by omega, ite_false]
  apply BitVec.eq_of_toInt_eq
  have hsw : (BitVec.ofInt 64 z).setWidth bw.bits = BitVec.ofInt bw.bits z := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have hdvd : (2 ^ bw.bits : Int) ∣ (2 ^ 64 : Int) := by
      exact_mod_cast Nat.pow_dvd_pow 2 (by omega)
    have heq : (z % (2 ^ 64 : Int)) % (2 ^ bw.bits : Int) = z % (2 ^ bw.bits : Int) :=
      Int.emod_emod_of_dvd z hdvd
    change ((z % (2 ^ 64 : Int)).toNat % 2 ^ bw.bits) = (z % (2 ^ bw.bits : Int)).toNat
    have hnn : 0 ≤ z % (2 ^ 64 : Int) := Int.emod_nonneg z (by decide)
    have hpos_bw : (0 : Int) < 2 ^ bw.bits := by
      exact_mod_cast Nat.two_pow_pos bw.bits
    have hnn2 : 0 ≤ z % (2 ^ bw.bits : Int) := Int.emod_nonneg z (Int.ne_of_gt hpos_bw)
    have hcast : (((z % (2 ^ 64 : Int)).toNat % 2 ^ bw.bits : Nat) : Int) =
        ((z % (2 ^ bw.bits : Int)).toNat : Int) := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hnn, Int.toNat_of_nonneg hnn2]
      exact heq
    exact_mod_cast hcast
  rw [hsw, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  exact (int_bmod_self_small z bw.bits hpos hlo hhi).trans (int_bmod_self_small z 64 (by omega) h64.1 h64.2).symm

theorem valRep_int_zext_eq (T : Ir.Types) (t : Ir.Ty) (bw : Ir.IntW) (z : Int) (w : BitVec 64)
    (hk : T.key t = .int false bw) (hbw : bw.bits < 64)
    (hv : ValRep T t (.int z) w) :
    zextBv bw.bits w = w := by
  unfold ValRep at hv
  rw [hk] at hv
  obtain ⟨hfit, rfl⟩ := hv
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfit
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hfit
  have hlo : 0 ≤ z := hfit.1
  have hhi : z < (2 ^ bw.bits : Int) := by
    have : z ≤ (2 ^ bw.bits : Int) - 1 := hfit.2
    omega
  have h64 : z < (2 ^ 64 : Int) := by
    have hle : (2 ^ bw.bits : Int) ≤ 2 ^ 64 := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    omega
  simp only [zextBv, show ¬(bw.bits ≥ 64) by omega, ite_false]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hm64 : z % ((2 ^ 64 : Nat) : Int) = z := Int.emod_eq_of_lt hlo (by exact_mod_cast h64)
  rw [hm64]
  have hlt : z.toNat < 2 ^ bw.bits := by
    have : (z.toNat : Int) < (2 ^ bw.bits : Nat) := by rw [Int.toNat_of_nonneg hlo]; exact hhi
    exact_mod_cast this
  have hlt64 : z.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt64]

def SymEnv.memAtInv (ρ : SymEnv) (L : Layout) (c : Code) (m : Ir.Mem) (a : A64.State) (ss : SymState) : Prop :=
  m.Ok ∧
  DisjointMem L m ∧
  CodeLoaded c a ∧
  CodeMatchesText c m ∧
  FrameMapped L a ∧
  MemAgree m a ∧
  SymEnv.eqState ρ ss a

theorem memAt_read_agree {ρ : SymEnv} {L : Layout} {c : Code} {m : Ir.Mem} {a : A64.State} {ss : SymState}
    (hinv : SymEnv.memAtInv ρ L c m a ss)
    (mw : A64.MemWidth) (signed : Bool) (wd : A64.Width) (addr : BitVec 64) :
    readMemFromFn (ρ.memAt ss.memId) mw signed wd addr =
      if signed then A64.readMemSigned a mw wd addr else A64.readMem a mw addr := by
  have hmem : a.mem = ρ.memAt ss.memId := hinv.2.2.2.2.2.2.2.2.2.1
  rw [← hmem]
  cases signed <;> cases mw <;> rfl

theorem memAt_frame_write_preserve {ρ : SymEnv} {L : Layout} {c : Code} {m : Ir.Mem} {a : A64.State} {ss : SymState}
    (hLOk : L.Ok c) (hinv : SymEnv.memAtInv ρ L c m a ss)
    (mw : A64.MemWidth) (addr val : BitVec 64)
    (hin : L.localsSpan.contains addr mw.bytes = true) :
    let a' := A64.writeMem a mw addr val
    DisjointMem L m ∧ CodeLoaded c a' ∧ CodeMatchesText c m ∧ FrameMapped L a' ∧ MemAgree m a' := by
  intro a'
  have hMOk := hinv.1
  have hDisj := hinv.2.1
  have hCL := hinv.2.2.1
  have hCMT := hinv.2.2.2.1
  have hFM := hinv.2.2.2.2.1
  have hAgree := hinv.2.2.2.2.2.1
  have hCL' : CodeLoaded c a' := by
    intro i hi
    rw [writeMem_mem_eq]
    have hdisj := hLOk.2.2.2.2.2.1
    rw [hLOk.1] at hdisj
    have hfits := hLOk.2.2.1; rw [hLOk.1] at hfits
    unfold Span.fits64 at hfits; simp only [decide_eq_true_eq] at hfits
    have hloc_le : L.frameMode.locals ≤ L.frameSpan.size := by
      have hm := hLOk.2.2.2.2.2.2.2.2.2.2
      cases h : L.frameMode with
      | frameless => simp [FrameMode.locals]
      | leafFrame l => rw [h] at hm; simp only [FrameMode.locals]; omega
    unfold Span.contains Layout.localsSpan at hin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
    unfold Span.disjoint at hdisj
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdisj
    rw [writeMem_mem_other a.mem mw addr val (c.base + BitVec.ofNat 64 i)]
    · exact hCL i hi
    · intro j hj heq
      have htn := congrArg BitVec.toNat heq
      have h1 : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h2 : (addr + BitVec.ofNat 64 j).toNat = addr.toNat + j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [h1, h2] at htn
      rcases hdisj with ((h0 | h0) | hle) | hle <;> omega
  exact ⟨hDisj, hCL', hCMT, writeMem_preserves_frameMapped hFM mw addr val,
    memAgree_preserves_frame_write L c m a hLOk hDisj hMOk hAgree mw addr val hin⟩

theorem checkPrologueFrameless_sound {c : Code} {L : Layout} {m : Ir.Mem} {entryPc : BitVec 64} :
    ∀ (fuel : Nat) (a : A64.State),
      checkPrologueFrameless c entryPc fuel a.pc = .ok () →
      a.pc.toNat % 4 = 0 →
      CodeLoaded c a →
      FrameMapped L a →
      MemAgree m a →
      ∃ (k : Nat) (a' : A64.State),
        A64StepsUntil (fun _ => False) k a a' ∧
        a'.pc = entryPc ∧
        a'.sp = a.sp ∧
        a'.gprs = a.gprs ∧
        a'.mem = a.mem ∧
        a'.nzcv = a.nzcv ∧
        CodeLoaded c a' ∧
        FrameMapped L a' ∧
        MemAgree m a'
  | 0, a, hOk, _, hCL, hFM, hAg => by
    unfold checkPrologueFrameless at hOk
    by_cases hne : (a.pc != entryPc) = true
    · rw [ite_eq_left hne] at hOk; cases hOk
    · have heq : a.pc = entryPc := by
        cases h : (a.pc == entryPc)
        · exfalso; exact hne (by simp [bne, h])
        · exact beq_iff_eq.mp h
      exact ⟨0, a, .zero, heq, rfl, rfl, rfl, rfl, hCL, hFM, hAg⟩
  | fuel + 1, a, hOk, hal, hCL, hFM, hAg => by
    unfold checkPrologueFrameless at hOk
    by_cases heq : (a.pc == entryPc) = true
    · exact ⟨0, a, .zero, beq_iff_eq.mp heq, rfl, rfl, rfl, rfl, hCL, hFM, hAg⟩
    · rw [ite_eq_right heq] at hOk
      by_cases hoob : (!c.inBounds a.pc 4) = true
      · rw [ite_eq_left hoob] at hOk; cases hOk
      · rw [ite_eq_right hoob] at hOk
        have hin : c.inBounds a.pc 4 = true := by
          cases hb : c.inBounds a.pc 4 <;> simp_all
        cases hd : c.decodeAt a.pc with
        | none => rw [hd] at hOk; cases hOk
        | some p =>
          obtain ⟨w, ins⟩ := p
          rw [hd] at hOk
          cases ins with
          | hint hk =>
            cases hk with
            | nop =>
              dsimp only at hOk
              have hstep : A64.step a = .next (A64.advance a) := by
                rw [code_step_eq_execInstr hCL hal hin hd]; rfl
              have hal' : (A64.advance a).pc.toNat % 4 = 0 := by
                change (a.pc + 4#64).toNat % 4 = 0
                rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl]
                omega
              obtain ⟨k, a', hsteps, hpc, hsp, hgprs, hmem, hnzcv, hCL', hFM', hAg'⟩ :=
                checkPrologueFrameless_sound fuel (A64.advance a) hOk hal' hCL hFM hAg
              exact ⟨k + 1, a', .succ (fun h => h) hstep hsteps, hpc, hsp, hgprs, hmem, hnzcv, hCL', hFM', hAg'⟩
            | _ => cases hOk
          | _ => cases hOk

theorem checkPrologue_leafFrame_sub_sound {c : Code} {L : Layout} {locals : Nat} {a0 : A64.State}
    (hfm : L.frameMode = .leafFrame locals)
    (hLOk : L.Ok c)
    (hpc : a0.pc = c.base)
    (hsp : a0.sp = L.entrySp)
    (hL : CodeLoaded c a0)
    (hFM : FrameMapped L a0)
    (w0 w1 w2 : BitVec 32) (imm12 : BitVec 12) (sh : Bool)
    (hlocalsPos : 0 < locals)
    (hamt : (if sh then imm12.toNat * 4096 else imm12.toNat) = locals)
    (hd0 : c.decodeAt c.base = some (w0, .stp .x 29#5 30#5 (.preIdx 31#5 (-2#7))))
    (hd1 : c.decodeAt (c.base + 4#64) = some (w1, .addSubImm .add .x 29#5 31#5 0#12 false))
    (hd2 : c.decodeAt (c.base + 8#64) = some (w2, .addSubImm .sub .x 31#5 31#5 imm12 sh))
    (hin0 : c.inBounds c.base 4 = true)
    (hin1 : c.inBounds (c.base + 4#64) 4 = true)
    (hin2 : c.inBounds (c.base + 8#64) 4 = true) :
    ∃ a2 : A64.State,
      A64StepsUntil (fun _ => False) 3 a0 a2 ∧
      CodeLoaded c a2 ∧
      FrameMapped L a2 ∧
      a2.pc = c.base + 12#64 ∧
      a2.sp = L.entrySp - BitVec.ofNat 64 (16 + locals) ∧
      readReg a2 A64.Reg.fp = L.entrySp - 16#64 ∧
      (∀ i : Fin 31, i.val ≠ 29 → a2.gprs i = a0.gprs i) := by
  obtain ⟨a1, hst, hCL1, hFM1, hpc1, hsp1, hfp1, _, _, _, hgprs1⟩ :=
    checkPrologue_leafFrame_stp_mov hfm hLOk hpc hsp hL hFM w0 w1 hd0 hd1 hin0 hin1
  have hcb : c.base.toNat % 4 = 0 := by have := hLOk.2.1; rw [hLOk.1] at this; exact this
  have hal1 : a1.pc.toNat % 4 = 0 := by
    rw [hpc1, BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl]; omega
  have hsub_val : (if sh then imm12.setWidth 64 <<< 12 else imm12.setWidth 64) = BitVec.ofNat 64 locals := by
    cases sh with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hamt ⊢
      subst hamt
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    | true =>
      simp only [ite_true] at hamt ⊢
      subst hamt
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have := imm12.isLt
      have hmul : imm12.toNat * 2 ^ 12 = imm12.toNat * 4096 := rfl
      have hlt1 : imm12.toNat < 2 ^ 64 := by omega
      have hlt2 : imm12.toNat * 4096 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.shiftLeft_eq, hmul, Nat.mod_eq_of_lt hlt2]
  have hstep2 : A64.step a1 = .next (A64.advance (a1.writeGprSp 31#5 .x (a1.sp - BitVec.ofNat 64 locals))) := by
    rw [code_step_eq_execInstr hCL1 hal1 (by rw [hpc1]; exact hin2) (by rw [hpc1]; exact hd2)]
    unfold A64.execInstr A64.evalAddSub
    simp only [A64.AddSubOp.setsFlags, Bool.false_eq_true, ite_false, hsub_val]
    have hrsp : a1.readGprSp 31#5 .x = a1.sp := rfl
    rw [hrsp]
    have hsub_eq : BitVec.ofNat 64 (a1.sp.toNat + (~~~BitVec.ofNat 64 locals).toNat + 1) =
        a1.sp - BitVec.ofNat 64 locals := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
      have hs := a1.sp.isLt
      have hm := hLOk.2.2.2.2.2.2.2.2.2.2; rw [hfm] at hm
      omega
    exact congrArg (fun v => A64.StepOut.next (A64.advance (a1.writeGprSp 31#5 .x v))) hsub_eq
  have hsp2 : a1.sp - BitVec.ofNat 64 locals = L.entrySp - BitVec.ofNat 64 (16 + locals) := by
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    have hm := hLOk.2.2.2.2.2.2.2.2.2.2; rw [hfm] at hm
    have h16 := hm.2.2.2.2
    have := L.entrySp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub,
      show (16#64 : BitVec 64).toNat = 16 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hsteps3 : A64StepsUntil (fun _ => False) 3 a0 (A64.advance (a1.writeGprSp 31#5 .x (a1.sp - BitVec.ofNat 64 locals))) := by
    have h1 : A64StepsUntil (fun _ => False) 1 a1 (A64.advance (a1.writeGprSp 31#5 .x (a1.sp - BitVec.ofNat 64 locals))) :=
      .succ (fun h => h) hstep2 .zero
    exact A64StepsUntil.trans hst h1
  refine ⟨A64.advance (a1.writeGprSp 31#5 .x (a1.sp - BitVec.ofNat 64 locals)), hsteps3, hCL1, hFM1, ?_, ?_, ?_, ?_⟩
  · simp [A64.advance, A64.State.setPc, A64.State.writeGprSp, hpc1]
    rw [BitVec.add_assoc]; rfl
  · simp [A64.advance, A64.State.setPc, A64.State.writeGprSp, A64.State.maskWidth, hsp2]
  · simp [readReg, A64.State.readGpr, A64.advance, A64.State.setPc, A64.State.writeGprSp]
    exact hfp1
  · intro i hi
    simp [A64.advance, A64.State.setPc, A64.State.writeGprSp]
    exact hgprs1 i hi

private theorem isConstSpDelta_zero_eval (ρ : SymEnv) (e : SymExpr) (id : Nat)
    (h : isConstSpDelta e id = some 0) :
    evalSymExpr ρ e = ρ.vars id := by
  rw [← eval_simpConst ρ e]
  unfold isConstSpDelta at h
  cases hs : simpConst e with
  | var id' =>
    rw [hs] at h
    dsimp only at h
    by_cases he : (id' == id) = true
    · have hid := beq_iff_eq.mp he; subst hid; rfl
    · rw [ite_eq_right he] at h; cases h
  | bin op wd lhs rhs =>
    rw [hs] at h
    cases op <;> cases wd <;> cases lhs <;> cases rhs <;> simp only at h <;> try cases h
    · rename_i id' c
      by_cases he : (id' == id) = true
      · rw [ite_eq_left he] at h
        have hid := beq_iff_eq.mp he; subst hid
        have hc0 : c = 0#64 := BitVec.eq_of_toInt_eq (Option.some.inj h)
        subst hc0
        simp [evalSymExpr, evalSymBin, A64.State.maskWidth]
      · rw [ite_eq_right he] at h; cases h
    · rename_i id' c
      by_cases he : (id' == id) = true
      · rw [ite_eq_left he] at h
        have hid := beq_iff_eq.mp he; subst hid
        have hci : -c.toInt = 0 := Option.some.inj h
        have hc0 : c = 0#64 := BitVec.eq_of_toInt_eq (show c.toInt = (0#64 : BitVec 64).toInt by
          change c.toInt = 0; omega)
        subst hc0
        simp [evalSymExpr, evalSymBin, A64.State.maskWidth]
      · rw [ite_eq_right he] at h; cases h
  | _ => rw [hs] at h; cases h

private theorem isConstSpDelta_eval (ρ : SymEnv) (e : SymExpr) (id : Nat) (d : Int)
    (h : isConstSpDelta e id = some d) :
    evalSymExpr ρ e = ρ.vars id + BitVec.ofInt 64 d := by
  rw [← eval_simpConst ρ e]
  unfold isConstSpDelta at h
  cases hs : simpConst e with
  | var id' =>
    rw [hs] at h
    dsimp only at h
    by_cases he : (id' == id) = true
    · rw [ite_eq_left he] at h
      have hid := beq_iff_eq.mp he; subst hid
      have hd : d = 0 := (Option.some.inj h).symm
      subst hd
      simp [evalSymExpr]
    · rw [ite_eq_right he] at h; cases h
  | bin op wd lhs rhs =>
    rw [hs] at h
    cases op <;> cases wd <;> cases lhs <;> cases rhs <;> simp only at h <;> try cases h
    · rename_i id' c
      by_cases he : (id' == id) = true
      · rw [ite_eq_left he] at h
        have hid := beq_iff_eq.mp he; subst hid
        have hd : c.toInt = d := Option.some.inj h
        subst hd
        simp [evalSymExpr, evalSymBin, A64.State.maskWidth]
      · rw [ite_eq_right he] at h; cases h
    · rename_i id' c
      by_cases he : (id' == id) = true
      · rw [ite_eq_left he] at h
        have hid := beq_iff_eq.mp he; subst hid
        have hd : -c.toInt = d := Option.some.inj h
        subst hd
        have hc : BitVec.ofInt 64 (-c.toInt) = -c := by
          rw [BitVec.ofInt_neg, BitVec.ofInt_toInt]
        simp [evalSymExpr, evalSymBin, A64.State.maskWidth, hc, BitVec.sub_eq_add_neg]
      · rw [ite_eq_right he] at h; cases h
  | _ => rw [hs] at h; cases h

private theorem checkCalleeSavedState_trap_sound {fm : FrameMode} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ss : SymState} {ρ : SymEnv} {a0 a : A64.State}
    (hOk : checkCalleeSavedState fm spVarId fpVarId initRegs ss true = .ok ())
    (heq : SymEnv.eqState ρ ss a)
    (hregs0 : ∀ i : Fin 31, evalSymExpr ρ (initRegs i) = a0.gprs i) :
    ∀ r ∈ calleeSavedNoLr,
      (fm = .frameless → readReg a r = readReg a0 r) ∧
      (∀ locals, fm = .leafFrame locals →
        if r == A64.Reg.fp then readReg a r = ρ.vars fpVarId
        else readReg a r = readReg a0 r) := by
  have hstep_eq : ∀ (idx : Nat) (hlt : idx < 31),
      (simpConst (ss.regs ⟨idx, hlt⟩) != simpConst (initRegs ⟨idx, hlt⟩)) = false →
      readReg a (BitVec.ofNat 5 idx) = readReg a0 (BitVec.ofNat 5 idx) := by
    intro idx hlt hb
    have he : simpConst (ss.regs ⟨idx, hlt⟩) = simpConst (initRegs ⟨idx, hlt⟩) := by
      cases hc : (simpConst (ss.regs ⟨idx, hlt⟩) == simpConst (initRegs ⟨idx, hlt⟩))
      · exfalso; simp [bne, hc] at hb
      · exact beq_iff_eq.mp hc
    have heval : evalSymExpr ρ (ss.regs ⟨idx, hlt⟩) = evalSymExpr ρ (initRegs ⟨idx, hlt⟩) := by
      rw [← eval_simpConst ρ (ss.regs ⟨idx, hlt⟩), he, eval_simpConst]
    unfold readReg A64.State.readGpr
    have htn : (BitVec.ofNat 5 idx).toNat = idx := by rw [BitVec.toNat_ofNat]; omega
    simp only [htn, hlt, dite_true]
    rw [heq.2.2.2.2 ⟨idx, hlt⟩, heval, hregs0 ⟨idx, hlt⟩]
  have hstep_fp :
      (simpConst (ss.regs ⟨29, by decide⟩) != simpConst (.var fpVarId)) = false →
      readReg a (BitVec.ofNat 5 29) = ρ.vars fpVarId := by
    intro hb
    have he : simpConst (ss.regs ⟨29, by decide⟩) = simpConst (.var fpVarId) := by
      simpa [bne] using hb
    have heval : evalSymExpr ρ (ss.regs ⟨29, by decide⟩) = ρ.vars fpVarId := by
      rw [← eval_simpConst ρ (ss.regs ⟨29, by decide⟩), he, eval_simpConst]; rfl
    unfold readReg A64.State.readGpr
    simp only [show (BitVec.ofNat 5 29).toNat = 29 from by decide,
      show (29 : Nat) < 31 from by decide, dite_true]
    rw [heq.2.2.2.2 ⟨29, by decide⟩, heval]
    rfl
  unfold checkCalleeSavedState at hOk
  simp only [Bool.not_true, Bool.false_eq_true, ite_false,
    calleeSavedNoLr, List.map, List.forIn_cons, List.forIn_nil,
    Bind.bind, Except.bind, Pure.pure, Except.pure,
    show (BitVec.ofNat 5 19).toNat = 19 from by decide,
    show (BitVec.ofNat 5 20).toNat = 20 from by decide,
    show (BitVec.ofNat 5 21).toNat = 21 from by decide,
    show (BitVec.ofNat 5 22).toNat = 22 from by decide,
    show (BitVec.ofNat 5 23).toNat = 23 from by decide,
    show (BitVec.ofNat 5 24).toNat = 24 from by decide,
    show (BitVec.ofNat 5 25).toNat = 25 from by decide,
    show (BitVec.ofNat 5 26).toNat = 26 from by decide,
    show (BitVec.ofNat 5 27).toNat = 27 from by decide,
    show (BitVec.ofNat 5 28).toNat = 28 from by decide,
    show (BitVec.ofNat 5 29).toNat = 29 from by decide,
    show (19 : Nat) < 31 from by decide,
    show (20 : Nat) < 31 from by decide,
    show (21 : Nat) < 31 from by decide,
    show (22 : Nat) < 31 from by decide,
    show (23 : Nat) < 31 from by decide,
    show (24 : Nat) < 31 from by decide,
    show (25 : Nat) < 31 from by decide,
    show (26 : Nat) < 31 from by decide,
    show (27 : Nat) < 31 from by decide,
    show (28 : Nat) < 31 from by decide,
    show (29 : Nat) < 31 from by decide,
    show (BitVec.ofNat 5 19 == A64.Reg.fp) = false from by decide,
    show (BitVec.ofNat 5 20 == A64.Reg.fp) = false from by decide,
    show (BitVec.ofNat 5 21 == A64.Reg.fp) = false from by decide,
    show (BitVec.ofNat 5 22 == A64.Reg.fp) = false from by decide,
    show (BitVec.ofNat 5 23 == A64.Reg.fp) = false from by decide,
    show (BitVec.ofNat 5 24 == A64.Reg.fp) = false from by decide,
    show (BitVec.ofNat 5 25 == A64.Reg.fp) = false from by decide,
    show (BitVec.ofNat 5 26 == A64.Reg.fp) = false from by decide,
    show (BitVec.ofNat 5 27 == A64.Reg.fp) = false from by decide,
    show (BitVec.ofNat 5 28 == A64.Reg.fp) = false from by decide,
    show (BitVec.ofNat 5 29 == A64.Reg.fp) = true from by decide,
    dite_true, ite_true, ite_false] at hOk
  cases h19 : (simpConst (ss.regs ⟨19, by decide⟩) != simpConst (initRegs ⟨19, by decide⟩)) <;> rw [h19] at hOk <;> try cases hOk
  cases h20 : (simpConst (ss.regs ⟨20, by decide⟩) != simpConst (initRegs ⟨20, by decide⟩)) <;> rw [h20] at hOk <;> try cases hOk
  cases h21 : (simpConst (ss.regs ⟨21, by decide⟩) != simpConst (initRegs ⟨21, by decide⟩)) <;> rw [h21] at hOk <;> try cases hOk
  cases h22 : (simpConst (ss.regs ⟨22, by decide⟩) != simpConst (initRegs ⟨22, by decide⟩)) <;> rw [h22] at hOk <;> try cases hOk
  cases h23 : (simpConst (ss.regs ⟨23, by decide⟩) != simpConst (initRegs ⟨23, by decide⟩)) <;> rw [h23] at hOk <;> try cases hOk
  cases h24 : (simpConst (ss.regs ⟨24, by decide⟩) != simpConst (initRegs ⟨24, by decide⟩)) <;> rw [h24] at hOk <;> try cases hOk
  cases h25 : (simpConst (ss.regs ⟨25, by decide⟩) != simpConst (initRegs ⟨25, by decide⟩)) <;> rw [h25] at hOk <;> try cases hOk
  cases h26 : (simpConst (ss.regs ⟨26, by decide⟩) != simpConst (initRegs ⟨26, by decide⟩)) <;> rw [h26] at hOk <;> try cases hOk
  cases h27 : (simpConst (ss.regs ⟨27, by decide⟩) != simpConst (initRegs ⟨27, by decide⟩)) <;> rw [h27] at hOk <;> try cases hOk
  cases h28 : (simpConst (ss.regs ⟨28, by decide⟩) != simpConst (initRegs ⟨28, by decide⟩)) <;> rw [h28] at hOk <;> try cases hOk
  cases fm with
  | frameless =>
    cases h29 : (simpConst (ss.regs ⟨29, by decide⟩) != simpConst (initRegs ⟨29, by decide⟩)) <;> rw [h29] at hOk <;> try cases hOk
    intro r hr
    simp only [calleeSavedNoLr, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨n, hn, rfl⟩
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ => hstep_eq 19 (by decide) h19, fun _ hc => nomatch hc⟩
    · exact ⟨fun _ => hstep_eq 20 (by decide) h20, fun _ hc => nomatch hc⟩
    · exact ⟨fun _ => hstep_eq 21 (by decide) h21, fun _ hc => nomatch hc⟩
    · exact ⟨fun _ => hstep_eq 22 (by decide) h22, fun _ hc => nomatch hc⟩
    · exact ⟨fun _ => hstep_eq 23 (by decide) h23, fun _ hc => nomatch hc⟩
    · exact ⟨fun _ => hstep_eq 24 (by decide) h24, fun _ hc => nomatch hc⟩
    · exact ⟨fun _ => hstep_eq 25 (by decide) h25, fun _ hc => nomatch hc⟩
    · exact ⟨fun _ => hstep_eq 26 (by decide) h26, fun _ hc => nomatch hc⟩
    · exact ⟨fun _ => hstep_eq 27 (by decide) h27, fun _ hc => nomatch hc⟩
    · exact ⟨fun _ => hstep_eq 28 (by decide) h28, fun _ hc => nomatch hc⟩
    · exact ⟨fun _ => hstep_eq 29 (by decide) h29, fun _ hc => nomatch hc⟩
  | leafFrame locals =>
    cases h29 : (simpConst (ss.regs ⟨29, by decide⟩) != simpConst (.var fpVarId)) <;> rw [h29] at hOk <;> try cases hOk
    intro r hr
    simp only [calleeSavedNoLr, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨n, hn, rfl⟩
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(fun hc => nomatch hc), (fun _ _ => by rw [ite_eq_right (by decide)]; exact hstep_eq 19 (by decide) h19)⟩
    · exact ⟨(fun hc => nomatch hc), (fun _ _ => by rw [ite_eq_right (by decide)]; exact hstep_eq 20 (by decide) h20)⟩
    · exact ⟨(fun hc => nomatch hc), (fun _ _ => by rw [ite_eq_right (by decide)]; exact hstep_eq 21 (by decide) h21)⟩
    · exact ⟨(fun hc => nomatch hc), (fun _ _ => by rw [ite_eq_right (by decide)]; exact hstep_eq 22 (by decide) h22)⟩
    · exact ⟨(fun hc => nomatch hc), (fun _ _ => by rw [ite_eq_right (by decide)]; exact hstep_eq 23 (by decide) h23)⟩
    · exact ⟨(fun hc => nomatch hc), (fun _ _ => by rw [ite_eq_right (by decide)]; exact hstep_eq 24 (by decide) h24)⟩
    · exact ⟨(fun hc => nomatch hc), (fun _ _ => by rw [ite_eq_right (by decide)]; exact hstep_eq 25 (by decide) h25)⟩
    · exact ⟨(fun hc => nomatch hc), (fun _ _ => by rw [ite_eq_right (by decide)]; exact hstep_eq 26 (by decide) h26)⟩
    · exact ⟨(fun hc => nomatch hc), (fun _ _ => by rw [ite_eq_right (by decide)]; exact hstep_eq 27 (by decide) h27)⟩
    · exact ⟨(fun hc => nomatch hc), (fun _ _ => by rw [ite_eq_right (by decide)]; exact hstep_eq 28 (by decide) h28)⟩
    · exact ⟨(fun hc => nomatch hc), (fun _ _ => by rw [ite_eq_left (by decide)]; exact hstep_fp h29)⟩

theorem checkMatchPair_ret_sound {M : Ir.Module} {fm : FrameMode} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {canonInts : List (Nat × Bool × Nat)} {blk : Ir.Bid}
    {b0HasSetup : Bool}
    {ao : A64Outcome} {io : IrSymOutcome} {val? : Option (Ir.Ty × SymExpr)}
    {ρ : SymEnv} {a0 a : A64.State}
    (hOk : checkMatchPair M fm spVarId fpVarId initRegs canonInts blk b0HasSetup ao io = .ok ())
    (haoEnd : ao.end_ = .ret) (hioEnd : io.end_ = .ret val?)
    (ha : evalSymCond ρ ao.cond = true) (hi : evalSymCond ρ io.cond = true)
    (hci : CanonIntsOk ρ canonInts)
    (heq : SymEnv.eqState ρ ao.state a)
    (hsp0 : ρ.vars spVarId = a0.sp)
    (hregs0 : ∀ i : Fin 31, evalSymExpr ρ (initRegs i) = a0.gprs i) :
    0 < ao.steps ∧
    writeListsEq ao.state.writes io.writes = true ∧
    readsCovered ao.state.reads io.reads = true ∧
    a.sp = a0.sp ∧
    (∀ r ∈ calleeSavedRegs, readReg a r = readReg a0 r) ∧
    (∀ rty irE, val? = some (rty, irE) → readReg a 0#5 = evalSymExpr ρ irE) ∧
    (∀ rty irE v, val? = some (rty, irE) →
      ValRep M.tab.types rty v (evalSymExpr ρ irE) →
      ValRep M.tab.types rty v (readReg a 0#5)) := by
  obtain ⟨hsteps, hwr, hrd⟩ := checkMatchPair_sound_aux hOk ρ ha hi
  unfold checkMatchPair at hOk
  have hboth : evalSymCond ρ (normCond (simpAnd ao.cond io.cond)) = true := by
    rw [eval_normCond, eval_simpAnd, ha, hi]; rfl
  have hnu : unsat (normCond (simpAnd ao.cond io.cond)) = false := by
    cases hu : unsat (normCond (simpAnd ao.cond io.cond)) with
    | false => rfl
    | true =>
      have := unsat_sound _ hu ρ
      rw [hboth] at this; cases this
  have hstne : (ao.steps == 0) = false := by
    cases hst : ao.steps with
    | zero => omega
    | succ _ => rfl
  simp only [hnu, Bool.false_eq_true, ite_false, hstne, hwr, hrd, Bool.not_true,
    Bind.bind, Except.bind, haoEnd, hioEnd] at hOk
  have hsp0_ok : isConstSpDelta ao.state.sp spVarId = some 0 := by
    cases hspd : isConstSpDelta ao.state.sp spVarId with
    | none => rw [hspd] at hOk; cases hOk
    | some d =>
      rw [hspd] at hOk
      by_cases hd0 : d = 0
      · subst hd0; rfl
      · exfalso
        have : d ≠ 0 := hd0
        cases d with
        | ofNat n =>
          cases n with
          | zero => exact this rfl
          | succ k =>
            have herr : Except.error (α := Unit) (Refusal.badSp ao.state.pc "sp not restored at ret") = .ok () := hOk
            cases herr
        | negSucc _ =>
          have herr : Except.error (α := Unit) (Refusal.badSp ao.state.pc "sp not restored at ret") = .ok () := hOk
          cases herr
  have hsp_eq : a.sp = a0.sp := by
    rw [heq.2.1, isConstSpDelta_zero_eval ρ ao.state.sp spVarId hsp0_ok, hsp0]
  rw [hsp0_ok] at hOk
  have hloop : ∀ (rs : List A64.Reg),
      (match forIn (m := Except Refusal) rs PUnit.unit (fun r _ =>
        if h : r.toNat < 31 then
          if (simpConst (ao.state.regs ⟨r.toNat, h⟩) != simpConst (initRegs ⟨r.toNat, h⟩)) = true then
            Except.error (Refusal.clobberedCalleeSaved r)
          else pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit)) with
      | Except.error e => Except.error e
      | Except.ok _ => Except.ok ()) = Except.ok () →
      ∀ r ∈ rs, readReg a r = readReg a0 r := by
    intro rs h
    induction rs with
    | nil => exact fun _ hr => nomatch hr
    | cons r rs ih =>
      rw [List.forIn_cons] at h
      by_cases hlt : r.toNat < 31
      · simp only [hlt, dite_true] at h
        by_cases hne : (simpConst (ao.state.regs ⟨r.toNat, hlt⟩) != simpConst (initRegs ⟨r.toNat, hlt⟩)) = true
        · simp [hne, Bind.bind, Except.bind] at h
        · have heqs : simpConst (ao.state.regs ⟨r.toNat, hlt⟩) = simpConst (initRegs ⟨r.toNat, hlt⟩) := by
            cases hc : (simpConst (ao.state.regs ⟨r.toNat, hlt⟩) == simpConst (initRegs ⟨r.toNat, hlt⟩))
            · exfalso; exact hne (by simp [bne, hc])
            · exact beq_iff_eq.mp hc
          simp only [hne, Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          have htail := ih h
          intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | hmem
          · have hg := heq.2.2.2.2 ⟨r'.toNat, hlt⟩
            have h0 := hregs0 ⟨r'.toNat, hlt⟩
            have heval : evalSymExpr ρ (ao.state.regs ⟨r'.toNat, hlt⟩) = evalSymExpr ρ (initRegs ⟨r'.toNat, hlt⟩) := by
              rw [← eval_simpConst ρ (ao.state.regs ⟨r'.toNat, hlt⟩), heqs, eval_simpConst]
            unfold readReg A64.State.readGpr
            simp only [hlt, dite_true]
            rw [hg, heval, h0]
          · exact htail r' hmem
      · simp only [hlt, dite_false, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
        have htail := ih h
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hmem
        · unfold readReg A64.State.readGpr; simp [hlt]
        · exact htail r' hmem
  split at hOk
  · cases hfor : forIn (m := Except Refusal) calleeSavedRegs PUnit.unit (fun r _ =>
        if h : r.toNat < 31 then
          if (simpConst (ao.state.regs ⟨r.toNat, h⟩) != simpConst (initRegs ⟨r.toNat, h⟩)) = true then
            Except.error (Refusal.clobberedCalleeSaved r)
          else pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit)) with
    | error e => rw [hfor] at hOk; cases hOk
    | ok _ =>
      rw [hfor] at hOk
      have hcs : ∀ r ∈ calleeSavedRegs, readReg a r = readReg a0 r :=
        hloop calleeSavedRegs (by rw [hfor])
      have hvalEq : ∀ rty irE, val? = some (rty, irE) → readReg a 0#5 = evalSymExpr ρ irE := by
        intro rty irE hval
        subst hval
        dsimp only at hOk
        by_cases hbad : (!exprsMatch M.tab.types canonInts rty .canon irE (ao.state.readGpr 0#5 .x)) = true
        · rw [ite_eq_left hbad] at hOk; cases hOk
        · have hm : exprsMatch M.tab.types canonInts rty .canon irE (ao.state.readGpr 0#5 .x) = true := by
            cases hx : exprsMatch M.tab.types canonInts rty .canon irE (ao.state.readGpr 0#5 .x) <;> simp_all
          unfold exprsMatch at hm
          dsimp only at hm
          have heq_e : simpCanon canonInts (simpConst irE) = simpCanon canonInts (simpConst (ao.state.readGpr 0#5 .x)) := by
            cases hc : (simpCanon canonInts (simpConst irE) == simpCanon canonInts (simpConst (ao.state.readGpr 0#5 .x)))
            · simp [hc] at hm
            · exact beq_iff_eq.mp hc
          have heval := congrArg (evalSymExpr ρ) heq_e
          rw [eval_simpCanon ρ canonInts hci, eval_simpCanon ρ canonInts hci, eval_simpConst, eval_simpConst] at heval
          have hreg0 : readReg a 0#5 = evalSymExpr ρ (ao.state.readGpr 0#5 .x) := by
            unfold readReg A64.State.readGpr SymState.readGpr
            exact heq.2.2.2.2 ⟨0, by decide⟩
          rw [hreg0, ← heval]
      exact ⟨hsteps, hwr, hrd, hsp_eq, hcs, hvalEq,
        fun rty irE v hval hvr => by rw [hvalEq rty irE hval]; exact hvr⟩
  · cases hOk

theorem checkMatchPair_trap_sound {M : Ir.Module} {fm : FrameMode} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {canonInts : List (Nat × Bool × Nat)} {blk : Ir.Bid}
    {b0HasSetup : Bool}
    {ao : A64Outcome} {io : IrSymOutcome} {stubPc : BitVec 64} {stub : TrapStub}
    {kind : Ir.TrapKind} {site : Option Nat} {ρ : SymEnv}
    (hOk : checkMatchPair M fm spVarId fpVarId initRegs canonInts blk b0HasSetup ao io = .ok ())
    (haoEnd : ao.end_ = .atStub stubPc stub) (hioEnd : io.end_ = .trap kind site)
    (ha : evalSymCond ρ ao.cond = true) (hi : evalSymCond ρ io.cond = true) :
    0 < ao.steps ∧
    writeListsEq ao.state.writes io.writes = true ∧
    readsCovered ao.state.reads io.reads = true ∧
    stub.kind = kind ∧
    match stub with
    | .callHandler _ _ sNat =>
      sNat < 2 ^ 32 ∧ site = some sNat ∧ isConstSpDelta ao.state.sp spVarId = some fm.bodySpDelta ∧
      checkCalleeSavedState fm spVarId fpVarId initRegs ao.state true = .ok ()
    | .brkSite _ _ sOpt | .udfSite _ _ sOpt =>
      sOpt = site := by
  obtain ⟨hsteps, hwr, hrd⟩ := checkMatchPair_sound_aux hOk ρ ha hi
  unfold checkMatchPair at hOk
  have hboth : evalSymCond ρ (normCond (simpAnd ao.cond io.cond)) = true := by
    rw [eval_normCond, eval_simpAnd, ha, hi]; rfl
  have hnu : unsat (normCond (simpAnd ao.cond io.cond)) = false := by
    cases hu : unsat (normCond (simpAnd ao.cond io.cond)) with
    | false => rfl
    | true =>
      have := unsat_sound _ hu ρ
      rw [hboth] at this; cases this
  have hstne : (ao.steps == 0) = false := by
    cases hst : ao.steps with
    | zero => omega
    | succ _ => rfl
  simp only [hnu, Bool.false_eq_true, ite_false, hstne, hwr, hrd, Bool.not_true,
    Bind.bind, Except.bind, haoEnd, hioEnd] at hOk
  by_cases hkne : (stub.kind != kind) = true
  · rw [ite_eq_left hkne] at hOk; cases hOk
  have hk : stub.kind = kind := by
    cases hb : (stub.kind == kind)
    · exfalso; exact hkne (by simp [bne, hb])
    · exact beq_iff_eq.mp hb
  rw [ite_eq_right hkne] at hOk
  refine ⟨hsteps, hwr, hrd, hk, ?_⟩
  cases stub with
  | callHandler hpc tk sNat =>
    dsimp only at hOk
    by_cases hge : sNat ≥ 2 ^ 32
    · rw [ite_eq_left hge] at hOk; cases hOk
    have hlt : sNat < 2 ^ 32 := by omega
    rw [ite_eq_right hge] at hOk
    by_cases hsn : (site != some sNat) = true
    · rw [ite_eq_left hsn] at hOk; cases hOk
    have hseq : site = some sNat := by
      cases hb : (site == some sNat)
      · exfalso; exact hsn (by simp [bne, hb])
      · exact beq_iff_eq.mp hb
    rw [ite_eq_right hsn] at hOk
    cases hspd : isConstSpDelta ao.state.sp spVarId with
    | none => rw [hspd] at hOk; cases hOk
    | some d =>
      rw [hspd] at hOk
      dsimp only at hOk
      by_cases hdn : (d != fm.bodySpDelta) = true
      · rw [ite_eq_left hdn] at hOk; cases hOk
      have hdeq : d = fm.bodySpDelta := by
        cases hb : (d == fm.bodySpDelta)
        · exfalso; exact hdn (by simp [bne, hb])
        · exact beq_iff_eq.mp hb
      rw [ite_eq_right hdn] at hOk
      exact ⟨hlt, hseq, congrArg some hdeq, hOk⟩
  | brkSite imm tk sOpt =>
    dsimp only at hOk
    by_cases hsn : (sOpt != site) = true
    · rw [ite_eq_left hsn] at hOk; cases hOk
    cases hb : (sOpt == site)
    · exfalso; exact hsn (by simp [bne, hb])
    · exact beq_iff_eq.mp hb
  | udfSite imm tk sOpt =>
    dsimp only at hOk
    by_cases hsn : (sOpt != site) = true
    · rw [ite_eq_left hsn] at hOk; cases hOk
    cases hb : (sOpt == site)
    · exfalso; exact hsn (by simp [bne, hb])
    · exact beq_iff_eq.mp hb

theorem checkMatchPair_trap_call_sound {M : Ir.Module} {L : Layout} {c : Code}
    {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {canonInts : List (Nat × Bool × Nat)} {blk : Ir.Bid}
    {b0HasSetup : Bool}
    {ao : A64Outcome} {io : IrSymOutcome} {stubPc hpc : BitVec 64}
    {tk : Ir.TrapKind} {sNat : Nat}
    {kind : Ir.TrapKind} {site : Option Nat} {ρ : SymEnv} {a0 a : A64.State}
    (hLOk : L.Ok c)
    (hOk : checkMatchPair M L.frameMode spVarId fpVarId initRegs canonInts blk b0HasSetup ao io = .ok ())
    (haoEnd : ao.end_ = .atStub stubPc (.callHandler hpc tk sNat))
    (hioEnd : io.end_ = .trap kind site)
    (ha : evalSymCond ρ ao.cond = true) (hi : evalSymCond ρ io.cond = true)
    (heq : SymEnv.eqState ρ ao.state a)
    (hsp0 : ρ.vars spVarId = L.entrySp)
    (hregs0 : ∀ i : Fin 31, evalSymExpr ρ (initRegs i) = a0.gprs i) :
    0 < ao.steps ∧
    writeListsEq ao.state.writes io.writes = true ∧
    readsCovered ao.state.reads io.reads = true ∧
    tk = kind ∧
    sNat < 2 ^ 32 ∧
    site = some sNat ∧
    (L.entrySp.toNat : Int) + L.frameMode.bodySpDelta = (a.sp.toNat : Int) ∧
    (∀ r ∈ calleeSavedNoLr,
      match L.frameMode with
      | .frameless => readReg a r = readReg a0 r
      | .leafFrame _ =>
          if r == A64.Reg.fp then readReg a r = ρ.vars fpVarId
          else readReg a r = readReg a0 r) := by
  obtain ⟨hsteps, hwr, hrd, htk, hsLt, hsite, hspd, hcs⟩ :=
    checkMatchPair_trap_sound hOk haoEnd hioEnd ha hi
  have hspEval : a.sp = L.entrySp + BitVec.ofInt 64 L.frameMode.bodySpDelta := by
    rw [heq.2.1, isConstSpDelta_eval ρ ao.state.sp spVarId L.frameMode.bodySpDelta hspd, hsp0]
  have hspDelta : (L.entrySp.toNat : Int) + L.frameMode.bodySpDelta = (a.sp.toNat : Int) := by
    rw [hspEval]
    have hm := hLOk.2.2.2.2.2.2.2.2.2.2
    cases hfm : L.frameMode with
    | frameless =>
      simp only [FrameMode.bodySpDelta, FrameMode.totalSize, show (-(0 : Nat) : Int) = 0 from rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      omega
    | leafFrame locals =>
      rw [hfm] at hm
      have h16 := hm.2.2.2.2
      have hle4096 := hm.2.1
      have hspLt := L.entrySp.isLt
      simp only [FrameMode.bodySpDelta, FrameMode.totalSize]
      have hneg : L.entrySp + BitVec.ofInt 64 (-(16 + locals : Nat)) = L.entrySp - BitVec.ofNat 64 (16 + locals) := by
        rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
      rw [hneg, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hlt64 : 16 + locals < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt64]
      omega
  have hcsRes := checkCalleeSavedState_trap_sound hcs heq hregs0
  refine ⟨hsteps, hwr, hrd, htk, hsLt, hsite, hspDelta, ?_⟩
  intro r hr
  have ⟨hfl, hlf⟩ := hcsRes r hr
  cases hfm : L.frameMode with
  | frameless => exact hfl hfm
  | leafFrame locals => exact hlf locals hfm

theorem checkLeaf_sound_frameless_entry {cfg : CheckConfig} {M : Ir.Module} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} {cuts : List CutSpec}
    {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (hOk : checkLeaf cfg M c hint tenv f = .ok ())
    (hres : resolveCuts M c hint tenv f = .ok (.frameless, cuts))
    (hEntry : EntryRel M f L c args m0 a0) :
    ∃ (blocks : Array Ir.Block) (entryCut : CutSpec) (k : Nat) (a1 : A64.State),
      M.body? f = some blocks ∧
      cuts.head? = some entryCut ∧
      checkLeafBodyOps M blocks = .ok () ∧
      A64StepsUntil (fun _ => False) k a0 a1 ∧
      a1.pc = entryCut.pc ∧
      a1.sp = a0.sp ∧
      a1.gprs = a0.gprs ∧
      a1.mem = a0.mem ∧
      CodeLoaded c a1 ∧
      FrameMapped L a1 ∧
      MemAgree m0 a1 := by
  unfold checkLeaf at hOk
  rw [hres] at hOk
  dsimp only [Bind.bind, Except.bind] at hOk
  cases hbody : M.body? f with
  | none => rw [hbody] at hOk; cases hOk
  | some blocks =>
    rw [hbody] at hOk
    dsimp only [Bind.bind, Except.bind] at hOk
    cases hbodyOps : checkLeafBodyOps M blocks with
    | error e => rw [hbodyOps] at hOk; cases hOk
    | ok _ =>
      rw [hbodyOps] at hOk
      dsimp only [Bind.bind, Except.bind] at hOk
      cases hhead : cuts.head? with
      | none => rw [hhead] at hOk; cases hOk
      | some entryCut =>
        rw [hhead] at hOk
        dsimp only [Bind.bind, Except.bind] at hOk
        cases hpro : checkPrologue c .frameless entryCut with
        | error e => rw [hpro] at hOk; cases hOk
        | ok afterFramePc =>
          unfold checkPrologue at hpro
          cases hproFl : checkPrologueFrameless c entryCut.pc 16 c.base with
          | error e => rw [hproFl] at hpro; cases hpro
          | ok _ =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLOk, _, hCL0, _, hFM0, hAg0, hpc0, _, _⟩ := hEntry
            have hal0 : a0.pc.toNat % 4 = 0 := by
              rw [hpc0]; have := hLOk.2.1; rw [hLOk.1] at this; exact this
            rw [← hpc0] at hproFl
            obtain ⟨k, a1, hsteps, hpc1, hsp1, hgprs1, hmem1, _, hCL1, hFM1, hAg1⟩ :=
              checkPrologueFrameless_sound 16 a0 hproFl hal0 hCL0 hFM0 hAg0
            exact ⟨blocks, entryCut, k, a1, rfl, rfl, hbodyOps,
              hsteps, hpc1, hsp1, hgprs1, hmem1, hCL1, hFM1, hAg1⟩

theorem checkLeaf_sound_frameless_entry_any_hint {cfg : CheckConfig} {M : Ir.Module} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (hOk : checkLeaf cfg M c hint tenv f = .ok ())
    (hfl : hint.frameless = true)
    (hEntry : EntryRel M f L c args m0 a0) :
    ∃ (blocks : Array Ir.Block) (entryPc : BitVec 64) (k : Nat) (a1 : A64.State),
      M.body? f = some blocks ∧
      checkLeafBodyOps M blocks = .ok () ∧
      A64StepsUntil (fun _ => False) k a0 a1 ∧
      a1.pc = entryPc ∧
      a1.sp = a0.sp ∧
      a1.gprs = a0.gprs ∧
      a1.mem = a0.mem ∧
      CodeLoaded c a1 ∧
      FrameMapped L a1 ∧
      MemAgree m0 a1 := by
  have hres : ∃ cuts, resolveCuts M c hint tenv f = .ok (.frameless, cuts) := by
    have hok' := hOk
    unfold checkLeaf at hok'
    cases hr : resolveCuts M c hint tenv f with
    | error e => rw [hr] at hok'; cases hok'
    | ok p =>
      obtain ⟨fm, cuts⟩ := p
      have hfm : fm = .frameless := by
        have hgo := hr
        unfold resolveCuts at hgo
        cases hh : M.head? f with
        | none => rw [hh] at hgo; cases hgo
        | some hd =>
          rw [hh] at hgo
          cases hb : M.body? f with
          | none => rw [hb] at hgo; cases hgo
          | some bs =>
            rw [hb] at hgo
            simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hfl, ite_true] at hgo
            by_cases c1 : (!isLeafTarget M.tab.target) = true
            · rw [ite_eq_left c1] at hgo; cases hgo
            rw [ite_eq_right c1] at hgo
            by_cases c2 : hd.variadic = true
            · rw [ite_eq_left c2] at hgo; cases hgo
            rw [ite_eq_right c2] at hgo
            by_cases c3 : hd.altstack = true
            · rw [ite_eq_left c3] at hgo; cases hgo
            rw [ite_eq_right c3] at hgo
            by_cases c4 : (!hd.hasBody) = true
            · rw [ite_eq_left c4] at hgo; cases hgo
            rw [ite_eq_right c4] at hgo
            by_cases c5 : hd.params.length > 8
            · rw [ite_eq_left c5] at hgo; cases hgo
            rw [ite_eq_right c5] at hgo
            by_cases c6 : (!hd.params.all (isScalarTy M.tab.types)) = true
            · rw [ite_eq_left c6] at hgo; cases hgo
            rw [ite_eq_right c6] at hgo
            cases hret : hd.ret with
            | none =>
              rw [hret] at hgo; dsimp only at hgo
              cases hb0 : bs[0]? with
              | none => rw [hb0] at hgo; cases hgo
              | some b0 =>
                rw [hb0] at hgo; dsimp only at hgo
                by_cases c7 : (List.map Prod.snd b0.params != hd.params) = true
                · rw [ite_eq_left c7] at hgo; cases hgo
                rw [ite_eq_right c7] at hgo
                by_cases c8 : (!(Ir.slotLays M.tab.types b0).isEmpty) = true
                · rw [ite_eq_left c8] at hgo; cases hgo
                rw [ite_eq_right c8] at hgo
                by_cases crel : (!hint.relocs.isEmpty) = true
                · rw [ite_eq_left crel] at hgo
                  cases hrel : hint.relocs with
                  | cons _ _ => rw [hrel] at hgo; cases hgo
                  | nil =>
                    rw [hrel] at hgo
                    by_cases c9 : (!hint.probes.isEmpty) = true
                    · rw [ite_eq_left c9] at hgo; cases hgo
                    rw [ite_eq_right c9] at hgo
                    by_cases c10 : hint.altEntry.isSome = true
                    · rw [ite_eq_left c10] at hgo; cases hgo
                    rw [ite_eq_right c10] at hgo
                    by_cases c11 : ((c.base + BitVec.ofNat 64 hint.entryOff).toNat % 4 != 0) = true
                    · rw [ite_eq_left c11] at hgo; cases hgo
                    rw [ite_eq_right c11] at hgo
                    by_cases c12 : (!c.inBounds (c.base + BitVec.ofNat 64 hint.entryOff) 4) = true
                    · rw [ite_eq_left c12] at hgo; cases hgo
                    rw [ite_eq_right c12] at hgo
                    by_cases c13 : (decodeTrapStub c tenv (c.base + BitVec.ofNat 64 hint.entryOff)).isSome = true
                    · rw [ite_eq_left c13] at hgo; cases hgo
                    rw [ite_eq_right c13] at hgo
                    cases hfi : forIn (m := Except Refusal) [1:bs.size] _ _ with
                    | error _ => rw [hfi] at hgo; cases hgo
                    | ok _ => rw [hfi] at hgo; exact (Prod.mk.inj (Except.ok.inj hgo)).1.symm
                · rw [ite_eq_right crel] at hgo
                  by_cases c9 : (!hint.probes.isEmpty) = true
                  · rw [ite_eq_left c9] at hgo; cases hgo
                  rw [ite_eq_right c9] at hgo
                  by_cases c10 : hint.altEntry.isSome = true
                  · rw [ite_eq_left c10] at hgo; cases hgo
                  rw [ite_eq_right c10] at hgo
                  by_cases c11 : ((c.base + BitVec.ofNat 64 hint.entryOff).toNat % 4 != 0) = true
                  · rw [ite_eq_left c11] at hgo; cases hgo
                  rw [ite_eq_right c11] at hgo
                  by_cases c12 : (!c.inBounds (c.base + BitVec.ofNat 64 hint.entryOff) 4) = true
                  · rw [ite_eq_left c12] at hgo; cases hgo
                  rw [ite_eq_right c12] at hgo
                  by_cases c13 : (decodeTrapStub c tenv (c.base + BitVec.ofNat 64 hint.entryOff)).isSome = true
                  · rw [ite_eq_left c13] at hgo; cases hgo
                  rw [ite_eq_right c13] at hgo
                  cases hfi : forIn (m := Except Refusal) [1:bs.size] _ _ with
                  | error _ => rw [hfi] at hgo; cases hgo
                  | ok _ => rw [hfi] at hgo; exact (Prod.mk.inj (Except.ok.inj hgo)).1.symm
            | some rt =>
              rw [hret] at hgo; dsimp only at hgo
              by_cases cr : (!isScalarTy M.tab.types rt) = true
              · rw [ite_eq_left cr] at hgo; cases hgo
              rw [ite_eq_right cr] at hgo
              cases hb0 : bs[0]? with
              | none => rw [hb0] at hgo; cases hgo
              | some b0 =>
                rw [hb0] at hgo; dsimp only at hgo
                by_cases c7 : (List.map Prod.snd b0.params != hd.params) = true
                · rw [ite_eq_left c7] at hgo; cases hgo
                rw [ite_eq_right c7] at hgo
                by_cases c8 : (!(Ir.slotLays M.tab.types b0).isEmpty) = true
                · rw [ite_eq_left c8] at hgo; cases hgo
                rw [ite_eq_right c8] at hgo
                by_cases crel : (!hint.relocs.isEmpty) = true
                · rw [ite_eq_left crel] at hgo
                  cases hrel : hint.relocs with
                  | cons _ _ => rw [hrel] at hgo; cases hgo
                  | nil =>
                    rw [hrel] at hgo
                    by_cases c9 : (!hint.probes.isEmpty) = true
                    · rw [ite_eq_left c9] at hgo; cases hgo
                    rw [ite_eq_right c9] at hgo
                    by_cases c10 : hint.altEntry.isSome = true
                    · rw [ite_eq_left c10] at hgo; cases hgo
                    rw [ite_eq_right c10] at hgo
                    by_cases c11 : ((c.base + BitVec.ofNat 64 hint.entryOff).toNat % 4 != 0) = true
                    · rw [ite_eq_left c11] at hgo; cases hgo
                    rw [ite_eq_right c11] at hgo
                    by_cases c12 : (!c.inBounds (c.base + BitVec.ofNat 64 hint.entryOff) 4) = true
                    · rw [ite_eq_left c12] at hgo; cases hgo
                    rw [ite_eq_right c12] at hgo
                    by_cases c13 : (decodeTrapStub c tenv (c.base + BitVec.ofNat 64 hint.entryOff)).isSome = true
                    · rw [ite_eq_left c13] at hgo; cases hgo
                    rw [ite_eq_right c13] at hgo
                    cases hfi : forIn (m := Except Refusal) [1:bs.size] _ _ with
                    | error _ => rw [hfi] at hgo; cases hgo
                    | ok _ => rw [hfi] at hgo; exact (Prod.mk.inj (Except.ok.inj hgo)).1.symm
                · rw [ite_eq_right crel] at hgo
                  by_cases c9 : (!hint.probes.isEmpty) = true
                  · rw [ite_eq_left c9] at hgo; cases hgo
                  rw [ite_eq_right c9] at hgo
                  by_cases c10 : hint.altEntry.isSome = true
                  · rw [ite_eq_left c10] at hgo; cases hgo
                  rw [ite_eq_right c10] at hgo
                  by_cases c11 : ((c.base + BitVec.ofNat 64 hint.entryOff).toNat % 4 != 0) = true
                  · rw [ite_eq_left c11] at hgo; cases hgo
                  rw [ite_eq_right c11] at hgo
                  by_cases c12 : (!c.inBounds (c.base + BitVec.ofNat 64 hint.entryOff) 4) = true
                  · rw [ite_eq_left c12] at hgo; cases hgo
                  rw [ite_eq_right c12] at hgo
                  by_cases c13 : (decodeTrapStub c tenv (c.base + BitVec.ofNat 64 hint.entryOff)).isSome = true
                  · rw [ite_eq_left c13] at hgo; cases hgo
                  rw [ite_eq_right c13] at hgo
                  cases hfi : forIn (m := Except Refusal) [1:bs.size] _ _ with
                  | error _ => rw [hfi] at hgo; cases hgo
                  | ok _ => rw [hfi] at hgo; exact (Prod.mk.inj (Except.ok.inj hgo)).1.symm
      subst hfm
      exact ⟨cuts, rfl⟩
  obtain ⟨cuts, hres_ok⟩ := hres
  obtain ⟨blocks, entryCut, k, a1, hbody, _, hbodyOps, hsteps, hpc, hsp, hgprs, hmem, hCL, hFM, hAg⟩ :=
    checkLeaf_sound_frameless_entry hOk hres_ok hEntry
  exact ⟨blocks, entryCut.pc, k, a1, hbody, hbodyOps, hsteps, hpc, hsp, hgprs, hmem, hCL, hFM, hAg⟩

end A64Leaf
