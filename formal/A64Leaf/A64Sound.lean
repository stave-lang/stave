import A64Leaf.Check

set_option autoImplicit false

namespace A64Leaf

def applyByteAt (mem : BitVec 64 → Option (BitVec 8)) (addr : BitVec 64) (b : BitVec 8) :
    BitVec 64 → Option (BitVec 8) :=
  fun a => if a = addr then some b else mem a

def applyMemWrite (mem : BitVec 64 → Option (BitVec 8))
    (mw : A64.MemWidth) (addr val : BitVec 64) : BitVec 64 → Option (BitVec 8) :=
  match mw with
  | .b => applyByteAt mem addr (val.setWidth 8)
  | .h =>
    let v := val.setWidth 16
    applyByteAt (applyByteAt mem addr (v.setWidth 8)) (addr + 1#64) ((v >>> 8).setWidth 8)
  | .w =>
    let v := val.setWidth 32
    let m0 := applyByteAt mem addr (v.setWidth 8)
    let m1 := applyByteAt m0 (addr + 1#64) ((v >>> 8).setWidth 8)
    let m2 := applyByteAt m1 (addr + 2#64) ((v >>> 16).setWidth 8)
    applyByteAt m2 (addr + 3#64) ((v >>> 24).setWidth 8)
  | .x =>
    let lo := val.setWidth 32
    let hi := (val >>> 32).setWidth 32
    let m0 := applyByteAt mem addr (lo.setWidth 8)
    let m1 := applyByteAt m0 (addr + 1#64) ((lo >>> 8).setWidth 8)
    let m2 := applyByteAt m1 (addr + 2#64) ((lo >>> 16).setWidth 8)
    let m3 := applyByteAt m2 (addr + 3#64) ((lo >>> 24).setWidth 8)
    let m4 := applyByteAt m3 (addr + 4#64) (hi.setWidth 8)
    let m5 := applyByteAt m4 (addr + 5#64) ((hi >>> 8).setWidth 8)
    let m6 := applyByteAt m5 (addr + 6#64) ((hi >>> 16).setWidth 8)
    applyByteAt m6 (addr + 7#64) ((hi >>> 24).setWidth 8)

private theorem writeByte_fields (s : A64.State) (addr : BitVec 64) (b : BitVec 8) :
    (s.writeByte addr b).pc = s.pc ∧
    (s.writeByte addr b).sp = s.sp ∧
    (s.writeByte addr b).gprs = s.gprs ∧
    (s.writeByte addr b).nzcv = s.nzcv ∧
    (s.writeByte addr b).mem = applyByteAt s.mem addr b :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem add_assoc_small (addr : BitVec 64) (a b c : Nat) (h : a + b = c) :
    (addr + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = addr + BitVec.ofNat 64 c := by
  subst h
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem writeMem_mem_eq (s : A64.State) (mw : A64.MemWidth) (addr val : BitVec 64) :
    (A64.writeMem s mw addr val).mem = applyMemWrite s.mem mw addr val := by
  cases mw with
  | b => rfl
  | h => rfl
  | w => rfl
  | x =>
    simp only [A64.writeMem, A64.State.writeU64, A64.State.writeU32, A64.State.writeByte,
      applyMemWrite]
    have h5 : (addr + 4#64) + 1#64 = addr + 5#64 := add_assoc_small addr 4 1 5 rfl
    have h6 : (addr + 4#64) + 2#64 = addr + 6#64 := add_assoc_small addr 4 2 6 rfl
    have h7 : (addr + 4#64) + 3#64 = addr + 7#64 := add_assoc_small addr 4 3 7 rfl
    rw [h5, h6, h7]
    rfl

theorem writeMem_preserves_pc (s : A64.State) (mw : A64.MemWidth) (addr val : BitVec 64) :
    (A64.writeMem s mw addr val).pc = s.pc := by
  cases mw <;> simp [A64.writeMem, A64.State.writeU8, A64.State.writeU16, A64.State.writeU32,
    A64.State.writeU64, A64.State.writeByte]

theorem writeMem_preserves_sp (s : A64.State) (mw : A64.MemWidth) (addr val : BitVec 64) :
    (A64.writeMem s mw addr val).sp = s.sp := by
  cases mw <;> simp [A64.writeMem, A64.State.writeU8, A64.State.writeU16, A64.State.writeU32,
    A64.State.writeU64, A64.State.writeByte]

theorem writeMem_preserves_gprs (s : A64.State) (mw : A64.MemWidth) (addr val : BitVec 64) :
    (A64.writeMem s mw addr val).gprs = s.gprs := by
  cases mw <;> simp [A64.writeMem, A64.State.writeU8, A64.State.writeU16, A64.State.writeU32,
    A64.State.writeU64, A64.State.writeByte]

theorem writeMem_preserves_nzcv (s : A64.State) (mw : A64.MemWidth) (addr val : BitVec 64) :
    (A64.writeMem s mw addr val).nzcv = s.nzcv := by
  cases mw <;> simp [A64.writeMem, A64.State.writeU8, A64.State.writeU16, A64.State.writeU32,
    A64.State.writeU64, A64.State.writeByte]

theorem writeMem_mem_other (mem : BitVec 64 → Option (BitVec 8))
    (mw : A64.MemWidth) (addr val a : BitVec 64)
    (h : ∀ i : Nat, i < mw.bytes → a ≠ addr + BitVec.ofNat 64 i) :
    applyMemWrite mem mw addr val a = mem a := by
  cases mw with
  | b =>
    simp only [applyMemWrite, applyByteAt]
    have h0 := h 0 (by decide)
    simp only [BitVec.add_zero] at h0
    simp [h0]
  | h =>
    have h0 : a ≠ addr := by simpa using h 0 (by decide)
    have h1 : a ≠ addr + 1#64 := h 1 (by decide)
    simp [applyMemWrite, applyByteAt, h0, h1]
  | w =>
    have h0 : a ≠ addr := by simpa using h 0 (by decide)
    have h1 : a ≠ addr + 1#64 := h 1 (by decide)
    have h2 : a ≠ addr + 2#64 := h 2 (by decide)
    have h3 : a ≠ addr + 3#64 := h 3 (by decide)
    simp [applyMemWrite, applyByteAt, h0, h1, h2, h3]
  | x =>
    have h0 : a ≠ addr := by simpa using h 0 (by decide)
    have h1 : a ≠ addr + 1#64 := h 1 (by decide)
    have h2 : a ≠ addr + 2#64 := h 2 (by decide)
    have h3 : a ≠ addr + 3#64 := h 3 (by decide)
    have h4 : a ≠ addr + 4#64 := h 4 (by decide)
    have h5 : a ≠ addr + 5#64 := h 5 (by decide)
    have h6 : a ≠ addr + 6#64 := h 6 (by decide)
    have h7 : a ≠ addr + 7#64 := h 7 (by decide)
    simp [applyMemWrite, applyByteAt, h0, h1, h2, h3, h4, h5, h6, h7]

theorem eqState_readGpr (ρ : SymEnv) (s : SymState) (a : A64.State)
    (hg : ∀ i : Fin 31, a.gprs i = evalSymExpr ρ (s.regs i))
    (r : A64.Reg) (wd : A64.Width) :
    a.readGpr r wd = evalSymExpr ρ (s.readGpr r wd) := by
  unfold A64.State.readGpr SymState.readGpr
  split
  · rename_i h
    cases wd <;> simp [A64.State.maskWidth, evalSymExpr, evalSymUn, zextBv, hg ⟨r.toNat, h⟩]
  · rfl

theorem eqState_readGprSp (ρ : SymEnv) (s : SymState) (a : A64.State)
    (hsp : a.sp = evalSymExpr ρ s.sp)
    (hg : ∀ i : Fin 31, a.gprs i = evalSymExpr ρ (s.regs i))
    (r : A64.Reg) (wd : A64.Width) :
    a.readGprSp r wd = evalSymExpr ρ (s.readGprSp r wd) := by
  unfold A64.State.readGprSp SymState.readGprSp
  split
  · rename_i h
    cases wd <;> simp [A64.State.maskWidth, evalSymExpr, evalSymUn, zextBv, hg ⟨r.toNat, h⟩]
  · cases wd <;> simp [A64.State.maskWidth, evalSymExpr, evalSymUn, zextBv, hsp]

theorem writeGpr_gprs_eq (ρ : SymEnv) (s : SymState) (a : A64.State)
    (hg : ∀ i : Fin 31, a.gprs i = evalSymExpr ρ (s.regs i))
    (r : A64.Reg) (wd : A64.Width) (ve : SymExpr) (va : BitVec 64)
    (hv : va = evalSymExpr ρ ve) :
    ∀ i : Fin 31, (a.writeGpr r wd va).gprs i = evalSymExpr ρ ((s.writeGpr r wd ve).regs i) := by
  intro i
  unfold A64.State.writeGpr SymState.writeGpr
  split
  · by_cases hi : i.val = r.toNat
    · cases wd <;> simp [hi, A64.State.maskWidth, evalSymExpr, evalSymUn, zextBv, hv]
    · simp [hi, hg i]
  · exact hg i

theorem writeGprSp_gprs_eq (ρ : SymEnv) (s : SymState) (a : A64.State)
    (hg : ∀ i : Fin 31, a.gprs i = evalSymExpr ρ (s.regs i))
    (r : A64.Reg) (wd : A64.Width) (ve : SymExpr) (va : BitVec 64)
    (hv : va = evalSymExpr ρ ve) :
    ∀ i : Fin 31, (a.writeGprSp r wd va).gprs i = evalSymExpr ρ ((s.writeGprSp r wd ve).regs i) := by
  intro i
  unfold A64.State.writeGprSp SymState.writeGprSp
  split
  · by_cases hi : i.val = r.toNat
    · cases wd <;> simp [hi, A64.State.maskWidth, evalSymExpr, evalSymUn, zextBv, hv]
    · simp [hi, hg i]
  · exact hg i

theorem writeGprSp_sp_eq (ρ : SymEnv) (s : SymState) (a : A64.State)
    (hsp : a.sp = evalSymExpr ρ s.sp)
    (r : A64.Reg) (wd : A64.Width) (ve : SymExpr) (va : BitVec 64)
    (hv : va = evalSymExpr ρ ve) :
    (a.writeGprSp r wd va).sp = evalSymExpr ρ (s.writeGprSp r wd ve).sp := by
  unfold A64.State.writeGprSp SymState.writeGprSp
  split
  · exact hsp
  · cases wd <;> simp [A64.State.maskWidth, evalSymExpr, evalSymUn, zextBv, hv]

theorem eval_add_flags_w (ρ : SymEnv) (a b : SymExpr) :
    let x := (evalSymExpr ρ a).setWidth 32
    let y := (evalSymExpr ρ b).setWidth 32
    let r : BitVec 32 := BitVec.ofNat 32 (x.toNat + y.toNat)
    ({ n := r.msb, z := r == 0#32, c := r.toNat != x.toNat + y.toNat, v := r.toInt != x.toInt + y.toInt } : A64.Nzcv) =
      evalSymFlags ρ (mkAddFlags .w a b) := by
  dsimp only [mkAddFlags, evalSymFlags, evalSymCond, evalSymCmp, evalAddOv, evalAddCarry, evalSymExpr, evalSymBin, A64.State.maskWidth, A64.Width.bits]
  have hsum : BitVec.ofNat 32 (((evalSymExpr ρ a).setWidth 32).toNat + ((evalSymExpr ρ b).setWidth 32).toNat) =
      (evalSymExpr ρ a).setWidth 32 + (evalSymExpr ρ b).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_add]
  have h32 : (BitVec.setWidth 64 (BitVec.setWidth 32 (((evalSymExpr ρ a).setWidth 32).setWidth 64 + ((evalSymExpr ρ b).setWidth 32).setWidth 64))).setWidth 32 =
      (evalSymExpr ρ a).setWidth 32 + (evalSymExpr ρ b).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_add]
  rw [hsum, h32]
  simp only [show (32 - 1 : Nat) = 31 from rfl, BitVec.msb_eq_getLsbD_last]
  rfl

theorem eval_add_flags_x (ρ : SymEnv) (a b : SymExpr) :
    let x := evalSymExpr ρ a
    let y := evalSymExpr ρ b
    let r : BitVec 64 := BitVec.ofNat 64 (x.toNat + y.toNat)
    ({ n := r.msb, z := r == 0#64, c := r.toNat != x.toNat + y.toNat, v := r.toInt != x.toInt + y.toInt } : A64.Nzcv) =
      evalSymFlags ρ (mkAddFlags .x a b) := by
  dsimp only [mkAddFlags, evalSymFlags, evalSymCond, evalSymCmp, evalAddOv, evalAddCarry, evalSymExpr, evalSymBin, A64.State.maskWidth, A64.Width.bits]
  have hsum : BitVec.ofNat 64 ((evalSymExpr ρ a).toNat + (evalSymExpr ρ b).toNat) =
      evalSymExpr ρ a + evalSymExpr ρ b := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_add]
  rw [hsum]
  simp only [show (64 - 1 : Nat) = 63 from rfl, BitVec.msb_eq_getLsbD_last]

private theorem sub_add_not_eq_32 (x y : BitVec 32) :
    BitVec.ofNat 32 (x.toNat + (~~~y).toNat + 1) = x - y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not]
  have := x.isLt; have := y.isLt
  omega

private theorem sub_add_not_eq_64 (x y : BitVec 64) :
    BitVec.ofNat 64 (x.toNat + (~~~y).toNat + 1) = x - y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not]
  have := x.isLt; have := y.isLt
  omega

private theorem sub_carry_eq_32 (x y : BitVec 32) :
    ((x - y).toNat != x.toNat + (~~~y).toNat + 1) = decide (y.toNat ≤ x.toNat) := by
  rw [BitVec.toNat_sub, BitVec.toNat_not]
  have := x.isLt; have := y.isLt
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, decide_eq_true_eq]
  omega

private theorem sub_carry_eq_64 (x y : BitVec 64) :
    ((x - y).toNat != x.toNat + (~~~y).toNat + 1) = decide (y.toNat ≤ x.toNat) := by
  rw [BitVec.toNat_sub, BitVec.toNat_not]
  have := x.isLt; have := y.isLt
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, decide_eq_true_eq]
  omega

private theorem bv_toInt_not_32 (y : BitVec 32) :
    (~~~y).toInt = -y.toInt - 1 := by
  have hy := y.isLt
  have h1 : (~~~y).toNat + y.toNat = 2^32 - 1 := by
    rw [BitVec.toNat_not]; omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> omega

private theorem bv_toInt_not_64 (y : BitVec 64) :
    (~~~y).toInt = -y.toInt - 1 := by
  have hy := y.isLt
  have h1 : (~~~y).toNat + y.toNat = 2^64 - 1 := by
    rw [BitVec.toNat_not]; omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> omega

private theorem sub_ov_eq_32 (x y : BitVec 32) :
    ((x - y).toInt != x.toInt + (~~~y).toInt + 1) = ((x - y).toInt != x.toInt - y.toInt) := by
  rw [bv_toInt_not_32]
  have : x.toInt + (-y.toInt - 1) + 1 = x.toInt - y.toInt := by omega
  rw [this]

private theorem sub_ov_eq_64 (x y : BitVec 64) :
    ((x - y).toInt != x.toInt + (~~~y).toInt + 1) = ((x - y).toInt != x.toInt - y.toInt) := by
  rw [bv_toInt_not_64]
  have : x.toInt + (-y.toInt - 1) + 1 = x.toInt - y.toInt := by omega
  rw [this]

theorem eval_sub_flags_w (ρ : SymEnv) (a b : SymExpr) :
    let x := (evalSymExpr ρ a).setWidth 32
    let nb := (~~~(evalSymExpr ρ b)).setWidth 32
    let r : BitVec 32 := BitVec.ofNat 32 (x.toNat + nb.toNat + 1)
    ({ n := r.msb, z := r == 0#32, c := r.toNat != x.toNat + nb.toNat + 1, v := r.toInt != x.toInt + nb.toInt + 1 } : A64.Nzcv) =
      evalSymFlags ρ (mkSubFlags .w a b) := by
  dsimp only [mkSubFlags, evalSymFlags, evalSymCond, evalSymCmp, evalSubOv, evalSubNoBorrow, evalSymExpr, evalSymBin, A64.State.maskWidth, A64.Width.bits]
  have hnb : (~~~(evalSymExpr ρ b)).setWidth 32 = ~~~((evalSymExpr ρ b).setWidth 32) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  rw [hnb, sub_add_not_eq_32]
  have h32 : (BitVec.setWidth 64 (BitVec.setWidth 32 (((evalSymExpr ρ a).setWidth 32).setWidth 64 - ((evalSymExpr ρ b).setWidth 32).setWidth 64))).setWidth 32 =
      (evalSymExpr ρ a).setWidth 32 - (evalSymExpr ρ b).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_sub]
    omega
  rw [h32, sub_carry_eq_32, sub_ov_eq_32]
  simp only [show (32 - 1 : Nat) = 31 from rfl, BitVec.msb_eq_getLsbD_last]
  rfl

theorem eval_sub_flags_x (ρ : SymEnv) (a b : SymExpr) :
    let x := evalSymExpr ρ a
    let y := evalSymExpr ρ b
    let nb := ~~~y
    let r : BitVec 64 := BitVec.ofNat 64 (x.toNat + nb.toNat + 1)
    ({ n := r.msb, z := r == 0#64, c := r.toNat != x.toNat + nb.toNat + 1, v := r.toInt != x.toInt + nb.toInt + 1 } : A64.Nzcv) =
      evalSymFlags ρ (mkSubFlags .x a b) := by
  dsimp only [mkSubFlags, evalSymFlags, evalSymCond, evalSymCmp, evalSubOv, evalSubNoBorrow, evalSymExpr, evalSymBin, A64.State.maskWidth, A64.Width.bits]
  rw [sub_add_not_eq_64, sub_carry_eq_64, sub_ov_eq_64]
  simp only [show (64 - 1 : Nat) = 63 from rfl, BitVec.msb_eq_getLsbD_last]

theorem eval_a64ShiftExpr (ρ : SymEnv) (wd : A64.Width) (kind : A64.ShiftKind) (v : SymExpr) (amt : Nat) :
    evalSymExpr ρ (a64ShiftExpr wd kind v amt) =
      match wd with
      | .w =>
        let x := (evalSymExpr ρ v).setWidth 32
        let k := amt % 32
        (match kind with
          | .lsl => x <<< k
          | .lsr => x >>> k
          | .asr => x.sshiftRight k
          | .ror => if k == 0 then x else (x >>> k) ||| (x <<< (32 - k))).setWidth 64
      | .x =>
        let x := evalSymExpr ρ v
        let k := amt % 64
        match kind with
        | .lsl => x <<< k
        | .lsr => x >>> k
        | .asr => x.sshiftRight k
        | .ror => if k == 0 then x else (x >>> k) ||| (x <<< (64 - k)) := by
  unfold a64ShiftExpr
  cases wd
  · dsimp only
    by_cases hk : amt % 32 = 0
    · simp only [hk, beq_self_eq_true, ite_true, evalSymExpr, evalSymUn, zextBv, A64.State.maskWidth]
      cases kind <;> apply BitVec.eq_of_toNat_eq <;> simp [BitVec.toNat_setWidth]
    · have hne : (amt % 32 == 0) = false := beq_false_of_ne hk
      simp only [hne, Bool.false_eq_true, ite_false]
      cases kind <;> simp [evalSymExpr, evalSymBin, A64.State.maskWidth, hne]
  · dsimp only
    by_cases hk : amt % 64 = 0
    · simp only [hk, beq_self_eq_true, ite_true]
      cases kind <;> apply BitVec.eq_of_toNat_eq <;> simp
    · have hne : (amt % 64 == 0) = false := beq_false_of_ne hk
      simp only [hne, Bool.false_eq_true, ite_false]
      cases kind <;> simp [evalSymExpr, evalSymBin, A64.State.maskWidth, hne]

theorem eval_a64ExtExpr (ρ : SymEnv) (v : SymExpr) (ext : A64.ExtendKind) (sh : Nat) :
    evalSymExpr ρ (a64ExtExpr v ext sh) =
      ((match ext with
        | .uxtb => ((evalSymExpr ρ v).setWidth 8).setWidth 64
        | .uxth => ((evalSymExpr ρ v).setWidth 16).setWidth 64
        | .uxtw => ((evalSymExpr ρ v).setWidth 32).setWidth 64
        | .uxtx => evalSymExpr ρ v
        | .sxtb => ((evalSymExpr ρ v).setWidth 8).signExtend 64
        | .sxth => ((evalSymExpr ρ v).setWidth 16).signExtend 64
        | .sxtw => ((evalSymExpr ρ v).setWidth 32).signExtend 64
        | .sxtx => evalSymExpr ρ v) : BitVec 64) <<< (sh % 64) := by
  unfold a64ExtExpr
  by_cases hs : sh = 0
  · subst hs; cases ext <;> simp [evalSymExpr, evalSymUn, zextBv, sextBv, A64.State.maskWidth]
  · have hne : (sh == 0) = false := beq_false_of_ne hs
    cases ext <;> simp [hne, evalSymExpr, evalSymBin, evalSymUn, zextBv, sextBv, A64.State.maskWidth]

theorem eval_evalBitOpSym (ρ : SymEnv) (op : A64.BitOp) (wd : A64.Width) (v e : SymExpr)
    (h : evalBitOpSym op wd v = some e) :
    (op, wd) ≠ (.rev64, .w) ∧ op ≠ .rbit ∧ op ≠ .clz ∧
    evalSymExpr ρ e = evalSymUn (match op with
      | .rev16 => .rev16 | .rev32 => .rev32 | .rev64 => .rev64 | .rbit => .rbit | .clz => .clz) wd (evalSymExpr ρ v) := by
  cases op <;> cases wd <;> simp [evalBitOpSym] at h
  all_goals subst h; refine ⟨by decide, by decide, by decide, rfl⟩

private theorem maskWidth_w_not (v : BitVec 64) :
    A64.State.maskWidth .w (~~~A64.State.maskWidth .w v) = A64.State.maskWidth .w (~~~v) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [A64.State.maskWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  by_cases h : i < 32 <;> simp [h, hi]

theorem eval_evalLogicSym_val (ρ : SymEnv) (op : A64.LogicOp) (wd : A64.Width) (a b : SymExpr) :
    let va := evalSymExpr ρ a
    let vb := evalSymExpr ρ b
    let raw := match op with
      | .and_ | .ands => va &&& vb
      | .orr => va ||| vb
      | .eor => va ^^^ vb
      | .bic | .bics => va &&& ~~~vb
      | .orn => va ||| ~~~vb
      | .eon => va ^^^ ~~~vb
    evalSymExpr ρ (evalLogicSym op wd a b).1 = A64.State.maskWidth wd raw := by
  cases op <;> cases wd <;>
    simp only [evalLogicSym, evalSymExpr, evalSymBin, evalSymUn, A64.State.maskWidth]
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    by_cases h : i < 32 <;> simp [h, hi]

theorem eval_evalLogicSym_flags (ρ : SymEnv) (op : A64.LogicOp) (wd : A64.Width) (a b : SymExpr) :
    let va := evalSymExpr ρ a
    let vb := evalSymExpr ρ b
    let raw := match op with
      | .and_ | .ands => va &&& vb
      | .orr => va ||| vb
      | .eor => va ^^^ vb
      | .bic | .bics => va &&& ~~~vb
      | .orn => va ||| ~~~vb
      | .eon => va ^^^ ~~~vb
    let masked := A64.State.maskWidth wd raw
    (evalLogicSym op wd a b).2.map (evalSymFlags ρ) =
      if op.setsFlags then
        some { n := match wd with | .w => (masked.setWidth 32).msb | .x => masked.msb
               z := masked == 0#64
               c := false
               v := false }
      else none := by
  cases op <;> cases wd <;>
    simp only [evalLogicSym, A64.LogicOp.setsFlags, Option.map_none, Option.map_some,
      Bool.false_eq_true, ite_false, ite_true]
  all_goals first
    | rfl
    | (simp only [mkLogicFlags, evalSymFlags, evalSymCond, evalSymCmp, A64.Width.bits]
       have hmk : ∀ (n1 n2 z1 z2 : Bool), n1 = n2 → z1 = z2 →
           (some { n := n1, z := z1, c := false, v := false } : Option A64.Nzcv) =
             some { n := n2, z := z2, c := false, v := false } := by
         rintro n _ z _ rfl rfl; rfl
       apply hmk
       · simp [evalSymExpr, evalSymBin, evalSymUn, A64.State.maskWidth, BitVec.msb_eq_getLsbD_last]
       · simp only [evalSymExpr, evalSymBin, evalSymUn, A64.State.maskWidth]
         rw [Bool.eq_iff_iff]
         simp only [beq_iff_eq]
         constructor
         · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
           have := congrArg (fun x => x.getLsbD i) h
           simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at this ⊢
           by_cases hlt : i < 32 <;> simp_all <;> omega
         · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
           have := congrArg (fun x => x.getLsbD i) h
           simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at this ⊢
           by_cases hlt : i < 32 <;> simp_all <;> omega)

end A64Leaf
