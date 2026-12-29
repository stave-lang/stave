import A64Run.ValSound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def ValOk (ρ : Env) (s : State) (i : Instr) (v : VI) : Prop :=
  ∀ raw, ∃ nz, execInstr s raw i = .next (done s v (v.r.ev ρ v.w) nz) ∧ FlOk ρ s v nz

theorem valOk_keep {ρ : Env} {s : State} {i : Instr} {rd : Reg} {w : Width} {r : Rhs} (x : BitVec 64)
    (h : ∀ raw, execInstr s raw i = .next (advance (s.writeGpr rd w x))) (hx : State.maskWidth w x = zx w (r.ev ρ w)) :
    ValOk ρ s i ⟨rd, w, r, .keep⟩ :=
  fun raw => ⟨s.nzcv, by rw [h raw, done_keep s rd w r _ x hx], rfl⟩

theorem match_nz (o : Option Nzcv) (s : State) :
    (match o with | some f => s.setNzcv f | none => s) = match o with | some f => s.setNzcv f | none => s := rfl

theorem of64_read (s : State) (r : Reg) (w : Width) : of64 w (s.readGpr r w) = of64 w (gpr s r.toNat) := by
  rw [readGpr_eq, of64_zx]

theorem getLsbD_big {n : Nat} (m : Nat) (h : m < 2 ^ 32) (i : Nat) (hi : 32 ≤ i) : (BitVec.ofNat n m).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi)), Bool.and_false]

theorem valI_movWide {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {op : MoveWideOp} {w : Width} {rd : Reg} {imm : BitVec 16} {hw : BitVec 2} {v : VI}
    (h : valI st (.movWide op w rd imm hw) = some v) : ValOk ρ s (.movWide op w rd imm hw) v := by
  cases op with
  | movz =>
    cases h
    refine valOk_keep _ (fun _ => rfl) ?_
    dsimp only
    rw [maskWidth_eq, maskWidth_eq, of64_zx]
    show _ = zx w (BitVec.ofNat w.bits _)
    rw [lit_toNat, of64_zx]
  | movn =>
    cases h
    refine valOk_keep _ (fun _ => rfl) ?_
    dsimp only
    rw [maskWidth_eq, maskWidth_eq, of64_zx]
    show _ = zx w (BitVec.ofNat w.bits _)
    rw [lit_toNat, of64_zx]
  | movk =>
    simp only [valI, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    refine valOk_keep _ (fun _ => rfl) ?_
    dsimp only
    rw [rdE_ok hr ha]
    show _ = zx w ((a.ev ρ w &&& BitVec.ofNat w.bits _) ||| BitVec.ofNat w.bits _)
    rw [lit_toNat, lit_toNat, maskWidth_eq, maskWidth_eq, of64_zx, of64_or, of64_and, of64_zx]

theorem valI_addSubImm {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {op : AddSubOp} {w : Width} {rd rn : Reg} {imm : BitVec 12} {sh : Bool} {v : VI}
    (h : valI st (.addSubImm op w rd rn imm sh) = some v) : ValOk ρ s (.addSubImm op w rd rn imm sh) v := by
  simp only [valI] at h
  split at h
  · cases h
  · rename_i hc
    simp only [not_or, not_and] at hc
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    intro raw
    have hb (b : BitVec 64) (hlt : b.toNat < 2 ^ 32) : b = zx w ((E.lit b.toNat).ev ρ w) := by
      apply BitVec.eq_of_toNat_eq
      rw [zx_toNat]
      show _ = (BitVec.ofNat w.bits b.toNat).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      cases w
      · exact hlt
      · exact b.isLt
    have hlt : (if sh = true then imm.setWidth 64 <<< 12 else imm.setWidth 64 : BitVec 64).toNat < 2 ^ 32 := by
      have := imm.isLt
      split
      · simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
        omega
      · simp only [BitVec.toNat_setWidth]
        omega
    obtain ⟨nz, h1, h2⟩ := addSub_ok (s := s) op w _ _ a _ (rdE_ok hr ha) (hb _ hlt) rd
    refine ⟨nz, ?_, h2⟩
    refine Eq.trans ?_ (congrArg StepOut.next h1)
    show StepOut.next (advance (match (evalAddSub op w (s.readGprSp rn w) _).2 with
      | some f => (if op.setsFlags = true then _ else _ : State).setNzcv f
      | none => (if op.setsFlags = true then _ else _ : State))) = _
    rw [readGprSp_eq s rn w hc.1]
    cases hf : op.setsFlags
    · rw [writeGprSp_eq _ _ _ _ (fun c => hc.2 c hf)]
      rfl
    · rfl

theorem valI_addSubReg {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {op : AddSubOp} {w : Width} {rd rn rm : Reg} {sh : ShiftKind} {k : BitVec 6} {v : VI}
    (h : valI st (.addSubReg op w rd rn rm sh k) = some v) : ValOk ρ s (.addSubReg op w rd rn rm sh k) v := by
  simp only [valI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  intro raw
  have hb' : (priv_step% applyShift) w sh (s.readGpr rm w) k.toNat = zx w ((shE w sh b k.toNat).ev ρ w) := by
    rw [rdE_ok hr hb, shift_eq, shE_ev]
  obtain ⟨nz, h1, h2⟩ := addSub_ok (s := s) op w _ _ a _ (rdE_ok hr ha) hb' rd
  exact ⟨nz, Eq.trans rfl (congrArg StepOut.next h1), h2⟩

theorem valI_addSubExt {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {op : AddSubOp} {w : Width} {rd rn rm : Reg} {x : ExtendKind} {k : BitVec 3} {v : VI}
    (h : valI st (.addSubExt op w rd rn rm x k) = some v) : ValOk ρ s (.addSubExt op w rd rn rm x k) v := by
  cases w
  · cases h
  simp only [valI] at h
  split at h
  · cases h
  · rename_i hc
    simp only [not_or, not_and] at hc
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    intro raw
    obtain ⟨nz, h1, h2⟩ := addSub_ok (s := s) op .x _ _ a b (rdE_ok hr ha) (ext_ok hr hb) rd
    refine ⟨nz, ?_, h2⟩
    refine Eq.trans ?_ (congrArg StepOut.next h1)
    show StepOut.next (advance (match (evalAddSub op .x (s.readGprSp rn .x) _).2 with
      | some f => (if op.setsFlags = true then _ else _ : State).setNzcv f
      | none => (if op.setsFlags = true then _ else _ : State))) = _
    rw [readGprSp_eq s rn .x hc.1]
    cases hf : op.setsFlags
    · rw [writeGprSp_eq _ _ _ _ (fun c => hc.2 c hf)]
      rfl
    · rfl

theorem valI_logicImm {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {op : LogicOp} {w : Width} {rd rn : Reg} {n : BitVec 1} {immr imms : BitVec 6} {v : VI}
    (h : valI st (.logicImm op w rd rn n immr imms) = some v) : ValOk ρ s (.logicImm op w rd rn n immr imms) v := by
  simp only [valI] at h
  split at h
  · cases h
  · rename_i hc
    simp only [not_and] at hc
    split at h
    · cases h
    · rename_i m t hm
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      intro raw
      have hv : logRaw op (of64 w (s.readGpr rn w)) (of64 w m) =
          (logicE op a (.lit (State.maskWidth w m).toNat)).ev ρ w := by
        rw [logicE_ev]
        show _ = logRaw op _ (BitVec.ofNat w.bits _)
        rw [lit_mask]
        rcases lowE_ok hr ha with h1 | ⟨h1, h2, h3⟩
        · rw [h1, of64_zx]
        · subst h2
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
          have h4 (x : BitVec 64) (h3 : ∀ i, i < 32 → (s.readGpr rn .x).getLsbD i = x.getLsbD i) :
              s.readGpr rn .x &&& m = x &&& m := by
            apply BitVec.eq_of_getLsbD_eq
            intro i hi
            rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
            by_cases h5 : i < 32
            · rw [h3 i h5]
            · have h6 : m.getLsbD i = false := by
                have := getLsbD_big (n := 64) m.toNat h1.2 i (by omega)
                rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
              rw [h6, Bool.and_false, Bool.and_false]
          rcases h1.1 with rfl | rfl <;> exact h4 _ h3
      obtain ⟨nz, h1, h2⟩ := logic_ok (s := s) op w (s.readGpr rn w) m _ hv rd
      refine ⟨nz, ?_, h2⟩
      refine Eq.trans ?_ (congrArg StepOut.next h1)
      show (match decodeBitMasks n imms immr true w with
        | none => _
        | some (wmask, _) => _) = _
      rw [hm]
      show StepOut.next (advance (match ((priv_step% evalLogic) op w (s.readGpr rn w) m).2 with
        | some f => (if op.setsFlags = true then _ else _ : State).setNzcv f
        | none => (if op.setsFlags = true then _ else _ : State))) = _
      cases hf : op.setsFlags
      · rw [writeGprSp_eq _ _ _ _ (fun c => hc c hf)]
        rfl
      · rfl

theorem valI_logicReg {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {op : LogicOp} {w : Width} {rd rn rm : Reg} {sh : ShiftKind} {k : BitVec 6} {v : VI}
    (h : valI st (.logicReg op w rd rn rm sh k) = some v) : ValOk ρ s (.logicReg op w rd rn rm sh k) v := by
  simp only [valI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  intro raw
  have hb' : (priv_step% applyShift) w sh (s.readGpr rm w) k.toNat = zx w ((shE w sh b k.toNat).ev ρ w) := by
    rw [rdE_ok hr hb, shift_eq, shE_ev]
  have hv : logRaw op (of64 w (s.readGpr rn w)) (of64 w ((priv_step% applyShift) w sh (s.readGpr rm w) k.toNat)) =
      (logicE op a (shE w sh b k.toNat)).ev ρ w := by
    rw [hb', rdE_ok hr ha, of64_zx, of64_zx, logicE_ev]
  obtain ⟨nz, h1, h2⟩ := logic_ok (s := s) op w _ _ _ hv rd
  exact ⟨nz, Eq.trans rfl (congrArg StepOut.next h1), h2⟩

theorem valI_shiftReg {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {op : ShiftKind} {w : Width} {rd rn rm : Reg} {v : VI}
    (h : valI st (.shiftReg op w rd rn rm) = some v) : ValOk ρ s (.shiftReg op w rd rn rm) v := by
  simp only [valI, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, h⟩ := h
  have hk : (s.readGpr rm w).toNat % w.bits = (b.ev ρ w).toNat % w.bits := by
    rcases lowE_ok hr hb with h1 | ⟨_, h2, h3⟩
    · rw [h1, zx_toNat]
    · subst h2
      have h4 : (s.readGpr rm .x).setWidth 6 = (b.ev ρ .x).setWidth 6 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, h3 i (by omega)]
      have h5 := congrArg BitVec.toNat h4
      simp only [BitVec.toNat_setWidth] at h5
      exact h5
  obtain ⟨h1, h2, h3⟩ := shift_var w (a.ev ρ w) (s.readGpr rm w).toNat
  rw [← rdE_ok hr ha, hk] at h1 h2 h3
  cases op with
  | lsl => cases h; exact valOk_keep _ (fun _ => rfl) ((congrArg _ h1).trans (mask_zx _ _))
  | lsr => cases h; exact valOk_keep _ (fun _ => rfl) ((congrArg _ h2).trans (mask_zx _ _))
  | asr => cases h; exact valOk_keep _ (fun _ => rfl) ((congrArg _ h3).trans (mask_zx _ _))
  | ror =>
    cases h
    refine valOk_keep _ (fun _ => rfl) ?_
    have h4 := shift_eq w .ror (a.ev ρ w) (s.readGpr rm w).toNat
    rw [← rdE_ok hr ha, hk] at h4
    exact (congrArg _ h4).trans (mask_zx _ _)

theorem valI_bitOp {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {op : BitOp} {w : Width} {rd rn : Reg} {v : VI}
    (h : valI st (.bitOp op w rd rn) = some v) : ValOk ρ s (.bitOp op w rd rn) v := by
  simp only [valI] at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hc
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    refine valOk_keep (evalBitOp op w (s.readGpr rn w)) (fun raw => ?_) ?_
    · unfold execInstr
      cases op <;> cases w <;> first | rfl | exact absurd rfl (hc rfl)
    · rw [rdE_ok hr ha, maskWidth_eq]
      cases w <;> rfl

theorem valI_mul {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {i : Instr} {v : VI} (h : valI st i = some v)
    (hi : (∃ w rd rn rm ra, i = .madd w rd rn rm ra ∨ i = .msub w rd rn rm ra) ∨
      (∃ rd rn rm ra, i = .umaddl rd rn rm ra ∨ i = .umsubl rd rn rm ra)) : ValOk ρ s i v := by
  rcases hi with ⟨w, rd, rn, rm, ra, rfl | rfl⟩ | ⟨rd, rn, rm, ra, rfl | rfl⟩
  · simp only [valI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
    refine valOk_keep _ (fun _ => rfl) ?_
    rw [rdE_ok hr ha, rdE_ok hr hb, rdE_ok hr hc, maskWidth_eq, maskWidth_eq, of64_zx, of64_add, of64_mul, of64_zx, of64_zx, of64_zx]
    rfl
  · simp only [valI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
    refine valOk_keep _ (fun _ => rfl) ?_
    rw [rdE_ok hr ha, rdE_ok hr hb, rdE_ok hr hc, maskWidth_eq, maskWidth_eq, of64_zx, of64_sub, of64_mul, of64_zx, of64_zx, of64_zx]
    rfl
  · simp only [valI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
    refine valOk_keep _ (fun _ => rfl) ?_
    rw [rdE_ok hr ha, rdE_ok hr hb, rdE_ok hr hc]
    show zx .x (c.ev ρ .x) + ((of64 .w (zx .w (a.ev ρ .w))).setWidth 64) * ((of64 .w (zx .w (b.ev ρ .w))).setWidth 64) =
      c.ev ρ .x + a.mkLow.ev ρ .x * b.mkLow.ev ρ .x
    rw [of64_zx, of64_zx, mkLow_ev, mkLow_ev]
    rfl
  · simp only [valI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
    refine valOk_keep _ (fun _ => rfl) ?_
    rw [rdE_ok hr ha, rdE_ok hr hb, rdE_ok hr hc]
    show zx .x (c.ev ρ .x) - ((of64 .w (zx .w (a.ev ρ .w))).setWidth 64) * ((of64 .w (zx .w (b.ev ρ .w))).setWidth 64) =
      c.ev ρ .x - a.mkLow.ev ρ .x * b.mkLow.ev ρ .x
    rw [of64_zx, of64_zx, mkLow_ev, mkLow_ev]
    rfl

theorem valI_muldiv {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {i : Instr} {v : VI} (h : valI st i = some v)
    (hi : (∃ rd rn rm, i = .umulh rd rn rm ∨ i = .smulh rd rn rm) ∨
      (∃ w rd rn rm, i = .udiv w rd rn rm ∨ i = .sdiv w rd rn rm)) : ValOk ρ s i v := by
  rcases hi with ⟨rd, rn, rm, rfl | rfl⟩ | ⟨w, rd, rn, rm, rfl | rfl⟩
  · simp only [valI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    refine valOk_keep _ (fun _ => rfl) ?_
    rw [rdE_ok hr ha, rdE_ok hr hb]
    rfl
  · simp only [valI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    refine valOk_keep _ (fun _ => rfl) ?_
    rw [rdE_ok hr ha, rdE_ok hr hb]
    rfl
  · simp only [valI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    refine valOk_keep _ (fun _ => rfl) ?_
    rw [rdE_ok hr ha, rdE_ok hr hb, udiv_eq, mask_zx]
    rfl
  · simp only [valI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    refine valOk_keep _ (fun _ => rfl) ?_
    rw [rdE_ok hr ha, rdE_ok hr hb, sdiv_eq, mask_zx]
    rfl

theorem valI_condSel {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    (hf : FlagsOk ρ st.fl s) {op : CondSelOp} {w : Width} {rd rn rm : Reg} {c : Cond} {v : VI}
    (h : valI st (.condSel op w rd rn rm c) = some v) : ValOk ρ s (.condSel op w rd rn rm c) v := by
  simp only [valI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, g, hg, rfl⟩ := h
  refine valOk_keep _ (fun _ => rfl) ?_
  rw [rdE_ok hr ha, rdE_ok hr hb, ← known_ok hf hg]
  show _ = zx w (if g.ev ρ = true then (a.simp w).ev ρ w else ((selE op b).simp w).ev ρ w)
  rw [simp_ev, simp_ev]
  split
  · exact mask_zx _ _
  · cases op
    · exact mask_zx _ _
    · dsimp only [selE]
      rw [mask_mask, maskWidth_eq, of64_add, of64_zx, show (1#64) = BitVec.ofNat 64 1 from rfl, of64_lit]
      rfl
    · dsimp only [selE]
      rw [mask_mask, maskWidth_eq, of64_not, of64_zx]
      rfl
    · dsimp only [selE]
      rw [mask_mask, maskWidth_eq, of64_sub, of64_zx, show (0#64) = BitVec.ofNat 64 0 from rfl, of64_lit]
      rfl
where
  mask_mask {w : Width} {v : BitVec 64} : State.maskWidth w (State.maskWidth w v) = State.maskWidth w v := by
    rw [maskWidth_eq, maskWidth_eq, of64_zx]

theorem ccF_ok (ρ : Env) (w : Width) (isSub : Bool) (a b : E) :
    (if isSub = true then ((priv_step% addWithCarry) w (zx w (a.ev ρ w)) (~~~(zx w (b.ev ρ w))) true).2
      else ((priv_step% addWithCarry) w (zx w (a.ev ρ w)) (zx w (b.ev ρ w)) false).2) = (ccF w isSub a b).ev ρ := by
  cases isSub
  · simp only [Bool.false_eq_true, ite_false, awc_add]
    rfl
  · simp only [ite_true, awc_sub]
    rfl

theorem valI_condCmp {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    (hf : FlagsOk ρ st.fl s) {i : Instr} {v : VI} (h : valI st i = some v)
    (hi : (∃ b w rn rm k c, i = .condCmpReg b w rn rm k c) ∨ (∃ b w rn m k c, i = .condCmpImm b w rn m k c)) :
    ValOk ρ s i v := by
  have w31 (w : Width) (x : BitVec w.bits) (nz : Nzcv) (r : Rhs) (f : FlU) :
      done s ⟨31#5, w, r, f⟩ x nz = advance (s.setNzcv nz) := rfl
  rcases hi with ⟨isSub, w, rn, rm, k, c, rfl⟩ | ⟨isSub, w, rn, m, k, c, rfl⟩
  · simp only [valI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, g, hg, rfl⟩ := h
    intro raw
    refine ⟨(Fl.cc g (ccF w isSub a b) k).ev ρ, ?_, flags_of (fun _ => rfl) (fun _ _ => by simp)⟩
    rw [w31]
    show StepOut.next (advance (s.setNzcv (if Nzcv.condHolds c s.nzcv = true then _ else _))) = _
    rw [rdE_ok hr ha, rdE_ok hr hb, ← known_ok hf hg]
    show StepOut.next (advance (s.setNzcv (if g.ev ρ = true then (if isSub = true then _ else _) else _))) = _
    rw [ccF_ok]
    rfl
  · simp only [valI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, g, hg, rfl⟩ := h
    intro raw
    refine ⟨(Fl.cc g (ccF w isSub a (.lit m.toNat)) k).ev ρ, ?_, flags_of (fun _ => rfl) (fun _ _ => by simp)⟩
    have hm : m.setWidth 64 = zx w ((E.lit m.toNat).ev ρ w) := by
      apply BitVec.eq_of_toNat_eq
      rw [zx_toNat]
      show _ = (BitVec.ofNat w.bits m.toNat).toNat
      have := m.isLt
      rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      cases w <;> simp only [Width.bits] <;> omega
    rw [w31]
    show StepOut.next (advance (s.setNzcv (if Nzcv.condHolds c s.nzcv = true then
      (if isSub = true then ((priv_step% addWithCarry) w (s.readGpr rn w) (~~~(m.setWidth 64)) true).2
        else ((priv_step% addWithCarry) w (s.readGpr rn w) (m.setWidth 64) false).2) else _))) = _
    rw [rdE_ok hr ha, hm, ← known_ok hf hg, ccF_ok]
    rfl

theorem valI_bitfield {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {op : BitfieldOp} {w : Width} {rd rn : Reg} {n : BitVec 1} {immr imms : BitVec 6} {v : VI}
    (h : valI st (.bitfield op w rd rn n immr imms) = some v) : ValOk ρ s (.bitfield op w rd rn n immr imms) v := by
  simp only [valI] at h
  split at h
  · cases h
  · rename_i hc
    split at h
    · rename_i m t hm
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, h⟩ := h
      split at h
      · rename_i hk
        cases h
        intro raw
        refine ⟨s.nzcv, ?_, rfl⟩
        unfold valI.ubfmMask at hk
        split at hk
        · rename_i hrs
          have hM : of64 w (m &&& t) = BitVec.ofNat w.bits (bfMask w.bits immr.toNat imms.toNat) := by
            rw [← of64_lit]
            have h1 : BitVec.ofNat 64 (bfMask w.bits immr.toNat imms.toNat) = State.maskWidth w (m &&& t) := by
              unfold bfMask
              split at hk <;> rename_i hle <;> simp only [hle, ite_true, ite_false] <;> exact Option.some.inj hk
            rw [h1, maskWidth_eq, of64_zx]
          have hv : rorr (of64 w (s.readGpr rn w)) immr.toNat &&& of64 w (m &&& t) =
              (ubfmE w a immr.toNat imms.toNat).ev ρ w := by
            rw [ubfmE_ev ρ w a _ _ hrs.1 hrs.2, hM]
            rcases lowE_ok hr ha with h1 | ⟨h1, h2, h3⟩
            · rw [h1, of64_zx]
            · subst h2
              simp only [decide_eq_true_eq] at h1
              exact bf_low _ _ _ _ hrs.1 h1 h3
          rw [← done_keep s rd w _ _ (State.maskWidth w ((((0#64 &&& ~~~m) |||
            ((priv_step% applyShift) w .ror (s.readGpr rn w) immr.toNat &&& m))) &&& t))]
          · show (if (w == .w && (immr.getLsbD 5 || imms.getLsbD 5)) = true then _ else
              (match decodeBitMasks n imms immr false w with
                | none => _
                | some (wmask, tmask) => _)) = _
            rw [ite_eq_right hc, hm]
          · have h1 : s.readGpr rn w = zx w (of64 w (s.readGpr rn w)) := by
              rw [readGpr_eq, of64_zx]
            rw [h1, shift_eq]
            show State.maskWidth w (State.maskWidth w (((0#64 &&& ~~~m) ||| (zx w (rorr _ _) &&& m)) &&& t)) = _
            rw [BitVec.zero_and, BitVec.zero_or, BitVec.and_assoc, maskWidth_eq, maskWidth_eq, of64_zx, of64_and, of64_zx, hv]
            rfl
        · cases hk
      · cases h
    · cases h

theorem valI_sound {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    (hf : FlagsOk ρ st.fl s) {i : Instr} {v : VI} (h : valI st i = some v) : ValOk ρ s i v := by
  cases i with
  | movWide op w rd imm hw => exact valI_movWide hr h
  | addSubImm op w rd rn imm sh => exact valI_addSubImm hr h
  | addSubReg op w rd rn rm sh k => exact valI_addSubReg hr h
  | addSubExt op w rd rn rm x k => exact valI_addSubExt hr h
  | logicImm op w rd rn n immr imms => exact valI_logicImm hr h
  | logicReg op w rd rn rm sh k => exact valI_logicReg hr h
  | shiftReg op w rd rn rm => exact valI_shiftReg hr h
  | bitOp op w rd rn => exact valI_bitOp hr h
  | madd w rd rn rm ra => exact valI_mul hr h (.inl ⟨_, _, _, _, _, .inl rfl⟩)
  | msub w rd rn rm ra => exact valI_mul hr h (.inl ⟨_, _, _, _, _, .inr rfl⟩)
  | umaddl rd rn rm ra => exact valI_mul hr h (.inr ⟨_, _, _, _, .inl rfl⟩)
  | umsubl rd rn rm ra => exact valI_mul hr h (.inr ⟨_, _, _, _, .inr rfl⟩)
  | umulh rd rn rm => exact valI_muldiv hr h (.inl ⟨_, _, _, .inl rfl⟩)
  | smulh rd rn rm => exact valI_muldiv hr h (.inl ⟨_, _, _, .inr rfl⟩)
  | udiv w rd rn rm => exact valI_muldiv hr h (.inr ⟨_, _, _, _, .inl rfl⟩)
  | sdiv w rd rn rm => exact valI_muldiv hr h (.inr ⟨_, _, _, _, .inr rfl⟩)
  | condSel op w rd rn rm c => exact valI_condSel hr hf h
  | condCmpReg b w rn rm k c => exact valI_condCmp hr hf h (.inl ⟨_, _, _, _, _, _, rfl⟩)
  | condCmpImm b w rn m k c => exact valI_condCmp hr hf h (.inr ⟨_, _, _, _, _, _, rfl⟩)
  | bitfield op w rd rn n immr imms => exact valI_bitfield hr h
  | hint k =>
    cases k with
    | nop => cases h; exact fun raw => ⟨s.nzcv, rfl, rfl⟩
    | _ => cases h
  | _ => cases h

end A64Run
