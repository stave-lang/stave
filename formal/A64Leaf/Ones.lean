import A64Leaf.PrologueSound
import A64Leaf.SymA64Pure

set_option autoImplicit false

namespace A64Leaf

theorem sum_pack (f : Nat → Nat) (hf : ∀ i, f i < 256) : ∀ (k i : Nat), A64.sumBytes (A64.packBytes f i (k + 1)) (k + 1) =
    f i + A64.sumBytes (A64.packBytes f (i + 1) k) k := by
  intro k i
  have hi := hf i
  show (f i % 256 + 256 * A64.packBytes f (i + 1) k) % 256 + A64.sumBytes ((f i % 256 + 256 * A64.packBytes f (i + 1) k) / 256) k = _
  rw [show (f i % 256 + 256 * A64.packBytes f (i + 1) k) % 256 = f i by omega,
    show (f i % 256 + 256 * A64.packBytes f (i + 1) k) / 256 = A64.packBytes f (i + 1) k by omega]

theorem count_le (v : BitVec 64) (i : Nat) : ∀ k, A64.countBits v i k ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by
    unfold A64.countBits
    have := count_le v i k
    have := Bool.toNat_le (v.getLsbD (i + k))
    omega

theorem ones_add (v : BitVec 64) (i : Nat) : ∀ k, onesBv v (i + k) = onesBv v i + A64.countBits v i k
  | 0 => rfl
  | k + 1 => by
    show onesBv v (i + k) + (v.getLsbD (i + k)).toNat = onesBv v i + (A64.countBits v i k + (v.getLsbD (i + k)).toNat)
    rw [ones_add v i k, Nat.add_assoc]

theorem ones_bytes (v : BitVec 64) : ∀ (k i : Nat),
    onesBv v (8 * i) + A64.sumBytes (A64.packBytes (fun i => A64.countBits v (8 * i) 8) i k) k = onesBv v (8 * (i + k))
  | 0, _ => rfl
  | k + 1, i => by
    have hf : ∀ j, A64.countBits v (8 * j) 8 < 256 := fun j => Nat.lt_of_le_of_lt (count_le v (8 * j) 8) (by decide)
    have h8 := ones_add v (8 * i) 8
    have hr := ones_bytes v k (i + 1)
    rw [sum_pack _ hf, ← Nat.add_assoc, ← h8, show 8 * i + 8 = 8 * (i + 1) by omega, hr,
      show i + 1 + k = i + (k + 1) by omega]

theorem pack_lt (f : Nat → Nat) : ∀ (k i : Nat), A64.packBytes f i k < 256 ^ k
  | 0, _ => by unfold A64.packBytes; exact Nat.one_pos
  | k + 1, i => by
    unfold A64.packBytes
    have := pack_lt f k (i + 1)
    rw [Nat.pow_succ]
    omega

theorem ones_le (v : BitVec 64) : ∀ k, onesBv v k ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by
    unfold onesBv
    have := ones_le v k
    have := Bool.toNat_le (v.getLsbD k)
    omega

theorem addv_cnt (v : BitVec 64) : (A64.addBytes (A64.cntBytes v)).toNat = onesBv v 64 := by
  unfold A64.addBytes A64.cntBytes
  have hl := pack_lt (fun i => A64.countBits v (8 * i) 8) 8 0
  have h := ones_bytes v 8 0
  have hz : onesBv v (8 * 0) = 0 := rfl
  rw [hz, Nat.zero_add] at h
  generalize A64.packBytes (fun i => A64.countBits v (8 * i) 8) 0 8 = p at hl h ⊢
  have hn : (BitVec.ofNat 64 p).toNat = p := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq hl (by decide))
  rw [hn, BitVec.toNat_ofNat, h]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ones_le v 64) (by decide))

theorem ones_low (v w : BitVec 64) : ∀ k, (∀ i, i < k → v.getLsbD i = w.getLsbD i) → onesBv v k = onesBv w k
  | 0, _ => rfl
  | k + 1, h => by
    unfold onesBv
    rw [h k (Nat.lt_succ_self k), ones_low v w k fun i hi => h i (Nat.lt_succ_of_lt hi)]

theorem ones_high (v : BitVec 64) (i : Nat) : ∀ k, (∀ j, i ≤ j → v.getLsbD j = false) → onesBv v (i + k) = onesBv v i
  | 0, _ => rfl
  | k + 1, h => by
    show onesBv v (i + k) + (v.getLsbD (i + k)).toNat = onesBv v i
    rw [h (i + k) (by omega), ones_high v i k h]
    rfl

theorem ones_word (v : BitVec 64) : onesBv (A64.State.maskWidth .w v) 64 = onesBv v 32 := by
  have h1 : onesBv (A64.State.maskWidth .w v) (32 + 32) = onesBv (A64.State.maskWidth .w v) 32 := by
    refine ones_high _ 32 32 fun j hj => ?_
    simp only [A64.State.maskWidth, BitVec.getLsbD_setWidth]
    simp [show ¬ j < 32 by omega]
  rw [show (64 : Nat) = 32 + 32 from rfl, h1]
  refine ones_low _ _ 32 fun i hi => ?_
  simp only [A64.State.maskWidth, BitVec.getLsbD_setWidth]
  simp [hi, show i < 64 by omega]

theorem low_ext (v : BitVec 64) : (v.setWidth 128).setWidth 64 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := v.isLt
  omega

theorem low_byte (b : BitVec 8) : ((b.setWidth 128).setWidth 64).toNat = b.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := b.isLt
  omega

theorem get_set (a : A64.State) (r : A64.Reg) (v : BitVec 128) : (a.setV r v).getV r = v := by
  unfold A64.State.setV A64.State.getV
  exact ite_eq_left rfl

theorem get_next (a : A64.State) (r : A64.Reg) : (A64.advance a).getV r = a.getV r := rfl

theorem vec_step {c : Code} {a : A64.State} {v : A64.VecInstr} (hL : CodeLoaded c a) (hin : c.inBounds a.pc 4 = true)
    (hv : vecAt c a.pc = some v) : A64.step a = .next (A64.advance (A64.execVec a v)) := by
  unfold vecAt at hv
  cases hr : c.readU32 a.pc with
  | none => rw [hr] at hv; cases hv
  | some w =>
    rw [hr] at hv
    dsimp only at hv
    split at hv
    · rename_i hd
      have hal : a.pc.toNat % 4 = 0 := by
        unfold Code.readU32 at hr
        by_cases hm : (a.pc.toNat % 4 != 0) = true
        · rw [ite_eq_left hm] at hr; cases hr
        · simpa using hm
      have hs : a.readU32 a.pc = some w := by rw [code_readU32_eq_state hL hal hin, hr]
      unfold A64.step A64.isAligned
      have hb : (a.pc.toNat % 4 == 0) = true := by simp [hal]
      rw [hb]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, hs, Option.isNone_iff_eq_none.mp hd, hv]
    · cases hv

theorem onesStep_same {c : Code} {tenv : TrapEnv} {ss s' : SymState} (h : onesStep c tenv ss = some s') :
    s'.path = ss.path ∧ s'.writes = ss.writes ∧ s'.reads = ss.reads ∧ s'.memId = ss.memId ∧ s'.steps = ss.steps + 4 := by
  unfold onesStep at h
  split at h
  · cases h
    unfold SymState.writeGpr
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h

theorem rel_moved {L : Layout} {c : Code} {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState}
    {a b : A64.State} {pc : BitVec 64} {n : Nat} (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a) (hp : b.pc = pc)
    (hs : b.sp = a.sp) (hz : b.nzcv = a.nzcv) (hg : b.gprs = a.gprs) (hm : b.mem = a.mem)
    (hy : b.sysregs = a.sysregs) :
    A64FrameRel L c spVarId fpVarId initRegs ρ { s with pc := pc, steps := n } b := by
  obtain ⟨g, sp, p, z, m, y, vs⟩ := b
  obtain ⟨g', sp', p', z', m', y', vs'⟩ := a
  cases hs; cases hz; cases hg; cases hm; cases hy
  obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨hp, h2, h3, h4, h5, h6, ⟨h7.mapped, h7.block⟩, h8, h9⟩

theorem onesStep_sound {L : Layout} {c : Code} {tenv : TrapEnv} {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr}
    {ρ : SymEnv} {exitLr : BitVec 64} {ss s' : SymState} {a : A64.State}
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (h : onesStep c tenv ss = some s') :
    ∃ a', A64StepsUntil (leafStop c tenv exitLr) 4 a a' ∧ A64FrameRel L c spVarId fpVarId initRegs ρ s' a' := by
  have stops : ∀ b : A64.State, plainAt c tenv b.pc = true → ¬ leafStop c tenv exitLr b := by
    intro b hb hs
    unfold plainAt at hb
    simp only [Bool.and_eq_true] at hb
    rcases hs with ⟨hs, hexit⟩ | hs
    · have h1 : c.inBounds b.pc 1 = true := by
        have := hb.1
        unfold Code.inBounds at this ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this ⊢
        exact ⟨⟨this.1.1, by omega⟩, this.2⟩
      rw [hs, hexit] at h1; cases h1
    · rw [Option.isNone_iff_eq_none.mp hb.2] at hs; cases hs
  have go : ∀ (b : A64.State) (p : BitVec 64) (v : A64.VecInstr), b.mem = a.mem → b.pc = p → plainAt c tenv p = true →
      vecAt c p = some v → ¬ leafStop c tenv exitLr b ∧ A64.step b = .next (A64.advance (A64.execVec b v)) := by
    intro b p v hm hp hpl hv
    subst hp
    refine ⟨stops b hpl, vec_step ?_ (by unfold plainAt at hpl; exact (Bool.and_eq_true _ _ ▸ hpl).1) hv⟩
    intro i hi
    have := hrel.2.2.2.2.2.1 i hi
    rw [hm]; exact this
  unfold onesStep at h
  split at h
  · rename_i x rd rn hat
    cases h
    have hpc : a.pc = ss.pc := hrel.1
    unfold onesAt at hat
    split at hat
    · rename_i i b b' d d' rd' e h0 h1 h2 h3
      split at hat
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨⟨p0, p1⟩, p2⟩, p3⟩, rfl⟩, rfl⟩ := hc
        have fin : ∀ (y : BitVec 64) (r : A64.Reg) (e : SymExpr), onesBv y 64 = (evalSymExpr ρ e).toNat →
            (∃ v, i = v ∧ A64.execVec a v = a.setV b' (y.setWidth 128)) →
            ∃ a', A64StepsUntil (leafStop c tenv exitLr) 4 a a' ∧ A64FrameRel L c spVarId fpVarId initRegs ρ
              { ss.writeGpr rd' .x (simpConst e) with pc := ss.pc + 4#64 + 4#64 + 4#64 + 4#64, steps := ss.steps + 4 } a' := by
          intro y r e hy hv
          obtain ⟨v, rfl, hv⟩ := hv
          let a1 := A64.advance (A64.execVec a i)
          let a2 := A64.advance (A64.execVec a1 (.cnt8b b b'))
          let a3 := A64.advance (A64.execVec a2 (.addv8b d b))
          let a4 := A64.advance (A64.execVec a3 (.fmovWS rd' d))
          have e1 : a1 = A64.advance (a.setV b' (y.setWidth 128)) := by show A64.advance _ = _; rw [hv]
          have m1 : a1.mem = a.mem := by rw [e1]; rfl
          have q1 : a1.pc = ss.pc + 4#64 := by rw [e1, ← hpc]; rfl
          have m2 : a2.mem = a.mem := m1
          have q2 : a2.pc = ss.pc + 4#64 + 4#64 := by rw [← q1]; rfl
          have m3 : a3.mem = a.mem := m1
          have q3 : a3.pc = ss.pc + 4#64 + 4#64 + 4#64 := by rw [← q2]; rfl
          have s0 := go a _ _ rfl hpc p0 h0
          have s1 := go a1 _ _ m1 q1 p1 h1
          have s2 := go a2 _ _ m2 q2 p2 h2
          have s3 := go a3 _ _ m3 q3 p3 h3
          refine ⟨a4, .succ s0.1 s0.2 (.succ s1.1 s1.2 (.succ s2.1 s2.2 (.succ s3.1 s3.2 .zero))), ?_⟩
          have v1 : a1.getV b' = y.setWidth 128 := by rw [e1]; exact get_set _ _ _
          have v2 : a2.getV b = (A64.cntBytes y).setWidth 128 := by
            show (a1.setV b _).getV b = _
            rw [get_set, v1, low_ext]
          have v3 : a3.getV d = (A64.addBytes (A64.cntBytes y)).setWidth 128 := by
            show (a2.setV d _).getV d = _
            rw [get_set, v2, low_ext]
          have hval : A64.State.maskWidth .w ((a3.getV d).setWidth 64) = evalSymExpr ρ (simpConst e) := by
            rw [eval_simpConst, v3]
            apply BitVec.eq_of_toNat_eq
            have hb := low_byte (A64.addBytes (A64.cntBytes y))
            rw [addv_cnt, hy] at hb
            simp only [A64.State.maskWidth, BitVec.toNat_setWidth] at hb ⊢
            have := ones_le y 64
            omega
          have hsp3 : a3.sp = a.sp := by show a1.sp = _; rw [e1]; rfl
          have hnz3 : a3.nzcv = a.nzcv := by show a1.nzcv = _; rw [e1]; rfl
          have hg3 : a3.gprs = a.gprs := by show a1.gprs = _; rw [e1]; rfl
          have hy3 : a3.sysregs = a.sysregs := by show a1.sysregs = _; rw [e1]; rfl
          have r4 := hrel.writeGpr_advance rd' .x (simpConst e) (evalSymExpr ρ (simpConst e)) rfl
          have r5 := fun h1 h2 h3 h4 h5 h6 => rel_moved (b := a4) (pc := ss.pc + 4#64 + 4#64 + 4#64 + 4#64) (n := ss.steps + 4) r4 h1 h2 h3 h4 h5 h6
          refine r5 (by rw [← q3]; show (a3.writeGpr rd' .w _).pc + 4#64 = _; unfold A64.State.writeGpr; split <;> rfl) ?_ ?_ ?_ ?_ ?_
          · show (a3.writeGpr rd' .w _).sp = (a.writeGpr rd' .x _).sp
            unfold A64.State.writeGpr; split <;> exact hsp3
          · show (a3.writeGpr rd' .w _).nzcv = (a.writeGpr rd' .x _).nzcv
            unfold A64.State.writeGpr; split <;> exact hnz3
          · show (a3.writeGpr rd' .w ((a3.getV d).setWidth 64)).gprs = (a.writeGpr rd' .x _).gprs
            unfold A64.State.writeGpr
            split
            · dsimp only
              funext j
              rw [hval, hg3]
              rfl
            · exact hg3
          · show (a3.writeGpr rd' .w _).mem = (a.writeGpr rd' .x _).mem
            unfold A64.State.writeGpr; split <;> exact m3
          · show (a3.writeGpr rd' .w _).sysregs = (a.writeGpr rd' .x _).sysregs
            unfold A64.State.writeGpr; split <;> exact hy3
        split at hat
        · rename_i a0 rn'
          split at hat
          · rename_i heq
            cases hat
            cases eq_of_beq heq
            refine fin (a.readGpr rn .w) rn _ ?_ ⟨_, rfl, rfl⟩
            have hr := hrel.readGpr rn .x
            simp only [Bool.false_eq_true, ite_false, evalSymExpr, evalSymUn, BitVec.toNat_ofNat]
            rw [← hr, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ones_le _ 32) (by decide))]
            have : a.readGpr rn .w = A64.State.maskWidth .w (a.readGpr rn .x) := by
              unfold A64.State.readGpr; split <;> rfl
            rw [this, ones_word]
          · cases hat
        · rename_i a0 rn'
          split at hat
          · rename_i heq
            cases hat
            cases eq_of_beq heq
            refine fin (a.readGpr rn .x) rn _ ?_ ⟨_, rfl, rfl⟩
            have hr := hrel.readGpr rn .x
            simp only [ite_true, evalSymExpr, evalSymUn, BitVec.toNat_ofNat]
            rw [← hr, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ones_le _ 64) (by decide))]
          · cases hat
        · cases hat
      · cases hat
    · cases hat
  · cases h

end A64Leaf
