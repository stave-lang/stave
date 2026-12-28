import A64Leaf.Sound

set_option autoImplicit false

namespace A64Leaf

def initLeafIrState (M : Ir.Module) (f : Ir.FnId) (args : List Ir.Val) (m0 : Ir.Mem) : Ir.State :=
  match M.block? f 0 with
  | some b0 => ⟨[⟨f, 0, 0, Ir.bind b0.params args ∅, [], .none⟩], m0⟩
  | none => ⟨[], m0⟩

theorem initLeafIrState_eq_start
    {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code}
    {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (hEntry : EntryRel M f L c args m0 a0) (ch : Ir.Choice)
    (hslots : ch.slots = []) :
    Ir.start M ch f args m0 = some (initLeafIrState M f args m0) := by
  obtain ⟨h, b0, _, hb0, _, _, _, hpmap, hsl, hlen, _⟩ := hEntry
  have hge : ¬ args.length < b0.params.length := by
    have hp : b0.params.length = h.params.length := by
      have := congrArg List.length hpmap
      simpa using this
    omega
  unfold Ir.start Ir.enter initLeafIrState
  rw [hb0]
  dsimp only
  rw [hsl, hslots]
  simp [hge, Ir.place, Ir.Mem.open]

def A64StepsToExit (c : Code) (tenv : TrapEnv) (exitLr : BitVec 64)
    (k : Nat) (a0 a' : A64.State) : Prop :=
  A64StepsUntil (leafStop c tenv exitLr) k a0 a' ∧ a'.pc = exitLr

def A64StepsToTerm (c : Code) (tenv : TrapEnv) (exitLr : BitVec 64)
    (k : Nat) (a0 : A64.State) (aTerm : A64Term) : Prop :=
  match aTerm with
  | .ret a' => A64StepsToExit c tenv exitLr k a0 a'
  | .brk imm a' =>
      ∃ k' aStub,
        k = k' + 1 ∧
        A64StepsUntil (leafStop c tenv exitLr) k' a0 aStub ∧
        (decodeTrapStub c tenv aStub.pc).isSome = true ∧
        A64.step aStub = .trap (.brk imm) a'
  | .udf imm a' =>
      ∃ k' aStub,
        k = k' + 1 ∧
        A64StepsUntil (leafStop c tenv exitLr) k' a0 aStub ∧
        (decodeTrapStub c tenv aStub.pc).isSome = true ∧
        A64.step aStub = .fault (.udf imm) a'
  | .callTrap hpc kBv sBv a' =>
      ∃ k' kStub aStub,
        k = k' + kStub ∧
        0 < kStub ∧
        A64StepsUntil (leafStop c tenv exitLr) k' a0 aStub ∧
        (decodeTrapStub c tenv aStub.pc).isSome = true ∧
        A64StepsUntil (fun s => s.pc = hpc) kStub aStub a' ∧
        a'.pc = hpc ∧
        kBv = (a'.readGpr 0#5 .w).setWidth 32 ∧
        sBv = (a'.readGpr 1#5 .w).setWidth 32

theorem A64StepsUntil.mono {Stop1 Stop2 : A64.State → Prop} {k : Nat} {a b : A64.State}
    (h : A64StepsUntil Stop1 k a b) (himp : ∀ s, Stop2 s → Stop1 s) :
    A64StepsUntil Stop2 k a b := by
  induction h with
  | zero => exact .zero
  | succ hns hs _ ih => exact .succ (fun h2 => hns (himp _ h2)) hs ih

theorem A64StepsUntil.trans_stop {Stop : A64.State → Prop} {n m : Nat} {a b c : A64.State}
    (h1 : A64StepsUntil (fun _ => False) n a b)
    (hno : ∀ {k s}, k < n → A64StepsUntil (fun _ => False) k a s → ¬ Stop s)
    (h2 : A64StepsUntil Stop m b c) :
    A64StepsUntil Stop (n + m) a c := by
  induction h1 generalizing m c with
  | zero => simpa using h2
  | succ _ hs htail ih =>
    rename_i n' s s' _ _
    have hns : ¬ Stop s := hno (Nat.zero_lt_succ n') .zero
    have hno' : ∀ {k t}, k < n' → A64StepsUntil (fun _ => False) k s' t → ¬ Stop t := by
      intro k t hk ht
      exact hno (Nat.succ_lt_succ hk) (.succ (fun h => h) hs ht)
    rw [Nat.succ_add]
    exact .succ hns hs (ih hno' h2)

theorem A64StepsUntil.not_stop_first {Stop : A64.State → Prop} {k : Nat} {a b : A64.State}
    (h : A64StepsUntil Stop k a b) (hpos : 0 < k) : ¬ Stop a := by
  cases h with
  | zero => omega
  | succ hns _ _ => exact hns

theorem A64StepsUntil.prepend_no_stop {Stop : A64.State → Prop} {n m : Nat} {a b c : A64.State}
    (h1 : A64StepsUntil Stop n a b) (h2 : A64StepsUntil Stop m b c) :
    A64StepsUntil Stop (n + m) a c :=
  A64StepsUntil.trans h1 h2

theorem readReg_eq_of_gprs_eq {a b : A64.State} (h : a.gprs = b.gprs) (r : A64.Reg) :
    readReg a r = readReg b r := by
  unfold readReg A64.State.readGpr
  rw [h]

theorem codeLoaded_of_mem_eq_code {c : Code} {a b : A64.State}
    (hL : CodeLoaded c a)
    (heq : ∀ i : Nat, i < c.size → b.mem (c.base + BitVec.ofNat 64 i) = a.mem (c.base + BitVec.ofNat 64 i)) :
    CodeLoaded c b :=
  fun i hi => (heq i hi).trans (hL i hi)

theorem frameMapped_of_mem_eq {L : Layout} {a b : A64.State}
    (hFM : FrameMapped L a)
    (heq : ∀ i : Nat, i < L.frameSpan.size →
      b.mem (L.frameSpan.base + BitVec.ofNat 64 i) = a.mem (L.frameSpan.base + BitVec.ofNat 64 i))
    (hsys : b.sysregs = a.sysregs) :
    FrameMapped L b := by
  refine ⟨fun i hi => ?_, by rw [hsys]; exact hFM.block⟩
  rw [heq i hi]
  exact hFM i hi

theorem isConstSpDelta_frameAddrRel_eq (fm : FrameMode) (spVarId fpVarId : Nat) (e : SymExpr)
    (hfm : fm ≠ .frameless) :
    spDeltaWithFp fm spVarId fpVarId e = frameAddrRel fm spVarId fpVarId e := by
  cases fm with
  | frameless => exact absurd rfl hfm
  | leafFrame _ _ => rfl

theorem frameAddrRel_eval {fm : FrameMode} {locals spVarId fpVarId : Nat} {hls : Holes}
    {L : Layout} {c : Code} {ρ : SymEnv} {e : SymExpr} {rel : Int}
    (hfm : fm = .leafFrame locals hls)
    (hLfm : L.frameMode = fm)
    (hLOk : L.Ok c)
    (hsp : ρ.vars spVarId = L.entrySp)
    (hfp : ρ.vars fpVarId = L.savedFpAddr)
    (hrel : frameAddrRel fm spVarId fpVarId e = some rel) :
    evalSymExpr ρ e = L.entrySp + BitVec.ofInt 64 rel := by
  rw [← eval_simpConst ρ e]
  have hsaved : L.savedFpAddr = L.entrySp + BitVec.ofInt 64 (-16) := by
    have hm := hLOk.2.2.2.2.2.2.2.2.2.2
    rw [hLfm, hfm] at hm
    unfold Layout.savedFpAddr
    rw [hLfm, hfm]
    simp only [FrameMode.locals]
    apply BitVec.eq_of_toNat_eq
    have hspLt := L.entrySp.isLt
    have hm16 : (BitVec.ofInt 64 (-16)).toNat = 2 ^ 64 - 16 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hm16]
    omega
  rw [hfm] at hrel
  unfold frameAddrRel at hrel
  cases hs : simpConst e with
  | var id =>
    rw [hs] at hrel
    dsimp only at hrel
    by_cases h1 : (id == spVarId) = true
    · rw [ite_eq_left h1] at hrel
      have hid := beq_iff_eq.mp h1; subst hid
      have hr : rel = 0 := (Option.some.inj hrel).symm
      subst hr
      simp [evalSymExpr, hsp]
    · rw [ite_eq_right h1] at hrel
      by_cases h2 : (id == fpVarId) = true
      · rw [ite_eq_left h2] at hrel
        have hid := beq_iff_eq.mp h2; subst hid
        have hr : rel = -16 := (Option.some.inj hrel).symm
        subst hr
        simp [evalSymExpr, hfp, hsaved]
      · rw [ite_eq_right h2] at hrel; cases hrel
  | bin op wd lhs rhs =>
    rw [hs] at hrel
    cases op <;> cases wd <;> cases lhs <;> cases rhs <;> simp only at hrel <;> try cases hrel
    · rename_i id cv
      by_cases h1 : (id == spVarId) = true
      · rw [ite_eq_left h1] at hrel
        have hid := beq_iff_eq.mp h1; subst hid
        have hr : cv.toInt = rel := Option.some.inj hrel
        subst hr
        simp [evalSymExpr, evalSymBin, A64.State.maskWidth, hsp]
      · rw [ite_eq_right h1] at hrel
        by_cases h2 : (id == fpVarId) = true
        · rw [ite_eq_left h2] at hrel
          have hid := beq_iff_eq.mp h2; subst hid
          have hr : -16 + cv.toInt = rel := Option.some.inj hrel
          subst hr
          simp [evalSymExpr, evalSymBin, A64.State.maskWidth, hfp, hsaved, BitVec.add_assoc, BitVec.ofInt_add]
        · rw [ite_eq_right h2] at hrel; cases hrel
    · rename_i id cv
      by_cases h1 : (id == spVarId) = true
      · rw [ite_eq_left h1] at hrel
        have hid := beq_iff_eq.mp h1; subst hid
        have hr : -cv.toInt = rel := Option.some.inj hrel
        subst hr
        have hneg : BitVec.ofInt 64 (-cv.toInt) = -cv := by
          rw [BitVec.ofInt_neg, BitVec.ofInt_toInt]
        simp [evalSymExpr, evalSymBin, A64.State.maskWidth, hsp, hneg, BitVec.sub_eq_add_neg]
      · rw [ite_eq_right h1] at hrel
        by_cases h2 : (id == fpVarId) = true
        · rw [ite_eq_left h2] at hrel
          have hid := beq_iff_eq.mp h2; subst hid
          have hr : -16 - cv.toInt = rel := Option.some.inj hrel
          subst hr
          have hneg : BitVec.ofInt 64 (-16 - cv.toInt) = BitVec.ofInt 64 (-16) - cv := by
            rw [show (-16 - cv.toInt : Int) = -16 + (-cv.toInt) by omega, BitVec.ofInt_add]
            have hcv : BitVec.ofInt 64 (-cv.toInt) = -cv := by
              rw [BitVec.ofInt_neg, BitVec.ofInt_toInt]
            rw [hcv, BitVec.sub_eq_add_neg]
          simp [evalSymExpr, evalSymBin, A64.State.maskWidth, hfp, hsaved, hneg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        · rw [ite_eq_right h2] at hrel; cases hrel
  | _ => rw [hs] at hrel; cases hrel

theorem spDeltaWithFp_eval {fm : FrameMode} {spVarId fpVarId : Nat}
    {L : Layout} {c : Code} {ρ : SymEnv} {e : SymExpr} {d : Int}
    (hLfm : L.frameMode = fm)
    (hLOk : L.Ok c)
    (hsp : ρ.vars spVarId = L.entrySp)
    (hfp : fm ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hd : spDeltaWithFp fm spVarId fpVarId e = some d) :
    evalSymExpr ρ e = L.entrySp + BitVec.ofInt 64 d := by
  cases h : fm with
  | frameless =>
    rw [h] at hd
    unfold spDeltaWithFp at hd
    rw [← eval_simpConst ρ e]
    unfold isConstSpDelta at hd
    cases hs : simpConst e with
    | var id =>
      rw [hs] at hd; dsimp only at hd
      by_cases h1 : (id == spVarId) = true
      · rw [ite_eq_left h1] at hd
        have hid := beq_iff_eq.mp h1; subst hid
        have hr : d = 0 := (Option.some.inj hd).symm
        subst hr; simp [evalSymExpr, hsp]
      · rw [ite_eq_right h1] at hd; cases hd
    | bin op wd lhs rhs =>
      rw [hs] at hd
      cases op <;> cases wd <;> cases lhs <;> cases rhs <;> simp only at hd <;> try cases hd
      · rename_i id cv
        by_cases h1 : (id == spVarId) = true
        · rw [ite_eq_left h1] at hd
          have hid := beq_iff_eq.mp h1; subst hid
          have hr : cv.toInt = d := Option.some.inj hd
          subst hr; simp [evalSymExpr, evalSymBin, A64.State.maskWidth, hsp]
        · rw [ite_eq_right h1] at hd; cases hd
      · rename_i id cv
        by_cases h1 : (id == spVarId) = true
        · rw [ite_eq_left h1] at hd
          have hid := beq_iff_eq.mp h1; subst hid
          have hr : -cv.toInt = d := Option.some.inj hd
          subst hr
          have hneg : BitVec.ofInt 64 (-cv.toInt) = -cv := by
            rw [BitVec.ofInt_neg, BitVec.ofInt_toInt]
          simp [evalSymExpr, evalSymBin, A64.State.maskWidth, hsp, hneg, BitVec.sub_eq_add_neg]
        · rw [ite_eq_right h1] at hd; cases hd
    | _ => rw [hs] at hd; cases hd
  | leafFrame locals hls =>
    have hLfm' : L.frameMode = .leafFrame locals hls := hLfm.trans h
    unfold spDeltaWithFp at hd; rw [h] at hd
    exact frameAddrRel_eval rfl hLfm' hLOk hsp (hfp (by intro hc; rw [h] at hc; cases hc)) hd

theorem classifyAddr_frame_contains {fm : FrameMode} {spVarId fpVarId : Nat}
    {L : Layout} {c : Code} {ρ : SymEnv} {addr : SymExpr} {nbytes : Nat}
    (hLfm : L.frameMode = fm)
    (hLOk : L.Ok c)
    (hsp : ρ.vars spVarId = L.entrySp)
    (hfp : fm ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hcls : classifyAddr fm spVarId fpVarId addr nbytes = some .frame) :
    L.localsSpan.contains (evalSymExpr ρ addr) nbytes = true := by
  cases h : fm with
  | frameless =>
    rw [h] at hcls; simp [classifyAddr] at hcls
  | leafFrame locals hls =>
    rw [h] at hcls
    unfold classifyAddr at hcls
    cases hrel : frameAddrRel (.leafFrame locals hls) spVarId fpVarId addr with
    | none => rw [hrel] at hcls; simp at hcls
    | some rel =>
      rw [hrel] at hcls
      dsimp only at hcls
      split at hcls
      · rename_i hbounds
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
        have hm := hLOk.2.2.2.2.2.2.2.2.2.2
        rw [hLfm, h] at hm
        split at hcls
        rotate_left
        · split at hcls <;> cases hcls
        rename_i hap
        have hLfm' : L.frameMode = .leafFrame locals hls := hLfm.trans h
        have heval := frameAddrRel_eval rfl hLfm' hLOk hsp (hfp (by intro hc; rw [h] at hc; cases hc)) hrel
        have hlo : -((16 + locals : Nat) : Int) ≤ rel := hbounds.1
        have hhi : rel + (nbytes : Int) ≤ -16 := hbounds.2
        have hfb := hm.2.2.2.1
        have h16 := hm.2.2.2.2.1
        have hspLt := L.entrySp.isLt
        have htoNat : ((L.entrySp + BitVec.ofInt 64 rel).toNat : Int) = (L.entrySp.toNat : Int) + rel := by
          rw [BitVec.toNat_add, BitVec.toNat_ofInt]
          omega
        unfold Span.contains Layout.localsSpan
        rw [heval, hLfm, h]
        simp only [FrameMode.locals, Bool.and_eq_true, decide_eq_true_eq]
        have hbase_le : L.frameSpan.base.toNat ≤ (L.entrySp + BitVec.ofInt 64 rel).toNat := by omega
        have hhi_le : (L.entrySp + BitVec.ofInt 64 rel).toNat + nbytes ≤ L.frameSpan.base.toNat + locals := by omega
        have h64_le : (L.entrySp + BitVec.ofInt 64 rel).toNat + nbytes ≤ 2 ^ 64 := by omega
        refine ⟨⟨hbase_le, decide_eq_true hhi_le⟩, h64_le, ?_⟩
        rw [hm.2.2.2.2.2.1]
        exact Holes.apart_move hap (by omega)
      · cases hcls

theorem spDelta_mod16_align {entrySp : BitVec 64} {d : Int}
    (hal : entrySp.toNat % 16 = 0) (hd : d % 16 = 0) :
    (entrySp + BitVec.ofInt 64 d).toNat % 16 = 0 := by
  have h1 : (entrySp + BitVec.ofInt 64 d).toNat = (entrySp.toNat + (BitVec.ofInt 64 d).toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add]
  have h2 : (BitVec.ofInt 64 d).toNat = (d % (2 ^ 64 : Int)).toNat := by
    rw [BitVec.toNat_ofInt]; norm_cast
  omega

theorem isConstSpDelta_eval_eq {ρ : SymEnv} {e : SymExpr} {spVarId : Nat} {d : Int}
    (h : isConstSpDelta e spVarId = some d) :
    evalSymExpr ρ e = ρ.vars spVarId + BitVec.ofInt 64 d := by
  rw [← eval_simpConst ρ e]
  unfold isConstSpDelta at h
  cases hs : simpConst e with
  | var id =>
    rw [hs] at h; dsimp only at h
    by_cases h1 : (id == spVarId) = true
    · rw [ite_eq_left h1] at h
      have hid := beq_iff_eq.mp h1; subst hid
      have hr : d = 0 := (Option.some.inj h).symm
      subst hr; simp [evalSymExpr]
    · rw [ite_eq_right h1] at h; cases h
  | bin op wd lhs rhs =>
    rw [hs] at h
    cases op <;> cases wd <;> cases lhs <;> cases rhs <;> simp only at h <;> try cases h
    · rename_i id cv
      by_cases h1 : (id == spVarId) = true
      · rw [ite_eq_left h1] at h
        have hid := beq_iff_eq.mp h1; subst hid
        have hr : cv.toInt = d := Option.some.inj h
        subst hr; simp [evalSymExpr, evalSymBin, A64.State.maskWidth]
      · rw [ite_eq_right h1] at h; cases h
    · rename_i id cv
      by_cases h1 : (id == spVarId) = true
      · rw [ite_eq_left h1] at h
        have hid := beq_iff_eq.mp h1; subst hid
        have hr : -cv.toInt = d := Option.some.inj h
        subst hr
        have hneg : BitVec.ofInt 64 (-cv.toInt) = -cv := by
          rw [BitVec.ofInt_neg, BitVec.ofInt_toInt]
        simp [evalSymExpr, evalSymBin, A64.State.maskWidth, hneg, BitVec.sub_eq_add_neg]
      · rw [ite_eq_right h1] at h; cases h
  | _ => rw [hs] at h; cases h

theorem frameAddrRel_eval_entrySp_int {fm : FrameMode} {locals spVarId fpVarId : Nat} {hls : Holes}
    {L : Layout} {c : Code} {ρ : SymEnv} {e : SymExpr} {rel : Int}
    (hfm : fm = .leafFrame locals hls)
    (hLfm : L.frameMode = fm)
    (hLOk : L.Ok c)
    (hsp : ρ.vars spVarId = L.entrySp)
    (hfp : ρ.vars fpVarId = L.savedFpAddr)
    (hrel : frameAddrRel fm spVarId fpVarId e = some rel)
    (hlo : -((16 + locals : Nat) : Int) ≤ rel)
    (hhi : rel ≤ 0) :
    ((evalSymExpr ρ e).toNat : Int) = (L.entrySp.toNat : Int) + rel := by
  have hev := frameAddrRel_eval hfm hLfm hLOk hsp hfp hrel
  have hm := hLOk.2.2.2.2.2.2.2.2.2.2
  rw [hLfm, hfm] at hm
  have h16 := hm.2.2.2.2
  have hspLt := L.entrySp.isLt
  rw [hev, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

theorem valRepAt_lowBits_sext {T : Ir.Types} {t : Ir.Ty} {bw : Ir.IntW} {z : Int} {w : BitVec 64}
    (hk : T.key t = .int true bw) (hbw : bw.bits < 64)
    (hv : ValRepAt .lowBits T t (.int z) w) :
    sextBv bw.bits w = BitVec.ofInt 64 z := by
  unfold ValRepAt at hv
  rw [hk] at hv
  obtain ⟨hfit, hrep⟩ := hv
  have hpos : 0 < bw.bits := by cases bw <;> decide
  have hsw : w.setWidth bw.bits = BitVec.ofInt bw.bits z := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    unfold Ir.IT.rep at hrep
    exact hrep
  have hsext_eq : sextBv bw.bits w = sextBv bw.bits (BitVec.ofInt 64 z) := by
    simp only [sextBv, show ¬(bw.bits ≥ 64) by omega, ite_false]
    congr 1
    rw [hsw]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have hdvd : (2 ^ bw.bits : Int) ∣ (2 ^ 64 : Int) := by
      exact_mod_cast Nat.pow_dvd_pow 2 (by omega)
    have heq : (z % (2 ^ 64 : Int)) % (2 ^ bw.bits : Int) = z % (2 ^ bw.bits : Int) :=
      Int.emod_emod_of_dvd z hdvd
    have hnn64 : 0 ≤ z % (2 ^ 64 : Int) := Int.emod_nonneg z (by decide)
    have hpos_bw : (0 : Int) < 2 ^ bw.bits := by
      exact_mod_cast Nat.two_pow_pos bw.bits
    have hnn_bw : 0 ≤ z % (2 ^ bw.bits : Int) := Int.emod_nonneg z (Int.ne_of_gt hpos_bw)
    have hcast : ((z % (2 ^ bw.bits : Int)).toNat : Int) =
        (((z % (2 ^ 64 : Int)).toNat % 2 ^ bw.bits : Nat) : Int) := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hnn64, Int.toNat_of_nonneg hnn_bw]
      exact heq.symm
    exact_mod_cast hcast
  rw [hsext_eq]
  exact valRep_int_sext_eq T t bw z (BitVec.ofInt 64 z) hk hbw (by unfold ValRep; rw [hk]; exact ⟨hfit, rfl⟩)

theorem valRepAt_lowBits_zext {T : Ir.Types} {t : Ir.Ty} {bw : Ir.IntW} {z : Int} {w : BitVec 64}
    (hk : T.key t = .int false bw) (hbw : bw.bits < 64)
    (hv : ValRepAt .lowBits T t (.int z) w) :
    zextBv bw.bits w = BitVec.ofInt 64 z := by
  unfold ValRepAt at hv
  rw [hk] at hv
  obtain ⟨hfit, hrep⟩ := hv
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfit
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hfit
  have hlo : 0 ≤ z := hfit.1
  have hhi : z < (2 ^ bw.bits : Int) := by have := hfit.2; omega
  have hlt64 : z < (2 ^ 64 : Int) := by
    have : (2 ^ bw.bits : Int) ≤ 2 ^ 64 := by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    omega
  simp only [zextBv, show ¬(bw.bits ≥ 64) by omega, ite_false]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  unfold Ir.IT.rep at hrep
  have hpos_bw : (0 : Int) < 2 ^ bw.bits := by exact_mod_cast Nat.two_pow_pos bw.bits
  have hm_bw : z % ((2 ^ bw.bits : Nat) : Int) = z := Int.emod_eq_of_lt hlo (by exact_mod_cast hhi)
  have hm_64 : z % ((2 ^ 64 : Nat) : Int) = z := Int.emod_eq_of_lt hlo (by exact_mod_cast hlt64)
  change w.toNat % 2 ^ bw.bits = (z % ((2 ^ bw.bits : Nat) : Int)).toNat at hrep
  rw [hm_bw] at hrep
  rw [hm_64]
  have hzlt : z.toNat < 2 ^ 64 := by
    have : (z.toNat : Int) < (2 ^ 64 : Nat) := by rw [Int.toNat_of_nonneg hlo]; exact hlt64
    exact_mod_cast this
  rw [hrep, Nat.mod_eq_of_lt hzlt]

theorem valRepAt_lowBits_bool {T : Ir.Types} {t : Ir.Ty} {b : Bool} {w : BitVec 64}
    (hk : T.key t = .bool)
    (hv : ValRepAt .lowBits T t (.bool b) w) :
    zextBv 1 w = if b then 1#64 else 0#64 := by
  unfold ValRepAt at hv
  rw [hk] at hv
  obtain ⟨hlsb, _⟩ := hv
  simp only [zextBv, show ¬(1 ≥ 64) by omega, ite_false]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero =>
    simp only [BitVec.getLsbD_setWidth, show 0 < 1 by omega, decide_true, Bool.true_and, hlsb]
    cases b <;> rfl
  | succ k =>
    simp only [BitVec.getLsbD_setWidth, show ¬(k + 1 < 1) by omega, decide_false, Bool.false_and]
    cases b <;> simp [BitVec.getLsbD_one]

theorem valRepAt_lowBits_char {T : Ir.Types} {t : Ir.Ty} {z : Int} {w : BitVec 64}
    (hk : T.key t = .char)
    (hv : ValRepAt .lowBits T t (.int z) w) :
    zextBv 32 w = BitVec.ofInt 64 z := by
  unfold ValRepAt at hv
  rw [hk] at hv
  obtain ⟨h0, h32, hrep⟩ := hv
  simp only [zextBv, show ¬(32 ≥ 64) by omega, ite_false]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hm64 : z % ((2 ^ 64 : Nat) : Int) = z := Int.emod_eq_of_lt h0 (by omega)
  rw [hm64, hrep]
  have hzlt : z.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hzlt]

end A64Leaf