import A64Leaf.SymA64Trace
import A64Leaf.SymIrBlock

set_option autoImplicit false

namespace A64Leaf

def spVarId : Nat := 10000
def fpVarId : Nat := 10001
def lrCurVarId : Nat := 10002

def baseReg (i : Fin 31) : SymExpr := .var (20000 + i.val)

theorem keyEq_valRep {T : Ir.Types} {t1 t2 : Ir.Ty} {v : Ir.Val} {w : BitVec 64}
    (hke : keyEq T (T.key t1) (T.key t2) = true)
    (hv : ValRep T t1 v w) :
    ValRep T t2 v w := by
  unfold ValRep at hv ⊢
  unfold keyEq at hke
  cases h1 : T.key t1 <;> cases h2 : T.key t2 <;> rw [h1, h2] at hke <;> try cases hke
  · simp only [Bool.and_eq_true, beq_iff_eq] at hke
    rw [h1] at hv
    obtain ⟨rfl, hb⟩ := hke
    cases v <;> try exact False.elim hv
    simp only [hb] at hv ⊢
    exact hv
  · rw [h1] at hv; exact hv
  · rw [h1] at hv; exact hv
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hke
    rw [h1] at hv
    cases v <;> try exact False.elim hv
    exact ⟨hke.2, hv.2⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hke
    rw [h1] at hv
    cases v <;> try exact False.elim hv
    exact ⟨hke.2, hv.2⟩

theorem keyEq_valRepAt {T : Ir.Types} {t1 t2 : Ir.Ty} {mode : RepMode} {v : Ir.Val} {w : BitVec 64}
    (hke : keyEq T (T.key t1) (T.key t2) = true)
    (hv : ValRepAt mode T t1 v w) :
    ValRepAt mode T t2 v w := by
  cases mode with
  | canon => exact keyEq_valRep hke hv
  | lowBits =>
    unfold ValRepAt at hv ⊢
    unfold keyEq at hke
    cases h1 : T.key t1 <;> cases h2 : T.key t2 <;> rw [h1, h2] at hke <;> try cases hke
    · simp only [Bool.and_eq_true, beq_iff_eq] at hke
      rw [h1] at hv
      obtain ⟨rfl, hb⟩ := hke
      cases v <;> try exact False.elim hv
      simp only [hb] at hv ⊢
      exact hv
    · rw [h1] at hv; exact hv
    · rw [h1] at hv; exact hv
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hke
      rw [h1] at hv
      cases v <;> try exact False.elim hv
      exact ⟨hke.2, hv.2⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hke
      rw [h1] at hv
      cases v <;> try exact False.elim hv
      exact ⟨hke.2, hv.2⟩

def canonizeExpr (T : Ir.Types) (t : Ir.Ty) (mode : RepMode) (ve : SymExpr) : SymExpr :=
  match mode, T.key t with
  | .lowBits, .int true bw => if bw.bits < 64 then .un (.sext bw.bits) .x ve else ve
  | .lowBits, .int false bw => if bw.bits < 64 then .un (.zext bw.bits) .x ve else ve
  | .lowBits, .bool => .un (.zext 1) .x ve
  | .lowBits, .char => .un (.zext 32) .x ve
  | _, _ => ve

theorem canonize_valRepAt {T : Ir.Types} {t : Ir.Ty} {mode : RepMode} {v : Ir.Val} {w : BitVec 64}
    {ve : SymExpr} {ρ : SymEnv}
    (hve : evalSymExpr ρ ve = w)
    (hv : ValRepAt mode T t v w) :
    ValRep T t v (evalSymExpr ρ (canonizeExpr T t mode ve)) := by
  unfold canonizeExpr
  cases mode with
  | canon =>
    dsimp only
    rw [hve]; exact hv
  | lowBits =>
    cases hk : T.key t with
    | int s bw =>
      cases s with
      | true =>
        dsimp only
        by_cases hlt : bw.bits < 64
        · rw [ite_eq_left hlt]
          simp only [evalSymExpr, evalSymUn, A64.State.maskWidth, hve]
          unfold ValRepAt at hv; rw [hk] at hv
          cases v <;> try exact False.elim hv
          rename_i z
          have hsext := valRepAt_lowBits_sext hk hlt (by unfold ValRepAt; rw [hk]; exact hv)
          unfold ValRep; rw [hk]; exact ⟨hv.1, hsext⟩
        · rw [ite_eq_right hlt, hve]
          have h64 : bw.bits = 64 := by cases bw <;> simp [Ir.IntW.bits] at hlt ⊢
          unfold ValRepAt at hv; rw [hk] at hv
          cases v <;> try exact False.elim hv
          rename_i z
          obtain ⟨hfit, hrep⟩ := hv
          unfold ValRep; rw [hk]
          refine ⟨hfit, ?_⟩
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofInt]
          unfold Ir.IT.rep at hrep
          rw [h64] at hrep
          have hwlt := w.isLt
          rw [Nat.mod_eq_of_lt hwlt] at hrep
          exact hrep
      | false =>
        dsimp only
        by_cases hlt : bw.bits < 64
        · rw [ite_eq_left hlt]
          simp only [evalSymExpr, evalSymUn, A64.State.maskWidth, hve]
          unfold ValRepAt at hv; rw [hk] at hv
          cases v <;> try exact False.elim hv
          rename_i z
          have hzext := valRepAt_lowBits_zext hk hlt (by unfold ValRepAt; rw [hk]; exact hv)
          unfold ValRep; rw [hk]; exact ⟨hv.1, hzext⟩
        · rw [ite_eq_right hlt, hve]
          have h64 : bw.bits = 64 := by cases bw <;> simp [Ir.IntW.bits] at hlt ⊢
          unfold ValRepAt at hv; rw [hk] at hv
          cases v <;> try exact False.elim hv
          rename_i z
          obtain ⟨hfit, hrep⟩ := hv
          unfold ValRep; rw [hk]
          refine ⟨hfit, ?_⟩
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofInt]
          unfold Ir.IT.rep at hrep
          rw [h64] at hrep
          have hwlt := w.isLt
          rw [Nat.mod_eq_of_lt hwlt] at hrep
          exact hrep
    | bool =>
      dsimp only
      simp only [evalSymExpr, evalSymUn, A64.State.maskWidth, hve]
      unfold ValRepAt at hv; rw [hk] at hv
      cases v <;> try exact False.elim hv
      have hbz := valRepAt_lowBits_bool hk (by unfold ValRepAt; rw [hk]; exact hv)
      unfold ValRep; rw [hk]; exact hbz
    | char =>
      dsimp only
      simp only [evalSymExpr, evalSymUn, A64.State.maskWidth, hve]
      unfold ValRepAt at hv; rw [hk] at hv
      cases v <;> try exact False.elim hv
      have hcz := valRepAt_lowBits_char hk (by unfold ValRepAt; rw [hk]; exact hv)
      unfold ValRep; rw [hk]; exact ⟨hv.1, hv.2.1, hcz⟩
    | ref _ _ =>
      dsimp only; rw [hve]; unfold ValRep; rw [hk]; unfold ValRepAt at hv; rw [hk] at hv; dsimp only at hv; cases v <;> exact hv
    | ptr _ _ =>
      dsimp only; rw [hve]; unfold ValRep; rw [hk]; unfold ValRepAt at hv; rw [hk] at hv; dsimp only at hv; cases v <;> exact hv
    | _ => unfold ValRepAt at hv; rw [hk] at hv; exact False.elim hv

theorem exprsMatch_sound {T : Ir.Types} {canonInts : List (Nat × Bool × Nat)}
    {ty : Ir.Ty} {mode : RepMode} {irE a64E : SymExpr} {v : Ir.Val} {ρ : SymEnv}
    (hci : CanonIntsOk ρ canonInts)
    (hm : exprsMatch T canonInts ty mode irE a64E = true)
    (hvr : ValRep T ty v (evalSymExpr ρ irE)) :
    ValRepAt mode T ty v (evalSymExpr ρ a64E) := by
  unfold exprsMatch at hm
  dsimp only at hm
  by_cases heq : (simpCanon canonInts (simpConst irE) == simpCanon canonInts (simpConst a64E)) = true
  · have h := eq_of_beq heq
    have hev := congrArg (evalSymExpr ρ) h
    rw [eval_simpCanon ρ canonInts hci, eval_simpCanon ρ canonInts hci, eval_simpConst, eval_simpConst] at hev
    cases mode with
    | canon => rw [← hev]; exact hvr
    | lowBits =>
      have hv_eq : ValRep T ty v (evalSymExpr ρ a64E) := by rw [← hev]; exact hvr
      unfold ValRep at hv_eq
      unfold ValRepAt
      cases hk : T.key ty with
      | int s bw =>
        rw [hk] at hv_eq
        cases v <;> try exact False.elim hv_eq
        rename_i z
        obtain ⟨hfit, hw⟩ := hv_eq
        refine ⟨hfit, ?_⟩
        rw [hw, BitVec.toNat_ofInt]
        unfold Ir.IT.rep
        have hdvd : (2 ^ bw.bits : Int) ∣ (2 ^ 64 : Int) := by
          have hle : bw.bits ≤ 64 := by cases bw <;> decide
          exact_mod_cast Nat.pow_dvd_pow 2 hle
        have hpos_bw : (0 : Int) < 2 ^ bw.bits := by exact_mod_cast Nat.two_pow_pos bw.bits
        have hnn64 : 0 ≤ z % (2 ^ 64 : Int) := Int.emod_nonneg z (by decide)
        have hnn_bw : 0 ≤ z % (2 ^ bw.bits : Int) := Int.emod_nonneg z (Int.ne_of_gt hpos_bw)
        have hcast : (((z % (2 ^ 64 : Int)).toNat % 2 ^ bw.bits : Nat) : Int) =
            ((z % (2 ^ bw.bits : Int)).toNat : Int) := by
          rw [Int.natCast_emod, Int.toNat_of_nonneg hnn64, Int.toNat_of_nonneg hnn_bw]
          exact Int.emod_emod_of_dvd z hdvd
        exact_mod_cast hcast
      | bool =>
        rw [hk] at hv_eq
        cases v <;> try exact False.elim hv_eq
        rename_i b
        rw [hv_eq]
        dsimp only [ValRepAt]
        cases b <;> exact ⟨rfl, rfl⟩
      | char =>
        rw [hk] at hv_eq
        cases v <;> try exact False.elim hv_eq
        rename_i z
        obtain ⟨h0, h32, hw⟩ := hv_eq
        dsimp only [ValRepAt]
        refine ⟨h0, h32, ?_⟩
        rw [hw, BitVec.toNat_ofInt]
        have hm64 : z % ((2 ^ 64 : Nat) : Int) = z := Int.emod_eq_of_lt h0 (by omega)
        rw [hm64]
        have hlt : z.toNat < 2 ^ 32 := by omega
        exact Nat.mod_eq_of_lt hlt
      | ref _ _ => dsimp only [ValRepAt]; rw [hk] at hv_eq; cases v <;> exact hv_eq
      | ptr _ _ => dsimp only [ValRepAt]; rw [hk] at hv_eq; cases v <;> exact hv_eq
      | _ => rw [hk] at hv_eq; exact False.elim hv_eq
  · rw [ite_eq_right heq] at hm
    cases mode with
    | canon => simp at hm
    | lowBits =>
      cases hk : T.key ty with
      | int s bw =>
        rw [hk] at hm
        have hzeq := eq_of_beq hm
        have hev := congrArg (evalSymExpr ρ) hzeq
        rw [eval_simpConst, eval_simpConst] at hev
        simp only [evalSymExpr, evalSymUn, A64.State.maskWidth,
          eval_simpCanon ρ canonInts hci, eval_simpConst] at hev
        unfold ValRep at hvr; rw [hk] at hvr
        cases v <;> try exact False.elim hvr
        rename_i z
        obtain ⟨hfit, hw⟩ := hvr
        unfold ValRepAt; rw [hk]
        refine ⟨hfit, ?_⟩
        have htn := congrArg BitVec.toNat hev
        have hble : bw.bits ≤ 64 := by cases bw <;> decide
        have htoNat_zext : ∀ x : BitVec 64, (zextBv bw.bits x).toNat = x.toNat % 2 ^ bw.bits := by
          intro x
          unfold zextBv
          split
          · rw [Nat.mod_eq_of_lt (by have := x.isLt; have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 64 ≤ bw.bits); omega)]
          · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
            have h1 := x.isLt
            have h2 : 2 ^ bw.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hble
            exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) h2)
        rw [htoNat_zext, htoNat_zext, hw, BitVec.toNat_ofInt] at htn
        rw [← htn]
        unfold Ir.IT.rep
        have hdvd : (2 ^ bw.bits : Int) ∣ (2 ^ 64 : Int) := by exact_mod_cast Nat.pow_dvd_pow 2 hble
        have hpos_bw : (0 : Int) < 2 ^ bw.bits := by exact_mod_cast Nat.two_pow_pos bw.bits
        have hnn64 : 0 ≤ z % (2 ^ 64 : Int) := Int.emod_nonneg z (by decide)
        have hnn_bw : 0 ≤ z % (2 ^ bw.bits : Int) := Int.emod_nonneg z (Int.ne_of_gt hpos_bw)
        have hcast : (((z % (2 ^ 64 : Int)).toNat % 2 ^ bw.bits : Nat) : Int) =
            ((z % (2 ^ bw.bits : Int)).toNat : Int) := by
          rw [Int.natCast_emod, Int.toNat_of_nonneg hnn64, Int.toNat_of_nonneg hnn_bw]
          exact Int.emod_emod_of_dvd z hdvd
        exact_mod_cast hcast
      | _ => rw [hk] at hm; simp at hm

theorem runPrologueSpills_all_nops_id {c : Code} {fm : FrameMode} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {entryPc : BitVec 64} :
    ∀ (fuel : Nat) (ss sPost : SymState),
      hasNonNopSetup c entryPc fuel ss.pc = false →
      runPrologueSpills c fm spVarId fpVarId initRegs entryPc fuel ss = .ok sPost →
      sPost.regs = ss.regs ∧
      sPost.sp = ss.sp ∧
      sPost.flags = ss.flags ∧
      sPost.memId = ss.memId ∧
      sPost.writes = ss.writes ∧
      sPost.reads = ss.reads ∧
      sPost.pc = entryPc
  | 0, ss, sPost, hnop, hrun => by
    unfold hasNonNopSetup at hnop
    unfold runPrologueSpills at hrun
    simp only [hnop, Bool.false_eq_true, ite_false, Except.ok.injEq] at hrun
    subst hrun
    have heq : ss.pc = entryPc := by
      cases h : (ss.pc == entryPc)
      · exfalso; simp [bne, h] at hnop
      · exact eq_of_beq h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, heq⟩
  | fuel + 1, ss, sPost, hnop, hrun => by
    unfold hasNonNopSetup at hnop
    unfold runPrologueSpills at hrun
    by_cases heq : (ss.pc == entryPc) = true
    · rw [ite_eq_left heq] at hrun; simp only [Except.ok.injEq] at hrun; subst hrun
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, eq_of_beq heq⟩
    · rw [ite_eq_right heq] at hnop hrun
      by_cases hin : c.inBounds ss.pc 4 = true
      · simp only [hin, Bool.not_true, Bool.false_eq_true, ite_false] at hnop hrun
        cases hdec : c.decodeAt ss.pc with
        | none => rw [hdec] at hnop; cases hnop
        | some p =>
          obtain ⟨w, ins⟩ := p
          rw [hdec] at hnop hrun
          cases ins with
          | hint hk =>
            cases hk with
            | nop =>
              dsimp only at hnop hrun
              have hstep : symStepA64 fm spVarId fpVarId initRegs ss w (.hint .nop) = .ok (.next ss.advance) := rfl
              rw [hstep] at hrun
              simp only [isAllowedPrologueSetup, Bool.not_true, Bool.false_eq_true, ite_false,
                SymState.advance, beq_self_eq_true, Bool.and_self, ite_true] at hrun
              exact runPrologueSpills_all_nops_id fuel ss.advance sPost hnop hrun
            | _ => cases hnop
          | _ => cases hnop
      · simp [hin] at hnop

theorem readSymPlace_sound {T : Ir.Types} {L : Layout} {c : Code}
    {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr}
    {ρ : SymEnv} {ss : SymState} {a : A64.State} {b : CutBinding} {a64E : SymExpr}
    (hLOk : L.Ok c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (_hspDelta : (L.entrySp.toNat : Int) + L.frameMode.bodySpDelta = (a.sp.toNat : Int))
    (_hspExpr : spDeltaWithFp L.frameMode spVarId fpVarId ss.sp = some L.frameMode.bodySpDelta)
    (hread : readSymPlace L.frameMode spVarId fpVarId ss b.place = some a64E)
    (hns_ok : match b.place with
      | .slotSp _ sz => isNarrowSigned T b.ty = true → sz < 8 → b.mode = .lowBits
      | .addr _ total => L.frameMode.totalSize = total
      | _ => True) :
    CutPlaceOk T L a b ∧ readPlace a b.place = some (evalSymExpr ρ a64E) := by
  unfold readSymPlace at hread
  cases hp : b.place with
  | reg r =>
    rw [hp] at hread
    dsimp only at hread
    by_cases hlt : r.toNat < 31
    · rw [ite_eq_left hlt] at hread
      simp only [Option.some.injEq] at hread; subst hread
      refine ⟨by unfold CutPlaceOk; rw [hp]; exact hlt, ?_⟩
      unfold readPlace; dsimp only; rw [ite_eq_left hlt]
      exact congrArg some (hrel.readGpr r .x)
    · rw [ite_eq_right hlt] at hread; cases hread
  | const v =>
    rw [hp] at hread
    dsimp only at hread
    simp only [Option.some.injEq] at hread; subst hread
    exact ⟨by unfold CutPlaceOk; rw [hp]; trivial, rfl⟩
  | addr off total =>
    rw [hp] at hread hns_ok
    dsimp only at hread
    simp only [Option.some.injEq] at hread; subst hread
    refine ⟨by unfold CutPlaceOk; rw [hp]; exact hns_ok, ?_⟩
    unfold readPlace
    dsimp only
    rw [eval_symAddrOffset, hrel.2.1]
  | slotSp off sz =>
    rw [hp] at hread
    dsimp only at hread
    cases hmw : mwOfSize sz with
    | none => rw [hmw] at hread; cases hread
    | some mw =>
      rw [hmw] at hread
      cases hfm : L.frameMode with
      | frameless => rw [hfm] at hread; cases hread
      | leafFrame locals hls =>
        rw [hfm] at hread _hspExpr
        dsimp only at hread
        let addr := symAddrOffset ss.sp (BitVec.ofNat 64 off)
        cases hcls : classifyAddr (.leafFrame locals hls) spVarId fpVarId addr sz with
        | none => rw [hcls] at hread; cases hread
        | some sp =>
          cases sp with
          | irMem => rw [hcls] at hread; cases hread
          | frame =>
            rw [hcls] at hread
            have hsz_ok : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8 := by
              cases sz with
              | zero => cases hmw
              | succ n =>
                match n with
                | 0 => exact Or.inl rfl
                | 1 => exact Or.inr (Or.inl rfl)
                | 3 => exact Or.inr (Or.inr (Or.inl rfl))
                | 7 => exact Or.inr (Or.inr (Or.inr rfl))
                | 2 | 4 | 5 | 6 | _ + 8 => simp [mwOfSize] at hmw
            have hmw_b : mw.bytes = sz := by
              rcases hsz_ok with rfl | rfl | rfl | rfl <;> simp [mwOfSize] at hmw <;> subst hmw <;> rfl
            have hfp' : ρ.vars fpVarId = L.savedFpAddr := hfp_var (by rw [hfm]; intro hc; cases hc)
            have haddr_eval : evalSymExpr ρ addr = a.sp + BitVec.ofNat 64 off := by
              simp only [addr, symAddrOffset, eval_simpConst, evalSymExpr, evalSymBin, A64.State.maskWidth, hrel.2.1]
            have hcont := classifyAddr_frame_contains hfm hLOk hsp_var (by rw [← hfm]; exact hfp_var) hcls
            rw [haddr_eval] at hcont
            have hrel_addr : ∃ ra, frameAddrRel (.leafFrame locals hls) spVarId fpVarId addr = some ra ∧
                -((16 + locals : Nat) : Int) ≤ ra ∧ ra + (mw.bytes : Int) ≤ -16 := by
              unfold classifyAddr at hcls
              cases hra : frameAddrRel (.leafFrame locals hls) spVarId fpVarId addr with
              | none => rw [hra] at hcls; simp at hcls
              | some ra =>
                rw [hra] at hcls; dsimp only at hcls
                split at hcls
                · rename_i hbd
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
                  exact ⟨ra, rfl, hbd.1, by omega⟩
                · cases hcls
            obtain ⟨ra, hra, hlo, hhi⟩ := hrel_addr
            have hfw := hrel.2.2.2.2.2.2.2.1.load hfm rfl hLOk hsp_var hfp' addr ra mw false .x a64E (fun _ => rfl)
              (by rw [hfm]; exact hra)
              (by rw [hfm]; exact hlo) hhi
              (by rw [haddr_eval, hmw_b]; exact hcont)
              (by rw [hfm]; exact hread)
            simp only [Bool.false_eq_true, ite_false, haddr_eval] at hfw
            have hslot : readPlace a (.slotSp off sz) = some (evalSymExpr ρ a64E) := by
              unfold readPlace; dsimp only
              rw [readSlot_eq_readMem a (a.sp + BitVec.ofNat 64 off) sz mw hmw]
              exact hfw
            have hns : isNarrowSigned T b.ty = true → sz < 8 → b.mode = .lowBits := by
              rw [hp] at hns_ok; exact hns_ok
            exact ⟨by unfold CutPlaceOk; rw [hp]; exact ⟨hsz_ok, hcont, hns⟩, hslot⟩

def CutSpecOk (T : Ir.Types) (c : Code) (tenv : TrapEnv) (fm : FrameMode) (cs : CutSpec) : Prop :=
  cs.spDelta = fm.bodySpDelta ∧
  cs.pc.toNat % 4 = 0 ∧
  c.inBounds cs.pc 4 = true ∧
  (decodeTrapStub c tenv cs.pc).isSome = false ∧
  ∀ b ∈ cs.bindings,
    match b.place with
    | .reg r => r.toNat < 31
    | .slotSp off sz =>
        match fm with
        | .frameless => False
        | .leafFrame locals hls =>
            (sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8) ∧
            off + sz ≤ locals ∧ hls.apart 0 off sz = true ∧
            (isNarrowSigned T b.ty = true → sz < 8 → b.mode = .lowBits)
    | .const _ => True
    | .addr _ total => fm.totalSize = total

theorem slotHolds_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr}
    {ρ : SymEnv} {ss : SymState} {a : A64.State} {addr old : SymExpr}
    (hLOk : L.Ok c) (hsp : ρ.vars spVarId = L.entrySp)
    (hfp : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (h : slotHolds L.frameMode spVarId fpVarId ss.writes addr old = true) :
    L.frameMode ≠ .frameless ∧ L.localsSpan.contains (evalSymExpr ρ addr) 8 = true ∧
      a.readU64 (evalSymExpr ρ addr) = some (evalSymExpr ρ old) := by
  unfold slotHolds at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, hl⟩ := h
  replace hc := eq_of_beq hc
  have hne : L.frameMode ≠ .frameless := by
    intro hf; rw [hf] at hc; cases hc
  have hcont := classifyAddr_frame_contains rfl hLOk hsp hfp hc
  refine ⟨hne, hcont, ?_⟩
  cases hlk : lookupFrameLoad L.frameMode spVarId fpVarId ss.writes addr .x false .x with
  | none => rw [hlk] at hl; cases hl
  | some e =>
    rw [hlk] at hl
    have he : evalSymExpr ρ e = evalSymExpr ρ old := by
      rw [← eval_simpConst ρ e, eq_of_beq hl, eval_simpConst]
    cases hfm : L.frameMode with
    | frameless => exact absurd hfm hne
    | leafFrame n hls =>
      unfold classifyAddr at hc
      rw [hfm] at hc
      cases hra : frameAddrRel (.leafFrame n hls) spVarId fpVarId addr with
      | none => rw [hra] at hc; cases hc
      | some ra =>
        rw [hra] at hc
        dsimp only at hc
        split at hc
        · rename_i hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          have hw := hrel.2.2.2.2.2.2.2.1.load hfm rfl hLOk hsp (hfp hne) addr ra .x false .x e (fun _ => rfl) (by rw [hfm]; exact hra)
            (by rw [hfm]; exact hb.1) hb.2 hcont hlk
          rw [← he]
          exact hw
        · cases hc

theorem eval_slotAddr {L : Layout} {ρ : SymEnv} {fpVarId : Nat} (off : Nat) (hfp : ρ.vars fpVarId = L.savedFpAddr) :
    evalSymExpr ρ (slotAddr fpVarId off) = L.savedFpAddr - BitVec.ofNat 64 off := by
  unfold slotAddr
  rw [eval_symAddrOffset, BitVec.sub_eq_add_neg, ← hfp]
  rfl

theorem calleeSavedIdx_mem {r : A64.Reg} (hr : r ∈ calleeSavedNoLr) :
    ∃ i ∈ calleeSavedIdx, r = BitVec.ofNat 5 i.val := by
  revert r
  decide

theorem checkCalleeSavedState_kept {fm : FrameMode} {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr}
    {ss : SymState} {to : Option (List (Fin 31 × Nat))}
    (hOk : checkCalleeSavedState fm spVarId fpVarId initRegs ss to = .ok ()) :
    (∀ i ∈ calleeSavedIdx, regKept fm spVarId fpVarId initRegs ss to i = true) ∧
      (fm = .frameless → to.isSome = true →
        simpConst (ss.regs ⟨30, by decide⟩) = simpConst (initRegs ⟨30, by decide⟩)) := by
  unfold checkCalleeSavedState at hOk
  cases hf : calleeSavedIdx.find? (fun i => !regKept fm spVarId fpVarId initRegs ss to i) with
  | some i => rw [hf] at hOk; cases hOk
  | none =>
    rw [hf] at hOk
    refine ⟨fun i hi => ?_, fun h1 h2 => ?_⟩
    · have := List.find?_eq_none.mp hf i hi
      simpa using this
    · dsimp only at hOk
      split at hOk
      · cases hOk
      · rename_i hn
        cases he : (simpConst (ss.regs ⟨30, by decide⟩) == simpConst (initRegs ⟨30, by decide⟩)) with
        | true => exact eq_of_beq he
        | false => exact absurd (by rw [h1, h2, bne, he]; rfl) hn

theorem readReg_idx {a : A64.State} (i : Fin 31) : readReg a (BitVec.ofNat 5 i.val) = a.gprs i := by
  have hi := i.isLt
  have htn : (BitVec.ofNat 5 i.val).toNat = i.val := by rw [BitVec.toNat_ofNat]; omega
  unfold readReg A64.State.readGpr
  simp only [htn, hi, dite_true]
  rfl

theorem A64FrameRel.same {L : Layout} {c : Code} {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr}
    {ρ : SymEnv} {ss : SymState} {a : A64.State} (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    {i : Fin 31} {e : SymExpr} (h : (simpConst (ss.regs i) == simpConst e) = true) :
    a.gprs i = evalSymExpr ρ e := by
  rw [hrel.2.2.2.1 i, ← eval_simpConst ρ (ss.regs i), eq_of_beq h, eval_simpConst]

theorem calleeSavedIdx_fp {i : Fin 31} (hi : i ∈ calleeSavedIdx) :
    (BitVec.ofNat 5 i.val == A64.Reg.fp) = (i.val == 29) ∧ (BitVec.ofNat 5 i.val == A64.Reg.lr) = false ∧
      (BitVec.ofNat 5 i.val).toNat = i.val := by
  revert i
  decide

theorem checkCalleeSavedState_ok_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ss : SymState} {saved : List (Fin 31 × Nat)} {ρ : SymEnv} {a0 a : A64.State}
    (hLOk : L.Ok c) (hsp : ρ.vars spVarId = L.entrySp)
    (hOk : checkCalleeSavedState L.frameMode spVarId fpVarId initRegs ss (some saved) = .ok ())
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hregs0 : ∀ i : Fin 31, evalSymExpr ρ (initRegs i) = a0.gprs i) :
    CalleeSavedOk L saved a0 a := by
  obtain ⟨hk, hlr⟩ := checkCalleeSavedState_kept hOk
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨i, hi, rfl⟩ := calleeSavedIdx_mem hr
    obtain ⟨hfp1, hlr1, htn⟩ := calleeSavedIdx_fp hi
    have h := hk i hi
    unfold regKept at h
    rw [hfp1, hlr1, htn, readReg_idx, readReg_idx]
    cases h29 : (i.val == 29) with
    | true =>
      have hi29 : i = ⟨29, by decide⟩ := Fin.ext (eq_of_beq h29)
      subst hi29
      cases hfm : L.frameMode with
      | frameless =>
        rw [hfm] at h
        exact (hrel.same h).trans (hregs0 _)
      | leafFrame n hls =>
        rw [hfm] at h
        obtain ⟨h1, _⟩ := hrel.2.2.2.2.2.2.2.2 n hls hfm
        rw [hregs0] at h1
        exact ⟨h1, (hrel.same h).trans (hfp_var (by rw [hfm]; exact fun hc => nomatch hc))⟩
    | false =>
      rw [h29] at h
      simp only [Bool.false_eq_true, ite_false] at h
      cases hs : slotOf saved i.val with
      | none =>
        rw [hs] at h
        have he := (hrel.same h).trans (hregs0 _)
        cases hfm : L.frameMode with
        | frameless => exact he
        | leafFrame n hls => exact he
      | some off =>
        rw [hs] at h
        obtain ⟨hne, _, hm⟩ := slotHolds_sound hLOk hsp hfp_var hrel h
        rw [eval_slotAddr off (hfp_var hne), hregs0] at hm
        cases hfm : L.frameMode with
        | frameless => exact absurd hfm hne
        | leafFrame n hls => exact hm
  · obtain rfl := List.mem_singleton.mp hr
    cases hfm : L.frameMode with
    | frameless =>
      have := hrel.same (i := ⟨30, by decide⟩) (beq_iff_eq.mpr (hlr hfm rfl))
      exact (this.trans (hregs0 _))
    | leafFrame n hls =>
      obtain ⟨_, h1⟩ := hrel.2.2.2.2.2.2.2.2 n hls hfm
      rw [hregs0] at h1
      exact h1

theorem checkCalleeSavedState_trap_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ss : SymState} {ρ : SymEnv} {a0 a : A64.State}
    (hLOk : L.Ok c) (hsp : ρ.vars spVarId = L.entrySp)
    (hOk : checkCalleeSavedState L.frameMode spVarId fpVarId initRegs ss none = .ok ())
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hregs0 : ∀ i : Fin 31, evalSymExpr ρ (initRegs i) = a0.gprs i) :
    CalleeSavedTrapOk L a0 a := by
  obtain ⟨hk, _⟩ := checkCalleeSavedState_kept hOk
  intro r hr
  obtain ⟨i, hi, rfl⟩ := calleeSavedIdx_mem hr
  obtain ⟨hfp1, _, _⟩ := calleeSavedIdx_fp hi
  have h := hk i hi
  unfold regKept at h
  rw [hfp1, readReg_idx, readReg_idx]
  cases h29 : (i.val == 29) with
  | true =>
    have hi29 : i = ⟨29, by decide⟩ := Fin.ext (eq_of_beq h29)
    subst hi29
    cases hfm : L.frameMode with
    | frameless =>
      rw [hfm] at h
      exact (hrel.same h).trans (hregs0 _)
    | leafFrame n hls =>
      rw [hfm] at h
      obtain ⟨h1, _⟩ := hrel.2.2.2.2.2.2.2.2 n hls hfm
      rw [hregs0] at h1
      exact ⟨h1, (hrel.same h).trans (hfp_var (by rw [hfm]; exact fun hc => nomatch hc))⟩
  | false =>
    rw [h29] at h
    simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true] at h
    rcases h with h | h
    · have he := (hrel.same h).trans (hregs0 _)
      cases hfm : L.frameMode with
      | frameless => exact he
      | leafFrame n hls => exact .inl he
    · obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h
      obtain ⟨hne, hin, hm⟩ := slotHolds_sound hLOk hsp hfp_var hrel hw
      rw [hregs0] at hm
      cases hfm : L.frameMode with
      | frameless => exact absurd hfm hne
      | leafFrame n hls => exact .inr ⟨_, hin, hm⟩

theorem checkMatchPair_cut_sound {M : Ir.Module} {L : Layout} {c : Code} {tenv : TrapEnv}
    {f : Ir.FnId} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {canonInts : List (Nat × Bool × Nat)} {blk : Ir.Bid}
    {b0HasSetup : Bool}
    {ao : A64Outcome} {io : IrSymOutcome} {cs' : CutSpec}
    {tgtBlk : Ir.Bid} {irArgs : List (Ir.Vid × Ir.Ty × SymExpr)}
    {irEnv' : Ir.Env} {m' : Ir.Mem} {ρ : SymEnv} {a0 a' : A64.State}
    (hLOk : L.Ok c)
    (hcsOk : CutSpecOk M.tab.types c tenv L.frameMode cs')
    (hOk : checkMatchPair M L.frameMode spVarId fpVarId initRegs canonInts blk b0HasSetup ao io = .ok ())
    (haoEnd : ao.end_ = .atCut cs') (hioEnd : io.end_ = .jump tgtBlk irArgs)
    (haoPc : ao.state.pc = cs'.pc)
    (ha : evalSymCond ρ ao.cond = true) (hi : evalSymCond ρ io.cond = true)
    (hci : CanonIntsOk ρ canonInts)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ao.state a')
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hregs0 : ∀ i : Fin 31, evalSymExpr ρ (initRegs i) = a0.gprs i)
    (hargs : ∀ p ∈ irArgs, ∃ v, irEnv'[p.1]? = some v ∧ ValRep M.tab.types p.2.1 v (evalSymExpr ρ p.2.2))
    (hmOk : m'.Ok) (hdisj : DisjointMem L m') (hcmt : CodeMatchesText c m')
    (hagree : MemAgree m' a') :
    0 < ao.steps ∧
    writeListsEq ao.state.writes io.writes = true ∧
    readsCovered ao.state.reads io.reads = true ∧
    cs'.blk = tgtBlk ∧
    (cs'.blk = 0 → b0HasSetup = false) ∧
    CutRel M.tab.types L c f cs' a0 ⟨[⟨f, tgtBlk, 0, irEnv', [], .none⟩], m'⟩ a' := by
  obtain ⟨hsteps, hwr, hrd⟩ := checkMatchPair_sound_aux hOk ρ ha hi
  unfold checkMatchPair at hOk
  have hboth : evalSymCond ρ (normCond (simpAnd ao.cond io.cond)) = true := by
    rw [eval_normCond, eval_simpAnd, ha, hi]; rfl
  have hnu : unsat (normCond (simpAnd ao.cond io.cond)) = false := by
    cases hu : unsat (normCond (simpAnd ao.cond io.cond)) with
    | false => rfl
    | true => have := unsat_sound _ hu ρ; rw [hboth] at this; cases this
  have hstne : (ao.steps == 0) = false := by
    cases hst : ao.steps with
    | zero => omega
    | succ _ => rfl
  simp only [hnu, Bool.false_eq_true, ite_false, hstne, hwr, hrd, Bool.not_true,
    Bind.bind, Except.bind, haoEnd, hioEnd] at hOk
  by_cases hbt : (cs'.blk != tgtBlk || (cs'.blk == 0 && b0HasSetup)) = true
  · rw [ite_eq_left hbt] at hOk; cases hOk
  have ⟨hblk_eq, hno_b0⟩ : cs'.blk = tgtBlk ∧ (cs'.blk = 0 → b0HasSetup = false) := by
    cases h1 : (cs'.blk == tgtBlk) <;> cases h2 : (cs'.blk == 0) <;> cases h3 : b0HasSetup
    · exfalso; exact hbt (by simp [bne, h1, h2, h3])
    · exfalso; exact hbt (by simp [bne, h1, h2, h3])
    · exfalso; exact hbt (by simp [bne, h1, h2, h3])
    · exfalso; exact hbt (by simp [bne, h1, h2, h3])
    · exact ⟨eq_of_beq h1, fun h0 => by simp [h0] at h2⟩
    · exact ⟨eq_of_beq h1, fun h0 => by simp [h0] at h2⟩
    · exact ⟨eq_of_beq h1, fun _ => rfl⟩
    · exfalso; exact hbt (by simp [bne, h1, h2, h3])
  rw [ite_eq_right hbt] at hOk
  cases hspd : isConstSpDelta ao.state.sp spVarId with
  | none => rw [hspd] at hOk; cases hOk
  | some d =>
    rw [hspd] at hOk; dsimp only at hOk
    by_cases hdn : (d != cs'.spDelta) = true
    · rw [ite_eq_left hdn] at hOk; cases hOk
    have hdeq : d = cs'.spDelta := by
      cases hb : (d == cs'.spDelta)
      · exfalso; exact hdn (by simp [bne, hb])
      · exact eq_of_beq hb
    subst hdeq
    rw [ite_eq_right hdn] at hOk
    cases hcs_r : checkCalleeSavedState L.frameMode spVarId fpVarId initRegs ao.state (some cs'.saved) with
    | error e => rw [hcs_r] at hOk; cases hOk
    | ok _ =>
      rw [hcs_r] at hOk; dsimp only at hOk
      have hcsOk' := checkCalleeSavedState_ok_sound hLOk hsp_var hcs_r hrel hfp_var hregs0
      have hsp_eval : a'.sp = L.entrySp + BitVec.ofInt 64 cs'.spDelta := by
        rw [hrel.2.1, isConstSpDelta_eval_eq hspd, hsp_var]
      have hsp_int : (L.entrySp.toNat : Int) + cs'.spDelta = (a'.sp.toNat : Int) := by
        rw [hsp_eval, hcsOk.1]
        have hm := hLOk.2.2.2.2.2.2.2.2.2.2
        cases hfm : L.frameMode with
        | frameless =>
          simp only [FrameMode.bodySpDelta, FrameMode.totalSize, show (-(0 : Nat) : Int) = 0 from rfl,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          omega
        | leafFrame locals hls =>
          rw [hfm] at hm
          have h16 := hm.2.2.2.2
          have hle4096 := hm.2.1
          have hspLt := L.entrySp.isLt
          simp only [FrameMode.bodySpDelta, FrameMode.totalSize]
          have hneg : L.entrySp + BitVec.ofInt 64 (-(16 + locals : Nat)) = L.entrySp - BitVec.ofNat 64 (16 + locals) := by
            rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
          rw [hneg, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 + locals < 2 ^ 64 by omega)]
          omega
      have hsp_align : a'.sp.toNat % 16 = 0 := by
        rw [hsp_eval, hcsOk.1]
        apply spDelta_mod16_align hLOk.2.2.2.2.2.2.2.2.1
        have hm := hLOk.2.2.2.2.2.2.2.2.2.2
        cases hfm : L.frameMode with
        | frameless => simp [FrameMode.bodySpDelta, FrameMode.totalSize]
        | leafFrame locals hls =>
          rw [hfm] at hm
          have hloc16 := hm.1
          simp only [FrameMode.bodySpDelta, FrameMode.totalSize]
          omega
      have hsp_wf : spDeltaWithFp L.frameMode spVarId fpVarId ao.state.sp = some L.frameMode.bodySpDelta := by
        rw [← hcsOk.1]
        cases hfm : L.frameMode with
        | frameless => unfold spDeltaWithFp; exact hspd
        | leafFrame locals hls =>
          unfold spDeltaWithFp
          unfold isConstSpDelta at hspd
          unfold frameAddrRel
          cases hs : simpConst ao.state.sp with
          | var id =>
            rw [hs] at hspd; dsimp only at hspd ⊢
            split at hspd
            · rename_i heq; rw [ite_eq_left heq]; exact hspd
            · cases hspd
          | bin op wd lhs rhs =>
            rw [hs] at hspd
            cases op <;> cases wd <;> cases lhs <;> cases rhs <;> simp only at hspd ⊢ <;> try cases hspd
            · rename_i id cv; split at hspd
              · rename_i heq; rw [ite_eq_left heq]; exact hspd
              · cases hspd
            · rename_i id cv; split at hspd
              · rename_i heq; rw [ite_eq_left heq]; exact hspd
              · cases hspd
          | _ => rw [hs] at hspd; cases hspd
      have hbinds_loop : ∀ (bs : List CutBinding),
          forIn (m := Except Refusal) bs PUnit.unit (fun b _ =>
            match irArgs.find? (fun x => x.fst == b.vid),
                  readSymPlace L.frameMode spVarId fpVarId ao.state b.place with
            | some (_, ty, irE), some a64E =>
              if !keyEq M.tab.types (M.tab.types.key ty) (M.tab.types.key b.ty) then
                Except.error (Refusal.symMismatch blk s!"binding %{b.vid} type differs")
              else if !exprsMatch M.tab.types canonInts ty b.mode irE a64E then
                Except.error (Refusal.symMismatch blk s!"binding %{b.vid} differs")
              else pure (ForInStep.yield PUnit.unit)
            | _, _ => Except.error (Refusal.badLocHint blk b.vid "missing binding at cut")) = Except.ok PUnit.unit →
          (∀ b ∈ bs, match b.place with
            | .slotSp _ sz => isNarrowSigned M.tab.types b.ty = true → sz < 8 → b.mode = .lowBits
            | .addr _ total => L.frameMode.totalSize = total
            | _ => True) →
          ∀ b ∈ bs,
            CutPlaceOk M.tab.types L a' b ∧
            ∃ (v : Ir.Val) (w : BitVec 64),
              irEnv'[b.vid]? = some v ∧ readPlace a' b.place = some w ∧ ValRepAt b.mode M.tab.types b.ty v w := by
        intro bs hloop hns_bs
        induction bs with
        | nil => exact fun _ h => nomatch h
        | cons b bs ih =>
          rw [List.forIn_cons] at hloop
          cases hf : irArgs.find? (fun x => x.fst == b.vid) with
          | none => rw [hf] at hloop; cases hloop
          | some p =>
            obtain ⟨pv, ty, irE⟩ := p
            rw [hf] at hloop
            cases hrp : readSymPlace L.frameMode spVarId fpVarId ao.state b.place with
            | none => rw [hrp] at hloop; cases hloop
            | some a64E =>
              rw [hrp] at hloop
              dsimp only at hloop
              by_cases hke : (!keyEq M.tab.types (M.tab.types.key ty) (M.tab.types.key b.ty)) = true
              · rw [ite_eq_left hke] at hloop; cases hloop
              rw [ite_eq_right hke] at hloop
              have hke_t : keyEq M.tab.types (M.tab.types.key ty) (M.tab.types.key b.ty) = true := by
                cases hx : keyEq M.tab.types (M.tab.types.key ty) (M.tab.types.key b.ty)
                · exfalso; exact hke (by simp [hx])
                · rfl
              by_cases hem : (!exprsMatch M.tab.types canonInts ty b.mode irE a64E) = true
              · rw [ite_eq_left hem] at hloop; cases hloop
              rw [ite_eq_right hem] at hloop
              have hem_t : exprsMatch M.tab.types canonInts ty b.mode irE a64E = true := by
                cases hx : exprsMatch M.tab.types canonInts ty b.mode irE a64E
                · exfalso; exact hem (by simp [hx])
                · rfl
              simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hloop
              have htail := ih hloop (fun x hx => hns_bs x (List.mem_cons_of_mem _ hx))
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hmem
              · have hp_mem : (pv, ty, irE) ∈ irArgs := List.mem_of_find?_eq_some hf
                have hpv_eq : pv = x.vid := eq_of_beq (by simpa using List.find?_some hf)
                obtain ⟨v, hget, hvr⟩ := hargs (pv, ty, irE) hp_mem
                rw [hpv_eq] at hget
                have ⟨hcp, hr_a⟩ := readSymPlace_sound hLOk hsp_var hfp_var hrel
                  (by rw [← hcsOk.1]; exact hsp_int) hsp_wf hrp (hns_bs x List.mem_cons_self)
                have hv_at := keyEq_valRepAt hke_t (exprsMatch_sound hci hem_t hvr)
                exact ⟨hcp, v, evalSymExpr ρ a64E, hget, hr_a, hv_at⟩
              · exact htail x hmem
      have hfi_ok : forIn (m := Except Refusal) cs'.bindings PUnit.unit (fun b _ =>
            match irArgs.find? (fun x => x.fst == b.vid),
                  readSymPlace L.frameMode spVarId fpVarId ao.state b.place with
            | some (_, ty, irE), some a64E =>
              if !keyEq M.tab.types (M.tab.types.key ty) (M.tab.types.key b.ty) then
                Except.error (Refusal.symMismatch blk s!"binding %{b.vid} type differs")
              else if !exprsMatch M.tab.types canonInts ty b.mode irE a64E then
                Except.error (Refusal.symMismatch blk s!"binding %{b.vid} differs")
              else pure (ForInStep.yield PUnit.unit)
            | _, _ => Except.error (Refusal.badLocHint blk b.vid "missing binding at cut")) = Except.ok PUnit.unit := by
        generalize hfi_eq : forIn (m := Except Refusal) cs'.bindings PUnit.unit (fun b _ =>
            match irArgs.find? (fun x => x.fst == b.vid),
                  readSymPlace L.frameMode spVarId fpVarId ao.state b.place with
            | some (_, ty, irE), some a64E =>
              if !keyEq M.tab.types (M.tab.types.key ty) (M.tab.types.key b.ty) then
                Except.error (Refusal.symMismatch blk s!"binding %{b.vid} type differs")
              else if !exprsMatch M.tab.types canonInts ty b.mode irE a64E then
                Except.error (Refusal.symMismatch blk s!"binding %{b.vid} differs")
              else pure (ForInStep.yield PUnit.unit)
            | _, _ => Except.error (Refusal.badLocHint blk b.vid "missing binding at cut")) = res at hOk ⊢
        cases res with
        | error e => cases hOk
        | ok u => cases u; rfl
      have hns_all : ∀ b ∈ cs'.bindings, match b.place with
          | .slotSp _ sz => isNarrowSigned M.tab.types b.ty = true → sz < 8 → b.mode = .lowBits
          | .addr _ total => L.frameMode.totalSize = total
          | _ => True := by
        intro b hb
        have hbp := hcsOk.2.2.2.2 b hb
        cases hpl : b.place with
        | reg _ => trivial
        | const _ => trivial
        | addr off total => rw [hpl] at hbp; exact hbp
        | slotSp off sz =>
          rw [hpl] at hbp
          cases hfm : L.frameMode with
          | frameless => rw [hfm] at hbp; exact False.elim hbp
          | leafFrame _ _ => rw [hfm] at hbp; exact hbp.2.2.2
      have hpc_cs : a'.pc = cs'.pc := hrel.1.trans haoPc
      refine ⟨hsteps, hwr, hrd, hblk_eq, hno_b0,
        rfl, hblk_eq.symm, rfl, rfl, rfl, hpc_cs, hsp_int, hsp_align, hLOk,
        hmOk, hdisj, hrel.2.2.2.2.2.1, hcmt, hrel.2.2.2.2.2.2.1, hagree, hcsOk',
        hbinds_loop cs'.bindings hfi_ok hns_all⟩


theorem decodeCallHandlerLoop_none_of_not_stub_instr {c : Code} {hpc : BitVec 64}
    {fuel : Nat} {pc : BitVec 64} {w : BitVec 32} {instr : A64.Instr}
    (hdec : c.decodeAt pc = some (w, instr))
    (hnot_bl : ∀ imm26, instr ≠ .bl imm26)
    (hnot_mov : ∀ op wd rd imm16 hw, instr ≠ .movWide op wd rd imm16 hw)
    (hnot_orr : ∀ op wd rd rn n immr imms, instr ≠ .logicImm op wd rd rn n immr imms) :
    decodeCallHandlerLoop c hpc fuel pc none none = none := by
  cases fuel with
  | zero => rfl
  | succ n =>
    unfold decodeCallHandlerLoop
    split
    · rfl
    · rw [hdec]
      cases instr with
      | bl imm26 => exact absurd rfl (hnot_bl imm26)
      | movWide op wd rd imm16 hw => exact absurd rfl (hnot_mov op wd rd imm16 hw)
      | logicImm op wd rd rn n immr imms => exact absurd rfl (hnot_orr op wd rd rn n immr imms)
      | _ => rfl

theorem decodeTrapStub_none_of_instr {c : Code} {tenv : TrapEnv} {pc : BitVec 64}
    {w : BitVec 32} {instr : A64.Instr}
    (hdec : c.decodeAt pc = some (w, instr))
    (hnot_brk : ∀ imm, instr ≠ .brk imm)
    (hnot_udf : ∀ imm, instr ≠ .udf imm)
    (hnot_bl : ∀ imm26, instr ≠ .bl imm26)
    (hnot_mov : ∀ op wd rd imm16 hw, instr ≠ .movWide op wd rd imm16 hw)
    (hnot_orr : ∀ op wd rd rn n immr imms, instr ≠ .logicImm op wd rd rn n immr imms) :
    (decodeTrapStub c tenv pc).isSome = false := by
  unfold decodeTrapStub
  split
  · rfl
  · rw [hdec]
    cases instr with
    | brk imm => exact absurd rfl (hnot_brk imm)
    | udf imm => exact absurd rfl (hnot_udf imm)
    | _ =>
      dsimp only
      cases hhp : tenv.handlerPc with
      | none => rfl
      | some hpc =>
        dsimp only
        split
        · rfl
        · rw [decodeCallHandlerLoop_none_of_not_stub_instr hdec hnot_bl hnot_mov hnot_orr]; rfl

theorem prologue_setup_not_trapStub {c : Code} {tenv : TrapEnv} {pc : BitVec 64}
    {w : BitVec 32} {instr : A64.Instr}
    (hdec : c.decodeAt pc = some (w, instr))
    (hallow : isAllowedPrologueSetup instr = true) :
    (decodeTrapStub c tenv pc).isSome = false := by
  cases instr <;> simp [isAllowedPrologueSetup] at hallow <;>
    exact decodeTrapStub_none_of_instr hdec
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)

theorem A64SymTrace.cut_spec {c : Code} {tenv : TrapEnv} {fm : FrameMode}
    {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr} {cuts : List CutSpec}
    {ss : SymState} {ao : A64Outcome} {cs' : CutSpec}
    (htr : A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss ao)
    (hend : ao.end_ = .atCut cs') :
    cs' ∈ cuts ∧ ao.state.pc = cs'.pc := by
  induction htr with
  | stub _ _ => cases hend
  | ret _ _ _ _ => cases hend
  | cut _ hfind _ =>
    cases hend
    exact ⟨List.mem_of_find?_eq_some hfind, (eq_of_beq (by simpa using List.find?_some hfind)).symm⟩
  | next _ _ _ _ _ ih => exact ih hend
  | ones _ _ ih => exact ih hend
  | quad _ _ ih => exact ih hend
  | jump _ _ _ _ _ ih => exact ih hend
  | branchTrue _ _ _ _ _ ih => exact ih hend
  | branchFalse _ _ _ _ _ ih => exact ih hend

theorem A64SymTrace.stub_spec {c : Code} {tenv : TrapEnv} {fm : FrameMode}
    {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr} {cuts : List CutSpec}
    {ss : SymState} {ao : A64Outcome} {stubPc : BitVec 64} {stub : TrapStub}
    (htr : A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss ao)
    (hend : ao.end_ = .atStub stubPc stub) :
    decodeTrapStub c tenv stubPc = some stub ∧ ao.state.pc = stubPc := by
  induction htr with
  | cut _ _ _ => cases hend
  | ret _ _ _ _ => cases hend
  | stub hdec _ =>
    cases hend
    exact ⟨hdec, rfl⟩
  | next _ _ _ _ _ ih => exact ih hend
  | ones _ _ ih => exact ih hend
  | quad _ _ ih => exact ih hend
  | jump _ _ _ _ _ ih => exact ih hend
  | branchTrue _ _ _ _ _ ih => exact ih hend
  | branchFalse _ _ _ _ _ ih => exact ih hend

private theorem frameAddrRel_congr_vars {fm : FrameMode} {spVarId fpVarId : Nat}
    {ρ1 ρ2 : SymEnv} {e : SymExpr} {rel : Int}
    (hv : ρ1.vars = ρ2.vars) (h : frameAddrRel fm spVarId fpVarId e = some rel) :
    evalSymExpr ρ1 e = evalSymExpr ρ2 e := by
  rw [← eval_simpConst ρ1 e, ← eval_simpConst ρ2 e]
  unfold frameAddrRel at h
  cases fm with
  | frameless => cases h
  | leafFrame _ _ =>
    cases hs : simpConst e with
    | var id => rw [hs] at h; dsimp only [evalSymExpr]; rw [hv]
    | bin op wd lhs rhs =>
      rw [hs] at h
      cases op <;> cases wd <;> cases lhs <;> cases rhs <;> simp only at h <;> try cases h
      · simp [evalSymExpr, hv]
      · simp [evalSymExpr, hv]
    | _ => rw [hs] at h; cases h

private theorem wholeLoad_go_congr_mem0 {fm : FrameMode} {spVarId fpVarId : Nat}
    {ρ1 ρ2 : SymEnv} {mw : A64.MemWidth} {signed : Bool} {wd : A64.Width} {ra : Int}
    {ve : SymExpr} (hv : ρ1.vars = ρ2.vars) (hm : ρ1.memAt 0 = ρ2.memAt 0) :
    ∀ (ws : List SymWrite),
      (∀ w ∈ ws, w.space = .frame ∧ exprMemLe 0 w.addr ∧ exprMemLe 0 w.val) →
      wholeLoad.go fm spVarId fpVarId mw signed wd ra ws = some ve →
      evalSymExpr ρ1 ve = evalSymExpr ρ2 ve
  | [], _, hlu => by simp [wholeLoad.go] at hlu
  | w :: ws, hws, hlu => by
    unfold wholeLoad.go at hlu
    have hw0 := hws w List.mem_cons_self
    have hws' : ∀ x ∈ ws, x.space = .frame ∧ exprMemLe 0 x.addr ∧ exprMemLe 0 x.val :=
      fun x hx => hws x (List.mem_cons_of_mem _ hx)
    simp only [hw0.1, bne_self_eq_false, Bool.false_eq_true, ite_false] at hlu
    cases hrw : frameAddrRel fm spVarId fpVarId w.addr with
    | none => rw [hrw] at hlu; cases hlu
    | some rw_ =>
      rw [hrw] at hlu; dsimp only at hlu
      split at hlu
      · simp only [Option.some.injEq] at hlu; subst hlu
        have hm_le : ∀ k, k ≤ 0 → ρ1.memAt k = ρ2.memAt k := fun k hk => by
          have : k = 0 := by omega
          subst this; exact hm
        exact evalSymExpr_congr_memLe hv hm_le (exprMemLe_simpConst (exprMemLe_un _ _ hw0.2.2))
      · split at hlu
        · exact wholeLoad_go_congr_mem0 hv hm ws hws' hlu
        · cases hlu

theorem partE_memLe {n : Nat} (d : Nat) (mw : A64.MemWidth) {v : SymExpr} (h : exprMemLe n v) : exprMemLe n (partE d mw v) := by
  unfold partE
  refine exprMemLe_simpConst (exprMemLe_un _ _ ?_)
  split
  · exact h
  · exact exprMemLe_bin _ _ h (exprMemLe_const _)

theorem A64FrameRel_change_env {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ ρ' : SymEnv} {s : SymState} {a : A64.State}
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ s a)
    (hv : ρ'.vars = ρ.vars) (hm : ρ'.memAt 0 = ρ.memAt 0)
    (hmid : s.memId = 0)
    (hsp_le : exprMemLe 0 s.sp)
    (hregs_le : ∀ i : Fin 31, exprMemLe 0 (s.regs i))
    (hinit_le : ∀ i : Fin 31, exprMemLe 0 (initRegs i))
    (hflags_le : condMemLe 0 s.flags.n ∧ condMemLe 0 s.flags.z ∧ condMemLe 0 s.flags.c ∧ condMemLe 0 s.flags.v)
    (hwr_frame : ∀ w ∈ s.writes, w.space = .frame ∧ exprMemLe 0 w.addr ∧ exprMemLe 0 w.val) :
    A64FrameRel L c spVarId fpVarId initRegs ρ' s a := by
  have hm_le : ∀ k, k ≤ 0 → ρ'.memAt k = ρ.memAt k := fun k hk => by
    have : k = 0 := by omega
    subst this; exact hm
  have he : ∀ e, exprMemLe 0 e → evalSymExpr ρ' e = evalSymExpr ρ e :=
    fun e h => evalSymExpr_congr_memLe hv hm_le h
  have hc : ∀ cd, condMemLe 0 cd → evalSymCond ρ' cd = evalSymCond ρ cd :=
    fun cd h => evalSymCond_congr_memLe hv hm_le h
  have hfl_eq : evalSymFlags ρ' s.flags = evalSymFlags ρ s.flags := by
    cases hf : s.flags
    simp only [evalSymFlags]
    rw [hf] at hflags_le
    simp only [hc _ hflags_le.1, hc _ hflags_le.2.1, hc _ hflags_le.2.2.1, hc _ hflags_le.2.2.2]
  refine ⟨hrel.1, ?_, ?_, ?_, ?_, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2.1, ?_, ?_⟩
  · rw [hrel.2.1, he _ hsp_le]
  · rw [hrel.2.2.1, hfl_eq]
  · intro i; rw [hrel.2.2.2.1 i, he _ (hregs_le i)]
  · intro addr hna; rw [hrel.2.2.2.2.1 addr hna, hmid, hm]
  · refine ⟨?_, fun mw ra e h1 h2 h => ?_⟩
    · intro addr rel mw signed wd ve hfv hra hlo hhi hcont hlu
      have haddr_eq := frameAddrRel_congr_vars hv hra
      have hfw := hrel.2.2.2.2.2.2.2.1.1 addr rel mw signed wd ve hfv hra hlo hhi (by rwa [← haddr_eq]) hlu
      unfold wholeLoad at hlu
      rw [hra] at hlu
      rw [haddr_eq, wholeLoad_go_congr_mem0 hv hm s.writes hwr_frame hlu]
      exact hfw
    · rw [he e (loadParts_all (P := exprMemLe 0) (fun k x y hx hy => exprMemLe_simpConst (exprMemLe_bin _ _ hx (exprMemLe_bin _ _ hy (exprMemLe_const _))))
        (fun w hw d mw => partE_memLe d mw (hwr_frame w hw).2.2) h)]
      exact hrel.2.2.2.2.2.2.2.1.2 mw ra e h1 h2 h
  · intro locals hls hfm
    have ⟨hf0, hl0⟩ := hrel.2.2.2.2.2.2.2.2 locals hls hfm
    rw [he _ (hinit_le ⟨29, by decide⟩), he _ (hinit_le ⟨30, by decide⟩)]
    exact ⟨hf0, hl0⟩

def SymStateMemLe0 (ss : SymState) : Prop :=
  ss.memId = 0 ∧
  ss.path = .tt ∧
  exprMemLe 0 ss.sp ∧
  (∀ i : Fin 31, exprMemLe 0 (ss.regs i)) ∧
  (condMemLe 0 ss.flags.n ∧ condMemLe 0 ss.flags.z ∧ condMemLe 0 ss.flags.c ∧ condMemLe 0 ss.flags.v) ∧
  (∀ w ∈ ss.writes, w.space = .frame ∧ exprMemLe 0 w.addr ∧ exprMemLe 0 w.val)

private theorem readGpr_memLe0 {ss : SymState} (hr : ∀ i : Fin 31, exprMemLe 0 (ss.regs i))
    (r : A64.Reg) (wd : A64.Width) : exprMemLe 0 (ss.readGpr r wd) := by
  unfold SymState.readGpr
  split
  · rename_i hlt
    cases wd
    · exact exprMemLe_un _ _ (hr ⟨r.toNat, hlt⟩)
    · exact hr ⟨r.toNat, hlt⟩
  · exact exprMemLe_const 0#64

private theorem readGprSp_memLe0 {ss : SymState} (hsp : exprMemLe 0 ss.sp)
    (hr : ∀ i : Fin 31, exprMemLe 0 (ss.regs i))
    (r : A64.Reg) (wd : A64.Width) : exprMemLe 0 (ss.readGprSp r wd) := by
  unfold SymState.readGprSp
  split
  · rename_i hlt
    cases wd
    · exact exprMemLe_un _ _ (hr ⟨r.toNat, hlt⟩)
    · exact hr ⟨r.toNat, hlt⟩
  · cases wd
    · exact exprMemLe_un _ _ hsp
    · exact hsp

private theorem writeGpr_memLe0 {ss : SymState} (hr : ∀ i : Fin 31, exprMemLe 0 (ss.regs i))
    (r : A64.Reg) (wd : A64.Width) {v : SymExpr} (hv : exprMemLe 0 v) :
    ∀ i : Fin 31, exprMemLe 0 ((ss.writeGpr r wd v).regs i) := by
  intro i
  unfold SymState.writeGpr
  split
  · dsimp only
    split
    · cases wd
      · exact exprMemLe_un _ _ hv
      · exact hv
    · exact hr i
  · exact hr i

private theorem a64ShiftExpr_memLe0 (wd : A64.Width) (sh : A64.ShiftKind) {a : SymExpr} (amt : Nat)
    (ha : exprMemLe 0 a) : exprMemLe 0 (a64ShiftExpr wd sh a amt) := by
  unfold a64ShiftExpr
  cases wd <;> dsimp only <;> split
  · exact exprMemLe_un _ _ ha
  · cases sh <;> exact exprMemLe_bin _ _ ha (exprMemLe_const _)
  · exact ha
  · cases sh <;> exact exprMemLe_bin _ _ ha (exprMemLe_const _)

private theorem condMemLe_bit0 (wd : A64.Width) {a : SymExpr} (k : Nat)
    (ha : exprMemLe 0 a) : condMemLe 0 (.bit wd a k) := by
  obtain ⟨a0, h0, he⟩ := ha
  exact ⟨.bit wd a0 k, h0, fun ρ => by simp only [evalSymCond, he ρ]⟩

private theorem symStepA64_allowed_memLe0 {fm : FrameMode} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ss s' : SymState} {w : BitVec 32} {instr : A64.Instr}
    (hm : SymStateMemLe0 ss)
    (hallow : isAllowedPrologueSetup instr = true)
    (hst : symStepA64 fm spVarId fpVarId initRegs ss w instr = .ok (.next s'))
    (hmid_eq : s'.memId = ss.memId)
    (hsp_eq : s'.sp = ss.sp) :
    SymStateMemLe0 s' := by
  have hmid' : s'.memId = 0 := hmid_eq.trans hm.1
  have hsp' : exprMemLe 0 s'.sp := by rw [hsp_eq]; exact hm.2.2.1
  have hpath' : s'.path = .tt := (symStepA64_path_eq hst (.inl rfl)).trans hm.2.1
  unfold symStepA64 at hst
  by_cases hleaf : isLeafA64Instr instr = true
  · simp only [hleaf, Bool.not_true, Bool.false_eq_true, ite_false] at hst
    cases instr with
    | hint hk =>
      cases hk <;> simp [isAllowedPrologueSetup] at hallow
      simp only [Except.ok.injEq, SymA64Step.next.injEq] at hst; subst hst
      exact ⟨hmid', hpath', hsp', hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩
    | str mw rt addr =>
      dsimp only at hst
      cases ha : symEvalAddr ss mw addr with
      | error _ => rw [ha] at hst; cases hst
      | ok pe =>
        rw [ha] at hst; dsimp only at hst
        by_cases hwa : wbHasAlias rt pe.2 = true
        · rw [ite_eq_left hwa] at hst; cases hst
        · rw [ite_eq_right hwa] at hst
          cases hc : symFrameAddrCheck fm spVarId fpVarId ss.pc ss _ pe.1 mw.bytes with
          | error _ => rw [hc] at hst; cases hst
          | ok sp =>
            rw [hc] at hst; simp only [Except.ok.injEq, SymA64Step.next.injEq] at hst; subst hst
            cases sp with
            | irMem =>
              exfalso
              have hwb_m : (symApplyWb ss pe.2).memId = ss.memId := by
                cases pe.2 with
                | none => rfl
                | some p => unfold symApplyWb SymState.writeGprSp; dsimp only; split <;> (try split) <;> rfl
              change (symApplyWb ss pe.2).memId + 1 = ss.memId at hmid_eq
              rw [hwb_m] at hmid_eq; omega
            | frame =>
              have hwb_none : pe.2 = none := by
                cases addr with
                | unsignedOff base imm12 =>
                  unfold symEvalAddr at ha
                  have : (symAddrOffset (ss.readGprSp base .x) (imm12.setWidth 64 <<< mw.scale), (none : Option (A64.Reg × SymExpr))) = pe := Except.ok.inj ha
                  exact (congrArg Prod.snd this).symm
                | unscaledOff base imm9 =>
                  unfold symEvalAddr at ha
                  have : (symAddrOffset (ss.readGprSp base .x) (imm9.signExtend 64), (none : Option (A64.Reg × SymExpr))) = pe := Except.ok.inj ha
                  exact (congrArg Prod.snd this).symm
                | _ => simp [isAllowedPrologueSetup] at hallow
              rw [hwb_none]
              refine ⟨by simpa [hwb_none, symApplyWb, SymState.advance] using hmid',
                by simpa [hwb_none, symApplyWb, SymState.advance] using hpath',
                by simpa [hwb_none, symApplyWb, SymState.advance] using hsp',
                by simpa [hwb_none, symApplyWb, SymState.advance] using hm.2.2.2.1,
                by simpa [hwb_none, symApplyWb, SymState.advance] using hm.2.2.2.2.1, ?_⟩
              intro x hx
              simp only [symApplyWb, SymState.advance] at hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · refine ⟨rfl, ?_, readGpr_memLe0 hm.2.2.2.1 rt mw.toWidth⟩
                cases addr with
                | unsignedOff base imm12 =>
                  unfold symEvalAddr at ha
                  have h1 : symAddrOffset (ss.readGprSp base .x) (imm12.setWidth 64 <<< mw.scale) = pe.1 := congrArg Prod.fst (Except.ok.inj ha)
                  rw [← h1]; exact exprMemLe_simpConst (exprMemLe_bin _ _ (readGprSp_memLe0 hm.2.2.1 hm.2.2.2.1 base .x) (exprMemLe_const _))
                | unscaledOff base imm9 =>
                  unfold symEvalAddr at ha
                  have h1 : symAddrOffset (ss.readGprSp base .x) (imm9.signExtend 64) = pe.1 := congrArg Prod.fst (Except.ok.inj ha)
                  rw [← h1]; exact exprMemLe_simpConst (exprMemLe_bin _ _ (readGprSp_memLe0 hm.2.2.1 hm.2.2.2.1 base .x) (exprMemLe_const _))
                | _ => simp [isAllowedPrologueSetup] at hallow
              · exact hm.2.2.2.2.2 x hx'
    | stp wd rt1 rt2 addr =>
      cases addr with
      | off base imm7 =>
        dsimp only [symEvalPairAddr, wbHasAlias, symApplyWb] at hst
        simp only [Bool.or_self, Bool.false_eq_true, ite_false] at hst
        split at hst
        · rename_i sp1 sp2 h1 h2
          by_cases hne : (sp1 != sp2) = true
          · rw [ite_eq_left hne] at hst; cases hst
          · rw [ite_eq_right hne] at hst
            simp only [Except.ok.injEq, SymA64Step.next.injEq] at hst
            subst hst
            cases sp1 with
            | irMem =>
              exfalso
              simp only [SymState.advance] at hmid_eq
              omega
            | frame =>
              cases sp2 with
              | irMem => exact absurd rfl hne
              | frame =>
                have haddr : exprMemLe 0 (symAddrOffset (ss.readGprSp base .x)
                    (imm7.signExtend 64 <<< (match wd with | .w => 2 | .x => 3))) :=
                  symAddrOffset_memLe _ (readGprSp_memLe0 hm.2.2.1 hm.2.2.2.1 base .x)
                refine ⟨hmid', hpath', hsp', hm.2.2.2.1, hm.2.2.2.2.1, ?_⟩
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨rfl, symAddrOffset_memLe _ haddr, readGpr_memLe0 hm.2.2.2.1 rt2 wd⟩
                rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨rfl, haddr, readGpr_memLe0 hm.2.2.2.1 rt1 wd⟩
                · exact hm.2.2.2.2.2 x hx
        · cases hst
        · cases hst
      | _ => simp [isAllowedPrologueSetup] at hallow
    | logicReg op wd rd rn rm sh imm6 =>
      by_cases h_orr : op = .orr ∧ rn = 31#5 ∧ sh = .lsl ∧ imm6 = 0#6
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h_orr
        dsimp only [evalLogicSym] at hst
        have hsf : A64.LogicOp.orr.setsFlags = false := rfl
        rw [hsf] at hst
        simp only [Bool.false_eq_true, ite_false, Except.ok.injEq, SymA64Step.next.injEq] at hst; subst hst
        have hres : exprMemLe 0 (simpConst (SymExpr.bin .or wd (ss.readGpr 31#5 wd) (a64ShiftExpr wd .lsl (ss.readGpr rm wd) 0))) :=
          exprMemLe_simpConst (exprMemLe_bin _ _ (readGpr_memLe0 hm.2.2.2.1 31#5 wd) (a64ShiftExpr_memLe0 wd .lsl 0 (readGpr_memLe0 hm.2.2.2.1 rm wd)))
        exact ⟨hmid', hpath', hsp', writeGpr_memLe0 hm.2.2.2.1 rd wd hres,
          by unfold SymState.advance SymState.writeGpr; split <;> exact hm.2.2.2.2.1,
          by unfold SymState.advance SymState.writeGpr; split <;> exact hm.2.2.2.2.2⟩
      · exfalso
        cases op <;> cases sh <;> simp only [isAllowedPrologueSetup, Bool.false_eq_true] at hallow
        by_cases h1 : rn = 31#5
        · subst h1; by_cases h2 : imm6 = 0#6
          · subst h2; exact h_orr ⟨rfl, rfl, rfl, rfl⟩
          · exact h2 (by cases h : (imm6 == 0#6) <;> simp_all)
        · exact h1 (by cases h : (rn == 31#5) <;> simp_all)
    | addSubImm op wd rd rn imm12 sh =>
      by_cases h_add : op = .add ∧ imm12 = 0#12 ∧ sh = false
      · obtain ⟨rfl, rfl, rfl⟩ := h_add
        have hrd_ne : rd ≠ 31#5 := by
          unfold isAllowedPrologueSetup at hallow
          intro he; subst he; simp at hallow
        dsimp only [evalAddSubSym, A64.AddSubOp.setsFlags] at hst
        simp only [Bool.false_eq_true, ite_false, Except.ok.injEq, SymA64Step.next.injEq] at hst
        subst hst
        have hlt : rd.toNat < 31 :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp rd.isLt) (fun he => hrd_ne (BitVec.eq_of_toNat_eq he))
        refine ⟨hmid', hpath', hsp', ?_,
          by simpa [SymState.advance, SymState.writeGprSp, hlt] using hm.2.2.2.2.1,
          by simpa [SymState.advance, SymState.writeGprSp, hlt] using hm.2.2.2.2.2⟩
        intro i
        dsimp only [SymState.advance, SymState.writeGprSp]
        rw [ite_eq_left hlt]
        have hw := writeGpr_memLe0 hm.2.2.2.1 rd wd (exprMemLe_simpConst (exprMemLe_bin .add wd (readGprSp_memLe0 hm.2.2.1 hm.2.2.2.1 rn wd) (exprMemLe_const (BitVec.setWidth 64 0#12)))) i
        simpa [SymState.writeGpr, hlt] using hw
      · exfalso
        cases op <;> cases sh <;> simp only [isAllowedPrologueSetup, Bool.false_eq_true] at hallow
        by_cases h1 : imm12 = 0#12
        · subst h1; exact h_add ⟨rfl, rfl, rfl⟩
        · exact h1 (by cases h : (imm12 == 0#12) <;> simp_all)
    | bitfield op wd rd rn n immr imms =>
      dsimp only at hst
      by_cases hbad : (wd == .w && (immr.getLsbD 5 || imms.getLsbD 5)) = true
      · rw [ite_eq_left hbad] at hst; cases hst
      · rw [ite_eq_right hbad] at hst
        cases hdb : A64.decodeBitMasks n imms immr false wd with
        | none => rw [hdb] at hst; cases hst
        | some bm =>
          rw [hdb] at hst
          simp only [Except.ok.injEq, SymA64Step.next.injEq] at hst; subst hst
          have hsrc := readGpr_memLe0 hm.2.2.2.1 rn wd
          have hdst := readGpr_memLe0 hm.2.2.2.1 rd wd
          have hbot : exprMemLe 0 (SymExpr.bin .or wd (SymExpr.bin .and wd (match op with | .bfm => ss.readGpr rd wd | _ => .const 0#64) (SymExpr.const (~~~bm.1))) (SymExpr.bin .and wd (a64ShiftExpr wd .ror (ss.readGpr rn wd) immr.toNat) (SymExpr.const bm.1))) :=
            exprMemLe_bin _ _
              (exprMemLe_bin _ _ (by cases op <;> first | exact hdst | exact exprMemLe_const _) (exprMemLe_const _))
              (exprMemLe_bin _ _ (a64ShiftExpr_memLe0 wd .ror immr.toNat hsrc) (exprMemLe_const _))
          refine ⟨hmid', hpath', hsp', writeGpr_memLe0 hm.2.2.2.1 rd wd ?_,
            by unfold SymState.advance SymState.writeGpr; split <;> exact hm.2.2.2.2.1,
            by unfold SymState.advance SymState.writeGpr; split <;> exact hm.2.2.2.2.2⟩
          repeat first
            | exact exprMemLe_simpConst (exprMemLe_un _ _ hsrc)
            | exact exprMemLe_simpConst (exprMemLe_bin _ _ hsrc (exprMemLe_const _))
            | exact exprMemLe_simpConst (exprMemLe_bin _ _ hbot (exprMemLe_const _))
            | exact exprMemLe_simpConst (exprMemLe_bin _ _ (exprMemLe_bin _ _ hdst (exprMemLe_const _)) (exprMemLe_bin _ _ hbot (exprMemLe_const _)))
            | exact exprMemLe_simpConst (exprMemLe_bin _ _ (exprMemLe_bin _ _ (exprMemLe_ite (condMemLe_bit0 wd imms.toNat hsrc) (exprMemLe_const _) (exprMemLe_const _)) (exprMemLe_const _)) (exprMemLe_bin _ _ hbot (exprMemLe_const _)))
            | split
            | cases op
    | _ => simp [isAllowedPrologueSetup] at hallow
  · simp [hleaf] at hst

theorem runPrologueSpills_memLe0 {c : Code} {fm : FrameMode} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {entryPc : BitVec 64} :
    ∀ (fuel : Nat) (ss sPost : SymState),
      SymStateMemLe0 ss →
      runPrologueSpills c fm spVarId fpVarId initRegs entryPc fuel ss = .ok sPost →
      SymStateMemLe0 sPost
  | 0, ss, sPost, hm, hrun => by
    unfold runPrologueSpills at hrun
    split at hrun
    · cases hrun
    · cases hrun; exact hm
  | fuel + 1, ss, sPost, hm, hrun => by
    unfold runPrologueSpills at hrun
    split at hrun
    · cases hrun; exact hm
    · split at hrun
      · cases hrun
      · cases hdec : c.decodeAt ss.pc with
        | none => rw [hdec] at hrun; cases hrun
        | some p =>
          obtain ⟨w, instr⟩ := p
          rw [hdec] at hrun; dsimp only at hrun
          by_cases hallow : isAllowedPrologueSetup instr = true
          · simp only [hallow, Bool.not_true, Bool.false_eq_true, ite_false] at hrun
            cases hst : symStepA64 fm spVarId fpVarId initRegs ss w instr with
            | error _ => rw [hst] at hrun; cases hrun
            | ok out =>
              rw [hst] at hrun
              cases out with
              | next s' =>
                dsimp only at hrun
                split at hrun
                · rename_i hchk
                  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                  exact runPrologueSpills_memLe0 fuel s' sPost
                    (symStepA64_allowed_memLe0 hm hallow hst hchk.1.1.1 hchk.1.1.2) hrun
                · cases hrun
              | _ => cases hrun
          · simp [hallow] at hrun

theorem forIn_except_all_ok {α : Type} (xs : List α) (f : α → Except Refusal Unit)
    (h : forIn (m := Except Refusal) xs PUnit.unit (fun x _ => do f x; pure (ForInStep.yield PUnit.unit)) = Except.ok PUnit.unit) :
    ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => exact fun _ hx => nomatch hx
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    cases hf : f x with
    | error e => simp [hf, Bind.bind, Except.bind] at h
    | ok u =>
      cases u
      simp [hf, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hf
      · exact ih h y hy'

structure CutInitAcc where
  irEnv : List (Ir.Vid × Ir.Ty × SymExpr)
  nonNegVars : List Nat
  canonInts : List (Nat × Bool × Nat)
  nextVar : Nat

def cutInitStep (T : Ir.Types) (acc : CutInitAcc) (bind : CutBinding) : CutInitAcc :=
  let (ve, vidOpt) : SymExpr × Option Nat := match bind.place with
    | .reg r =>
      if h : r.toNat < 31 then (baseReg ⟨r.toNat, h⟩, some (20000 + r.toNat))
      else (.var acc.nextVar, some acc.nextVar)
    | .const v => (.const v, none)
    | .addr off total => (slotExpr spVarId off total, none)
    | .slotSp _ _ => (.var acc.nextVar, some acc.nextVar)
  let (nn', ci') := match vidOpt, bind.mode, T.key bind.ty with
    | some nid, .canon, .int false bw =>
      if bw.bits < 64 then (nid :: acc.nonNegVars, (nid, false, bw.bits) :: acc.canonInts)
      else (acc.nonNegVars, acc.canonInts)
    | some nid, .canon, .int true bw =>
      if bw.bits < 64 then (acc.nonNegVars, (nid, true, bw.bits) :: acc.canonInts)
      else (acc.nonNegVars, acc.canonInts)
    | some nid, .canon, .bool => (nid :: acc.nonNegVars, (nid, false, 1) :: acc.canonInts)
    | some nid, .canon, .char => (nid :: acc.nonNegVars, (nid, false, 32) :: acc.canonInts)
    | _, _, _ => (acc.nonNegVars, acc.canonInts)
  let canonVe : SymExpr := match bind.mode, T.key bind.ty with
    | .lowBits, .int true bw => if bw.bits < 64 then .un (.sext bw.bits) .x ve else ve
    | .lowBits, .int false bw => if bw.bits < 64 then .un (.zext bw.bits) .x ve else ve
    | .lowBits, .bool => .un (.zext 1) .x ve
    | .lowBits, .char => .un (.zext 32) .x ve
    | _, _ => ve
  { irEnv := (bind.vid, bind.ty, canonVe) :: acc.irEnv
    nonNegVars := nn'
    canonInts := ci'
    nextVar := acc.nextVar + 1 }

private theorem nonNeg_of_valRep_nat {T : Ir.Types} {ty : Ir.Ty} {v : Ir.Val} {w : BitVec 64}
    (hv : ValRep T ty v w)
    (h : (match T.key ty with | .int false bw => decide (bw.bits < 64) | .bool => true | .char => true | _ => false) = true) :
    0 ≤ w.toInt := by
  unfold ValRep at hv
  cases hk : T.key ty with
  | int s bw =>
    rw [hk] at h hv
    cases s
    · simp only [decide_eq_true_eq] at h
      cases v <;> try exact False.elim hv
      rename_i z
      obtain ⟨hfit, hweq⟩ := hv
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfit
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hfit
      rw [hweq]
      have hpow : (2 ^ bw.bits : Int) ≤ 2 ^ 63 := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (by cases bw <;> simp [Ir.IntW.bits] at h ⊢)
      have hlt63 : z < 2 ^ 63 := by have := hfit.2; omega
      have htoNat : (BitVec.ofInt 64 z).toNat = z.toNat := by
        rw [BitVec.toNat_ofInt]
        have hm : z % ((2 ^ 64 : Nat) : Int) = z := Int.emod_eq_of_lt hfit.1 (by omega)
        rw [hm]
      have hlt_pow : (BitVec.ofInt 64 z).toNat < 2 ^ 63 := by rw [htoNat]; omega
      rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
      omega
    · simp at h
  | bool =>
    rw [hk] at hv
    cases v <;> try exact False.elim hv
    rename_i b; rw [hv]; cases b <;> decide
  | char =>
    rw [hk] at hv
    cases v <;> try exact False.elim hv
    rename_i z
    obtain ⟨h0, h32, hweq⟩ := hv
    rw [hweq]
    have htoNat : (BitVec.ofInt 64 z).toNat = z.toNat := by
      rw [BitVec.toNat_ofInt]
      have hm : z % ((2 ^ 64 : Nat) : Int) = z := Int.emod_eq_of_lt h0 (by omega)
      rw [hm]
    have hlt_pow : (BitVec.ofInt 64 z).toNat < 2 ^ 63 := by rw [htoNat]; omega
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
    omega
  | _ => rw [hk] at h; cases h

private theorem canonInt_of_valRep {T : Ir.Types} {ty : Ir.Ty} {v : Ir.Val} {w : BitVec 64}
    {s : Bool} {bw : Ir.IntW} (hk : T.key ty = .int s bw) (hlt : bw.bits < 64)
    (hv : ValRep T ty v w) :
    (if s then sextBv bw.bits w else zextBv bw.bits w) = w := by
  unfold ValRep at hv; rw [hk] at hv
  cases v <;> try exact False.elim hv
  rename_i z
  obtain ⟨hfit, hweq⟩ := hv
  cases s
  · simp only [Bool.false_eq_true, ite_false]
    have h1 := valRep_int_zext_eq T ty bw z w hk hlt (by unfold ValRep; rw [hk]; exact ⟨hfit, hweq⟩)
    rw [h1, hweq]
  · simp only [ite_true]
    have h1 := valRep_int_sext_eq T ty bw z w hk hlt (by unfold ValRep; rw [hk]; exact ⟨hfit, hweq⟩)
    rw [h1, hweq]

private theorem canonBool_of_valRep {T : Ir.Types} {ty : Ir.Ty} {v : Ir.Val} {w : BitVec 64}
    (hk : T.key ty = .bool) (hv : ValRep T ty v w) : zextBv 1 w = w := by
  unfold ValRep at hv; rw [hk] at hv
  cases v <;> try exact False.elim hv
  rename_i b
  dsimp only at hv
  rw [hv]
  cases b <;> decide

private theorem canonChar_of_valRep {T : Ir.Types} {ty : Ir.Ty} {v : Ir.Val} {w : BitVec 64}
    (hk : T.key ty = .char) (hv : ValRep T ty v w) : zextBv 32 w = w := by
  unfold ValRep at hv; rw [hk] at hv
  cases v <;> try exact False.elim hv
  rename_i z
  obtain ⟨h0, h1, hw⟩ := hv
  apply BitVec.eq_of_toNat_eq
  have hn : w.toNat < 2 ^ 32 := by
    rw [hw, BitVec.toNat_ofInt]
    omega
  simp only [zextBv, show ¬(32 ≥ 64) by omega, ite_false, BitVec.toNat_setWidth]
  omega

def exprVarsLt (bound : Nat) : SymExpr → Prop
  | .const _ => True
  | .var id => id < bound
  | .un _ _ a => exprVarsLt bound a
  | .bin _ _ a b => exprVarsLt bound a ∧ exprVarsLt bound b
  | .ite _ _ _ => False
  | .extr _ _ _ _ => False
  | .load _ _ _ _ _ => False

private theorem evalSymExpr_congr_varsLt {bound : Nat} {ρ1 ρ2 : SymEnv}
    (h : ∀ id < bound, ρ1.vars id = ρ2.vars id) :
    ∀ {e : SymExpr}, exprVarsLt bound e → evalSymExpr ρ1 e = evalSymExpr ρ2 e
  | .const _, _ => rfl
  | .var id, hv => by simp [evalSymExpr, h id hv]
  | .un _ _ a, hv => congrArg _ (evalSymExpr_congr_varsLt h (e := a) hv)
  | .bin op wd a b, hv => by
    change evalSymBin op wd (evalSymExpr ρ1 a) (evalSymExpr ρ1 b) = evalSymBin op wd (evalSymExpr ρ2 a) (evalSymExpr ρ2 b)
    rw [evalSymExpr_congr_varsLt h (e := a) hv.1, evalSymExpr_congr_varsLt h (e := b) hv.2]
  | .ite _ _ _, hv => False.elim hv
  | .extr _ _ _ _, hv => False.elim hv
  | .load _ _ _ _ _, hv => False.elim hv

private theorem exprVarsLt_mono {b1 b2 : Nat} (hle : b1 ≤ b2) :
    ∀ {e : SymExpr}, exprVarsLt b1 e → exprVarsLt b2 e
  | .const _, _ => trivial
  | .var _, hv => Nat.lt_of_lt_of_le hv hle
  | .un _ _ a, hv => exprVarsLt_mono hle (e := a) hv
  | .bin _ _ a b, hv => ⟨exprVarsLt_mono hle (e := a) hv.1, exprVarsLt_mono hle (e := b) hv.2⟩
  | .ite _ _ _, hv => False.elim hv
  | .extr _ _ _ _, hv => False.elim hv
  | .load _ _ _ _ _, hv => False.elim hv

private theorem cutInit_fold_nextVar_ge (T : Ir.Types) :
    ∀ (bs : List CutBinding) (acc : CutInitAcc),
      acc.nextVar ≤ (bs.foldl (cutInitStep T) acc).nextVar
  | [], _ => Nat.le_refl _
  | b :: bs, acc => Nat.le_trans (Nat.le_succ _) (cutInit_fold_nextVar_ge T bs (cutInitStep T acc b))

theorem cutInit_fold_exists_env {T : Ir.Types} {L : Layout} {a : A64.State}
    {irEnv : Ir.Env}
    (bs : List CutBinding) (acc0 : CutInitAcc) (vars0 : Nat → BitVec 64)
    (hnext_ge : 40000 ≤ acc0.nextVar)
    (hnn_lt : ∀ id ∈ acc0.nonNegVars, id < acc0.nextVar)
    (hci_lt : ∀ p ∈ acc0.canonInts, p.1 < acc0.nextVar)
    (hvar_lt : ∀ p ∈ acc0.irEnv, exprVarsLt acc0.nextVar p.2.2)
    (hreg_eq : ∀ (i : Fin 31), i.val < 29 → vars0 (20000 + i.val) = a.gprs i)
    (hregs29 : ∀ b ∈ bs, ∀ r, b.place = .reg r → r.toNat < 29)
    (hsp_eq : ∀ b ∈ bs, ∀ off total, b.place = .addr off total →
      vars0 spVarId + (BitVec.ofNat 64 off - BitVec.ofNat 64 total) = a.sp + BitVec.ofNat 64 off)
    (hbinds : ∀ b ∈ bs,
      CutPlaceOk T L a b ∧
      ∃ (v : Ir.Val) (w : BitVec 64),
        irEnv[b.vid]? = some v ∧ readPlace a b.place = some w ∧ ValRepAt b.mode T b.ty v w)
    (hacc_env : ∀ (vid : Ir.Vid) (p : Ir.Vid × Ir.Ty × SymExpr),
      acc0.irEnv.find? (fun x => x.1 == vid) = some p →
      ∃ v, irEnv[vid]? = some v ∧ ValRep T p.2.1 v (evalSymExpr ⟨vars0, fun _ => a.mem, L.entrySp⟩ p.2.2))
    (hacc_le : IrEnvMemLe 0 acc0.irEnv)
    (hacc_nn : NonNegVarsOk ⟨vars0, fun _ => a.mem, L.entrySp⟩ acc0.nonNegVars)
    (hacc_ci : CanonIntsOk ⟨vars0, fun _ => a.mem, L.entrySp⟩ acc0.canonInts) :
    let accF := bs.foldl (cutInitStep T) acc0
    ∃ varsF : Nat → BitVec 64,
      (∀ id < acc0.nextVar, varsF id = vars0 id) ∧
      (∀ id ≥ accF.nextVar, varsF id = vars0 id) ∧
      IrEnvFindRel T ⟨varsF, fun _ => a.mem, L.entrySp⟩ irEnv accF.irEnv ∧
      IrEnvMemLe 0 accF.irEnv ∧
      NonNegVarsOk ⟨varsF, fun _ => a.mem, L.entrySp⟩ accF.nonNegVars ∧
      CanonIntsOk ⟨varsF, fun _ => a.mem, L.entrySp⟩ accF.canonInts ∧
      ∀ (k : Nat) (b : CutBinding), bs[k]? = some b → ∀ off sz, b.place = .slotSp off sz →
        readPlace a b.place = some (varsF (acc0.nextVar + k)) := by
  induction bs generalizing acc0 vars0 with
  | nil =>
    exact ⟨vars0, fun _ _ => rfl, fun _ _ => rfl, hacc_env, hacc_le, hacc_nn, hacc_ci, fun _ _ h => nomatch h⟩
  | cons b bs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨hcp, v, w, hget, hrp, hv_at⟩ := hbinds b List.mem_cons_self
    have hbinds' : ∀ x ∈ bs, _ := fun x hx => hbinds x (List.mem_cons_of_mem _ hx)
    let acc1 := cutInitStep T acc0 b
    have hnext1 : acc1.nextVar = acc0.nextVar + 1 := rfl
    let vars1 : Nat → BitVec 64 := fun id => if id = acc0.nextVar then w else vars0 id
    have hkeep_lt : ∀ id < acc0.nextVar, vars1 id = vars0 id := fun id hlt => by
      dsimp only [vars1]; rw [ite_eq_right (by omega)]
    have hkeep_reg : ∀ i : Fin 31, i.val < 29 → vars1 (20000 + i.val) = a.gprs i := fun i hi => by
      rw [hkeep_lt _ (by omega)]; exact hreg_eq i hi
    have hve_eval : ∀ (ve : SymExpr) (vidOpt : Option Nat),
        (match b.place with
          | .reg r =>
            if h : r.toNat < 31 then (baseReg ⟨r.toNat, h⟩, some (20000 + r.toNat))
            else (.var acc0.nextVar, some acc0.nextVar)
          | .const val => (.const val, none)
          | .addr off total => (slotExpr spVarId off total, none)
          | .slotSp _ _ => (.var acc0.nextVar, some acc0.nextVar)) = (ve, vidOpt) →
        evalSymExpr ⟨vars1, fun _ => a.mem, L.entrySp⟩ ve = w ∧
        exprMemLe 0 ve ∧
        exprVarsLt acc1.nextVar ve ∧
        (∀ nid, vidOpt = some nid → vars1 nid = w ∧ nid < acc1.nextVar) := by
      intro ve vidOpt hpair
      cases hpl : b.place with
      | reg r =>
        rw [hpl] at hpair hrp
        have hrlt : r.toNat < 31 := by unfold CutPlaceOk at hcp; rw [hpl] at hcp; exact hcp
        dsimp only at hpair
        rw [dite_eq_left hrlt] at hpair
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨rfl, rfl⟩ := hpair
        unfold readPlace at hrp; simp only [hrlt, ite_true, Option.some.injEq] at hrp
        have hr29 : r.toNat < 29 := hregs29 b List.mem_cons_self r hpl
        have hrg : a.gprs ⟨r.toNat, hrlt⟩ = w := by simpa [readReg, A64.State.readGpr, A64.State.maskWidth, hrlt] using hrp
        refine ⟨?_, exprMemLe_var _, by simp [baseReg, exprVarsLt]; omega, fun nid hn => by
          cases hn; exact ⟨by rw [hkeep_reg ⟨r.toNat, hrlt⟩ hr29]; exact hrg, by omega⟩⟩
        simp only [baseReg, evalSymExpr, hkeep_reg ⟨r.toNat, hrlt⟩ hr29, hrg]
      | const val =>
        rw [hpl] at hpair hrp
        simp only [Prod.mk.injEq] at hpair; obtain ⟨rfl, rfl⟩ := hpair
        unfold readPlace at hrp; simp only [Option.some.injEq] at hrp; subst hrp
        exact ⟨rfl, exprMemLe_const _, trivial, fun _ hn => by cases hn⟩
      | addr off total =>
        rw [hpl] at hpair hrp
        simp only [Prod.mk.injEq] at hpair; obtain ⟨rfl, rfl⟩ := hpair
        unfold readPlace at hrp; simp only [Option.some.injEq] at hrp; subst hrp
        refine ⟨?_, exprMemLe_bin _ _ (exprMemLe_var _) (exprMemLe_const _), ⟨?_, trivial⟩, fun _ hn => by cases hn⟩
        · rw [← hsp_eq b List.mem_cons_self off total hpl]
          show vars1 spVarId + _ = _
          rw [hkeep_lt spVarId (by unfold spVarId; omega)]
          rfl
        · show spVarId < _
          unfold spVarId
          omega
      | slotSp off sz =>
        rw [hpl] at hpair
        simp only [Prod.mk.injEq] at hpair; obtain ⟨rfl, rfl⟩ := hpair
        refine ⟨by simp [evalSymExpr, vars1], exprMemLe_var _, by simp [exprVarsLt]; omega, fun nid hn => by
          cases hn; exact ⟨by simp [vars1], by omega⟩⟩
    cases hpair_eq : (match b.place with
      | .reg r =>
        if h : r.toNat < 31 then (baseReg ⟨r.toNat, h⟩, some (20000 + r.toNat))
        else (.var acc0.nextVar, some acc0.nextVar)
      | .const val => (.const val, none)
      | .addr off total => (slotExpr spVarId off total, none)
      | .slotSp _ _ => (.var acc0.nextVar, some acc0.nextVar)) with
    | mk ve vidOpt =>
      obtain ⟨hve_w, hve_le, hve_vl, hvid_ok⟩ := hve_eval ve vidOpt hpair_eq
      have hcanon_eq : ValRep T b.ty v (evalSymExpr ⟨vars1, fun _ => a.mem, L.entrySp⟩
          (match b.mode, T.key b.ty with
            | .lowBits, .int true bw => if bw.bits < 64 then .un (.sext bw.bits) .x ve else ve
            | .lowBits, .int false bw => if bw.bits < 64 then .un (.zext bw.bits) .x ve else ve
            | .lowBits, .bool => .un (.zext 1) .x ve
            | .lowBits, .char => .un (.zext 32) .x ve
            | _, _ => ve)) := by
        simpa only [canonizeExpr] using canonize_valRepAt hve_w hv_at
      have hcanon_le : exprMemLe 0
          (match b.mode, T.key b.ty with
            | .lowBits, .int true bw => if bw.bits < 64 then .un (.sext bw.bits) .x ve else ve
            | .lowBits, .int false bw => if bw.bits < 64 then .un (.zext bw.bits) .x ve else ve
            | .lowBits, .bool => .un (.zext 1) .x ve
            | .lowBits, .char => .un (.zext 32) .x ve
            | _, _ => ve) := by
        cases b.mode with
        | canon => exact hve_le
        | lowBits =>
          cases T.key b.ty with
          | int s bw => cases s <;> (dsimp only; split <;> first | exact exprMemLe_un _ _ hve_le | exact hve_le)
          | bool => exact exprMemLe_un _ _ hve_le
          | char => exact exprMemLe_un _ _ hve_le
          | _ => exact hve_le
      have hcanon_vl : exprVarsLt acc1.nextVar
          (match b.mode, T.key b.ty with
            | .lowBits, .int true bw => if bw.bits < 64 then .un (.sext bw.bits) .x ve else ve
            | .lowBits, .int false bw => if bw.bits < 64 then .un (.zext bw.bits) .x ve else ve
            | .lowBits, .bool => .un (.zext 1) .x ve
            | .lowBits, .char => .un (.zext 32) .x ve
            | _, _ => ve) := by
        cases b.mode with
        | canon => exact hve_vl
        | lowBits =>
          cases T.key b.ty with
          | int s bw => cases s <;> (dsimp only; split <;> exact hve_vl)
          | bool => exact hve_vl
          | char => exact hve_vl
          | _ => exact hve_vl
      have hacc1_env : ∀ (vid : Ir.Vid) (p : Ir.Vid × Ir.Ty × SymExpr),
          acc1.irEnv.find? (fun x => x.1 == vid) = some p →
          ∃ v', irEnv[vid]? = some v' ∧ ValRep T p.2.1 v' (evalSymExpr ⟨vars1, fun _ => a.mem, L.entrySp⟩ p.2.2) := by
        intro vid p hf
        dsimp only [acc1, cutInitStep] at hf
        rw [hpair_eq] at hf
        simp only [List.find?_cons] at hf
        by_cases hbeq : (b.vid == vid) = true
        · rw [hbeq] at hf; simp only [Option.some.injEq] at hf; subst hf
          have hveq : b.vid = vid := eq_of_beq hbeq
          subst hveq; exact ⟨v, hget, hcanon_eq⟩
        · have hbf : (b.vid == vid) = false := by cases h : (b.vid == vid) <;> simp_all
          rw [hbf] at hf
          obtain ⟨v', hg', hv'⟩ := hacc_env vid p hf
          have heq_p : evalSymExpr ⟨vars1, fun _ => a.mem, L.entrySp⟩ p.2.2 =
              evalSymExpr ⟨vars0, fun _ => a.mem, L.entrySp⟩ p.2.2 :=
            evalSymExpr_congr_varsLt hkeep_lt (hvar_lt p (List.mem_of_find?_eq_some hf))
          exact ⟨v', hg', by rw [heq_p]; exact hv'⟩
      have hvar1_lt : ∀ p ∈ acc1.irEnv, exprVarsLt acc1.nextVar p.2.2 := by
        intro p hp
        dsimp only [acc1, cutInitStep] at hp; rw [hpair_eq] at hp; dsimp only at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hcanon_vl
        · exact exprVarsLt_mono (by omega) (hvar_lt p hp')
      have hnn1_lt : ∀ id ∈ acc1.nonNegVars, id < acc1.nextVar := by
        intro id hid
        dsimp only [acc1, cutInitStep] at hid; rw [hpair_eq] at hid; dsimp only at hid
        cases vidOpt with
        | none =>
          have h' : id ∈ acc0.nonNegVars := by simpa using hid
          have := hnn_lt id h'; omega
        | some nid =>
          have hnlt := (hvid_ok nid rfl).2
          cases hmode : b.mode with
          | lowBits =>
            rw [hmode] at hid
            have h' : id ∈ acc0.nonNegVars := by simpa using hid
            have := hnn_lt id h'; omega
          | canon =>
            rw [hmode] at hid hv_at
            cases hk : T.key b.ty with
            | int s bw =>
              rw [hk] at hid; cases s
              · dsimp only at hid; split at hid
                · rcases List.mem_cons.mp hid with rfl | h'
                  · exact hnlt
                  · have := hnn_lt id h'; omega
                · have := hnn_lt id hid; omega
              · dsimp only at hid; split at hid <;> (have := hnn_lt id hid; omega)
            | bool =>
              rw [hk] at hid; rcases List.mem_cons.mp hid with rfl | h'
              · exact hnlt
              · have := hnn_lt id h'; omega
            | char =>
              rw [hk] at hid; rcases List.mem_cons.mp hid with rfl | h'
              · exact hnlt
              · have := hnn_lt id h'; omega
            | _ =>
              rw [hk] at hid
              have h' : id ∈ acc0.nonNegVars := by simpa using hid
              have := hnn_lt id h'; omega
      have hci1_lt : ∀ p ∈ acc1.canonInts, p.1 < acc1.nextVar := by
        intro p hp
        dsimp only [acc1, cutInitStep] at hp; rw [hpair_eq] at hp; dsimp only at hp
        cases vidOpt with
        | none =>
          have h' : p ∈ acc0.canonInts := by simpa using hp
          have := hci_lt p h'; omega
        | some nid =>
          have hnlt := (hvid_ok nid rfl).2
          cases hmode : b.mode with
          | lowBits =>
            rw [hmode] at hp
            have h' : p ∈ acc0.canonInts := by simpa using hp
            have := hci_lt p h'; omega
          | canon =>
            rw [hmode] at hp
            cases hk : T.key b.ty with
            | int s bw =>
              rw [hk] at hp; cases s <;> dsimp only at hp <;> split at hp
              · rcases List.mem_cons.mp hp with rfl | h'
                · exact hnlt
                · have := hci_lt p h'; omega
              · have := hci_lt p hp; omega
              · rcases List.mem_cons.mp hp with rfl | h'
                · exact hnlt
                · have := hci_lt p h'; omega
              · have := hci_lt p hp; omega
            | bool =>
              rw [hk] at hp; rcases List.mem_cons.mp hp with rfl | h'
              · exact hnlt
              · have := hci_lt p h'; omega
            | char =>
              rw [hk] at hp; rcases List.mem_cons.mp hp with rfl | h'
              · exact hnlt
              · have := hci_lt p h'; omega
            | _ =>
              rw [hk] at hp
              have h' : p ∈ acc0.canonInts := by simpa using hp
              have := hci_lt p h'; omega
      have hacc1_le : IrEnvMemLe 0 acc1.irEnv := fun p hp => by
        dsimp only [acc1, cutInitStep] at hp; rw [hpair_eq] at hp; dsimp only at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hcanon_le
        · exact hacc_le p hp'
      have hacc1_nn : NonNegVarsOk ⟨vars1, fun _ => a.mem, L.entrySp⟩ acc1.nonNegVars := by
        intro id hid
        dsimp only [acc1, cutInitStep] at hid; rw [hpair_eq] at hid; dsimp only at hid
        cases vidOpt with
        | none =>
          dsimp only; rw [hkeep_lt id (hnn_lt id hid)]; exact hacc_nn id hid
        | some nid =>
          have hnw := (hvid_ok nid rfl).1
          cases hmode : b.mode with
          | lowBits =>
            rw [hmode] at hid; dsimp only; rw [hkeep_lt id (hnn_lt id hid)]; exact hacc_nn id hid
          | canon =>
            rw [hmode] at hid hv_at
            cases hk : T.key b.ty with
            | int s bw =>
              rw [hk] at hid; cases s
              · dsimp only at hid; split at hid
                · rename_i hbw
                  rcases List.mem_cons.mp hid with rfl | h'
                  · dsimp only; rw [hnw]; exact nonNeg_of_valRep_nat hv_at (by rw [hk]; exact decide_eq_true hbw)
                  · dsimp only; rw [hkeep_lt id (hnn_lt id h')]; exact hacc_nn id h'
                · dsimp only; rw [hkeep_lt id (hnn_lt id hid)]; exact hacc_nn id hid
              · dsimp only at hid; split at hid <;> (dsimp only; rw [hkeep_lt id (hnn_lt id hid)]; exact hacc_nn id hid)
            | bool =>
              rw [hk] at hid; rcases List.mem_cons.mp hid with rfl | h'
              · dsimp only; rw [hnw]; exact nonNeg_of_valRep_nat hv_at (by rw [hk])
              · dsimp only; rw [hkeep_lt id (hnn_lt id h')]; exact hacc_nn id h'
            | char =>
              rw [hk] at hid; rcases List.mem_cons.mp hid with rfl | h'
              · dsimp only; rw [hnw]; exact nonNeg_of_valRep_nat hv_at (by rw [hk])
              · dsimp only; rw [hkeep_lt id (hnn_lt id h')]; exact hacc_nn id h'
            | _ =>
              rw [hk] at hid; dsimp only; rw [hkeep_lt id (hnn_lt id hid)]; exact hacc_nn id hid
      have hacc1_ci : CanonIntsOk ⟨vars1, fun _ => a.mem, L.entrySp⟩ acc1.canonInts := by
        intro p hmem
        dsimp only [acc1, cutInitStep] at hmem; rw [hpair_eq] at hmem; dsimp only at hmem
        cases vidOpt with
        | none =>
          dsimp only; rw [hkeep_lt p.1 (hci_lt p hmem)]; exact hacc_ci p hmem
        | some nid =>
          have hnw := (hvid_ok nid rfl).1
          cases hmode : b.mode with
          | lowBits =>
            rw [hmode] at hmem; dsimp only; rw [hkeep_lt p.1 (hci_lt p hmem)]; exact hacc_ci p hmem
          | canon =>
            rw [hmode] at hmem hv_at
            cases hk : T.key b.ty with
            | int s' bw =>
              rw [hk] at hmem; cases s' <;> dsimp only at hmem <;> split at hmem
              · rename_i hbw
                rcases List.mem_cons.mp hmem with rfl | h'
                · dsimp only; rw [hnw]; exact canonInt_of_valRep hk hbw hv_at
                · dsimp only; rw [hkeep_lt p.1 (hci_lt p h')]; exact hacc_ci p h'
              · dsimp only; rw [hkeep_lt p.1 (hci_lt p hmem)]; exact hacc_ci p hmem
              · rename_i hbw
                rcases List.mem_cons.mp hmem with rfl | h'
                · dsimp only; rw [hnw]; exact canonInt_of_valRep hk hbw hv_at
                · dsimp only; rw [hkeep_lt p.1 (hci_lt p h')]; exact hacc_ci p h'
              · dsimp only; rw [hkeep_lt p.1 (hci_lt p hmem)]; exact hacc_ci p hmem
            | bool =>
              rw [hk] at hmem; rcases List.mem_cons.mp hmem with rfl | h'
              · dsimp only; rw [hnw]; exact canonBool_of_valRep hk hv_at
              · dsimp only; rw [hkeep_lt p.1 (hci_lt p h')]; exact hacc_ci p h'
            | char =>
              rw [hk] at hmem; rcases List.mem_cons.mp hmem with rfl | h'
              · dsimp only; rw [hnw]; exact canonChar_of_valRep hk hv_at
              · dsimp only; rw [hkeep_lt p.1 (hci_lt p h')]; exact hacc_ci p h'
            | _ =>
              rw [hk] at hmem; dsimp only; rw [hkeep_lt p.1 (hci_lt p hmem)]; exact hacc_ci p hmem
      obtain ⟨varsF, hltF, hgeF, henvF, hleF, hnnF, hciF, hslF⟩ :=
        ih acc1 vars1 (by omega) hnn1_lt hci1_lt hvar1_lt hkeep_reg
          (fun x hx r hr => hregs29 x (List.mem_cons_of_mem _ hx) r hr)
          (fun x hx off total h => by
            rw [← hsp_eq x (List.mem_cons_of_mem _ hx) off total h]
            show vars1 spVarId + _ = _
            rw [hkeep_lt spVarId (by unfold spVarId; omega)])
          hbinds' hacc1_env hacc1_le hacc1_nn hacc1_ci
      refine ⟨varsF, fun id h => (hltF id (by omega)).trans (hkeep_lt id h),
        fun id hge => (hgeF id hge).trans (by
          have hle_n : acc0.nextVar < (List.foldl (cutInitStep T) (cutInitStep T acc0 b) bs).nextVar :=
            Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (cutInit_fold_nextVar_ge T bs (cutInitStep T acc0 b))
          dsimp only [vars1]; rw [ite_eq_right (by omega)]),
        henvF, hleF, hnnF, hciF, fun k x hx off sz hp => ?_⟩
      cases k with
      | zero =>
        cases hx
        rw [hrp, Nat.add_zero, hltF acc0.nextVar (by omega)]
        exact congrArg some (ite_eq_left (c := acc0.nextVar = acc0.nextVar) rfl).symm
      | succ k =>
        have h := hslF k x hx off sz hp
        rw [hnext1] at h
        rw [h, Nat.add_assoc, Nat.add_comm 1 k]

theorem decodeCallHandlerLoop_same_hpc {c : Code} {hpc hp : BitVec 64}
    {fuel : Nat} {pc : BitVec 64} {w0 w1 : Option (BitVec 32)} {k : Ir.TrapKind} {s : Nat}
    (h : decodeCallHandlerLoop c hpc fuel pc w0 w1 = some (.callHandler hp k s)) :
    hpc = hp := by
  induction fuel generalizing pc w0 w1 with
  | zero => cases h
  | succ n ih =>
    unfold decodeCallHandlerLoop at h
    split at h
    · cases h
    · cases hd : c.decodeAt pc with
      | none => rw [hd] at h; cases h
      | some p =>
        obtain ⟨w, instr⟩ := p; rw [hd] at h
        cases instr with
        | bl imm26 =>
          simp only at h
          by_cases hbt : (pc + (imm26.signExtend 64 <<< 2) != hpc) = true
          · simp [hbt] at h
          · simp only [hbt, Bool.false_eq_true, ite_false] at h
            cases h0 : w0 with
            | none => simp [h0] at h
            | some kBv =>
              cases h1 : w1 with
              | none => simp [h0, h1] at h
              | some sBv =>
                simp [h0, h1] at h
                cases ht : trapKindOfCode kBv.toNat <;> simp [ht] at h
                exact h.1
        | movWide op wd rd imm16 hw =>
          cases wd
          · dsimp only at h
            cases hmv : applyMovImmW (if rd == 0#5 then w0 else if rd == 1#5 then w1 else none) (.movWide op .w rd imm16 hw) with
            | none => rw [hmv] at h; cases h
            | some q => rw [hmv] at h; exact ih h
          · simp at h
        | logicImm op wd rd rn n' immr imms =>
          cases op <;> cases wd <;> try (simp at h; done)
          dsimp only at h
          cases hmv : applyMovImmW (if rd == 0#5 then w0 else if rd == 1#5 then w1 else none) (.logicImm .orr .w rd rn n' immr imms) with
          | none => rw [hmv] at h; cases h
          | some q => rw [hmv] at h; exact ih h
        | _ => simp at h

private theorem inBounds_one_of_four' {c : Code} {pc : BitVec 64}
    (h : c.inBounds pc 4 = true) : c.inBounds pc 1 = true := by
  unfold Code.inBounds at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨h.1.1, by omega⟩, by omega⟩

theorem decodeCallHandlerLoop_steps {c : Code} {hpc : BitVec 64} {fuel : Nat}
    {a a' : A64.State} {w0 w1 : Option (BitVec 32)} {k : Ir.TrapKind} {s : Nat}
    (hL : CodeLoaded c a)
    (hhpc_out : c.inBounds hpc 1 = false)
    (hdec : decodeCallHandlerLoop c hpc fuel a.pc w0 w1 = some (.callHandler hpc k s))
    (hrun : runMovsAndBl fuel a = some a') :
    ∃ kStub, 0 < kStub ∧ A64StepsUntil (fun x => x.pc = hpc) kStub a a' ∧ a'.pc = hpc := by
  induction fuel generalizing a w0 w1 with
  | zero => cases hdec
  | succ n ih =>
    unfold decodeCallHandlerLoop at hdec
    unfold runMovsAndBl at hrun
    by_cases hin : c.inBounds a.pc 4 = true
    · simp only [hin, Bool.not_true, Bool.false_eq_true, ite_false] at hdec
      cases hd : c.decodeAt a.pc with
      | none => rw [hd] at hdec; cases hdec
      | some p =>
        obtain ⟨w, instr⟩ := p; rw [hd] at hdec
        have hpc_al : a.pc.toNat % 4 = 0 := by
          unfold Code.decodeAt Code.readU32 at hd
          by_cases hm : (a.pc.toNat % 4 != 0) = true
          · simp [hm] at hd
          · cases h : (a.pc.toNat % 4 == 0)
            · simp [bne, h] at hm
            · exact eq_of_beq h
        have hnot_hpc : a.pc ≠ hpc := by
          intro he
          have h1 := inBounds_one_of_four' hin
          rw [he, hhpc_out] at h1; cases h1
        have hst_eq := code_step_eq_execInstr hL hpc_al hin hd
        have hru : a.readU32 a.pc = some w ∧ A64.decode w = some instr := by
          unfold Code.decodeAt at hd
          cases hr : c.readU32 a.pc with
          | none => rw [hr] at hd; cases hd
          | some w' =>
            rw [hr] at hd
            dsimp only [Bind.bind, Option.bind, Pure.pure] at hd
            cases hdw : A64.decode w' with
            | none => rw [hdw] at hd; cases hd
            | some i' =>
              rw [hdw] at hd; simp only [Option.some.injEq, Prod.mk.injEq] at hd
              obtain ⟨rfl, rfl⟩ := hd
              exact ⟨by rw [code_readU32_eq_state hL hpc_al hin]; exact hr, hdw⟩
        have hal_b : (!A64.isAligned a.pc 4) = false := by
          unfold A64.isAligned; simp [hpc_al]
        simp only [hal_b, Bool.false_eq_true, ite_false, hru.1, hru.2] at hrun
        cases instr with
        | bl imm26 =>
          simp only at hdec hrun
          by_cases hbt : (a.pc + (imm26.signExtend 64 <<< 2) != hpc) = true
          · simp [hbt] at hdec
          · have htg : a.pc + (imm26.signExtend 64 <<< 2) = hpc := by
              cases hb : (a.pc + (imm26.signExtend 64 <<< 2) == hpc)
              · simp [bne, hb] at hbt
              · exact eq_of_beq hb
            cases hx : A64.execInstr a w (.bl imm26) with
            | next s' =>
              rw [hx] at hrun; simp only [Option.some.injEq] at hrun; subst hrun
              have hpc' : s'.pc = hpc := by
                simp only [A64.execInstr, A64.State.setPc, A64.State.writeGpr, A64.StepOut.next.injEq] at hx
                subst hx; exact htg
              exact ⟨1, Nat.zero_lt_one, .succ hnot_hpc (hst_eq.trans hx) .zero, hpc'⟩
            | _ => rw [hx] at hrun; cases hrun
        | movWide op wd rd imm16 hw =>
          simp only at hdec hrun
          cases op <;> cases wd <;> simp [applyMovImmW] at hdec
          · split at hdec
            · cases hdec
            · by_cases his : isMovImmW01 (.movWide .movn .w rd imm16 hw) = true
              · simp only [his, ite_true] at hrun
                cases hx : A64.execInstr a w (.movWide .movn .w rd imm16 hw) with
                | next a1 =>
                  rw [hx] at hrun
                  have hmp : a1.mem = a.mem ∧ a1.pc = a.pc + 4#64 := by
                    simp only [A64.execInstr, A64.StepOut.next.injEq] at hx; subst hx
                    unfold A64.advance A64.State.setPc A64.State.writeGpr; split <;> exact ⟨rfl, rfl⟩
                  have hL' : CodeLoaded c a1 := fun i hi => by rw [hmp.1]; exact hL i hi
                  rw [← hmp.2] at hdec
                  obtain ⟨ks, hks, hst, hpce⟩ := ih hL' hdec hrun
                  exact ⟨ks + 1, by omega, .succ hnot_hpc (hst_eq.trans hx) hst, hpce⟩
                | _ => rw [hx] at hrun; cases hrun
              · simp [his] at hrun
          · split at hdec
            · cases hdec
            · by_cases his : isMovImmW01 (.movWide .movz .w rd imm16 hw) = true
              · simp only [his, ite_true] at hrun
                cases hx : A64.execInstr a w (.movWide .movz .w rd imm16 hw) with
                | next a1 =>
                  rw [hx] at hrun
                  have hmp : a1.mem = a.mem ∧ a1.pc = a.pc + 4#64 := by
                    simp only [A64.execInstr, A64.StepOut.next.injEq] at hx; subst hx
                    unfold A64.advance A64.State.setPc A64.State.writeGpr; split <;> exact ⟨rfl, rfl⟩
                  have hL' : CodeLoaded c a1 := fun i hi => by rw [hmp.1]; exact hL i hi
                  rw [← hmp.2] at hdec
                  obtain ⟨ks, hks, hst, hpce⟩ := ih hL' hdec hrun
                  exact ⟨ks + 1, by omega, .succ hnot_hpc (hst_eq.trans hx) hst, hpce⟩
                | _ => rw [hx] at hrun; cases hrun
              · simp [his] at hrun
          · cases hcur : (if rd = 0#5 then w0 else if rd = 1#5 then w1 else none) with
            | none => rw [hcur] at hdec; simp at hdec
            | some pv =>
              rw [hcur] at hdec; dsimp only at hdec
              split at hdec
              · cases hdec
              · by_cases his : isMovImmW01 (.movWide .movk .w rd imm16 hw) = true
                · simp only [his, ite_true] at hrun
                  cases hx : A64.execInstr a w (.movWide .movk .w rd imm16 hw) with
                  | next a1 =>
                    rw [hx] at hrun
                    have hmp : a1.mem = a.mem ∧ a1.pc = a.pc + 4#64 := by
                      simp only [A64.execInstr, A64.StepOut.next.injEq] at hx; subst hx
                      unfold A64.advance A64.State.setPc A64.State.writeGpr; split <;> exact ⟨rfl, rfl⟩
                    have hL' : CodeLoaded c a1 := fun i hi => by rw [hmp.1]; exact hL i hi
                    rw [← hmp.2] at hdec
                    obtain ⟨ks, hks, hst, hpce⟩ := ih hL' hdec hrun
                    exact ⟨ks + 1, by omega, .succ hnot_hpc (hst_eq.trans hx) hst, hpce⟩
                  | _ => rw [hx] at hrun; cases hrun
                · simp [his] at hrun
        | logicImm op wd rd rn n immr imms =>
          simp only at hdec hrun
          cases op <;> cases wd <;> simp [applyMovImmW] at hdec
          by_cases his : isMovImmW01 (.logicImm .orr .w rd rn n immr imms) = true
          · simp only [his, ite_true] at hrun
            cases hx : A64.execInstr a w (.logicImm .orr .w rd rn n immr imms) with
            | next a1 =>
              rw [hx] at hrun
              have hmp : a1.mem = a.mem ∧ a1.pc = a.pc + 4#64 := by
                dsimp only [A64.execInstr] at hx
                cases hdm : A64.decodeBitMasks n imms immr true .w with
                | none => rw [hdm] at hx; cases hx
                | some q =>
                  rw [hdm] at hx; simp only [A64.StepOut.next.injEq] at hx; subst hx
                  have hsf : A64.LogicOp.orr.setsFlags = false := rfl
                  simp only [hsf, Bool.false_eq_true, ite_false]
                  have hwr_m : ∀ v, (a.writeGprSp rd .w v).mem = a.mem := fun v => by
                    unfold A64.State.writeGprSp
                    by_cases h1 : rd.toNat < 31
                    · rw [ite_eq_left h1]
                    · rw [ite_eq_right h1]
                  have hwr_p : ∀ v, (a.writeGprSp rd .w v).pc = a.pc := fun v => by
                    unfold A64.State.writeGprSp
                    by_cases h1 : rd.toNat < 31
                    · rw [ite_eq_left h1]
                    · rw [ite_eq_right h1]
                  exact ⟨hwr_m _, by unfold A64.advance A64.State.setPc; exact congrArg (· + 4#64) (hwr_p _)⟩
              have hL' : CodeLoaded c a1 := fun i hi => by rw [hmp.1]; exact hL i hi
              rw [← hmp.2] at hdec
              by_cases hskip : (¬rd = 0#5 ∧ ¬rd = 1#5 ∨ ¬rn = A64.Reg.zr)
              · simp [hskip] at hdec
              · simp only [hskip, ite_false] at hdec
                cases hdm : A64.decodeBitMasks n imms immr true .w with
                | none => simp [hdm] at hdec
                | some q =>
                  simp only [hdm] at hdec
                  obtain ⟨ks, hks, hst, hpce⟩ := ih hL' hdec hrun
                  exact ⟨ks + 1, by omega, .succ hnot_hpc (hst_eq.trans hx) hst, hpce⟩
            | _ => rw [hx] at hrun; cases hrun
          · simp [his] at hrun
        | _ => simp at hdec
    · simp [hin] at hdec

theorem forIn_unit_ok' {α : Type} (xs : List α) (f : α → Except Refusal Unit)
    (g : α → PUnit → Except Refusal (ForInStep PUnit))
    (hg : ∀ x s, g x s = Except.casesOn (f x) Except.error (fun _ => Except.ok (ForInStep.yield PUnit.unit)))
    (hfor : forIn (m := Except Refusal) xs PUnit.unit g = Except.ok PUnit.unit) :
    ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => exact fun _ hx => nomatch hx
  | cons x xs ih =>
    rw [List.forIn_cons, hg x PUnit.unit] at hfor
    cases hf : f x with
    | error e => rw [hf] at hfor; simp only [Bind.bind, Except.bind] at hfor; cases hfor
    | ok u =>
      cases u; rw [hf] at hfor; simp only [Bind.bind, Except.bind] at hfor
      intro y hy; cases hy with
      | head => exact hf
      | tail _ hm => exact ih hfor y hm

theorem runTrapStub_callHandler_steps {L : Layout} {c : Code} {tenv : TrapEnv}
    {a0 a : A64.State} {m' : Ir.Mem} {stubPc hpc : BitVec 64} {k : Ir.TrapKind} {sNat : Nat}
    (hdec : decodeTrapStub c tenv stubPc = some (.callHandler hpc k sNat))
    (ha_pc : a.pc = stubPc)
    (hhpc_out : c.inBounds hpc 1 = false)
    (hs_lt : sNat < 2 ^ 32)
    (hsp : (L.entrySp.toNat : Int) + L.frameMode.bodySpDelta = (a.sp.toNat : Int))
    (hcs : CalleeSavedTrapOk L a0 a)
    (hmOk : m'.Ok) (hdisj : DisjointMem L m')
    (hL : CodeLoaded c a) (hMT : CodeMatchesText c m')
    (hFM : FrameMapped L a) (hMA : MemAgree m' a) :
    ∃ (kStub : Nat) (a' : A64.State),
      0 < kStub ∧
      A64StepsUntil (fun x => x.pc = hpc) kStub a a' ∧
      a'.pc = hpc ∧
      TrapRel tenv L c a0 k (some sNat) m' (.callTrap hpc ((a'.readGpr 0#5 .w).setWidth 32) ((a'.readGpr 1#5 .w).setWidth 32) a') := by
  obtain ⟨aTerm, hrun, htrap⟩ := runTrapStub_callHandler_sound hdec ha_pc hs_lt hsp hcs hmOk hdisj hL hMT hFM hMA
  have hloop : decodeCallHandlerLoop c hpc maxStubMovs a.pc none none = some (.callHandler hpc k sNat) := by
    rw [ha_pc]
    unfold decodeTrapStub at hdec
    by_cases hbad : (stubPc.toNat % 4 != 0 || !c.inBounds stubPc 4) = true
    · simp [hbad] at hdec
    simp only [hbad, Bool.false_eq_true, ite_false] at hdec
    cases hd : c.decodeAt stubPc with
    | none => rw [hd] at hdec; cases hdec
    | some p =>
      obtain ⟨ws, instrs⟩ := p; rw [hd] at hdec
      cases instrs with
      | brk imm =>
        simp only at hdec
        by_cases h1 : imm.toNat < 0x100
        · rw [if_pos h1] at hdec; cases hdec
        rw [if_neg h1] at hdec
        cases ht : trapKindOfCode (imm.toNat - 0x100) with
        | none => rw [ht] at hdec; cases hdec
        | some k' =>
          rw [ht] at hdec; cases hs' : tenv.siteAt stubPc with
          | none => rw [hs'] at hdec; cases hdec
          | some q => rw [hs'] at hdec; dsimp only at hdec; split at hdec <;> cases hdec
      | udf imm =>
        simp only at hdec
        by_cases h1 : (imm != 0#16) = true
        · rw [if_pos h1] at hdec; cases hdec
        rw [if_neg h1] at hdec
        cases hs' : tenv.siteAt stubPc with
        | none => rw [hs'] at hdec; cases hdec
        | some q => rw [hs'] at hdec; cases hdec
      | _ =>
        cases hhp : tenv.handlerPc with
        | none => simp [hhp] at hdec
        | some hp =>
          simp only [hhp, ← hd] at hdec
          by_cases hcb : c.inBounds hp 1 = true
          · rw [ite_eq_left hcb] at hdec; cases hdec
          · rw [ite_eq_right hcb] at hdec
            have he := decodeCallHandlerLoop_same_hpc hdec
            subst he; exact hdec
  unfold runTrapStub at hrun
  simp only [ha_pc, bne_self_eq_false, Bool.false_eq_true, ite_false, hdec] at hrun
  cases hm : runMovsAndBl maxStubMovs a with
  | none => rw [hm] at hrun; cases hrun
  | some a' =>
    rw [hm] at hrun; dsimp only at hrun
    by_cases hpe : (a'.pc == hpc) = true
    · rw [ite_eq_left hpe] at hrun; simp only [Option.some.injEq] at hrun; subst hrun
      obtain ⟨kStub, hpos, hst, hpce⟩ := decodeCallHandlerLoop_steps hL hhpc_out hloop hm
      exact ⟨kStub, a', hpos, hst, hpce, htrap⟩
    · rw [ite_eq_right hpe] at hrun; cases hrun

end A64Leaf
