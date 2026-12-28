import A64.Theorems
import A64Leaf.SymA64Sound
import A64Leaf.Ones

set_option autoImplicit false

namespace A64Leaf

theorem quad_step {c : Code} {tenv : TrapEnv} {a : A64.State} {q : A64.QuadInstr} (hL : CodeLoaded c a)
    (hq : quadAt c tenv a.pc = some q) : A64.step a = A64.execQuad a q := by
  unfold quadAt at hq
  split at hq
  · rename_i hp
    unfold plainAt at hp
    have hin := (Bool.and_eq_true _ _ ▸ hp).1
    cases hr : c.readU32 a.pc with
    | none => rw [hr] at hq; cases hq
    | some w =>
      rw [hr] at hq
      dsimp only at hq
      split at hq
      · rename_i hd
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hd
        have hal : a.pc.toNat % 4 = 0 := by
          unfold Code.readU32 at hr
          by_cases hm : (a.pc.toNat % 4 != 0) = true
          · rw [ite_eq_left hm] at hr; cases hr
          · simpa using hm
        have hs : a.readU32 a.pc = some w := by rw [code_readU32_eq_state hL hal hin, hr]
        exact A64.step_quad a w q hal hs hd.1 hd.2 hq
      · cases hq
  · cases hq

theorem plain_go {c : Code} {tenv : TrapEnv} {exitLr : BitVec 64}
    {b : A64.State} (hb : plainAt c tenv b.pc = true) : ¬ leafStop c tenv exitLr b := by
  intro hs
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

theorem quadAt_plain {c : Code} {tenv : TrapEnv} {pc : BitVec 64} {q : A64.QuadInstr}
    (hq : quadAt c tenv pc = some q) : plainAt c tenv pc = true := by
  unfold quadAt at hq
  split at hq
  · assumption
  · cases hq

theorem quadLoads_same {fm : FrameMode} {sp fp : Nat} {base : A64.Reg} : ∀ {es vs : List SymExpr} {ss s' : SymState},
    quadLoads fm sp fp base es ss = .ok (vs, s') →
    s' = { ss with reads := s'.reads } ∧ (∀ r ∈ ss.reads, r ∈ s'.reads) ∧ vs.length = es.length := by
  intro es
  induction es with
  | nil => intro vs ss s' h; cases h; exact ⟨rfl, fun _ h => h, rfl⟩
  | cons e es ih =>
    intro vs ss s' h
    unfold quadLoads at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hr
          cases h
          obtain ⟨h1, h2, h3⟩ := ih hr
          exact ⟨h1, h2, congrArg (· + 1) h3⟩
    · dsimp only at h
      split at h
      · cases h
      · rename_i hr
        cases h
        obtain ⟨h1, h2, h3⟩ := ih hr
        exact ⟨h1, fun r hr => h2 r (List.mem_cons_of_mem _ hr), congrArg (· + 1) h3⟩

def Loaded (ρ : SymEnv) (a : A64.State) : List SymExpr → List SymExpr → Prop
  | e :: es, v :: vs => A64.readMem a .x (evalSymExpr ρ e) = some (evalSymExpr ρ v) ∧ Loaded ρ a es vs
  | [], [] => True
  | _, _ => False

theorem Loaded.mem {ρ : SymEnv} {a b : A64.State} (h : b.mem = a.mem) : ∀ {es vs : List SymExpr},
    Loaded ρ a es vs → Loaded ρ b es vs
  | [], [], _ => trivial
  | e :: es, v :: vs, hl => by
    refine ⟨?_, Loaded.mem h hl.2⟩
    rw [← hl.1]
    show b.readU64 _ = a.readU64 _
    unfold A64.State.readU64 A64.State.readU32
    rw [h]
  | [], _ :: _, hl => hl.elim
  | _ :: _, [], hl => hl.elim

theorem quadLoads_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr} {ρ : SymEnv}
    {a : A64.State} {irRev : List SymWrite} {irReads aoReads : List SymRead} {base : A64.Reg}
    (hOk : L.Ok c) (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr) (hmem_step : MemIrStepOk L ρ irRev irReads)
    (hread_disj : ∀ r ∈ irReads, ∀ j : Nat, j < r.mw.bytes →
      L.frameSpan.contains (evalSymExpr ρ r.addr + BitVec.ofNat 64 j) 1 = false)
    (hcov : readsCovered aoReads irReads = true) : ∀ {es vs : List SymExpr} {ss s' : SymState},
    A64FrameRel L c spVarId fpVarId initRegs ρ ss a →
    quadLoads L.frameMode spVarId fpVarId base es ss = .ok (vs, s') → (∀ r ∈ s'.reads, r ∈ aoReads) →
    Loaded ρ a es vs ∧ (es ≠ [] → base = 31#5 → a.sp.toNat % 16 = 0) := by
  intro es
  induction es with
  | nil => intro vs ss s' _ h _; cases h; exact ⟨trivial, fun h => absurd rfl h⟩
  | cons e es ih =>
    intro vs ss s' hrel h hsub
    unfold quadLoads at h
    split at h
    · cases h
    · rename_i hchk
      have ⟨hal, _, hcl⟩ := eval_symFrameAddrCheck_ok rfl hOk hsp_var hfp_var hrel.2.1 hchk
      split at h
      · cases h
      · rename_i hlook
        split at h
        · cases h
        · rename_i hr
          cases h
          have hrm := frame_load_readMem (mw := .x) hOk hsp_var hfp_var hrel (fun _ => rfl) hcl hlook
          simp only [Bool.false_eq_true, ite_false] at hrm
          exact ⟨⟨hrm, (ih hrel hr hsub).1⟩, fun _ => hal⟩
    · rename_i hchk
      have ⟨hal, _, _⟩ := eval_symFrameAddrCheck_ok rfl hOk hsp_var hfp_var hrel.2.1 hchk
      dsimp only at h
      split at h
      · cases h
      · rename_i hr
        cases h
        have hin := hsub _ ((quadLoads_same hr).2.1 _ (List.mem_cons_self))
        obtain ⟨ir, hir, hid, haddr, hmw⟩ := readsCovered_mem hcov hin
        have haddr' : evalSymExpr ρ e = evalSymExpr ρ ir.addr := (eval_simpConst ρ e).symm.trans haddr
        have ⟨_, hrm⟩ := readMem_irMem_eq_sym (signed := false) (wd := .x) (mw := .x) hOk hrel.2.2.2.2.1
          ⟨ir, hir, hid, haddr', hmw⟩ hmem_step.2.2.2.1 hread_disj
        simp only [Bool.false_eq_true, ite_false] at hrm
        exact ⟨⟨hrm, (ih (hrel.with_reads _) hr hsub).1⟩, fun _ => hal⟩

def Held (ρ : SymEnv) (a : A64.State) : List A64.Reg → List SymExpr → Prop
  | r :: rs, lo :: hi :: vs => a.getV r = evalSymExpr ρ hi ++ evalSymExpr ρ lo ∧ Held ρ a rs vs
  | [], [] => True
  | _, _ => False

theorem get_set_ne (a : A64.State) {r q : A64.Reg} (h : r ≠ q) (v : BitVec 128) : (a.setV q v).getV r = a.getV r := by
  unfold A64.State.setV A64.State.getV
  exact ite_eq_right fun hc => h (BitVec.eq_of_toNat_eq hc)

theorem Held.keep {ρ : SymEnv} {a b : A64.State} : ∀ {rs : List A64.Reg} {vs : List SymExpr},
    (∀ r ∈ rs, b.getV r = a.getV r) → Held ρ a rs vs → Held ρ b rs vs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _ :: _, hk, h =>
    ⟨(hk _ List.mem_cons_self).trans h.1, Held.keep (fun r hr => hk r (List.mem_cons_of_mem _ hr)) h.2⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, [_], _, h => h.elim

theorem loadQuads_ok {ρ : SymEnv} : ∀ {rs : List A64.Reg} {a : A64.State} {e : SymExpr} {vs : List SymExpr},
    rs.Nodup → Loaded ρ a (quadAddrs e rs) vs →
    ∃ t, A64.loadQuads a (evalSymExpr ρ e) rs = .ok t ∧ Held ρ t rs vs ∧ (∀ r, r ∉ rs → t.getV r = a.getV r) ∧
      t.mem = a.mem ∧ t.pc = a.pc ∧ t.sp = a.sp ∧ t.nzcv = a.nzcv ∧ t.gprs = a.gprs ∧ t.sysregs = a.sysregs
  | [], a, _, [], _, _ => ⟨a, rfl, trivial, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | [], _, _, _ :: _, _, h => h.elim
  | _ :: _, _, _, [], _, h => h.elim
  | _ :: _, _, _, [_], _, h => h.2.elim
  | r :: rs, a, e, lo :: hi :: vs, hn, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have hn' := List.nodup_cons.mp hn
    rw [eval_symAddrOffset] at h2
    have hq : A64.readQuad a (evalSymExpr ρ e) = some (evalSymExpr ρ hi ++ evalSymExpr ρ lo) := by
      unfold A64.readQuad; rw [h1, h2]
    let b := a.setV r (evalSymExpr ρ hi ++ evalSymExpr ρ lo)
    obtain ⟨t, ht, hh, ho, hm, hp, hs, hz, hg, hy⟩ := loadQuads_ok (a := b) hn'.2 (Loaded.mem (a := a) (b := b) rfl h3)
    rw [eval_symAddrOffset] at ht
    refine ⟨t, ?_, ⟨(ho r hn'.1).trans (get_set _ _ _), hh⟩, fun q hq => ?_, hm, hp, hs, hz, hg, hy⟩
    · unfold A64.loadQuads; rw [hq]; exact ht
    · rw [ho q fun h => hq (List.mem_cons_of_mem _ h)]
      exact get_set_ne _ (fun h => hq (List.mem_cons.mpr (.inl h))) _

theorem quadStores_same {fm : FrameMode} {sp fp : Nat} {base : A64.Reg} : ∀ {es vs : List SymExpr} {ss s' : SymState},
    quadStores fm sp fp base es vs ss = .ok s' →
    s'.path = ss.path ∧ s'.steps = ss.steps ∧ s'.pc = ss.pc ∧ s'.reads = ss.reads ∧
    (∃ pfx, SymWriteIr s'.writes = pfx ++ SymWriteIr ss.writes) ∧
    s'.memId + (SymWriteIr ss.writes).length = ss.memId + (SymWriteIr s'.writes).length := by
  intro es
  induction es with
  | nil => intro vs ss s' h; unfold quadStores at h; cases h; exact ⟨rfl, rfl, rfl, rfl, ⟨[], rfl⟩, rfl⟩
  | cons e es ih =>
    intro vs ss s' h
    cases vs with
    | nil => unfold quadStores at h; cases h; exact ⟨rfl, rfl, rfl, rfl, ⟨[], rfl⟩, rfl⟩
    | cons v vs =>
      unfold quadStores at h
      split at h
      · cases h
      · rename_i sp _
        obtain ⟨h1, h2, h3, h4, ⟨pfx, h5⟩, h6⟩ := ih h
        refine ⟨h1, h2, h3, h4, ?_, ?_⟩
        · cases sp with
          | frame =>
            refine ⟨pfx, h5.trans ?_⟩
            show pfx ++ SymWriteIr (_ :: ss.writes) = _
            rw [symWriteIr_cons_frame _ _ rfl]
          | irMem =>
            refine ⟨pfx ++ [{ id := ss.memId, space := .irMem, addr := e, mw := .x, val := v }], h5.trans ?_⟩
            show pfx ++ SymWriteIr (_ :: ss.writes) = _
            rw [symWriteIr_cons_irMem _ _ rfl, List.append_assoc]; rfl
        · cases sp with
          | frame =>
            have : (SymWriteIr (quadStore .frame e v ss).writes) = SymWriteIr ss.writes := symWriteIr_cons_frame _ _ rfl
            rw [this] at h6; exact h6
          | irMem =>
            have : (SymWriteIr (quadStore .irMem e v ss).writes).length = (SymWriteIr ss.writes).length + 1 := by
              show (SymWriteIr (_ :: ss.writes)).length = _
              rw [symWriteIr_cons_irMem _ _ rfl]; rfl
            have hm : (quadStore .irMem e v ss).memId = ss.memId + 1 := rfl
            omega

theorem quadStore_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr} {ρ : SymEnv}
    {ss : SymState} {a : A64.State} {irRev : List SymWrite} {irReads : List SymRead} {aoWrites : List SymWrite}
    {base : A64.Reg} {e v : SymExpr} {sp : SymSpace}
    (hOk : L.Ok c) (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (hchk : symFrameAddrCheck L.frameMode spVarId fpVarId ss.pc ss base e 8 = .ok sp)
    (hmem_step : MemIrStepOk L ρ irRev irReads) (hir_all : ∀ x ∈ irRev, x.space = .irMem)
    (hwrite_code_disj : ∀ x ∈ irRev, ∀ j : Nat, j < x.mw.bytes → ∀ i : Nat, i < c.size →
      c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ x.addr + BitVec.ofNat 64 j)
    (hmatch : writeListsEq aoWrites irRev = true)
    (hsfx : ∃ pfx, SymWriteIr aoWrites = pfx ++ SymWriteIr (quadStore sp e v ss).writes)
    (hmid_inv : ss.memId = (SymWriteIr ss.writes).length) :
    A64.writeWord a (evalSymExpr ρ e) (evalSymExpr ρ v) =
        some (A64.writeMem a .x (evalSymExpr ρ e) (evalSymExpr ρ v)) ∧
      (base = 31#5 → a.sp.toNat % 16 = 0) ∧
      A64FrameRel L c spVarId fpVarId initRegs ρ (quadStore sp e v ss)
        (A64.writeMem a .x (evalSymExpr ρ e) (evalSymExpr ρ v)) := by
  have ⟨hal, _, hcl⟩ := eval_symFrameAddrCheck_ok rfl hOk hsp_var hfp_var hrel.2.1 hchk
  cases sp with
  | frame =>
    obtain ⟨locals, hls, ra, hfm, hr, hlo, hhi, hcont⟩ := classifyAddr_frame_spec rfl hOk hsp_var hfp_var hcl
    have hmapped := frame_bytes_mapped hOk hrel.2.2.2.2.2.2.1 hcont
    refine ⟨by unfold A64.writeWord; exact ite_eq_left hmapped, hal, ?_⟩
    exact hrel.write_frame hOk hsp_var (fun l _ hl => hfp_var (by intro hc; rw [hl] at hc; cases hc))
      .x e v ra locals hfm (by rwa [← hfm]) hlo hhi hcont
  | irMem =>
    let w0 : SymWrite := { id := ss.memId, space := .irMem, addr := e, mw := .x, val := v }
    have hsfx' : ∃ pfx, SymWriteIr aoWrites = pfx ++ (w0 :: SymWriteIr ss.writes) := by
      obtain ⟨pfx, hp⟩ := hsfx
      exact ⟨pfx, hp.trans (congrArg (pfx ++ ·) (symWriteIr_cons_irMem w0 _ rfl))⟩
    obtain ⟨hm, hwa_addr, hwa_mw, hwa_val⟩ := symWriteIr_next_eq hmatch hir_all hsfx'
    let bw := irRev[irRev.length - 1 - (SymWriteIr ss.writes).length]
    have hnext : ρ.memAt (ss.memId + 1) =
        applyMemWrite (ρ.memAt ss.memId) .x (evalSymExpr ρ e) (evalSymExpr ρ v) := by
      rw [hmid_inv, hmem_step.1 _ hm, hmw_write_eq ρ _ .x bw.mw e bw.addr _ bw.val hwa_addr hwa_mw hwa_val]
    have hdisj_w : ∀ j : Nat, j < A64.MemWidth.x.bytes →
        L.frameSpan.contains (evalSymExpr ρ e + BitVec.ofNat 64 j) 1 = false := by
      intro j hj
      have := hmem_step.2.1 _ hm j (hwa_mw ▸ hj)
      rwa [← hwa_addr] at this
    have hcode_disj_w : ∀ j : Nat, j < A64.MemWidth.x.bytes → ∀ i : Nat, i < c.size →
        c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ e + BitVec.ofNat 64 j := by
      intro j hj i hi
      have := hwrite_code_disj bw (List.getElem_mem _) j (hwa_mw ▸ hj) i hi
      rwa [← hwa_addr] at this
    have hmapped : A64.checkMapped a (evalSymExpr ρ e) 8 = true :=
      irMem_write_mapped hOk hrel.2.2.2.2.1 hdisj_w (fun j hj => by
        have ⟨b, hb⟩ := hmem_step.2.2.1 _ hm j (hwa_mw ▸ hj)
        exact ⟨b, by rw [hmid_inv, hwa_addr]; exact hb⟩)
    exact ⟨by unfold A64.writeWord; exact ite_eq_left hmapped, hal, hrel.write_irMem hOk .x e v hnext hdisj_w hcode_disj_w⟩

theorem byte_vregs (a : A64.State) (p : BitVec 64) (b : BitVec 8) : (a.writeByte p b).vregs = a.vregs := rfl

theorem word_vregs (a : A64.State) (p : BitVec 64) (v : BitVec 32) : (a.writeU32 p v).vregs = a.vregs := by
  unfold A64.State.writeU32
  simp only [byte_vregs]

theorem writeWord_getV {a t : A64.State} {p v : BitVec 64} (h : A64.writeWord a p v = some t) (r : A64.Reg) :
    t.getV r = a.getV r := by
  unfold A64.writeWord at h
  by_cases hm : A64.checkMapped a p 8 = true
  · rw [ite_eq_left hm] at h
    rw [← Option.some.inj h]
    unfold A64.State.getV A64.writeMem A64.State.writeU64
    simp only [word_vregs]
  · rw [ite_eq_right hm] at h; cases h

theorem quad_low (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).setWidth 64 = lo := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_append]
  have := lo.isLt
  rw [← Nat.shiftLeft_add_eq_or_of_lt this, Nat.shiftLeft_eq]
  omega

theorem quad_high (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append]
  have := lo.isLt
  have := hi.isLt
  rw [← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem quadStores_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr} {ρ : SymEnv}
    {irRev : List SymWrite} {irReads : List SymRead} {aoWrites : List SymWrite} {base : A64.Reg}
    (hOk : L.Ok c) (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hmem_step : MemIrStepOk L ρ irRev irReads) (hir_all : ∀ x ∈ irRev, x.space = .irMem)
    (hwrite_code_disj : ∀ x ∈ irRev, ∀ j : Nat, j < x.mw.bytes → ∀ i : Nat, i < c.size →
      c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ x.addr + BitVec.ofNat 64 j)
    (hmatch : writeListsEq aoWrites irRev = true) : ∀ {rs : List A64.Reg} {vs : List SymExpr} {e : SymExpr}
    {ss s' : SymState} {a : A64.State},
    A64FrameRel L c spVarId fpVarId initRegs ρ ss a → Held ρ a rs vs →
    quadStores L.frameMode spVarId fpVarId base (quadAddrs e rs) vs ss = .ok s' →
    (∃ pfx, SymWriteIr aoWrites = pfx ++ SymWriteIr s'.writes) → ss.memId = (SymWriteIr ss.writes).length →
    ∃ t, A64.storeQuads a (evalSymExpr ρ e) rs = .ok t ∧ A64FrameRel L c spVarId fpVarId initRegs ρ s' t ∧
      (rs ≠ [] → base = 31#5 → a.sp.toNat % 16 = 0) := by
  intro rs
  induction rs with
  | nil =>
    intro vs e ss s' a hrel hh h _ _
    unfold quadAddrs quadStores at h
    cases h
    exact ⟨a, rfl, hrel, fun h => absurd rfl h⟩
  | cons r rs ih =>
    intro vs e ss s' a hrel hh h hsfx hmid
    match vs, hh with
    | lo :: hi :: vs, hh =>
      obtain ⟨hv, hh⟩ := hh
      unfold quadAddrs quadStores at h
      split at h
      · cases h
      · rename_i sp1 hc1
        unfold quadStores at h
        split at h
        · cases h
        · rename_i sp2 hc2
          obtain ⟨_, _, _, _, ⟨p2, hp2⟩, _⟩ := quadStores_same h
          obtain ⟨p0, hp0⟩ := hsfx
          have hs2 : ∃ pfx, SymWriteIr aoWrites = pfx ++ SymWriteIr (quadStore sp2 (symAddrOffset e 8#64) hi (quadStore sp1 e lo ss)).writes :=
            ⟨p0 ++ p2, by rw [hp0, hp2, List.append_assoc]⟩
          have one : ∀ (sp : SymSpace) (e v : SymExpr) (ss : SymState), ss.memId = (SymWriteIr ss.writes).length →
              (∃ p, SymWriteIr (quadStore sp e v ss).writes = p ++ SymWriteIr ss.writes) ∧
              (quadStore sp e v ss).memId = (SymWriteIr (quadStore sp e v ss).writes).length := by
            intro sp e v ss hm
            cases sp with
            | frame =>
              have : (SymWriteIr (quadStore .frame e v ss).writes) = SymWriteIr ss.writes := symWriteIr_cons_frame _ _ rfl
              rw [this]; exact ⟨⟨[], rfl⟩, hm⟩
            | irMem =>
              have : (SymWriteIr (quadStore .irMem e v ss).writes) = _ :: SymWriteIr ss.writes := symWriteIr_cons_irMem _ _ rfl
              rw [this]; exact ⟨⟨[_], rfl⟩, congrArg (· + 1) hm⟩
          obtain ⟨_, hm1⟩ := one sp1 e lo ss hmid
          obtain ⟨⟨q, hq⟩, hm2⟩ := one sp2 (symAddrOffset e 8#64) hi _ hm1
          obtain ⟨p3, hp3⟩ := hs2
          obtain ⟨w1, hal, r1⟩ := quadStore_sound hOk hsp_var hfp_var hrel hc1 hmem_step hir_all hwrite_code_disj hmatch
            ⟨p3 ++ q, by rw [hp3, hq, List.append_assoc]⟩ hmid
          obtain ⟨w2, _, r2⟩ := quadStore_sound hOk hsp_var hfp_var r1 hc2 hmem_step hir_all hwrite_code_disj hmatch
            ⟨p3, hp3⟩ hm1
          have hk : ∀ x ∈ rs, (A64.writeMem (A64.writeMem a .x (evalSymExpr ρ e) (evalSymExpr ρ lo)) .x
              (evalSymExpr ρ (symAddrOffset e 8#64)) (evalSymExpr ρ hi)).getV x = a.getV x := fun x _ =>
            (writeWord_getV w2 x).trans (writeWord_getV w1 x)
          obtain ⟨t, ht, hrt, _⟩ := ih r2 (Held.keep hk hh) h ⟨p0, hp0⟩ hm2
          refine ⟨t, ?_, hrt, fun _ => hal⟩
          rw [eval_symAddrOffset] at ht w2
          unfold A64.storeQuads A64.writeQuad
          rw [hv, quad_low, quad_high, w1]
          dsimp only
          rw [w2]
          rw [eval_symAddrOffset] at ht
          exact ht

theorem wb_same (s : SymState) (wb : Option (A64.Reg × SymExpr)) :
    symApplyWb s wb = { s with regs := (symApplyWb s wb).regs, sp := (symApplyWb s wb).sp } := by
  unfold symApplyWb
  split
  · unfold SymState.writeGprSp
    dsimp only
    split <;> rfl
  · rfl

theorem wb_vregs (a : A64.State) (wb : Option (A64.Reg × BitVec 64)) (r : A64.Reg) : (A64.applyWb a wb).getV r = a.getV r := by
  unfold A64.applyWb
  split
  · unfold A64.State.writeGprSp
    dsimp only
    split <;> rfl
  · rfl

theorem exec_quad {ρ : SymEnv} {ss : SymState} {a : A64.State} {q : A64.QuadInstr} {t : A64.State}
    (hsp : a.sp = evalSymExpr ρ ss.sp) (hg : ∀ i : Fin 31, a.gprs i = evalSymExpr ρ (ss.regs i))
    (hal : q.base = 31#5 → a.sp.toNat % 16 = 0)
    (h : (if q.store then A64.storeQuads a (evalSymExpr ρ (quadStart ss q)) q.regs
      else A64.loadQuads a (evalSymExpr ρ (quadStart ss q)) q.regs) = .ok t) :
    A64.execQuad a q = .next (A64.advance (A64.applyWb t ((quadWb ss q).map fun p => (p.1, evalSymExpr ρ p.2)))) := by
  have hr := eqState_readGprSp ρ ss a hsp hg q.base .x
  have h1 : evalSymExpr ρ (quadStart ss q) = if q.post then a.readGprSp q.base .x else a.readGprSp q.base .x + q.off := by
    unfold quadStart
    split
    · exact hr.symm
    · rw [eval_symAddrOffset, ← hr]
  have h2 : ((quadWb ss q).map fun p => (p.1, evalSymExpr ρ p.2)) =
      if q.post then some (q.base, a.readGprSp q.base .x + q.off) else none := by
    unfold quadWb
    split
    · rw [Option.map_some, eval_symAddrOffset, ← hr]
    · rfl
  rw [h1] at h
  rw [h2]
  unfold A64.execQuad
  dsimp only
  have hb : (q.base == A64.Reg.sp && !A64.isAligned (a.readGprSp q.base .x) 16) = false := by
    by_cases h31 : q.base = 31#5
    · have he : a.readGprSp q.base .x = a.sp := by rw [h31]; rfl
      rw [he]
      unfold A64.isAligned
      simp [hal h31]
    · rw [show (q.base == A64.Reg.sp) = false from beq_false_of_ne h31]; rfl
  rw [hb]
  simp only [Bool.false_eq_true, ite_false]
  rw [h]

theorem quadStep_parts {fm : FrameMode} {sp fp : Nat} {c : Code} {tenv : TrapEnv} {ss s' : SymState}
    (h : quadStep fm sp fp c tenv ss = some (.ok s')) :
    ∃ l s vs s1 s3, quadAt c tenv ss.pc = some l ∧ quadAt c tenv (ss.pc + 4#64) = some s ∧ l.store = false ∧
      s.store = true ∧ l.regs = s.regs ∧ l.regs.Nodup ∧ l.regs ≠ [] ∧
      quadLoads fm sp fp l.base (quadAddrs (quadStart ss l) l.regs) ss = .ok (vs, s1) ∧
      quadStores fm sp fp s.base (quadAddrs (quadStart { symApplyWb s1 (quadWb ss l) with pc := ss.pc + 4#64 } s) s.regs) vs
        { symApplyWb s1 (quadWb ss l) with pc := ss.pc + 4#64 } = .ok s3 ∧
      s' = { symApplyWb s3 (quadWb { symApplyWb s1 (quadWb ss l) with pc := ss.pc + 4#64 } s) with
        pc := ss.pc + 4#64 + 4#64, steps := s3.steps + 2 } := by
  unfold quadStep at h
  split at h
  · rename_i l s hl hs
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      simp only [Option.some.injEq] at h
      split at h
      · cases h
      · rename_i vs s1 hq
        split at h
        · cases h
        · rename_i s3 hw
          cases h
          exact ⟨l, s, vs, s1, s3, hl, hs, h1, h2, h3, h4, fun hn => (by rw [hn] at h5; cases h5), hq, hw, rfl⟩
    · cases h
  · cases h

theorem quadStep_same {fm : FrameMode} {sp fp : Nat} {c : Code} {tenv : TrapEnv} {ss s' : SymState}
    (h : quadStep fm sp fp c tenv ss = some (.ok s')) :
    s'.path = ss.path ∧ s'.steps = ss.steps + 2 ∧ (∀ r ∈ ss.reads, r ∈ s'.reads) ∧
    (∃ pfx, SymWriteIr s'.writes = pfx ++ SymWriteIr ss.writes) ∧
    s'.memId + (SymWriteIr ss.writes).length = ss.memId + (SymWriteIr s'.writes).length := by
  obtain ⟨l, s, vs, s1, s3, _, _, _, _, _, _, _, hq, hw, rfl⟩ := quadStep_parts h
  obtain ⟨h1, h2, _⟩ := quadLoads_same hq
  obtain ⟨g1, g2, _, g4, g5, g6⟩ := quadStores_same hw
  rw [wb_same s1] at g1 g2 g4 g5 g6
  rw [wb_same s3]
  dsimp only at g1 g2 g4 g5 g6 ⊢
  rw [h1] at g1 g2 g5 g6
  exact ⟨g1, congrArg (· + 2) g2, fun r hr => g4 ▸ h2 r hr, g5, g6⟩

theorem quadStep_sound {L : Layout} {c : Code} {tenv : TrapEnv} {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr}
    {ρ : SymEnv} {exitLr : BitVec 64} {ss s' : SymState} {a : A64.State} {irRev : List SymWrite} {irReads : List SymRead}
    {aoWrites : List SymWrite} {aoReads : List SymRead}
    (hOk : L.Ok c) (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (h : quadStep L.frameMode spVarId fpVarId c tenv ss = some (.ok s'))
    (hmem_step : MemIrStepOk L ρ irRev irReads) (hir_all : ∀ x ∈ irRev, x.space = .irMem)
    (hwrite_code_disj : ∀ x ∈ irRev, ∀ j : Nat, j < x.mw.bytes → ∀ i : Nat, i < c.size →
      c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ x.addr + BitVec.ofNat 64 j)
    (hread_disj : ∀ r ∈ irReads, ∀ j : Nat, j < r.mw.bytes →
      L.frameSpan.contains (evalSymExpr ρ r.addr + BitVec.ofNat 64 j) 1 = false)
    (hmatch : writeListsEq aoWrites irRev = true) (hcov : readsCovered aoReads irReads = true)
    (hsfx : ∃ pfx, SymWriteIr aoWrites = pfx ++ SymWriteIr s'.writes) (hreads_sub : ∀ r ∈ s'.reads, r ∈ aoReads)
    (hmid_inv : ss.memId = (SymWriteIr ss.writes).length) :
    ∃ a', A64StepsUntil (leafStop c tenv exitLr) 2 a a' ∧ A64FrameRel L c spVarId fpVarId initRegs ρ s' a' ∧
      s'.memId = (SymWriteIr s'.writes).length := by
  have hsame := quadStep_same h
  obtain ⟨l, s, vs, s1, s3, hl, hs, l1, l2, heq, hnd, hne, hq, hw, rfl⟩ := quadStep_parts h
  obtain ⟨hs1, _, hlen⟩ := quadLoads_same hq
  obtain ⟨_, _, hpc3, hrd3, _, _⟩ := quadStores_same hw
  rw [wb_same s1] at hrd3
  rw [wb_same s3] at hsfx hreads_sub
  dsimp only at hrd3 hpc3 hsfx hreads_sub
  have hpc : a.pc = ss.pc := hrel.1
  obtain ⟨hld, hal⟩ := quadLoads_sound hOk hsp_var hfp_var hmem_step hread_disj hcov hrel hq
    fun r hr => hreads_sub r (by rw [hrd3]; exact hr)
  have hne' : quadAddrs (quadStart ss l) l.regs ≠ [] := by
    cases hr : l.regs with
    | nil => exact absurd hr hne
    | cons r rs => unfold quadAddrs; exact List.cons_ne_nil _ _
  obtain ⟨t, ht, hh, _, tm, tp, ts, tz, tg, ty⟩ := loadQuads_ok hnd hld
  let w1 := (quadWb ss l).map fun p => (p.1, evalSymExpr ρ p.2)
  let s2 : SymState := { symApplyWb s1 (quadWb ss l) with pc := ss.pc + 4#64 }
  have x1 : A64.step a = .next (A64.advance (A64.applyWb t w1)) := by
    rw [quad_step hrel.2.2.2.2.2.1 (hpc ▸ hl)]
    refine exec_quad hrel.2.1 hrel.2.2.2.1 (hal hne') ?_
    rw [l1]; exact ht
  have r0 : A64FrameRel L c spVarId fpVarId initRegs ρ s1 t := by
    have := rel_moved (b := t) (pc := ss.pc) (n := ss.steps) (hrel.with_reads s1.reads) (tp.trans hpc) ts tz tg tm ty
    rw [hs1]; exact this
  have r1 : A64FrameRel L c spVarId fpVarId initRegs ρ s2 (A64.advance (A64.applyWb t w1)) := by
    have hb := r0.applyWb (quadWb ss l)
    have hq : (symApplyWb s1 (quadWb ss l)).pc = ss.pc := by rw [wb_same, hs1]
    exact rel_moved (b := A64.advance (A64.applyWb t w1)) (pc := ss.pc + 4#64) (n := (symApplyWb s1 (quadWb ss l)).steps) hb
      (by show (A64.applyWb t w1).pc + 4#64 = _; rw [hb.1, hq]) rfl rfl rfl rfl rfl
  have hmid1 : s2.memId = (SymWriteIr s2.writes).length := by
    show (symApplyWb s1 (quadWb ss l)).memId = (SymWriteIr (symApplyWb s1 (quadWb ss l)).writes).length
    rw [wb_same, hs1]; exact hmid_inv
  have hh' : Held ρ (A64.advance (A64.applyWb t w1)) s.regs vs :=
    heq ▸ (Held.keep (a := t) (fun r _ => wb_vregs t w1 r) hh)
  obtain ⟨u, hu, r2, hal2⟩ := quadStores_sound hOk hsp_var hfp_var hmem_step hir_all hwrite_code_disj hmatch r1 hh' hw hsfx hmid1
  have hpc1 : (A64.advance (A64.applyWb t w1)).pc = ss.pc + 4#64 := r1.1
  let w2 := (quadWb s2 s).map fun p => (p.1, evalSymExpr ρ p.2)
  have x2 : A64.step (A64.advance (A64.applyWb t w1)) = .next (A64.advance (A64.applyWb u w2)) := by
    rw [quad_step r1.2.2.2.2.2.1 (hpc1 ▸ hs)]
    refine exec_quad r1.2.1 r1.2.2.2.1 (hal2 (heq ▸ hne)) ?_
    rw [l2]; exact hu
  refine ⟨A64.advance (A64.applyWb u w2), .succ (plain_go (hpc ▸ quadAt_plain hl)) x1
    (.succ (plain_go (hpc1 ▸ quadAt_plain hs)) x2 .zero), ?_, ?_⟩
  · have hb := r2.applyWb (quadWb s2 s)
    have hq : (symApplyWb s3 (quadWb s2 s)).pc = ss.pc + 4#64 := by rw [wb_same]; exact hpc3
    exact rel_moved (b := A64.advance (A64.applyWb u w2)) (pc := ss.pc + 4#64 + 4#64) (n := s3.steps + 2) hb
      (by show (A64.applyWb u w2).pc + 4#64 = _; rw [hb.1, hq]) rfl rfl rfl rfl rfl
  · have := hsame.2.2.2.2
    omega

end A64Leaf
