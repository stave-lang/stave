import A64Leaf.CloseSound

set_option autoImplicit false

namespace A64Leaf

theorem witness_add_i64_checks :
    (checkLeaf {} mkAddI64Module addI64Code (FnHint.empty 0) TrapEnv.bytesOnly 0).isOk = true := by
  decide +kernel

theorem witness_corrupted_hint_refused :
    let badHint : FnHint := { FnHint.empty 0 with entryOff := 0x9999 }
    (checkLeaf {} mkAddI64Module addI64Code badHint TrapEnv.bytesOnly 0).isOk = false := by
  decide +kernel

theorem checkClosed_sound_frameless_entry {cfg : CheckConfig} {M : Ir.Module} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} {cuts : List CutSpec}
    {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (hOk : checkClosed cfg M c hint tenv f = .ok ())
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
  unfold checkClosed checkClosedAt at hOk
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
          unfold checkPrologue checkShallow at hpro
          cases hproFl : checkPrologueFrameless c entryCut.pc 16 c.base with
          | error e => rw [hproFl] at hpro; cases hpro
          | ok _ =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLOk, _, hCL0, _, hFM0, hAg0, hpc0, _, _⟩ := hEntry
            have hal0 : a0.pc.toNat % 4 = 0 := by
              rw [hpc0]; have := hLOk.2.1; rw [hLOk.1] at this; exact this
            rw [← hpc0] at hproFl
            obtain ⟨k, a1, hsteps, hpc1, hsp1, hgprs1, hmem1, _, hCL1, hFM1, hAg1⟩ :=
              checkPrologueFrameless_sound 16 a0 hproFl hal0 hCL0 hFM0.toFrameMapped hAg0
            exact ⟨blocks, entryCut, k, a1, rfl, rfl, hbodyOps,
              hsteps, hpc1, hsp1, hgprs1, hmem1, hCL1, hFM1, hAg1⟩

theorem checkClosed_sound_frameless_entry_any_hint {cfg : CheckConfig} {M : Ir.Module} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (hOk : checkClosed cfg M c hint tenv f = .ok ())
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
    unfold checkClosed checkClosedAt at hok'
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
            by_cases c1 : (!Mac.fits M.tab.target c) = true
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
            by_cases c5 : hd.params.length > argLimit hint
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
                    by_cases c9 : hint.probes.any strided = true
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
                  by_cases c9 : hint.probes.any strided = true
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
                    by_cases c9 : hint.probes.any strided = true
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
                  by_cases c9 : hint.probes.any strided = true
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
    checkClosed_sound_frameless_entry hOk hres_ok hEntry
  exact ⟨blocks, entryCut.pc, k, a1, hbody, hbodyOps, hsteps, hpc, hsp, hgprs, hmem, hCL, hFM, hAg⟩

theorem checkLeaf_sound_frameless_entry {cfg : CheckConfig} {M M' : Ir.Module} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} {cuts : List CutSpec}
    {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (hOk : checkLeaf cfg M c hint tenv f = .ok ())
    (hM : closeFn M f = .ok M')
    (hres : resolveCuts M' c hint tenv f = .ok (.frameless, cuts))
    (hEntry : EntryRel M f L c args m0 a0) :
    ∃ (blocks : Array Ir.Block) (entryCut : CutSpec) (k : Nat) (a1 : A64.State),
      M'.body? f = some blocks ∧
      cuts.head? = some entryCut ∧
      checkLeafBodyOps M' blocks = .ok () ∧
      A64StepsUntil (fun _ => False) k a0 a1 ∧
      a1.pc = entryCut.pc ∧
      a1.sp = a0.sp ∧
      a1.gprs = a0.gprs ∧
      a1.mem = a0.mem ∧
      CodeLoaded c a1 ∧
      FrameMapped L a1 ∧
      MemAgree m0 a1 := by
  obtain ⟨M1, hM1, hck⟩ := accepted_closed hOk
  cases hM.symm.trans hM1
  exact checkClosed_sound_frameless_entry hck hres (closed_entry (close_same hM) hEntry)

theorem checkLeaf_sound_frameless_entry_any_hint {cfg : CheckConfig} {M : Ir.Module} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (hOk : checkLeaf cfg M c hint tenv f = .ok ())
    (hfl : hint.frameless = true)
    (hEntry : EntryRel M f L c args m0 a0) :
    ∃ (M' : Ir.Module) (blocks : Array Ir.Block) (entryPc : BitVec 64) (k : Nat) (a1 : A64.State),
      closeFn M f = .ok M' ∧
      M'.body? f = some blocks ∧
      checkLeafBodyOps M' blocks = .ok () ∧
      A64StepsUntil (fun _ => False) k a0 a1 ∧
      a1.pc = entryPc ∧
      a1.sp = a0.sp ∧
      a1.gprs = a0.gprs ∧
      a1.mem = a0.mem ∧
      CodeLoaded c a1 ∧
      FrameMapped L a1 ∧
      MemAgree m0 a1 := by
  obtain ⟨M', hM, hck⟩ := accepted_closed hOk
  obtain ⟨blocks, pc, k, a1, h⟩ :=
    checkClosed_sound_frameless_entry_any_hint hck hfl (closed_entry (close_same hM) hEntry)
  exact ⟨M', blocks, pc, k, a1, hM, h⟩

end A64Leaf
