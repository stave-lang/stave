import A64Leaf.PathSound
import A64Leaf.DescendSound
import A64Leaf.CloseSound

set_option autoImplicit false

namespace A64Leaf

private theorem resolveCuts_bind_ok {α β : Type} {x : Except Refusal α} {f : α → Except Refusal β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v :=
  except_bind_ok h

private theorem checkLeafBodyOps_ok_spec {M : Ir.Module} {blocks : Array Ir.Block}
    (hOk : checkLeafBodyOps M blocks = .ok ()) :
    ∀ (bi : Nat) (b' : Ir.Block), blocks[bi]? = some b' →
      (b'.params.map Prod.fst).Nodup ∧
      (∀ p ∈ b'.params, isScalarTy M.tab.types p.2 = true) ∧
      (∀ inst ∈ b'.insts.toList,
        inst.op ≠ .slot ∧
        (inst.op ≠ .total .mulWide → match inst.ty with | some t => isScalarTy M.tab.types t = true | none => True) ∧
        (∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)) :=
  checkLeafBodyOps_block_props hOk

private theorem forIn_list_except_inv {α β ε : Type} {step : α → β → Except ε (ForInStep β)}
    {P : β → Prop} {Q : α → Prop}
    (hstep : ∀ x acc acc', Q x → P acc → step x acc = .ok (.yield acc') → P acc')
    (hdone : ∀ x acc acc', Q x → P acc → step x acc = .ok (.done acc') → P acc') :
    ∀ (xs : List α) (acc out : β), (∀ x ∈ xs, Q x) → P acc → forIn (m := Except ε) xs acc step = .ok out → P out
  | [], acc, out, _, hP, h => by
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at h; subst h; exact hP
  | x :: xs', acc, out, hQ, hP, h => by
    rw [List.forIn_cons] at h
    dsimp only [Bind.bind, Except.bind] at h
    cases hs : step x acc with
    | error e => rw [hs] at h; cases h
    | ok s =>
      rw [hs] at h
      cases s with
      | done acc' =>
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; subst h; exact hdone x acc acc' (hQ x List.mem_cons_self) hP hs
      | yield acc' =>
        exact forIn_list_except_inv hstep hdone xs' acc' out (fun y hy => hQ y (List.mem_cons_of_mem _ hy)) (hstep x acc acc' (hQ x List.mem_cons_self) hP hs) h

theorem resolveCuts_ok_spec {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} {fm : FrameMode} {cuts : List CutSpec} {blocks : Array Ir.Block}
    (hres : resolveCuts M c hint tenv f = .ok (fm, cuts))
    (hbody : M.body? f = some blocks) :
    fm = hint.frameMode ∧
    (∃ b0Cut b0, cuts.head? = some b0Cut ∧ blocks[0]? = some b0 ∧
      b0Cut.blk = 0 ∧ b0Cut.spDelta = fm.bodySpDelta ∧
      b0Cut.pc = c.base + BitVec.ofNat 64 hint.entryOff ∧
      b0Cut.bindings = (b0.params.zipIdx).map fun ((vid, ty), k) =>
        { vid := vid, ty := ty, place := argPlace fm b0.params.length k, mode := .canon }) ∧
    (∀ cs ∈ cuts, CutSpecOk M.tab.types c tenv fm cs) ∧
    (∀ cs ∈ cuts, ∀ b ∈ cs.bindings, ∀ r, b.place = .reg r → r.toNat < 29) ∧
    (∀ cs ∈ cuts, cs.blk < blocks.size) ∧
    (∀ cs ∈ cuts, cs.blk = 0 → cs.pc = c.base + BitVec.ofNat 64 hint.entryOff ∧
      ∀ b0, blocks[0]? = some b0 → cs.bindings = (b0.params.zipIdx).map fun ((vid, ty), k) =>
        { vid := vid, ty := ty, place := argPlace fm b0.params.length k, mode := .canon }) := by
  unfold resolveCuts at hres
  dsimp (config := { zeta := true, zetaHave := true }) only at hres
  cases hhd : M.head? f with
  | none => rw [hhd] at hres; cases hres
  | some hd =>
    rw [hhd, hbody] at hres; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hres
    by_cases h1 : (!Mac.fits M.tab.target c) = true
    · rw [ite_eq_left h1] at hres; cases hres
    rw [ite_eq_right h1] at hres
    by_cases h2 : hd.variadic = true
    · rw [ite_eq_left h2] at hres; cases hres
    rw [ite_eq_right h2] at hres
    by_cases h3 : hd.altstack = true
    · rw [ite_eq_left h3] at hres; cases hres
    rw [ite_eq_right h3] at hres
    by_cases h4 : (!hd.hasBody) = true
    · rw [ite_eq_left h4] at hres; cases hres
    rw [ite_eq_right h4] at hres
    by_cases h5 : hd.params.length > argLimit hint
    · rw [if_pos h5] at hres; cases hres
    rw [if_neg h5] at hres
    by_cases h6 : (!hd.params.all (isScalarTy M.tab.types)) = true
    · rw [ite_eq_left h6] at hres; cases hres
    rw [ite_eq_right h6] at hres
    cases hret_res : (match hd.ret with
      | some rt => if !isScalarTy M.tab.types rt then Except.error (Refusal.unsupportedAbi "non-scalar return") else .ok ()
      | none => .ok ()) with
    | error e =>
      cases hr : hd.ret with
      | none => simp [hr] at hret_res
      | some rt =>
        simp only [hr] at hret_res hres
        split at hret_res
        · rename_i hs; rw [ite_eq_left hs] at hres; cases hres
        · cases hret_res
    | ok _ =>
      cases hblocks0 : blocks[0]? with
      | none =>
        rw [hblocks0] at hres
        cases hr : hd.ret with
        | none => rw [hr] at hres; cases hres
        | some rt =>
          rw [hr] at hret_res hres; dsimp only at hret_res hres
          by_cases hs : (!isScalarTy M.tab.types rt) = true
          · rw [ite_eq_left hs] at hret_res; cases hret_res
          · rw [ite_eq_right hs] at hres; cases hres
      | some b0 =>
        have hres_ok :
            ∀ {α : Type} {p : Bool} {e : Refusal} {k : Except Refusal α} {v : α},
              (if p then Except.error e else k) = Except.ok v → p = false ∧ k = Except.ok v := by
          intro α p e k v hh; cases p <;> simp at hh; exact ⟨rfl, hh⟩
        have hcombine : ∀ {x : Except Refusal (FrameMode × List CutSpec)},
            (match hd.ret with
              | some rt => if !isScalarTy M.tab.types rt then Except.error (Refusal.unsupportedAbi "non-scalar return") else x
              | none => x) = Except.ok (fm, cuts) →
            x = Except.ok (fm, cuts) := by
          intro x hx
          cases hr : hd.ret with
          | none => rw [hr] at hx; exact hx
          | some rt =>
            rw [hr] at hret_res hx; dsimp only at hret_res hx
            cases hsc : (!isScalarTy M.tab.types rt) <;> rw [hsc] at hret_res hx
            · simp only [Bool.false_eq_true, ite_false] at hx; exact hx
            · cases hret_res
        have hres1 := hcombine hres; clear hcombine hres hret_res
        rw [hblocks0] at hres1; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hres1
        have hres2p := hres_ok hres1; clear hres1
        have hb0eq : b0.params.map Prod.snd = hd.params := by
          have hbf := hres2p.1
          cases h : (b0.params.map Prod.snd == hd.params)
          · simp only [bne, h, Bool.not_false] at hbf; cases hbf
          · exact eq_of_beq h
        have hres2 := hres2p.2; clear hres2p
        have hres3 := (hres_ok hres2).2; clear hres2
        have hreloc_nil : ∀ {k : Except Refusal (FrameMode × List CutSpec)},
            (if !hint.relocs.isEmpty then
              match hint.relocs with | r :: _ => Except.error (Refusal.hasReloc r.off r.kind) | [] => k
            else k) = Except.ok (fm, cuts) →
            k = Except.ok (fm, cuts) := by
          intro k hh; cases hr : hint.relocs <;> rw [hr] at hh <;>
            simp only [List.isEmpty_cons, List.isEmpty_nil, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at hh
          · exact hh
          · cases hh
        have hres4 := hreloc_nil hres3; clear hres3 hreloc_nil
        have hres5 := (hres_ok hres4).2; clear hres4
        have hres := (hres_ok hres5).2; clear hres5 hres_ok
        have h0_lt : 0 < blocks.size := (Array.getElem?_eq_some_iff.mp hblocks0).1
        have hlim := argLimit_le hint
        have h0_len8 : b0.params.length ≤ 9 + hint.frameMode.holes.length := by
          have := congrArg List.length hb0eq
          simp only [List.length_map] at this; omega
        by_cases hfl : hint.frameless = true
        · rw [ite_eq_left hfl] at hres
          have hfm_eq : FrameMode.frameless = hint.frameMode := by simp [FnHint.frameMode, hfl]
          by_cases h_al : ((c.base + BitVec.ofNat 64 hint.entryOff).toNat % 4 != 0) = true
          · rw [ite_eq_left h_al] at hres; cases hres
          rw [ite_eq_right h_al] at hres
          by_cases h_in : (!c.inBounds (c.base + BitVec.ofNat 64 hint.entryOff) 4) = true
          · rw [ite_eq_left h_in] at hres; cases hres
          rw [ite_eq_right h_in] at hres
          by_cases h_ns : (decodeTrapStub c tenv (c.base + BitVec.ofNat 64 hint.entryOff)).isSome = true
          · rw [ite_eq_left h_ns] at hres; cases hres
          rw [ite_eq_right h_ns] at hres
          have h0_al : (c.base + BitVec.ofNat 64 hint.entryOff).toNat % 4 = 0 := by
            cases h : ((c.base + BitVec.ofNat 64 hint.entryOff).toNat % 4 == 0)
            · simp only [bne, h, Bool.not_false] at h_al; exact absurd trivial (by simp at h_al)
            · exact eq_of_beq h
          have h0_in : c.inBounds (c.base + BitVec.ofNat 64 hint.entryOff) 4 = true := by
            cases h : c.inBounds (c.base + BitVec.ofNat 64 hint.entryOff) 4
            · simp only [h, Bool.not_false] at h_in; exact absurd trivial (by simp at h_in)
            · rfl
          have h0_ns : (decodeTrapStub c tenv (c.base + BitVec.ofNat 64 hint.entryOff)).isSome = false :=
            Bool.eq_false_iff.mpr h_ns
          rw [← hfm_eq] at h0_len8
          let b0Binds : List CutBinding :=
            (b0.params.zipIdx).map fun ((vid, ty), k) =>
              { vid := vid, ty := ty, place := argPlace (FrameMode.frameless) b0.params.length k, mode := .canon }
          let b0Cut : CutSpec := { blk := 0, pc := c.base + BitVec.ofNat 64 hint.entryOff, spDelta := FrameMode.frameless.bodySpDelta, bindings := b0Binds }
          have h0_spec : CutSpecOk M.tab.types c tenv .frameless b0Cut := by
            refine ⟨rfl, h0_al, h0_in, h0_ns, ?_⟩
            intro b hb; rw [List.mem_map] at hb
            obtain ⟨⟨⟨vid, ty⟩, k⟩, hmem, rfl⟩ := hb
            have hzp : b0.params[k]? = some (vid, ty) := by simpa using List.mem_zipIdx_iff_getElem?.mp hmem
            have hk := (List.getElem?_eq_some_iff.mp hzp).1
            dsimp only
            rcases argPlace_cases hk h0_len8 with ⟨off, _, h⟩ | ⟨h9, _, h⟩ <;> rw [h]
            show (BitVec.ofNat 5 k).toNat < 31
            rw [BitVec.toNat_ofNat]; omega
          have h0_r29 : ∀ b ∈ b0Cut.bindings, ∀ r, b.place = .reg r → r.toNat < 29 := by
            intro b hb r hr; rw [List.mem_map] at hb
            obtain ⟨⟨⟨vid, ty⟩, k⟩, hmem, rfl⟩ := hb
            have hzp : b0.params[k]? = some (vid, ty) := by simpa using List.mem_zipIdx_iff_getElem?.mp hmem
            have hk := (List.getElem?_eq_some_iff.mp hzp).1
            dsimp only at hr
            rcases argPlace_cases hk h0_len8 with ⟨off, _, h⟩ | ⟨h9, _, h⟩ <;> rw [h] at hr <;> cases hr
            rw [BitVec.toNat_ofNat]; omega
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hres
          simp only [Std.Legacy.Range.size, Nat.div_one, Nat.add_sub_cancel] at hres
          split at hres
          · cases hres
          · rename_i outCuts hcuts
            simp only [Except.ok.injEq, Prod.mk.injEq] at hres
            obtain ⟨rfl, rfl⟩ := hres
            have hinv : outCuts.head? = some b0Cut ∧
                (∀ cs ∈ outCuts, CutSpecOk M.tab.types c tenv .frameless cs) ∧
                (∀ cs ∈ outCuts, ∀ b ∈ cs.bindings, ∀ r, b.place = .reg r → r.toNat < 29) ∧
                (∀ cs ∈ outCuts, cs.blk < blocks.size) ∧
                (∀ cs ∈ outCuts, cs.blk = 0 → cs = b0Cut) := by
              exact forIn_list_except_inv (Q := fun bi => 1 ≤ bi)
                (P := fun acc => acc.head? = some b0Cut ∧
                  (∀ cs ∈ acc, CutSpecOk M.tab.types c tenv .frameless cs) ∧
                  (∀ cs ∈ acc, ∀ b ∈ cs.bindings, ∀ r, b.place = .reg r → r.toNat < 29) ∧
                  (∀ cs ∈ acc, cs.blk < blocks.size) ∧
                  (∀ cs ∈ acc, cs.blk = 0 → cs = b0Cut))
                (fun bi acc acc' hbi_ge1 ⟨hh, hok, hr29, hlt, hb0u⟩ hs => by
                  split at hs
                  · rename_i blk hbi
                    have hbi_lt : bi < blocks.size := (Array.getElem?_eq_some_iff.mp hbi).1
                    split at hs
                    · rename_i off hf
                      by_cases hsz : (blk.insts.size != 0) = true
                      · rw [ite_eq_left hsz] at hs; cases hs
                      rw [ite_eq_right hsz] at hs
                      cases htm : blk.term <;> rw [htm] at hs <;> try cases hs
                      exact ⟨hh, hok, hr29, hlt, hb0u⟩
                    · rename_i _ off hf
                      by_cases h_al : ((c.base + BitVec.ofNat 64 off).toNat % 4 != 0) = true
                      · rw [ite_eq_left h_al] at hs; cases hs
                      rw [ite_eq_right h_al] at hs
                      by_cases h_in : (!c.inBounds (c.base + BitVec.ofNat 64 off) 4) = true
                      · rw [ite_eq_left h_in] at hs; cases hs
                      rw [ite_eq_right h_in] at hs
                      by_cases h_ns : (decodeTrapStub c tenv (c.base + BitVec.ofNat 64 off)).isSome = true
                      · rw [ite_eq_left h_ns] at hs; cases hs
                      rw [ite_eq_right h_ns] at hs
                      by_cases h_dup : (acc.any fun cs => cs.pc == c.base + BitVec.ofNat 64 off) = true
                      · rw [ite_eq_left h_dup] at hs; cases hs
                      rw [ite_eq_right h_dup] at hs
                      have hal : (c.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
                        cases h : ((c.base + BitVec.ofNat 64 off).toNat % 4 == 0)
                        · simp only [bne, h, Bool.not_false] at h_al; exact absurd trivial (by simp at h_al)
                        · exact eq_of_beq h
                      have hin : c.inBounds (c.base + BitVec.ofNat 64 off) 4 = true := by
                        cases h : c.inBounds (c.base + BitVec.ofNat 64 off) 4
                        · simp only [h, Bool.not_false] at h_in; exact absurd trivial (by simp at h_in)
                        · rfl
                      have hns : (decodeTrapStub c tenv (c.base + BitVec.ofNat 64 off)).isSome = false := Bool.eq_false_iff.mpr h_ns
                      split at hs
                      · cases hs
                      · rename_i binds hbl
                        simp only [Except.ok.injEq, ForInStep.yield.injEq] at hs; subst hs
                        have hb_ok := forIn_list_except_inv (Q := fun _ => True)
                          (P := fun (bs : List CutBinding) => ∀ b ∈ bs, match b.place with | .reg r => r.toNat < 29 | .slotSp _ _ => False | .const _ => True | .addr _ total => FrameMode.frameless.totalSize = total)
                          (fun p ba ba' _ hP hps => by
                            cases hlh : hint.locs.find? (fun lh => lh.val == p.1 && decide (lh.lo ≤ off) && decide (off < lh.hi)) with
                            | none => simp only [hlh] at hps; cases hps
                            | some lh =>
                              simp only [hlh] at hps
                              cases hpl : lh.place with
                              | regX idx =>
                                by_cases hi29 : idx < 29
                                · simp only [hpl, hi29, ite_true, Except.ok.injEq, ForInStep.yield.injEq] at hps; subst hps
                                  intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
                                  rcases hx with h1 | rfl; exact hP x h1; change (BitVec.ofNat 5 idx).toNat < 29; rw [BitVec.toNat_ofNat]; omega
                                · simp only [hpl, hi29, ite_false] at hps; cases hps
                              | slotSp _ _ => simp only [hpl] at hps; cases hps
                              | const _ =>
                                simp only [hpl, Except.ok.injEq, ForInStep.yield.injEq] at hps; subst hps
                                intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
                                rcases hx with h1 | rfl; exact hP x h1; trivial
                              | slotAddr _ => simp only [hpl, beq_self_eq_true, ite_true] at hps; cases hps
                              | _ => simp only [hpl] at hps; cases hps)
                          (fun p ba ba' _ _ hps => by
                            split at hps
                            · split at hps <;> first | cases hps | (split at hps <;> cases hps)
                            · cases hps)
                          blk.params [] binds (fun _ _ => trivial) (fun _ h => nomatch h) hbl
                        refine ⟨by cases acc with | nil => cases hh | cons _ _ => exact hh,
                          fun x hx => by simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h1 | rfl; exact hok x h1; refine ⟨rfl, hal, hin, hns, fun b hb => by have h := hb_ok b hb; cases hp : b.place with | reg r => rw [hp] at h; exact Nat.lt_trans h (by decide) | slotSp _ _ => rw [hp] at h; exact h | const _ => trivial | addr _ _ => rw [hp] at h; exact h⟩,
                          fun x hx => by simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h1 | rfl; exact hr29 x h1; intro b hb r hr; have h := hb_ok b hb; rw [hr] at h; exact h,
                          fun x hx => by simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h1 | rfl; exact hlt x h1; exact hbi_lt,
                          fun x hx h0 => by simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h1 | rfl; exact hb0u x h1 h0; exact False.elim (by exact absurd h0 (by change bi ≠ 0; omega))⟩
                    · simp only [Except.ok.injEq, ForInStep.yield.injEq] at hs; subst hs
                      exact ⟨hh, hok, hr29, hlt, hb0u⟩
                  · cases hs
                )
                (fun bi acc acc' _ _ hs => by
                  split at hs
                  · rename_i blk _
                    split at hs
                    · by_cases hsz : (blk.insts.size != 0) = true
                      · rw [ite_eq_left hsz] at hs; cases hs
                      rw [ite_eq_right hsz] at hs; cases htm : blk.term <;> rw [htm] at hs <;> cases hs
                    · repeat (first | cases hs | (split at hs; · cases hs))
                    · cases hs
                  · cases hs)
                _ [b0Cut] outCuts
                (fun x hx => by rw [List.mem_range'] at hx; obtain ⟨i, _, rfl⟩ := hx; omega)
                ⟨rfl,
                  fun cs hc => by simp only [List.mem_singleton] at hc; subst hc; exact h0_spec,
                  fun cs hc => by simp only [List.mem_singleton] at hc; subst hc; exact h0_r29,
                  fun cs hc => by simp only [List.mem_singleton] at hc; subst hc; exact h0_lt,
                  fun cs hc _ => by simp only [List.mem_singleton] at hc; exact hc⟩
                hcuts
            obtain ⟨hh, hok, hr29, hlt, hb0u⟩ := hinv
            exact ⟨hfm_eq, ⟨b0Cut, b0, hh, rfl, rfl, rfl, rfl, rfl⟩, hok, hr29, hlt,
              fun cs hc h0 => by have he := hb0u cs hc h0; subst he; exact ⟨rfl, fun b0' hb0' => by cases hb0'; rfl⟩⟩
        · rw [ite_eq_right hfl] at hres
          by_cases h_l16 : (hint.frame.locals % 16 != 0) = true
          · rw [ite_eq_left h_l16] at hres; cases hres
          rw [ite_eq_right h_l16] at hres
          by_cases h_l4k : hint.frame.locals > 2 ^ 30
          · rw [ite_eq_left h_l4k] at hres; cases hres
          rw [ite_eq_right h_l4k] at hres
          have hfm_eq : FrameMode.leafFrame hint.frame.locals hint.frame.holes = hint.frameMode := by simp [FnHint.frameMode, hfl]
          by_cases h_al : ((c.base + BitVec.ofNat 64 hint.entryOff).toNat % 4 != 0) = true
          · rw [ite_eq_left h_al] at hres; cases hres
          rw [ite_eq_right h_al] at hres
          by_cases h_in : (!c.inBounds (c.base + BitVec.ofNat 64 hint.entryOff) 4) = true
          · rw [ite_eq_left h_in] at hres; cases hres
          rw [ite_eq_right h_in] at hres
          by_cases h_ns : (decodeTrapStub c tenv (c.base + BitVec.ofNat 64 hint.entryOff)).isSome = true
          · rw [ite_eq_left h_ns] at hres; cases hres
          rw [ite_eq_right h_ns] at hres
          have h0_al : (c.base + BitVec.ofNat 64 hint.entryOff).toNat % 4 = 0 := by
            cases h : ((c.base + BitVec.ofNat 64 hint.entryOff).toNat % 4 == 0)
            · simp only [bne, h, Bool.not_false] at h_al; exact absurd trivial (by simp at h_al)
            · exact eq_of_beq h
          have h0_in : c.inBounds (c.base + BitVec.ofNat 64 hint.entryOff) 4 = true := by
            cases h : c.inBounds (c.base + BitVec.ofNat 64 hint.entryOff) 4
            · simp only [h, Bool.not_false] at h_in; exact absurd trivial (by simp at h_in)
            · rfl
          have h0_ns : (decodeTrapStub c tenv (c.base + BitVec.ofNat 64 hint.entryOff)).isSome = false :=
            Bool.eq_false_iff.mpr h_ns
          rw [← hfm_eq] at h0_len8
          let b0Binds : List CutBinding :=
            (b0.params.zipIdx).map fun ((vid, ty), k) =>
              { vid := vid, ty := ty, place := argPlace (FrameMode.leafFrame hint.frame.locals hint.frame.holes) b0.params.length k, mode := .canon }
          let b0Cut : CutSpec := { blk := 0, pc := c.base + BitVec.ofNat 64 hint.entryOff, spDelta := (FrameMode.leafFrame hint.frame.locals hint.frame.holes).bodySpDelta, bindings := b0Binds }
          have h0_spec : CutSpecOk M.tab.types c tenv (.leafFrame hint.frame.locals hint.frame.holes) b0Cut := by
            refine ⟨rfl, h0_al, h0_in, h0_ns, ?_⟩
            intro b hb; rw [List.mem_map] at hb
            obtain ⟨⟨⟨vid, ty⟩, k⟩, hmem, rfl⟩ := hb
            have hzp : b0.params[k]? = some (vid, ty) := by simpa using List.mem_zipIdx_iff_getElem?.mp hmem
            have hk := (List.getElem?_eq_some_iff.mp hzp).1
            dsimp only
            rcases argPlace_cases hk h0_len8 with ⟨off, _, h⟩ | ⟨h9, _, h⟩ <;> rw [h]
            show (BitVec.ofNat 5 k).toNat < 31
            rw [BitVec.toNat_ofNat]; omega
          have h0_r29 : ∀ b ∈ b0Cut.bindings, ∀ r, b.place = .reg r → r.toNat < 29 := by
            intro b hb r hr; rw [List.mem_map] at hb
            obtain ⟨⟨⟨vid, ty⟩, k⟩, hmem, rfl⟩ := hb
            have hzp : b0.params[k]? = some (vid, ty) := by simpa using List.mem_zipIdx_iff_getElem?.mp hmem
            have hk := (List.getElem?_eq_some_iff.mp hzp).1
            dsimp only at hr
            rcases argPlace_cases hk h0_len8 with ⟨off, _, h⟩ | ⟨h9, _, h⟩ <;> rw [h] at hr <;> cases hr
            rw [BitVec.toNat_ofNat]; omega
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hres
          simp only [Std.Legacy.Range.size, Nat.div_one, Nat.add_sub_cancel] at hres
          split at hres
          · cases hres
          · rename_i outCuts hcuts
            simp only [Except.ok.injEq, Prod.mk.injEq] at hres
            obtain ⟨rfl, rfl⟩ := hres
            have hinv : outCuts.head? = some b0Cut ∧
                (∀ cs ∈ outCuts, CutSpecOk M.tab.types c tenv (.leafFrame hint.frame.locals hint.frame.holes) cs) ∧
                (∀ cs ∈ outCuts, ∀ b ∈ cs.bindings, ∀ r, b.place = .reg r → r.toNat < 29) ∧
                (∀ cs ∈ outCuts, cs.blk < blocks.size) ∧
                (∀ cs ∈ outCuts, cs.blk = 0 → cs = b0Cut) := by
              exact forIn_list_except_inv (Q := fun bi => 1 ≤ bi)
                (P := fun acc => acc.head? = some b0Cut ∧
                  (∀ cs ∈ acc, CutSpecOk M.tab.types c tenv (.leafFrame hint.frame.locals hint.frame.holes) cs) ∧
                  (∀ cs ∈ acc, ∀ b ∈ cs.bindings, ∀ r, b.place = .reg r → r.toNat < 29) ∧
                  (∀ cs ∈ acc, cs.blk < blocks.size) ∧
                  (∀ cs ∈ acc, cs.blk = 0 → cs = b0Cut))
                (fun bi acc acc' hbi_ge1 ⟨hh, hok, hr29, hlt, hb0u⟩ hs => by
                  split at hs
                  · rename_i blk hbi
                    have hbi_lt : bi < blocks.size := (Array.getElem?_eq_some_iff.mp hbi).1
                    split at hs
                    · rename_i off hf
                      by_cases hsz : (blk.insts.size != 0) = true
                      · rw [ite_eq_left hsz] at hs; cases hs
                      rw [ite_eq_right hsz] at hs
                      cases htm : blk.term <;> rw [htm] at hs <;> try cases hs
                      exact ⟨hh, hok, hr29, hlt, hb0u⟩
                    · rename_i _ off hf
                      by_cases h_al : ((c.base + BitVec.ofNat 64 off).toNat % 4 != 0) = true
                      · rw [ite_eq_left h_al] at hs; cases hs
                      rw [ite_eq_right h_al] at hs
                      by_cases h_in : (!c.inBounds (c.base + BitVec.ofNat 64 off) 4) = true
                      · rw [ite_eq_left h_in] at hs; cases hs
                      rw [ite_eq_right h_in] at hs
                      by_cases h_ns : (decodeTrapStub c tenv (c.base + BitVec.ofNat 64 off)).isSome = true
                      · rw [ite_eq_left h_ns] at hs; cases hs
                      rw [ite_eq_right h_ns] at hs
                      by_cases h_dup : (acc.any fun cs => cs.pc == c.base + BitVec.ofNat 64 off) = true
                      · rw [ite_eq_left h_dup] at hs; cases hs
                      rw [ite_eq_right h_dup] at hs
                      have hal : (c.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
                        cases h : ((c.base + BitVec.ofNat 64 off).toNat % 4 == 0)
                        · simp only [bne, h, Bool.not_false] at h_al; exact absurd trivial (by simp at h_al)
                        · exact eq_of_beq h
                      have hin : c.inBounds (c.base + BitVec.ofNat 64 off) 4 = true := by
                        cases h : c.inBounds (c.base + BitVec.ofNat 64 off) 4
                        · simp only [h, Bool.not_false] at h_in; exact absurd trivial (by simp at h_in)
                        · rfl
                      have hns : (decodeTrapStub c tenv (c.base + BitVec.ofNat 64 off)).isSome = false := Bool.eq_false_iff.mpr h_ns
                      split at hs
                      · cases hs
                      · rename_i binds hbl
                        simp only [Except.ok.injEq, ForInStep.yield.injEq] at hs; subst hs
                        have hb_ok := forIn_list_except_inv (Q := fun _ => True)
                          (P := fun (bs : List CutBinding) => ∀ b ∈ bs, match b.place with | .reg r => r.toNat < 29 | .slotSp soff ssz => (ssz = 1 ∨ ssz = 2 ∨ ssz = 4 ∨ ssz = 8) ∧ soff + ssz ≤ hint.frame.locals ∧ Holes.apart hint.frame.holes 0 soff ssz = true ∧ (isNarrowSigned M.tab.types b.ty = true → ssz < 8 → b.mode = .lowBits) | .const _ => True | .addr _ total => (FrameMode.leafFrame hint.frame.locals hint.frame.holes).totalSize = total)
                          (fun p ba ba' _ hP hps => by
                            cases hlh : hint.locs.find? (fun lh => lh.val == p.1 && decide (lh.lo ≤ off) && decide (off < lh.hi)) with
                            | none => simp only [hlh] at hps; cases hps
                            | some lh =>
                              simp only [hlh] at hps
                              cases hpl : lh.place with
                              | regX idx =>
                                by_cases hi29 : idx < 29
                                · simp only [hpl, hi29, ite_true, Except.ok.injEq, ForInStep.yield.injEq] at hps; subst hps
                                  intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
                                  rcases hx with h1 | rfl; exact hP x h1; change (BitVec.ofNat 5 idx).toNat < 29; rw [BitVec.toNat_ofNat]; omega
                                · simp only [hpl, hi29, ite_false] at hps; cases hps
                              | slotSp soff ssz =>
                                by_cases hsz : (ssz != 1 && ssz != 2 && ssz != 4 && ssz != 8) = true
                                · simp only [hpl, hsz, ite_true] at hps; cases hps
                                · by_cases hof : soff + ssz > hint.frame.locals
                                  · simp only [hpl, hsz, Bool.false_eq_true, ite_false, hof, ite_true] at hps; cases hps
                                  · by_cases hap : (!Holes.apart hint.frame.holes 0 soff ssz) = true
                                    · simp only [hpl, hsz, Bool.false_eq_true, ite_false, hof, hap, ite_true] at hps; cases hps
                                    simp only [hpl, hsz, Bool.false_eq_true, ite_false, hof, hap, Except.ok.injEq, ForInStep.yield.injEq] at hps; subst hps
                                    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
                                    rcases hx with h1 | rfl; exact hP x h1
                                    refine ⟨?_, by omega, by simpa using hap, fun hns' hlt8 => by simp [hns', hlt8]⟩
                                    have hno : ¬(ssz != 1 && ssz != 2 && ssz != 4 && ssz != 8) = true := hsz
                                    cases h1 : (ssz == 1) <;> cases h2 : (ssz == 2) <;> cases h4 : (ssz == 4) <;> cases h8 : (ssz == 8)
                                    · simp [bne, h1, h2, h4, h8] at hno
                                    all_goals first | exact .inr (.inr (.inr (eq_of_beq h8))) | exact .inr (.inr (.inl (eq_of_beq h4))) | exact .inr (.inl (eq_of_beq h2)) | exact .inl (eq_of_beq h1)
                              | const _ =>
                                simp only [hpl, Except.ok.injEq, ForInStep.yield.injEq] at hps; subst hps
                                intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
                                rcases hx with h1 | rfl; exact hP x h1; trivial
                              | slotAddr off =>
                                have hne : (FrameMode.leafFrame hint.frame.locals hint.frame.holes == FrameMode.frameless) = false := by simp
                                simp only [hpl, hne, Bool.false_eq_true, ite_false, Except.ok.injEq, ForInStep.yield.injEq] at hps; subst hps
                                intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
                                rcases hx with h1 | rfl; exact hP x h1; rfl
                              | _ => simp only [hpl] at hps; cases hps)
                          (fun p ba ba' _ _ hps => by
                            split at hps
                            · repeat' (first | cases hps | split at hps)
                            · cases hps)
                          blk.params [] binds (fun _ _ => trivial) (fun _ h => nomatch h) hbl
                        refine ⟨by cases acc with | nil => cases hh | cons _ _ => exact hh,
                          fun x hx => by simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h1 | rfl; exact hok x h1; refine ⟨rfl, hal, hin, hns, fun b hb => by have h := hb_ok b hb; cases hp : b.place with | reg r => rw [hp] at h; exact Nat.lt_trans h (by decide) | slotSp _ _ => rw [hp] at h; exact h | const _ => trivial | addr _ _ => rw [hp] at h; exact h⟩,
                          fun x hx => by simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h1 | rfl; exact hr29 x h1; intro b hb r hr; have h := hb_ok b hb; rw [hr] at h; exact h,
                          fun x hx => by simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h1 | rfl; exact hlt x h1; exact hbi_lt,
                          fun x hx h0 => by simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h1 | rfl; exact hb0u x h1 h0; exact False.elim (by exact absurd h0 (by change bi ≠ 0; omega))⟩
                    · simp only [Except.ok.injEq, ForInStep.yield.injEq] at hs; subst hs
                      exact ⟨hh, hok, hr29, hlt, hb0u⟩
                  · cases hs
                )
                (fun bi acc acc' _ _ hs => by
                  split at hs
                  · rename_i blk _
                    split at hs
                    · by_cases hsz : (blk.insts.size != 0) = true
                      · rw [ite_eq_left hsz] at hs; cases hs
                      rw [ite_eq_right hsz] at hs; cases htm : blk.term <;> rw [htm] at hs <;> cases hs
                    · repeat (first | cases hs | (split at hs; · cases hs))
                    · cases hs
                  · cases hs)
                _ [b0Cut] outCuts
                (fun x hx => by rw [List.mem_range'] at hx; obtain ⟨i, _, rfl⟩ := hx; omega)
                ⟨rfl,
                  fun cs hc => by simp only [List.mem_singleton] at hc; subst hc; exact h0_spec,
                  fun cs hc => by simp only [List.mem_singleton] at hc; subst hc; exact h0_r29,
                  fun cs hc => by simp only [List.mem_singleton] at hc; subst hc; exact h0_lt,
                  fun cs hc _ => by simp only [List.mem_singleton] at hc; exact hc⟩
                hcuts
            obtain ⟨hh, hok, hr29, hlt, hb0u⟩ := hinv
            exact ⟨hfm_eq, ⟨b0Cut, b0, hh, rfl, rfl, rfl, rfl, rfl⟩, hok, hr29, hlt,
              fun cs hc h0 => by have he := hb0u cs hc h0; subst he; exact ⟨rfl, fun b0' hb0' => by cases hb0'; rfl⟩⟩

theorem addr_start {L : Layout} {a : A64.State} (h : (L.entrySp.toNat : Int) + L.frameMode.bodySpDelta = (a.sp.toNat : Int))
    {off total : Nat} (ht : L.frameMode.totalSize = total) :
    L.entrySp + (BitVec.ofNat 64 off - BitVec.ofNat 64 total) = a.sp + BitVec.ofNat 64 off := by
  unfold FrameMode.bodySpDelta at h
  rw [ht] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := L.entrySp.isLt
  omega

theorem arg_place {T : Ir.Types} {L : Layout} {c : Code} {a0 a : A64.State} {n k : Nat} {vid : Ir.Vid} {ty : Ir.Ty} {v : Ir.Val}
    (hOk : L.Ok c) (hk : k < n) (hn : n ≤ 9 + L.frameMode.holes.length)
    (hg : ∀ i : Nat, i < 9 → readReg a (BitVec.ofNat 5 i) = readReg a0 (BitVec.ofNat 5 i))
    (hsp : (L.entrySp.toNat : Int) + L.frameMode.bodySpDelta = (a.sp.toNat : Int))
    (hv : ValRep T ty v (L.argWord a0 n k)) :
    CutPlaceOk T L a ⟨vid, ty, argPlace L.frameMode n k, .canon⟩ ∧
      ∃ w, readPlace a (argPlace L.frameMode n k) = some w ∧ ValRepAt .canon T ty v w := by
  unfold CutPlaceOk
  dsimp only
  rcases argPlace_cases hk hn with ⟨off, h1, h2⟩ | ⟨h9, h1, h2⟩
  · unfold Layout.argWord at hv
    rw [h1] at hv
    rw [h2]
    refine ⟨rfl, _, rfl, ?_⟩
    have hb : a.sp = L.frameSpan.base := by
      cases hf : L.frameMode with
      | frameless => rw [argHole_plain (by rw [hf]; rfl)] at h1; cases h1
      | leafFrame l hls =>
        have hp := layoutOk_leaf_props hOk hf
        rw [hf] at hsp
        unfold FrameMode.bodySpDelta FrameMode.totalSize at hsp
        dsimp only at hsp
        apply BitVec.eq_of_toNat_eq
        omega
    rw [hb]
    exact hv
  · unfold Layout.argWord at hv
    rw [h1] at hv
    rw [h2]
    have h31 : (BitVec.ofNat 5 k).toNat < 31 := by rw [BitVec.toNat_ofNat]; omega
    refine ⟨h31, readReg a (BitVec.ofNat 5 k), ?_, ?_⟩
    · unfold readPlace
      dsimp only
      rw [ite_eq_left h31]
    · rw [hg k h9]
      exact hv

private theorem inBounds_one_of_four_w {c : Code} {pc : BitVec 64} (h : c.inBounds pc 4 = true) : c.inBounds pc 1 = true := by
  unfold Code.inBounds at h ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨h.1.1, by omega⟩, by omega⟩

theorem checkPrologue_leafFrame_sound {c : Code} {tenv : TrapEnv} {L : Layout}
    {locals : Nat} {hls : Holes} {entryCut : CutSpec} {afterFramePc : BitVec 64}
    {m0 : Ir.Mem} {a0 : A64.State}
    (hfm : L.frameMode = .leafFrame locals hls)
    (hLOk : L.Ok c)
    (hm0Ok : m0.Ok) (hdisj : DisjointMem L m0)
    (hpc : a0.pc = c.base) (hsp : a0.sp = L.entrySp)
    (hL : CodeLoaded c a0) (hFM : FrameMapped L a0) (hAg : MemAgree m0 a0)
    (hpro : checkPrologue c (.leafFrame locals hls) entryCut = .ok afterFramePc) :
    ∃ (kFrame : Nat) (aPre : A64.State),
      A64StepsUntil (leafStop c tenv (readReg a0 A64.Reg.lr)) kFrame a0 aPre ∧
      aPre.pc = afterFramePc ∧
      aPre.sp = L.entrySp - BitVec.ofNat 64 (16 + locals) ∧
      readReg aPre A64.Reg.fp = L.savedFpAddr ∧
      aPre.readU64 L.savedFpAddr = some (readReg a0 A64.Reg.fp) ∧
      aPre.readU64 L.savedLrAddr = some (readReg a0 A64.Reg.lr) ∧
      CodeLoaded c aPre ∧
      FrameMapped L aPre ∧
      MemAgree m0 aPre ∧
      (∀ i : Fin 31, i.val ≠ 29 → aPre.gprs i = a0.gprs i) := by
  unfold checkPrologue at hpro
  by_cases hdeep : 4096 < (FrameMode.leafFrame locals hls).locals
  · rw [ite_eq_left hdeep] at hpro
    cases hls with
    | cons _ _ => cases hpro
    | nil =>
    change checkDeep c locals entryCut = _ at hpro
    unfold checkDeep at hpro
    split at hpro
    · cases hpro
    · rename_i pc hf
      split at hpro
      · cases hpro
      · cases hpro
        exact Descend.frame_run hfm hLOk hm0Ok hdisj hpc hsp hL hFM hAg hf
  rw [ite_eq_right hdeep] at hpro
  unfold checkShallow at hpro
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hpro
  by_cases h8 : c.inBounds c.base 8 = true
  · simp only [h8, Bool.not_true, Bool.false_eq_true, ite_false] at hpro
    have hin0 : c.inBounds c.base 4 = true := by
      unfold Code.inBounds at h8 ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq] at h8 ⊢; exact ⟨⟨h8.1.1, by omega⟩, by omega⟩
    have hin1 : c.inBounds (c.base + 4#64) 4 = true := by
      unfold Code.inBounds at h8 ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq] at h8 ⊢
      have hfit := hLOk.2.2.1; rw [hLOk.1] at hfit; unfold Span.fits64 at hfit; simp at hfit
      rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    cases hd0 : c.decodeAt c.base with
    | none => rw [hd0] at hpro; cases hpro
    | some p0 =>
      obtain ⟨w0, i0⟩ := p0; rw [hd0] at hpro
      cases i0 with
      | stp wd0 rt0 rt20 addr0 =>
        cases wd0 <;> cases addr0 <;> try (simp at hpro; done)
        rename_i rn0 imm70
        by_cases hm0 : (rt0 = 29#5 ∧ rt20 = 30#5 ∧ rn0 = 31#5 ∧ imm70.signExtend 64 = -2#64)
        · obtain ⟨rfl, rfl, rfl, himm⟩ := hm0
          have himm7 : imm70 = -2#7 := by
            have := congrArg BitVec.toInt himm
            apply BitVec.eq_of_toInt_eq
            rw [BitVec.toInt_signExtend_of_le (by decide)] at this
            simpa using this
          subst himm7
          simp only [show (BitVec.signExtend 64 (-2#7) != -2#64) = false from by decide,
            Bool.false_eq_true, ite_false] at hpro
          cases hd1 : c.decodeAt (c.base + 4#64) with
          | none => rw [hd1] at hpro; cases hpro
          | some p1 =>
            obtain ⟨w1, i1⟩ := p1; rw [hd1] at hpro
            cases i1 with
            | addSubImm op1 wd1 rd1 rn1 imm121 sh1 =>
              cases op1 <;> cases wd1 <;> cases sh1 <;> try (simp at hpro; done)
              by_cases hm1 : (rd1 = 29#5 ∧ rn1 = 31#5 ∧ imm121 = 0#12)
              · obtain ⟨rfl, rfl, rfl⟩ := hm1
                simp only [true_and, bne_self_eq_false, Bool.false_eq_true, ite_false] at hpro
                obtain ⟨a1, hst2, hCL1, hFM1, hpc1, hsp1, hfp1, hsfp1, hslr1, hmag1, hgprs1⟩ :=
                  checkPrologue_leafFrame_stp_mov hfm hLOk hpc hsp hL hFM w0 w1 hd0 hd1 hin0 hin1
                have hsavedFp : L.savedFpAddr = L.entrySp - 16#64 := by
                  have hm := hLOk.2.2.2.2.2.2.2.2.2.2; rw [hfm] at hm
                  unfold Layout.savedFpAddr; rw [hfm]
                  simp only [FrameMode.locals] at hm ⊢
                  apply BitVec.eq_of_toNat_eq
                  have hsp_lt : L.entrySp.toNat < 2 ^ 64 := L.entrySp.isLt
                  have hlo_b : 16 + locals ≤ L.entrySp.toNat := hm.2.2.2.2.1
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
                  simp only [show (16#64 : BitVec 64).toNat = 16 from rfl]
                  have : (16 : Nat) ≤ L.entrySp.toNat := by omega
                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                have hnot_stop0 : ¬ leafStop c tenv (readReg a0 A64.Reg.lr) a0 := by
                  intro hst
                  rcases hst with ⟨h, hnot_exit⟩ | h
                  · rw [hpc] at h
                    have h1 := inBounds_one_of_four_w hin0
                    rw [h, hnot_exit] at h1; cases h1
                  · rw [hpc] at h
                    have hns := decodeTrapStub_none_of_instr (tenv := tenv) hd0
                      (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
                      (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ _ h => nomatch h)
                    rw [hns] at h; cases h
                have hno2 : ∀ {k s}, k < 2 → A64StepsUntil (fun _ => False) k a0 s → ¬ leafStop c tenv (readReg a0 A64.Reg.lr) s := by
                  intro k s hk hs
                  cases hs with
                  | zero => exact hnot_stop0
                  | succ _ hstep htail =>
                    cases htail with
                    | zero =>
                      have hcb : c.base.toNat % 4 = 0 := by have := hLOk.2.1; rw [hLOk.1] at this; exact this
                      have hst0 := code_step_eq_execInstr hL (by rw [hpc]; exact hcb) (by rw [hpc]; exact hin0) (by rw [hpc]; exact hd0)
                      rw [hst0] at hstep
                      have hs_pc : s.pc = c.base + 4#64 := by
                        unfold A64.execInstr at hstep
                        dsimp only at hstep
                        cases hepa : A64.evalPairAddr a0 .x (A64.PairAddrMode.preIdx 31#5 (-2#7)) with
                        | error _ => rw [hepa] at hstep; cases hstep
                        | ok pr =>
                          rw [hepa] at hstep; dsimp only at hstep
                          split at hstep; · cases hstep
                          cases hcm1 : A64.checkMapped a0 pr.1 A64.MemWidth.x.bytes <;>
                            cases hcm2 : A64.checkMapped a0 (pr.1 + 8#64) A64.MemWidth.x.bytes <;>
                            rw [hcm1, hcm2] at hstep <;> cases hstep
                          cases hwb : pr.2 with
                          | none => simp [hwb, A64.advance, A64.State.setPc, A64.writeMem, A64.State.writeU64, A64.State.writeU32, A64.State.writeByte, A64.applyWb, hpc]
                          | some p => by_cases hlt : p.1.toNat < 31 <;> simp [hwb, hlt, A64.advance, A64.State.setPc, A64.writeMem, A64.State.writeU64, A64.State.writeU32, A64.State.writeByte, A64.applyWb, A64.State.writeGprSp, hpc]
                      intro hstop
                      rcases hstop with ⟨h, hnot_exit⟩ | h
                      · rw [hs_pc] at h
                        have h1 := inBounds_one_of_four_w hin1
                        rw [h, hnot_exit] at h1; cases h1
                      · rw [hs_pc] at h
                        have hns := decodeTrapStub_none_of_instr (tenv := tenv) hd1
                          (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
                          (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ _ h => nomatch h)
                        rw [hns] at h; cases h
                    | succ _ _ _ => omega
                have hst2_stop := A64StepsUntil.trans_stop hst2 hno2 .zero
                by_cases hloc : 0 < locals
                · simp only [hloc, ite_true] at hpro
                  by_cases hin2 : c.inBounds (c.base + 8#64) 4 = true
                  · simp only [hin2, Bool.not_true, Bool.false_eq_true, ite_false] at hpro
                    cases hd2 : c.decodeAt (c.base + 8#64) with
                    | none => rw [hd2] at hpro; cases hpro
                    | some p2 =>
                      obtain ⟨w2, i2⟩ := p2; rw [hd2] at hpro
                      cases i2 with
                      | addSubImm op2 wd2 rd2 rn2 imm122 sh2 =>
                        cases op2 <;> cases wd2 <;> try (simp at hpro; done)
                        by_cases hm2 : (rd2 = 31#5 ∧ rn2 = 31#5 ∧ (if sh2 then imm122.toNat * 4096 else imm122.toNat) = locals)
                        · obtain ⟨rfl, rfl, hamt⟩ := hm2
                          simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hamt] at hpro
                          rw [show c.base + 8#64 + 4#64 = c.base + 12#64 from by rw [BitVec.add_assoc]; rfl] at hpro
                          cases hps : checkPrologueSpills c entryCut.pc 16 (c.base + 12#64) with
                          | error e => rw [hps] at hpro; cases hpro
                          | ok _ =>
                            rw [hps] at hpro; simp only [Except.ok.injEq] at hpro
                            have hcb : c.base.toNat % 4 = 0 := by have := hLOk.2.1; rw [hLOk.1] at this; exact this
                            have hal1 : a1.pc.toNat % 4 = 0 := by
                              have hfit := hLOk.2.2.1; rw [hLOk.1] at hfit; unfold Span.fits64 at hfit; simp at hfit
                              rw [hpc1, BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl]
                              have : c.base.toNat + 8 < 2 ^ 64 := by
                                unfold Code.inBounds at hin2; simp at hin2; omega
                              rw [Nat.mod_eq_of_lt this]; omega
                            have hsub_val : (if sh2 then imm122.setWidth 64 <<< 12 else imm122.setWidth 64) = BitVec.ofNat 64 locals := by
                              cases sh2 with
                              | false =>
                                simp only [Bool.false_eq_true, ite_false] at hamt ⊢; subst hamt
                                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                              | true =>
                                simp only [ite_true] at hamt ⊢; subst hamt
                                apply BitVec.eq_of_toNat_eq
                                rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                                have hi := imm122.isLt
                                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
                                omega
                            have hstep2 : A64.step a1 = .next (A64.advance (a1.writeGprSp 31#5 .x (a1.sp - BitVec.ofNat 64 locals))) := by
                              rw [code_step_eq_execInstr hCL1 hal1 (by rw [hpc1]; exact hin2) (by rw [hpc1]; exact hd2)]
                              simp only [A64.execInstr, A64.AddSubOp.setsFlags, Bool.false_eq_true, ite_false, A64.evalAddSub, A64.State.readGprSp]
                              simp only [show ¬((31#5 : BitVec 5).toNat < 31) by decide, dite_false, hsub_val]
                              congr 3
                              simp only [A64.addWithCarry]
                              apply BitVec.eq_of_toNat_eq
                              simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub,
                                BitVec.toNat_ofNat]
                              have ha1_lt := a1.sp.isLt
                              have hloc_mod : locals % 2 ^ 64 = locals := by
                                have hm := hLOk.2.2.2.2.2.2.2.2.2.2; rw [hfm] at hm
                                have := hm.2.2.2.2; omega
                              rw [hloc_mod]
                              simp only [A64.State.maskWidth, ite_true]
                              congr 1; omega
                            let a2 := A64.advance (a1.writeGprSp 31#5 .x (a1.sp - BitVec.ofNat 64 locals))
                            have hmem2 : a2.mem = a1.mem := rfl
                            have hnot_stop1 : ¬ leafStop c tenv (readReg a0 A64.Reg.lr) a1 := by
                              intro hstop
                              rcases hstop with ⟨h, hnot_exit⟩ | h
                              · rw [hpc1] at h
                                have h1 := inBounds_one_of_four_w hin2
                                rw [h, hnot_exit] at h1; cases h1
                              · rw [hpc1] at h
                                have hns := decodeTrapStub_none_of_instr (tenv := tenv) hd2
                                  (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
                                  (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ _ h => nomatch h)
                                rw [hns] at h; cases h
                            have hst3 := A64StepsUntil.trans hst2_stop (.succ hnot_stop1 hstep2 .zero)
                            refine ⟨3, a2, hst3, ?_, ?_, by rw [hsavedFp]; exact hfp1, ?_, ?_,
                              fun i hi => by rw [hmem2]; exact hCL1 i hi,
                              ⟨fun addr ha => by rw [hmem2]; exact hFM1 addr ha, hFM1.block⟩,
                              fun r hr i hi => by rw [hmem2]; exact hmag1 m0 hm0Ok hdisj hAg r hr i hi,
                              hgprs1⟩
                            · simp only [a2, A64.advance, A64.State.setPc, A64.State.writeGprSp,
                                show ¬((31#5 : BitVec 5).toNat < 31) by decide, dite_false, ite_false, hpc1]
                              rw [← hpro, BitVec.add_assoc]; rfl
                            · simp only [a2, A64.advance, A64.State.setPc, A64.State.writeGprSp,
                                show ¬((31#5 : BitVec 5).toNat < 31) by decide, dite_false, ite_false, hsp1]
                              apply BitVec.eq_of_toNat_eq
                              have hm := hLOk.2.2.2.2.2.2.2.2.2.2; rw [hfm] at hm
                              simp only [FrameMode.locals] at hm
                              have hlo_b : 16 + locals ≤ L.entrySp.toNat := hm.2.2.2.2.1
                              have hsp_lt := L.entrySp.isLt
                              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
                                show (16#64 : BitVec 64).toNat = 16 from rfl]
                              have h16_lt : 16 ≤ L.entrySp.toNat := by omega
                              have hsub1 : (L.entrySp - 16#64).toNat = L.entrySp.toNat - 16 := by
                                rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
                              simp only [A64.State.maskWidth, ite_true]
                              rw [BitVec.toNat_sub, hsub1, BitVec.toNat_ofNat]
                              have hlm : locals % 2 ^ 64 = locals := Nat.mod_eq_of_lt (by omega)
                              have h16lm : (16 + locals) % 2 ^ 64 = 16 + locals := Nat.mod_eq_of_lt (by omega)
                              rw [hlm, h16lm]; omega
                            · unfold A64.State.readU64 A64.State.readU32 at hsfp1 ⊢; rw [hmem2]; exact hsfp1
                            · unfold A64.State.readU64 A64.State.readU32 at hslr1 ⊢; rw [hmem2]; exact hslr1
                        · by_cases hr1 : rd2 = 31#5 <;> by_cases hr2 : rn2 = 31#5
                          · obtain ⟨rfl, rfl⟩ := And.intro hr1 hr2
                            have hne : ((if sh2 then imm122.toNat * 4096 else imm122.toNat) != locals) = true := by
                              have : (if sh2 then imm122.toNat * 4096 else imm122.toNat) ≠ locals := fun he => hm2 ⟨rfl, rfl, he⟩
                              simp [bne, this]
                            simp [hne] at hpro
                          · exfalso
                            have hne : ((if sh2 then imm122.toNat * 4096 else imm122.toNat) != locals) = true ∨
                                ((if sh2 then imm122.toNat * 4096 else imm122.toNat) != locals) = false := by
                              cases _ : ((if sh2 then imm122.toNat * 4096 else imm122.toNat) != locals) <;> simp
                            simp only [bne, hr1, hr2] at hpro
                            split at hpro
                            · cases hps : checkPrologueSpills c entryCut.pc 16 (c.base + 8#64 + 4#64) <;> rw [hps] at hpro <;> simp_all
                            · cases hpro
                          · exfalso
                            simp only [bne, hr1, hr2] at hpro
                            split at hpro
                            · cases hps : checkPrologueSpills c entryCut.pc 16 (c.base + 8#64 + 4#64) <;> rw [hps] at hpro <;> simp_all
                            · cases hpro
                          · exfalso
                            simp only [bne, hr1, hr2] at hpro
                            split at hpro
                            · cases hps : checkPrologueSpills c entryCut.pc 16 (c.base + 8#64 + 4#64) <;> rw [hps] at hpro <;> simp_all
                            · cases hpro
                      | _ => simp at hpro
                  · simp [hin2] at hpro
                · have hloc0 : locals = 0 := by omega
                  subst hloc0
                  simp only [Nat.lt_irrefl, ite_false] at hpro
                  cases hps : checkPrologueSpills c entryCut.pc 16 (c.base + 8#64) with
                  | error e => rw [hps] at hpro; cases hpro
                  | ok _ =>
                    rw [hps] at hpro; simp only [Except.ok.injEq] at hpro
                    refine ⟨2, a1, hst2_stop, by rw [hpc1, hpro], by simpa using hsp1, by rw [hfp1, hsavedFp], hsfp1, hslr1,
                      hCL1, hFM1, hmag1 m0 hm0Ok hdisj hAg, hgprs1⟩
              · exfalso; simp_all
            | _ => simp at hpro
        · exfalso
          revert hpro
          split
          · simp_all
          · intro hp; cases hp
      | _ => simp at hpro
  · simp [h8] at hpro

private def blockInitRegs (fm : FrameMode) : Fin 31 → SymExpr :=
  match fm with
  | .leafFrame _ _ => fun i =>
      if i.val == 29 then .var fpVarId
      else if i.val == 30 then .var lrCurVarId
      else baseReg i
  | .frameless => baseReg

private def blockInitSp (fm : FrameMode) : SymExpr :=
  match fm with
  | .frameless => .var spVarId
  | .leafFrame locals hls => symAddrOffset (.var spVarId) (BitVec.ofInt 64 (-(16 + locals : Nat)))

private theorem checkBlock_init_extract_nd {cfg : CheckConfig} {M : Ir.Module} {f : Ir.FnId} {c : Code}
    {tenv : TrapEnv} {fm : FrameMode} {cuts : List CutSpec} {blocks : Array Ir.Block}
    {afterFramePc : BitVec 64} {b0HasSetup : Bool} {tbl : Known} {cs : CutSpec}
    (hOk : checkBlock cfg M f c tenv fm cuts blocks afterFramePc b0HasSetup tbl cs = .ok ()) :
    ∃ (b : Ir.Block) (ss0 : SymState) (irOuts : List IrSymOutcome) (a64Outs : List A64Outcome),
      blocks[cs.blk]? = some b ∧
      (savedOk fm spVarId fpVarId cs = true ∧ homeKept M cs = true) ∧
      let accF := cs.bindings.foldl (cutInitStep M.tab.types)
        { irEnv := [], nonNegVars := [], canonInts := [], nextVar := 40000 }
      let ssInit : SymState := {
        regs := blockInitRegs fm
        sp := blockInitSp fm
        pc := cs.pc
        flags := { n := .cmp .ne .x (.var 30000) (.const 0#64)
                   z := .cmp .ne .x (.var 30001) (.const 0#64)
                   c := .cmp .ne .x (.var 30002) (.const 0#64)
                   v := .cmp .ne .x (.var 30003) (.const 0#64) }
        memId := 0, writes := startWrites fm spVarId fpVarId cs, reads := [], path := .tt, steps := 0
      }
      ((∀ locals hls, cs.blk = 0 → fm = .leafFrame locals hls →
          if afterFramePc == cs.pc then ss0 = ssInit
          else ∃ sPost,
            runPrologueSpills c fm spVarId fpVarId baseReg cs.pc 16 { ssInit with pc := afterFramePc } = .ok sPost ∧
            ss0 = { sPost with steps := 0, reads := [] }) ∧
       ((cs.blk ≠ 0 ∨ fm = .frameless) → ss0 = ssInit)) ∧
      runIrPaths M f cuts blocks accF.nonNegVars cs.blk b.insts.toList accF.irEnv = .ok irOuts ∧
      runA64Paths cfg c tenv fm spVarId fpVarId (entryReg cs.saved) cuts cs.blk cfg.maxBlockSteps
        { ss0 with path := Facts.startPath accF.irEnv (factsAt tbl cs.blk), regs := withHeld (heldAt tbl cs.blk) ss0.regs } true = .ok a64Outs ∧
      ∀ ao ∈ a64Outs, ∀ io ∈ irOuts,
        checkPair M fm (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io = .ok () := by
  cases fm <;> exact checkBlock_init_extract hOk

theorem savedOk_entry {fm : FrameMode} {spVarId fpVarId : Nat} {cs : CutSpec}
    (h : savedOk fm spVarId fpVarId cs = true) (h0 : cs.blk = 0) : cs.saved = [] := by
  unfold savedOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, h0, bne_self_eq_false, Bool.false_eq_true, false_and, or_false] at h
  exact List.isEmpty_iff.mp h

theorem savedOk_slot {fm : FrameMode} {spVarId fpVarId : Nat} {cs : CutSpec}
    (h : savedOk fm spVarId fpVarId cs = true) {p : Fin 31 × Nat} (hp : p ∈ cs.saved) :
    19 ≤ p.1.val ∧ p.1.val < 29 ∧ slotOf cs.saved p.1.val = some p.2 ∧
      classifyAddr fm spVarId fpVarId (slotAddr fpVarId p.2) 8 = some .frame := by
  unfold savedOk at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [List.isEmpty_iff.mp h] at hp; cases hp
  · rw [Bool.and_eq_true] at h
    have := List.all_eq_true.mp h.2 p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem savedOk_frameless {spVarId fpVarId : Nat} {cs : CutSpec}
    (h : savedOk .frameless spVarId fpVarId cs = true) : cs.saved = [] := by
  cases hs : cs.saved with
  | nil => rfl
  | cons p ps =>
    have := (savedOk_slot h (p := p) (by rw [hs]; exact List.mem_cons_self)).2.2.2
    cases this

theorem savedWrites_ir (fpVarId : Nat) (saved : List (Fin 31 × Nat)) : SymWriteIr (savedWrites fpVarId saved) = [] := by
  unfold SymWriteIr savedWrites
  rw [List.filter_eq_nil_iff]
  intro w hw
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
  exact fun h => nomatch h

theorem savedWrites_memLe0 {fpVarId : Nat} {saved : List (Fin 31 × Nat)} :
    ∀ w ∈ savedWrites fpVarId saved, w.space = .frame ∧ exprMemLe 0 w.addr ∧ exprMemLe 0 w.val := by
  intro w hw
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
  exact ⟨rfl, symAddrOffset_memLe _ (exprMemLe_var _), exprMemLe_var _⟩

theorem slotWrites_mem {fm : FrameMode} {spVarId fpVarId : Nat} {w : SymWrite} : ∀ {bs : List CutBinding} {k : Nat},
    w ∈ slotWrites fm spVarId fpVarId k bs → ∃ (i : Nat) (b : CutBinding) (locals : Nat) (hls : Holes) (off sz : Nat),
      bs[i]? = some b ∧ fm = .leafFrame locals hls ∧ b.place = .slotSp off sz ∧ mwOfSize sz = some w.mw ∧ w.space = .frame ∧
      w.addr = symAddrOffset (symAddrOffset (.var spVarId) (BitVec.ofInt 64 (-(16 + locals : Nat)))) (BitVec.ofNat 64 off) ∧
      w.val = .var (k + i) ∧ classifyAddr fm spVarId fpVarId w.addr w.mw.bytes = some .frame
  | [], _, h => nomatch h
  | b :: bs, k, h => by
    unfold slotWrites at h
    rcases List.mem_append.mp h with h | h
    · split at h
      · rename_i locals hls off sz hp hq
        split at h
        · rename_i mw hm
          dsimp only at h
          split at h
          · rename_i hc
            cases List.mem_singleton.mp h
            exact ⟨0, b, locals, hls, off, sz, rfl, rfl, by assumption, hm, rfl, rfl, rfl, eq_of_beq hc⟩
          · cases h
        · cases h
      · cases h
    · obtain ⟨i, x, locals, hls, off, sz, h1, h2, h3, h4, h5, h6, h7, h8⟩ := slotWrites_mem h
      exact ⟨i + 1, x, locals, hls, off, sz, h1, h2, h3, h4, h5, h6, by rw [h7, Nat.add_assoc, Nat.add_comm 1 i], h8⟩

theorem slotWrites_regs {fm : FrameMode} {spVarId fpVarId : Nat} : ∀ {bs : List CutBinding} {k : Nat},
    (∀ b ∈ bs, ∀ off sz, b.place ≠ .slotSp off sz) → slotWrites fm spVarId fpVarId k bs = []
  | [], _, _ => rfl
  | b :: bs, k, h => by
    unfold slotWrites
    rw [slotWrites_regs fun x hx => h x (List.mem_cons_of_mem _ hx)]
    split
    · exact absurd (by assumption) (h b List.mem_cons_self _ _)
    · rfl

theorem startWrites_ir {fm : FrameMode} {spVarId fpVarId : Nat} {cs : CutSpec} : SymWriteIr (startWrites fm spVarId fpVarId cs) = [] := by
  unfold SymWriteIr
  rw [List.filter_eq_nil_iff]
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
    exact fun h => nomatch h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := slotWrites_mem hw
    rw [h]
    exact fun h => nomatch h

theorem startWrites_memLe0 {fm : FrameMode} {spVarId fpVarId : Nat} {cs : CutSpec} :
    ∀ w ∈ startWrites fm spVarId fpVarId cs, w.space = .frame ∧ exprMemLe 0 w.addr ∧ exprMemLe 0 w.val := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact savedWrites_memLe0 w hw
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, h, h1, h2, _⟩ := slotWrites_mem hw
    rw [h1, h2]
    exact ⟨h, symAddrOffset_memLe _ (symAddrOffset_memLe _ (exprMemLe_var _)), exprMemLe_var _⟩

theorem readSlot_mem {a : A64.State} {x : BitVec 64} {sz : Nat} {mw : A64.MemWidth} (h : mwOfSize sz = some mw) :
    readSlot a x sz = A64.readMem a mw x := by
  unfold mwOfSize at h
  split at h <;> cases h <;> rfl

theorem calleeSavedIdx_of : ∀ i : Fin 31, 19 ≤ i.val → i.val < 29 →
    i ∈ calleeSavedIdx ∧ BitVec.ofNat 5 i.val ∈ calleeSavedRegs ∧ (i.val == 29) = false := by
  decide

theorem entryId_lt (saved : List (Fin 31 × Nat)) {i : Nat} (h : i < 31) : entryId saved i < 40000 := by
  unfold entryId
  split <;> omega

theorem entryReg_nil : entryReg [] = baseReg := rfl

theorem resolveCuts_fits {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} {r : FrameMode × List CutSpec}
    (h : resolveCuts M c hint tenv f = .ok r) : Mac.fits M.tab.target c = true := by
  unfold resolveCuts at h
  dsimp (config := { zeta := true, zetaHave := true }) only at h
  cases hhd : M.head? f with
  | none => rw [hhd] at h; cases h
  | some hd =>
  cases hbody : M.body? f with
  | none => rw [hhd, hbody] at h; cases h
  | some bs =>
  rw [hhd, hbody] at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hf : Mac.fits M.tab.target c with
  | true => rfl
  | false =>
    rw [hf, ite_eq_left (show (!false) = true from rfl)] at h
    cases h

theorem Homed.var {M : Ir.Module} {L : Layout} {a : A64.State} (h : Homed M.tab.target L a) : homeOf M = L.homeVar := by
  unfold homeOf Layout.homeVar
  rw [h.seat]
  unfold seatOf
  cases inX28 M.tab.target <;> rfl

theorem Homed.at28 {t : String} {L : Layout} {a : A64.State} (h : Homed t L a) {x : BitVec 64} (hx : L.x28 = some x) :
    inX28 t = true ∧ a.gprs ⟨28, by decide⟩ = x := by
  have h1 := h.seat
  rw [hx] at h1
  unfold seatOf at h1
  cases h2 : inX28 t with
  | false => rw [h2] at h1; cases h1
  | true =>
    rw [h2] at h1
    exact ⟨rfl, (Option.some.inj h1).symm⟩

theorem homeKept_slot {M : Ir.Module} {cs : CutSpec} (h : homeKept M cs = true) (hx : inX28 M.tab.target = true) :
    slotOf cs.saved 28 = none := by
  unfold homeKept at h
  rw [hx] at h
  exact Option.isNone_iff_eq_none.mp h

private theorem runPrologueSpills_no_stop {L : Layout} {c : Code} {tenv : TrapEnv}
    {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr} {entryPc exitLr : BitVec 64}
    {fuel : Nat} {ρ : SymEnv} {ss sPost : SymState} {a : A64.State}
    (hOk : L.Ok c) (hmute : Mac.Mute L c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hthr : Homes L ρ.vars)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (hmem0 : ss.memId = 0)
    (hw_empty : SymWriteIr ss.writes = [])
    (hr_empty : ss.reads = [])
    (hrun : runPrologueSpills c L.frameMode spVarId fpVarId initRegs entryPc fuel ss = .ok sPost) :
    ∃ (k : Nat) (aPost : A64.State),
      A64StepsUntil (leafStop c tenv exitLr) k a aPost ∧
      A64FrameRel L c spVarId fpVarId initRegs ρ sPost aPost ∧
      sPost.pc = entryPc ∧
      sPost.memId = 0 ∧
      SymWriteIr sPost.writes = [] ∧
      sPost.reads = [] ∧
      sPost.sp = ss.sp ∧
      sPost.regs ⟨29, by decide⟩ = ss.regs ⟨29, by decide⟩ ∧
      sPost.regs ⟨30, by decide⟩ = ss.regs ⟨30, by decide⟩ := by
  induction fuel generalizing ss a with
  | zero =>
    unfold runPrologueSpills at hrun
    by_cases hne : (ss.pc != entryPc) = true
    · simp [hne] at hrun
    · simp [hne] at hrun; subst hrun
      have heq : ss.pc = entryPc := by cases h : (ss.pc == entryPc) <;> simp_all [bne]
      exact ⟨0, a, .zero, hrel, heq, hmem0, hw_empty, hr_empty, rfl, rfl, rfl⟩
  | succ n ih =>
    unfold runPrologueSpills at hrun
    by_cases heq : (ss.pc == entryPc) = true
    · rw [ite_eq_left heq] at hrun; simp only [Except.ok.injEq] at hrun; subst hrun
      exact ⟨0, a, .zero, hrel, eq_of_beq heq, hmem0, hw_empty, hr_empty, rfl, rfl, rfl⟩
    rw [ite_eq_right heq] at hrun
    by_cases hin : c.inBounds ss.pc 4 = true
    · simp only [hin, Bool.not_true, Bool.false_eq_true, ite_false] at hrun
      cases hdec : c.decodeAt ss.pc with
      | none => rw [hdec] at hrun; cases hrun
      | some p =>
        obtain ⟨w, instr⟩ := p; rw [hdec] at hrun; dsimp only at hrun
        by_cases hal_i : isAllowedPrologueSetup instr = true
        · simp only [hal_i, Bool.not_true, Bool.false_eq_true, ite_false] at hrun
          cases hst : symStepA64 L.frameMode spVarId fpVarId initRegs ss w instr with
          | error e => rw [hst] at hrun; cases hrun
          | ok step =>
            rw [hst] at hrun
            cases step with
            | next s' =>
              dsimp only at hrun
              by_cases hkeep : (s'.memId == ss.memId && s'.sp == ss.sp &&
                  s'.regs ⟨29, by decide⟩ == ss.regs ⟨29, by decide⟩ &&
                  s'.regs ⟨30, by decide⟩ == ss.regs ⟨30, by decide⟩) = true
              · rw [ite_eq_left hkeep] at hrun
                have hnot_stop : ¬ leafStop c tenv exitLr a := by
                  intro hstop
                  rcases hstop with ⟨h, hnot_exit⟩ | h
                  · rw [hrel.1] at h
                    have h1 : c.inBounds ss.pc 1 = true := by
                      unfold Code.inBounds at hin ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin ⊢
                      exact ⟨⟨hin.1.1, by omega⟩, by omega⟩
                    rw [h, hnot_exit] at h1; cases h1
                  · rw [hrel.1] at h
                    have hns := prologue_setup_not_trapStub (tenv := tenv) hdec hal_i
                    rw [hns] at h; cases h
                obtain ⟨hmid_eq, hsp_eq, hfp_eq, hlr_eq⟩ :
                    s'.memId = ss.memId ∧ s'.sp = ss.sp ∧
                    s'.regs ⟨29, by decide⟩ = ss.regs ⟨29, by decide⟩ ∧
                    s'.regs ⟨30, by decide⟩ = ss.regs ⟨30, by decide⟩ := by
                  simp only [Bool.and_eq_true, beq_iff_eq] at hkeep
                  exact ⟨hkeep.1.1.1, hkeep.1.1.2, hkeep.1.2, hkeep.2⟩
                have hdec_w : A64.decode w = some instr := by
                  unfold Code.decodeAt at hdec
                  cases hu : c.readU32 ss.pc with
                  | none => simp [hu] at hdec
                  | some w' =>
                    simp only [hu] at hdec
                    cases hd' : A64.decode w' with
                    | none => simp [hd'] at hdec
                    | some i' =>
                      simp only [Bind.bind, Option.bind, Pure.pure, hd', Option.some.injEq, Prod.mk.injEq] at hdec
                      obtain ⟨rfl, rfl⟩ := hdec; exact hd'
                have hwr_e : s'.reads = [] ∧ SymWriteIr s'.writes = [] := by
                  have hmid_len := symStepA64_writes_monotone hst (.inl rfl)
                  unfold symStepA64 at hst
                  by_cases hleaf : isLeafA64Instr instr = true
                  · simp only [hleaf, Bool.not_true, Bool.false_eq_true, ite_false] at hst
                    cases instr with
                    | hint op =>
                      cases op with
                      | nop =>
                        simp only [Except.ok.injEq, SymA64Step.next.injEq] at hst
                        subst hst; exact ⟨hr_empty, hw_empty⟩
                      | _ => simp [isAllowedPrologueSetup] at hal_i
                    | str mw rt addr =>
                      dsimp only at hst
                      cases ha : symEvalAddr ss mw addr with
                      | error _ => rw [ha] at hst; cases hst
                      | ok pe =>
                        rw [ha] at hst; dsimp only at hst
                        by_cases hal_wb : wbHasAlias rt pe.2 = true
                        · simp [hal_wb] at hst
                        · simp only [hal_wb, Bool.false_eq_true, ite_false] at hst
                          cases hfc : symFrameAddrCheck L.frameMode spVarId fpVarId ss.pc ss _ pe.1 mw.bytes with
                          | error _ => rw [hfc] at hst; cases hst
                          | ok spc =>
                            rw [hfc] at hst; dsimp only at hst
                            cases spc with
                            | irMem =>
                              simp only [Except.ok.injEq, SymA64Step.next.injEq] at hst
                              have hwb_m : (symApplyWb ss pe.2).memId = ss.memId := by
                                cases hwb : pe.2 with
                                | none => rfl
                                | some p => simp only [symApplyWb, SymState.writeGprSp]; split <;> rfl
                              have : s'.memId = ss.memId + 1 := by subst hst; exact congrArg (· + 1) hwb_m
                              omega
                            | frame =>
                              simp only [Except.ok.injEq, SymA64Step.next.injEq] at hst
                              have hwb_rw : (symApplyWb ss pe.2).reads = ss.reads ∧
                                  SymWriteIr (symApplyWb ss pe.2).writes = SymWriteIr ss.writes := by
                                cases pe.2 with
                                | none => exact ⟨rfl, rfl⟩
                                | some p => simp only [symApplyWb, SymState.writeGprSp]; split <;> exact ⟨rfl, rfl⟩
                              subst hst
                              exact ⟨hwb_rw.1.trans hr_empty, by simpa [SymState.advance, SymWriteIr] using hwb_rw.2.trans hw_empty⟩
                    | stp wd rt1 rt2 addr =>
                      cases addr with
                      | off base imm7 =>
                        dsimp only [symEvalPairAddr, wbHasAlias, symApplyWb] at hst
                        simp only [Bool.or_self, Bool.false_eq_true, ite_false] at hst
                        split at hst
                        · rename_i sp1 sp2 h1 h2
                          split at hst
                          · cases hst
                          · rename_i hne
                            simp only [Except.ok.injEq, SymA64Step.next.injEq] at hst
                            subst hst
                            cases sp1 with
                            | irMem =>
                              simp only [SymState.advance] at hmid_eq
                              omega
                            | frame =>
                              cases sp2 with
                              | irMem => exact absurd rfl hne
                              | frame => exact ⟨hr_empty, by simpa [SymState.advance, SymWriteIr] using hw_empty⟩
                        · cases hst
                        · cases hst
                      | _ => simp [isAllowedPrologueSetup] at hal_i
                    | logicReg op wd rd rn rm sh amt =>
                      cases op with
                      | orr =>
                        cases sh with
                        | lsl =>
                          simp only [isAllowedPrologueSetup, Bool.and_eq_true, bne_iff_ne] at hal_i
                          simp only [A64.LogicOp.setsFlags, Bool.false_eq_true, ite_false,
                            Except.ok.injEq, SymA64Step.next.injEq] at hst
                          have h1 : s'.reads = ss.reads := by subst hst; by_cases hlt : rd.toNat < 31 <;> simp only [SymState.advance, SymState.writeGpr, hlt, ite_true, ite_false] <;> rfl
                          have h2 : s'.writes = ss.writes := by subst hst; by_cases hlt : rd.toNat < 31 <;> simp only [SymState.advance, SymState.writeGpr, hlt, ite_true, ite_false] <;> rfl
                          exact ⟨h1.trans hr_empty, by rw [h2]; exact hw_empty⟩
                        | _ => simp [isAllowedPrologueSetup] at hal_i
                      | _ => simp [isAllowedPrologueSetup] at hal_i
                    | addSubImm op wd rd rn imm sh =>
                      cases op with
                      | add =>
                        cases sh with
                        | false =>
                          simp only [isAllowedPrologueSetup, Bool.and_eq_true, bne_iff_ne] at hal_i
                          simp only [A64.AddSubOp.setsFlags, Bool.false_eq_true, ite_false,
                            Except.ok.injEq, SymA64Step.next.injEq] at hst
                          have h1 : s'.reads = ss.reads := by subst hst; by_cases hlt : rd.toNat < 31 <;> simp only [SymState.advance, SymState.writeGpr, SymState.writeGprSp, hlt, ite_true, ite_false] <;> rfl
                          have h2 : s'.writes = ss.writes := by subst hst; by_cases hlt : rd.toNat < 31 <;> simp only [SymState.advance, SymState.writeGpr, SymState.writeGprSp, hlt, ite_true, ite_false] <;> rfl
                          exact ⟨h1.trans hr_empty, by rw [h2]; exact hw_empty⟩
                        | true => simp [isAllowedPrologueSetup] at hal_i
                      | _ => simp [isAllowedPrologueSetup] at hal_i
                    | bitfield op wd rd rn immr imms =>
                      dsimp only at hst
                      cases op <;> cases wd <;> (
                        split at hst; · cases hst
                        split at hst; · cases hst
                        simp only [Except.ok.injEq, SymA64Step.next.injEq] at hst
                        have h1 : s'.reads = ss.reads := by subst hst; by_cases hlt : rd.toNat < 31 <;> simp only [SymState.advance, SymState.writeGpr, hlt, ite_true, ite_false] <;> rfl
                        have h2 : s'.writes = ss.writes := by subst hst; by_cases hlt : rd.toNat < 31 <;> simp only [SymState.advance, SymState.writeGpr, hlt, ite_true, ite_false] <;> rfl
                        exact ⟨h1.trans hr_empty, by rw [h2]; exact hw_empty⟩)
                    | _ => simp [isAllowedPrologueSetup] at hal_i
                  · simp [hleaf] at hst
                have hr1_e : s'.reads = [] := hwr_e.1
                have hw1_e : SymWriteIr s'.writes = [] := hwr_e.2
                have hst1 := symStepA64_next_sound (aoWrites := []) (aoReads := []) (irRev := []) (irReads := [])
                  hdec_w hOk hsp_var hfp_var hrel hst
                  ⟨fun k hk => by simp at hk, fun k hk => by simp at hk, fun k hk => by simp at hk, fun r hr => by simp at hr, hthr⟩
                  (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hr => nomatch hr)
                  rfl rfl ⟨[], by simpa [SymWriteIr] using hw1_e⟩
                  (fun r hr => by rw [hr1_e] at hr; cases hr)
                  (by rw [hmem0, hw_empty]; rfl) (hmute.at hdec)
                obtain ⟨a1, hstep1, hrel1, _⟩ := hst1
                have hst1_a : A64.step a = .next a1 := by
                  have hpc_al : a.pc.toNat % 4 = 0 := by
                    rw [hrel.1]; unfold Code.decodeAt Code.readU32 at hdec
                    by_cases hm : (ss.pc.toNat % 4 != 0) = true
                    · simp [hm] at hdec
                    · cases h : (ss.pc.toNat % 4 == 0) <;> simp_all [bne]
                  rw [code_step_eq_execInstr hrel.2.2.2.2.2.1 hpc_al (by rw [hrel.1]; exact hin) (by rw [hrel.1]; exact hdec)]
                  exact hstep1
                obtain ⟨k, aPost, hstk, hrelP, hpcP, hmidP, hwP, hrP, hspP, hfpP, hlrP⟩ :=
                  ih hrel1 (by rw [hmid_eq]; exact hmem0) hw1_e hr1_e hrun
                exact ⟨k + 1, aPost, .succ hnot_stop hst1_a hstk, hrelP, hpcP, hmidP, hwP, hrP,
                  hspP.trans hsp_eq, hfpP.trans hfp_eq, hlrP.trans hlr_eq⟩
              · rw [ite_eq_right hkeep] at hrun; cases hrun
            | _ => cases hrun
        · simp [hal_i] at hrun
    · simp [hin] at hrun

theorem A64StepsToTerm.prepend {c : Code} {tenv : TrapEnv} {exitLr : BitVec 64} {k1 k2 : Nat}
    {a a1 : A64.State} {aTerm : A64Term}
    (h1 : A64StepsUntil (leafStop c tenv exitLr) k1 a a1)
    (h2 : A64StepsToTerm c tenv exitLr k2 a1 aTerm) :
    A64StepsToTerm c tenv exitLr (k1 + k2) a aTerm := by
  cases aTerm with
  | ret a' =>
    exact ⟨A64StepsUntil.trans h1 h2.1, h2.2⟩
  | brk imm a' =>
    obtain ⟨k', aStub, hk, hs, hdec, hst⟩ := h2
    exact ⟨k1 + k', aStub, by omega, A64StepsUntil.trans h1 hs, hdec, hst⟩
  | udf imm a' =>
    obtain ⟨k', aStub, hk, hs, hdec, hst⟩ := h2
    exact ⟨k1 + k', aStub, by omega, A64StepsUntil.trans h1 hs, hdec, hst⟩
  | callTrap hpc kBv sBv a' =>
    obtain ⟨k', kStub, aStub, hk, hpos, hs, hdec, hst, hpce, h0, h1b⟩ := h2
    exact ⟨k1 + k', kStub, aStub, by omega, hpos, A64StepsUntil.trans h1 hs, hdec, hst, hpce, h0, h1b⟩

theorem BlockStepRes.prepend {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code}
    {tenv : TrapEnv} {cuts : List CutSpec} {b0HasSetup : Bool} {known : Known} {a0 a a1 : A64.State} {n : RunLen}
    {endOut : Ir.End → Prop} {k1 k2 : Nat}
    (h1 : A64StepsUntil (leafStop c tenv (readReg a0 A64.Reg.lr)) k1 a a1)
    (h2 : BlockStepRes W M f L c tenv cuts b0HasSetup known a0 n endOut k2 a1) :
    BlockStepRes W M f L c tenv cuts b0HasSetup known a0 n endOut (k1 + k2) a := by
  cases h2 with
  | jump cs' irEnv' m' a' n' hmem hno hlt hst hcut hruns hknown =>
    exact .jump cs' irEnv' m' a' n' hmem hno hlt (A64StepsUntil.trans h1 hst) hcut hruns hknown
  | ret v m' a' hend hst hexit =>
    exact .ret v m' a' hend ⟨A64StepsUntil.trans h1 hst.1, hst.2⟩ hexit
  | trap kind site m' aTerm hend hst htrap =>
    exact .trap kind site m' aTerm hend (hst.prepend h1) htrap

theorem cuts_blocks
    {cfg : CheckConfig} {M : Ir.Module} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} {fm : FrameMode} {cuts : List CutSpec} {blocks : Array Ir.Block}
    {b0Cut : CutSpec} {afterFramePc : BitVec 64} {tbl : Known} {b0HasSetup : Bool} {pick : CutSpec → Prop}
    {L : Layout} {W : Ir.World} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (hres : resolveCuts M c hint tenv f = .ok (fm, cuts)) (hbody : M.body? f = some blocks)
    (hbodyOps : checkLeafBodyOps M blocks = .ok ()) (hhead : cuts.head? = some b0Cut)
    (hpro : checkPrologue c fm b0Cut = .ok afterFramePc)
    (hsetup : b0HasSetup = false → (fm != .frameless && hasNonNopSetup c b0Cut.pc 16 afterFramePc) = false)
    (hcuts_check : ∀ cs ∈ cuts, pick cs → checkBlock cfg M f c tenv fm cuts blocks afterFramePc b0HasSetup tbl cs = .ok ())
    (hpick0 : b0HasSetup = false → pick b0Cut)
    (hfm : L.frameMode = hint.frameMode)
    (hEntry : EntryAt M f L c args m0 a0) :
      (pick b0Cut → (fm = .frameless → b0HasSetup = false) → ∀ (endOut : Ir.End → Prop) (n : RunLen), (∀ w, ¬ endOut (.wrong w)) →
        IrEndsInitN W M n (initLeafIrState M f args m0) endOut →
        ∃ k, 0 < k ∧ BlockStepRes W M f L c tenv cuts b0HasSetup tbl a0 n endOut k a0) ∧
      ∀ (endOut : Ir.End → Prop), (∀ w, ¬ endOut (.wrong w)) →
        ∀ (n : RunLen) (cs : CutSpec) (irEnv : Ir.Env) (m : Ir.Mem) (a : A64.State),
          cs ∈ cuts → pick cs → (cs.blk = 0 → b0HasSetup = false) →
          CutRel M.tab.types L c f cs a0 ⟨[⟨f, cs.blk, 0, irEnv, [], .none⟩], m⟩ a →
          IrEndsInitN W M n ⟨[⟨f, cs.blk, 0, irEnv, [], .none⟩], m⟩ endOut →
          tbl.Holds cs.blk irEnv a →
          ∃ k, 0 < k ∧ BlockStepRes W M f L c tenv cuts b0HasSetup tbl a0 n endOut k a := by
              obtain ⟨hfm_eq, ⟨b0Cut', b0_r, hhead', hblocks0, hb0_blk, hb0_spd, hb0_pc, hb0_binds⟩,
                hcuts_ok, hcuts_r29, hcuts_lt, hcuts_b0u⟩ := resolveCuts_ok_spec hres hbody
              rw [hhead] at hhead'; cases hhead'
              have hfm_L : L.frameMode = fm := hfm.trans hfm_eq.symm
              subst hfm_L
              have hbo := checkLeafBodyOps_ok_spec hbodyOps
              have hblocks_eq : ∀ bi, blocks[bi]? = M.block? f bi := fun bi => by
                unfold Ir.Module.block?
                rw [hbody]; rfl
              obtain ⟨hd, b0_e, hhd, hb0M, hvar, halt, hhasb, hb0p, hslots, hplen, hplen8,
                hpscal, hrscal, hm0Ok, hLOk, hdisj0, hCL0, hCMT0, hFM0, hAg0, hpc0, hsp0, harg0⟩ := hEntry
              have hmute : Mac.Mute L c := Mac.mute_of (by have h := hLOk.2.1; rw [hLOk.1] at h; exact h) (resolveCuts_fits hres) hFM0.seat
              have hb0_eq : b0_r = b0_e := by
                have h1 := hblocks_eq 0
                rw [hblocks0, hb0M] at h1
                exact Option.some.inj h1
              subst hb0_eq
              let b0_e := b0_r
              have hb0_mem : b0Cut ∈ cuts := by
                cases cuts with
                | nil => cases hhead
                | cons x xs => simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead; exact List.mem_cons_self
              have hb0_sv : pick b0Cut → b0Cut.saved = [] := by
                intro hpick0
                obtain ⟨_, _, _, _, _, h, _⟩ := checkBlock_init_extract_nd (hcuts_check b0Cut hb0_mem hpick0)
                exact savedOk_entry h.1 hb0_blk
              have hmk_vars0 : ∀ (a : A64.State),
                  let initRegs : Fin 31 → SymExpr := match L.frameMode with
                    | .leafFrame _ _ => fun i =>
                        if i.val == 29 then .var fpVarId
                        else if i.val == 30 then .var lrCurVarId
                        else baseReg i
                    | .frameless => baseReg
                  let vars0 : Nat → BitVec 64 := fun id =>
                    if id = spVarId then L.entrySp
                    else if id = fpVarId then L.savedFpAddr
                    else if id = lrCurVarId then a.gprs ⟨30, by decide⟩
                    else if id = 30000 then (if a.nzcv.n then 1#64 else 0#64)
                    else if id = 30001 then (if a.nzcv.z then 1#64 else 0#64)
                    else if id = 30002 then (if a.nzcv.c then 1#64 else 0#64)
                    else if id = 30003 then (if a.nzcv.v then 1#64 else 0#64)
                    else if h : 20000 ≤ id ∧ id < 20031 then
                      let idx := id - 20000
                      if idx < 19 then a.gprs ⟨idx, by omega⟩ else a0.gprs ⟨idx, by omega⟩
                    else if id = threadVar then L.thread else 0#64
                  (vars0 spVarId = L.entrySp) ∧
                  (vars0 fpVarId = L.savedFpAddr) ∧
                  (vars0 lrCurVarId = a.gprs ⟨30, by decide⟩) ∧
                  (∀ i : Fin 31, i.val ≥ 19 → vars0 (20000 + i.val) = a0.gprs i) ∧
                  (∀ i : Fin 31, i.val < 19 → vars0 (20000 + i.val) = a.gprs i) ∧
                  (∀ i : Fin 31, i.val < 29 →
                    (∀ r ∈ calleeSavedRegs, readReg a r = readReg a0 r) →
                    vars0 (20000 + i.val) = a.gprs i) ∧
                  (∀ i : Fin 31,
                    (L.frameMode = .frameless → 19 ≤ i.val → a.gprs i = a0.gprs i) →
                    (L.frameMode ≠ .frameless → i.val = 29 → a.gprs i = L.savedFpAddr) →
                    (19 ≤ i.val → i.val < 29 → a.gprs i = a0.gprs i) →
                    a.gprs i = evalSymExpr ⟨vars0, fun _ => a.mem, L.entrySp⟩ (initRegs i)) := by
                intro a initRegs vars0
                have h20 : ∀ i : Fin 31,
                    vars0 (20000 + i.val) = if i.val < 19 then a.gprs i else a0.gprs i := by
                  intro i; dsimp only [vars0]
                  have hlt := i.isLt
                  have h1 : 20000 + i.val ≠ spVarId := by unfold spVarId; omega
                  have h2 : 20000 + i.val ≠ fpVarId := by unfold fpVarId; omega
                  have h3 : 20000 + i.val ≠ lrCurVarId := by unfold lrCurVarId; omega
                  have h4 : 20000 + i.val ≠ 30000 := by omega
                  have h5 : 20000 + i.val ≠ 30001 := by omega
                  have h6 : 20000 + i.val ≠ 30002 := by omega
                  have h7 : 20000 + i.val ≠ 30003 := by omega
                  simp [h1, h2, h3, h4, h5, h6, h7,
                    show 20000 ≤ 20000 + i.val ∧ 20000 + i.val < 20031 by omega]
                refine ⟨by simp [vars0, spVarId],
                  by simp [vars0, spVarId, fpVarId],
                  by simp [vars0, spVarId, fpVarId, lrCurVarId],
                  fun i hi => by rw [h20 i, ite_eq_right (by omega)],
                  fun i hi => by rw [h20 i, ite_eq_left hi], ?_, ?_⟩
                · intro i hi hcs
                  rw [h20 i]
                  by_cases h19 : i.val < 19
                  · rw [ite_eq_left h19]
                  · rw [ite_eq_right h19]
                    have hmem : BitVec.ofNat 5 i.val ∈ calleeSavedRegs := by
                      have : i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨
                          i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 := by omega
                      rcases this with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
                    have he := hcs (BitVec.ofNat 5 i.val) hmem
                    unfold readReg A64.State.readGpr at he
                    simp only [A64.State.maskWidth, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (show i.val < 32 by omega), i.isLt, dite_true] at he
                    exact he.symm
                · intro i hfl h29 hcs
                  cases hfm' : L.frameMode with
                  | frameless =>
                    simp only [initRegs, hfm', baseReg, evalSymExpr]
                    rw [h20 i]
                    by_cases h19 : i.val < 19
                    · rw [ite_eq_left h19]
                    · rw [ite_eq_right h19]; exact hfl hfm' (by omega)
                  | leafFrame locals hls =>
                    simp only [initRegs, hfm']
                    by_cases he29 : i.val = 29
                    · simp only [he29, beq_self_eq_true, ite_true, evalSymExpr, vars0, spVarId, fpVarId]
                      exact h29 (by simp [hfm']) he29
                    · by_cases he30 : i.val = 30
                      · simp only [he30, show (30 == 29) = false from rfl, beq_self_eq_true, ite_true,
                          Bool.false_eq_true, ite_false, evalSymExpr, vars0, spVarId, fpVarId, lrCurVarId]
                        exact congrArg a.gprs (Fin.ext he30)
                      · simp only [he29, he30, beq_iff_eq, ite_false, baseReg, evalSymExpr]
                        rw [h20 i]
                        by_cases h19 : i.val < 19
                        · rw [ite_eq_left h19]
                        · rw [ite_eq_right h19]; exact hcs (by omega) (by have := i.isLt; omega)
              have hflags_eq : ∀ (a : A64.State) (vars : Nat → BitVec 64),
                  vars 30000 = (if a.nzcv.n then 1#64 else 0#64) →
                  vars 30001 = (if a.nzcv.z then 1#64 else 0#64) →
                  vars 30002 = (if a.nzcv.c then 1#64 else 0#64) →
                  vars 30003 = (if a.nzcv.v then 1#64 else 0#64) →
                  a.nzcv = evalSymFlags ⟨vars, fun _ => a.mem, L.entrySp⟩
                    { n := .cmp .ne .x (.var 30000) (.const 0#64)
                      z := .cmp .ne .x (.var 30001) (.const 0#64)
                      c := .cmp .ne .x (.var 30002) (.const 0#64)
                      v := .cmp .ne .x (.var 30003) (.const 0#64) } := by
                intro a vars hn hz hc hv
                cases hnz : a.nzcv with
                | mk n z c v =>
                  simp only [evalSymFlags, evalSymCond, evalSymCmp, evalSymExpr, hn, hz, hc, hv, hnz]
                  cases n <;> cases z <;> cases c <;> cases v <;> decide
              have hrun_ss0 : ∀ (endOut : Ir.End → Prop), (∀ w, ¬ endOut (.wrong w)) →
                  ∀ (n : RunLen) (cs : CutSpec) (irEnv : Ir.Env) (m : Ir.Mem)
                  (aStart : A64.State) (ss0 : SymState) (b : Ir.Block)
                  (irOuts : List IrSymOutcome) (a64Outs : List A64Outcome)
                  (vars0 : Nat → BitVec 64)
                  (accF : CutInitAcc),
                  cs ∈ cuts →
                  blocks[cs.blk]? = some b →
                  accF = cs.bindings.foldl (cutInitStep M.tab.types)
                    { irEnv := [], nonNegVars := [], canonInts := [], nextVar := 40000 } →
                  runIrPaths M f cuts blocks accF.nonNegVars cs.blk b.insts.toList accF.irEnv = .ok irOuts →
                  runA64Paths cfg c tenv L.frameMode spVarId fpVarId (entryReg cs.saved) cuts cs.blk cfg.maxBlockSteps
                    { ss0 with path := Facts.startPath accF.irEnv (factsAt tbl cs.blk), regs := withHeld (heldAt tbl cs.blk) ss0.regs } true = .ok a64Outs →
                  (∀ ao ∈ a64Outs, ∀ io ∈ irOuts,
                    checkPair M L.frameMode (entryReg cs.saved) tbl accF.canonInts cs.blk b0HasSetup ao io = .ok ()) →
                  (vars0 spVarId = L.entrySp) →
                  (vars0 fpVarId = L.savedFpAddr) →
                  Homes L vars0 →
                  ((L.entrySp.toNat : Int) + L.frameMode.bodySpDelta = (aStart.sp.toNat : Int)) →
                  (∀ i : Fin 31, i.val ≥ 19 → vars0 (entryId cs.saved i.val) = a0.gprs i) →
                  (∀ i : Fin 31, i.val < 29 → vars0 (20000 + i.val) = aStart.gprs i) →
                  ss0.memId = 0 → ss0.path = .tt → ss0.steps = 0 → SymWriteIr ss0.writes = [] →
                  SymStateMemLe0 ss0 →
                  (∀ (varsF : Nat → BitVec 64),
                    (∀ id < 40000, varsF id = vars0 id) →
                    (∀ (k : Nat) (b : CutBinding), cs.bindings[k]? = some b → ∀ off sz, b.place = .slotSp off sz →
                      readPlace aStart b.place = some (varsF (40000 + k))) →
                    A64FrameRel L c spVarId fpVarId (entryReg cs.saved) ⟨varsF, fun _ => aStart.mem, L.entrySp⟩ ss0 aStart) →
                  (∀ bind ∈ cs.bindings,
                    CutPlaceOk M.tab.types L aStart bind ∧
                    ∃ (v : Ir.Val) (w : BitVec 64),
                      irEnv[bind.vid]? = some v ∧ readPlace aStart bind.place = some w ∧
                      ValRepAt bind.mode M.tab.types bind.ty v w) →
                  m.Ok → DisjointMem L m → CodeMatchesText c m → MemAgree m aStart →
                  IrEndsInitN W M n ⟨[⟨f, cs.blk, 0, irEnv, [], .none⟩], m⟩ endOut →
                  tbl.Holds cs.blk irEnv aStart →
                  ∃ k, 0 < k ∧ BlockStepRes W M f L c tenv cuts b0HasSetup tbl a0 n endOut k aStart := by
                intro endOut hnotWrong n cs irEnv m aStart ss0 b irOuts a64Outs vars0 accF
                  hcs hb haccF hir ha64 hpairs hspv hfpv hthv hspS hrcs hr29
                  hmid hpath hsteps hwir hml0 hrelF hbinds hmOk hdisj hcmt hag hIrN hknown
                obtain ⟨varsF, hltF, _, henvF, hleF, hnnF, hciF, hslF⟩ :=
                  cutInit_fold_exists_env cs.bindings
                    { irEnv := [], nonNegVars := [], canonInts := [], nextVar := 40000 }
                    vars0 (Nat.le_refl _) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
                    hr29 (hcuts_r29 cs hcs) (fun b hb off total h => by
                      have h1 := (hcuts_ok cs hcs).2.2.2.2 b hb
                      rw [h] at h1
                      rw [hspv]
                      exact addr_start hspS h1) hbinds (fun _ _ h => by cases h) (fun _ h => nomatch h)
                    (fun _ h => nomatch h) (fun _ h => nomatch h)
                rw [← haccF] at henvF hleF hnnF hciF
                have hrel0 := hrelF varsF hltF hslF
                have hspF : varsF spVarId = L.entrySp := (hltF spVarId (by unfold spVarId; decide)).trans hspv
                have hfpF : varsF fpVarId = L.savedFpAddr := (hltF fpVarId (by unfold fpVarId; decide)).trans hfpv
                have hcsF : ∀ i : Fin 31, i.val ≥ 19 → varsF (entryId cs.saved i.val) = a0.gprs i :=
                  fun i hi => (hltF _ (entryId_lt cs.saved i.isLt)).trans (hrcs i hi)
                exact
                  checkBlock_sound_from_ss0 ⟨hd, hhd⟩ hsp0 hLOk hbo hblocks_eq hcuts_ok hb hnotWrong
                    hir ha64 hpairs hspF (fun _ => hfpF) hcsF hmid (start_path henvF hleF hknown.1) hsteps hwir
                    ⟨hml0.1, rfl, hml0.2.2.1, withHeld_memLe hml0.2.2.2.1, hml0.2.2.2.2⟩ (hrel0.held hknown.2)
                    henvF hleF hnnF hciF hmOk hdisj hcmt hag hIrN (hthv.congr (hltF threadVar (by unfold threadVar; decide)) (hltF 20028 (by decide))) hFM0.var hmute
              have hloop : ∀ (endOut : Ir.End → Prop), (∀ w, ¬ endOut (.wrong w)) →
                  ∀ (n : RunLen) (cs : CutSpec) (irEnv : Ir.Env) (m : Ir.Mem) (a : A64.State),
                  cs ∈ cuts → pick cs →
                  (cs.blk = 0 → b0HasSetup = false) →
                  CutRel M.tab.types L c f cs a0 ⟨[⟨f, cs.blk, 0, irEnv, [], .none⟩], m⟩ a →
                  IrEndsInitN W M n ⟨[⟨f, cs.blk, 0, irEnv, [], .none⟩], m⟩ endOut →
                  tbl.Holds cs.blk irEnv a →
                  ∃ k, 0 < k ∧ BlockStepRes W M f L c tenv cuts b0HasSetup tbl a0 n endOut k a := by
                  intro endOut hnotWrong n cs irEnv m a hcs hpk hno_b0 hcut hIrN hknown
                  obtain ⟨b, ss0, irOuts, a64Outs, hb, ⟨hsvOk, hhome⟩, hss0_eq, hir, ha64, hpairs⟩ :=
                    checkBlock_init_extract_nd (hcuts_check cs hcs hpk)
                  obtain ⟨h1, h2, h3, h4, h5, ha_pc, hsp_d, hsp_al, _, hmOk, hdisj, hCL, hCMT, hFM, hAg, hcsOk, hbinds⟩ := hcut
                  let initRegs : Fin 31 → SymExpr := blockInitRegs L.frameMode
                  let initSpExpr : SymExpr := blockInitSp L.frameMode
                  let ssInit : SymState := {
                    regs := initRegs, sp := initSpExpr, pc := cs.pc
                    flags := { n := .cmp .ne .x (.var 30000) (.const 0#64)
                               z := .cmp .ne .x (.var 30001) (.const 0#64)
                               c := .cmp .ne .x (.var 30002) (.const 0#64)
                               v := .cmp .ne .x (.var 30003) (.const 0#64) }
                    memId := 0, writes := startWrites L.frameMode spVarId fpVarId cs, reads := [], path := .tt, steps := 0
                  }
                  have hss0_is_init : ss0 = ssInit := by
                    by_cases h0 : cs.blk = 0
                    · cases hfm' : L.frameMode with
                      | frameless => exact hss0_eq.2 (.inr hfm')
                      | leafFrame locals hls =>
                        have hnb := hno_b0 h0
                        have hno_ns : hasNonNopSetup c b0Cut.pc 16 afterFramePc = false := by
                          have h := hsetup hnb
                          simpa [hfm'] using h
                        have hcs_eq_b0 : cs = b0Cut := by
                          obtain ⟨hpcs, hbb⟩ := hcuts_b0u cs hcs h0
                          have hsv1 := savedOk_entry hsvOk h0
                          have hb0_saved := hb0_sv (hpick0 hnb)
                          cases cs; cases b0Cut
                          simp only at h0 hb0_blk hpcs hb0_pc hbb hb0_binds hsv1 hb0_saved ⊢
                          have hsp1 := (hcuts_ok _ hcs).1
                          have hsp2 := (hcuts_ok _ hb0_mem).1
                          congr 1
                          · exact h0.trans hb0_blk.symm
                          · exact hpcs.trans hb0_pc.symm
                          · exact hsp1.trans hsp2.symm
                          · exact (hbb b0_r hblocks0).trans hb0_binds.symm
                          · exact hsv1.trans hb0_saved.symm
                        have hlf := hss0_eq.1 locals hls h0 hfm'
                        by_cases hpc_eq : (afterFramePc == cs.pc) = true
                        · rw [ite_eq_left hpc_eq] at hlf; exact hlf
                        · rw [ite_eq_right hpc_eq] at hlf
                          obtain ⟨sPost, hrunSp, hss0_p⟩ := hlf
                          rw [hss0_p]
                          have hnop_id : ∀ (fuel : Nat) (s s' : SymState),
                              hasNonNopSetup c cs.pc fuel s.pc = false →
                              runPrologueSpills c (.leafFrame locals hls) spVarId fpVarId baseReg cs.pc fuel s = .ok s' →
                              { s' with steps := 0, reads := [] } = { s with pc := cs.pc, steps := 0, reads := [] } := by
                            intro fuel
                            induction fuel with
                            | zero =>
                              intro s s' hns hr
                              unfold hasNonNopSetup at hns
                              unfold runPrologueSpills at hr
                              have hpe : (s.pc == cs.pc) = true := by
                                unfold bne at hns
                                cases h : (s.pc == cs.pc) <;> simp [h] at hns ⊢
                              have hne : (s.pc != cs.pc) = false := by simp [bne, hpe]
                              rw [ite_eq_right (by simp [hne])] at hr
                              cases hr; cases s; dsimp only at hpe; rw [eq_of_beq hpe]
                            | succ k ih =>
                              intro s s' hns hr
                              unfold hasNonNopSetup at hns
                              unfold runPrologueSpills at hr
                              by_cases hpe : (s.pc == cs.pc) = true
                              · rw [ite_eq_left hpe] at hr; cases hr; cases s; dsimp only at hpe; rw [eq_of_beq hpe]
                              · simp only [hpe, Bool.false_eq_true, ite_false] at hns hr
                                by_cases hin : c.inBounds s.pc 4 = true
                                · simp only [hin, Bool.not_true, Bool.false_eq_true, ite_false] at hns hr
                                  cases hd : c.decodeAt s.pc with
                                  | none => rw [hd] at hns; cases hns
                                  | some p =>
                                    obtain ⟨w, i⟩ := p; rw [hd] at hns hr
                                    cases i <;> try (simp at hns; done)
                                    rename_i h_op; cases h_op <;> try (simp at hns; done)
                                    simp only [isAllowedPrologueSetup, Bool.not_true, Bool.false_eq_true, ite_false] at hr
                                    dsimp only [symStepA64] at hr
                                    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false,
                                      SymState.advance, beq_self_eq_true, Bool.and_self, ite_true] at hr
                                    have hstep_nop := ih s.advance s' hns hr
                                    rw [hstep_nop]; cases s; rfl
                                · simp [hin] at hns
                          have hrunSp' : runPrologueSpills c (.leafFrame locals hls) spVarId fpVarId baseReg cs.pc 16 { ssInit with pc := afterFramePc } = .ok sPost := by
                            simpa [ssInit, initRegs, initSpExpr, hfm'] using hrunSp
                          exact hnop_id 16 { ssInit with pc := afterFramePc } sPost
                            (by rw [hcs_eq_b0]; exact hno_ns) hrunSp'
                    · exact hss0_eq.2 (.inl h0)
                  rw [hss0_is_init] at ha64
                  have hml0 : SymStateMemLe0 ssInit := by
                    refine ⟨rfl, rfl, ?_, ?_, ?_, startWrites_memLe0⟩
                    · cases hfm' : L.frameMode <;> simp only [ssInit, initSpExpr, blockInitSp, hfm']
                      · exact exprMemLe_var _
                      · exact exprMemLe_simpConst (exprMemLe_bin _ _ (exprMemLe_var _) (exprMemLe_const _))
                    · intro i; cases hfm' : L.frameMode <;> simp only [ssInit, initRegs, blockInitRegs, hfm']
                      · exact exprMemLe_var _
                      · by_cases h29 : i.val = 29
                        · simp only [h29, beq_self_eq_true, ite_true]; exact exprMemLe_var _
                        · by_cases h30 : i.val = 30
                          · simp only [h29, h30, show (30 == 29) = false from rfl, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]; exact exprMemLe_var _
                          · simp only [h29, h30, beq_iff_eq, ite_false]; exact exprMemLe_var _
                    · exact ⟨⟨.cmp .ne .x (.var 30000) (.const 0#64), ⟨trivial, trivial⟩, fun _ => rfl⟩,
                        ⟨.cmp .ne .x (.var 30001) (.const 0#64), ⟨trivial, trivial⟩, fun _ => rfl⟩,
                        ⟨.cmp .ne .x (.var 30002) (.const 0#64), ⟨trivial, trivial⟩, fun _ => rfl⟩,
                        ⟨.cmp .ne .x (.var 30003) (.const 0#64), ⟨trivial, trivial⟩, fun _ => rfl⟩⟩
                  let baseVars : Nat → BitVec 64 := fun id =>
                    if id = spVarId then L.entrySp
                    else if id = fpVarId then L.savedFpAddr
                    else if id = lrCurVarId then a.gprs ⟨30, by decide⟩
                    else if id = 30000 then (if a.nzcv.n then 1#64 else 0#64)
                    else if id = 30001 then (if a.nzcv.z then 1#64 else 0#64)
                    else if id = 30002 then (if a.nzcv.c then 1#64 else 0#64)
                    else if id = 30003 then (if a.nzcv.v then 1#64 else 0#64)
                    else if h : 20000 ≤ id ∧ id < 20031 then
                      if id - 20000 < 29 then a.gprs ⟨id - 20000, by omega⟩ else a0.gprs ⟨id - 20000, by omega⟩
                    else if h : 10100 ≤ id ∧ id < 10131 then a0.gprs ⟨id - 10100, by omega⟩
                    else if id = threadVar then L.thread else 0#64
                  have hspv : baseVars spVarId = L.entrySp := by simp [baseVars]
                  have hfpv : baseVars fpVarId = L.savedFpAddr := by simp [baseVars, spVarId, fpVarId]
                  have hlrv : baseVars lrCurVarId = a.gprs ⟨30, by decide⟩ := by
                    simp [baseVars, spVarId, fpVarId, lrCurVarId]
                  have hbase : ∀ i : Fin 31, baseVars (20000 + i.val) = if i.val < 29 then a.gprs i else a0.gprs i := by
                    intro i
                    have := i.isLt
                    dsimp only [baseVars, spVarId, fpVarId, lrCurVarId]
                    simp [show 20000 + i.val ≠ 10000 by omega, show 20000 + i.val ≠ 10001 by omega,
                      show 20000 + i.val ≠ 10002 by omega, show 20000 + i.val ≠ 30000 by omega,
                      show 20000 + i.val ≠ 30001 by omega, show 20000 + i.val ≠ 30002 by omega,
                      show 20000 + i.val ≠ 30003 by omega, show 20000 + i.val < 20031 by omega]
                  have hold : ∀ i : Fin 31, baseVars (10100 + i.val) = a0.gprs i := by
                    intro i
                    have := i.isLt
                    dsimp only [baseVars, spVarId, fpVarId, lrCurVarId]
                    simp [show 10100 + i.val ≠ 10000 by omega, show 10100 + i.val ≠ 10001 by omega,
                      show 10100 + i.val ≠ 10002 by omega, show 10100 + i.val ≠ 30000 by omega,
                      show 10100 + i.val ≠ 30001 by omega, show 10100 + i.val ≠ 30002 by omega,
                      show 10100 + i.val ≠ 30003 by omega, show ¬ 20000 ≤ 10100 + i.val by omega, show 10100 + i.val < 10131 by omega]
                  have hcur : ∀ i : Fin 31, i.val < 29 → baseVars (20000 + i.val) = a.gprs i :=
                    fun i hi => by rw [hbase i, ite_eq_left hi]
                  have hcs_a : ∀ i : Fin 31, 19 ≤ i.val → i.val < 29 → slotOf cs.saved i.val = none →
                      a.gprs i = a0.gprs i := by
                    intro i h19 h29 hs
                    have hi := calleeSavedIdx_of i h19 h29
                    obtain ⟨hfp1, hlr1, htn⟩ := calleeSavedIdx_fp hi.1
                    have hor := hcsOk (BitVec.ofNat 5 i.val) hi.2.1
                    rw [hfp1, hlr1, htn, hs, hi.2.2, readReg_idx, readReg_idx] at hor
                    cases hfm' : L.frameMode with
                    | frameless => rw [hfm'] at hor; exact hor
                    | leafFrame locals hls => rw [hfm'] at hor; exact hor
                  have hrcs : ∀ i : Fin 31, i.val ≥ 19 → baseVars (entryId cs.saved i.val) = a0.gprs i := by
                    intro i h19
                    unfold entryId
                    cases hs : slotOf cs.saved i.val with
                    | some off => exact hold i
                    | none =>
                      show baseVars (20000 + i.val) = _
                      by_cases h29 : i.val < 29
                      · rw [hcur i h29]; exact hcs_a i h19 h29 hs
                      · rw [hbase i, ite_eq_right h29]
                  have hrelF : ∀ varsF, (∀ id < 40000, varsF id = baseVars id) →
                      (∀ (k : Nat) (b : CutBinding), cs.bindings[k]? = some b → ∀ off sz, b.place = .slotSp off sz →
                        readPlace a b.place = some (varsF (40000 + k))) →
                      A64FrameRel L c spVarId fpVarId (entryReg cs.saved) ⟨varsF, fun _ => a.mem, L.entrySp⟩ ssInit a := by
                    intro varsF hltF hslF
                    have hrcsF : ∀ i : Fin 31, i.val ≥ 19 → varsF (entryId cs.saved i.val) = a0.gprs i :=
                      fun i hi => (hltF _ (entryId_lt cs.saved i.isLt)).trans (hrcs i hi)
                    have hfpF : varsF fpVarId = L.savedFpAddr := (hltF fpVarId (by unfold fpVarId; decide)).trans hfpv
                    have hspF : varsF spVarId = L.entrySp := (hltF spVarId (by unfold spVarId; decide)).trans hspv
                    have hsp_ev : a.sp = evalSymExpr ⟨varsF, fun _ => a.mem, L.entrySp⟩ ssInit.sp := by
                      have hsp0_eval := (hltF spVarId (by unfold spVarId; decide)).trans hspv
                      have hcs_sp := (hcuts_ok cs hcs).1
                      rw [hcs_sp] at hsp_d
                      cases hfm' : L.frameMode with
                      | frameless =>
                        simp only [ssInit, initSpExpr, blockInitSp, hfm', evalSymExpr, hsp0_eval]
                        simp only [FrameMode.bodySpDelta, FrameMode.totalSize, hfm'] at hsp_d
                        apply BitVec.eq_of_toNat_eq; omega
                      | leafFrame locals hls =>
                        simp only [ssInit, initSpExpr, blockInitSp, hfm', evalSymExpr, evalSymBin, hsp0_eval, symAddrOffset, eval_simpConst]
                        simp only [FrameMode.bodySpDelta, FrameMode.totalSize, hfm', A64.State.maskWidth, ite_true] at hsp_d ⊢
                        have hm := hLOk.2.2.2.2.2.2.2.2.2.2; rw [hfm'] at hm
                        have := hm.2.2.2.2.1; have := L.entrySp.isLt
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_add, BitVec.toNat_ofInt]
                        omega
                    refine ⟨ha_pc, hsp_ev, ?_, ?_, fun _ _ => rfl, hCL, hFM, ?_, ?_⟩
                    · exact hflags_eq a varsF
                        (by rw [hltF 30000 (by decide)]; simp [baseVars, spVarId, fpVarId, lrCurVarId])
                        (by rw [hltF 30001 (by decide)]; simp [baseVars, spVarId, fpVarId, lrCurVarId])
                        (by rw [hltF 30002 (by decide)]; simp [baseVars, spVarId, fpVarId, lrCurVarId])
                        (by rw [hltF 30003 (by decide)]; simp [baseVars, spVarId, fpVarId, lrCurVarId])
                    · intro i
                      have hlt := i.isLt
                      cases hfm' : L.frameMode with
                      | frameless =>
                        simp only [ssInit, initRegs, blockInitRegs, hfm', baseReg, evalSymExpr]
                        rw [hltF _ (by omega), hbase i]
                        by_cases h29 : i.val < 29
                        · rw [ite_eq_left h29]
                        · rw [ite_eq_right h29]
                          have hmem : BitVec.ofNat 5 i.val ∈ calleeSavedRegs := by
                            have : i.val = 29 ∨ i.val = 30 := by omega
                            rcases this with h | h <;> rw [h] <;> decide
                          have hor := hcsOk (BitVec.ofNat 5 i.val) hmem
                          rw [hfm', readReg_idx, readReg_idx] at hor
                          exact hor
                      | leafFrame locals hls =>
                        simp only [ssInit, initRegs, blockInitRegs, hfm']
                        by_cases h29 : i.val = 29
                        · have h29i : i = ⟨29, by decide⟩ := Fin.ext h29
                          subst h29i
                          have hor := hcsOk A64.Reg.fp (by decide)
                          rw [hfm'] at hor
                          exact hor.2.trans hfpF.symm
                        · by_cases h30 : i.val = 30
                          · have h30i : i = ⟨30, by decide⟩ := Fin.ext h30
                            subst h30i
                            exact ((hltF lrCurVarId (by unfold lrCurVarId; decide)).trans hlrv).symm
                          · simp only [h29, h30, beq_iff_eq, ite_false, baseReg, evalSymExpr]
                            rw [hltF _ (by omega), hcur i (by omega)]
                    · cases hfm' : L.frameMode with
                      | frameless =>
                        have hnil : cs.saved = [] := savedOk_frameless (by rw [← hfm']; exact hsvOk)
                        have hnil2 : startWrites L.frameMode spVarId fpVarId cs = [] := by
                          rw [List.eq_nil_iff_forall_not_mem]
                          intro w hw
                          unfold startWrites at hw
                          rw [hnil, hfm'] at hw
                          rcases List.mem_append.mp hw with hw | hw
                          · cases hw
                          · obtain ⟨_, _, _, _, _, _, _, h, _⟩ := slotWrites_mem hw
                            cases h
                        simp only [ssInit, hnil2]
                        exact FrameWritesRel.empty
                      | leafFrame locals hls =>
                        rw [← hfm']
                        refine FrameWritesRel.kept hfm' hLOk hspF hfpF _ fun w hw => ?_
                        rcases List.mem_append.mp hw with hw | hw
                        case inr =>
                          obtain ⟨i, b, locals', hls', off, sz, h1, h2, h3, h4, h5, h6, h7, h8⟩ := slotWrites_mem hw
                          rw [hfm'] at h2; cases h2
                          refine ⟨h5, h8, ?_⟩
                          have h9 := hslF i b h1 off sz h3
                          rw [h3] at h9
                          have h9 : readSlot a (a.sp + BitVec.ofNat 64 off) sz = some (varsF (40000 + i)) := h9
                          have h10 : evalSymExpr ⟨varsF, fun _ => a.mem, L.entrySp⟩
                              (symAddrOffset (.var spVarId) (BitVec.ofInt 64 (-(16 + locals : Nat)))) = a.sp := by
                            rw [hsp_ev]
                            simp only [ssInit, initSpExpr, blockInitSp, hfm']
                          rw [h7, h6, eval_symAddrOffset, h10, ← readSlot_mem h4]
                          exact h9
                        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
                        obtain ⟨hlo, hhi, hsl, hcls⟩ := savedOk_slot hsvOk hp
                        refine ⟨rfl, hcls, ?_⟩
                        have hi := calleeSavedIdx_of p.1 hlo hhi
                        obtain ⟨hfp1, hlr1, htn⟩ := calleeSavedIdx_fp hi.1
                        have hor := hcsOk (BitVec.ofNat 5 p.1.val) hi.2.1
                        rw [hfp1, hlr1, htn, hsl, hi.2.2, hfm', readReg_idx, readReg_idx] at hor
                        rw [eval_slotAddr p.2 hfpF]
                        exact hor.trans (congrArg some (hrcsF p.1 hlo).symm)
                    · intro locals hls hfm'
                      have hfp_s := hcsOk A64.Reg.fp (by decide)
                      have hlr_s := hcsOk A64.Reg.lr (by decide)
                      rw [hfm'] at hfp_s hlr_s
                      exact ⟨hfp_s.1.trans (congrArg some (hrcsF ⟨29, by decide⟩ (by decide)).symm),
                        hlr_s.trans (congrArg some (hrcsF ⟨30, by decide⟩ (by decide)).symm)⟩
                  exact hrun_ss0 endOut hnotWrong n cs irEnv m a ssInit b irOuts a64Outs baseVars _
                    hcs hb rfl hir ha64 hpairs hspv hfpv (Homes.of (by simp [baseVars, spVarId, fpVarId, lrCurVarId, threadVar]) fun x hx =>
                      (hcur ⟨28, by decide⟩ (by decide)).trans ((hcs_a ⟨28, by decide⟩ (by decide) (by decide)
                        (homeKept_slot hhome (hFM0.at28 hx).1)).trans (hFM0.at28 hx).2))
                    (by rw [← (hcuts_ok cs hcs).1]; exact hsp_d) hrcs
                    hcur rfl rfl rfl startWrites_ir hml0 hrelF hbinds hmOk hdisj hCMT hAg hIrN hknown
              refine ⟨?_, hloop⟩
              intro hpick0 hnbf endOut n0 hnotWrong hIrN0
              have hb0_saved := hb0_sv hpick0
              have hinit_eq : initLeafIrState M f args m0 =
                  ⟨[⟨f, 0, 0, Ir.bind b0_e.params args ∅, [], .none⟩], m0⟩ := by
                unfold initLeafIrState; rw [hb0M]
              rw [hinit_eq] at hIrN0
              cases hfm_c : L.frameMode with
              | frameless =>
                rw [hfm_c] at hpro
                unfold checkPrologue checkShallow at hpro
                cases hproFl : checkPrologueFrameless c b0Cut.pc 16 c.base with
                | error e => rw [hproFl] at hpro; cases hpro
                | ok _ =>
                  have hal0 : a0.pc.toNat % 4 = 0 := by rw [hpc0]; have := hLOk.2.1; rw [hLOk.1] at this; exact this
                  have hstP_all : ∃ (kP : Nat) (aS : A64.State),
                      A64StepsUntil (leafStop c tenv (readReg a0 A64.Reg.lr)) kP a0 aS ∧
                      aS.pc = b0Cut.pc ∧ aS.sp = a0.sp ∧ aS.gprs = a0.gprs ∧ aS.mem = a0.mem ∧
                      CodeLoaded c aS ∧ FrameMapped L aS ∧ MemAgree m0 aS := by
                    have hgen : ∀ (fuel : Nat) (a : A64.State),
                        checkPrologueFrameless c b0Cut.pc fuel a.pc = .ok () →
                        a.pc.toNat % 4 = 0 → CodeLoaded c a → FrameMapped L a → MemAgree m0 a →
                        ∃ (k : Nat) (a' : A64.State),
                          A64StepsUntil (leafStop c tenv (readReg a0 A64.Reg.lr)) k a a' ∧
                          a'.pc = b0Cut.pc ∧ a'.sp = a.sp ∧ a'.gprs = a.gprs ∧ a'.mem = a.mem ∧
                          CodeLoaded c a' ∧ FrameMapped L a' ∧ MemAgree m0 a' := by
                      intro fuel
                      induction fuel with
                      | zero =>
                        intro a hp hal hL hFM hAg
                        unfold checkPrologueFrameless at hp
                        by_cases hpe : (a.pc == b0Cut.pc) = true
                        · exact ⟨0, a, .zero, eq_of_beq hpe, rfl, rfl, rfl, hL, hFM, hAg⟩
                        · have hne : (a.pc != b0Cut.pc) = true := by simp [bne, hpe]
                          rw [ite_eq_left hne] at hp; cases hp
                      | succ fn ih =>
                        intro a hp hal hL hFM hAg
                        unfold checkPrologueFrameless at hp
                        by_cases hpe : (a.pc == b0Cut.pc) = true
                        · exact ⟨0, a, .zero, eq_of_beq hpe, rfl, rfl, rfl, hL, hFM, hAg⟩
                        · rw [ite_eq_right hpe] at hp
                          by_cases hin : c.inBounds a.pc 4 = true
                          · simp only [hin, Bool.not_true, Bool.false_eq_true, ite_false] at hp
                            cases hd_p : c.decodeAt a.pc with
                            | none => rw [hd_p] at hp; cases hp
                            | some pr =>
                              obtain ⟨wp, ip⟩ := pr; rw [hd_p] at hp
                              cases ip <;> try (simp at hp; done)
                              rename_i hop; cases hop <;> try (simp at hp; done)
                              have hns : ¬ leafStop c tenv (readReg a0 A64.Reg.lr) a := by
                                intro hstop
                                rcases hstop with ⟨h, hnot_exit⟩ | h
                                · have h1 : c.inBounds a.pc 1 = true := by
                                    unfold Code.inBounds at hin ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin ⊢
                                    exact ⟨⟨hin.1.1, by omega⟩, by omega⟩
                                  rw [h, hnot_exit] at h1; cases h1
                                · have hs0 := decodeTrapStub_none_of_instr (tenv := tenv) hd_p
                                    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
                                    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ _ h => nomatch h)
                                  rw [hs0] at h; cases h
                              have hstep : A64.step a = .next (A64.advance a) := by
                                rw [code_step_eq_execInstr hL hal hin hd_p]; rfl
                              have hal' : (A64.advance a).pc.toNat % 4 = 0 := by
                                have hpc_a : (A64.advance a).pc.toNat = (a.pc.toNat + 4) % 2 ^ 64 := by
                                  simp only [A64.advance, A64.State.setPc, BitVec.toNat_add,
                                    show (4#64 : BitVec 64).toNat = 4 from rfl]
                                rw [hpc_a]; omega
                              obtain ⟨k, a', hst', hpc', hsp', hg', hm', hL', hFM', hAg'⟩ :=
                                ih (A64.advance a) hp hal' hL ⟨hFM.mapped, hFM.block⟩ hAg
                              exact ⟨k + 1, a', .succ hns hstep hst', hpc', hsp', hg', hm', hL', hFM', hAg'⟩
                          · simp [hin] at hp
                    exact hgen 16 a0 (by rw [hpc0]; exact hproFl) hal0 hCL0 hFM0 hAg0
                  obtain ⟨kP, aS, hstP_stop, hpcS, hspS, hgprsS, hmemS, hCLS, hFMS, hAgS⟩ := hstP_all
                  have hcut0 : CutRel M.tab.types L c f b0Cut a0
                      ⟨[⟨f, b0Cut.blk, 0, Ir.bind b0_e.params args ∅, [], .none⟩], m0⟩ aS := by
                    refine ⟨rfl, rfl, rfl, rfl, rfl, hpcS, ?_, ?_, hLOk, hm0Ok, hdisj0, hCLS, hCMT0, hFMS, hAgS, ?_, ?_⟩
                    · rw [hspS, hsp0, hb0_spd, hfm_c]; simp [FrameMode.bodySpDelta, FrameMode.totalSize]
                    · rw [hspS, hsp0]; exact hLOk.2.2.2.2.2.2.2.2.1
                    · intro r hr; rw [hfm_c]; exact readReg_eq_of_gprs_eq hgprsS r
                    · intro bind hbm
                      rw [hb0_binds, List.mem_map] at hbm
                      obtain ⟨⟨⟨vid, ty⟩, k⟩, hmem, rfl⟩ := hbm
                      have hzp : b0_e.params[k]? = some (vid, ty) := by
                        have := List.mem_zipIdx_iff_getElem?.mp hmem
                        simpa using this
                      have hk_lt : k < b0_e.params.length := (List.getElem?_eq_some_iff.mp hzp).1
                      have hp_k : b0_e.params[k]? = some (vid, ty) := hzp
                      have hh_k : hd.params[k]? = some ty := by
                        have := congrArg (fun xs => xs[k]?) hb0p
                        rw [List.getElem?_map, hp_k] at this
                        exact this.symm
                      have hblen_hd : b0_e.params.length = hd.params.length := by
                        have := congrArg List.length hb0p; simpa using this
                      have hk_hd : k < hd.params.length := by omega
                      have hk_args : k < args.length := by omega
                      obtain ⟨v, hv_k⟩ : ∃ v, args[k]? = some v := ⟨args[k], List.getElem?_eq_getElem hk_args⟩
                      rw [← hblen_hd] at harg0
                      obtain ⟨hpl1, w, hpl2, hpl3⟩ := arg_place (vid := vid) hLOk hk_lt (by omega)
                        (fun i _ => readReg_eq_of_gprs_eq hgprsS _)
                        (by rw [hspS, hsp0, hfm_c]; simp [FrameMode.bodySpDelta, FrameMode.totalSize]) (harg0 k ty v hh_k hv_k)
                      refine ⟨hpl1, v, w, ?_, hpl2, hpl3⟩
                      · have hbind_get : ∀ (ps : List (Ir.Vid × Ir.Ty)) (vs : List Ir.Val) (env : Ir.Env)
                            (k : Nat) (vid : Ir.Vid) (ty : Ir.Ty) (v : Ir.Val),
                            (ps.map Prod.fst).Nodup →
                            ps.length = vs.length →
                            ps[k]? = some (vid, ty) →
                            vs[k]? = some v →
                            (Ir.bind ps vs env)[vid]? = some v := by
                          intro ps
                          induction ps with
                          | nil => intro _ _ _ _ _ _ _ _ hk _; simp at hk
                          | cons p ps' ihp =>
                            intro vs env k vid ty v hnd hlen hk hv
                            cases vs with
                            | nil => simp at hlen
                            | cons w ws =>
                              simp only [List.map_cons, List.nodup_cons] at hnd
                              cases k with
                              | zero =>
                                simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hv
                                subst hk; subst hv
                                simp only [Ir.bind]
                                have hnm : ∀ (xs : List (Ir.Vid × Ir.Ty)) (ys : List Ir.Val) (e : Ir.Env),
                                    vid ∉ xs.map Prod.fst → (Ir.bind xs ys e)[vid]? = e[vid]? := by
                                  intro xs
                                  induction xs with
                                  | nil => intro _ _ _; rfl
                                  | cons q xs' ihq =>
                                    intro ys e hnm'
                                    cases ys with
                                    | nil => rfl
                                    | cons y ys' =>
                                      simp only [List.map_cons, List.mem_cons, not_or] at hnm'
                                      unfold Ir.bind at ihq ⊢
                                      simp only [List.zip_cons_cons, List.foldl_cons]
                                      have hne : q.1 ≠ vid := fun he => hnm'.1 he.symm
                                      rw [ihq ys' _ hnm'.2, Std.TreeMap.getElem?_insert]
                                      simp [hne]
                                unfold Ir.bind at hnm
                                simp only [List.zip_cons_cons, List.foldl_cons]
                                rw [hnm ps' ws _ hnd.1, Std.TreeMap.getElem?_insert]
                                simp
                              | succ k' =>
                                simp only [List.getElem?_cons_succ] at hk hv
                                exact ihp ws _ k' vid ty v hnd.2 (by simpa using hlen) hk hv
                        exact hbind_get b0_e.params args ∅ k vid ty v (hbo 0 b0_e hblocks0).1
                          (by omega) hp_k hv_k
                  have hnb0 : b0Cut.blk = 0 → b0HasSetup = false := fun _ => hnbf hfm_c
                  obtain ⟨k2, _, hres0⟩ := hloop endOut hnotWrong n0 b0Cut (Ir.bind b0_e.params args ∅) m0 aS hb0_mem hpick0 hnb0 hcut0 (by rw [hb0_blk]; exact hIrN0)
                    (by rw [hb0_blk]; exact tbl.entry _ _)
                  exact ⟨kP + k2, by omega, hres0.prepend hstP_stop⟩
              | leafFrame locals hls =>
                have hpro' : checkPrologue c (.leafFrame locals hls) b0Cut = .ok afterFramePc := by
                  rw [← hfm_c]; exact hpro
                obtain ⟨kFrame, aPre, hstF, hpcPre, hspPre, hfpPre, hsfpPre, hslrPre,
                  hCLPre, hFMPre, hAgPre, hgprsPre⟩ :=
                  checkPrologue_leafFrame_sound (tenv := tenv) hfm_c hLOk hm0Ok hdisj0 hpc0 hsp0 hCL0 hFM0 hAg0 hpro'
                obtain ⟨b0_k, ss0, irOuts, a64Outs, hb0_k, _, hss0_eq, hir0, ha640, hpairs0⟩ :=
                  checkBlock_init_extract_nd (hcuts_check b0Cut hb0_mem hpick0)
                have he0 : entryReg b0Cut.saved = baseReg := by rw [hb0_saved]; rfl
                have hid0 : ∀ i, entryId b0Cut.saved i = 20000 + i := fun i => by rw [hb0_saved]; rfl
                rw [hb0_blk] at hb0_k hir0 ha640 hpairs0
                have hb0_keq : b0_k = b0_e := by rw [hblocks0] at hb0_k; exact (Option.some.inj hb0_k).symm
                subst hb0_keq
                have hss0_leaf : (if afterFramePc == b0Cut.pc then
                    ss0 = { regs := fun i => if i.val == 29 then .var fpVarId else if i.val == 30 then .var lrCurVarId else baseReg i
                            sp := symAddrOffset (.var spVarId) (BitVec.ofInt 64 (-(16 + locals : Nat)))
                            pc := b0Cut.pc
                            flags := { n := .cmp .ne .x (.var 30000) (.const 0#64)
                                       z := .cmp .ne .x (.var 30001) (.const 0#64)
                                       c := .cmp .ne .x (.var 30002) (.const 0#64)
                                       v := .cmp .ne .x (.var 30003) (.const 0#64) }
                            memId := 0, writes := [], reads := [], path := .tt, steps := 0 }
                  else ∃ sPost,
                    runPrologueSpills c (.leafFrame locals hls) spVarId fpVarId baseReg b0Cut.pc 16
                      { regs := fun i => if i.val == 29 then .var fpVarId else if i.val == 30 then .var lrCurVarId else baseReg i
                        sp := symAddrOffset (.var spVarId) (BitVec.ofInt 64 (-(16 + locals : Nat)))
                        pc := afterFramePc
                        flags := { n := .cmp .ne .x (.var 30000) (.const 0#64)
                                   z := .cmp .ne .x (.var 30001) (.const 0#64)
                                   c := .cmp .ne .x (.var 30002) (.const 0#64)
                                   v := .cmp .ne .x (.var 30003) (.const 0#64) }
                        memId := 0, writes := [], reads := [], path := .tt, steps := 0 } = .ok sPost ∧
                    ss0 = { sPost with steps := 0, reads := [] }) := by
                  have hlf := hss0_eq.1 locals hls (by simp [hb0_blk]) hfm_c
                  have hnw : startWrites (.leafFrame locals hls) spVarId fpVarId b0Cut = [] := by
                    unfold startWrites
                    rw [hb0_saved, slotWrites_regs ?_]
                    · rfl
                    · intro b hb
                      rw [hb0_binds] at hb
                      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
                      intro off sz h
                      dsimp only at h
                      unfold argPlace at h
                      split at h <;> cases h
                  simpa only [blockInitRegs, blockInitSp, hfm_c, hnw] using hlf
                let ssInit : SymState := {
                  regs := fun i => if i.val == 29 then .var fpVarId else if i.val == 30 then .var lrCurVarId else baseReg i
                  sp := symAddrOffset (.var spVarId) (BitVec.ofInt 64 (-(16 + locals : Nat)))
                  pc := afterFramePc
                  flags := { n := .cmp .ne .x (.var 30000) (.const 0#64)
                             z := .cmp .ne .x (.var 30001) (.const 0#64)
                             c := .cmp .ne .x (.var 30002) (.const 0#64)
                             v := .cmp .ne .x (.var 30003) (.const 0#64) }
                  memId := 0, writes := [], reads := [], path := .tt, steps := 0
                }
                obtain ⟨hspv, hfpv, hlrv, hrcs, _, _, hinit_r⟩ := hmk_vars0 aPre
                have hml_init : SymStateMemLe0 ssInit := by
                  refine ⟨rfl, rfl, exprMemLe_simpConst (exprMemLe_bin _ _ (exprMemLe_var _) (exprMemLe_const _)),
                    fun i => by dsimp only [ssInit]; split <;> first | exact exprMemLe_var _ | (split <;> exact exprMemLe_var _),
                    ⟨⟨.cmp .ne .x (.var 30000) (.const 0#64), ⟨trivial, trivial⟩, fun _ => rfl⟩,
                     ⟨.cmp .ne .x (.var 30001) (.const 0#64), ⟨trivial, trivial⟩, fun _ => rfl⟩,
                     ⟨.cmp .ne .x (.var 30002) (.const 0#64), ⟨trivial, trivial⟩, fun _ => rfl⟩,
                     ⟨.cmp .ne .x (.var 30003) (.const 0#64), ⟨trivial, trivial⟩, fun _ => rfl⟩⟩,
                    fun _ h => nomatch h⟩
                have hsp_eval_eq : ∀ vars, vars spVarId = L.entrySp →
                    aPre.sp = evalSymExpr ⟨vars, fun _ => aPre.mem, L.entrySp⟩ ssInit.sp := by
                  intro vars hsv
                  simp only [hspPre, ssInit, symAddrOffset, eval_simpConst, evalSymExpr, evalSymBin, hsv]
                  rw [BitVec.sub_eq_add_neg, BitVec.ofInt_neg, BitVec.ofInt_natCast]
                  simp [A64.State.maskWidth]
                have hspPreI : (L.entrySp.toNat : Int) + L.frameMode.bodySpDelta = (aPre.sp.toNat : Int) := by
                  have hp := layoutOk_leaf_props hLOk hfm_c
                  have := L.entrySp.isLt
                  rw [hspPre, hfm_c, BitVec.toNat_sub, BitVec.toNat_ofNat]
                  unfold FrameMode.bodySpDelta FrameMode.totalSize
                  dsimp only
                  omega
                let baseVarsP : Nat → BitVec 64 := fun id =>
                  if id = spVarId then L.entrySp
                  else if id = fpVarId then L.savedFpAddr
                  else if id = lrCurVarId then aPre.gprs ⟨30, by decide⟩
                  else if id = 30000 then (if aPre.nzcv.n then 1#64 else 0#64)
                  else if id = 30001 then (if aPre.nzcv.z then 1#64 else 0#64)
                  else if id = 30002 then (if aPre.nzcv.c then 1#64 else 0#64)
                  else if id = 30003 then (if aPre.nzcv.v then 1#64 else 0#64)
                  else if h : 20000 ≤ id ∧ id < 20031 then
                    let idx := id - 20000
                    if idx < 19 then aPre.gprs ⟨idx, by omega⟩ else a0.gprs ⟨idx, by omega⟩
                  else if id = threadVar then L.thread else 0#64
                have hhomeP : Homes L baseVarsP := Homes.of (by simp [baseVarsP, spVarId, fpVarId, lrCurVarId, threadVar])
                  fun x hx => (hrcs ⟨28, by decide⟩ (by decide)).trans (hFM0.at28 hx).2
                have hrel_init : ∀ varsF, (∀ id < 40000, varsF id = baseVarsP id) →
                    A64FrameRel L c spVarId fpVarId baseReg ⟨varsF, fun _ => aPre.mem, L.entrySp⟩ ssInit aPre := by
                  intro varsF hltF
                  refine ⟨hpcPre, hsp_eval_eq varsF ((hltF spVarId (by unfold spVarId; decide)).trans hspv),
                    hflags_eq aPre varsF
                      (by rw [hltF 30000 (by decide)]; simp [baseVarsP, spVarId, fpVarId, lrCurVarId])
                      (by rw [hltF 30001 (by decide)]; simp [baseVarsP, spVarId, fpVarId, lrCurVarId])
                      (by rw [hltF 30002 (by decide)]; simp [baseVarsP, spVarId, fpVarId, lrCurVarId])
                      (by rw [hltF 30003 (by decide)]; simp [baseVarsP, spVarId, fpVarId, lrCurVarId]),
                    ?_, fun _ _ => rfl, hCLPre, hFMPre, FrameWritesRel.empty, ?_⟩
                  · intro i
                    have he : evalSymExpr ⟨varsF, fun _ => aPre.mem, L.entrySp⟩ (ssInit.regs i) =
                        evalSymExpr ⟨baseVarsP, fun _ => aPre.mem, L.entrySp⟩ (ssInit.regs i) := by
                      dsimp only [ssInit]; split
                      · exact hltF fpVarId (by unfold fpVarId; decide)
                      · split
                        · exact hltF lrCurVarId (by unfold lrCurVarId; decide)
                        · exact hltF _ (by have := i.isLt; omega)
                    rw [he]
                    have hri := hinit_r i
                      (fun h _ => by rw [hfm_c] at h; cases h)
                      (fun _ he29 => by
                        have h29i : i = ⟨29, by decide⟩ := Fin.ext he29; subst h29i
                        simpa [readReg, A64.State.readGpr, A64.Reg.fp, A64.State.maskWidth] using hfpPre)
                      (fun _ h29 => hgprsPre i (by omega))
                    simpa only [hfm_c, ssInit] using hri
                  · intro loc _ _; exact ⟨by simpa [baseVarsP, spVarId, fpVarId, lrCurVarId, baseReg, evalSymExpr, hltF 20029 (by decide), hrcs ⟨29, by decide⟩ (by decide), readReg, A64.State.readGpr, A64.Reg.fp, A64.State.maskWidth] using hsfpPre,
                      by simpa [baseVarsP, spVarId, fpVarId, lrCurVarId, baseReg, evalSymExpr, hltF 20030 (by decide), hrcs ⟨30, by decide⟩ (by decide), readReg, A64.State.readGpr, A64.Reg.lr, A64.State.maskWidth] using hslrPre⟩
                have hbinds0 : ∀ bind ∈ b0Cut.bindings,
                    CutPlaceOk M.tab.types L aPre bind ∧
                    ∃ (v : Ir.Val) (w : BitVec 64),
                      (Ir.bind b0_e.params args ∅)[bind.vid]? = some v ∧
                      readPlace aPre bind.place = some w ∧
                      ValRepAt bind.mode M.tab.types bind.ty v w := by
                  intro bind hbm
                  rw [hb0_binds, List.mem_map] at hbm
                  obtain ⟨⟨⟨vid, ty⟩, k⟩, hmem, rfl⟩ := hbm
                  have hzp : b0_e.params[k]? = some (vid, ty) := by
                    have := List.mem_zipIdx_iff_getElem?.mp hmem
                    simpa using this
                  have hk_lt : k < b0_e.params.length := (List.getElem?_eq_some_iff.mp hzp).1
                  have hp_k : b0_e.params[k]? = some (vid, ty) := hzp
                  have hh_k : hd.params[k]? = some ty := by
                    have := congrArg (fun xs => xs[k]?) hb0p
                    rw [List.getElem?_map, hp_k] at this
                    exact this.symm
                  have hblen_hd : b0_e.params.length = hd.params.length := by
                    have := congrArg List.length hb0p; simpa using this
                  have hk_args : k < args.length := by omega
                  obtain ⟨v, hv_k⟩ : ∃ v, args[k]? = some v := ⟨args[k], List.getElem?_eq_getElem hk_args⟩
                  rw [← hblen_hd] at harg0
                  obtain ⟨hpl1, w, hpl2, hpl3⟩ := arg_place (vid := vid) hLOk hk_lt (by omega) (fun i hi => by
                      unfold readReg A64.State.readGpr
                      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 32 by omega),
                        show i < 31 by omega, dite_true, hgprsPre ⟨i, by omega⟩ (by change i ≠ 29; omega)])
                    hspPreI (harg0 k ty v hh_k hv_k)
                  refine ⟨hpl1, v, w, ?_, hpl2, hpl3⟩
                  · have hbind_get : ∀ (ps : List (Ir.Vid × Ir.Ty)) (vs : List Ir.Val) (env : Ir.Env)
                        (k : Nat) (vid : Ir.Vid) (ty : Ir.Ty) (v : Ir.Val),
                        (ps.map Prod.fst).Nodup → ps.length = vs.length →
                        ps[k]? = some (vid, ty) → vs[k]? = some v → (Ir.bind ps vs env)[vid]? = some v := by
                      intro ps; induction ps with
                      | nil => intro _ _ _ _ _ _ _ _ hk _; simp at hk
                      | cons p ps' ihp =>
                        intro vs env k vid ty v hnd hlen hk hv
                        cases vs with
                        | nil => simp at hlen
                        | cons w ws =>
                          simp only [List.map_cons, List.nodup_cons] at hnd
                          cases k with
                          | zero =>
                            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hv; subst hk; subst hv
                            have hnm : ∀ (xs : List (Ir.Vid × Ir.Ty)) (ys : List Ir.Val) (e : Ir.Env),
                                vid ∉ xs.map Prod.fst → (Ir.bind xs ys e)[vid]? = e[vid]? := by
                              intro xs; induction xs with
                              | nil => intro _ _ _; rfl
                              | cons q xs' ihq =>
                                intro ys e hnm'; cases ys with | nil => rfl | cons y ys' =>
                                  simp only [List.map_cons, List.mem_cons, not_or] at hnm'
                                  unfold Ir.bind at ihq ⊢
                                  simp only [List.zip_cons_cons, List.foldl_cons]
                                  rw [ihq ys' _ hnm'.2, Std.TreeMap.getElem?_insert]
                                  simp [show q.1 ≠ vid from fun he => hnm'.1 he.symm]
                            unfold Ir.bind at hnm
                            simp only [Ir.bind, List.zip_cons_cons, List.foldl_cons]
                            rw [hnm ps' ws _ hnd.1, Std.TreeMap.getElem?_insert]; simp
                          | succ k' =>
                            simp only [List.getElem?_cons_succ] at hk hv
                            exact ihp ws _ k' vid ty v hnd.2 (by simpa using hlen) hk hv
                    exact hbind_get b0_e.params args ∅ k vid ty v (hbo 0 b0_e hblocks0).1 (by omega) hp_k hv_k
                by_cases hpc_eq : (afterFramePc == b0Cut.pc) = true
                · rw [ite_eq_left hpc_eq] at hss0_leaf
                  have hpc_e : afterFramePc = b0Cut.pc := eq_of_beq hpc_eq
                  rw [hss0_leaf] at ha640
                  obtain ⟨k2, _, hres0⟩ := hrun_ss0 endOut hnotWrong n0 b0Cut (Ir.bind b0_e.params args ∅) m0 aPre
                    { ssInit with pc := b0Cut.pc } b0_e irOuts a64Outs baseVarsP _
                    hb0_mem (by rw [hb0_blk]; exact hblocks0) rfl (by rw [hb0_blk]; exact hir0) (by rw [hb0_blk]; exact ha640) (by rw [hb0_blk]; exact hpairs0)
                    hspv hfpv hhomeP hspPreI
                    (fun i hi => by rw [hid0]; exact hrcs i hi)
                    (fun i hi => by
                      by_cases h19 : i.val < 19
                      · show (if 20000 + i.val = spVarId then _ else _) = _
                        simp [h19, show 20000 ≤ 20000 + i.val ∧ 20000 + i.val < 20031 by omega,
                          show 20000 + i.val ≠ spVarId by unfold spVarId; omega,
                          show 20000 + i.val ≠ fpVarId by unfold fpVarId; omega,
                          show 20000 + i.val ≠ lrCurVarId by unfold lrCurVarId; omega,
                          show 20000 + i.val ≠ 30000 by omega, show 20000 + i.val ≠ 30001 by omega,
                          show 20000 + i.val ≠ 30002 by omega, show 20000 + i.val ≠ 30003 by omega]
                      · exact (hrcs i (by omega)).trans (hgprsPre i (by omega)).symm)
                    rfl rfl rfl rfl hml_init
                    (fun varsF hltF _ => by rw [← hpc_e, he0]; exact hrel_init varsF hltF)
                    hbinds0 hm0Ok hdisj0 hCMT0 hAgPre (by rw [hb0_blk]; exact hIrN0)
                    (by rw [hb0_blk]; exact tbl.entry _ _)
                  exact ⟨kFrame + k2, by omega, hres0.prepend hstF⟩
                · rw [ite_eq_right hpc_eq] at hss0_leaf
                  obtain ⟨sPost, hrunSp, hss0_p⟩ := hss0_leaf
                  have hml_post := runPrologueSpills_memLe0 16 ssInit sPost hml_init (by simpa only [hfm_c] using hrunSp)
                  obtain ⟨varsF, hltF, _, henvF, hleF, hnnF, hciF, _⟩ :=
                    cutInit_fold_exists_env b0Cut.bindings
                      { irEnv := [], nonNegVars := [], canonInts := [], nextVar := 40000 }
                      baseVarsP (Nat.le_refl _) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
                      (fun i hi => by
                        by_cases h19 : i.val < 19
                        · dsimp only [baseVarsP]
                          simp [h19, show 20000 ≤ 20000 + i.val ∧ 20000 + i.val < 20031 by omega,
                            show 20000 + i.val ≠ spVarId by unfold spVarId; omega,
                            show 20000 + i.val ≠ fpVarId by unfold fpVarId; omega,
                            show 20000 + i.val ≠ lrCurVarId by unfold lrCurVarId; omega,
                            show 20000 + i.val ≠ 30000 by omega, show 20000 + i.val ≠ 30001 by omega,
                            show 20000 + i.val ≠ 30002 by omega, show 20000 + i.val ≠ 30003 by omega]
                        · exact (hrcs i (by omega)).trans (hgprsPre i (by omega)).symm)
                      (hcuts_r29 b0Cut hb0_mem) (fun b hb off total h => by
                        have h1 := (hcuts_ok b0Cut hb0_mem).2.2.2.2 b hb
                        rw [h] at h1
                        refine (congrArg (· + _) hspv).trans ?_
                        exact addr_start hspPreI h1) hbinds0 (fun _ _ h => by cases h) (fun _ h => nomatch h)
                      (fun _ h => nomatch h) (fun _ h => nomatch h)
                  have hspF : varsF spVarId = L.entrySp := (hltF spVarId (by unfold spVarId; decide)).trans hspv
                  have hfpF : varsF fpVarId = L.savedFpAddr := (hltF fpVarId (by unfold fpVarId; decide)).trans hfpv
                  have hcsF : ∀ i : Fin 31, i.val ≥ 19 → varsF (20000 + i.val) = a0.gprs i :=
                    fun i hi => (hltF _ (by have := i.isLt; dsimp only; omega)).trans (hrcs i hi)
                  obtain ⟨kSp, aPost, hstSp_stop, hrelPost, hpcPost, hmidPost, hwPost, _, _, _, _⟩ :=
                    runPrologueSpills_no_stop hLOk hmute hspF (fun _ => hfpF)
                      (hhomeP.congr (hltF threadVar (by unfold threadVar; decide)) (hltF 20028 (by decide))) (hrel_init varsF hltF) rfl rfl rfl (by simpa only [hfm_c] using hrunSp)
                  rw [hss0_p] at ha640
                  have hrel_ss0 : A64FrameRel L c spVarId fpVarId baseReg ⟨varsF, fun _ => aPre.mem, L.entrySp⟩
                      { sPost with steps := 0, reads := [] } aPost := hrelPost
                  have hml_ss0 : SymStateMemLe0 { sPost with steps := 0, reads := [] } := hml_post
                  have hag_post : MemAgree m0 { a0 with mem := (⟨varsF, fun _ => aPre.mem, L.entrySp⟩ : SymEnv).memAt 0 } := hAgPre
                  obtain ⟨kB, _, hbres⟩ :=
                    checkBlock_sound_from_ss0 (cs := b0Cut)
                      (ss0 := { sPost with
                        steps := 0, reads := []
                        path := Facts.startPath (b0Cut.bindings.foldl (cutInitStep M.tab.types)
                          { irEnv := [], nonNegVars := [], canonInts := [], nextVar := 40000 }).irEnv (factsAt tbl b0Cut.blk)
                        regs := withHeld (heldAt tbl b0Cut.blk) sPost.regs })
                      ⟨hd, hhd⟩ hsp0 hLOk hbo hblocks_eq hcuts_ok (by rw [hb0_blk]; exact hblocks0)
                      hnotWrong (by rw [hb0_blk]; exact hir0) (by rw [hb0_blk]; exact ha640) (by rw [hb0_blk]; exact hpairs0) hspF (fun _ => hfpF)
                      (fun i hi => by rw [hid0]; exact hcsF i hi)
                      hmidPost (start_path henvF hleF (by rw [hb0_blk]; exact (tbl.entry _ aPost).1)) rfl hwPost
                      ⟨hml_ss0.1, rfl, hml_ss0.2.2.1, withHeld_memLe hml_ss0.2.2.2.1, hml_ss0.2.2.2.2⟩
                      (by rw [he0]; exact hrel_ss0.held (by rw [hb0_blk]; exact (tbl.entry ∅ aPost).2)) henvF hleF hnnF hciF
                      hm0Ok hdisj0 hCMT0 hag_post (by rw [hb0_blk]; exact hIrN0)
                      (hhomeP.congr (hltF threadVar (by unfold threadVar; decide)) (hltF 20028 (by decide))) hFM0.var hmute
                  exact ⟨kFrame + kSp + kB, by omega, hbres.prepend (A64StepsUntil.trans hstF hstSp_stop)⟩

theorem checkClosedAt_blocks
    {rr : A64.Reg} {cfg : CheckConfig} {M : Ir.Module} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {L : Layout} {W : Ir.World} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (hCheck : checkClosedAt rr cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode)
    (hEntry : EntryRel M f L c args m0 a0) :
    ∃ (cuts : List CutSpec) (setup : Bool) (known : Known), known.ret = rr ∧
      (∀ (endOut : Ir.End → Prop) (n : RunLen), (∀ w, ¬ endOut (.wrong w)) →
        IrEndsInitN W M n (initLeafIrState M f args m0) endOut →
        ∃ k, 0 < k ∧ BlockStepRes W M f L c tenv cuts setup known a0 n endOut k a0) ∧
      ∀ (endOut : Ir.End → Prop), (∀ w, ¬ endOut (.wrong w)) →
        ∀ (n : RunLen) (cs : CutSpec) (irEnv : Ir.Env) (m : Ir.Mem) (a : A64.State),
          cs ∈ cuts → (cs.blk = 0 → setup = false) →
          CutRel M.tab.types L c f cs a0 ⟨[⟨f, cs.blk, 0, irEnv, [], .none⟩], m⟩ a →
          IrEndsInitN W M n ⟨[⟨f, cs.blk, 0, irEnv, [], .none⟩], m⟩ endOut →
          known.Holds cs.blk irEnv a →
          ∃ k, 0 < k ∧ BlockStepRes W M f L c tenv cuts setup known a0 n endOut k a := by
    unfold checkClosedAt at hCheck
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hCheck
    cases hres : resolveCuts M c hint tenv f with
    | error e => rw [hres] at hCheck; cases hCheck
    | ok pair =>
      obtain ⟨fm, cuts⟩ := pair
      rw [hres] at hCheck; dsimp only at hCheck
      cases hbody : M.body? f with
      | none => rw [hbody] at hCheck; cases hCheck
      | some blocks =>
        rw [hbody] at hCheck; dsimp only at hCheck
        cases hbodyOps : checkLeafBodyOps M blocks with
        | error e => rw [hbodyOps] at hCheck; cases hCheck
        | ok _ =>
          rw [hbodyOps] at hCheck; dsimp only at hCheck
          cases hhead : cuts.head? with
          | none => rw [hhead] at hCheck; cases hCheck
          | some b0Cut =>
            rw [hhead] at hCheck; dsimp only at hCheck
            cases hpro : checkPrologue c fm b0Cut with
            | error e => rw [hpro] at hCheck; cases hCheck
            | ok afterFramePc =>
              rw [hpro] at hCheck; dsimp only at hCheck
              let b0HasSetup := fm != .frameless && hasNonNopSetup c b0Cut.pc 16 afterFramePc
              let tbl : Known :=
                { facts := X64Leaf.Cuts.factsOf M hint f blocks
                  held := if hint.facts then Held.infer cfg c tenv fm cuts afterFramePc else []
                  ret := rr }
              have hcuts_check : ∀ cs ∈ cuts,
                  checkBlock cfg M f c tenv fm cuts blocks afterFramePc b0HasSetup tbl cs = .ok () := by
                cases hfc : forIn (m := Except Refusal) cuts PUnit.unit _ with
                | error e => rw [hfc] at hCheck; cases hCheck
                | ok u =>
                  cases u
                  exact forIn_unit_ok' cuts _ _
                    (fun cs _ => by cases checkBlock cfg M f c tenv fm cuts blocks afterFramePc b0HasSetup tbl cs <;> rfl)
                    hfc
              obtain ⟨h1, h2⟩ := cuts_blocks (W := W) (pick := fun _ => True) (tbl := tbl) hres hbody hbodyOps hhead hpro
                (b0HasSetup := b0HasSetup) id (fun cs hcs _ => hcuts_check cs hcs) (fun _ => trivial) hfm hEntry.at
              exact ⟨cuts, b0HasSetup, tbl, rfl, h1 trivial (fun h => by simp [b0HasSetup, h]), fun endOut hw n cs irEnv m a hcs => h2 endOut hw n cs irEnv m a hcs trivial⟩

theorem checkClosedAt_sound
    {rr : A64.Reg} {cfg : CheckConfig} {M : Ir.Module} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {L : Layout} {W : Ir.World} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    {endOut : Ir.End}
    (hCheck : checkClosedAt rr cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode)
    (hEntry : EntryRel M f L c args m0 a0)
    (hIr : IrEndsInit W M (initLeafIrState M f args m0) endOut) :
    match endOut with
    | .ret retVal m' =>
        ∃ (k : Nat) (a' : A64.State),
          A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 (.ret a') ∧
          ExitAt rr M f L c a0 retVal m' a'
    | .trap kind site m' =>
        ∃ (k : Nat) (aTerm : A64Term),
          A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 aTerm ∧
          TrapRel tenv L c a0 kind site m' aTerm
    | .wrong _ => True := by
  by_cases hw : ∃ w, endOut = .wrong w
  · obtain ⟨w, rfl⟩ := hw; trivial
  have hnotWrong : ∀ w, ¬ Ir.End.wrong w = endOut := fun w h => hw ⟨w, h.symm⟩
  obtain ⟨cuts, setup, known, hrr, hstart, hblock⟩ := checkClosedAt_blocks (W := W) hCheck hfm hEntry
  have hend : ∀ (j k : Nat) (a : A64.State),
      BlockStepRes W M f L c tenv cuts setup known a0 (.fin j) (· = endOut) k a →
      match endOut with
      | .ret retVal m' =>
          ∃ (k : Nat) (a' : A64.State),
            A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a (.ret a') ∧
            ExitAt rr M f L c a0 retVal m' a'
      | .trap kind site m' =>
          ∃ (k : Nat) (aTerm : A64Term),
            A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a aTerm ∧
            TrapRel tenv L c a0 kind site m' aTerm
      | .wrong _ => True := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro k a h
      cases h with
      | ret retVal m' a' he hst hexit => subst he; exact ⟨k, a', hst, hrr ▸ hexit⟩
      | trap kind site m' aTerm he hst htrap => subst he; exact ⟨k, aTerm, hst, htrap⟩
      | jump cs' irEnv' m' a' n' hmem hno hlt hst hcut hruns hknown =>
        obtain ⟨j', rfl, hj⟩ := RunLen.lt_fin hlt
        obtain ⟨k', _, hres⟩ := hblock (· = endOut) hnotWrong _ cs' irEnv' m' a' hmem hno hcut hruns hknown
        exact ih j' hj _ _ (hres.prepend hst)
  obtain ⟨n, hn⟩ := irEndsInit_to_N hIr
  obtain ⟨k, _, hres⟩ := hstart (· = endOut) (.fin n) hnotWrong hn
  cases endOut <;> exact hend n k a0 hres

theorem checkClosed_sound
    {cfg : CheckConfig} {M : Ir.Module} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {L : Layout} {W : Ir.World} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    {endOut : Ir.End}
    (hCheck : checkClosed cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode)
    (hEntry : EntryRel M f L c args m0 a0)
    (hIr : IrEndsInit W M (initLeafIrState M f args m0) endOut) :
    match endOut with
    | .ret retVal m' =>
        ∃ (k : Nat) (a' : A64.State),
          A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 (.ret a') ∧
          ExitRel M f L c a0 retVal m' a'
    | .trap kind site m' =>
        ∃ (k : Nat) (aTerm : A64Term),
          A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 aTerm ∧
          TrapRel tenv L c a0 kind site m' aTerm
    | .wrong _ => True :=
  checkClosedAt_sound hCheck hfm hEntry hIr

theorem checkLeaf_sound
    {cfg : CheckConfig} {M : Ir.Module} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {L : Layout} {W : Ir.World} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    {endOut : Ir.End}
    (hCheck : checkLeaf cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode)
    (hEntry : EntryRel M f L c args m0 a0)
    (hIr : IrEndsInit W M (initLeafIrState M f args m0) endOut) :
    match endOut with
    | .ret retVal m' =>
        ∃ (k : Nat) (a' : A64.State),
          A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 (.ret a') ∧
          ExitRel M f L c a0 retVal m' a'
    | .trap kind site m' =>
        ∃ (k : Nat) (aTerm : A64Term),
          A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 aTerm ∧
          TrapRel tenv L c a0 kind site m' aTerm
    | .wrong _ => True := by
  obtain ⟨M', hM, hck⟩ := accepted_closed hCheck
  have C := close_same hM
  have h := checkClosed_sound hck hfm (closed_entry C hEntry) ((close_goal W M M' f hM).ends args m0 endOut hIr)
  cases endOut with
  | ret v m => obtain ⟨k, a', hs, he⟩ := h; exact ⟨k, a', hs, closed_exit C he⟩
  | trap kind site m => exact h
  | wrong w => trivial

theorem checkLeaf_sound_frameless
    {cfg : CheckConfig} {M : Ir.Module} {c : Code}
    {tenv : TrapEnv} {f : Ir.FnId}
    {L : Layout} {W : Ir.World} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    {endOut : Ir.End}
    (hCheck : checkLeaf cfg M c (FnHint.empty 0) tenv f = .ok ())
    (hfm : L.frameMode = .frameless)
    (hEntry : EntryRel M f L c args m0 a0)
    (hIr : IrEndsInit W M (initLeafIrState M f args m0) endOut) :
    match endOut with
    | .ret retVal m' =>
        ∃ (k : Nat) (a' : A64.State),
          A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 (.ret a') ∧
          ExitRel M f L c a0 retVal m' a'
    | .trap kind site m' =>
        ∃ (k : Nat) (aTerm : A64Term),
          A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 aTerm ∧
          TrapRel tenv L c a0 kind site m' aTerm
    | .wrong _ => True :=
  A64Leaf.checkLeaf_sound hCheck hfm hEntry hIr

theorem both_ok {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkBoth cfg M c hint tenv f = .ok ()) :
    ∃ hint' : FnHint, hint'.frameMode = hint.frameMode ∧ checkLeaf cfg M c hint' tenv f = .ok () := by
  unfold checkBoth at h
  split at h
  · cases h
  · split at h
    · rename_i hk; exact ⟨hint, rfl, hk⟩
    · split at h
      · split at h
        · rename_i hk; exact ⟨followHint M c tenv f hint, rfl, hk⟩
        · cases h
      · cases h

end A64Leaf
