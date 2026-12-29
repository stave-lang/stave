import A64Leaf.WholeSound

set_option autoImplicit false

namespace A64Leaf

theorem resolveCuts_head {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} {fm : FrameMode} {cuts : List CutSpec} {blocks : Array Ir.Block}
    (hres : resolveCuts M c hint tenv f = .ok (fm, cuts))
    (hbody : M.body? f = some blocks) :
    ∃ (hd : Ir.Head) (b0 : Ir.Block),
      M.head? f = some hd ∧ blocks[0]? = some b0 ∧ hd.variadic = false ∧ hd.altstack = false ∧ hd.hasBody = true ∧
      b0.params.map Prod.snd = hd.params ∧ Ir.slotLays M.tab.types b0 = [] ∧ hd.params.length ≤ 9 + hint.frameMode.holes.length ∧
      (∀ t ∈ hd.params, isScalarTy M.tab.types t = true) ∧
      (∀ t, hd.ret = some t → isScalarTy M.tab.types t = true) ∧
      (hint.frameless = false → hint.frame.locals % 16 = 0 ∧ hint.frame.locals ≤ 2 ^ 30) := by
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
    have hlim := argLimit_le hint
    by_cases h5 : hd.params.length > argLimit hint
    · rw [ite_eq_left h5] at hres; cases hres
    rw [ite_eq_right h5] at hres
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
        have hres1 := hcombine hres; clear hcombine hres
        rw [hblocks0] at hres1; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hres1
        have hres2p := hres_ok hres1; clear hres1
        have hb0eq : b0.params.map Prod.snd = hd.params := by
          have hbf := hres2p.1
          cases h : (b0.params.map Prod.snd == hd.params)
          · simp only [bne, h, Bool.not_false] at hbf; cases hbf
          · exact eq_of_beq h
        have hres2 := hres2p.2; clear hres2p
        have hslots := (hres_ok hres2).1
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
        refine ⟨hd, b0, rfl, rfl, by simpa using h2, by simpa using h3, by simpa using h4, hb0eq, ?_, by omega, ?_, ?_, ?_⟩
        · cases hs : Ir.slotLays M.tab.types b0 with
          | nil => rfl
          | cons _ _ => rw [hs] at hslots; cases hslots
        · have h6' : hd.params.all (isScalarTy M.tab.types) = true := by simpa using h6
          exact fun t ht => List.all_eq_true.mp h6' t ht
        · intro t ht
          rw [ht] at hret_res
          dsimp only at hret_res
          cases hsc : isScalarTy M.tab.types t with
          | true => rfl
          | false => rw [hsc] at hret_res; cases hret_res
        · intro hfl
          rw [hfl] at hres
          simp only [Bool.false_eq_true, ite_false] at hres
          by_cases hl : (hint.frame.locals % 16 != 0) = true
          · rw [ite_eq_left hl] at hres; cases hres
          rw [ite_eq_right hl] at hres
          by_cases hm : hint.frame.locals > 2 ^ 30
          · rw [ite_eq_left hm] at hres; cases hres
          exact ⟨by simpa using hl, by omega⟩

def zeroVal (T : Ir.Types) (t : Ir.Ty) : Ir.Val :=
  match T.key t with
  | .bool => .bool false
  | .ref _ _ | .ptr _ _ => .addr 0#64
  | _ => .int 0

theorem zeroVal_rep {T : Ir.Types} {t : Ir.Ty} (h : isScalarTy T t = true) : ValRep T t (zeroVal T t) 0#64 := by
  unfold isScalarTy at h
  unfold ValRep zeroVal
  cases hk : T.key t <;> rw [hk] at h <;> dsimp only at h ⊢ <;> try (cases h; done)
  case int s bw => exact ⟨by cases s <;> cases bw <;> decide, by decide⟩
  case bool => rfl
  case char => decide
  case ref _ _ => exact ⟨by simpa using h, rfl⟩
  case ptr _ _ => exact ⟨by simpa using h, rfl⟩

def quiet (c : Code) (lr sp : BitVec 64) : A64.State where
  gprs := fun i => if i.val = 30 then lr else 0#64
  sp := sp
  pc := c.base
  nzcv := A64.Nzcv.zero
  mem := fun a => some ((c.readU8 a).getD 0#8)
  sysregs := fun _ => 0#64

def noMem : Ir.Mem where
  bytes := ∅
  live := []
  thread := 0#64

def quietLayout (t : String) (c : Code) (sp : BitVec 64) (fm : FrameMode) : Layout where
  codeSpan := ⟨c.base, c.size, []⟩
  frameSpan := ⟨sp - BitVec.ofNat 64 fm.totalSize, fm.totalSize, fm.holes⟩
  guardSpan := ⟨0#64, 0, []⟩
  entrySp := sp
  frameMode := fm
  x28 := if inX28 t then some 0#64 else none

theorem checkClosed_entry_exists
    {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (hCheck : checkClosed cfg M c hint tenv f = .ok ())
    (hbase : c.base.toNat % 4 = 0) (hfits : c.base.toNat + c.size ≤ 2 ^ 64)
    (hclean : hint.frame.holes = []) {lr sp : BitVec 64} (hlr : c.inBounds lr 1 = false) (hsp : sp.toNat % 16 = 0)
    (hroom : hint.frameMode.totalSize ≤ sp.toNat)
    (hapart : sp.toNat ≤ c.base.toNat ∨ c.base.toNat + c.size + hint.frameMode.totalSize ≤ sp.toNat) :
    ∃ args : List Ir.Val, EntryRel M f (quietLayout M.tab.target c sp hint.frameMode) c args noMem (quiet c lr sp) := by
  obtain ⟨blocks, fm, cuts, hbody, hres⟩ : ∃ blocks fm cuts, M.body? f = some blocks ∧ resolveCuts M c hint tenv f = .ok (fm, cuts) := by
    unfold checkClosed checkClosedAt at hCheck
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hCheck
    cases hres : resolveCuts M c hint tenv f with
    | error e => rw [hres] at hCheck; cases hCheck
    | ok pair =>
      rw [hres] at hCheck; dsimp only at hCheck
      cases hbody : M.body? f with
      | none => rw [hbody] at hCheck; cases hCheck
      | some blocks => exact ⟨blocks, pair.1, pair.2, rfl, rfl⟩
  obtain ⟨hd, b0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := resolveCuts_head hres hbody
  have hblock : M.block? f 0 = some b0 := by
    unfold Ir.Module.block?
    rw [hbody]
    exact h2
  have hnone : hint.frameMode.holes = [] := by
    unfold FnHint.frameMode
    split
    · rfl
    · exact hclean
  have hreg : ∀ k : Nat, k < 9 → readReg (quiet c lr sp) (BitVec.ofNat 5 k) = 0#64 := by
    intro k hk
    have hn : (BitVec.ofNat 5 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    unfold readReg A64.State.readGpr
    rw [dite_eq_left (by omega)]
    show A64.State.maskWidth .x (if (BitVec.ofNat 5 k).toNat = 30 then lr else 0#64) = 0#64
    rw [ite_eq_right (by omega)]
    rfl
  have hsz : (sp - BitVec.ofNat 64 hint.frameMode.totalSize).toNat = sp.toNat - hint.frameMode.totalSize := by
    have := sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hz : ∀ s : Span, s.disjoint ⟨0#64, 0, []⟩ = true := by
    intro s
    unfold Span.disjoint
    simp
  have hfm : hint.frameMode.totalSize % 16 = 0 ∧ match hint.frameMode with
      | .frameless => hint.frameMode.totalSize = 0
      | .leafFrame l hls => l % 16 = 0 ∧ l ≤ 2 ^ 30 ∧ hint.frameMode.totalSize = 16 + l := by
    unfold FnHint.frameMode
    cases hfl : hint.frameless with
    | true => exact ⟨rfl, rfl⟩
    | false =>
      obtain ⟨g1, g2⟩ := h11 hfl
      exact ⟨by show (16 + hint.frame.locals) % 16 = 0; omega, g1, g2, rfl⟩
  refine ⟨hd.params.map (zeroVal M.tab.types), hd, b0, h1, hblock, h3, h4, h5, h6, h7, (List.length_map ..).symm, h8, h9, h10,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · exact hlr
  · refine ⟨List.Pairwise.nil, fun _ h => (by cases h), fun a b h => ?_⟩
    unfold Ir.Mem.byte noMem at h
    simp only [Ir.Bytes.getElem?_empty] at h
    cases h
  · refine ⟨rfl, hbase, decide_eq_true hfits, ?_, rfl, ?_, hz _, hz _, hsp, hfm.1, ?_⟩
    · refine decide_eq_true ?_
      show (sp - BitVec.ofNat 64 hint.frameMode.totalSize).toNat + hint.frameMode.totalSize ≤ 2 ^ 64
      have := sp.isLt
      omega
    · unfold quietLayout Span.disjoint
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      rw [hsz]
      omega
    · obtain ⟨_, hm⟩ := hfm
      unfold quietLayout
      dsimp only
      cases hmode : hint.frameMode with
      | frameless => rfl
      | leafFrame l hls =>
        rw [hmode] at hm hsz hroom
        obtain ⟨g1, g2, g3⟩ := hm
        dsimp only
        rw [hsz, g3]
        rw [g3] at hroom
        refine ⟨g1, g2, rfl, by omega, by omega, rfl, fun h hh => ?_⟩
        have hn : hls = [] := by
          rw [← hnone, hmode]
          rfl
        rw [hn] at hh
        cases hh
  · refine ⟨?_, fun r hr => ?_⟩
    · unfold Layout.home quietLayout
      cases inX28 M.tab.target <;> rfl
    · cases hr
  · intro i hi
    show some ((c.readU8 _).getD 0#8) = _
    have hn : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    unfold Code.readU8
    unfold Code.size at hi
    rw [dite_eq_left ⟨by omega, by omega⟩]
    rfl
  · intro r hr
    cases hr
  · refine ⟨⟨fun i _ => ⟨_, rfl⟩, fun _ => rfl⟩, ?_⟩
    show (if inX28 M.tab.target then some 0#64 else none) = seatOf M.tab.target _
    unfold seatOf
    cases inX28 M.tab.target <;> rfl
  · intro r hr
    cases hr
  · intro k t v ht hv
    rw [List.getElem?_map, ht] at hv
    cases hv
    have hk : k < hd.params.length := (List.getElem?_eq_some_iff.mp ht).1
    rw [hnone] at h8
    rw [show (quietLayout M.tab.target c sp hint.frameMode).argWord (quiet c lr sp) hd.params.length k = readReg (quiet c lr sp) (BitVec.ofNat 5 k) from
      argWord_plain hnone _ _ _, hreg k (by simp only [List.length_nil] at h8; omega)]
    exact zeroVal_rep (h9 t (List.mem_of_getElem? ht))

theorem checkLeaf_entry_exists
    {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (hCheck : checkLeaf cfg M c hint tenv f = .ok ())
    (hbase : c.base.toNat % 4 = 0) (hfits : c.base.toNat + c.size ≤ 2 ^ 64)
    {lr sp : BitVec 64} (hlr : c.inBounds lr 1 = false) (hsp : sp.toNat % 16 = 0)
    (hroom : hint.frameMode.totalSize ≤ sp.toNat)
    (hapart : sp.toNat ≤ c.base.toNat ∨ c.base.toNat + c.size + hint.frameMode.totalSize ≤ sp.toNat) :
    ∃ args : List Ir.Val, EntryRel M f (quietLayout M.tab.target c sp hint.frameMode) c args noMem (quiet c lr sp) := by
  obtain ⟨M', hM, hck⟩ := accepted_closed hCheck
  obtain ⟨args, h⟩ := checkClosed_entry_exists hck hbase hfits (accepted_clean hCheck) hlr hsp hroom hapart
  exact ⟨args, open_entry (close_same hM) (by rw [← (close_same hM).tab]; exact h)⟩

theorem closed_deep {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkClosed cfg M c hint tenv f = .ok ()) (hd : 4096 < hint.frameMode.locals) :
    ∃ e, Descend.follow c c.base (Descend.Asm.frame hint.frameMode.locals) = some e := by
  unfold checkClosed checkClosedAt at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hres : resolveCuts M c hint tenv f with
  | error e => rw [hres] at h; cases h
  | ok pair =>
    obtain ⟨fm, cuts⟩ := pair
    rw [hres] at h
    dsimp only at h
    cases hbody : M.body? f with
    | none => rw [hbody] at h; cases h
    | some blocks =>
      rw [hbody] at h
      dsimp only at h
      have hfm := (resolveCuts_ok_spec hres hbody).1
      subst hfm
      split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · rename_i pc hpro
            unfold checkPrologue at hpro
            rw [ite_eq_left hd] at hpro
            split at hpro
            case isFalse => cases hpro
            unfold checkDeep at hpro
            split at hpro
            · cases hpro
            · rename_i e he
              exact ⟨e, he⟩
        · cases h

theorem accepted_deep {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkLeaf cfg M c hint tenv f = .ok ()) (hd : 4096 < hint.frameMode.locals) :
    ∃ e, Descend.follow c c.base (Descend.Asm.frame hint.frameMode.locals) = some e := by
  obtain ⟨_, _, hck⟩ := accepted_closed h
  exact closed_deep hck hd

end A64Leaf
