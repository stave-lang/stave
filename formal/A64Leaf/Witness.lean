import A64Leaf.WholeSound

set_option autoImplicit false

namespace A64Leaf

private def encodeWitnessBytes (words : List (BitVec 32)) : ByteArray :=
  ByteArray.mk (words.flatMap (fun w =>
    [UInt8.ofNat (w.toNat % 256),
     UInt8.ofNat ((w.toNat / 256) % 256),
     UInt8.ofNat ((w.toNat / 65536) % 256),
     UInt8.ofNat ((w.toNat / 16777216) % 256)])).toArray

private theorem empty_mem_ok_w : Ir.Mem.empty.Ok :=
  ⟨List.Pairwise.nil, (fun _ h => nomatch h),
   (fun _ _ h => by simp [Ir.Mem.empty, Ir.Mem.byte] at h)⟩

private def mkU64Types : Ir.Types where
  keys := #[.int false .w64, .bool]
  shapes := #[none, none]
  lays := #[⟨8, 8, []⟩, ⟨1, 1, []⟩]

private def mkCompressBoundModule : Ir.Module where
  tab := {
    target := "aarch64-none"
    release := true
    types := mkU64Types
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
      path := "compress_bound_u64"
      gargs := []
      params := [0]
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
      params := [(0, 0)]
      insts := #[
        { res := some 1
          op := .total .shrWrap
          ty := some 0
          tys := [some 0, some 0]
          args := [.val 0, .int 8 (some 0)]
          site := none },
        { res := some 2
          op := .total .addWrap
          ty := some 0
          tys := [some 0, some 0]
          args := [.val 0, .val 1]
          site := none },
        { res := some 3
          op := .total .addWrap
          ty := some 0
          tys := [some 0, some 0]
          args := [.val 2, .int 64 (some 0)]
          site := none }
      ]
      term := .ret (some (.val 3))
    }]
  }]

def compressBoundCode : Code where
  base := 0x1000#64
  bytes := encodeWitnessBytes [0xd280_0101#32, 0x9ac1_2401#32, 0x8b01_0000#32, 0x9101_0000#32, 0xd65f_03c0#32]

def compressBoundBadCode : Code where
  base := 0x1000#64
  bytes := encodeWitnessBytes [0xd280_00e1#32, 0x9ac1_2401#32, 0x8b01_0000#32, 0x9101_0000#32, 0xd65f_03c0#32]

def compressBoundLayout : Layout where
  codeSpan := ⟨0x1000#64, 20, []⟩
  frameSpan := ⟨0x2000#64, 0, []⟩
  guardSpan := ⟨0x3000#64, 4096, []⟩
  entrySp := 0x4000#64
  frameMode := .frameless

private def emptyWorld : Ir.World where
  fnAddr := fun _ => 0#64
  fnAt := fun _ => none
  strAddr := fun _ => 0#64
  staticAddr := fun _ => 0#64
  table := fun _ => 0#64
  pure := fun _ _ _ _ => 0
  trap := fun _ _ _ => none
  other := fun _ _ _ _ => 0
  outside := fun _ _ _ _ _ _ => False
  less := fun h => False.elim h
  slots := fun h => False.elim h
  ok := fun h => False.elim h

private def zeroChoice : Ir.Choice where
  overflow := false
  slots := []
  fill := fun _ => 0

def compressBoundInitState : A64.State where
  gprs := fun i => if i.val = 0 then 512#64 else if i.val = 30 then 0x5000#64 else 0#64
  sp := 0x4000#64
  pc := 0x1000#64
  nzcv := A64.Nzcv.zero
  mem := fun a => compressBoundCode.readU8 a
  sysregs := fun _ => 0#64

theorem witness_compress_bound_u64_checks :
    checkLeaf {} mkCompressBoundModule compressBoundCode (FnHint.empty 0) TrapEnv.bytesOnly 0 = .ok () := by
  have h : (checkLeaf {} mkCompressBoundModule compressBoundCode (FnHint.empty 0) TrapEnv.bytesOnly 0).isOk = true := by
    decide +kernel
  cases hc : checkLeaf {} mkCompressBoundModule compressBoundCode (FnHint.empty 0) TrapEnv.bytesOnly 0 with
  | error e => rw [hc] at h; cases h
  | ok u => cases u; rfl

theorem witness_compress_bound_u64_bad_shift_refused :
    (checkLeaf {} mkCompressBoundModule compressBoundBadCode (FnHint.empty 0) TrapEnv.bytesOnly 0).isOk = false := by
  decide +kernel

theorem witness_compress_bound_u64_entry :
    EntryRel mkCompressBoundModule 0 compressBoundLayout compressBoundCode [.int 512] Ir.Mem.empty compressBoundInitState := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_, by decide, empty_mem_ok_w, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; rfl
  · intro t ht
    simp only [Option.some.injEq] at ht
    subst ht; rfl
  · exact ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
  · exact ⟨rfl, fun _ h => nomatch h⟩
  · intro _ _; rfl
  · intro _ h; nomatch h
  · exact .plain ⟨fun _ hi => by simp [compressBoundLayout] at hi, fun _ => rfl⟩ rfl (by decide +kernel)
  · intro _ h; nomatch h
  · intro k t v ht hv
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hv
      subst ht; subst hv
      exact ⟨by decide, rfl⟩
    | succ k => simp at ht

private theorem irEndsInit_fin {W : Ir.World} {M : Ir.Module} {s : Ir.State} {e : Ir.End}
    (hall : AllLoadedBytesInit M s) (hfin : Ir.step W.toFixed M zeroChoice s = .fin e) :
    IrEndsInit W M s e :=
  ⟨s, zeroChoice, .here s, hall, hfin⟩

private theorem irEndsInit_step {W : Ir.World} {M : Ir.Module} {s s' : Ir.State} {e : Ir.End}
    (hall : AllLoadedBytesInit M s) (hstep : Ir.step W.toFixed M zeroChoice s = .next s')
    (hrest : IrEndsInit W M s' e) : IrEndsInit W M s e := by
  obtain ⟨sf, cf, hruns, hallf, hfin⟩ := hrest
  exact ⟨sf, cf, .more ⟨hall, zeroChoice, hstep⟩ hruns, hallf, hfin⟩

private def irRunSteps (M : Ir.Module) : Nat → Ir.State → Option Ir.State
  | 0, s => some s
  | n + 1, s =>
      match Ir.step emptyWorld.toFixed M zeroChoice s with
      | .next s' => irRunSteps M n s'
      | _ => none

private def irNoLoads (M : Ir.Module) (s : Ir.State) : Bool :=
  match s.frames with
  | fr :: _ =>
      match M.block? fr.fn fr.blk with
      | some b =>
          match b.insts[fr.pos]? with
          | some i => i.op != .load && i.op != .threadBlock
          | none => true
      | none => true
  | [] => true

private theorem allLoadedBytesInit_of_noLoads {M : Ir.Module} {s : Ir.State}
    (h : irNoLoads M s = true) : AllLoadedBytesInit M s := by
  unfold irNoLoads at h
  unfold AllLoadedBytesInit
  cases hf : s.frames with
  | nil => simp
  | cons fr _ =>
    rw [hf] at h
    dsimp only at h
    cases hb : M.block? fr.fn fr.blk with
    | none => simp [hb]
    | some b =>
      rw [hb] at h
      dsimp only at h
      cases hi : b.insts[fr.pos]? with
      | none => simp [hb, hi]
      | some i =>
        rw [hi] at h
        dsimp only at h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        simp [hb, hi, h.1, h.2]

private def irRunAndRet (M : Ir.Module) (n : Nat) (s : Ir.State) (v : Int) : Bool :=
  match irRunSteps M n s with
  | some sf =>
      irNoLoads M sf &&
      match Ir.step emptyWorld.toFixed M zeroChoice sf with
      | .fin (.ret (some (.int w)) _) => w == v
      | _ => false
  | none => false

private def irRunAllNoLoads (M : Ir.Module) : Nat → Ir.State → Bool
  | 0, _ => true
  | n + 1, s =>
      irNoLoads M s &&
      match Ir.step emptyWorld.toFixed M zeroChoice s with
      | .next s' => irRunAllNoLoads M n s'
      | _ => false

private def irEndsRetCheck (M : Ir.Module) (n : Nat) (s : Ir.State) (v : Int) : Bool :=
  irRunAllNoLoads M n s && irRunAndRet M n s v

private theorem irRunSteps_mem_eq {M : Ir.Module}
    (hmem_step : ∀ s s', (∀ fr ∈ s.frames, fr.slots = []) → Ir.step emptyWorld.toFixed M zeroChoice s = .next s' →
      s'.mem = s.mem ∧ ∀ fr ∈ s'.frames, fr.slots = []) :
    ∀ k s0 sf, (∀ fr ∈ s0.frames, fr.slots = []) → irRunSteps M k s0 = some sf →
      sf.mem = s0.mem ∧ ∀ fr ∈ sf.frames, fr.slots = []
  | 0, s0, sf, hsl, hr => by simp only [irRunSteps, Option.some.injEq] at hr; subst hr; exact ⟨rfl, hsl⟩
  | j + 1, s0, sf, hsl, hr => by
    unfold irRunSteps at hr
    cases hst : Ir.step emptyWorld.toFixed M zeroChoice s0 with
    | next s1 =>
      rw [hst] at hr
      obtain ⟨hm1, hsl1⟩ := hmem_step s0 s1 hsl hst
      obtain ⟨hm2, hsl2⟩ := irRunSteps_mem_eq hmem_step j s1 sf hsl1 hr
      exact ⟨hm2.trans hm1, hsl2⟩
    | ask _ _ _ => rw [hst] at hr; cases hr
    | fin _ => rw [hst] at hr; cases hr
    | noChoice => rw [hst] at hr; cases hr

private theorem irNoMem_ret_eq {M : Ir.Module} {n : Nat} {s : Ir.State} {v : Int}
    (hmem_next : ∀ st st', (∀ fr ∈ st.frames, fr.slots = []) → Ir.step emptyWorld.toFixed M zeroChoice st = .next st' →
      st'.mem = st.mem ∧ ∀ fr ∈ st'.frames, fr.slots = [])
    (hmem_fin : ∀ st e m, (∀ fr ∈ st.frames, fr.slots = []) → Ir.step emptyWorld.toFixed M zeroChoice st = .fin (.ret e m) → m = st.mem)
    (hslots : ∀ fr ∈ s.frames, fr.slots = [])
    (hck : irEndsRetCheck M n s v = true) :
    IrEndsInit emptyWorld M s (.ret (some (.int v)) s.mem) := by
  unfold irEndsRetCheck at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨hnl, hret⟩ := hck
  unfold irRunAndRet at hret
  cases hr : irRunSteps M n s with
  | none => rw [hr] at hret; cases hret
  | some sf =>
    rw [hr] at hret
    simp only [Bool.and_eq_true] at hret
    obtain ⟨hsm, hsl_f⟩ := irRunSteps_mem_eq hmem_next n s sf hslots hr
    have hruns : ∀ (k : Nat) (s0 sf0 : Ir.State),
        irRunAllNoLoads M k s0 = true → irRunSteps M k s0 = some sf0 → IrRunsInit emptyWorld M s0 sf0 := by
      intro k; induction k with
      | zero => intro s0 sf0 _ h; simp only [irRunSteps, Option.some.injEq] at h; subst h; exact .here s0
      | succ j ih =>
        intro s0 sf0 ha h
        unfold irRunAllNoLoads at ha; unfold irRunSteps at h; simp only [Bool.and_eq_true] at ha
        cases hst : Ir.step emptyWorld.toFixed M zeroChoice s0 with
        | next s1 => rw [hst] at ha h; exact .more ⟨allLoadedBytesInit_of_noLoads ha.1, zeroChoice, hst⟩ (ih s1 sf0 ha.2 h)
        | ask _ _ _ => rw [hst] at h; cases h
        | fin _ => rw [hst] at h; cases h
        | noChoice => rw [hst] at h; cases h
    cases hst : Ir.step emptyWorld.toFixed M zeroChoice sf with
    | fin e =>
      rw [hst] at hret
      cases e with
      | ret ov m =>
        cases ov with
        | none => cases hret.2
        | some vv =>
          cases vv <;> simp only [beq_iff_eq] at hret
          case int w =>
            have hm : m = s.mem := (hmem_fin sf (some (.int w)) m hsl_f hst).trans hsm
            have hw : w = v := hret.2
            subst hm; subst hw
            exact ⟨sf, zeroChoice, hruns n s sf hnl hr, allLoadedBytesInit_of_noLoads hret.1, hst⟩
          all_goals cases hret.2
      | trap _ _ _ => cases hret.2
      | wrong _ => cases hret.2
    | next _ => rw [hst] at hret; cases hret.2
    | ask _ _ _ => rw [hst] at hret; cases hret.2
    | noChoice => rw [hst] at hret; cases hret.2

private theorem ir_step_mem_eq_of_pure {M : Ir.Module}
    (hpure : ∀ fn blk b i, M.block? fn blk = some b → i ∈ b.insts.toList →
      ∃ op, i.op = .total op ∧
        M.tab.types.param (.total op) (i.ty.getD 0)
          (i.tys.map fun u => match u with | some u => M.tab.types.key u | none => .int true .w64) = false) :
    (∀ st st', (∀ fr ∈ st.frames, fr.slots = []) → Ir.step emptyWorld.toFixed M zeroChoice st = .next st' →
      st'.mem = st.mem ∧ ∀ fr ∈ st'.frames, fr.slots = []) ∧
    (∀ st e m, (∀ fr ∈ st.frames, fr.slots = []) → Ir.step emptyWorld.toFixed M zeroChoice st = .fin (.ret e m) → m = st.mem) := by
  have hnext : ∀ st st', (∀ fr ∈ st.frames, fr.slots = []) → Ir.step emptyWorld.toFixed M zeroChoice st = .next st' →
      st'.mem = st.mem ∧ ∀ fr ∈ st'.frames, fr.slots = [] := by
    intro st st' hsl hst
    unfold Ir.step at hst
    cases hf : st.frames with
    | nil => simp [hf] at hst
    | cons fr rest =>
      have hfr_sl : fr.slots = [] := hsl fr (by rw [hf]; exact List.mem_cons_self)
      have hrest_sl : ∀ g ∈ rest, g.slots = [] := fun g hg => hsl g (by rw [hf]; exact List.mem_cons_of_mem _ hg)
      simp only [hf] at hst
      cases hb : M.block? fr.fn fr.blk with
      | none => simp [hb] at hst
      | some b =>
        simp only [hb] at hst
        cases hi : b.insts[fr.pos]? with
        | some i =>
          simp only [hi] at hst
          obtain ⟨op, hop, hnp⟩ := hpure fr.fn fr.blk b i hb (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi))
          simp only [Ir.stepInst, hop, reduceCtorEq, ↓reduceIte, Ir.act] at hst
          split at hst
          · rename_i ht; exact absurd (hnp.symm.trans ht) (by decide)
          · simp only [Ir.stepAct, Ir.Out.next.injEq] at hst
            subst hst
            refine ⟨rfl, ?_⟩
            intro g hg; simp only [List.mem_cons] at hg
            rcases hg with rfl | hgr
            · exact hfr_sl
            · exact hrest_sl g hgr
        | none =>
          simp only [hi] at hst
          cases ht : b.term with
          | br t =>
            simp only [ht, Ir.stepTerm, Ir.jump] at hst
            split at hst; · cases hst
            cases hst; refine ⟨rfl, ?_⟩
            intro g hg; simp only [List.mem_cons] at hg
            rcases hg with rfl | hgr
            · exact hfr_sl
            · exact hrest_sl g hgr
          | cbr c t f =>
            simp only [ht, Ir.stepTerm, Ir.jump] at hst
            split at hst; · cases hst
            cases hst; refine ⟨rfl, ?_⟩
            intro g hg; simp only [List.mem_cons] at hg
            rcases hg with rfl | hgr
            · exact hfr_sl
            · exact hrest_sl g hgr
          | switch c cs d =>
            simp only [ht, Ir.stepTerm, Ir.jump] at hst
            split at hst; · cases hst
            cases hst; refine ⟨rfl, ?_⟩
            intro g hg; simp only [List.mem_cons] at hg
            rcases hg with rfl | hgr
            · exact hfr_sl
            · exact hrest_sl g hgr
          | ret o =>
            have hcl : st.mem.close fr.slots = st.mem := by rw [hfr_sl]; cases st.mem; simp [Ir.Mem.close]
            simp only [ht, Ir.stepTerm, hcl] at hst
            cases rest with
            | nil => cases hst
            | cons g tl =>
              cases hst; refine ⟨rfl, ?_⟩
              intro h hh; simp only [List.mem_cons] at hh
              rcases hh with rfl | htl
              · exact hrest_sl g List.mem_cons_self
              · exact hrest_sl h (List.mem_cons_of_mem _ htl)
          | unreachable => simp only [ht, Ir.stepTerm] at hst; cases hst
  have hfin : ∀ st e m, (∀ fr ∈ st.frames, fr.slots = []) → Ir.step emptyWorld.toFixed M zeroChoice st = .fin (.ret e m) → m = st.mem := by
    intro st e m hsl hst
    unfold Ir.step at hst
    cases hf : st.frames with
    | nil => simp [hf] at hst
    | cons fr rest =>
      have hfr_sl : fr.slots = [] := hsl fr (by rw [hf]; exact List.mem_cons_self)
      simp only [hf] at hst
      cases hb : M.block? fr.fn fr.blk with
      | none => simp [hb] at hst
      | some b =>
        simp only [hb] at hst
        cases hi : b.insts[fr.pos]? with
        | some i =>
          simp only [hi] at hst
          obtain ⟨op, hop, hnp⟩ := hpure fr.fn fr.blk b i hb (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi))
          simp only [Ir.stepInst, hop, reduceCtorEq, ↓reduceIte, Ir.act] at hst
          split at hst
          · rename_i ht; exact absurd (hnp.symm.trans ht) (by decide)
          · simp only [Ir.stepAct] at hst
            cases hst
        | none =>
          simp only [hi] at hst
          cases ht : b.term with
          | br t => simp only [ht, Ir.stepTerm, Ir.jump] at hst; split at hst <;> cases hst
          | cbr c t f => simp only [ht, Ir.stepTerm, Ir.jump] at hst; split at hst <;> cases hst
          | switch c cs d => simp only [ht, Ir.stepTerm, Ir.jump] at hst; split at hst <;> cases hst
          | ret o =>
            have hcl : st.mem.close fr.slots = st.mem := by rw [hfr_sl]; cases st.mem; simp [Ir.Mem.close]
            simp only [ht, Ir.stepTerm, hcl] at hst
            cases rest with
            | nil => simp only [Ir.Out.fin.injEq, Ir.End.ret.injEq] at hst; exact hst.2.symm
            | cons _ _ => cases hst
          | unreachable => simp only [ht, Ir.stepTerm] at hst; cases hst
  exact ⟨hnext, hfin⟩

private theorem witness_cb_pure :
    ∀ fn blk b i, mkCompressBoundModule.block? fn blk = some b → i ∈ b.insts.toList →
      ∃ op, i.op = .total op ∧
        mkCompressBoundModule.tab.types.param (.total op) (i.ty.getD 0)
          (i.tys.map fun u => match u with | some u => mkCompressBoundModule.tab.types.key u | none => .int true .w64) = false := by
  intro fn blk b i hb hi
  cases fn with
  | succ _ =>
    change none = some b at hb
    cases hb
  | zero =>
    cases blk with
    | succ _ =>
      change none = some b at hb
      cases hb
    | zero =>
      simp only [mkCompressBoundModule, Ir.Module.block?, Ir.Module.body?] at hb
      change some _ = some b at hb
      cases hb
      change i ∈ [_, _, _] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨.shrWrap, rfl, rfl⟩
      · exact ⟨.addWrap, rfl, rfl⟩
      · exact ⟨.addWrap, rfl, rfl⟩

theorem witness_compress_bound_u64_ir :
    IrEndsInit emptyWorld mkCompressBoundModule
      (initLeafIrState mkCompressBoundModule 0 [.int 512] Ir.Mem.empty)
      (.ret (some (.int 578)) Ir.Mem.empty) :=
  irNoMem_ret_eq (n := 3) (ir_step_mem_eq_of_pure witness_cb_pure).1 (ir_step_mem_eq_of_pure witness_cb_pure).2
    (fun fr hfr => by
      change fr ∈ [_] at hfr
      simp only [List.mem_singleton] at hfr
      subst hfr; rfl)
    (by decide +kernel)

theorem witness_compress_bound_u64_sound :
    ∃ (k : Nat) (a' : A64.State),
      A64StepsToTerm compressBoundCode TrapEnv.bytesOnly (readReg compressBoundInitState A64.Reg.lr)
        k compressBoundInitState (.ret a') ∧
      ExitRel mkCompressBoundModule 0 compressBoundLayout compressBoundCode
        compressBoundInitState (some (.int 578)) Ir.Mem.empty a' :=
  A64Leaf.checkLeaf_sound_frameless
    witness_compress_bound_u64_checks
    rfl
    witness_compress_bound_u64_entry
    witness_compress_bound_u64_ir

private def mkSumToModule : Ir.Module where
  tab := {
    target := "aarch64-none"
    release := true
    types := mkU64Types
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
      path := "sum_to_u64"
      gargs := []
      params := [0]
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
    body := some #[
      { params := [(0, 0)]
        insts := #[]
        term := .br ⟨1, [.val 0, .int 0 (some 0), .int 0 (some 0)]⟩ },
      { params := [(5, 0), (1, 0), (2, 0)]
        insts := #[
          { res := some 8
            op := .total .subWrap
            ty := some 0
            tys := [some 0, some 0]
            args := [.val 1, .val 5]
            site := none }
        ]
        term := .cbr (.val 8)
          ⟨2, [.val 5, .val 1, .val 2]⟩
          ⟨3, [.val 2]⟩ },
      { params := [(6, 0), (3, 0), (4, 0)]
        insts := #[
          { res := some 9
            op := .total .addWrap
            ty := some 0
            tys := [some 0, some 0]
            args := [.val 4, .val 3]
            site := none },
          { res := some 10
            op := .total .addWrap
            ty := some 0
            tys := [some 0, some 0]
            args := [.val 3, .int 1 (some 0)]
            site := none }
        ]
        term := .br ⟨1, [.val 6, .val 10, .val 9]⟩ },
      { params := [(7, 0)]
        insts := #[]
        term := .ret (some (.val 7)) }
    ]
  }]

def sumToCode : Code where
  base := 0x1000#64
  bytes := encodeWitnessBytes [
    0xd280_0001#32,
    0xd280_0002#32,
    0xcb00_0023#32,
    0xb500_0043#32,
    0x1400_0004#32,
    0x8b01_0042#32,
    0x9100_0421#32,
    0x17ff_fffb#32,
    0xaa02_03e0#32,
    0xd65f_03c0#32
  ]

def sumToBadCode : Code where
  base := 0x1000#64
  bytes := encodeWitnessBytes [
    0xd280_0001#32,
    0xd280_0002#32,
    0xcb00_0023#32,
    0xb500_0043#32,
    0x1400_0004#32,
    0x8b01_0042#32,
    0x9100_0821#32,
    0x17ff_fffb#32,
    0xaa02_03e0#32,
    0xd65f_03c0#32
  ]

def sumToHint : FnHint :=
  { FnHint.empty 0 with
    blocks := [.atPc 1 0x08, .atPc 2 0x14, .atPc 3 0x20]
    locs := [
      { val := 5, place := .regX 0, lo := 0x08, hi := 0x14 },
      { val := 1, place := .regX 1, lo := 0x08, hi := 0x14 },
      { val := 2, place := .regX 2, lo := 0x08, hi := 0x14 },
      { val := 6, place := .regX 0, lo := 0x14, hi := 0x20 },
      { val := 3, place := .regX 1, lo := 0x14, hi := 0x20 },
      { val := 4, place := .regX 2, lo := 0x14, hi := 0x20 },
      { val := 7, place := .regX 2, lo := 0x20, hi := 0x28 }
    ] }

def sumToLayout : Layout where
  codeSpan := ⟨0x1000#64, 40, []⟩
  frameSpan := ⟨0x2000#64, 0, []⟩
  guardSpan := ⟨0x3000#64, 4096, []⟩
  entrySp := 0x4000#64
  frameMode := .frameless

def sumToInitState : A64.State where
  gprs := fun i => if i.val = 0 then 3#64 else if i.val = 30 then 0x5000#64 else 0#64
  sp := 0x4000#64
  pc := 0x1000#64
  nzcv := A64.Nzcv.zero
  mem := fun a => sumToCode.readU8 a
  sysregs := fun _ => 0#64

theorem witness_sum_to_u64_checks :
    checkLeaf {} mkSumToModule sumToCode sumToHint TrapEnv.bytesOnly 0 = .ok () := by
  have h : (checkLeaf {} mkSumToModule sumToCode sumToHint TrapEnv.bytesOnly 0).isOk = true := by
    decide +kernel
  cases hc : checkLeaf {} mkSumToModule sumToCode sumToHint TrapEnv.bytesOnly 0 with
  | error e => rw [hc] at h; cases h
  | ok u => cases u; rfl

theorem witness_sum_to_u64_bad_loop_refused :
    (checkLeaf {} mkSumToModule sumToBadCode sumToHint TrapEnv.bytesOnly 0).isOk = false := by
  decide +kernel

theorem witness_sum_to_u64_entry :
    EntryRel mkSumToModule 0 sumToLayout sumToCode [.int 3] Ir.Mem.empty sumToInitState := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_, by decide, empty_mem_ok_w, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; rfl
  · intro t ht
    simp only [Option.some.injEq] at ht
    subst ht; rfl
  · exact ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
  · exact ⟨rfl, fun _ h => nomatch h⟩
  · intro _ _; rfl
  · intro _ h; nomatch h
  · exact .plain ⟨fun _ hi => by simp [sumToLayout] at hi, fun _ => rfl⟩ rfl (by decide +kernel)
  · intro _ h; nomatch h
  · intro k t v ht hv
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hv
      subst ht; subst hv
      exact ⟨by decide, rfl⟩
    | succ k => simp at ht

private theorem witness_sum_pure :
    ∀ fn blk b i, mkSumToModule.block? fn blk = some b → i ∈ b.insts.toList →
      ∃ op, i.op = .total op ∧
        mkSumToModule.tab.types.param (.total op) (i.ty.getD 0)
          (i.tys.map fun u => match u with | some u => mkSumToModule.tab.types.key u | none => .int true .w64) = false := by
  intro fn blk b i hb hi
  cases fn with
  | succ _ =>
    change none = some b at hb
    cases hb
  | zero =>
    match blk with
    | 0 =>
      change some _ = some b at hb
      cases hb; simp at hi
    | 1 =>
      change some _ = some b at hb
      cases hb
      change i ∈ [_] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi; exact ⟨.subWrap, rfl, rfl⟩
    | 2 =>
      change some _ = some b at hb
      cases hb
      change i ∈ [_, _] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨.addWrap, rfl, rfl⟩
      · exact ⟨.addWrap, rfl, rfl⟩
    | 3 =>
      change some _ = some b at hb
      cases hb; simp at hi
    | n + 4 =>
      change none = some b at hb
      cases hb

theorem witness_sum_to_u64_ir :
    IrEndsInit emptyWorld mkSumToModule
      (initLeafIrState mkSumToModule 0 [.int 3] Ir.Mem.empty)
      (.ret (some (.int 3)) Ir.Mem.empty) :=
  irNoMem_ret_eq (n := 18) (ir_step_mem_eq_of_pure witness_sum_pure).1 (ir_step_mem_eq_of_pure witness_sum_pure).2
    (fun fr hfr => by
      change fr ∈ [_] at hfr
      simp only [List.mem_singleton] at hfr
      subst hfr; rfl)
    (by decide +kernel)

theorem witness_sum_to_u64_sound :
    ∃ (k : Nat) (a' : A64.State),
      A64StepsToTerm sumToCode TrapEnv.bytesOnly (readReg sumToInitState A64.Reg.lr)
        k sumToInitState (.ret a') ∧
      ExitRel mkSumToModule 0 sumToLayout sumToCode
        sumToInitState (some (.int 3)) Ir.Mem.empty a' :=
  A64Leaf.checkLeaf_sound
    witness_sum_to_u64_checks
    rfl
    witness_sum_to_u64_entry
    witness_sum_to_u64_ir

end A64Leaf
