import A64Leaf.Footprint

set_option autoImplicit false

namespace A64Leaf.WitnessMem

def loadsInit (M : Ir.Module) (s : Ir.State) : Bool :=
  match s.frames with
  | fr :: _ =>
    match M.block? fr.fn fr.blk with
    | some b =>
      match b.insts[fr.pos]? with
      | some i =>
        if i.op == .load then
          let addr := (Ir.opnd {
            fnAddr := fun _ => 0#64
            fnAt := fun _ => none
            strAddr := fun _ => 0#64
            staticAddr := fun _ => 0#64
            table := fun _ => 0#64
            pure := fun _ _ _ => fun _ => 0
            trap := fun _ _ _ => none
            other := fun _ _ _ => fun _ => 0
          } M.tab fr.env (i.args.getD 0 (.int 0 none))).word
          let sz := (M.tab.types.lay (i.ty.getD 0)).size
          (List.range sz).all fun j => (s.mem.byte (addr + BitVec.ofNat 64 j)).isSome
        else if i.op == .threadBlock && M.tab.selfThread then
          (List.range (M.tab.types.lay (i.ty.getD 0)).size).all fun j => (s.mem.byte (s.mem.thread + BitVec.ofNat 64 j)).isSome
        else true
      | none => true
    | none => true
  | [] => true

theorem loadsInit_sound {M : Ir.Module} {s : Ir.State} (h : loadsInit M s = true) :
    AllLoadedBytesInit M s := by
  unfold loadsInit at h
  unfold AllLoadedBytesInit
  split
  · rename_i fr rest hfr
    rw [hfr] at h
    dsimp only at h
    split
    · rename_i b hb
      rw [hb] at h
      dsimp only at h
      split
      · rename_i i hi
        rw [hi] at h
        dsimp only at h
        split
        · rename_i hop
          rw [ite_eq_left hop] at h
          intro addr sz j hj
          exact List.all_eq_true.mp h j (List.mem_range.mpr hj)
        · rename_i hop
          rw [ite_eq_right hop] at h
          split
          · rename_i ht
            rw [ite_eq_left ht] at h
            exact fun j hj => List.all_eq_true.mp h j (List.mem_range.mpr hj)
          · trivial
      · trivial
    · trivial
  · trivial

def runInit (W : Ir.World) (M : Ir.Module) (c : Ir.Choice) : Nat → Ir.State → Option Ir.End
  | 0, _ => none
  | n + 1, s =>
    if loadsInit M s then
      match Ir.step W.toFixed M c s with
      | .next s' => runInit W M c n s'
      | .fin e => some e
      | _ => none
    else none

theorem runInit_sound {W : Ir.World} {M : Ir.Module} {c : Ir.Choice} :
    ∀ {n : Nat} {s : Ir.State} {e : Ir.End}, runInit W M c n s = some e → IrEndsInit W M s e
  | 0, _, _, h => by cases h
  | n + 1, s, e, h => by
    unfold runInit at h
    split at h
    · rename_i hi
      split at h
      · rename_i s' hs
        obtain ⟨t, d, hr, ha, hf⟩ := runInit_sound h
        exact ⟨t, d, .more ⟨loadsInit_sound hi, c, hs⟩ hr, ha, hf⟩
      · rename_i e' hs
        cases h
        exact ⟨s, c, .here s, loadsInit_sound hi, hs⟩
      · cases h
    · cases h

def types : Ir.Types where
  keys := #[.int false .w64, .ptr true 0]
  shapes := #[none, none]
  lays := #[⟨8, 8, []⟩, ⟨8, 8, []⟩]

def module : Ir.Module where
  tab := {
    target := "aarch64-none"
    release := true
    types := types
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
      path := "load_add_store_u64"
      gargs := []
      params := [1, 0]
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
      params := [(0, 1), (1, 0)]
      insts := #[
        { res := some 2, op := .load, ty := some 0, tys := [some 1], args := [.val 0], site := none },
        { res := some 3, op := .arith .add, ty := some 0, tys := [some 0, some 0], args := [.val 2, .val 1], site := some 7 },
        { res := none, op := .store, ty := none, tys := [some 1, some 0], args := [.val 0, .val 3], site := none }
      ]
      term := .ret (some (.val 3))
    }]
  }]

def wordBytes (w : BitVec 32) : List UInt8 :=
  [UInt8.ofNat w.toNat, UInt8.ofNat (w.toNat / 256), UInt8.ofNat (w.toNat / 65536), UInt8.ofNat (w.toNat / 16777216)]

def code : Code where
  base := 0x1000#64
  bytes := ByteArray.mk ([
    0xa9bf_7bfd#32,
    0x9100_03fd#32,
    0xd100_43ff#32,
    0xf900_03e0#32,
    0xf900_07e1#32,
    0xf940_03e9#32,
    0xf940_012a#32,
    0xf940_07eb#32,
    0xab0b_014a#32,
    0x5400_00c2#32,
    0xf900_012a#32,
    0xaa0a_03e0#32,
    0x9100_03bf#32,
    0xa8c1_7bfd#32,
    0xd65f_03c0#32,
    0x5280_0020#32,
    0x5280_00e1#32,
    0x9400_03ef#32].flatMap wordBytes).toArray

def hint : FnHint :=
  { FnHint.empty 0 with
    entryOff := 0x14
    frameless := false
    frame := { total := 32, locals := 16, below := 0 } }

def traps : TrapEnv where
  handlerPc := some 0x2000#64
  siteAt := fun _ => none

def layout : Layout where
  codeSpan := ⟨0x1000#64, 72, []⟩
  frameSpan := ⟨0x7fe0#64, 32, []⟩
  guardSpan := ⟨0x3000#64, 4096, []⟩
  entrySp := 0x8000#64
  frameMode := .leafFrame 16 []

def world : Ir.World where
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

def choice : Ir.Choice where
  overflow := false
  slots := []
  fill := fun _ => 0

def mem : Ir.Mem where
  bytes := (((((((∅ : Ir.Bytes).insert 65536 5 |>.insert 65537 0).insert 65538 0).insert 65539 0).insert 65540 0).insert 65541 0).insert
    65542 0).insert 65543 0
  live := [⟨0x10000#64, 8, .heap⟩]
  thread := 0#64

def machineMem (a : BitVec 64) : Option (BitVec 8) :=
  if a = 0x10000#64 then some 5#8
  else if 0x10001 ≤ a.toNat ∧ a.toNat < 0x10008 then some 0#8
  else if 0x7fe0 ≤ a.toNat ∧ a.toNat < 0x8000 then some 0#8
  else code.readU8 a

def start (d : BitVec 64) : A64.State where
  gprs := fun i => if i.val = 0 then 0x10000#64 else if i.val = 1 then d else if i.val = 30 then 0x5000#64 else 0x7777#64
  sp := 0x8000#64
  pc := 0x1000#64
  nzcv := A64.Nzcv.zero
  mem := machineMem
  sysregs := fun _ => 0#64

theorem checks : checkLeaf {} module code hint traps 0 = .ok () := by
  have h : (checkLeaf {} module code hint traps 0).isOk = true := by decide +kernel
  cases hc : checkLeaf {} module code hint traps 0 with
  | error e => rw [hc] at h; cases h
  | ok u => cases u; rfl

theorem mem_ok : mem.Ok where
  apart := List.pairwise_singleton _ _
  fits := by intro r hr; simp only [mem, List.mem_singleton] at hr; subst hr; decide
  tidy := by
    intro a b h
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    unfold Ir.Mem.byte mem at h
    simp only [Ir.Bytes.getElem?_insert, Ir.Bytes.getElem?_empty] at h
    have hb : (0x10000#64).toNat = 65536 := by decide
    unfold Ir.Region.has
    simp only [hb, Bool.and_eq_true, decide_eq_true_eq]
    repeat' split at h
    all_goals first | (cases h; done) | (constructor <;> omega)

theorem layout_ok : layout.Ok code :=
  ⟨by rfl, by decide, by decide +kernel, by decide, by decide, by decide +kernel, by decide +kernel, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, rfl, by decide⟩

theorem agree (d : BitVec 64) : MemAgree mem (start d) := by
  intro r hr
  simp only [mem, List.mem_singleton] at hr
  subst hr
  have key : ∀ i : Nat, i < 8 →
      (machineMem (0x10000#64 + BitVec.ofNat 64 i)).isSome = true ∧
      machineMem (0x10000#64 + BitVec.ofNat 64 i) = (mem.byte (0x10000#64 + BitVec.ofNat 64 i)).map u8ToBv := by
    decide +kernel
  intro i hi
  obtain ⟨h1, h2⟩ := key i hi
  refine ⟨Option.isSome_iff_exists.mp h1, ?_⟩
  intro b hb
  show machineMem (0x10000#64 + BitVec.ofNat 64 i) = _
  rw [h2, hb]
  rfl

theorem entry (z : Int) (d : BitVec 64) (hz : (Ir.IT.mk false 64).fits z = true) (hd : d = BitVec.ofInt 64 z) :
    EntryRel module 0 layout code [.addr 0x10000#64, .int z] mem (start d) := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_, by rfl, mem_ok, layout_ok, ?_, ?_, ?_, ?_, agree d, rfl, rfl, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  · intro t ht
    simp only [Option.some.injEq] at ht
    subst ht; rfl
  · refine ⟨rfl, fun r hr => ?_⟩
    simp only [mem, List.mem_singleton] at hr
    subst hr
    exact ⟨by decide, by decide, fun _ => by decide⟩
  · have h : ∀ i : Nat, i < code.size →
        machineMem (code.base + BitVec.ofNat 64 i) = code.readU8 (code.base + BitVec.ofNat 64 i) := by
      decide +kernel
    exact h
  · intro r hr hk
    simp only [mem, List.mem_singleton] at hr
    subst hr
    cases hk
  · have h : ∀ i : Nat, i < 32 → (machineMem (0x7fe0#64 + BitVec.ofNat 64 i)).isSome = true := by decide +kernel
    exact .plain ⟨fun i hi => Option.isSome_iff_exists.mp (h i hi), fun _ => rfl⟩ rfl (by decide +kernel)
  · intro k t v ht hv
    match k with
    | 0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hv
      subst ht; subst hv
      exact ⟨rfl, rfl⟩
    | 1 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ht hv
      subst ht; subst hv
      exact ⟨hz, hd⟩
    | k + 2 => simp at ht

def isRet (v : Int) (x : UInt8) : Option Ir.End → Bool
  | some (.ret (some (.int z)) m) => z == v && m.byte 0x10000#64 == some x
  | _ => false

def isTrap : Option Ir.End → Bool
  | some (.trap .overflow (some 7) m) => m.byte 0x10000#64 == some 5
  | _ => false

theorem returns :
    ∃ (m' : Ir.Mem) (k : Nat) (a' : A64.State),
      A64StepsToTerm code traps 0x5000#64 k (start 3#64) (.ret a') ∧
      ExitRel module 0 layout code (start 3#64) (some (.int 8)) m' a' ∧
      m'.byte 0x10000#64 = some 8 := by
  have h : isRet 8 8 (runInit world module choice 10 (initLeafIrState module 0 [.addr 0x10000#64, .int 3] mem)) = true := by
    decide +kernel
  cases he : runInit world module choice 10 (initLeafIrState module 0 [.addr 0x10000#64, .int 3] mem) with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    match e, h with
    | .ret (some (.int z)) m, h =>
      simp only [isRet, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hm⟩ := h
      obtain ⟨k, a', h1, h2⟩ := checkLeaf_sound checks rfl (entry 3 3#64 (by decide) (by decide)) (runInit_sound he)
      exact ⟨m, k, a', h1, h2, hm⟩

theorem traps_on_overflow :
    ∃ (m' : Ir.Mem) (k : Nat) (t : A64Term),
      A64StepsToTerm code traps 0x5000#64 k (start 0xffff_ffff_ffff_ffff#64) t ∧
      TrapRel traps layout code (start 0xffff_ffff_ffff_ffff#64) .overflow (some 7) m' t ∧
      m'.byte 0x10000#64 = some 5 := by
  have h : isTrap (runInit world module choice 10 (initLeafIrState module 0 [.addr 0x10000#64, .int 0xffff_ffff_ffff_ffff] mem)) = true := by
    decide +kernel
  cases he : runInit world module choice 10 (initLeafIrState module 0 [.addr 0x10000#64, .int 0xffff_ffff_ffff_ffff] mem) with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    match e, h with
    | .trap .overflow (some 7) m, h =>
      simp only [isTrap, beq_iff_eq] at h
      obtain ⟨k, t, h1, h2⟩ := checkLeaf_sound checks rfl (entry 0xffff_ffff_ffff_ffff 0xffff_ffff_ffff_ffff#64 (by decide) (by decide)) (runInit_sound he)
      exact ⟨m, k, t, h1, h2, h⟩

theorem returns_untouched (z : Int) (d : BitVec 64) (hz : (Ir.IT.mk false 64).fits z = true) (hd : d = BitVec.ofInt 64 z)
    {v : Option Ir.Val} {m' : Ir.Mem}
    (h : IrEndsInit world module (initLeafIrState module 0 [.addr 0x10000#64, .int z] mem) (.ret v m')) :
    ∃ (k : Nat) (a' : A64.State),
      A64StepsToTerm code traps 0x5000#64 k (start d) (.ret a') ∧
      ExitRel module 0 layout code (start d) v m' a' ∧
      Untouched layout mem (start d) a'.mem :=
  checkLeaf_sound_ret_footprint checks rfl (entry z d hz hd) h

end A64Leaf.WitnessMem
