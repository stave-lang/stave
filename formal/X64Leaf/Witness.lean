import X64Leaf.Rel

set_option autoImplicit false

namespace X64Leaf.Witness

open A64Leaf (Code TrapEnv ValRep ValRepAt)

def types : Ir.Types where
  keys := #[.int false .w64]
  shapes := #[none]
  lays := #[⟨8, 8, []⟩]

def keyLenModule : Ir.Module where
  tab := {
    target := "x86_64-linux"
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
      path := "env_key_len"
      gargs := []
      params := [0, 0]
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
      { params := [(0, 0), (1, 0)]
        insts := #[]
        term := .br ⟨1, [.val 0, .val 1, .int 0 (some 0)]⟩ },
      { params := [(2, 0), (3, 0), (4, 0)]
        insts := #[]
        term := .ret (some (.int 0 (some 0))) }
    ]
  }]

def code : Code where
  base := 0x13af3f0#64
  bytes := ⟨#[
    0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x20, 0x48, 0x89, 0x5d, 0xf8, 0x48, 0x89, 0x7d, 0xe8,
    0x48, 0x89, 0x75, 0xf0, 0x48, 0x8b, 0x5d, 0xe8, 0x4c, 0x8b, 0x45, 0xf0, 0x45, 0x31, 0xc9, 0xeb,
    0x0f, 0x42, 0x0f, 0xb6, 0x34, 0x0b, 0x48, 0x83, 0xfe, 0x3d, 0x74, 0x0b, 0x49, 0x83, 0xc1, 0x01,
    0x4d, 0x39, 0xc1, 0x72, 0xec, 0xeb, 0x0f, 0x49, 0x83, 0xc1, 0x01, 0x72, 0x11, 0x4c, 0x89, 0xc8,
    0x48, 0x8b, 0x5d, 0xf8, 0xc9, 0xc3, 0x31, 0xc0, 0x48, 0x8b, 0x5d, 0xf8, 0xc9, 0xc3, 0xbf, 0x01,
    0x00, 0x00, 0x00, 0xbe, 0x61, 0xe0, 0x01, 0x00, 0xe8, 0xc3, 0x42, 0x9d, 0xff, 0x0f, 0x0b]⟩

def sp0 : BitVec 64 := 0x70000008#64

def layout : Layout where
  codeSpan := ⟨code.base, code.size, []⟩
  frameSpan := ⟨0x6fffffd0#64, 64, []⟩
  guardSpan := ⟨0x60000000#64, 4096, []⟩
  entrySp := sp0
  frame := { locals := 32, saved := [(X64.Reg.rbx, 8)] }

def blankMem : X64.MemFn := fun a =>
  match code.readU8 a with
  | some b => some b
  | none => if 0x6fffffd0 ≤ a.toNat ∧ a.toNat < 0x70000010 then some 0#8 else none

def entryRegs : X64.Reg → BitVec 64 := fun r =>
  if r = X64.Reg.rsp then sp0
  else if r = X64.Reg.rbp then 0x70000100#64
  else if r = X64.Reg.rdi then 0x5000#64
  else if r = X64.Reg.rsi then 7#64
  else BitVec.ofNat 64 (r.val + 0x100)

def noFlags : X64.Flags := ⟨none, none, none, none, none, none⟩

def entry : X64.State where
  gprs := entryRegs
  xmm := fun _ => 0#128
  rip := code.base
  flags := noFlags
  mem := X64.storeRaw blankMem .q sp0 0x401234#64

def bodyMem : X64.MemFn :=
  let m1 := X64.storeRaw entry.mem .q (sp0 - 8#64) (entryRegs X64.Reg.rbp)
  let m2 := X64.storeRaw m1 .q (sp0 - 16#64) (entryRegs X64.Reg.rbx)
  let m3 := X64.storeRaw m2 .q (sp0 - 32#64) (entryRegs X64.Reg.rdi)
  X64.storeRaw m3 .q (sp0 - 24#64) (entryRegs X64.Reg.rsi)

def loop : X64.State where
  gprs := fun r =>
    if r = X64.Reg.rsp then sp0 - 40#64
    else if r = X64.Reg.rbp then sp0 - 8#64
    else if r = X64.Reg.rbx then 0x5000#64
    else if r = X64.Reg.r8 then 7#64
    else if r = X64.Reg.r9 then 2#64
    else entryRegs r
  xmm := fun _ => 0#128
  rip := code.base + 0x30#64
  flags := noFlags
  mem := bodyMem

def exit : X64.State where
  gprs := fun r =>
    if r = X64.Reg.rsp then sp0 + 8#64
    else if r = X64.Reg.rax then 0#64
    else if r = X64.Reg.r9 then 7#64
    else entryRegs r
  xmm := fun _ => 0#128
  rip := 0x401234#64
  flags := noFlags
  mem := bodyMem

def trapped : X64.State where
  gprs := fun r =>
    if r = X64.Reg.rsp then sp0 - 48#64
    else if r = X64.Reg.rdi then 1#64
    else if r = X64.Reg.rsi then 0x1e061#64
    else loop.gprs r
  xmm := fun _ => 0#128
  rip := 0xd83710#64
  flags := noFlags
  mem := X64.storeRaw bodyMem .q (sp0 - 48#64) (code.base + 0x5d#64)

def tenv : TrapEnv := { handlerPc := some 0xd83710#64, siteAt := fun _ => none }

def loopCut : CutSpec where
  blk := 1
  pc := code.base + 0x30#64
  bindings := [
    { vid := 2, ty := 0, place := .reg X64.Reg.rbx, mode := .canon },
    { vid := 3, ty := 0, place := .slot 0x10 .q, mode := .canon },
    { vid := 4, ty := 0, place := .reg X64.Reg.r9, mode := .canon }]

def loopEnv : Ir.Env := (((∅ : Ir.Env).insert 2 (.int 0x5000)).insert 3 (.int 7)).insert 4 (.int 2)

theorem layout_ok : layout.Ok code := by
  constructor <;> decide +kernel

theorem empty_ok : Ir.Mem.empty.Ok :=
  ⟨List.Pairwise.nil, (fun _ h => nomatch h), (fun _ _ h => by simp [Ir.Mem.empty, Ir.Mem.byte] at h)⟩

theorem mem_rel {g : X64.MemFn}
    (hc : ∀ i : Nat, i < code.size → g (code.base + BitVec.ofNat 64 i) = code.readU8 (code.base + BitVec.ofNat 64 i))
    (hf : ∀ i : Nat, i < 64 → (g (layout.frameSpan.base + BitVec.ofNat 64 i)).isSome = true) :
    MemRel layout code Ir.Mem.empty g :=
  ⟨empty_ok, (fun _ h => nomatch h), hc, (fun _ h => nomatch h),
    fun i hi => Option.isSome_iff_exists.mp (hf i hi), (fun _ h => nomatch h), rfl⟩

theorem entry_rel : EntryRelX64 keyLenModule 0 layout code [.int 0x5000, .int 7] Ir.Mem.empty entry where
  head := by
    refine ⟨_, _, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ht
      subst ht; rfl
    · intro t ht
      cases ht; rfl
    · intro k t v r ht hv hr
      match k with
      | 0 => cases ht; cases hv; cases hr; exact ⟨by decide, by decide⟩
      | 1 => cases ht; cases hv; cases hr; exact ⟨by decide, by decide⟩
      | k + 2 => cases ht
  layout := layout_ok
  mem := mem_rel (by decide +kernel) (by decide +kernel)
  pc := rfl
  sp := rfl
  retOut := by decide +kernel
  fs := rfl

theorem saved_ok {a : X64.State} (hret : X64.load64 a.mem layout.entrySp = some (retAddr layout entry))
    (hslot : X64.load64 a.mem (layout.at (-8)) = some (entry.gprs X64.Reg.rbp))
    (hrbp : a.gprs X64.Reg.rbp = layout.at (-8))
    (hsaved : ∀ p ∈ layout.frame.saved, X64.load64 a.mem (layout.at (Frame.slot p.2)) = some (entry.gprs p.1))
    (hkept : ∀ r ∈ savable, r ∉ layout.frame.saved.map Prod.fst → a.gprs r = entry.gprs r) :
    SavedOk layout entry a := ⟨hret, hslot, hrbp, hsaved, hkept⟩

theorem loop_rel : CutRelX64 types layout code 0 loopCut entry
    ⟨[⟨0, 1, 0, loopEnv, [], .none⟩], Ir.Mem.empty⟩ loop where
  layout := layout_ok
  frame := by
    refine ⟨loopEnv, rfl, ?_⟩
    intro b hb
    simp only [loopCut, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨.int 0x5000, 0x5000#64, by first | rfl | simp [loopEnv, Std.TreeMap.getElem_insert], by decide +kernel, by decide, by decide⟩
    · exact ⟨.int 7, 7#64, by first | rfl | simp [loopEnv, Std.TreeMap.getElem_insert], by decide +kernel, by decide, by decide⟩
    · exact ⟨.int 2, 2#64, by first | rfl | simp [loopEnv, Std.TreeMap.getElem_insert], by decide +kernel, by decide, by decide⟩
  facts := fun _ _ _ h => nomatch h
  pc := rfl
  mem := mem_rel (by decide +kernel) (by decide +kernel)
  entry := by intro h; cases h
  body := fun _ => ⟨by decide +kernel, saved_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩
  fs := by decide +kernel

theorem exit_rel : ExitRelX64 keyLenModule 0 layout code entry (some (.int 0)) Ir.Mem.empty exit where
  pc := by decide +kernel
  sp := by decide +kernel
  regs := by decide +kernel
  mem := mem_rel (by decide +kernel) (by decide +kernel)
  value := ⟨_, rfl, by decide, by decide⟩
  fs := by decide +kernel

theorem trap_rel : TrapRelX64 tenv layout code entry .overflow (some 0x1e061) Ir.Mem.empty (.call trapped) where
  place := ⟨rfl, by decide +kernel, ⟨0x1e061, rfl, by decide, by decide +kernel⟩, by decide +kernel,
    saved_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  mem := mem_rel (by decide +kernel) (by decide +kernel)
  fs := by decide +kernel

end X64Leaf.Witness
