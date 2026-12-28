import X64Leaf.Footprint
import A64Leaf.Forever
import A64Leaf.WitnessMem

set_option autoImplicit false

namespace X64Leaf.Ends

open A64Leaf (Code TrapEnv FnHint initLeafIrState IrEndsInit)
open A64Leaf.WitnessMem (world choice runInit runInit_sound)

def moduleOf (params : List Ir.Ty) (ret : Option Ir.Ty) (blocks : Array Ir.Block) : Ir.Module where
  tab := {
    target := "x86_64-linux"
    release := true
    types := { keys := #[.int false .w64], shapes := #[none], lays := #[⟨8, 8, []⟩] }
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
      path := "main.f"
      gargs := []
      params := params
      ret := ret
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
    body := some blocks
  }]

def hintOf (blocks : List A64Leaf.BlockHint) (epilogues : List Nat) (locs : List A64Leaf.LocHint) : FnHint :=
  { FnHint.empty 0 with
    entryOff := 4
    frameless := false
    epilogues := epilogues
    frame := { total := 16, locals := 0, below := 0 }
    blocks := blocks
    locs := locs }

def layoutOf (c : Code) (h : FnHint) : Layout where
  codeSpan := ⟨c.base, c.size, []⟩
  frameSpan := ⟨0x3fe0#64, 32, []⟩
  guardSpan := ⟨0x3000#64, 256, []⟩
  entrySp := 0x3ff8#64
  frame := frameOfHint h

def stateOf (c : Code) (x y : BitVec 64) : X64.State where
  gprs := fun r => if r = X64.Reg.rdi then x else if r = X64.Reg.rsi then y else if r = X64.Reg.rsp then 0x3ff8#64 else 0#64
  xmm := fun _ => 0#128
  rip := c.base
  flags := ⟨none, none, none, none, none, none⟩
  mem := fun a => if a = 0x3ff9#64 then some 0x50#8 else if 0x3fe0 ≤ a.toNat ∧ a.toNat < 0x4000 then some 0#8 else c.readU8 a

theorem mem_rel {c : Code} {h : FnHint} {x y : BitVec 64}
    (hc : ∀ i < c.size, (stateOf c x y).mem (c.base + BitVec.ofNat 64 i) = c.readU8 (c.base + BitVec.ofNat 64 i))
    (hf : ∀ i < 32, ((stateOf c x y).mem (0x3fe0#64 + BitVec.ofNat 64 i)).isSome = true) :
    MemRel (layoutOf c h) c Ir.Mem.empty (stateOf c x y).mem where
  ok := ⟨List.Pairwise.nil, (fun _ h => nomatch h), (fun _ _ h => by simp [Ir.Mem.empty, Ir.Mem.byte] at h)⟩
  disjoint := fun _ h => nomatch h
  code := hc
  text := fun _ h => nomatch h
  frame := fun i hi => Option.isSome_iff_exists.mp (hf i hi)
  agree := fun _ h => nomatch h
  thread := rfl

namespace Spin

def module : Ir.Module := moduleOf [] none #[
  { params := []
    insts := #[]
    term := .br ⟨1, [.int 0 (some 0)]⟩ },
  { params := [(1, 0)]
    insts := #[{ res := some 2, op := .total .addWrap, ty := some 0, tys := [some 0, some 0], args := [.val 1, .int 1 (some 0)], site := none }]
    term := .br ⟨1, [.val 2]⟩ }]

def code (back : UInt8) : Code where
  base := 0x1000#64
  bytes := ⟨#[0x55, 0x48, 0x89, 0xe5, 0x31, 0xc9, 0x48, 0x83, 0xc1, 0x01, 0xeb, back, 0xc9, 0xc3]⟩

def hint : FnHint := hintOf [.atPc 0 4, .atPc 1 6] [12] [{ val := 1, place := .regX 1, lo := 6, hi := 12 }]

theorem checks : checkLeafX64 {} module (code 0xfa) hint TrapEnv.bytesOnly 0 = .ok () := by
  have h : (checkLeafX64 {} module (code 0xfa) hint TrapEnv.bytesOnly 0).isOk = true := by decide +kernel
  cases hc : checkLeafX64 {} module (code 0xfa) hint TrapEnv.bytesOnly 0 with
  | error e => rw [hc] at h; cases h
  | ok u => cases u; rfl

theorem returning_code_refused : (checkLeafX64 {} module (code 0) hint TrapEnv.bytesOnly 0).isOk = false := by
  decide +kernel

theorem entry : EntryRelX64 module 0 (layoutOf (code 0xfa) hint) (code 0xfa) [] Ir.Mem.empty (stateOf (code 0xfa) 0#64 0#64) where
  head := ⟨_, _, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, (fun _ h => nomatch h), (fun _ h => nomatch h),
    fun k t v r ht => by cases ht⟩⟩
  layout := by constructor <;> decide +kernel
  mem := mem_rel (by decide +kernel) (by decide +kernel)
  pc := rfl
  sp := rfl
  retOut := by decide +kernel
  fs := rfl

theorem ir_forever (W : Ir.World) : IrForeverInit W module (initLeafIrState module 0 [] Ir.Mem.empty) := by
  let P : Ir.State → Prop := fun s => ∃ env : Ir.Env, ∃ m : Ir.Mem,
    s = ⟨[⟨0, 0, 0, env, [], .none⟩], m⟩ ∨ s = ⟨[⟨0, 1, 0, env, [], .none⟩], m⟩ ∨
    s = ⟨[⟨0, 1, 1, env, [], .none⟩], m⟩
  have next : ∀ x : {s // P s}, ∃ s', A64Leaf.IrStepInit W module x.1 s' ∧ P s' := by
    rintro ⟨_, env, m, rfl | rfl | rfl⟩
    · exact ⟨_, ⟨trivial, ⟨false, [], fun _ => 0⟩, rfl⟩, _, _, .inr (.inl rfl)⟩
    · exact ⟨_, ⟨trivial, ⟨false, [], fun _ => 0⟩, rfl⟩, _, _, .inr (.inr rfl)⟩
    · exact ⟨_, ⟨trivial, ⟨false, [], fun _ => 0⟩, rfl⟩, _, _, .inr (.inl rfl)⟩
  let g : Nat → {s // P s} := fun n =>
    Nat.rec ⟨initLeafIrState module 0 [] Ir.Mem.empty, ∅, Ir.Mem.empty, .inl rfl⟩ (fun _ x => ⟨Classical.choose (next x), (Classical.choose_spec (next x)).2⟩) n
  exact ⟨fun n => (g n).1, rfl, fun i => (Classical.choose_spec (next (g i))).1⟩

theorem runs_forever : ForeverStop (leafStop (code 0xfa) TrapEnv.bytesOnly 0x5000#64) (stateOf (code 0xfa) 0#64 0#64) := by
  have h := leaf_forever checks rfl entry (ir_forever world)
  have hret : retAddr (layoutOf (code 0xfa) hint) (stateOf (code 0xfa) 0#64 0#64) = 0x5000#64 := by decide +kernel
  rw [hret] at h
  exact h

end Spin

namespace Overflow

def module : Ir.Module := moduleOf [0, 0] (some 0) #[
  { params := [(0, 0), (1, 0)]
    insts := #[{ res := some 2, op := .arith .add, ty := some 0, tys := [some 0, some 0], args := [.val 0, .val 1], site := some 7 }]
    term := .ret (some (.val 2)) }]

def code (kind : UInt8) : Code where
  base := 0x1000#64
  bytes := ⟨#[0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0x72, 0x02, 0xc9, 0xc3,
    0xbf, kind, 0, 0, 0, 0xbe, 7, 0, 0, 0, 0xe8, 0xe3, 0x0f, 0, 0, 0x0f, 0x0b]⟩

def tenv : TrapEnv := { handlerPc := some 0x2000#64, siteAt := fun _ => none }

def hint : FnHint := hintOf [.atPc 0 4] [12] [{ val := 0, place := .regX 7, lo := 4, hi := 10 }, { val := 1, place := .regX 6, lo := 4, hi := 10 }]

theorem checks : checkLeafX64 {} module (code 1) hint tenv 0 = .ok () := by
  have h : (checkLeafX64 {} module (code 1) hint tenv 0).isOk = true := by decide +kernel
  cases hc : checkLeafX64 {} module (code 1) hint tenv 0 with
  | error e => rw [hc] at h; cases h
  | ok u => cases u; rfl

theorem other_kind_refused : (checkLeafX64 {} module (code 2) hint tenv 0).isOk = false := by decide +kernel

def start : X64.State := stateOf (code 1) 0xffffffffffffffff#64 1#64

theorem entry : EntryRelX64 module 0 (layoutOf (code 1) hint) (code 1) [.int 18446744073709551615, .int 1] Ir.Mem.empty start where
  head := by
    refine ⟨_, _, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> rfl
    · intro t ht
      cases ht; rfl
    · intro k t v r ht hv hr
      match k with
      | 0 => cases ht; cases hv; cases hr; exact ⟨by decide, by decide⟩
      | 1 => cases ht; cases hv; cases hr; exact ⟨by decide, by decide⟩
      | k + 2 => cases ht
  layout := by constructor <;> decide +kernel
  mem := mem_rel (by decide +kernel) (by decide +kernel)
  pc := rfl
  sp := rfl
  retOut := by decide +kernel
  fs := rfl

def isTrap : Option Ir.End → Bool
  | some (.trap .overflow (some 7) _) => true
  | _ => false

theorem ir_traps : ∃ m, IrEndsInit world module
    (initLeafIrState module 0 [.int 18446744073709551615, .int 1] Ir.Mem.empty) (.trap .overflow (some 7) m) := by
  have h : isTrap (runInit world module choice 9
      (initLeafIrState module 0 [.int 18446744073709551615, .int 1] Ir.Mem.empty)) = true := by decide +kernel
  unfold isTrap at h
  split at h
  · rename_i m he
    exact ⟨m, runInit_sound he⟩
  · cases h

theorem traps : ∃ m a' t, ReachStop (leafStop (code 1) tenv 0x5000#64) start a' ∧ runTrapStub (code 1) tenv a' = some t ∧
    TrapRelX64 tenv (layoutOf (code 1) hint) (code 1) start .overflow (some 7) m t ∧
    Untouched (layoutOf (code 1) hint) Ir.Mem.empty start t.state.mem := by
  obtain ⟨m, h⟩ := ir_traps
  obtain ⟨a', t, h1, h2⟩ := checkLeafX64_trap_footprint checks rfl entry h
  have hret : retAddr (layoutOf (code 1) hint) start = 0x5000#64 := by decide +kernel
  rw [hret] at h1
  exact ⟨m, a', t, h1, h2⟩

end Overflow

end X64Leaf.Ends
