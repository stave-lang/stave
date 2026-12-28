import X64Leaf.Ends

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (Code TrapEnv FnHint initLeafIrState IrEndsInit)
open A64Leaf.WitnessMem (world choice runInit runInit_sound)
open Ends (moduleOf hintOf)

namespace Thread

def plain : Ir.Module := moduleOf [] (some 0) #[
  { params := []
    insts := #[{ res := some 0, op := .threadBlock, ty := some 0, tys := [], args := [], site := none }]
    term := .ret (some (.val 0)) }]

def module : Ir.Module := { plain with
  tab := { plain.tab with types := { keys := #[.int false .size], shapes := #[none], lays := #[⟨8, 8, []⟩] } } }

def code (disp : UInt8) : Code where
  base := 0x1000#64
  bytes := ⟨#[0x55, 0x48, 0x89, 0xe5, 0x64, 0x48, 0x8b, 0x04, 0x25, disp, 0, 0, 0, 0xc9, 0xc3]⟩

def hint : FnHint := hintOf [.atPc 0 4] [13] [{ val := 0, place := .regX 0, lo := 13, hi := 15 }]

theorem checks : checkLeafX64 {} module (code 0) hint TrapEnv.bytesOnly 0 = .ok () := by
  have h : (checkLeafX64 {} module (code 0) hint TrapEnv.bytesOnly 0).isOk = true := by decide +kernel
  cases hc : checkLeafX64 {} module (code 0) hint TrapEnv.bytesOnly 0 with
  | error e => rw [hc] at h; cases h
  | ok u => cases u; rfl

theorem other_word_refused : (checkLeafX64 {} module (code 8) hint TrapEnv.bytesOnly 0).isOk = false := by decide +kernel

def bare : Ir.Mem := ⟨∅, [⟨0x6000#64, 8, .heap⟩], 0x6000#64⟩

def memory : Ir.Mem := bare.write 0x6000#64 [some 0, some 0x60, some 0, some 0, some 0, some 0, some 0, some 0]

def layout : Layout where
  codeSpan := ⟨(code 0).base, (code 0).size, []⟩
  frameSpan := ⟨0x3fe0#64, 32, []⟩
  guardSpan := ⟨0x3000#64, 256, []⟩
  entrySp := 0x3ff8#64
  frame := frameOfHint hint
  thread := 0x6000#64

def state : X64.State where
  gprs := fun r => if r = X64.Reg.rsp then 0x3ff8#64 else 0#64
  xmm := fun _ => 0#128
  rip := (code 0).base
  flags := ⟨none, none, none, none, none, none⟩
  mem := fun a => if a = 0x6001#64 then some 0x60#8 else if 0x6000 ≤ a.toNat ∧ a.toNat < 0x6008 then some 0#8
    else if a = 0x3ff9#64 then some 0x50#8 else if 0x3fe0 ≤ a.toNat ∧ a.toNat < 0x4000 then some 0#8 else (code 0).readU8 a
  fs := 0x6000#64

theorem entry : EntryRelX64 module 0 layout (code 0) [] memory state where
  head := ⟨_, _, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, (fun _ h => nomatch h), (fun t ht => by cases ht; rfl),
    fun k t v r ht => by cases ht⟩⟩
  layout := by constructor <;> decide +kernel
  mem := {
    ok := by
      refine ⟨List.pairwise_singleton _ _, by decide, fun a b h => ?_⟩
      refine ⟨⟨0x6000#64, 8, .heap⟩, List.mem_singleton.mpr rfl, ?_⟩
      by_cases ha : ∀ j, j < 8 → a ≠ 0x6000#64 + BitVec.ofNat 64 j
      · unfold memory at h
        rw [A64Leaf.mem_byte_write_other bare 0x6000#64 [some 0, some 0x60, some 0, some 0, some 0, some 0, some 0, some 0] a ha] at h
        simp [bare, Ir.Mem.byte] at h
      · obtain ⟨j, hj⟩ := Classical.not_forall.mp ha
        obtain ⟨hj, he⟩ := Classical.not_imp.mp hj
        rw [Classical.not_not.mp he]
        have : ∀ j < 8, (⟨0x6000#64, 8, .heap⟩ : Ir.Region).has (0x6000#64 + BitVec.ofNat 64 j) 1 = true := by decide
        exact this j hj
    disjoint := by
      intro r hr
      cases List.mem_singleton.mp hr
      exact ⟨by decide +kernel, by decide +kernel, fun _ => by decide +kernel⟩
    code := by
      have h : ∀ i < 15, state.mem ((code 0).base + BitVec.ofNat 64 i) = (code 0).readU8 ((code 0).base + BitVec.ofNat 64 i) := by
        decide +kernel
      exact h
    text := by
      intro r hr ht
      cases List.mem_singleton.mp hr
      cases ht
    frame := by
      have h : ∀ i < 32, (state.mem (0x3fe0#64 + BitVec.ofNat 64 i)).isSome = true := by decide +kernel
      exact fun i hi => Option.isSome_iff_exists.mp (h i hi)
    agree := by
      have h : ∀ i < 8, (state.mem (0x6000#64 + BitVec.ofNat 64 i)).isSome = true ∧
          (memory.byte (0x6000#64 + BitVec.ofNat 64 i)).map A64Leaf.u8ToBv = state.mem (0x6000#64 + BitVec.ofNat 64 i) := by
        decide +kernel
      intro r hr i hi
      cases List.mem_singleton.mp hr
      obtain ⟨h1, h2⟩ := h i hi
      refine ⟨Option.isSome_iff_exists.mp h1, fun b hb => ?_⟩
      rw [hb] at h2
      exact h2.symm
    thread := rfl }
  pc := rfl
  sp := rfl
  retOut := by decide +kernel
  fs := rfl

def isBlock : Option Ir.End → Bool
  | some (.ret (some (.int 0x6000)) _) => true
  | _ => false

theorem ir_returns : ∃ m, IrEndsInit world module (initLeafIrState module 0 [] memory) (.ret (some (.int 0x6000)) m) := by
  have h : isBlock (runInit world module choice 4 (initLeafIrState module 0 [] memory)) = true := by decide +kernel
  unfold isBlock at h
  split at h
  · rename_i m he
    exact ⟨m, runInit_sound he⟩
  · cases h

theorem returns : ∃ a', ReachStop (leafStop (code 0) TrapEnv.bytesOnly 0x5000#64) state a' ∧
    a'.gprs X64.Reg.rax = 0x6000#64 ∧ a'.fs = 0x6000#64 := by
  obtain ⟨m, h⟩ := ir_returns
  obtain ⟨a', h1, h2⟩ := checkLeafX64_sound checks rfl entry h
  have hret : retAddr layout state = 0x5000#64 := by decide +kernel
  rw [hret] at h1
  refine ⟨a', h1, ?_, h2.fs⟩
  obtain ⟨hd, h3, h4⟩ := h2.value
  cases h3
  exact h4.2

end Thread

namespace Deep

def module : Ir.Module := moduleOf [0, 0] (some 0) #[
  { params := [(0, 0), (1, 0)]
    insts := #[{ res := some 2, op := .total .addWrap, ty := some 0, tys := [some 0, some 0], args := [.val 0, .val 1], site := none }]
    term := .ret (some (.val 2)) }]

def hint (locals at_ : Nat) : FnHint :=
  { hintOf [.atPc 0 at_] [at_ + 6] [{ val := 0, place := .regX 7, lo := 4, hi := at_ + 3 }, { val := 1, place := .regX 6, lo := 4, hi := at_ + 3 }] with
    entryOff := at_
    frame := { total := 16 + locals, locals := locals, below := 0 } }

def probed : Code where
  base := 0x1000#64
  bytes := ⟨#[0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0x00, 0x10, 0, 0, 0x48, 0x83, 0x0c, 0x24, 0,
    0x48, 0x81, 0xec, 0x80, 0, 0, 0, 0x48, 0x01, 0xf7, 0x48, 0x89, 0xf8, 0xc9, 0xc3]⟩

def leap : Code where
  base := 0x1000#64
  bytes := ⟨#[0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0x80, 0x10, 0, 0, 0x48, 0x01, 0xf7, 0x48, 0x89, 0xf8, 0xc9, 0xc3]⟩

theorem checks : checkLeafX64 {} module probed (hint 4224 23) TrapEnv.bytesOnly 0 = .ok () := by
  have h : (checkLeafX64 {} module probed (hint 4224 23) TrapEnv.bytesOnly 0).isOk = true := by decide +kernel
  cases hc : checkLeafX64 {} module probed (hint 4224 23) TrapEnv.bytesOnly 0 with
  | error e => rw [hc] at h; cases h
  | ok u => cases u; rfl

theorem leap_refused : (checkLeafX64 {} module leap (hint 4224 11) TrapEnv.bytesOnly 0).isOk = false := by decide +kernel

end Deep

end X64Leaf
