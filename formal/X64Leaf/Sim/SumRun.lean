import X64Leaf.SumBytes
import X64Leaf.Sim.Top
import A64Leaf.WitnessMem

set_option autoImplicit false

namespace X64Leaf.SumBytes

open A64Leaf (u8ToBv initLeafIrState)
open A64Leaf.WitnessMem (world choice runInit runInit_sound)
open X64Leaf.Sim (Goals)

def layout : Layout where
  codeSpan := ⟨code.base, code.size, []⟩
  frameSpan := ⟨0x7fd0#64, 48, []⟩
  guardSpan := ⟨0x3000#64, 4096, []⟩
  entrySp := 0x7ff8#64
  frame := frameOfHint hint

def mem : Ir.Mem where
  bytes := (((∅ : Ir.Bytes).insert 65536 1).insert 65537 2).insert 65538 3
  live := [⟨0x10000#64, 3, .heap⟩]
  thread := 0#64

def machineMem (a : BitVec 64) : Option (BitVec 8) :=
  if a = 0x10000#64 then some 1#8
  else if a = 0x10001#64 then some 2#8
  else if a = 0x10002#64 then some 3#8
  else if a = 0x7ff8#64 then some 0x34#8
  else if a = 0x7ff9#64 then some 0x12#8
  else if a = 0x7ffa#64 then some 0x40#8
  else if 0x7fd0 ≤ a.toNat ∧ a.toNat < 0x8000 then some 0#8
  else code.readU8 a

def start : X64.State where
  gprs := fun r =>
    if r = X64.Reg.rdi then 0x10000#64 else if r = X64.Reg.rsi then 3#64 else if r = X64.Reg.rsp then 0x7ff8#64
    else 0x7777#64
  xmm := fun _ => 0#128
  rip := code.base
  flags := ⟨none, none, none, none, none, none⟩
  mem := machineMem

theorem ret_addr : retAddr layout start = 0x401234#64 := by decide +kernel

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

theorem layout_ok : layout.Ok code := by
  constructor <;> decide +kernel

theorem mem_rel : MemRel layout code mem start.mem where
  ok := mem_ok
  disjoint := by
    intro r hr
    simp only [mem, List.mem_singleton] at hr
    subst hr
    exact ⟨by decide, by decide, fun _ => by decide +kernel⟩
  code := by
    have h : ∀ i : Nat, i < code.size →
        machineMem (code.base + BitVec.ofNat 64 i) = code.readU8 (code.base + BitVec.ofNat 64 i) := by
      decide +kernel
    exact h
  text := by
    intro r hr hk
    simp only [mem, List.mem_singleton] at hr
    subst hr
    cases hk
  frame := by
    have h : ∀ i : Nat, i < 48 → (machineMem (0x7fd0#64 + BitVec.ofNat 64 i)).isSome = true := by decide +kernel
    exact fun i hi => Option.isSome_iff_exists.mp (h i hi)
  agree := by
    intro r hr
    simp only [mem, List.mem_singleton] at hr
    subst hr
    have key : ∀ i : Nat, i < 3 →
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
  thread := rfl

theorem entry : EntryRelX64 module 0 layout code [.addr 0x10000#64, .int 3] mem start where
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
  layout := layout_ok
  mem := mem_rel
  pc := rfl
  sp := rfl
  retOut := by rw [ret_addr]; decide +kernel
  fs := rfl

def isRet (v : Int) : Option Ir.End → Bool
  | some (.ret (some (.int z)) _) => z == v
  | _ => false

theorem ir_returns : ∃ m', A64Leaf.IrEndsInit world module (initLeafIrState module 0 [.addr 0x10000#64, .int 3] mem)
    (.ret (some (.int 6)) m') := by
  have h : isRet 6 (runInit world module choice 60 (initLeafIrState module 0 [.addr 0x10000#64, .int 3] mem)) = true := by
    decide +kernel
  cases he : runInit world module choice 60 (initLeafIrState module 0 [.addr 0x10000#64, .int 3] mem) with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    match e, h with
    | .ret (some (.int z)) m, h =>
      cases eq_of_beq h
      exact ⟨m, runInit_sound he⟩

theorem returns_of (G : Goals) :
    ∃ m' a', ReachStop (leafStop code traps 0x401234#64) start a' ∧
      ExitRelX64 module 0 layout code start (some (.int 6)) m' a' ∧ a'.gprs X64.Reg.rax = 6#64 := by
  obtain ⟨m', h⟩ := ir_returns
  obtain ⟨a', h1, h2⟩ := Sim.leaf_sound_of G {} world module 0 code hint traps layout _ mem start _ accepted rfl entry h
  rw [ret_addr] at h1
  obtain ⟨hd, hh, hv⟩ := h2.value
  cases hh
  exact ⟨m', a', h1, h2, hv.2⟩

end X64Leaf.SumBytes
