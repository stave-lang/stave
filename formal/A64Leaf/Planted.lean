import A64Leaf.WitnessMem

set_option autoImplicit false

namespace A64Leaf.Planted

def types : Ir.Types where
  keys := #[.int false .w64, .ptr true 0, .bool, .int true .w64, .int false .w32, .int true .w32, .int false .size]
  shapes := #[none, none, none, none, none, none, none]
  lays := #[⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨8, 8, []⟩, ⟨4, 4, []⟩, ⟨4, 4, []⟩, ⟨8, 8, []⟩]

def one (params : List Ir.Ty) (ret : Option Ir.Ty) (block : Ir.Block) : Ir.Module where
  tab := { WitnessMem.module.tab with types := types }
  level := .opt
  fns := #[some {
    head := {
      name := { id := [0], unchecked := false }
      path := "f"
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
    body := some #[block]
  }]

def text (ws : List (BitVec 32)) : Code where
  base := 0x1000#64
  bytes := ByteArray.mk (ws.flatMap WitnessMem.wordBytes).toArray

inductive Verdict where
  | accepted | unmodeled | operation | terminator | abi | stack | other
  deriving DecidableEq

def verdictOf (M : Ir.Module) (ws : List (BitVec 32)) (hint : FnHint) : Verdict :=
  match checkLeaf {} M (text ws) hint TrapEnv.bytesOnly 0 with
  | .ok _ => .accepted
  | .error (.unmodeledA64 _) => .unmodeled
  | .error (.unsupportedIrOp _ _ _) => .operation
  | .error (.unsupportedIrTerm _ _) => .terminator
  | .error (.unsupportedAbi _) => .abi
  | .error (.badSp _ _) => .stack
  | .error _ => .other

def verdict (M : Ir.Module) (ws : List (BitVec 32)) : Verdict :=
  verdictOf M ws { FnHint.empty 0 with frameless := true }

def deadLoads : Ir.Module :=
  one [1, 0] (some 0) {
    params := [(0, 1), (1, 0)]
    insts := #[
      { res := some 2, op := .load, ty := some 0, tys := [some 1], args := [.val 0], site := none },
      { res := some 3, op := .addrElem, ty := some 1, tys := [some 1, none], args := [.val 0, .int 1 none], site := none },
      { res := some 4, op := .load, ty := some 0, tys := [some 1], args := [.val 3], site := none }]
    term := .ret (some (.val 1)) }

theorem pair_load_two_registers : verdict deadLoads [0xa940_1003#32, 0xaa01_03e0#32, 0xd65f_03c0#32] = .accepted := by decide +kernel

theorem pair_load_two_xzr : verdict deadLoads [0xa940_7c1f#32, 0xaa01_03e0#32, 0xd65f_03c0#32] = .unmodeled := by decide +kernel

theorem pair_load_one_register_twice : verdict deadLoads [0xa940_0c03#32, 0xaa01_03e0#32, 0xd65f_03c0#32] = .unmodeled := by
  decide +kernel

def halfLoad (size : Nat) : Ir.Module :=
  let m := one [1] (some 0) {
    params := [(0, 1)]
    insts := #[{ res := some 1, op := .load, ty := some 0, tys := [some 1], args := [.val 0], site := none }]
    term := .ret (some (.val 1)) }
  { m with tab := { m.tab with types := { types with lays := #[⟨size, 8, []⟩, ⟨8, 8, []⟩] } } }

theorem load_of_its_size : verdict (halfLoad 8) [0xf940_0000#32, 0xd65f_03c0#32] = .accepted := by decide +kernel

theorem load_of_another_size : verdict (halfLoad 4) [0xf940_0000#32, 0xd65f_03c0#32] = .abi := by decide +kernel

def literalLess (a b : Int) (ta tb : Option Ir.Ty) (ua ub : Option Ir.Ty) : Ir.Module :=
  one [0, 0] (some 0) {
    params := [(0, 0), (1, 0)]
    insts := #[
      { res := some 2, op := .total .lt, ty := some 2, tys := [ta, tb], args := [.int a ua, .int b ub], site := none },
      { res := some 3, op := .select, ty := some 0, tys := [some 2, some 0, some 0], args := [.val 2, .val 0, .val 1], site := none }]
    term := .ret (some (.val 3)) }

def firstIsLess : List (BitVec 32) := [0x9280_0002#32, 0xd280_0023#32, 0xeb03_005f#32, 0x9a81_b000#32, 0xd65f_03c0#32]

theorem literals_of_one_type : verdict (literalLess (-1) 1 (some 3) (some 3) (some 3) (some 3)) firstIsLess = .accepted := by decide +kernel

theorem literals_of_two_types : verdict (literalLess (-1) 1 (some 3) (some 0) (some 3) (some 0)) firstIsLess = .operation := by decide +kernel

theorem literals_of_two_types_said_equal :
    verdict (literalLess (-1) 1 (some 3) (some 3) (some 3) (some 0)) firstIsLess = .operation := by decide +kernel

theorem literal_outside_its_type : verdict (literalLess (-1) 1 (some 0) (some 0) none none) firstIsLess = .operation := by decide +kernel

theorem literals_without_type : verdict (literalLess (-1) 1 none none none none) firstIsLess = .operation := by decide +kernel

def addOf (params : List Ir.Ty) (block : List Ir.Ty) (ret : Ir.Ty) : Ir.Module :=
  one params (some ret) {
    params := [(0, block.getD 0 0), (1, block.getD 1 0)]
    insts := #[{ res := some 2, op := .total .addWrap, ty := some 0, tys := [some 0, some 0], args := [.val 0, .val 1], site := none }]
    term := .ret (some (.val 2)) }

def addWord : List (BitVec 32) := [0x8b01_0000#32, 0xd65f_03c0#32]

theorem typed_add : verdict (addOf [0, 0] [0, 0] 0) addWord = .accepted := by decide +kernel

theorem ill_typed_operand : verdict (addOf [0, 4] [0, 4] 0) addWord = .operation := by decide +kernel

theorem ill_typed_entry : verdict (addOf [0, 4] [0, 0] 0) addWord = .abi := by decide +kernel

theorem ill_typed_return : verdict (addOf [0, 0] [0, 0] 4) addWord = .terminator := by decide +kernel

def wordChain : Ir.Module :=
  one [5, 5] (some 5) {
    params := [(0, 5), (1, 5)]
    insts := #[
      { res := some 2, op := .total .addWrap, ty := some 5, tys := [some 5, some 5], args := [.val 0, .val 1], site := none },
      { res := some 3, op := .total .subWrap, ty := some 5, tys := [some 5, some 5], args := [.val 2, .int 7 (some 5)], site := none }]
    term := .ret (some (.val 3)) }

theorem word_extended_at_the_return :
    verdict wordChain [0x0b01_0009#32, 0x5100_1d20#32, 0x9340_7c00#32, 0xd65f_03c0#32] = .accepted := by decide +kernel

theorem word_extended_twice :
    verdict wordChain [0x0b01_0009#32, 0x9340_7d29#32, 0x5100_1d20#32, 0x9340_7c00#32, 0xd65f_03c0#32] = .accepted := by
  decide +kernel

theorem word_not_extended_at_the_return :
    verdict wordChain [0x0b01_0009#32, 0x5100_1d20#32, 0xd65f_03c0#32] = .other := by decide +kernel

theorem word_extended_too_early :
    verdict wordChain [0x0b01_0009#32, 0x9340_7d29#32, 0x5100_1d20#32, 0xd65f_03c0#32] = .other := by decide +kernel

def wordToWide : Ir.Module :=
  one [5, 5] (some 4) {
    params := [(0, 5), (1, 5)]
    insts := #[
      { res := some 2, op := .total .addWrap, ty := some 5, tys := [some 5, some 5], args := [.val 0, .val 1], site := none },
      { res := some 3, op := .cast .wrap, ty := some 4, tys := [some 5], args := [.val 2], site := none }]
    term := .ret (some (.val 3)) }

theorem word_open_below_a_cast_to_unsigned :
    verdict wordToWide [0x0b01_0009#32, 0x2a09_03e0#32, 0xd65f_03c0#32] = .accepted := by decide +kernel

theorem word_signed_below_a_cast_to_unsigned :
    verdict wordToWide [0x0b01_0009#32, 0x9340_7d20#32, 0xd65f_03c0#32] = .other := by decide +kernel

def subOf : Ir.Module :=
  one [0, 0] (some 0) {
    params := [(0, 0), (1, 0)]
    insts := #[{ res := some 2, op := .total .subWrap, ty := some 0, tys := [some 0, some 0], args := [.val 0, .val 1], site := none }]
    term := .ret (some (.val 2)) }

def spilled (rest : List (BitVec 32)) : Verdict :=
  verdictOf subOf
    ([0xa9bf_7bfd#32, 0x9100_03fd#32, 0xd100_43ff#32, 0xf900_03e0#32, 0xf900_07e1#32] ++ rest) WitnessMem.hint

theorem reload_before_release :
    spilled [0xf85f_03a9#32, 0xf85f_83aa#32, 0xcb0a_0120#32, 0x9100_03bf#32, 0xa8c1_7bfd#32, 0xd65f_03c0#32] = .accepted := by
  decide +kernel

theorem reload_after_locals_released :
    spilled [0x9100_03bf#32, 0xf85f_03a9#32, 0xf85f_83aa#32, 0xcb0a_0120#32, 0xa8c1_7bfd#32, 0xd65f_03c0#32] = .stack := by
  decide +kernel

theorem reload_after_frame_released :
    spilled [0x9100_03bf#32, 0xa8c1_7bfd#32, 0xf85e_03e9#32, 0xf85e_83ea#32, 0xcb0a_0120#32, 0xd65f_03c0#32] = .stack := by
  decide +kernel

def ownThread : Ir.Module :=
  one [] (some 6) {
    params := []
    insts := #[{ res := some 0, op := .threadBlock, ty := some 6, tys := [], args := [], site := none }]
    term := .ret (some (.val 0)) }

theorem thread_register : verdict ownThread [0xd53b_d040#32, 0xd65f_03c0#32] = .accepted := by decide +kernel

theorem thread_register_elsewhere : verdict ownThread [0xd53b_d041#32, 0xd65f_03c0#32] ≠ .accepted := by decide +kernel

def keeping : Ir.Module :=
  let m := one [0] (some 0) { params := [(0, 0)], insts := #[], term := .br ⟨1, [.val 0]⟩ }
  { m with fns := m.fns.map (·.map fun f => { f with
      body := some #[{ params := [(0, 0)], insts := #[], term := .br ⟨1, [.val 0]⟩ },
        { params := [(1, 0)], insts := #[], term := .ret (some (.val 1)) }] }) }

def kept (saved : List SavedHint) (middle last : BitVec 32) : Verdict :=
  verdictOf keeping [0xa9bf_7bfd#32, 0x9100_03fd#32, 0xd100_43ff#32, 0xf81f_83b3#32, 0xaa00_03f3#32, middle, 0xaa13_03e0#32, last,
      0x9100_03bf#32, 0xa8c1_7bfd#32, 0xd65f_03c0#32]
    { WitnessMem.hint with
      entryOff := 0x10
      saved := saved
      blocks := [.atPc 1 0x18]
      locs := [{ val := 1, place := .regX 19, lo := 0x18, hi := 0x1c }] }

def inSlot : List SavedHint := [⟨"x19", -8⟩]

theorem saved_register : kept inSlot 0xd503_201f#32 0xf85f_83b3#32 = .accepted := by decide +kernel

theorem saved_register_lost : kept inSlot 0xd503_201f#32 0xd503_201f#32 ≠ .accepted := by decide +kernel

theorem saved_register_from_elsewhere : kept inSlot 0xd503_201f#32 0xf85f_03b3#32 ≠ .accepted := by decide +kernel

theorem slot_overwritten : kept inSlot 0xf81f_83a0#32 0xf85f_83b3#32 ≠ .accepted := by decide +kernel

theorem saved_register_unnamed : kept [] 0xd503_201f#32 0xf85f_83b3#32 ≠ .accepted := by decide +kernel

theorem slot_misnamed : kept [⟨"x19", -16⟩] 0xd503_201f#32 0xf85f_83b3#32 ≠ .accepted := by decide +kernel

def deep (first probe : BitVec 32) (locals : Nat) : Verdict :=
  verdictOf subOf [0xa9bf_7bfd#32, 0x9100_03fd#32, first, probe, 0xd140_07ff#32, 0xf900_03ff#32, 0xd102_03ff#32, 0xcb01_0000#32,
      0x9100_03bf#32, 0xa8c1_7bfd#32, 0xd65f_03c0#32]
    { WitnessMem.hint with entryOff := 0x1c, frame := { total := 16 + locals, locals := locals, below := 0 } }

theorem each_page_probed : deep 0xd140_07ff#32 0xf900_03ff#32 8320 = .accepted := by decide +kernel

theorem page_not_probed : deep 0xd140_07ff#32 0xd503_201f#32 8320 ≠ .accepted := by decide +kernel

theorem two_pages_at_once : deep 0xd140_0bff#32 0xf900_03ff#32 12416 ≠ .accepted := by decide +kernel

end A64Leaf.Planted
