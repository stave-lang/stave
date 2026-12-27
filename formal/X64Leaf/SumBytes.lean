import X64Leaf.Check

set_option autoImplicit false

namespace X64Leaf.SumBytes

open A64Leaf (Code TrapEnv FnHint)

def types : Ir.Types where
  keys := #[.int false .w64, .ptr false 4, .bool, .int false .size, .int false .w8]
  shapes := #[none, none, none, none, none]
  lays := #[⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨8, 8, []⟩, ⟨1, 1, []⟩]

def inst (res : Ir.Vid) (op : Ir.Op) (ty : Ir.Ty) (args : List Ir.Opnd) (tys : List (Option Ir.Ty)) : Ir.Inst :=
  { res := some res, op := op, ty := some ty, args := args, tys := tys, site := none }

def blocks : Array Ir.Block := #[
  { params := [(0, 1), (1, 0)]
    insts := #[]
    term := .br ⟨1, [.int 0 (some 0), .int 0 (some 0)]⟩ },
  { params := [(2, 0), (3, 0)]
    insts := #[inst 4 (.total .lt) 2 [.val 2, .val 1] [some 0, some 0]]
    term := .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩ },
  { params := []
    insts := #[
      inst 5 (.cast .exact) 3 [.val 0] [some 1],
      inst 6 (.cast .exact) 3 [.val 2] [some 0],
      inst 7 (.total .addWrap) 3 [.val 5, .val 6] [some 3, some 3],
      inst 8 (.cast .exact) 1 [.val 7] [some 3],
      inst 9 .load 4 [.val 8] [some 1],
      inst 10 (.cast .exact) 0 [.val 9] [some 4],
      inst 11 (.total .addWrap) 0 [.val 3, .val 10] [some 0, some 0],
      inst 12 (.total .addWrap) 0 [.val 2, .int 1 (some 0)] [some 0, some 0]]
    term := .br ⟨1, [.val 12, .val 11]⟩ },
  { params := []
    insts := #[]
    term := .ret (some (.val 3)) }]

def module : Ir.Module where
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
      path := "main.sum_bytes"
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
    body := some blocks
  }]

def bytes : Array UInt8 := #[
  0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x10, 0x48, 0x89, 0x5d, 0xf8, 0x4c, 0x89, 0x65, 0xf0,
  0x49, 0x89, 0xfc, 0x48, 0x89, 0xf3, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xc0, 0xeb, 0x11, 0x4c, 0x89,
  0xe6, 0x4c, 0x89, 0xcf, 0x0f, 0xb6, 0x04, 0x3e, 0x49, 0x01, 0xc0, 0x49, 0x83, 0xc1, 0x01, 0x49,
  0x39, 0xd9, 0x72, 0xea, 0x4c, 0x89, 0xc0, 0x48, 0x8b, 0x5d, 0xf8, 0x4c, 0x8b, 0x65, 0xf0, 0xc9,
  0xc3]

def code : Code where
  base := 0x415630#64
  bytes := ⟨bytes⟩

def loc (v r lo hi : Nat) : A64Leaf.LocHint := { val := v, place := .regX r, lo := lo, hi := hi }

def hint : FnHint :=
  { FnHint.empty 0 with
    size := 65
    entryOff := 0x16
    frameless := false
    epilogues := [0x37]
    frame := { total := 32, locals := 16, below := 0 }
    saved := [⟨"x3", -8⟩, ⟨"x12", -16⟩]
    blocks := [.atPc 0 0x16, .atPc 1 0x2f, .atPc 2 0x1e, .atPc 3 0x34]
    edges := [⟨0, 1, 0x16, 0x1c⟩]
    locs := [
      loc 0 12 0x16 0x34, loc 1 3 0x16 0x34, loc 2 9 0x1e 0x34, loc 3 8 0x1e 0x2b, loc 3 8 0x2f 0x41,
      loc 5 6 0x21 0x28, loc 6 7 0x24 0x28, loc 10 0 0x28 0x2b, loc 11 8 0x2b 0x2f] }

def traps : TrapEnv where
  handlerPc := none
  siteAt := fun _ => none

def accepts (M : Ir.Module) (c : Code) (h : FnHint) : Bool :=
  match checkLeafX64 {} M c h traps 0 with
  | .ok () => true
  | .error _ => false

theorem accepts_ok {M : Ir.Module} {c : Code} {h : FnHint} (H : accepts M c h = true) :
    checkLeafX64 {} M c h traps 0 = .ok () := by
  unfold accepts at H
  split at H
  · assumption
  · cases H

theorem accepted : checkLeafX64 {} module code hint traps 0 = .ok () := accepts_ok (by decide +kernel)

def patched (at_ : Nat) (b : UInt8) : Code := { code with bytes := ⟨bytes.setIfInBounds at_ b⟩ }

theorem signed_compare_refused : accepts module (patched 0x32 0x7c) hint = false := by decide +kernel

theorem wrong_restore_refused : accepts module (patched 0x3a 0xf0) hint = false := by decide +kernel

end X64Leaf.SumBytes
