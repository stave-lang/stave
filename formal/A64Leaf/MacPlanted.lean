import A64Leaf.Planted
import A64Leaf.EntryExists
import A64Leaf.Mac

set_option autoImplicit false

namespace A64Leaf.MacPlanted

open Planted (one text)

def on (target : String) (M : Ir.Module) : Ir.Module := { M with tab := { M.tab with target := target } }

def self (target : String) : Ir.Module :=
  on target (one [0] (some 6) {
    params := [(0, 0)]
    insts := #[{ res := some 1, op := .threadBlock, ty := some 6, tys := [], args := [], site := none }]
    term := .ret (some (.val 1)) })

def hint : FnHint := { FnHint.empty 0 with frameless := true }

def verdict (target : String) (ws : List (BitVec 32)) : Option Refusal :=
  match checkLeaf {} (self target) (text ws) hint TrapEnv.bytesOnly 0 with
  | .ok _ => none
  | .error e => some e

def mac : String := "aarch64-macos"

def linux : String := "aarch64-linux"

def own : List (BitVec 32) := [0xaa00_03ea#32, 0xaa1c_03e0#32, 0xd65f_03c0#32]

def kernel : List (BitVec 32) := [0xaa00_03ea#32, 0xd53b_d040#32, 0xd65f_03c0#32]

theorem own_accepted : verdict mac own = none := by decide +kernel

theorem kernel_accepted_on_linux : verdict linux kernel = none := by decide +kernel

theorem own_refused_on_linux : (verdict linux own).isSome = true := by decide +kernel

theorem kernel_refused : verdict mac kernel = some (.badTarget (Mac.reason mac (text kernel))) := by decide +kernel

theorem x18_accepted_on_linux : verdict linux [0xaa00_03f2#32, 0xd53b_d040#32, 0xd65f_03c0#32] = none := by decide +kernel

theorem x18_written : Mac.fault 0xaa00_03f2#32 = some "names x18: the kernel changes it" := by decide +kernel

theorem x18_read : Mac.fault 0xaa12_03ea#32 = some "names x18: the kernel changes it" := by decide +kernel

theorem x18_address : Mac.fault 0xf940_024a#32 = some "names x18: the kernel changes it" := by decide +kernel

theorem x18_by_xpaci : Mac.fault 0xdac1_43f2#32 = some "names x18: the kernel changes it" := by decide +kernel

theorem x28_by_xpaci : Mac.fault 0xdac1_43fc#32 = some "writes x28: the block of the thread is there" := by decide +kernel

theorem x18_behind_the_end : (verdict mac (own ++ [0xdac1_43f2#32])).isSome = true := by decide +kernel

theorem behind_the_end : verdict mac (own ++ [0xdac1_43ea#32]) = none := by decide +kernel

theorem x18_refused : (verdict mac [0xaa00_03f2#32, 0xaa1c_03e0#32, 0xd65f_03c0#32]).isSome = true := by decide +kernel

theorem svc_refused : Mac.fault 0xd400_1001#32 = some "is svc: only libSystem talks to the kernel" := by decide +kernel

theorem x28_written : Mac.fault 0xaa00_03fc#32 = some "writes x28: the block of the thread is there" := by decide +kernel

theorem tpidr_written : Mac.fault 0xd51b_d040#32 = some "names tpidr_el0: the kernel changes it" := by decide +kernel

theorem another_register : (verdict mac [0xaa00_03ea#32, 0xaa1b_03e0#32, 0xd65f_03c0#32]).isSome = true := by decide +kernel

def jump : List (BitVec 32) := [0xd503_201f#32, 0xd65f_03c0#32, 0x1712_3456#32, 0x3ff0_0000#32]

theorem jump_leaves : (Mac.exits (text jump) (text jump)).length = 1 := by decide +kernel

theorem constant_is_no_jump : Mac.exits (text (0x5c00_0040#32 :: jump.tail)) (text (0x5c00_0040#32 :: jump.tail)) = [] := by decide +kernel

theorem own_entry : ∃ args : List Ir.Val, ∃ L a, EntryRel (self mac) 0 L (text own) args noMem a := by
  have h : checkLeaf {} (self mac) (text own) hint TrapEnv.bytesOnly 0 = .ok () := by
    have h1 := own_accepted
    unfold verdict at h1
    split at h1
    · rename_i h2; exact h2
    · cases h1
  obtain ⟨args, h1⟩ := checkLeaf_entry_exists h (lr := 0x8000#64) (sp := 0x10000#64) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide)
  exact ⟨args, _, _, h1⟩

end A64Leaf.MacPlanted
