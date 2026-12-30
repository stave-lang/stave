import A64Safe.MachHit

set_option autoImplicit false
set_option maxRecDepth 100000

namespace A64Safe.Mach.Test

open A64 A64Run A64Safe.Mach

def code : Part := ⟨0x10000, 44, 0xd65f03c02a1f03e0d65f03c054ffffa10b000140f1000529b840450a2a0103e92a1f03e0aa0003e834000121⟩

def sum (n : Nat) : C := start 0x10000 0x7fff0000 [0x20000, n] [] [⟨0x20000, 12, 0x30000000200000001⟩]

def spin : Part := ⟨0x10000, 4, 0x14000000⟩

theorem too_far (q : Unsaid) : Reaches (abs code q (sum 4)) (.outside [(0x20000, 12)]) 0x10010 := reaches_of 16 (by kernel_rfl)

theorem spins (q : Unsaid) : Never (abs spin q (sum 0)) := never_of 0 0 (by kernel_rfl)

example (q : Unsaid) : isBad code q (.outside [(0x20000, 12)]) 0x10010 (go code q 12 (sum 3)) = false := by kernel_rfl

example (q : Unsaid) : isBad code q (.outside [(0x20000, 16)]) 0x10010 (go code q 16 (sum 4)) = false := by kernel_rfl

example (q : Unsaid) : isBad code q (.outside [(0x20000, 12)]) 0x10014 (go code q 16 (sum 4)) = false := by kernel_rfl

example (q : Unsaid) : isBad code q (.outside [(0x20000, 12)]) 0x10010 (go code q 15 (sum 4)) = false := by kernel_rfl

example (q : Unsaid) : isBad code q .div0 0x10010 (go code q 16 (sum 4)) = false := by kernel_rfl

example (q : Unsaid) : isRound code q 3 (go code q 4 (sum 3)) = false := by kernel_rfl

example (q : Unsaid) : parted code q 0x100000 (.reg 32) (go code q 17 (sum 3)) (go code q 17 (sum 3)) = false := by kernel_rfl

#print axioms too_far
#print axioms spins

end A64Safe.Mach.Test
