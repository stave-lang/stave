import X64.DecodeTheorems
import X64Leaf.Sim.Accept

set_option autoImplicit false

namespace X64Leaf.Sim

theorem decodeGoal : DecodeGoal := fun _ more _ _ h =>
  have hl := X64.decode_len h
  ⟨hl.1, hl.2.1, hl.2.2, X64.decode_append h more⟩

theorem decode_accept : DecodeAccept := by
  unfold DecodeAccept
  decide +kernel

end X64Leaf.Sim
