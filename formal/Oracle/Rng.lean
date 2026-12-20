/-!
# A seeded pseudo-random generator

SplitMix64. Each program of a run draws from its own stream, derived from the run seed and the
program's index, so one program can be regenerated without the ones before it.
-/

namespace Oracle

structure Rng where
  s : UInt64

def Rng.next (r : Rng) : UInt64 × Rng :=
  let s := r.s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

def Rng.stream (seed idx attempt : Nat) : Rng :=
  let (a, _) := (⟨UInt64.ofNat seed⟩ : Rng).next
  let (b, _) := (⟨a ^^^ (UInt64.ofNat idx * 0xD1B54A32D192ED03)⟩ : Rng).next
  let (c, _) := (⟨b ^^^ (UInt64.ofNat attempt * 0x8CB92BA72F3D8DD7)⟩ : Rng).next
  ⟨c⟩

end Oracle
