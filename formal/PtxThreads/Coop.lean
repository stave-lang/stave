import PtxThreads.Bytes

namespace PtxThreads

inductive Shfl where
  | up | down | bfly | idx
deriving DecidableEq, Repr

def source (mode : Shfl) (lane b c : Nat) : Nat × Bool :=
  let seg := c / 256 % 32
  let bval := b % 32
  let clamp := c % 32
  let hi := (lane &&& seg) ||| (clamp &&& (31 - seg))
  let lo := lane &&& seg
  let r : Int × Bool := match mode with
    | .up => ((lane : Int) - bval, decide ((hi : Int) ≤ (lane : Int) - bval))
    | .down => ((lane : Int) + bval, decide ((lane : Int) + bval ≤ hi))
    | .bfly => (((lane ^^^ bval : Nat) : Int), decide ((lane ^^^ bval) ≤ hi))
    | .idx => (((lo ||| (bval &&& (31 - seg)) : Nat) : Int), decide ((lo ||| (bval &&& (31 - seg))) ≤ hi))
  if r.2 then (r.1.toNat, true) else (lane, false)

theorem source_bfly : ∀ lane < 32, ∀ b < 32, source .bfly lane b 31 = (lane ^^^ b, true) := by decide +kernel

theorem source_idx : ∀ lane < 32, ∀ b < 32, source .idx lane b 31 = (b, true) := by decide +kernel

theorem source_down : ∀ lane < 32, ∀ b < 32, lane + b < 32 → source .down lane b 31 = (lane + b, true) := by
  decide +kernel

theorem source_up : ∀ lane < 32, ∀ b < 32, b ≤ lane → source .up lane b 0 = (lane - b, true) := by decide +kernel

theorem source_lane : ∀ mode ∈ [Shfl.up, .down, .bfly, .idx], ∀ lane < 32, ∀ b < 32, (source mode lane b 31).1 < 32 := by
  decide +kernel

def ballot (mask : BitVec 32) (votes : Nat → Option Bool) : BitVec 32 :=
  (BitVec.iunfoldr (fun (i : Fin 32) (_ : Unit) => ((), mask.getLsbD i && votes i == some true)) ()).2

theorem ballot_bit (mask : BitVec 32) (votes : Nat → Option Bool) (k : Nat) (h : k < 32) :
    (ballot mask votes).getLsbD k = (mask.getLsbD k && votes k == some true) := by
  exact BitVec.iunfoldr_getLsbD (f := fun (i : Fin 32) (_ : Unit) => ((), mask.getLsbD i && votes i == some true))
    (fun _ => ()) (fun _ => rfl) (i := ⟨k, h⟩)

def all (mask : BitVec 32) (votes : Nat → Option Bool) : Bool :=
  (List.range 32).all fun k => !mask.getLsbD k || votes k != some false

def any (mask : BitVec 32) (votes : Nat → Option Bool) : Bool :=
  (List.range 32).any fun k => mask.getLsbD k && votes k == some true

theorem any_ballot (mask : BitVec 32) (votes : Nat → Option Bool) :
    any mask votes = true ↔ ∃ k, k < 32 ∧ (ballot mask votes).getLsbD k = true := by
  unfold any
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [List.mem_range] at hk
    exact ⟨k, hk, by rw [ballot_bit _ _ _ hk]; exact h⟩
  · rintro ⟨k, hk, h⟩
    rw [ballot_bit _ _ _ hk] at h
    exact ⟨k, List.mem_range.2 hk, h⟩

end PtxThreads
