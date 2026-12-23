import Boundary.Clamp

open Model

namespace Boundary

section Casts

def wrapped (r : Int) : Nat := (r % 2 ^ 64).toNat

theorem wrapped_small {r : Int} (h0 : 0 ≤ r) (h1 : r < 2 ^ 64) : wrapped r = r.toNat := by
  unfold wrapped
  rw [Int.emod_eq_of_lt h0 h1]

theorem wrapped_negative {r : Int} (h0 : r < 0) (h1 : -(2 ^ 63) ≤ r) : 2 ^ 63 ≤ wrapped r := by
  unfold wrapped
  omega

def readWrapped (signed : Bool) (b : Buf) : Act Buf := do
  let r ← Act.foreign (spare b) (b.cap - b.len)
  if signed ∧ r < 0 then return b
  Act.guard (wrapped r ≤ b.cap - b.len)
  return { b with len := b.len + wrapped r }

theorem foreign_answer {p : Ptr} {n : Nat} {w w' : World} {r : Int} (h : Act.foreign p n w = .ok r w') :
    r = (w.ask w.time p n).ret := by
  unfold Act.foreign at h
  simp only [Act.bind_def, Act.reply, Act.onMem] at h
  cases hp : Act.pokes w.mem (w.ask w.time p n).writes with
  | none => simp [hp] at h
  | some m =>
    simp only [hp, Option.map_some] at h
    cases hs : (w.ask w.time p n).stops with
    | true =>
      simp only [hs, ite_true] at h
      cases h
    | false =>
      simp only [hs, Bool.false_eq_true, ite_false] at h
      cases h
      rfl

theorem wrapped_read_same {w : World} {b : Buf} (h : (w.ask w.time (spare b) (b.cap - b.len)).ret < 2 ^ 64) :
    readWrapped true b w = readSome true b w := by
  simp only [readWrapped, readSome, Act.bind_def]
  cases hf : Act.foreign (spare b) (b.cap - b.len) w with
  | stop w' => rfl
  | ub => rfl
  | ok r w' =>
    rw [← foreign_answer hf] at h
    by_cases hr : r < 0
    · simp [hr]
    · simp [hr, Act.bind_def, Act.guard, wrapped_small (Int.not_lt.mp hr) h]

theorem signless_read_refuses {w w' : World} {b : Buf} {r : Int} (hf : Act.foreign (spare b) (b.cap - b.len) w = .ok r w')
    (h0 : r < 0) (h1 : -(2 ^ 63) ≤ r) (hc : b.cap < 2 ^ 63) : readWrapped false b w = .stop w' := by
  have : ¬ wrapped r ≤ b.cap - b.len := by have := wrapped_negative h0 h1; omega
  simp [readWrapped, Act.bind_def, hf, Act.guard, this]

def signlessClamped (b : Buf) : Act Buf := do
  let r ← Act.foreign (spare b) (b.cap - b.len)
  return { b with len := b.len + min (wrapped r) (b.cap - b.len) }

def refusing : World := { mem := packed [] 1, ask := fun _ _ _ => { ret := -5 } }

theorem refusing_honest : Honest refusing :=
  ⟨(fun _ _ _ _ he => by cases he), fun _ _ _ i hi _ => by
    have : (i : Int) < -5 := hi
    omega⟩

theorem signless_clamp_fails : ∃ (w : World) (b : Buf) (xs : List Nat), b.Holds w.mem xs ∧ Honest w ∧
    (do let b' ← signlessClamped b; Act.read (b'.ptr.add 0) : Act Nat) w = .ub ∧
    (∃ b' w', signlessClamped b w = .ok b' w' ∧ 0 < b'.len) ∧ (∃ w', readWrapped false b w = .stop w') ∧
    ∃ w', readWrapped true b w = .ok b w' :=
  ⟨refusing, packedBuf [] 1, [], packed_holds [] 1, refusing_honest, rfl, ⟨_, _, rfl, Nat.zero_lt_one⟩, ⟨_, rfl⟩, _, rfl⟩

end Casts

end Boundary
