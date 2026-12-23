import Boundary.Lend

open Model

namespace Boundary

section Shared

def fetchOnce (b : Buf) : Act Nat := do
  let n ← Act.foreign Act.nowhere 0
  Act.guard (0 ≤ n ∧ n.toNat < b.len)
  Act.read (b.ptr.add n.toNat)

def fetchTwice (b : Buf) : Act Nat := do
  let n ← Act.foreign Act.nowhere 0
  Act.guard (0 ≤ n ∧ n.toNat < b.len)
  let n ← Act.foreign Act.nowhere 0
  Act.read (b.ptr.add n.toNat)

theorem fetch_once_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (hw : Honest w) :
    Act.Ensures (fetchOnce b) w (fun v w' => v ∈ xs ∧ b.Holds w'.mem xs) (fun w' => b.Holds w'.mem xs) := by
  refine Act.ensures_bind (R := fun _ w₂ => b.Holds w₂.mem xs) (ensures_foreign_nowhere hw h (fun _ => h)) ?_
  intro n w₁ h₁
  refine Act.ensures_bind (R := fun _ w₂ => w₂ = w₁ ∧ n.toNat < b.len)
    (Act.ensures_guard (fun hc => ⟨rfl, hc.2⟩) (fun _ => h₁)) ?_
  rintro _ w₂ ⟨rfl, hn⟩
  exact ensures_read h₁ hn (fun v m' hv hh _ => ⟨List.mem_of_getElem? hv, hh⟩)

def fickle : World := { mem := packed [7] 0, ask := fun t p n => { ret := t, writes := fill p n } }

theorem fickle_honest : Honest fickle :=
  ⟨fun _ p n => fill_inside p n rfl, fun _ p n => fill_filled p n rfl⟩

theorem fetch_twice_fails : ∃ (w : World) (b : Buf) (xs : List Nat),
    b.Holds w.mem xs ∧ Honest w ∧ fetchTwice b w = .ub :=
  ⟨fickle, packedBuf [7] 0, [7], packed_holds [7] 0, fickle_honest, rfl⟩

def loadOnce (c b : Buf) : Act Nat := do
  let _ ← Act.foreign c.ptr c.cap
  let n ← Act.read (c.ptr.add 0)
  Act.guard (n < b.len)
  let _ ← Act.foreign c.ptr c.cap
  Act.read (b.ptr.add n)

def loadTwice (c b : Buf) : Act Nat := do
  let _ ← Act.foreign c.ptr c.cap
  let n ← Act.read (c.ptr.add 0)
  Act.guard (n < b.len)
  let _ ← Act.foreign c.ptr c.cap
  let n ← Act.read (c.ptr.add 0)
  Act.read (b.ptr.add n)

theorem Called.holds {w w' : World} {c : Buf} {zs : List Nat} (h : c.Holds w.mem zs) (k : Called c.ptr w w') :
    ∃ us, c.Holds w'.mem us :=
  holds_of_some (Room.shape h.room k.other.shape k.owns) (fun i hi => k.keeps i (by
    obtain ⟨v, _, hv⟩ := Holds.some h hi
    rw [hv]; rfl))

theorem load_once_ok {w : World} {b c : Buf} {xs zs : List Nat} (h : b.Holds w.mem xs) (hc : c.Holds w.mem zs) (h0 : 0 < c.len)
    (hne : c.ptr.block ≠ b.ptr.block) (hw : Tidy w) :
    Act.Ensures (loadOnce c b) w (fun v w' => v ∈ xs ∧ b.Holds w'.mem xs) (fun w' => b.Holds w'.mem xs) := by
  have call : ∀ {w : World} {us : List Nat}, b.Holds w.mem xs → c.Holds w.mem us → Tidy w →
      Act.Ensures (Act.foreign c.ptr c.cap) w (fun _ w' => b.Holds w'.mem xs ∧ (∃ us, c.Holds w'.mem us) ∧ Tidy w')
        (fun w' => b.Holds w'.mem xs) := fun hb hc hw =>
    have kb : ∀ {w' : World}, Called c.ptr _ w' → b.Holds w'.mem xs := fun k =>
      Holds.same hb k.other.shape (fun _ _ => k.other.other _ _ hne.symm)
    Act.ensures_mono (ensures_called (fun i _ hi => hc.room.owns i (by rw [hc.room.off] at hi; omega)) hw)
      (fun _ _ k => ⟨kb k, Called.holds hc k, hw.same k.ask⟩) (fun _ k => kb k)
  refine Act.ensures_bind (call h hc hw) ?_
  rintro _ w₁ ⟨h₁, ⟨us, hu⟩, hw₁⟩
  refine Act.ensures_bind (R := fun _ w₂ => b.Holds w₂.mem xs ∧ c.Holds w₂.mem us ∧ Tidy w₂)
    (ensures_read hu h0 (fun _ m' _ hh ho => ⟨Holds.same h₁ ho.shape (fun _ _ => ho.other _ _ hne.symm), hh, hw₁.same rfl⟩)) ?_
  rintro n w₂ ⟨h₂, hu₂, hw₂⟩
  refine Act.ensures_bind (R := fun _ w₃ => w₃ = w₂ ∧ n < b.len) (Act.ensures_guard (fun hn => ⟨rfl, hn⟩) (fun _ => h₂)) ?_
  rintro _ w₃ ⟨rfl, hn⟩
  refine Act.ensures_bind (call h₂ hu₂ hw₂) ?_
  rintro _ w₄ ⟨h₄, _, _⟩
  exact ensures_read h₄ hn (fun v m' hv hh _ => ⟨List.mem_of_getElem? hv, hh⟩)

def rising : World :=
  { mem := withWord (packed [7] 0) 0, ask := fun t p n => { ret := 0, writes := (List.range n).map (fun i => (p.add i, t)) } }

def risingWord : Buf := ⟨wordOf (packed [7] 0), 1, 1⟩

theorem rising_honest : Honest rising := by
  constructor
  · intro t p n e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact ⟨rfl, rfl, Nat.le_add_right _ _, Nat.add_lt_add_left (List.mem_range.mp hi) _⟩
  · intro t p n i _ hi
    exact ⟨t, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩

theorem word_holds {m : Mem} {v : Nat} : Buf.Holds (withWord m v) ⟨wordOf m, 1, 1⟩ [v] where
  room := {
    len := Nat.le_refl _
    off := rfl
    root := rfl
    owns := fun i hi => by cases Nat.lt_one_iff.mp hi; exact (withWord_word m v).1
    exact := fun _ => ⟨⟨true, [⟨some v, [([m.next], .active)]⟩]⟩, by simp [withWord, wordOf], rfl, rfl⟩ }
  len := rfl
  elems := fun i hi => by cases Nat.lt_one_iff.mp hi; exact (withWord_word m v).2

theorem load_twice_fails : ∃ (w : World) (b c : Buf) (xs zs : List Nat),
    b.Holds w.mem xs ∧ c.Holds w.mem zs ∧ 0 < c.len ∧ c.ptr.block ≠ b.ptr.block ∧ Honest w ∧ loadTwice c b w = .ub :=
  ⟨rising, packedBuf [7] 0, risingWord, [7], [0], withWord_holds (packed_holds [7] 0) Nat.zero_lt_one, word_holds,
    Nat.zero_lt_one, by decide, rising_honest, rfl⟩

end Shared

end Boundary
