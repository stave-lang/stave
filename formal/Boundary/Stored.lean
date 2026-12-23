import Boundary.Poison

open Model

namespace Boundary

section Stored

structure StoredAt (cell : Ptr) (b : Buf) (n : Nat) (m : Mem) : Prop where
  apart : cell.block ≠ b.ptr.block
  owns : m.Owns cell.block cell.off cell.tag
  value : m.valAt cell.block cell.off = some n
  holds : ∃ ys, Buf.Holds m { b with len := n } ys

def Stored (cell : Ptr) (b : Buf) (m : Mem) : Prop := ∃ n, StoredAt cell b n m

def stepStored (cell : Ptr) (b : Buf) : Op → Act Unit
  | .read => do
    let n ← Act.read cell
    let r ← Act.foreign (b.ptr.add n) (b.cap - n)
    if r < 0 then return ()
    Act.guard (r.toNat ≤ b.cap - n)
    Act.write cell (n + r.toNat)
  | .get i => do
    let n ← Act.read cell
    Act.guard (i < n)
    let _ ← Act.read (b.ptr.add i)
    return ()
  | .set i v => do
    let n ← Act.read cell
    Act.guard (i < n)
    Act.write (b.ptr.add i) v
  | .clear => Act.write cell 0

def scriptStored (cell : Ptr) (b : Buf) : List Op → Act Unit
  | [] => return ()
  | o :: os => do
    stepStored cell b o
    scriptStored cell b os

theorem StoredAt.untouched {cell : Ptr} {b : Buf} {n : Nat} {m m' : Mem} (h : StoredAt cell b n m)
    (hu : Untouched b.ptr.block m m') {k : Nat} (hk : ∃ ys, Buf.Holds m' { b with len := k } ys) :
    m'.Owns cell.block cell.off cell.tag ∧ m'.valAt cell.block cell.off = some n ∧ ∃ ys, Buf.Holds m' { b with len := k } ys :=
  ⟨h.owns.of_slot (hu.other _ _ h.apart), (valAt_same (hu.other _ _ h.apart)).trans h.value, hk⟩

theorem ensures_load {cell : Ptr} {b : Buf} {n : Nat} {w : World} {S : World → Prop} (h : StoredAt cell b n w.mem) :
    Act.Ensures (Act.read cell) w (fun k w' => k = n ∧ w'.ask = w.ask ∧ StoredAt cell b n w'.mem) S := by
  obtain ⟨m', hr, ho, hv, _, _, hoth⟩ := h.owns.read h.value
  obtain ⟨ys, hy⟩ := h.holds
  exact Act.ensures_onMem hr ⟨rfl, rfl, h.apart, ho, hv, ys, Holds.same hy (.read hr) (fun _ _ => hoth _ _ (.inl h.apart.symm))⟩

theorem ensures_store {cell : Ptr} {b : Buf} {w : World} {S : World → Prop} (ha : cell.block ≠ b.ptr.block)
    (ho : w.mem.Owns cell.block cell.off cell.tag) {k : Nat} (hk : ∃ ys, Buf.Holds w.mem { b with len := k } ys) :
    Act.Ensures (Act.write cell k) w (fun _ w' => w'.ask = w.ask ∧ Stored cell b w'.mem) S := by
  obtain ⟨m', hw, ho', hv, _, _, hoth⟩ := ho.write k
  obtain ⟨ys, hy⟩ := hk
  exact Act.ensures_onMem (a := ()) (m := m') (by rw [hw]; rfl)
    ⟨rfl, k, ha, ho', hv, ys, Holds.same hy (.write hw) (fun _ _ => hoth _ _ (.inl ha.symm))⟩

theorem step_stored_ok {cell : Ptr} {b : Buf} {w : World} (h : Stored cell b w.mem) (hw : Fair w) (o : Op) :
    Act.Ensures (stepStored cell b o) w (fun _ w' => w'.ask = w.ask ∧ Stored cell b w'.mem) (fun w' => Stored cell b w'.mem) := by
  obtain ⟨n, h⟩ := h
  cases o with
  | read =>
    refine Act.ensures_bind (ensures_load h) ?_
    rintro _ w₁ ⟨rfl, ha₁, h₁⟩
    rename_i n
    have hw₁ := hw.same ha₁
    obtain ⟨ys, hy⟩ := h₁.holds
    refine Act.ensures_bind (R := fun r w' => w'.ask = w.ask ∧ StoredAt cell b n w'.mem ∧
        (r.toNat ≤ b.cap - n → 0 ≤ r → ∃ zs, Buf.Holds w'.mem { b with len := n + r.toNat } zs)) ?_ ?_
    · refine ensures_foreign_spare (b := { b with len := n }) hy (hw₁.inside _ _ _) (fun m' hh hu hg => ?_)
      obtain ⟨h1, h2, h3⟩ := h₁.untouched hu ⟨ys, hh⟩
      have hs : StoredAt cell b n m' := ⟨h.apart, h1, h2, h3⟩
      refine ⟨⟨ha₁, hs, fun hr h0 => ?_⟩, n, hs⟩
      obtain ⟨zs, hz, _⟩ := hg _ hr (fun i hi => hw₁.filled _ _ _ (by
        show _ ≤ ((b.cap - n : Nat) : Int)
        omega) i (by omega) (by
        show i < b.cap - n
        omega))
      exact ⟨zs, hz⟩
    · rintro r w₂ ⟨ha₂, h₂, hg⟩
      by_cases hr : r < 0
      · simp only [hr, ite_true]
        exact Act.ensures_pure ⟨ha₂, n, h₂⟩
      · simp only [hr, ite_false]
        refine Act.ensures_bind (R := fun _ w₃ => w₃ = w₂ ∧ r.toNat ≤ b.cap - n)
          (Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => ⟨n, h₂⟩)) ?_
        rintro _ _ ⟨rfl, hc⟩
        exact Act.ensures_mono (ensures_store h.apart h₂.owns (hg hc (by omega))) (fun _ _ ⟨e, hs⟩ => ⟨e.trans ha₂, hs⟩)
          (fun _ hs => hs)
  | clear =>
    obtain ⟨ys, hy⟩ := h.holds
    exact ensures_store h.apart h.owns ⟨_, Holds.shorter hy (Nat.zero_le _)⟩
  | get i =>
    refine Act.ensures_bind (ensures_load h) ?_
    rintro k w₁ ⟨rfl, ha₁, h₁⟩
    refine Act.ensures_bind (R := fun _ w₂ => w₂ = w₁ ∧ i < k) (Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => ⟨k, h₁⟩)) ?_
    rintro _ w₂ ⟨rfl, hi⟩
    obtain ⟨ys, hy⟩ := h₁.holds
    refine Act.ensures_bind (R := fun _ w₃ => w₃.ask = w.ask ∧ Stored cell b w₃.mem)
      (ensures_read (b := { b with len := k }) hy hi (fun _ m' _ hh hu => ?_)) (fun _ _ hs => Act.ensures_pure hs)
    obtain ⟨h1, h2, h3⟩ := h₁.untouched hu ⟨ys, hh⟩
    exact ⟨ha₁, k, h.apart, h1, h2, h3⟩
  | set i v =>
    refine Act.ensures_bind (ensures_load h) ?_
    rintro k w₁ ⟨rfl, ha₁, h₁⟩
    refine Act.ensures_bind (R := fun _ w₂ => w₂ = w₁ ∧ i < k) (Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => ⟨k, h₁⟩)) ?_
    rintro _ w₂ ⟨rfl, hi⟩
    obtain ⟨ys, hy⟩ := h₁.holds
    refine ensures_write (b := { b with len := k }) hy hi (fun m' hh hu => ?_)
    obtain ⟨h1, h2, h3⟩ := h₁.untouched hu ⟨_, hh⟩
    exact ⟨ha₁, k, h.apart, h1, h2, h3⟩

theorem stored_script_ok {cell : Ptr} {b : Buf} {w : World} (h : Stored cell b w.mem) (hw : Fair w) (ops : List Op) :
    Act.Ensures (scriptStored cell b ops) w (fun _ w' => Stored cell b w'.mem) (fun w' => Stored cell b w'.mem) := by
  induction ops generalizing w with
  | nil => exact Act.ensures_pure h
  | cons o os ih =>
    refine Act.ensures_bind (step_stored_ok h hw o) ?_
    rintro _ w' ⟨ha, hs⟩
    exact ih hs (hw.same ha)

def storeEarly (cell : Ptr) (b : Buf) : Act Unit := do
  let n ← Act.read cell
  let r ← Act.foreign (b.ptr.add n) (b.cap - n)
  if r < 0 then return ()
  Act.write cell (n + r.toNat)
  Act.guard (r.toNat ≤ b.cap - n)

def boastingWord : World := { boasting with mem := withWord (packed [] 1) 0 }

def boastingCell : Ptr := wordOf (packed [] 1)

theorem boasting_stored : Stored boastingCell (packedBuf [] 1) boastingWord.mem :=
  ⟨0, by decide, (withWord_word _ _).1, (withWord_word _ _).2, [], withWord_holds (packed_holds [] 1) Nat.zero_lt_one⟩

theorem early_store_fails : ∃ (w : World) (cell : Ptr) (b : Buf), Stored cell b w.mem ∧ Honest w ∧
    (∃ w', storeEarly cell b w = .stop w' ∧ ¬ Stored cell b w'.mem) ∧
    (do caught (storeEarly cell b); stepStored cell b (.get 3) : Act Unit) w = .ub := by
  refine ⟨boastingWord, boastingCell, packedBuf [] 1, boasting_stored, ⟨boasting_honest.inside, boasting_honest.filled⟩,
    ⟨_, rfl, ?_⟩, rfl⟩
  rintro ⟨n, _, _, hv, ys, hy⟩
  have h6 : some 6 = some n := hv
  cases h6
  exact absurd hy.room.len (by decide)

theorem late_store_survives : ∃ w', caught (stepStored boastingCell (packedBuf [] 1) .read) boastingWord = .ok () w' ∧
    Stored boastingCell (packedBuf [] 1) w'.mem := by
  have h := stored_script_ok boasting_stored (w := boastingWord) ⟨boasting_honest.fair.inside, boasting_honest.fair.filled⟩ [.read]
  exact ⟨_, rfl, h⟩

end Stored

end Boundary
