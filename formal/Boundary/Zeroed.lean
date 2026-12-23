import Boundary.Counts

open Model

namespace Boundary

section Zeroed

def Known (m : Mem) (b : Buf) : Prop := ∀ i, i < b.cap → (m.valAt b.ptr.block i).isSome

theorem ensures_foreign_known {w : World} {b : Buf} (hr : b.Room w.mem) (hk : Known w.mem b)
    (hi : Inside (spare b) (b.cap - b.len) (w.ask w.time (spare b) (b.cap - b.len))) {Q : Int → World → Prop}
    {S : World → Prop}
    (hq : ∀ m' r, b.Room m' → Known m' b → Q r { w with mem := m', time := w.time + 1 } ∧
      S { w with mem := m', time := w.time + 1 }) :
    Act.Ensures (Act.foreign (spare b) (b.cap - b.len)) w Q S := by
  have hroom := hr.len
  rw [spare_eq hr.off] at hi ⊢
  obtain ⟨m', hp, H⟩ := pokes_owned (b := b.ptr.block) (lo := b.len) (n := b.cap - b.len) (t := b.ptr.tag) _ (m := w.mem)
    hi (fun i _ h2 => hr.owns i (by omega))
  have key := fun r => hq m' r (Room.shape hr H.shape (fun i => H.owns i _ (Above.refl _))) (fun i hi => H.keeps i (hk i hi))
  exact ensures_foreign hp (key 0).2 (key _).1

theorem Room.resized {m : Mem} {b : Buf} (h : b.Room m) {n : Nat} (hn : n ≤ b.cap) : Buf.Room m { b with len := n } :=
  Room.grown h hn (.refl m) (fun _ ho => ho)

theorem Known.holds {m : Mem} {b : Buf} (hk : Known m b) (hr : b.Room m) : ∃ ys, b.Holds m ys :=
  holds_of_some hr (fun i hi => hk i (Nat.lt_of_lt_of_le hi hr.len))

theorem known_step {w w' : World} {b : Buf} (hk : Known w.mem b) {i : Nat}
    (hs : ∀ j, j ≠ i → w'.mem.valAt b.ptr.block j = w.mem.valAt b.ptr.block j) (hi : (w'.mem.valAt b.ptr.block i).isSome) :
    Known w'.mem b := by
  intro j hj
  by_cases h : j = i
  · subst h; exact hi
  · rw [hs j h]; exact hk j hj

structure Clean (b : Buf) (w' : World) : Prop where
  known : Known w'.mem b
  owned : Owned w'.mem b

theorem tidy_step_ok {w : World} {b : Buf} (hr : b.Room w.mem) (hk : Known w.mem b) (hw : Tidy w) (o : Op) :
    Act.Ensures (step true b o) w (fun b' w' => w'.ask = w.ask ∧ b'.ptr = b.ptr ∧ b'.cap = b.cap ∧ b'.Room w'.mem ∧
      Known w'.mem b) (Clean b) := by
  obtain ⟨xs, h⟩ := hk.holds hr
  cases o with
  | read =>
    refine Act.ensures_bind (R := fun _ w' => w'.ask = w.ask ∧ b.Room w'.mem ∧ Known w'.mem b) ?_ ?_
    · exact ensures_foreign_known hr hk (hw.inside _ _ _) (fun m' r h1 h2 => ⟨⟨rfl, h1, h2⟩, h2, Room.owned h1⟩)
    · intro r w' ⟨ha, hr', hk'⟩
      by_cases h0 : r < 0
      · simp only [h0, ite_true]
        exact Act.ensures_pure ⟨ha, rfl, rfl, hr', hk'⟩
      · simp only [h0, ite_false]
        refine Act.ensures_bind (R := fun _ w₂ => w₂ = w' ∧ r.toNat ≤ b.cap - b.len) ?_ ?_
        · exact Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => ⟨hk', Room.owned hr'⟩)
        · rintro _ _ ⟨rfl, hc⟩
          have := hr.len
          exact Act.ensures_pure ⟨ha, rfl, rfl, Room.resized hr' (by omega), hk'⟩
  | clear => exact Act.ensures_pure ⟨rfl, rfl, rfl, Room.resized hr (Nat.zero_le _), hk⟩
  | get i =>
    refine Act.ensures_bind (R := fun _ w₂ => w₂ = w ∧ i < b.len) ?_ ?_
    · exact Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => ⟨hk, Room.owned hr⟩)
    · rintro _ w₁ ⟨rfl, hi⟩
      obtain ⟨v, _, hv⟩ := Holds.some h hi
      obtain ⟨m', hm, h1, h2, _, _, hoth⟩ := (hr.owns i (Nat.lt_of_lt_of_le hi hr.len)).read hv
      refine Act.ensures_bind (R := fun _ w₂ => w₂ = { w₁ with mem := m' }) (Act.ensures_onMem (a := v) (m := m')
        (by rw [add_ptr hr.off, hm]) rfl) ?_
      rintro _ _ rfl
      refine Act.ensures_pure ⟨rfl, rfl, rfl, Room.shape hr (.read hm) (fun j hj => ?_), ?_⟩
      · by_cases he : j = i
        · subst he; exact h1
        · exact hj.of_slot (hoth _ _ (.inr he))
      · exact known_step (w := w₁) (w' := { w₁ with mem := m' }) hk (fun j hj => valAt_same (hoth _ _ (.inr hj))) (by
          show (m'.valAt b.ptr.block i).isSome
          rw [h2]; rfl)
  | set i v =>
    refine Act.ensures_bind (R := fun _ w₂ => w₂ = w ∧ i < b.len) ?_ ?_
    · exact Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => ⟨hk, Room.owned hr⟩)
    · rintro _ w₁ ⟨rfl, hi⟩
      obtain ⟨m', hm, h1, h2, _, _, hoth⟩ := (hr.owns i (Nat.lt_of_lt_of_le hi hr.len)).write v
      refine Act.ensures_bind (R := fun _ w₂ => w₂ = { w₁ with mem := m' }) (Act.ensures_onMem (a := ()) (m := m')
        (by rw [add_ptr hr.off, hm]; rfl) rfl) ?_
      rintro _ _ rfl
      refine Act.ensures_pure ⟨rfl, rfl, rfl, Room.shape hr (.write hm) (fun j hj => ?_), ?_⟩
      · by_cases he : j = i
        · subst he; exact h1
        · exact hj.of_slot (hoth _ _ (.inr he))
      · exact known_step (w := w₁) (w' := { w₁ with mem := m' }) hk (fun j hj => valAt_same (hoth _ _ (.inr hj))) (by
          show (m'.valAt b.ptr.block i).isSome
          rw [h2]; rfl)

theorem zeroed_script_ok {w : World} {b : Buf} (hr : b.Room w.mem) (hk : Known w.mem b) (hw : Tidy w) (ops : List Op) :
    Act.Ensures (script true b ops) w (fun b' w' => b'.ptr = b.ptr ∧ b'.cap = b.cap ∧ Known w'.mem b ∧
      ∃ ys, b'.Holds w'.mem ys) (Clean b) := by
  induction ops generalizing w b with
  | nil => exact Act.ensures_pure ⟨rfl, rfl, hk, hk.holds hr⟩
  | cons o os ih =>
    refine Act.ensures_bind (tidy_step_ok hr hk hw o) ?_
    rintro b' w' ⟨ha, hp, hc, hr', hk'⟩
    have hk₂ : Known w'.mem b' := by intro i hi; rw [hp]; exact hk' i (by rw [← hc]; exact hi)
    have back : ∀ {w₂ : World}, Known w₂.mem b' → Known w₂.mem b := fun h i hi => by rw [← hp]; exact h i (by rw [hc]; exact hi)
    refine Act.ensures_mono (ih hr' hk₂ (hw.same ha)) ?_ ?_
    · rintro b₂ w₂ ⟨hp₂, hc₂, hk₃, hy⟩
      exact ⟨hp₂.trans hp, hc₂.trans hc, back hk₃, hy⟩
    · rintro w₂ ⟨hk₃, h⟩
      exact ⟨back hk₃, h.same hp hc⟩

def zeroFrom (b : Buf) : Nat → Nat → Act Unit
  | 0, _ => return ()
  | n + 1, i => do
    Act.write (b.ptr.add i) 0
    zeroFrom b n (i + 1)

theorem zero_from_ok {b : Buf} : ∀ (n i : Nat) {w : World}, b.Room w.mem → i + n = b.cap →
    (∀ j, j < i → (w.mem.valAt b.ptr.block j).isSome) →
    Act.Ensures (zeroFrom b n i) w (fun _ w' => w'.ask = w.ask ∧ b.Room w'.mem ∧ Known w'.mem b) (fun _ => False)
  | 0, i, w, hr, hn, hk => Act.ensures_pure ⟨rfl, hr, fun j hj => hk j (by omega)⟩
  | n + 1, i, w, hr, hn, hk => by
    unfold zeroFrom
    obtain ⟨m', hm, h1, h2, _, _, hoth⟩ := (hr.owns i (by omega)).write 0
    refine Act.ensures_bind (R := fun _ w₂ => w₂ = { w with mem := m' }) (Act.ensures_onMem (a := ()) (m := m')
      (by rw [add_ptr hr.off, hm]; rfl) rfl) ?_
    rintro _ _ rfl
    refine zero_from_ok n (i + 1) (w := { w with mem := m' }) (Room.shape hr (.write hm) (fun j hj => ?_)) (by omega) (fun j hj => ?_)
    · by_cases he : j = i
      · subst he; exact h1
      · exact hj.of_slot (hoth _ _ (.inr he))
    · show (m'.valAt b.ptr.block j).isSome
      by_cases he : j = i
      · subst he; rw [h2]; rfl
      · rw [valAt_same (hoth _ _ (.inr he))]; exact hk j (by omega)

def zeroedScript (b : Buf) (ops : List Op) : Act Buf := do
  zeroFrom b (b.cap - b.len) b.len
  script true b ops

theorem zeroing_replaces_filled {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (hw : Tidy w) (ops : List Op) :
    Act.Ensures (zeroedScript b ops) w (fun b' w' => b'.ptr = b.ptr ∧ b'.cap = b.cap ∧ ∃ ys, b'.Holds w'.mem ys) (Clean b) := by
  have hroom := h.room.len
  refine Act.ensures_bind (Act.ensures_mono (zero_from_ok (b.cap - b.len) b.len h.room (by omega) (fun j hj => ?_))
    (fun _ _ hq => hq) (fun _ hf => hf.elim)) ?_
  · obtain ⟨v, _, hv⟩ := Holds.some h hj
    rw [hv]; rfl
  · rintro _ w' ⟨ha, hr, hk⟩
    exact Act.ensures_mono (zeroed_script_ok hr hk (hw.same ha) ops) (fun _ _ ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4⟩) (fun _ hs => hs)

end Zeroed

end Boundary
