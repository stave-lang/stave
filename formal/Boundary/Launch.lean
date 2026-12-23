import Boundary.Lend

open Model

namespace Boundary

section Launch

def pending (r : Ptr) (n : Nat) : Nat → Act Unit
  | 0 => return ()
  | k + 1 => do
    let _ ← Act.foreign r n
    pending r n k

def copyThen (strict : Bool) (b c : Buf) (busy i v : Nat) : Act Nat := do
  let r ← Act.borrow b.ptr b.len .reserved
  pending r b.len busy
  let s ← Act.foreign r b.len
  if strict then Act.guard (s = 0)
  Act.guard (i < b.len)
  Act.write (b.ptr.add i) v
  let _ ← if s = 0 then Act.foreign c.ptr c.cap else Act.foreign r b.len
  Act.read (b.ptr.add i)

def copyDropped (b : Buf) (i v : Nat) : Act Nat := do
  let r ← Act.borrow b.ptr b.len .reserved
  let _ ← Act.foreign r b.len
  Act.guard (i < b.len)
  Act.write (b.ptr.add i) v
  let _ ← Act.foreign r b.len
  Act.read (b.ptr.add i)

structure Lent (b : Buf) (r : Ptr) (m : Mem) : Prop where
  owner : ∃ ys, b.Holds m ys
  place : r.block = b.ptr.block ∧ r.off = 0 ∧ Above b.ptr.tag r.tag
  device : ∀ i, i < b.len → m.Owns b.ptr.block i r.tag

theorem lent_step {w : World} {b : Buf} {r : Ptr} (h : Lent b r w.mem) (hw : Honest w) :
    Act.Ensures (Act.foreign r b.len) w (fun _ w' => w'.ask = w.ask ∧ Untouched b.ptr.block w.mem w'.mem ∧ Lent b r w'.mem) := by
  obtain ⟨⟨ys, hy⟩, ⟨h1, h2, h3⟩, hd⟩ := h
  have hin := hw.inside w.time r b.len
  unfold Inside at hin
  rw [h1, h2] at hin
  obtain ⟨m', hp, H⟩ := pokes_owned (b := b.ptr.block) (lo := 0) (n := b.len) (t := r.tag) _ (m := w.mem) hin
    (fun i _ hi => hd i (by omega))
  refine ensures_foreign hp trivial ⟨rfl, ⟨H.shape, fun b' o' hb => H.other b' o' (.inl hb)⟩, ?_, ⟨h1, h2, h3⟩,
    fun i hi => H.owns i _ (Above.refl _) (hd i hi)⟩
  refine holds_of_some (Room.shape hy.room H.shape (fun i => H.owns i _ h3)) (fun i hi => H.keeps i ?_)
  obtain ⟨v, _, hv⟩ := Holds.some hy hi
  rw [hv]; rfl

theorem pending_ok {b : Buf} {r : Ptr} : ∀ (k : Nat) {w : World}, Lent b r w.mem → Honest w →
    Act.Ensures (pending r b.len k) w (fun _ w' => w'.ask = w.ask ∧ Untouched b.ptr.block w.mem w'.mem ∧ Lent b r w'.mem)
  | 0, _, h, _ => Act.ensures_pure ⟨rfl, .refl _ _, h⟩
  | k + 1, w, h, hw => by
    refine Act.ensures_bind (lent_step h hw) ?_
    rintro _ w₁ ⟨e₁, u₁, h₁⟩
    exact Act.ensures_mono (pending_ok k h₁ (hw.same e₁)) (fun _ _ ⟨e₂, u₂, h₂⟩ => ⟨e₂.trans e₁, u₁.trans u₂, h₂⟩) (fun _ h => h)

theorem lent_start {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (hf : w.mem.Fresh) :
    Act.Ensures (Act.borrow b.ptr b.len .reserved) w (fun r w' => w'.ask = w.ask ∧ Untouched b.ptr.block w.mem w'.mem ∧
      Lent b r w'.mem) := by
  obtain ⟨m', hb, _, _, _, hv, hown, hchild, _, hoth⟩ := Mem.borrow_owned (p := b.ptr) (n := b.len) (q := .reserved) hf
    (fun i hi => by rw [h.room.off, Nat.zero_add]; exact h.room.owns i (Nat.lt_of_lt_of_le hi h.room.len))
  refine Act.ensures_onMem hb ⟨rfl, ⟨.borrow hb, fun b' o' hne => hoth b' o' (.inl hne)⟩,
    ⟨xs, Holds.shape h (.borrow hb) (fun i hi => hown _ _ _ hi) (fun i _ => hv _ _)⟩,
    ⟨rfl, h.room.off, List.suffix_cons _ _⟩, fun i hi => ?_⟩
  have := hchild rfl i hi
  rwa [h.room.off, Nat.zero_add] at this

theorem copy_waited_ok {w : World} {b c : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (hc : c.Room w.mem)
    (hne : c.ptr.block ≠ b.ptr.block) (hf : w.mem.Fresh) (hw : Honest w) (busy i v : Nat) :
    Act.Ensures (copyThen true b c busy i v) w (fun a w' => a = v ∧ ∃ ys, b.Holds w'.mem ys) := by
  refine Act.ensures_bind (lent_start h hf) ?_
  rintro r w₁ ⟨e₁, u₁, h₁⟩
  refine Act.ensures_bind (pending_ok busy h₁ (hw.same e₁)) ?_
  rintro _ w₂ ⟨e₂, u₂, h₂⟩
  refine Act.ensures_bind (lent_step h₂ (hw.same (e₂.trans e₁))) ?_
  rintro s w₃ ⟨e₃, u₃, h₃⟩
  have hw₃ : Honest w₃ := hw.same (e₃.trans (e₂.trans e₁))
  have hu₃ := u₁.trans (u₂.trans u₃)
  have hc₃ : c.Room w₃.mem := Room.same hc hu₃.shape (fun _ _ => hu₃.other _ _ hne)
  obtain ⟨⟨ys, hy⟩, _, _⟩ := h₃
  refine Act.ensures_bind (R := fun _ w' => w' = w₃ ∧ s = 0) (Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => trivial)) ?_
  rintro _ w₄ ⟨rfl, rfl⟩
  refine Act.ensures_bind (R := fun _ w' => w' = w₄ ∧ i < b.len)
    (Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => trivial)) ?_
  rintro _ w₅ ⟨rfl, hi⟩
  refine Act.ensures_bind (R := fun _ w' => w'.ask = w₅.ask ∧ b.Holds w'.mem (ys.set i v) ∧ c.Room w'.mem)
    (ensures_write hy hi (fun m' hh hu => ⟨rfl, hh, Room.same hc₃ hu.shape (fun _ _ => hu.other _ _ hne)⟩)) ?_
  rintro _ w₆ ⟨e₆, h₆, hc₆⟩
  refine Act.ensures_bind (R := fun _ w' => b.Holds w'.mem (ys.set i v))
    (Act.ensures_mono (ensures_called (p := c.ptr) (fun j _ hj => hc₆.owns j (by rw [hc₆.off] at hj; omega)) (hw₃.same e₆).tidy)
      (fun _ _ k => Holds.same h₆ k.other.shape (fun _ _ => k.other.other _ _ hne.symm)) (fun _ _ => trivial)) ?_
  rintro _ w₇ h₇
  refine ensures_read h₇ hi (fun a m' ha hh _ => ⟨?_, _, hh⟩)
  have : i < ys.length := by have := hy.len; omega
  simpa [this] using ha.symm

def lasting (s : Int) : World := { mem := packed [7] 0, ask := fun _ p n => { ret := s, writes := fill p n } }

theorem lasting_honest (s : Int) : Honest (lasting s) :=
  ⟨fun _ p n => fill_inside p n rfl, fun _ p n => fill_filled p n rfl⟩

theorem copy_dropped_fails : ∃ (w : World) (b : Buf) (xs : List Nat) (i v : Nat),
    b.Holds w.mem xs ∧ w.mem.Fresh ∧ Honest w ∧ copyDropped b i v w = .ub :=
  ⟨lasting 0, packedBuf [7] 0, [7], 0, 1, packed_holds [7] 0, packed_fresh [7] 0, lasting_honest 0, rfl⟩

theorem copy_after_failed_wait_fails : ∃ (w : World) (b : Buf) (xs : List Nat) (busy i v : Nat),
    b.Holds w.mem xs ∧ w.mem.Fresh ∧ Honest w ∧ ∀ c, copyThen false b c busy i v w = .ub :=
  ⟨lasting 1, packedBuf [7] 0, [7], 1, 0, 1, packed_holds [7] 0, packed_fresh [7] 0, lasting_honest 1, fun _ => rfl⟩

end Launch

end Boundary
