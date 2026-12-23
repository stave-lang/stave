import Model

open Model

namespace Boundary

def SameShape (m m' : Mem) : Prop :=
  ∀ (b : Nat) (B : MemBlock), m.blocks[b]? = some B → ∃ B' : MemBlock, m'.blocks[b]? = some B' ∧ B'.live = B.live ∧ B'.slots.length = B.slots.length

theorem SameShape.refl (m : Mem) : SameShape m m := fun _ B h => ⟨B, h, rfl, rfl⟩

theorem SameShape.trans {m₁ m₂ m₃ : Mem} (h : SameShape m₁ m₂) (h' : SameShape m₂ m₃) : SameShape m₁ m₃ := by
  intro b B hB
  obtain ⟨B₂, h1, h2, h3⟩ := h b B hB
  obtain ⟨B₃, h4, h5, h6⟩ := h' b B₂ h1
  exact ⟨B₃, h4, h5.trans h2, h6.trans h3⟩

theorem SameShape.putSlot (m : Mem) (b o : Nat) (s : Slot) : SameShape m (m.putSlot b o s) := by
  intro b' B hB
  unfold Mem.putSlot
  by_cases h : b = b'
  · subst h; exact ⟨{ B with slots := B.slots.set o s }, by simp [hB], rfl, by simp⟩
  · exact ⟨B, by simp [h, hB], rfl, rfl⟩

theorem SameShape.read {m m' : Mem} {p : Ptr} {v : Nat} (h : m.read p = some (v, m')) : SameShape m m' := by
  unfold Mem.read at h
  split at h
  · cases h
  · split at h
    · cases h; exact .putSlot _ _ _ _
    · cases h

theorem SameShape.write {m m' : Mem} {p : Ptr} {v : Nat} (h : m.write p v = some m') : SameShape m m' := by
  unfold Mem.write at h
  split at h
  · cases h
  · obtain ⟨ps, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .putSlot _ _ _ _

theorem SameShape.borrowSlots {p : Ptr} {q : Perm} : ∀ (n : Nat) {m m' : Mem}, m.borrowSlots p q n = some m' → SameShape m m'
  | 0, m, m', h => by cases h; exact .refl m
  | n + 1, m, m', h => by
    unfold Mem.borrowSlots at h
    split at h
    · cases h
    · split at h
      · exact (SameShape.putSlot _ _ _ _).trans (SameShape.borrowSlots n h)
      · cases h

theorem SameShape.borrow {m m' : Mem} {p r : Ptr} {n : Nat} {q : Perm} (h : m.borrow p n q = some (r, m')) :
    SameShape m m' := by
  unfold Mem.borrow at h
  obtain ⟨m₁, h1, h2⟩ := Option.map_eq_some_iff.mp h
  cases h2
  intro b B hB
  exact SameShape.borrowSlots n h1 b B hB

structure Untouched (blk : Nat) (m m' : Mem) : Prop where
  shape : SameShape m m'
  other : ∀ b o, b ≠ blk → m'.slotAt b o = m.slotAt b o

theorem Untouched.refl (blk : Nat) (m : Mem) : Untouched blk m m := ⟨.refl m, fun _ _ _ => rfl⟩

theorem Untouched.trans {blk : Nat} {m₁ m₂ m₃ : Mem} (h : Untouched blk m₁ m₂) (h' : Untouched blk m₂ m₃) :
    Untouched blk m₁ m₃ := ⟨h.shape.trans h'.shape, fun b o hb => (h'.other b o hb).trans (h.other b o hb)⟩

theorem poke_owned {m : Mem} {b o v : Nat} {t : Tag} (h : m.Owns b o t) : m.poke ⟨b, o, t⟩ v = m.write ⟨b, o, t⟩ v := by
  obtain ⟨s, hs, hp, _⟩ := h
  simp [Mem.poke, Mem.write, hs, Slot.touch, hp]

theorem valAt_same {m m' : Mem} {b o : Nat} (h : m'.slotAt b o = m.slotAt b o) : m'.valAt b o = m.valAt b o := by
  unfold Mem.valAt; rw [h]

structure Filling (m m' : Mem) (b lo n : Nat) (t : Tag) (ws : List (Ptr × Nat)) : Prop where
  owns : ∀ i u, Above u t → m.Owns b i u → m'.Owns b i u
  next : m'.next = m.next
  shape : SameShape m m'
  count : m'.blocks.length = m.blocks.length
  other : ∀ b' o', (b' ≠ b ∨ o' < lo ∨ lo + n ≤ o') → m'.slotAt b' o' = m.slotAt b' o'
  keeps : ∀ i, (m.valAt b i).isSome → (m'.valAt b i).isSome
  fills : ∀ i v, (⟨b, i, t⟩, v) ∈ ws → (m'.valAt b i).isSome
  fresh : m.Fresh → m'.Fresh

theorem owns_judged {m : Mem} {b o : Nat} {t u : Tag} {k : Kind} {s : Slot} {ps : Perms} {x : Option Nat}
    (hs : m.slotAt b o = some s) (hj : judge t k s.perms = some ps) (hu : Above u t) (h : m.Owns b o u) :
    (m.putSlot b o ⟨x, ps⟩).Owns b o u := by
  obtain ⟨s', hs', hp, ha⟩ := h
  rw [hs] at hs'
  cases hs'
  refine ⟨⟨x, ps⟩, Mem.slotAt_putSlot_same hs, ?_, ?_⟩
  · show (permOf ps u).isSome
    rw [judge_permOf hj]
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hp
    rw [hq]
    simp only [hu, ite_true, Option.bind_some]
    unfold permOf at hq
    cases hf : s.perms.find? (fun e => e.1 = u) with
    | none => rw [hf] at hq; cases hq
    | some e =>
      rw [hf] at hq; cases hq
      have h1 : e.1 = u := by simpa using List.find?_some hf
      have h2 := ha e (List.mem_of_find?_eq_some hf) (by rw [h1]; exact Above.refl u)
      cases k
      · exact Mem.child_write_read h2
      · exact h2
  · intro e' he' hab
    obtain ⟨e, he, h1, h2⟩ := judge_mem hj e' he'
    rw [← h1] at hab
    rcases h2 with ⟨_, hc⟩ | ⟨hn, _⟩
    · exact Mem.child_keeps (ha e he hab) hc
    · exact absurd (Above.trans hab hu) hn

theorem write_above {m m' : Mem} {b o v : Nat} {t u : Tag} (hw : m.write ⟨b, o, t⟩ v = some m') (hu : Above u t)
    (h : m.Owns b o u) : m'.Owns b o u := by
  obtain ⟨s, hs, _, _⟩ := id h
  unfold Mem.write at hw
  simp only [hs] at hw
  obtain ⟨ps, ht, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact owns_judged hs (Mem.touch_judge ht) hu h

theorem pokes_owned {b lo n : Nat} {t : Tag} : ∀ (ws : List (Ptr × Nat)) {m : Mem},
    (∀ e ∈ ws, e.1.block = b ∧ e.1.tag = t ∧ lo ≤ e.1.off ∧ e.1.off < lo + n) →
    (∀ i, lo ≤ i → i < lo + n → m.Owns b i t) → ∃ m', Act.pokes m ws = some m' ∧ Filling m m' b lo n t ws
  | [], m, _, _ => ⟨m, rfl, fun _ _ _ h => h, rfl, .refl m, rfl, fun _ _ _ => rfl, fun _ h => h,
      (fun _ _ h => by cases h), fun h => h⟩
  | (⟨b', o, t'⟩, v) :: ws, m, hin, ho => by
    obtain ⟨rfl, rfl, h1, h2⟩ := hin _ List.mem_cons_self
    simp only at h1 h2
    obtain ⟨m₁, hw, ho₁, hv, hn, hl, hoth⟩ := (ho o h1 h2).write v
    have habove : ∀ i u, Above u t' → m.Owns b' i u → m₁.Owns b' i u := fun i u hu hi => by
      by_cases he : i = o
      · subst he; exact write_above hw hu hi
      · exact hi.of_slot (hoth _ _ (.inr he))
    have howns : ∀ i, m.Owns b' i t' → m₁.Owns b' i t' := fun i hi => habove i t' (.refl t') hi
    have hkeep : ∀ i, (m.valAt b' i).isSome → (m₁.valAt b' i).isSome := fun i hi => by
      by_cases he : i = o
      · subst he; simp [hv]
      · rw [valAt_same (hoth _ _ (.inr he))]; exact hi
    obtain ⟨m', hp, H⟩ := pokes_owned ws (m := m₁) (fun e he => hin e (List.mem_cons_of_mem _ he))
      (fun i hi hi' => howns i (ho i hi hi'))
    refine ⟨m', by simp only [Act.pokes, poke_owned (ho o h1 h2), hw]; exact hp, ?_⟩
    exact {
      owns := fun i u hu hi => H.owns i u hu (habove i u hu hi)
      next := H.next.trans hn
      shape := (SameShape.write hw).trans H.shape
      count := H.count.trans hl
      other := fun b₂ o₂ h => (H.other b₂ o₂ h).trans (hoth b₂ o₂ (by
        rcases h with h | h | h
        · exact .inl h
        · exact .inr (by omega)
        · exact .inr (by omega)))
      keeps := fun i hi => H.keeps i (hkeep i hi)
      fills := fun i u hu => by
        rcases List.mem_cons.mp hu with he | hu
        · cases he; exact H.keeps _ (by simp [hv])
        · exact H.fills i u hu
      fresh := fun hf => H.fresh (hf.write hw) }

theorem ensures_foreign {p : Ptr} {n : Nat} {w : World} {m' : Mem} {Q : Int → World → Prop} {S : World → Prop}
    (hp : Act.pokes w.mem (w.ask w.time p n).writes = some m')
    (hs : S { w with mem := m', time := w.time + 1 })
    (hq : Q (w.ask w.time p n).ret { w with mem := m', time := w.time + 1 }) : Act.Ensures (Act.foreign p n) w Q S := by
  have he : Act.foreign p n w = if (w.ask w.time p n).stops then .stop { w with mem := m', time := w.time + 1 }
      else .ok (w.ask w.time p n).ret { w with mem := m', time := w.time + 1 } := by
    unfold Act.foreign
    simp only [Act.bind_def, Act.reply, Act.onMem, hp, Option.map_some]
    cases (w.ask w.time p n).stops <;> rfl
  unfold Act.Ensures
  rw [he]
  cases (w.ask w.time p n).stops
  · exact hq
  · exact hs

theorem foreign_ub {p : Ptr} {n : Nat} {w : World} (hp : Act.pokes w.mem (w.ask w.time p n).writes = none) :
    Act.foreign p n w = .ub := by
  unfold Act.foreign
  simp only [Act.bind_def, Act.reply, Act.onMem, hp, Option.map_none]

theorem holds_of_some {m : Mem} {b : Buf} (hr : b.Room m) (h : ∀ i, i < b.len → (m.valAt b.ptr.block i).isSome) :
    ∃ ys, b.Holds m ys := by
  refine ⟨(List.range b.len).map (fun i => (m.valAt b.ptr.block i).getD 0), hr, by simp, ?_⟩
  intro i hi
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h i hi)
  simp [hi, hv]

theorem Holds.some {m : Mem} {b : Buf} {xs : List Nat} (h : b.Holds m xs) {i : Nat} (hi : i < b.len) :
    ∃ v, xs[i]? = some v ∧ m.valAt b.ptr.block i = some v := by
  have hlt : i < xs.length := by have := h.len; omega
  exact ⟨xs[i], by simp [hlt], by rw [h.elems i hi]; simp [hlt]⟩

theorem Room.shape {m m' : Mem} {b : Buf} (h : b.Room m) (hs : SameShape m m')
    (ho : ∀ i, m.Owns b.ptr.block i b.ptr.tag → m'.Owns b.ptr.block i b.ptr.tag) : b.Room m' where
  len := h.len
  off := h.off
  root := h.root
  owns := fun i hi => ho i (h.owns i hi)
  exact := fun hc => by
    obtain ⟨B, h1, h2, h3⟩ := h.exact hc
    obtain ⟨B', h4, h5, h6⟩ := hs _ B h1
    exact ⟨B', h4, h5.trans h2, h6.trans h3⟩

theorem Holds.shape {m m' : Mem} {b : Buf} {xs : List Nat} (h : b.Holds m xs) (hs : SameShape m m')
    (ho : ∀ i, m.Owns b.ptr.block i b.ptr.tag → m'.Owns b.ptr.block i b.ptr.tag)
    (hv : ∀ i, i < b.len → m'.valAt b.ptr.block i = m.valAt b.ptr.block i) : b.Holds m' xs where
  room := Room.shape h.room hs ho
  len := h.len
  elems := fun i hi => (hv i hi).trans (h.elems i hi)

theorem Holds.shorter {m : Mem} {b : Buf} {xs : List Nat} (h : b.Holds m xs) {n : Nat} (hn : n ≤ b.len) :
    Buf.Holds m { b with len := n } (xs.take n) where
  room := { len := Nat.le_trans hn h.room.len, off := h.room.off, root := h.room.root, owns := h.room.owns, exact := h.room.exact }
  len := by have := h.len; simp; omega
  elems := fun i hi => by
    have hi' : i < n := hi
    have h1 := h.elems i (by omega)
    simp only [List.getElem?_take, hi', ite_true]
    exact h1

theorem Room.same {m m' : Mem} {b : Buf} (h : b.Room m) (hs : SameShape m m')
    (he : ∀ i, i < b.cap → m'.slotAt b.ptr.block i = m.slotAt b.ptr.block i) : b.Room m' where
  len := h.len
  off := h.off
  root := h.root
  owns := fun i hi => (h.owns i hi).of_slot (he i hi)
  exact := fun hc => by
    obtain ⟨B, h1, h2, h3⟩ := h.exact hc
    obtain ⟨B', h4, h5, h6⟩ := hs _ B h1
    exact ⟨B', h4, h5.trans h2, h6.trans h3⟩

theorem Holds.same {m m' : Mem} {b : Buf} {xs : List Nat} (h : b.Holds m xs) (hs : SameShape m m')
    (he : ∀ i, i < b.cap → m'.slotAt b.ptr.block i = m.slotAt b.ptr.block i) : b.Holds m' xs where
  room := Room.same h.room hs he
  len := h.len
  elems := fun i hi => (valAt_same (he i (Nat.lt_of_lt_of_le hi h.room.len))).trans (h.elems i hi)

theorem alloc_shape (m : Mem) (n : Nat) : SameShape m (m.alloc n).2 := fun b B hB =>
  ⟨B, by
    have := (List.getElem?_eq_some_iff.mp hB).1
    simpa [Mem.alloc, List.getElem?_append_left this] using hB, rfl, rfl⟩

theorem Room.block {m : Mem} {b : Buf} (h : b.Room m) {i : Nat} (hi : i < b.cap) : b.ptr.block < m.blocks.length := by
  obtain ⟨s, hs, _⟩ := h.owns i hi
  exact Mem.slotAt_lt hs

def Owned (m : Mem) (b : Buf) : Prop := Buf.Room m { b with len := 0 }

theorem Room.owned {m : Mem} {b : Buf} (h : b.Room m) : Owned m b :=
  { len := Nat.zero_le _, off := h.off, root := h.root, owns := h.owns, exact := h.exact }

theorem Owned.same {m : Mem} {b b' : Buf} (h : Owned m b') (hp : b'.ptr = b.ptr) (hc : b'.cap = b.cap) : Owned m b := by
  unfold Owned at h ⊢
  rw [hp, hc] at h
  exact h

theorem owned_iff {m : Mem} {b : Buf} :
    Owned m b ↔ ∃ n, n ≤ b.cap ∧ ∃ ys, Buf.Holds m { b with len := n } ys :=
  ⟨fun h => ⟨0, Nat.zero_le _, [], h, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
    fun ⟨_, _, _, h⟩ => ⟨Nat.zero_le _, h.room.off, h.room.root, h.room.owns, h.room.exact⟩⟩

theorem add_ptr {b : Buf} (h : b.ptr.off = 0) (i : Nat) : b.ptr.add i = ⟨b.ptr.block, i, b.ptr.tag⟩ := by
  simp [Ptr.add, h]

theorem read_step {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) {i : Nat} (hi : i < b.len) :
    ∃ v m', xs[i]? = some v ∧ Act.read (b.ptr.add i) w = .ok v { w with mem := m' } ∧ b.Holds m' xs ∧
      Untouched b.ptr.block w.mem m' := by
  obtain ⟨v, hx, hv⟩ := Holds.some h hi
  obtain ⟨m', hr, ho, hv', hn, _, hoth⟩ := (h.room.owns i (Nat.lt_of_lt_of_le hi h.room.len)).read hv
  refine ⟨v, m', hx, ?_, ?_, .read hr, fun b' o' hb => hoth b' o' (.inl hb)⟩
  · simp only [Act.read, Act.onMem, add_ptr h.room.off, hr]
  · refine Holds.shape h (.read hr) (fun j hj => ?_) (fun j _ => ?_)
    · by_cases he : j = i
      · subst he; exact ho
      · exact hj.of_slot (hoth _ _ (.inr he))
    · by_cases he : j = i
      · subst he; rw [hv, hv']
      · exact valAt_same (hoth _ _ (.inr he))

theorem ensures_read {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) {i : Nat} (hi : i < b.len)
    {Q : Nat → World → Prop} {S : World → Prop}
    (hq : ∀ v m', xs[i]? = some v → b.Holds m' xs → Untouched b.ptr.block w.mem m' → Q v { w with mem := m' }) :
    Act.Ensures (Act.read (b.ptr.add i)) w Q S := by
  obtain ⟨v, m', h1, h2, h3, h4⟩ := read_step h hi
  unfold Act.Ensures
  rw [h2]; exact hq v m' h1 h3 h4

theorem ensures_write {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) {i v : Nat} (hi : i < b.len)
    {Q : Unit → World → Prop} {S : World → Prop}
    (hq : ∀ m', b.Holds m' (xs.set i v) → Untouched b.ptr.block w.mem m' → Q () { w with mem := m' }) :
    Act.Ensures (Act.write (b.ptr.add i) v) w Q S := by
  obtain ⟨m', hw, ho, hv, hn, _, hoth⟩ := (h.room.owns i (Nat.lt_of_lt_of_le hi h.room.len)).write v
  have hlen := h.len
  refine Act.ensures_onMem (a := ()) (m := m') (by rw [add_ptr h.room.off, hw]; rfl)
    (hq m' ?_ ⟨.write hw, fun b' o' hb => hoth b' o' (.inl hb)⟩)
  exact {
    room := Room.shape h.room (.write hw) (fun j hj => by
      by_cases he : j = i
      · subst he; exact ho
      · exact hj.of_slot (hoth _ _ (.inr he)))
    len := by simp [hlen]
    elems := fun j hj => by
      by_cases he : j = i
      · subst he; rw [hv]; simp [show j < xs.length by omega]
      · rw [valAt_same (hoth _ _ (.inr he)), h.elems j hj]
        simp [Ne.symm he] }

def packed (xs : List Nat) (k : Nat) : Mem :=
  ⟨[⟨true, xs.map (fun v => ⟨some v, [([0], .active)]⟩) ++ List.replicate k ⟨none, [([0], .active)]⟩⟩], 1⟩

def packedBuf (xs : List Nat) (k : Nat) : Buf := ⟨⟨0, 0, [0]⟩, xs.length, xs.length + k⟩

theorem packed_slot {xs : List Nat} {k i : Nat} (hi : i < xs.length + k) :
    (packed xs k).slotAt 0 i = some ⟨xs[i]?, [([0], .active)]⟩ := by
  simp only [Mem.slotAt, packed, List.getElem?_cons_zero, ite_true, List.getElem?_append, List.length_map,
    List.getElem?_map, List.getElem?_replicate]
  by_cases h : i < xs.length
  · simp [h]
  · simp [h, show i - xs.length < k by omega]

theorem packed_holds (xs : List Nat) (k : Nat) : (packedBuf xs k).Holds (packed xs k) xs where
  room := {
    len := by simp [packedBuf]
    off := rfl
    root := rfl
    owns := fun i hi => ⟨_, packed_slot hi, by simp [permOf, packedBuf], by
      intro e he _; simp at he; subst he; rfl⟩
    exact := fun _ => ⟨_, rfl, rfl, by simp [packedBuf]⟩ }
  len := rfl
  elems := fun i hi => by
    have hi' : i < xs.length := hi
    simp [Mem.valAt, packedBuf, packed_slot (show i < xs.length + k by omega)]

theorem packed_fresh (xs : List Nat) (k : Nat) : (packed xs k).Fresh := by
  intro b o s hs e he n hn
  have hs0 := hs
  unfold Mem.slotAt packed at hs
  cases b with
  | succ b => simp at hs
  | zero =>
    have hlt : o < xs.length + k := by
      simp only [List.getElem?_cons_zero, ite_true] at hs
      have := (List.getElem?_eq_some_iff.mp hs).1
      simpa using this
    rw [packed_slot hlt] at hs0
    cases hs0
    simp at he; subst he; simp at hn; subst hn
    exact Nat.zero_lt_one

def withWord (m : Mem) (v : Nat) : Mem :=
  ⟨m.blocks ++ [⟨true, [⟨some v, [([m.next], .active)]⟩]⟩], m.next + 1⟩

def wordOf (m : Mem) : Ptr := ⟨m.blocks.length, 0, [m.next]⟩

theorem withWord_slot {m : Mem} {v b o : Nat} (hb : b < m.blocks.length) : (withWord m v).slotAt b o = m.slotAt b o := by
  simp [withWord, Mem.slotAt, List.getElem?_append_left hb]

theorem withWord_word (m : Mem) (v : Nat) : (withWord m v).Owns (wordOf m).block (wordOf m).off (wordOf m).tag ∧
    (withWord m v).valAt (wordOf m).block (wordOf m).off = some v := by
  have hs : (withWord m v).slotAt m.blocks.length 0 = some ⟨some v, [([m.next], .active)]⟩ := by
    simp [withWord, Mem.slotAt]
  exact ⟨⟨_, hs, by simp [permOf, wordOf], by intro e he _; simp at he; subst he; rfl⟩, by simp [Mem.valAt, wordOf, hs]⟩

theorem withWord_fresh {m : Mem} {v : Nat} (h : m.Fresh) : (withWord m v).Fresh := by
  intro b o s hs e he n hn
  show n < m.next + 1
  by_cases hb : b < m.blocks.length
  · rw [withWord_slot hb] at hs
    exact Nat.lt_succ_of_lt (h b o s hs e he n hn)
  · have hlen := Mem.slotAt_lt hs
    simp only [withWord, List.length_append, List.length_singleton] at hlen
    have hb' : b = m.blocks.length := by omega
    subst hb'
    have ho : o = 0 := by
      cases o with
      | zero => rfl
      | succ o => simp [withWord, Mem.slotAt] at hs
    subst ho
    simp [withWord, Mem.slotAt] at hs
    subst hs
    simp at he
    subst he
    simp at hn
    omega

theorem withWord_shape (m : Mem) (v : Nat) : SameShape m (withWord m v) := fun b B hB =>
  ⟨B, by
    have := (List.getElem?_eq_some_iff.mp hB).1
    simpa [withWord, List.getElem?_append_left this] using hB, rfl, rfl⟩

theorem withWord_holds {m : Mem} {v : Nat} {b : Buf} {xs : List Nat} (h : b.Holds m xs) (hb : b.ptr.block < m.blocks.length) :
    b.Holds (withWord m v) xs :=
  Holds.shape h (withWord_shape m v) (fun _ ho => ho.of_slot (withWord_slot hb)) (fun _ _ => valAt_same (withWord_slot hb))

end Boundary
