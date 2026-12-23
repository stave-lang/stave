import Buffers.Defs

open Model

namespace Buffers

def alive (m : Mem) (B : Nat) : Bool := (m.blocks[B]?).any (·.live)

theorem slotAt_dead {m : Mem} {B i : Nat} (h : alive m B = false) : m.slotAt B i = none := by
  unfold alive at h
  unfold Mem.slotAt
  cases hB : m.blocks[B]? with
  | none => rfl
  | some K => rw [hB] at h; simp only [Option.any_some] at h; simp [h]

theorem alive_past {m : Mem} {B : Nat} (h : m.blocks.length ≤ B) : alive m B = false := by
  unfold alive; rw [List.getElem?_eq_none h]; rfl

structure Only (m m' : Mem) (B o : Nat) : Prop where
  size : m'.blocks.length = m.blocks.length
  other : ∀ b' o', (b' ≠ B ∨ o' ≠ o) → m'.slotAt b' o' = m.slotAt b' o'
  live : ∀ b', alive m' b' = alive m b'
  fresh : m.Fresh → m'.Fresh

theorem only_put {m : Mem} {b o : Nat} {s : Slot} (hf : m.Fresh → (m.putSlot b o s).Fresh) :
    Only m (m.putSlot b o s) b o := by
  refine ⟨by simp [Mem.putSlot], fun b' o' hne => Mem.slotAt_putSlot_other hne, fun b' => ?_, hf⟩
  unfold alive Mem.putSlot
  rw [List.getElem?_modify]
  cases m.blocks[b']? with
  | none => rfl
  | some K => simp only [Option.map_eq_map, Option.map_some, Option.any_some]; split <;> rfl

theorem only_write {m m' : Mem} {p : Ptr} {v : Nat} (h : m.write p v = some m') : Only m m' p.block p.off := by
  have hf := fun hf : m.Fresh => hf.write h
  unfold Mem.write at h
  cases hs : m.slotAt p.block p.off with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    cases ht : s.touch p.tag .write with
    | none => simp [ht] at h
    | some ps => simp only [ht, Option.map_some, Option.some.injEq] at h; subst h; exact only_put hf

theorem only_read {m m' : Mem} {p : Ptr} {v : Nat} (h : m.read p = some (v, m')) : Only m m' p.block p.off := by
  have hf := fun hf : m.Fresh => hf.read h
  unfold Mem.read at h
  cases hs : m.slotAt p.block p.off with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    cases ht : s.touch p.tag .read with
    | none => simp [ht] at h
    | some ps =>
      cases hv : s.val with
      | none => simp [ht, hv] at h
      | some x => simp only [ht, hv, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; exact only_put hf

theorem only_take {m m' : Mem} {p : Ptr} {v : Nat} (h : m.take p = some (v, m')) : Only m m' p.block p.off := by
  have hf := fun hf : m.Fresh => hf.take h
  unfold Mem.take at h
  cases hs : m.slotAt p.block p.off with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    cases ht : s.touch p.tag .read with
    | none => simp [ht] at h
    | some ps =>
      cases hv : s.val with
      | none => simp [ht, hv] at h
      | some x => simp only [ht, hv, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; exact only_put hf

theorem Only.val {m m' : Mem} {B o : Nat} (h : Only m m' B o) {b' o' : Nat} (hne : b' ≠ B ∨ o' ≠ o) :
    m'.valAt b' o' = m.valAt b' o' := by unfold Mem.valAt; rw [h.other b' o' hne]

theorem slot_of_block {m : Mem} {b o : Nat} {B : MemBlock} (hB : m.blocks[b]? = some B) (hl : B.live = true) :
    m.slotAt b o = B.slots[o]? := by simp [Mem.slotAt, hB, hl]

theorem block_of_slot {m : Mem} {b o : Nat} {s : Slot} (h : m.slotAt b o = some s) :
    ∃ B, m.blocks[b]? = some B ∧ B.live = true ∧ o < B.slots.length := by
  unfold Mem.slotAt at h
  cases hB : m.blocks[b]? with
  | none => rw [hB] at h; cases h
  | some B =>
    rw [hB] at h
    cases hl : B.live with
    | false => simp [hl] at h
    | true =>
      simp only [hl, ite_true] at h
      exact ⟨B, rfl, hl, (List.getElem?_eq_some_iff.mp h).1⟩

theorem exact_iff {m : Mem} {b n : Nat} (hn : 0 < n) :
    (∃ B, m.blocks[b]? = some B ∧ B.live = true ∧ B.slots.length = n) ↔
      (∀ i, i < n → (m.slotAt b i).isSome) ∧ m.slotAt b n = none := by
  constructor
  · rintro ⟨B, hB, hl, hlen⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [slot_of_block hB hl, List.getElem?_eq_getElem (by omega)]; rfl
    · rw [slot_of_block hB hl, List.getElem?_eq_none_iff]; omega
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (h1 (n - 1) (by omega))
    obtain ⟨B, hB, hl, hlt⟩ := block_of_slot hs
    refine ⟨B, hB, hl, ?_⟩
    rw [slot_of_block hB hl, List.getElem?_eq_none_iff] at h2
    omega

theorem owns_some {m : Mem} {b o : Nat} {t : Tag} (h : m.Owns b o t) : (m.slotAt b o).isSome := by
  obtain ⟨s, hs, _⟩ := h; rw [hs]; rfl

theorem owns_lt {m : Mem} {b o : Nat} {t : Tag} (h : m.Owns b o t) : b < m.blocks.length := by
  obtain ⟨s, hs, _⟩ := h; exact Mem.slotAt_lt hs

theorem room_lt {m : Mem} {b : Buf} (h : b.Room m) (hc : 0 < b.cap) : b.ptr.block < m.blocks.length :=
  owns_lt (h.owns 0 hc)

theorem room_ptr {m : Mem} {b : Buf} (h : b.Room m) (i : Nat) : b.ptr.add i = ⟨b.ptr.block, i, b.ptr.tag⟩ := by
  unfold Ptr.add; rw [h.off, Nat.zero_add]

theorem room_len {m : Mem} {b : Buf} (h : b.Room m) (n : Nat) (hn : n ≤ b.cap) : Buf.Room m { b with len := n } :=
  ⟨hn, h.off, h.root, h.owns, h.exact⟩

theorem room_same {m m' : Mem} {b : Buf} (h : b.Room m)
    (hs : ∀ i, m'.slotAt b.ptr.block i = m.slotAt b.ptr.block i) : b.Room m' :=
  ⟨h.len, h.off, h.root, fun i hi => (h.owns i hi).of_slot (hs i), fun hc => by
    rw [exact_iff hc]
    obtain ⟨h1, h2⟩ := (exact_iff hc).mp (h.exact hc)
    exact ⟨fun i hi => by rw [hs]; exact h1 i hi, by rw [hs]; exact h2⟩⟩

theorem room_owned {m m' : Mem} {b : Buf} (h : b.Room m) (ho : ∀ i, i < b.cap → m'.Owns b.ptr.block i b.ptr.tag)
    (he : m'.slotAt b.ptr.block b.cap = m.slotAt b.ptr.block b.cap) : b.Room m' :=
  ⟨h.len, h.off, h.root, ho, fun hc => by
    rw [exact_iff hc]
    exact ⟨fun i hi => owns_some (ho i hi), by rw [he]; exact ((exact_iff hc).mp (h.exact hc)).2⟩⟩

theorem room_touch {m m' : Mem} {b : Buf} {i : Nat} (h : b.Room m) (hi : i < b.cap)
    (ho : m'.Owns b.ptr.block i b.ptr.tag) (hs : Only m m' b.ptr.block i) : b.Room m' := by
  have hown : ∀ j, j < b.cap → m'.Owns b.ptr.block j b.ptr.tag := fun j hj => by
    by_cases hji : j = i
    · rw [hji]; exact ho
    · exact (h.owns j hj).of_slot (hs.other _ _ (.inr hji))
  refine ⟨h.len, h.off, h.root, hown, fun hc => ?_⟩
  rw [exact_iff hc]
  obtain ⟨_, h2⟩ := (exact_iff hc).mp (h.exact hc)
  exact ⟨fun j hj => owns_some (hown j hj), by rw [hs.other _ _ (.inr (by omega))]; exact h2⟩

theorem act_take {w : World} {b : Buf} {i v : Nat} (h : b.Room w.mem) (hi : i < b.cap)
    (hv : w.mem.valAt b.ptr.block i = some v) :
    ∃ m', Act.take (b.ptr.add i) w = .ok v { w with mem := m' } ∧ b.Room m' ∧ Only w.mem m' b.ptr.block i ∧
      m'.valAt b.ptr.block i = none := by
  obtain ⟨m', h1, h2, h3, _⟩ := (h.owns i hi).take hv
  refine ⟨m', ?_, room_touch h hi h2 (only_take h1), only_take h1, h3⟩
  rw [room_ptr h]; simp only [Act.take, Act.onMem, h1]

theorem act_write {w : World} {b : Buf} {i : Nat} (h : b.Room w.mem) (hi : i < b.cap) (v : Nat) :
    ∃ m', Act.write (b.ptr.add i) v w = .ok () { w with mem := m' } ∧ b.Room m' ∧ Only w.mem m' b.ptr.block i ∧
      m'.valAt b.ptr.block i = some v := by
  obtain ⟨m', h1, h2, h3, _⟩ := (h.owns i hi).write v
  refine ⟨m', ?_, room_touch h hi h2 (only_write h1), only_write h1, h3⟩
  rw [room_ptr h]; simp only [Act.write, Act.onMem, h1, Option.map_some]

theorem act_read {w : World} {b : Buf} {i v : Nat} (h : b.Room w.mem) (hi : i < b.cap)
    (hv : w.mem.valAt b.ptr.block i = some v) :
    ∃ m', Act.read (b.ptr.add i) w = .ok v { w with mem := m' } ∧ b.Room m' ∧ Only w.mem m' b.ptr.block i ∧
      m'.valAt b.ptr.block i = some v := by
  obtain ⟨m', h1, h2, h3, _⟩ := (h.owns i hi).read hv
  refine ⟨m', ?_, room_touch h hi h2 (only_read h1), only_read h1, h3⟩
  rw [room_ptr h]; simp only [Act.read, Act.onMem, h1]

theorem permOf_some_mem {ps : Perms} {t : Tag} {p : Perm} (h : permOf ps t = some p) : (t, p) ∈ ps := by
  unfold permOf at h
  cases hf : ps.find? (fun e => e.1 = t) with
  | none => simp [hf] at h
  | some e =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
    have h1 : e.1 = t := by simpa using List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    rw [← h1, ← h]; exact h2

theorem free_some {m : Mem} {b : Buf} (h : b.Room m) (hc : 0 < b.cap) :
    ∃ m', m.free b.ptr = some m' ∧ m'.blocks.length = m.blocks.length := by
  obtain ⟨B, hB, hl, hlen⟩ := h.exact hc
  have hall : B.slots.all (fun s => (permOf s.perms b.ptr.tag).any (· ≠ .dead)) = true := by
    rw [List.all_eq_true]
    intro s hs
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hs
    obtain ⟨s', hs', hp, ha⟩ := h.owns i (by omega)
    rw [slot_of_block hB hl, List.getElem?_eq_getElem hi, he] at hs'
    cases hs'
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hp
    have := ha _ (permOf_some_mem hp) (Above.refl _)
    rw [hp]
    simp only [Option.any_some, decide_eq_true_eq]
    intro hd
    simp only at this
    rw [hd] at this; cases this
  refine ⟨{ m with blocks := m.blocks.modify b.ptr.block (fun B => { B with live := false }) }, ?_, by simp⟩
  simp only [Mem.free, hB, hl, h.off, h.root, hall, true_and, ite_true]

theorem free_alive {m m' : Mem} {p : Ptr} (h : m.free p = some m') :
    m'.blocks.length = m.blocks.length ∧ ∀ B, alive m' B = if B = p.block then false else alive m B := by
  unfold Mem.free at h
  cases hB : m.blocks[p.block]? with
  | none => rw [hB] at h; cases h
  | some K =>
    rw [hB] at h
    simp only at h
    split at h
    · cases h
      refine ⟨by simp, fun B => ?_⟩
      unfold alive
      rw [List.getElem?_modify]
      by_cases hp : B = p.block
      · subst hp; simp [hB]
      · have hp' : ¬ p.block = B := fun e => hp e.symm
        simp only [hp, hp', ite_false]
        cases m.blocks[B]? <;> rfl
    · cases h

theorem act_free {w : World} {b : Buf} (h : b.Room w.mem) (hc : 0 < b.cap) :
    ∃ m', freeSized b.ptr b.cap w = .ok () { w with mem := m' } ∧ m'.blocks.length = w.mem.blocks.length ∧
      (∀ i, m'.slotAt b.ptr.block i = none) ∧ (∀ B i, B ≠ b.ptr.block → m'.slotAt B i = w.mem.slotAt B i) ∧
      (∀ B, alive m' B = if B = b.ptr.block then false else alive w.mem B) ∧ (w.mem.Fresh → m'.Fresh) := by
  obtain ⟨m', h1, h2⟩ := free_some h hc
  obtain ⟨K, hK, _, hn⟩ := h.exact hc
  have hz : sized w.mem b.ptr b.cap = true := by simp [sized, hK, hn]
  refine ⟨m', by simp only [freeSized, Act.onMem, hz, h1, ite_true, Option.map_some], h2, fun i => Mem.free_gone h1,
    fun B i hne => Mem.free_other h1 hne, (free_alive h1).2, fun hf => hf.free h1⟩

theorem act_bind_ok {α β : Type} {x : Act α} {f : α → Act β} {w w' : World} {a : α} (h : x w = .ok a w') :
    (x >>= f) w = f a w' := by rw [Act.bind_def, h]

theorem ensures_of_ok {α : Type} {x : Act α} {w w' : World} {a : α} {Q : α → World → Prop} {S : World → Prop}
    (h : x w = .ok a w') (hq : Q a w') : Act.Ensures x w Q S := by unfold Act.Ensures; rw [h]; exact hq

theorem ensures_step {α β : Type} {x : Act α} {f : α → Act β} {w w' : World} {a : α} {Q : β → World → Prop}
    {S : World → Prop} (h : x w = .ok a w') (hq : Act.Ensures (f a) w' Q S) : Act.Ensures (x >>= f) w Q S := by
  unfold Act.Ensures at hq ⊢; rw [act_bind_ok h]; exact hq

theorem reply_ok (p : Ptr) (n : Nat) (w : World) :
    Act.reply p n w = .ok (w.ask w.time p n) { w with time := w.time + 1 } := rfl

theorem ensures_drop {v : Nat} {w : World} {Q : Unit → World → Prop} {S : World → Prop}
    (hq : Q () { w with gone := w.gone ++ [v], time := w.time + 1 })
    (hs : S { w with gone := w.gone ++ [v], time := w.time + 1 }) : Act.Ensures (Act.drop v) w Q S := by
  show Act.Ensures Act.outside { w with gone := w.gone ++ [v] } Q S
  refine ensures_step (reply_ok _ _ _) ?_
  split
  · exact hs
  · exact hq

theorem ensures_alloc {n : Nat} {w : World} {Q : Option Ptr → World → Prop} {S : World → Prop}
    (hn : Q none { w with time := w.time + 1 })
    (hs : Q (some (w.mem.alloc n).1) { w with mem := (w.mem.alloc n).2, time := w.time + 1 }) :
    Act.Ensures (Act.alloc n) w Q S := by
  refine ensures_step (reply_ok _ _ _) ?_
  split
  · exact hn
  · exact hs

end Buffers
