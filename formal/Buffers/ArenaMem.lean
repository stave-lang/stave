import Buffers.Parts
import Buffers.ArenaParts
import Buffers.Grow

open Model

namespace Buffers

structure Slab where
  ptr : Ptr
  arena : Arena
deriving DecidableEq, Repr

def fillFrom (p : Ptr) (v : Nat) : Nat → Act Unit
  | 0 => pure ()
  | n + 1 => do
    fillFrom p v n
    Act.write (p.add n) v

def handOut (s : Slab) (al total v : Nat) : Act (Option Part × Slab) :=
  match takeN s.arena al total with
  | none => pure (none, s)
  | some (o, a) => do
    fillFrom (s.ptr.add o) v total
    let p ← Act.borrow (s.ptr.add o) total .reserved
    return (some ⟨p, total⟩, { s with arena := a })

inductive Use where
  | give (al total v : Nat)
  | peek (k i : Nat)
  | poke (k i v : Nat)
  | reset
deriving DecidableEq, Repr

def useSlab (s : Slab) (ps : List Part) : Use → Act (Slab × List Part)
  | .give al total v => do
    let r ← handOut s al total v
    return (r.2, r.1.toList ++ ps)
  | .peek k i =>
    match ps[k]? with
    | none => pure (s, ps)
    | some p => do
      Act.guard (i < p.len)
      let _ ← Act.read (p.ptr.add i)
      return (s, ps)
  | .poke k i v =>
    match ps[k]? with
    | none => pure (s, ps)
    | some p => do
      Act.guard (i < p.len)
      Act.write (p.ptr.add i) v
      return (s, ps)
  | .reset => pure ({ s with arena := { s.arena with used := 0 } }, [])

def runSlab (s : Slab) (ps : List Part) : List Use → Act (Slab × List Part)
  | [] => pure (s, ps)
  | u :: us => do
    let r ← useSlab s ps u
    runSlab r.1 r.2 us

def slabLife (base cap : Nat) (us : List Use) : Act Unit := do
  match ← Act.alloc cap with
  | none => Act.trap
  | some p =>
    let r ← runSlab ⟨p, ⟨base, cap, 0⟩⟩ [] us
    freeSized r.1.ptr r.1.arena.cap

def Slab.block (s : Slab) : Buf := ⟨s.ptr, 0, s.arena.cap⟩

structure SlabOk (m : Mem) (s : Slab) (ps : List Part) : Prop where
  fresh : m.Fresh
  room : s.block.Room m
  used : s.arena.used ≤ s.arena.cap
  apart : ps.Pairwise Apart
  full : ∀ p ∈ ps, Full m p
  inside : ∀ p ∈ ps, p.ptr.block = s.ptr.block ∧ p.ptr.off + p.len ≤ s.arena.used
  above : ∀ p ∈ ps, Above s.ptr.tag p.ptr.tag

theorem fillFrom_ok {b : Buf} {o v : Nat} : ∀ (n : Nat) {w : World}, b.Room w.mem → w.mem.Fresh → o + n ≤ b.cap →
    ∃ m', fillFrom (b.ptr.add o) v n w = .ok () { w with mem := m' } ∧ b.Room m' ∧ m'.Fresh ∧
      (∀ i, i < n → m'.valAt b.ptr.block (o + i) = some v) ∧
      ∀ B i, (B ≠ b.ptr.block ∨ i < o ∨ o + n ≤ i) → m'.slotAt B i = w.mem.slotAt B i
  | 0, w, h, hf, _ => ⟨w.mem, rfl, h, hf, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | n + 1, w, h, hf, hn => by
    obtain ⟨m₁, e₁, h₁, f₁, v₁, o₁⟩ := fillFrom_ok (o := o) (v := v) n h hf (by omega)
    obtain ⟨m₂, e₂, h₂, t₂, v₂⟩ := act_write (w := { w with mem := m₁ }) h₁ (by omega : o + n < b.cap) v
    have hp : (b.ptr.add o).add n = b.ptr.add (o + n) := by simp only [Ptr.add, Nat.add_assoc]
    refine ⟨m₂, ?_, h₂, ?_, fun i hi => ?_, fun B i hB => ?_⟩
    · unfold fillFrom; rw [act_bind_ok e₁, hp, e₂]
    · simp only [Act.write, Act.onMem] at e₂
      cases hw : m₁.write (b.ptr.add (o + n)) v with
      | none => rw [hw] at e₂; cases e₂
      | some m₃ =>
        rw [hw] at e₂; simp only [Option.map_some, Res.ok.injEq, true_and] at e₂
        have : m₃ = m₂ := congrArg World.mem e₂
        rw [← this]; exact f₁.write hw
    · by_cases hin : i = n
      · rw [hin]; exact v₂
      · rw [t₂.val (.inr (by omega))]; exact v₁ i (by omega)
    · rw [t₂.other B i (by omega)]; exact o₁ B i (by omega)

theorem handOut_ok {w : World} {s : Slab} {ps : List Part} (h : SlabOk w.mem s ps) (al total v : Nat) :
    Act.Ensures (handOut s al total v) w (fun r w' => SlabOk w'.mem r.2 (r.1.toList ++ ps) ∧ r.2.ptr = s.ptr ∧
      r.2.arena.base = s.arena.base ∧ r.2.arena.cap = s.arena.cap ∧ w'.gone = w.gone ∧
      ∀ B i, B ≠ s.ptr.block → w'.mem.slotAt B i = w.mem.slotAt B i) (fun _ => False) := by
  unfold handOut
  cases ht : takeN s.arena al total with
  | none => exact ⟨h, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | some r =>
    obtain ⟨o, a⟩ := r
    obtain ⟨b1, b2, b3, b4, b5⟩ := takeN_bounds h.used ht
    have hcap : o + total ≤ s.block.cap := by simp only [Slab.block]; omega
    obtain ⟨m₁, e₁, r₁, f₁, v₁, o₁⟩ := fillFrom_ok (b := s.block) (o := o) (v := v) total h.room h.fresh hcap
    simp only
    refine ensures_step e₁ ?_
    have hoff : s.ptr.off = 0 := h.room.off
    have hq : Full m₁ ⟨s.ptr.add o, total⟩ := fun i hi => by
      simp only [Ptr.add, hoff, Nat.zero_add]
      simp only at hi
      exact ⟨r₁.owns (o + i) (by omega), by rw [show m₁.valAt s.ptr.block (o + i) = some v from v₁ i hi]; rfl⟩
    obtain ⟨m₂, e₂, f₂, a₂, k₂, _, _, g₂, _, _, u₂⟩ := borrow_part (w := { w with mem := m₁ }) (o := 0) (n := total)
      f₁ hq (Nat.le_of_eq (Nat.zero_add _))
    refine ensures_step e₂ ⟨⟨f₂, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, b5, b4, rfl, fun B i hB => ?_⟩
    · have : Slab.block { s with arena := a } = s.block := by simp only [Slab.block, b4]
      simp only [this]
      refine room_owned r₁ (fun i hi => g₂ _ _ _ (r₁.owns i hi)) (u₂ _ _ (fun hc => ?_))
      have h3 := hc.2.2
      simp only [subPart, Ptr.add, hoff] at h3
      omega
    · exact b3
    · simp only [Option.toList_some, List.cons_append, List.nil_append]
      refine List.Pairwise.cons (fun p hp => .inr (.inr ?_)) h.apart
      have := (h.inside p hp).2
      simp only [subPart, Ptr.add, hoff]; omega
    · simp only [Option.toList_some, List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp]
      refine ⟨a₂, fun p hp => k₂ p (full_same (h.full p hp) (fun b i hc => o₁ b i ?_))⟩
      have := (h.inside p hp).2
      have := hc.2.2
      omega
    · simp only [Option.toList_some, List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp]
      refine ⟨⟨rfl, by simp only [subPart, Ptr.add, hoff]; omega⟩, fun p hp => ?_⟩
      have := h.inside p hp
      exact ⟨this.1, by omega⟩
    · simp only [Option.toList_some, List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp]
      exact ⟨List.suffix_cons _ _, h.above⟩
    · show m₂.slotAt B i = _
      rw [u₂ B i (fun hc => hB hc.1.symm)]
      exact o₁ B i (.inl hB)

theorem slab_access {m : Mem} {s : Slab} {ps : List Part} (h : SlabOk m s ps) {as : List Access}
    (has : ∀ a ∈ as, ∃ p ∈ ps, Through p a) :
    ∃ m', m.accesses as = some m' ∧ SlabOk m' s ps ∧ ∀ B i, B ≠ s.ptr.block → m'.slotAt B i = m.slotAt B i := by
  obtain ⟨m', e, h1, h2, h3⟩ := accesses_parts h.apart as h.full has
  refine ⟨m', e, ⟨h2.fresh h.fresh, room_owned h.room (fun i hi => ?_) (h3 _ _ (fun p hp hc => ?_)), h.used, h.apart, h1,
    h.inside, h.above⟩, fun B i hB => h3 B i (fun p hp hc => hB (by rw [← hc.1]; exact (h.inside p hp).1))⟩
  · exact parent_owns (h.room.owns i hi) h2 h1 h.above h3
  · have h4 := (h.inside p hp).2
    have h5 := hc.2.2
    have h6 := h.used
    simp only [Slab.block] at h5
    omega

theorem useSlab_ok {w : World} {s : Slab} {ps : List Part} (h : SlabOk w.mem s ps) (u : Use) :
    Act.Ensures (useSlab s ps u) w (fun r w' => SlabOk w'.mem r.1 r.2 ∧ r.1.ptr = s.ptr ∧
      r.1.arena.cap = s.arena.cap ∧ w'.gone = w.gone ∧
      ∀ B i, B ≠ s.ptr.block → w'.mem.slotAt B i = w.mem.slotAt B i) (fun w' => w' = w) := by
  cases u with
  | give al total v =>
    refine Act.ensures_bind (Act.ensures_mono (handOut_ok h al total v) (fun _ _ h => h) (fun _ h => h.elim)) ?_
    rintro r w' ⟨h1, h2, _, h4, h5, h6⟩
    exact ⟨h1, h2, h4, h5, h6⟩
  | peek k i =>
    simp only [useSlab]
    cases hk : ps[k]? with
    | none => exact ⟨h, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    | some p =>
      refine Act.ensures_bind (R := fun _ w' => i < p.len ∧ w = w')
        (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun _ => rfl)) ?_
      rintro _ _ ⟨hi, rfl⟩
      obtain ⟨m', e, h1, h2⟩ := slab_access h (as := [.read (p.ptr.add i)]) (by
        simp only [List.mem_singleton, forall_eq]
        exact ⟨p, List.mem_of_getElem? hk, through_index hi _ rfl⟩)
      simp only [Mem.accesses, Mem.access] at e
      cases hr : w.mem.read (p.ptr.add i) with
      | none => rw [hr] at e; cases e
      | some r =>
        rw [hr] at e; simp only [Option.map_some, Option.bind_some, Option.some.injEq] at e
        subst e
        exact ensures_step (a := r.1) (w' := { w with mem := r.2 }) (by simp only [Act.read, Act.onMem, hr])
          ⟨h1, rfl, rfl, rfl, h2⟩
  | poke k i v =>
    simp only [useSlab]
    cases hk : ps[k]? with
    | none => exact ⟨h, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    | some p =>
      refine Act.ensures_bind (R := fun _ w' => i < p.len ∧ w = w')
        (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun _ => rfl)) ?_
      rintro _ _ ⟨hi, rfl⟩
      obtain ⟨m', e, h1, h2⟩ := slab_access h (as := [.write (p.ptr.add i) v]) (by
        simp only [List.mem_singleton, forall_eq]
        exact ⟨p, List.mem_of_getElem? hk, through_index hi _ rfl⟩)
      simp only [Mem.accesses, Mem.access] at e
      cases hr : w.mem.write (p.ptr.add i) v with
      | none => rw [hr] at e; cases e
      | some r =>
        rw [hr] at e; simp only [Option.bind_some, Option.some.injEq] at e
        subst e
        exact ensures_step (a := ()) (w' := { w with mem := r }) (by simp only [Act.write, Act.onMem, hr, Option.map_some])
          ⟨h1, rfl, rfl, rfl, h2⟩
  | reset =>
    refine ⟨⟨h.fresh, h.room, Nat.zero_le _, List.Pairwise.nil, ?_, ?_, ?_⟩, rfl, rfl, rfl, fun _ _ _ => rfl⟩ <;>
      exact fun p hp => absurd hp List.not_mem_nil

theorem runSlab_ok : ∀ (us : List Use) {w : World} {s : Slab} {ps : List Part}, SlabOk w.mem s ps →
    Act.Ensures (runSlab s ps us) w (fun r w' => SlabOk w'.mem r.1 r.2 ∧ r.1.ptr = s.ptr ∧
      r.1.arena.cap = s.arena.cap ∧ w'.gone = w.gone ∧
      ∀ B i, B ≠ s.ptr.block → w'.mem.slotAt B i = w.mem.slotAt B i)
      (fun w' => ∀ B i, B ≠ s.ptr.block → w'.mem.slotAt B i = w.mem.slotAt B i)
  | [], w, s, ps, h => ⟨h, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | u :: us, w, s, ps, h => by
    unfold runSlab
    refine Act.ensures_bind (Act.ensures_mono (useSlab_ok h u) (fun _ _ h => h) (fun w' e _ _ _ => by rw [e])) ?_
    rintro r w₁ ⟨h1, h2, h3, h4, h5⟩
    refine Act.ensures_mono (runSlab_ok us h1) ?_ ?_
    · rintro r' w₂ ⟨g1, g2, g3, g4, g5⟩
      exact ⟨g1, g2.trans h2, g3.trans h3, g4.trans h4, fun B i hB => by
        rw [g5 B i (by rw [h2]; exact hB)]; exact h5 B i hB⟩
    · intro w₂ g B i hB
      rw [g B i (by rw [h2]; exact hB)]; exact h5 B i hB

theorem slab_new {m : Mem} (hf : m.Fresh) (base cap : Nat) : SlabOk (m.alloc cap).2 ⟨(m.alloc cap).1, ⟨base, cap, 0⟩⟩ [] :=
  ⟨hf.alloc cap, alloc_room m cap 0 (Nat.zero_le _), Nat.zero_le _, List.Pairwise.nil,
    fun _ hp => absurd hp List.not_mem_nil, fun _ hp => absurd hp List.not_mem_nil, fun _ hp => absurd hp List.not_mem_nil⟩

theorem slabLife_ok {w : World} (hf : w.mem.Fresh) (base cap : Nat) (hc : 0 < cap) (us : List Use) :
    Act.Ensures (slabLife base cap us) w
      (fun _ w' => (∀ B i, B < w.mem.blocks.length → w'.mem.slotAt B i = w.mem.slotAt B i) ∧
        ∀ B i, w.mem.blocks.length ≤ B → w'.mem.slotAt B i = none)
      (fun w' => ∀ B i, B < w.mem.blocks.length → w'.mem.slotAt B i = w.mem.slotAt B i) := by
  unfold slabLife
  refine Act.ensures_bind (R := fun r w' => match r with
    | none => w'.mem = w.mem
    | some p => p = (w.mem.alloc cap).1 ∧ w'.mem = (w.mem.alloc cap).2) (ensures_alloc rfl ⟨rfl, rfl⟩) ?_
  intro r w₁ hr
  cases r with
  | none => exact fun B i _ => by rw [show w₁.mem = w.mem from hr]
  | some p =>
    obtain ⟨rfl, hm⟩ := hr
    have hold : ∀ B i, B < w.mem.blocks.length → w₁.mem.slotAt B i = w.mem.slotAt B i := fun B i hB => by
      rw [hm]; exact Mem.alloc_other hB
    have hblk : (w.mem.alloc cap).1.block = w.mem.blocks.length := rfl
    refine Act.ensures_bind (Act.ensures_mono (runSlab_ok us (w := w₁) (by rw [hm]; exact slab_new hf base cap))
      (fun _ _ h => h) (fun w₂ h B i hB => ?_)) ?_
    · rw [h B i (by simp only [hblk]; omega)]; exact hold B i hB
    · rintro r w₂ ⟨h1, h2, h3, _, h5⟩
      obtain ⟨m₃, e₃, _, n₃, o₃, _⟩ := act_free (b := r.1.block) h1.room (by simp only [Slab.block, h3]; exact hc)
      have hb : r.1.block.ptr.block = w.mem.blocks.length := by simp only [Slab.block, h2]; exact hblk
      refine ensures_of_ok e₃ ⟨fun B i hB => ?_, fun B i hB => ?_⟩
      · show m₃.slotAt B i = _
        rw [o₃ B i (by omega), h5 B i (by simp only [hblk]; omega)]; exact hold B i hB
      · show m₃.slotAt B i = none
        by_cases hbb : B = w.mem.blocks.length
        · rw [hbb, ← hb]; exact n₃ i
        · rw [o₃ B i (by omega), h5 B i (by simp only [hblk]; exact hbb), hm]
          exact slotAt_past (by simp [Mem.alloc]; omega)

end Buffers
