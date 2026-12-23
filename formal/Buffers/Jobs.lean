import Buffers.Lend
import Buffers.Cells

open Model

namespace Buffers

structure Stays (c : Part) (m m' : Mem) : Prop where
  kept : Kept m m'
  full : Full m' c
  outside : ∀ b o, ¬ c.covers b o → m'.slotAt b o = m.slotAt b o

def Tidy (f : Part → Act Unit) : Prop :=
  ∀ (c : Part) (w : World), w.mem.Fresh → Full w.mem c →
    Act.Ensures (f c) w (fun _ w' => Stays c w.mem w'.mem) (fun w' => Stays c w.mem w'.mem)

theorem Stays.refl {c : Part} {m : Mem} (h : Full m c) : Stays c m m := ⟨Kept.refl m, h, fun _ _ _ => rfl⟩

theorem Stays.trans {c : Part} {m m' m'' : Mem} (h : Stays c m m') (h' : Stays c m' m'') : Stays c m m'' :=
  ⟨h.kept.trans h'.kept, h'.full, fun b o hn => (h'.outside b o hn).trans (h.outside b o hn)⟩

theorem lent_stays {m m' : Mem} {q p : Part} {ps : List Part} (h : Lent m q ps) (hp : p ∈ ps) (hs : Stays p m m') :
    Lent m' q ps := by
  have hone : ∀ {b o}, (∀ r ∈ [p], ¬ r.covers b o) → m'.slotAt b o = m.slotAt b o := fun hn =>
    hs.outside _ _ (hn p (List.mem_singleton.mpr rfl))
  refine ⟨hs.kept.fresh h.fresh, parent_full (ps := [p]) h.whole hs.kept (by simpa using hs.full)
    (by simpa using h.above p hp) (fun _ _ hn => hone hn), h.apart, fun r hr => ?_, h.above⟩
  rcases pair_apart h.apart hp hr with rfl | ha
  · exact hs.full
  · exact full_same (h.full r hr) (fun b o hc => hs.outside b o (apart_covers ha.symm hc))

theorem lent_stays_whole {m m' : Mem} {q p : Part} (h : Full m q) (hin : ∀ b o, p.covers b o → q.covers b o)
    (hup : Above q.ptr.tag p.ptr.tag) (hs : Stays p m m') : Stays q m m' :=
  ⟨hs.kept, parent_full (ps := [p]) h hs.kept (by simpa using hs.full) (by simpa using hup)
    (fun _ _ hn => hs.outside _ _ (hn p (List.mem_singleton.mpr rfl))), fun b o hn => hs.outside b o (fun hc => hn (hin b o hc))⟩

theorem borrow_stays {w : World} {q : Part} (hf : w.mem.Fresh) (h : Full w.mem q) {o n : Nat} (hr : o + n ≤ q.len) :
    ∃ m', Act.borrow (q.ptr.add o) n .reserved w = .ok (subPart q o n w.mem.next).ptr { w with mem := m' } ∧
      Full m' (subPart q o n w.mem.next) ∧ (∀ p, Full w.mem p → Full m' p) ∧ Stays q w.mem m' := by
  obtain ⟨m', e, h1, h2, h3, _, h5, _, _, h8, h9⟩ := borrow_part hf h hr
  refine ⟨m', e, h2, h3, ⟨⟨h5, fun _ => h1, fun b o' t ht => ?_⟩, h3 q h, fun b o' hn => h9 b o' (fun hc => hn ?_)⟩⟩
  · by_cases hc : (subPart q o n w.mem.next).covers b o'
    · obtain ⟨i, hi, rfl, rfl⟩ := covers_index hc
      obtain ⟨s, hs, hs'⟩ := h8 i hi
      unfold Mem.permAt at ht ⊢
      simp only [subPart] at ht ⊢
      rw [hs] at ht; rw [hs']
      simp only [Option.bind_some, Slot.lend, permOf, List.find?_cons] at ht ⊢
      split
      · rfl
      · exact ht
    · unfold Mem.permAt at ht ⊢; rw [h9 b o' hc]; exact ht
  · obtain ⟨g1, g2, g3⟩ := hc
    simp only [subPart] at g1 g2 g3
    exact ⟨g1, by omega, by omega⟩

theorem tidy_done : Tidy (fun _ => pure ()) := fun _ _ _ h => Stays.refl h

theorem tidy_then {f g : Part → Act Unit} (hf : Tidy f) (hg : Tidy g) : Tidy (fun c => do f c; g c) := by
  intro c w hw h
  refine Act.ensures_bind (hf c w hw h) (fun _ w₁ s₁ => ?_)
  exact Act.ensures_mono (hg c w₁ (s₁.kept.fresh hw) s₁.full) (fun _ _ s => s₁.trans s) (fun _ s => s₁.trans s)

theorem tidy_guard {f : Part → Act Unit} {P : Part → Prop} [∀ c, Decidable (P c)]
    (hf : ∀ (c : Part) (w : World), P c → w.mem.Fresh → Full w.mem c →
      Act.Ensures (f c) w (fun _ w' => Stays c w.mem w'.mem) (fun w' => Stays c w.mem w'.mem)) :
    Tidy (fun c => do Act.guard (P c); f c) := by
  intro c w hw h
  refine Act.ensures_bind (R := fun _ w' => P c ∧ w = w') (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun _ => Stays.refl h)) ?_
  rintro _ _ ⟨hp, rfl⟩
  exact hf c w hp hw h

theorem tidy_access (i : Nat) (k : Ptr → Access) (hk : ∀ p, (k p).ptr = p) :
    Tidy (fun c => do Act.guard (i < c.len); Act.onMem (fun m => (m.access (k (c.ptr.add i))).map (fun m' => ((), m')))) := by
  refine tidy_guard (fun c w hi _ h => ?_)
  obtain ⟨m', e, h1, h2, h3⟩ := accesses_parts (ps := [c]) (List.pairwise_singleton _ _) [k (c.ptr.add i)] (by simpa using h)
    (by simpa using through_index hi _ (hk _))
  simp only [Mem.accesses] at e
  cases ha : w.mem.access (k (c.ptr.add i)) with
  | none => rw [ha] at e; cases e
  | some m₁ =>
    rw [ha] at e; simp only [Option.bind_some, Option.some.injEq] at e; subst e
    exact ensures_of_ok (a := ()) (w' := { w with mem := m₁ }) (by simp only [Act.onMem, ha, Option.map_some])
      ⟨h2, h1 c (List.mem_singleton.mpr rfl), fun b o hn => h3 b o (by simpa using hn)⟩

def readAt (i : Nat) (c : Part) : Act Unit := do
  Act.guard (i < c.len)
  let _ ← Act.read (c.ptr.add i)

def writeAt (i v : Nat) (c : Part) : Act Unit := do
  Act.guard (i < c.len)
  Act.write (c.ptr.add i) v

def replaceAt (i v : Nat) (c : Part) : Act Unit := do
  Act.guard (i < c.len)
  let _ ← replace (c.ptr.add i) v

def lendTo (o n : Nat) (f : Part → Act Unit) (c : Part) : Act Unit := do
  Act.guard (o + n ≤ c.len)
  let p ← Act.borrow (c.ptr.add o) n .reserved
  f ⟨p, n⟩

def jobAt (ps : List Part) (k : Nat) (f : Part → Act Unit) : Act Unit :=
  match ps[k]? with
  | none => pure ()
  | some p => f p

def runJobs (ps : List Part) : List (Nat × (Part → Act Unit)) → Act Unit
  | [] => pure ()
  | (k, f) :: js => do
    jobAt ps k f
    runJobs ps js

def splitTo (mid : Nat) (js : List (Nat × (Part → Act Unit))) (c : Part) : Act Unit := do
  let r ← splitAt c mid
  runJobs [r.1, r.2] js

theorem tidy_write (i v : Nat) : Tidy (writeAt i v) := tidy_access i (fun p => .write p v) (fun _ => rfl)

theorem tidy_read (i : Nat) : Tidy (readAt i) := by
  intro c w hw h
  have key := tidy_access i .read (fun _ => rfl) c w hw h
  unfold readAt
  unfold Act.Ensures at key ⊢
  simp only [Act.bind_def, Act.guard, Act.onMem, Act.read, Mem.access] at key ⊢
  by_cases hi : i < c.len
  · simp only [hi, ite_true] at key ⊢
    cases hr : w.mem.read (c.ptr.add i) with
    | none => rw [hr] at key; exact key
    | some r => rw [hr] at key; exact key
  · simp only [hi, ite_false] at key ⊢; exact key

theorem tidy_replace (i v : Nat) : Tidy (replaceAt i v) := by
  refine tidy_guard (fun c w hi _ h => ?_)
  obtain ⟨h1, h2⟩ := h i hi
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h2
  obtain ⟨m₁, e₁, g₁, k₁, o₁⟩ := take_kept h1 hx
  obtain ⟨m₂, e₂, g₂, v₂, k₂, o₂⟩ := write_kept g₁ v
  have e : replace (c.ptr.add i) v w = .ok x { w with mem := m₂ } := by
    unfold replace
    rw [act_bind_ok (show Act.take (c.ptr.add i) w = .ok x { w with mem := m₁ } by
      simp only [Act.take, Act.onMem, Ptr.add, e₁]), act_bind_ok (show Act.write (c.ptr.add i) v { w with mem := m₁ } = .ok ()
      { w with mem := m₂ } by simp only [Act.write, Act.onMem, Ptr.add, e₂, Option.map_some])]
    rfl
  refine ensures_step e ⟨k₁.trans k₂, fun j hj => ?_, fun b o hn => ?_⟩
  · by_cases hji : j = i
    · subst hji; exact ⟨g₂, by rw [v₂]; rfl⟩
    · obtain ⟨h3, h4⟩ := h j hj
      have hs : m₂.slotAt c.ptr.block (c.ptr.off + j) = w.mem.slotAt c.ptr.block (c.ptr.off + j) :=
        (o₂ _ _ (.inr (by omega))).trans (o₁ _ _ (.inr (by omega)))
      exact ⟨h3.of_slot hs, by unfold Mem.valAt at h4 ⊢; rw [hs]; exact h4⟩
  · have hne : b ≠ c.ptr.block ∨ o ≠ c.ptr.off + i := by
      by_cases hb : b = c.ptr.block
      · exact .inr (fun ho => hn ⟨hb.symm, by omega, by omega⟩)
      · exact .inl hb
    exact (o₂ b o hne).trans (o₁ b o hne)

theorem tidy_lend {f : Part → Act Unit} (hf : Tidy f) (o n : Nat) :
    Tidy (lendTo o n f) := by
  refine tidy_guard (fun c w hi hw h => ?_)
  obtain ⟨m₁, e₁, h₁, k₁, s₁⟩ := borrow_stays hw h hi
  refine ensures_step e₁ ?_
  have key : ∀ m', Stays (subPart c o n w.mem.next) m₁ m' → Stays c w.mem m' := fun m' s =>
    s₁.trans (lent_stays_whole (p := subPart c o n w.mem.next) (k₁ c h) (fun b o' hc => ⟨hc.1, by have := hc.2.1; simp only [subPart] at this; omega,
      by have := hc.2.2; simp only [subPart] at this; omega⟩) (List.suffix_cons _ _) s)
  exact Act.ensures_mono (hf (subPart c o n w.mem.next) { w with mem := m₁ } (s₁.kept.fresh hw) h₁)
    (fun _ w' s => key w'.mem s) (fun w' s => key w'.mem s)

theorem runJobs_ok {q : Part} {ps : List Part} : ∀ (js : List (Nat × (Part → Act Unit))) {w : World}, (∀ j ∈ js, Tidy j.2) →
    Lent w.mem q ps → Act.Ensures (runJobs ps js) w (fun _ w' => Lent w'.mem q ps ∧ Kept w.mem w'.mem ∧
      ∀ b o, (∀ p ∈ ps, ¬ p.covers b o) → w'.mem.slotAt b o = w.mem.slotAt b o)
      (fun w' => Lent w'.mem q ps ∧ Kept w.mem w'.mem ∧
        ∀ b o, (∀ p ∈ ps, ¬ p.covers b o) → w'.mem.slotAt b o = w.mem.slotAt b o)
  | [], w, _, h => ⟨h, Kept.refl _, fun _ _ _ => rfl⟩
  | (k, f) :: js, w, hj, h => by
    unfold runJobs
    have one : Act.Ensures (jobAt ps k f) w (fun _ w' => Lent w'.mem q ps ∧ Kept w.mem w'.mem ∧
        ∀ b o, (∀ p ∈ ps, ¬ p.covers b o) → w'.mem.slotAt b o = w.mem.slotAt b o)
        (fun w' => Lent w'.mem q ps ∧ Kept w.mem w'.mem ∧
          ∀ b o, (∀ p ∈ ps, ¬ p.covers b o) → w'.mem.slotAt b o = w.mem.slotAt b o) := by
      unfold jobAt
      cases hp : ps[k]? with
      | none => exact ⟨h, Kept.refl _, fun _ _ _ => rfl⟩
      | some p =>
        have hm := List.mem_of_getElem? hp
        exact Act.ensures_mono (hj _ List.mem_cons_self p w h.fresh (h.full p hm))
          (fun _ _ s => ⟨lent_stays h hm s, s.kept, fun b o hn => s.outside b o (hn p hm)⟩)
          (fun _ s => ⟨lent_stays h hm s, s.kept, fun b o hn => s.outside b o (hn p hm)⟩)
    refine Act.ensures_bind one ?_
    rintro _ w₁ ⟨h₁, k₁, o₁⟩
    exact Act.ensures_mono (runJobs_ok js (fun j hm => hj j (List.mem_cons_of_mem _ hm)) h₁)
      (fun _ _ ⟨h₂, k₂, o₂⟩ => ⟨h₂, k₁.trans k₂, fun b o hn => (o₂ b o hn).trans (o₁ b o hn)⟩)
      (fun _ ⟨h₂, k₂, o₂⟩ => ⟨h₂, k₁.trans k₂, fun b o hn => (o₂ b o hn).trans (o₁ b o hn)⟩)

theorem split_lends {w : World} {q : Part} (hf : w.mem.Fresh) (h : Full w.mem q) (mid : Nat) :
    Act.Ensures (splitAt q mid) w (fun r w' => Lent w'.mem q [r.1, r.2] ∧ Stays q w.mem w'.mem ∧
      ∀ p ∈ [r.1, r.2], ∀ b o, p.covers b o → q.covers b o) (fun w' => w' = w) := by
  unfold splitAt
  refine Act.ensures_bind (R := fun _ w' => mid ≤ q.len ∧ w = w') (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun _ => rfl)) ?_
  rintro _ _ ⟨hm, rfl⟩
  obtain ⟨m₁, e₁, a₁, k₁, s₁⟩ := borrow_stays (o := 0) (n := mid) hf h (by omega)
  obtain ⟨m₂, e₂, a₂, k₂, s₂⟩ := borrow_stays (w := { w with mem := m₁ }) (o := mid) (n := q.len - mid)
    (s₁.kept.fresh hf) (k₁ q h) (by omega)
  refine ensures_step e₁ (ensures_step e₂ ⟨⟨s₂.kept.fresh (s₁.kept.fresh hf), k₂ q (k₁ q h), ?_, ?_, ?_⟩, s₁.trans s₂, ?_⟩)
  · refine .cons (fun p hp => ?_) (List.pairwise_singleton _ _)
    rw [List.mem_singleton.mp hp]
    exact .inr (.inl (by simp only [subPart]; omega))
  · intro p hp
    rcases List.mem_cons.mp hp with e | hp
    · rw [e]; exact k₂ _ a₁
    · rw [List.mem_singleton.mp hp]; exact a₂
  · intro p hp
    rcases List.mem_cons.mp hp with e | hp
    · rw [e]; exact List.suffix_cons _ _
    · rw [List.mem_singleton.mp hp]; exact List.suffix_cons _ _
  · intro p hp b o hc
    rcases List.mem_cons.mp hp with e | hp
    · rw [e] at hc
      obtain ⟨g1, g2, g3⟩ := hc
      simp only [subPart] at g1 g2 g3
      exact ⟨g1, by omega, by omega⟩
    · rw [List.mem_singleton.mp hp] at hc
      obtain ⟨g1, g2, g3⟩ := hc
      simp only [subPart] at g1 g2 g3
      exact ⟨g1, by omega, by omega⟩

theorem tidy_split {js : List (Nat × (Part → Act Unit))} (hj : ∀ j ∈ js, Tidy j.2) (mid : Nat) :
    Tidy (splitTo mid js) := by
  intro c w hw h
  refine Act.ensures_bind (Act.ensures_mono (split_lends hw h mid) (fun _ _ h => h) (fun w' e => by rw [e]; exact Stays.refl h)) ?_
  rintro r w₁ ⟨l₁, s₁, i₁⟩
  have key : ∀ w' : World, (Lent w'.mem c [r.1, r.2] ∧ Kept w₁.mem w'.mem ∧
      ∀ b o, (∀ p ∈ [r.1, r.2], ¬ p.covers b o) → w'.mem.slotAt b o = w₁.mem.slotAt b o) → Stays c w.mem w'.mem :=
    fun w' ⟨l, k, o⟩ => s₁.trans ⟨k, l.whole, fun b i hn => o b i (fun p hp hc => hn (i₁ p hp b i hc))⟩
  exact Act.ensures_mono (runJobs_ok js hj l₁) (fun _ w' h => key w' h) key

theorem holds_stays {m m' : Mem} {b : Buf} {xs : List Nat} (h : b.Holds m xs) (hs : Stays ⟨b.ptr, b.len⟩ m m') :
    ∃ ys, ys.length = xs.length ∧ b.Holds m' ys := by
  have hl := h.room.len
  have hout : ∀ i, ¬ i < b.len → m'.slotAt b.ptr.block i = m.slotAt b.ptr.block i := fun i hi =>
    hs.outside _ _ (fun hc => hi (by have := hc.2.2; simp only [h.room.off] at this; omega))
  have hin : ∀ i, i < b.len → m'.Owns b.ptr.block i b.ptr.tag ∧ (m'.valAt b.ptr.block i).isSome := fun i hi => by
    have := hs.full i hi
    simpa [h.room.off] using this
  have hr : b.Room m' := room_owned h.room (fun i hi => by
    by_cases hil : i < b.len
    · exact (hin i hil).1
    · exact (h.room.owns i hi).of_slot (hout i hil)) (hout _ (by omega))
  obtain ⟨ys, hy, hh⟩ := setLen_ok hr hl (fun i hi => (hin i hi).2)
  exact ⟨ys, by rw [hy, h.len], hh⟩

theorem script_then_slice {w : World} {b : Buf} {xs : List Nat} (hf : w.mem.Fresh) (h : b.Holds w.mem xs) (ops : List Op)
    {f : Part → Act Unit} (ht : Tidy f) :
    Act.Ensures (do let r ← script b ops; f ⟨r.2.ptr, r.2.len⟩; return r.2) w
      (fun b' w' => w'.mem.Fresh ∧ ∃ ys, b'.Holds w'.mem ys) := by
  refine Act.ensures_bind (Act.ensures_mono (script_fresh hf h ops) (fun _ _ h => h) (fun _ h => h)) ?_
  rintro r w₁ ⟨hf₁, ys, h₁⟩
  refine Act.ensures_bind (Act.ensures_mono (ht _ w₁ hf₁ (holds_full h₁)) (fun _ _ h => h) (fun _ _ => trivial)) ?_
  intro _ w₂ s
  obtain ⟨zs, _, h₂⟩ := holds_stays h₁ s
  exact ⟨s.kept.fresh hf₁, zs, h₂⟩

end Buffers
