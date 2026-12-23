import Buffers.Slots

open Model

namespace Buffers

def Apart (p q : Part) : Prop :=
  p.ptr.block ≠ q.ptr.block ∨ p.ptr.off + p.len ≤ q.ptr.off ∨ q.ptr.off + q.len ≤ p.ptr.off

instance (p q : Part) : Decidable (Apart p q) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem Apart.symm {p q : Part} (h : Apart p q) : Apart q p := by
  rcases h with h | h | h
  · exact .inl (fun e => h e.symm)
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem apart_covers {p q : Part} (h : Apart p q) {b o : Nat} (hp : p.covers b o) : ¬ q.covers b o := by
  rintro ⟨h1, h2, h3⟩
  obtain ⟨g1, g2, g3⟩ := hp
  rcases h with h | h | h
  · exact h (by rw [g1, h1])
  · omega
  · omega

theorem pair_apart {ps : List Part} (hd : ps.Pairwise Apart) {p q : Part} (hp : p ∈ ps) (hq : q ∈ ps) :
    p = q ∨ Apart p q := by
  induction hd with
  | nil => cases hp
  | cons h _ ih =>
    rcases List.mem_cons.mp hp with hp₁ | hp₁
    · rcases List.mem_cons.mp hq with hq₁ | hq₁
      · exact .inl (hp₁.trans hq₁.symm)
      · rw [hp₁]; exact .inr (h _ hq₁)
    · rcases List.mem_cons.mp hq with hq₁ | hq₁
      · rw [hq₁]; exact .inr (h _ hp₁).symm
      · exact ih hp₁ hq₁

theorem covers_index {q : Part} {b o : Nat} (h : q.covers b o) : ∃ i, i < q.len ∧ b = q.ptr.block ∧ o = q.ptr.off + i :=
  ⟨o - q.ptr.off, by have := h.2.1; have := h.2.2; omega, h.1.symm, by have := h.2.1; omega⟩

theorem full_covers {m : Mem} {q : Part} : Full m q ↔ ∀ b o, q.covers b o → m.Owns b o q.ptr.tag ∧ (m.valAt b o).isSome :=
  ⟨fun h b o hc => by obtain ⟨i, hi, rfl, rfl⟩ := covers_index hc; exact h i hi,
    fun h i hi => h _ _ ⟨rfl, by omega, by omega⟩⟩

theorem Owns_up {m : Mem} {b o : Nat} {t u : Tag} (h : m.Owns b o u) (ha : Above t u)
    (hp : (m.permAt b o t).isSome) : m.Owns b o t := by
  obtain ⟨s, hs, _, h2⟩ := h
  refine ⟨s, hs, by simpa [Mem.permAt, hs] using hp, fun e he hab => h2 e he (hab.trans ha)⟩

structure Kept (m m' : Mem) : Prop where
  size : m'.blocks.length = m.blocks.length
  fresh : m.Fresh → m'.Fresh
  perms : ∀ b o t, (m.permAt b o t).isSome → (m'.permAt b o t).isSome

theorem Kept.refl (m : Mem) : Kept m m := ⟨rfl, id, fun _ _ _ h => h⟩

theorem Kept.trans {m m' m'' : Mem} (h : Kept m m') (h' : Kept m' m'') : Kept m m'' :=
  ⟨h'.size.trans h.size, fun hf => h'.fresh (h.fresh hf), fun b o t hp =>
    h'.perms b o t (h.perms b o t hp)⟩

theorem touch_keeps {s : Slot} {t : Tag} {k : Kind} {ps : Perms}
    (h : ∀ e ∈ s.perms, Above e.1 t → (e.2.child .write).isSome) (ht : s.touch t k = some ps) (u : Tag)
    (hu : (permOf s.perms u).isSome) : (permOf ps u).isSome := by
  rw [judge_permOf (Mem.touch_judge ht)]
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hu
  rw [hp, Option.bind_some]
  split
  · rename_i ha
    have := h _ (permOf_some_mem hp) ha
    cases k
    · exact Mem.child_write_read this
    · exact this
  · rfl

theorem put_kept {m : Mem} {b o : Nat} {t : Tag} {k : Kind} {s : Slot} {ps : Perms} (hs : m.slotAt b o = some s)
    (ha : ∀ e ∈ s.perms, Above e.1 t → (e.2.child .write).isSome) (ht : s.touch t k = some ps) (x : Option Nat) :
    Kept m (m.putSlot b o ⟨x, ps⟩) := by
  refine ⟨by simp [Mem.putSlot], fun hf => hf.putSlot hs (Mem.fresh_judge hf hs (Mem.touch_judge ht)), fun b' o' t' hb => ?_⟩
  by_cases hne : b' ≠ b ∨ o' ≠ o
  · unfold Mem.permAt at hb ⊢; rw [Mem.slotAt_putSlot_other hne]; exact hb
  · have hb' : b' = b := Classical.byContradiction (fun g => hne (.inl g))
    have ho' : o' = o := Classical.byContradiction (fun g => hne (.inr g))
    subst hb'; subst ho'
    unfold Mem.permAt at hb ⊢
    rw [hs] at hb; rw [Mem.slotAt_putSlot_same hs]
    exact touch_keeps ha ht t' hb

theorem take_kept {m : Mem} {b o v : Nat} {t : Tag} (h : m.Owns b o t) (hv : m.valAt b o = some v) :
    ∃ m', m.take ⟨b, o, t⟩ = some (v, m') ∧ m'.Owns b o t ∧ Kept m m' ∧
      ∀ b' o', (b' ≠ b ∨ o' ≠ o) → m'.slotAt b' o' = m.slotAt b' o' := by
  obtain ⟨s, hs, hp, ha⟩ := h
  obtain ⟨ps, h1, h2, h3⟩ := Mem.touch_owned (k := .read) hp ha
  have hv' : s.val = some v := by simpa [Mem.valAt, hs] using hv
  exact ⟨m.putSlot b o ⟨none, ps⟩, by simp [Mem.take, hs, h1, hv'], ⟨_, Mem.slotAt_putSlot_same hs, h2, h3⟩,
    put_kept hs ha h1 none, fun _ _ hne => Mem.slotAt_putSlot_other hne⟩

theorem write_kept {m : Mem} {b o : Nat} {t : Tag} (h : m.Owns b o t) (v : Nat) :
    ∃ m', m.write ⟨b, o, t⟩ v = some m' ∧ m'.Owns b o t ∧ m'.valAt b o = some v ∧ Kept m m' ∧
      ∀ b' o', (b' ≠ b ∨ o' ≠ o) → m'.slotAt b' o' = m.slotAt b' o' := by
  obtain ⟨s, hs, hp, ha⟩ := h
  obtain ⟨ps, h1, h2, h3⟩ := Mem.touch_owned (k := .write) hp ha
  exact ⟨m.putSlot b o ⟨some v, ps⟩, by simp [Mem.write, hs, h1], ⟨_, Mem.slotAt_putSlot_same hs, h2, h3⟩,
    by simp [Mem.valAt, Mem.slotAt_putSlot_same hs], put_kept hs ha h1 _, fun _ _ hne => Mem.slotAt_putSlot_other hne⟩

theorem access_owned {m : Mem} {a : Access} (ho : m.Owns a.ptr.block a.ptr.off a.ptr.tag)
    (hv : (m.valAt a.ptr.block a.ptr.off).isSome) :
    ∃ m', m.access a = some m' ∧ m'.Owns a.ptr.block a.ptr.off a.ptr.tag ∧
      (m'.valAt a.ptr.block a.ptr.off).isSome ∧ Kept m m' ∧
      ∀ b o, (b ≠ a.ptr.block ∨ o ≠ a.ptr.off) → m'.slotAt b o = m.slotAt b o := by
  obtain ⟨s, hs, hp, ha⟩ := ho
  obtain ⟨ps, h1, h2, h3⟩ := Mem.touch_owned (k := a.kind) hp ha
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
  have hv' : s.val = some v := by simpa [Mem.valAt, hs] using hv
  have key : ∀ x, m.access a = some (m.putSlot a.ptr.block a.ptr.off ⟨some x, ps⟩) → ∃ m', m.access a = some m' ∧
      m'.Owns a.ptr.block a.ptr.off a.ptr.tag ∧ (m'.valAt a.ptr.block a.ptr.off).isSome ∧ Kept m m' ∧
      ∀ b o, (b ≠ a.ptr.block ∨ o ≠ a.ptr.off) → m'.slotAt b o = m.slotAt b o := by
    intro x hx
    have hsl := Mem.slotAt_putSlot_same (s' := ⟨some x, ps⟩) hs
    exact ⟨_, hx, ⟨_, hsl, h2, h3⟩, by simp [Mem.valAt, hsl], put_kept hs ha h1 _,
      fun b o hne => Mem.slotAt_putSlot_other hne⟩
  cases a with
  | read p => exact key v (by simp only [Access.ptr, Access.kind] at *; simp [Mem.access, Mem.read, hs, h1, hv'])
  | write p x => exact key x (by simp only [Access.ptr, Access.kind] at *; simp [Mem.access, Mem.write, hs, h1])

theorem full_same {m m' : Mem} {q : Part} (h : Full m q) (hs : ∀ b o, q.covers b o → m'.slotAt b o = m.slotAt b o) :
    Full m' q := by
  rw [full_covers] at h ⊢
  intro b o hc
  obtain ⟨h1, h2⟩ := h b o hc
  exact ⟨h1.of_slot (hs b o hc), by unfold Mem.valAt at h2 ⊢; rw [hs b o hc]; exact h2⟩

theorem access_parts {m : Mem} {ps : List Part} (hd : ps.Pairwise Apart) (hf : ∀ p ∈ ps, Full m p) {a : Access}
    (ha : ∃ p ∈ ps, Through p a) :
    ∃ m', m.access a = some m' ∧ (∀ p ∈ ps, Full m' p) ∧ Kept m m' ∧
      ∀ b o, (∀ p ∈ ps, ¬ p.covers b o) → m'.slotAt b o = m.slotAt b o := by
  obtain ⟨p, hp, ht, hc⟩ := ha
  obtain ⟨h1, h2⟩ := full_covers.mp (hf p hp) _ _ hc
  rw [← ht] at h1
  obtain ⟨m', e, g1, g2, g3, g4⟩ := access_owned h1 h2
  refine ⟨m', e, fun q hq => ?_, g3, fun b o hn => g4 b o ?_⟩
  · rcases pair_apart hd hp hq with rfl | hpq
    · rw [full_covers]
      intro b o hb
      by_cases hne : b ≠ a.ptr.block ∨ o ≠ a.ptr.off
      · obtain ⟨g5, g6⟩ := full_covers.mp (hf p hp) b o hb
        exact ⟨g5.of_slot (g4 b o hne), by unfold Mem.valAt at g6 ⊢; rw [g4 b o hne]; exact g6⟩
      · have hb' : b = a.ptr.block := Classical.byContradiction (fun g => hne (.inl g))
        have ho' : o = a.ptr.off := Classical.byContradiction (fun g => hne (.inr g))
        subst hb'; subst ho'
        exact ⟨by rw [← ht]; exact g1, g2⟩
    · refine full_same (hf q hq) (fun b o hb => g4 b o ?_)
      rcases Decidable.em (b = a.ptr.block) with e1 | e1
      · right; intro e2; subst e1; subst e2; exact apart_covers hpq hc hb
      · exact .inl e1
  · rcases Decidable.em (b = a.ptr.block) with e1 | e1
    · right; intro e2; subst e1; subst e2; exact hn p hp hc
    · exact .inl e1

theorem accesses_parts {ps : List Part} (hd : ps.Pairwise Apart) : ∀ (as : List Access) {m : Mem},
    (∀ p ∈ ps, Full m p) → (∀ a ∈ as, ∃ p ∈ ps, Through p a) →
    ∃ m', m.accesses as = some m' ∧ (∀ p ∈ ps, Full m' p) ∧ Kept m m' ∧
      ∀ b o, (∀ p ∈ ps, ¬ p.covers b o) → m'.slotAt b o = m.slotAt b o
  | [], m, hf, _ => ⟨m, rfl, hf, Kept.refl m, fun _ _ _ => rfl⟩
  | a :: as, m, hf, ha => by
    obtain ⟨m₁, e₁, f₁, k₁, o₁⟩ := access_parts hd hf (ha a List.mem_cons_self)
    obtain ⟨m₂, e₂, f₂, k₂, o₂⟩ := accesses_parts hd as f₁ (fun a h => ha a (List.mem_cons_of_mem _ h))
    refine ⟨m₂, by simp only [Mem.accesses, e₁, Option.bind_some]; exact e₂, f₂, k₁.trans k₂, fun b o hn => ?_⟩
    rw [o₂ b o hn, o₁ b o hn]

theorem through_index {p : Part} {i : Nat} (hi : i < p.len) (a : Access) (ha : a.ptr = p.ptr.add i) : Through p a := by
  unfold Through Part.covers
  rw [ha]
  exact ⟨rfl, rfl, by simp only [Ptr.add]; omega, by simp only [Ptr.add]; omega⟩

theorem parent_owns {m m' : Mem} {b o : Nat} {t : Tag} {ps : List Part} (h : m.Owns b o t) (hk : Kept m m')
    (hf : ∀ p ∈ ps, Full m' p) (hup : ∀ p ∈ ps, Above t p.ptr.tag)
    (hout : ∀ b o, (∀ p ∈ ps, ¬ p.covers b o) → m'.slotAt b o = m.slotAt b o) : m'.Owns b o t := by
  by_cases hx : ∃ p ∈ ps, p.covers b o
  · obtain ⟨p, hp, hpc⟩ := hx
    refine Owns_up (full_covers.mp (hf p hp) b o hpc).1 (hup p hp) (hk.perms b o _ ?_)
    obtain ⟨s, hs, hs', _⟩ := h
    simpa [Mem.permAt, hs] using hs'
  · exact h.of_slot (hout b o (fun p hp hpc => hx ⟨p, hp, hpc⟩))

theorem parent_full {m m' : Mem} {q : Part} {ps : List Part} (h : Full m q) (hk : Kept m m')
    (hf : ∀ p ∈ ps, Full m' p) (hup : ∀ p ∈ ps, Above q.ptr.tag p.ptr.tag)
    (hout : ∀ b o, (∀ p ∈ ps, ¬ p.covers b o) → m'.slotAt b o = m.slotAt b o) : Full m' q := by
  rw [full_covers] at h ⊢
  intro b o hc
  obtain ⟨h1, h2⟩ := h b o hc
  refine ⟨parent_owns h1 hk hf hup hout, ?_⟩
  by_cases hx : ∃ p ∈ ps, p.covers b o
  · obtain ⟨p, hp, hpc⟩ := hx
    exact (full_covers.mp (hf p hp) b o hpc).2
  · unfold Mem.valAt at h2 ⊢
    rw [hout b o (fun p hp hpc => hx ⟨p, hp, hpc⟩)]; exact h2

theorem writes_stay_inside {m : Mem} {p q : Part} (hp : Full m p) (ha : Apart p q) {as : List Access}
    (has : ∀ a ∈ as, Through p a) :
    ∃ m', m.accesses as = some m' ∧ Full m' p ∧ ∀ i, i < q.len →
      m'.slotAt q.ptr.block (q.ptr.off + i) = m.slotAt q.ptr.block (q.ptr.off + i) := by
  obtain ⟨m', e, h1, _, h3⟩ := accesses_parts (ps := [p]) (List.pairwise_singleton _ _) as
    (by simpa using hp) (fun a h => ⟨p, List.mem_singleton.mpr rfl, has a h⟩)
  refine ⟨m', e, h1 p (List.mem_singleton.mpr rfl), fun i hi => h3 _ _ (fun r hr hc => ?_)⟩
  rw [List.mem_singleton.mp hr] at hc
  exact apart_covers ha hc ⟨rfl, by omega, by omega⟩

def subPart (q : Part) (o n : Nat) (k : Nat) : Part := ⟨⟨q.ptr.block, q.ptr.off + o, k :: q.ptr.tag⟩, n⟩

theorem borrow_part {w : World} {q : Part} (hf : w.mem.Fresh) (h : Full w.mem q) {o n : Nat} (hr : o + n ≤ q.len) :
    ∃ m', Act.borrow (q.ptr.add o) n .reserved w = .ok (subPart q o n w.mem.next).ptr { w with mem := m' } ∧
      m'.Fresh ∧ Full m' (subPart q o n w.mem.next) ∧ (∀ p, Full w.mem p → Full m' p) ∧
      m'.next = w.mem.next + 1 ∧ m'.blocks.length = w.mem.blocks.length ∧
      (∀ b o' t, w.mem.Owns b o' t → m'.Owns b o' t) ∧ (∀ b o', m'.valAt b o' = w.mem.valAt b o') ∧
      (∀ i, i < n → ∃ s, w.mem.slotAt q.ptr.block (q.ptr.off + o + i) = some s ∧
        m'.slotAt q.ptr.block (q.ptr.off + o + i) = some (s.lend (w.mem.next :: q.ptr.tag) .reserved)) ∧
      ∀ b o', ¬ (subPart q o n w.mem.next).covers b o' → m'.slotAt b o' = w.mem.slotAt b o' := by
  have hown : ∀ i, i < n → w.mem.Owns (q.ptr.add o).block ((q.ptr.add o).off + i) (q.ptr.add o).tag := fun i hi => by
    have := (h (o + i) (by omega)).1
    simp only [Ptr.add]; rw [Nat.add_assoc]; exact this
  obtain ⟨m', e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Mem.borrow_owned (q := .reserved) hf hown
  refine ⟨m', ?_, h1, fun i hi => ⟨h6 rfl i hi, ?_⟩, fun p hp i hi => ⟨h5 _ _ _ (hp i hi).1, by rw [h4]; exact (hp i hi).2⟩,
    h2, h3, h5, h4, h7, fun b o' hn => h8 b o' ?_⟩
  · simp only [Act.borrow, Act.onMem, e]; rfl
  · rw [h4]
    have hi : i < n := hi
    have := (h (o + i) (by omega)).2
    simp only [subPart]; rw [Nat.add_assoc]; exact this
  · have hn : ¬ (q.ptr.block = b ∧ q.ptr.off + o ≤ o' ∧ o' < q.ptr.off + o + n) := hn
    simp only [Ptr.add]
    omega

theorem split_exact {w : World} {q : Part} (hf : w.mem.Fresh) (h : Full w.mem q) {mid : Nat} (hm : mid ≤ q.len) :
    ∃ s t m', splitAt q mid w = .ok (⟨⟨q.ptr.block, q.ptr.off, s⟩, mid⟩, ⟨⟨q.ptr.block, q.ptr.off + mid, t⟩, q.len - mid⟩)
      { w with mem := m' } := by
  obtain ⟨m₁, e₁, f₁, _, k₁, _⟩ := borrow_part (o := 0) (n := mid) hf h (by omega)
  obtain ⟨m₂, e₂, _⟩ := borrow_part (w := { w with mem := m₁ }) (o := mid) (n := q.len - mid) f₁ (k₁ q h) (by omega)
  refine ⟨w.mem.next :: q.ptr.tag, m₁.next :: q.ptr.tag, m₂, ?_⟩
  unfold splitAt
  have e₀ : Act.guard (mid ≤ q.len) w = .ok () w := by simp [Act.guard, hm]
  rw [act_bind_ok e₀]
  exact (act_bind_ok (f := fun a => do
    let b ← Act.borrow (q.ptr.add mid) (q.len - mid) .reserved
    return ((⟨a, mid⟩, ⟨b, q.len - mid⟩) : Part × Part)) e₁).trans (act_bind_ok e₂)

theorem split_refuses {w : World} {q : Part} {mid : Nat} (hm : ¬ mid ≤ q.len) : splitAt q mid w = .stop w := by
  unfold splitAt
  rw [Act.bind_def]
  simp [Act.guard, hm]

theorem split_ok {w : World} {q : Part} (hf : w.mem.Fresh) (h : Full w.mem q) (mid : Nat) :
    Act.Ensures (splitAt q mid) w (fun r w' => w'.mem.Fresh ∧
      ∀ as, (∀ a ∈ as, Through r.1 a ∨ Through r.2 a) →
        ∃ m, w'.mem.accesses as = some m ∧ Full m r.1 ∧ Full m r.2 ∧ Full m q) := by
  unfold splitAt
  refine Act.ensures_bind (R := fun _ w' => mid ≤ q.len ∧ w = w') (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun _ => trivial)) ?_
  rintro _ _ ⟨hm, rfl⟩
  obtain ⟨m₁, e₁, f₁, a₁, k₁, n₁, _, _, _, _, _⟩ := borrow_part hf h (by omega : 0 + mid ≤ q.len)
  obtain ⟨m₂, e₂, f₂, a₂, k₂, n₂, _, _, _, _, _⟩ := borrow_part (w := { w with mem := m₁ }) f₁ (k₁ q h)
    (by omega : mid + (q.len - mid) ≤ q.len)
  refine ensures_step e₁ (ensures_step e₂ ⟨f₂, fun as has => ?_⟩)
  have hd : [subPart q 0 mid w.mem.next, subPart q mid (q.len - mid) m₁.next].Pairwise Apart := by
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true,
      List.Pairwise.nil, and_true]
    exact .inr (.inl (by simp only [subPart]; omega))
  obtain ⟨m, e, g1, g2, g3⟩ := accesses_parts hd as (m := m₂)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨k₂ _ a₁, a₂⟩)
    (fun a ha => (has a ha).elim (fun g => ⟨_, List.mem_cons_self, g⟩) (fun g => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, g⟩))
  refine ⟨m, e, g1 _ List.mem_cons_self, g1 _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
  refine parent_full (k₂ q (k₁ q h)) g2 g1 ?_ g3
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, subPart]
  exact ⟨List.suffix_cons _ _, List.suffix_cons _ _⟩

theorem judge_dead {t : Tag} {k : Kind} : ∀ {ps : Perms}, (t, Perm.dead) ∈ ps → judge t k ps = none
  | (a, p) :: rest, h => by
    simp only [judge]
    rcases List.mem_cons.mp h with h | h
    · cases h
      cases judge t k rest with
      | none => rfl
      | some r => simp only [Above.refl t, ite_true, Perm.dead_child]; rfl
    · rw [judge_dead h]

theorem overlap_always_fails {w : World} {q : Part} (hf : w.mem.Fresh) (h : Full w.mem q) {o₁ n₁ o₂ n₂ x : Nat}
    (h₁ : o₁ + n₁ ≤ q.len) (h₂ : o₂ + n₂ ≤ q.len) (hx₁ : o₁ ≤ x ∧ x < o₁ + n₁) (hx₂ : o₂ ≤ x ∧ x < o₂ + n₂) :
    Act.Ensures (do
      let a ← Act.borrow (q.ptr.add o₁) n₁ .reserved
      let b ← Act.borrow (q.ptr.add o₂) n₂ .reserved
      return ((⟨a, n₁⟩, ⟨b, n₂⟩) : Part × Part)) w (fun r w' => ∃ as,
        (∀ a ∈ as, Through r.1 a ∨ Through r.2 a) ∧ w'.mem.accesses as = none) (fun _ => False) := by
  obtain ⟨m₁, e₁, f₁, a₁, k₁, n₁', _, _, _, l₁, _⟩ := borrow_part hf h h₁
  obtain ⟨m₂, e₂, f₂, a₂, k₂, _, _, _, _, l₂, _⟩ := borrow_part (w := { w with mem := m₁ }) f₁ (k₁ q h) h₂
  refine ensures_step e₁ (ensures_step e₂ ?_)
  obtain ⟨s₀, hs₀, hs₁⟩ := l₁ (x - o₁) (by omega)
  obtain ⟨s₁, hs₁', hs₂⟩ := l₂ (x - o₂) (by omega)
  rw [show q.ptr.off + o₁ + (x - o₁) = q.ptr.off + x by omega] at hs₀ hs₁
  rw [show q.ptr.off + o₂ + (x - o₂) = q.ptr.off + x by omega] at hs₁' hs₂
  simp only at hs₁' hs₂
  rw [hs₁] at hs₁'; cases hs₁'
  obtain ⟨⟨s, hs, hp, ha⟩, _⟩ := full_covers.mp a₂ q.ptr.block (q.ptr.off + x)
    ⟨rfl, by simp only [subPart]; omega, by simp only [subPart]; omega⟩
  rw [hs₂] at hs; cases hs
  simp only [subPart] at hp ha
  obtain ⟨ps, t1, _, _⟩ := Mem.touch_owned (k := .write) hp ha
  have hne : ¬ m₁.next :: q.ptr.tag = w.mem.next :: q.ptr.tag := by intro e; injection e with e _; omega
  have hna : ¬ Above (w.mem.next :: q.ptr.tag) (m₁.next :: q.ptr.tag) := fun hab =>
    hne (List.IsSuffix.eq_of_length hab (by simp)).symm
  have hq := judge_permOf (u := w.mem.next :: q.ptr.tag) (Mem.touch_judge t1)
  have hpo : permOf ((s₀.lend (w.mem.next :: q.ptr.tag) .reserved).lend (m₁.next :: q.ptr.tag) .reserved).perms
      (w.mem.next :: q.ptr.tag) = some .reserved := by simp [Slot.lend, permOf, hne]
  rw [hpo, Option.bind_some, ite_eq_right hna] at hq
  have hsl := Mem.slotAt_putSlot_same (s' := ⟨some 0, ps⟩) hs₂
  have hj : Slot.touch ⟨some 0, ps⟩ (w.mem.next :: q.ptr.tag) .read = none := by
    unfold Slot.touch
    split
    · exact judge_dead (permOf_some_mem hq)
    · rfl
  refine ⟨[.write ⟨q.ptr.block, q.ptr.off + x, m₁.next :: q.ptr.tag⟩ 0,
    .read ⟨q.ptr.block, q.ptr.off + x, w.mem.next :: q.ptr.tag⟩], ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨.inr ⟨rfl, rfl, ?_, ?_⟩, .inl ⟨rfl, rfl, ?_, ?_⟩⟩ <;> simp only [subPart, Access.ptr] <;> omega
  · simp only [Mem.accesses, Mem.access, Mem.write, hs₂, t1, Option.map_some, Option.bind_some, Mem.read, hsl, hj]
    rfl

theorem overlap_fails : ∃ (w : World) (q : Part) (as : List Access), Full w.mem q ∧
    Act.Ensures (do
      let a ← Act.borrow q.ptr 2 .reserved
      let b ← Act.borrow (q.ptr.add 1) 2 .reserved
      return ((⟨a, 2⟩, ⟨b, 2⟩) : Part × Part)) w (fun r w' =>
        (∀ a ∈ as, Through r.1 a ∨ Through r.2 a) ∧ w'.mem.accesses as = none) := by
  refine ⟨{ mem := ⟨[⟨true, List.replicate 3 ⟨some 5, [([0], .active)]⟩⟩], 1⟩ }, ⟨⟨0, 0, [0]⟩, 3⟩,
    [.write ⟨0, 1, [2, 0]⟩ 7, .read ⟨0, 1, [1, 0]⟩], ?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp only at hi; omega
    rcases this with rfl | rfl | rfl <;>
      exact ⟨⟨⟨some 5, [([0], .active)]⟩, rfl, by decide, by decide⟩, by decide⟩
  · refine ⟨?_, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inr ⟨by decide, by unfold Part.covers; decide⟩, .inl ⟨by decide, by unfold Part.covers; decide⟩⟩

end Buffers
