import Model.Mem

namespace Model

theorem Above.refl (t : Tag) : Above t t := List.suffix_refl t

theorem Above.trans {a b c : Tag} (h : Above a b) (h' : Above b c) : Above a c := List.IsSuffix.trans h h'

theorem judge_some {t : Tag} {k : Kind} : ∀ {ps : Perms},
    (∀ e ∈ ps, Above e.1 t → (e.2.child k).isSome) → ∃ ps', judge t k ps = some ps'
  | [], _ => ⟨[], rfl⟩
  | (a, p) :: rest, h => by
    obtain ⟨r', hr⟩ := judge_some (ps := rest) (fun e he => h e (List.mem_cons_of_mem _ he))
    by_cases ha : Above a t
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (h (a, p) List.mem_cons_self ha)
      exact ⟨(a, q) :: r', by simp only [judge, hr, ha, ite_true]; rw [show p.child k = some q from hq]; rfl⟩
    · exact ⟨(a, p.foreign k) :: r', by simp only [judge, hr, ha, ite_false]⟩

theorem judge_mem {t : Tag} {k : Kind} : ∀ {ps ps' : Perms}, judge t k ps = some ps' →
    ∀ e' ∈ ps', ∃ e ∈ ps, e.1 = e'.1 ∧
      ((Above e.1 t ∧ e.2.child k = some e'.2) ∨ (¬ Above e.1 t ∧ e'.2 = e.2.foreign k))
  | [], ps', h, e', he => by simp only [judge, Option.some.injEq] at h; subst h; cases he
  | (a, p) :: rest, ps', h, e', he => by
    simp only [judge] at h
    cases hr : judge t k rest with
    | none => rw [hr] at h; cases h
    | some r' =>
      rw [hr] at h
      by_cases ha : Above a t
      · simp only [ha, ite_true] at h
        cases hc : p.child k with
        | none => rw [hc] at h; cases h
        | some q =>
          rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨(a, p), List.mem_cons_self, rfl, .inl ⟨ha, hc⟩⟩
          · obtain ⟨e, h1, h2⟩ := judge_mem hr e' he
            exact ⟨e, List.mem_cons_of_mem _ h1, h2⟩
      · simp only [ha, ite_false, Option.some.injEq] at h; subst h
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨(a, p), List.mem_cons_self, rfl, .inr ⟨ha, rfl⟩⟩
        · obtain ⟨e, h1, h2⟩ := judge_mem hr e' he
          exact ⟨e, List.mem_cons_of_mem _ h1, h2⟩

theorem judge_permOf {t u : Tag} {k : Kind} : ∀ {ps ps' : Perms}, judge t k ps = some ps' →
    permOf ps' u = (permOf ps u).bind (fun p => if Above u t then p.child k else some (p.foreign k))
  | [], ps', h => by simp only [judge, Option.some.injEq] at h; subst h; rfl
  | (a, p) :: rest, ps', h => by
    simp only [judge] at h
    cases hr : judge t k rest with
    | none => rw [hr] at h; cases h
    | some r' =>
      have ih := judge_permOf (u := u) hr
      rw [hr] at h
      by_cases ha : Above a t
      · simp only [ha, ite_true] at h
        cases hc : p.child k with
        | none => rw [hc] at h; cases h
        | some q =>
          rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          by_cases hu : a = u
          · subst hu; simp [permOf, ha, hc]
          · simpa [permOf, hu] using ih
      · simp only [ha, ite_false, Option.some.injEq] at h; subst h
        by_cases hu : a = u
        · subst hu; simp [permOf, ha]
        · simpa [permOf, hu] using ih

theorem Perm.dead_foreign (k : Kind) : Perm.dead.foreign k = .dead := rfl

theorem Perm.dead_child (k : Kind) : Perm.dead.child k = none := by cases k <;> rfl

theorem Perm.foreign_write {p : Perm} (h : p ≠ .cell) : p.foreign .write = .dead := by
  cases p <;> first | rfl | exact absurd rfl h

namespace Mem

theorem putSlot_next {m : Mem} {b o : Nat} {s : Slot} : (m.putSlot b o s).next = m.next := rfl

theorem slotAt_putSlot_same {m : Mem} {b o : Nat} {s s' : Slot} (h : m.slotAt b o = some s) :
    (m.putSlot b o s').slotAt b o = some s' := by
  unfold slotAt at h
  unfold slotAt putSlot
  cases hB : m.blocks[b]? with
  | none => rw [hB] at h; cases h
  | some B =>
    rw [hB] at h
    have hl : B.live = true := by cases e : B.live <;> simp [e] at h ⊢
    simp only [hl, ite_true] at h
    have hlt : o < B.slots.length := by
      rcases Nat.lt_or_ge o B.slots.length with g | g
      · exact g
      · rw [List.getElem?_eq_none g] at h; cases h
    simp [hB, hl, hlt]

theorem slotAt_putSlot_other {m : Mem} {b o b' o' : Nat} {s : Slot} (h : b' ≠ b ∨ o' ≠ o) :
    (m.putSlot b o s).slotAt b' o' = m.slotAt b' o' := by
  unfold slotAt putSlot
  by_cases hb : b' = b
  · subst hb
    have ho : o ≠ o' := fun e => (h.resolve_left (fun g => g rfl)) e.symm
    cases hB : m.blocks[b']? with
    | none => simp [hB]
    | some B => simp [hB, List.getElem?_set_ne ho]
  · have hb' : ¬ b = b' := fun e => hb e.symm
    simp [hb']

theorem slotAt_putSlot_none {m : Mem} {b o b' o' : Nat} {s : Slot} (h : m.slotAt b' o' = none) :
    (m.putSlot b o s).slotAt b' o' = none := by
  by_cases hs : b' ≠ b ∨ o' ≠ o
  · rw [slotAt_putSlot_other hs]; exact h
  · have hb : b' = b := Classical.byContradiction (fun g => hs (.inl g))
    have ho : o' = o := Classical.byContradiction (fun g => hs (.inr g))
    subst hb; subst ho
    unfold slotAt at h ⊢
    unfold putSlot
    cases hB : m.blocks[b']? with
    | none => simp [hB]
    | some B =>
      rw [hB] at h
      cases hl : B.live with
      | false => simp [hB, hl]
      | true =>
        simp only [hl, ite_true] at h
        have hge : B.slots.length ≤ o' := List.getElem?_eq_none_iff.mp h
        simp [hB, hl, hge]

def Owns (m : Mem) (b o : Nat) (t : Tag) : Prop :=
  ∃ s, m.slotAt b o = some s ∧ (permOf s.perms t).isSome ∧
    ∀ e ∈ s.perms, Above e.1 t → (e.2.child .write).isSome

theorem child_write_read {p : Perm} (h : (p.child .write).isSome) : (p.child .read).isSome := by
  cases p <;> simp [Perm.child] at h ⊢

theorem child_keeps {p q : Perm} {k : Kind} (h : (p.child .write).isSome) (hq : p.child k = some q) :
    (q.child .write).isSome := by
  cases p <;> cases k <;> simp [Perm.child] at h hq <;> subst hq <;> rfl

theorem touch_owned {s : Slot} {t : Tag} {k : Kind} (hs : (permOf s.perms t).isSome)
    (h : ∀ e ∈ s.perms, Above e.1 t → (e.2.child .write).isSome) :
    ∃ ps, s.touch t k = some ps ∧ (permOf ps t).isSome ∧ ∀ e ∈ ps, Above e.1 t → (e.2.child .write).isSome := by
  have hj : ∃ ps, judge t k s.perms = some ps := judge_some (fun e he ha => by
    cases k
    · exact child_write_read (h e he ha)
    · exact h e he ha)
  obtain ⟨ps, hp⟩ := hj
  refine ⟨ps, by simp [Slot.touch, hs, hp], ?_, ?_⟩
  · rw [judge_permOf hp]
    simp only [Above.refl t, ite_true]
    obtain ⟨p, hpo⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨e, he, hee⟩ : ∃ e ∈ s.perms, e = (t, p) := by
      unfold permOf at hpo
      cases hf : s.perms.find? (fun e => e.1 = t) with
      | none => rw [hf] at hpo; cases hpo
      | some e =>
        rw [hf] at hpo; simp only [Option.map_some, Option.some.injEq] at hpo
        have h1 := List.find?_some hf
        exact ⟨e, List.mem_of_find?_eq_some hf, by cases e; simp_all⟩
    subst hee
    have hw := h (t, p) he (Above.refl t)
    rw [hpo]
    cases k
    · exact child_write_read hw
    · exact hw
  · intro e' he' ha
    obtain ⟨e, he, h1, h2⟩ := judge_mem hp e' he'
    rw [← h1] at ha
    rcases h2 with ⟨_, hc⟩ | ⟨hn, _⟩
    · exact child_keeps (h e he ha) hc
    · exact absurd ha hn

theorem Owns.write {m : Mem} {b o : Nat} {t : Tag} (h : m.Owns b o t) (v : Nat) :
    ∃ m', m.write ⟨b, o, t⟩ v = some m' ∧ m'.Owns b o t ∧ m'.valAt b o = some v ∧ m'.next = m.next ∧
      m'.blocks.length = m.blocks.length ∧
      ∀ b' o', (b' ≠ b ∨ o' ≠ o) → m'.slotAt b' o' = m.slotAt b' o' := by
  obtain ⟨s, hs, hp, ha⟩ := h
  obtain ⟨ps, h1, h2, h3⟩ := touch_owned (k := .write) hp ha
  have hsl := slotAt_putSlot_same (s' := ⟨some v, ps⟩) hs
  refine ⟨m.putSlot b o ⟨some v, ps⟩, ?_, ⟨⟨some v, ps⟩, hsl, h2, h3⟩, ?_, rfl, ?_, ?_⟩
  · simp [Mem.write, hs, h1]
  · simp [valAt, hsl]
  · simp [putSlot]
  · intro b' o' hne; exact slotAt_putSlot_other hne

theorem Owns.read {m : Mem} {b o v : Nat} {t : Tag} (h : m.Owns b o t) (hv : m.valAt b o = some v) :
    ∃ m', m.read ⟨b, o, t⟩ = some (v, m') ∧ m'.Owns b o t ∧ m'.valAt b o = some v ∧ m'.next = m.next ∧
      m'.blocks.length = m.blocks.length ∧
      ∀ b' o', (b' ≠ b ∨ o' ≠ o) → m'.slotAt b' o' = m.slotAt b' o' := by
  obtain ⟨s, hs, hp, ha⟩ := h
  obtain ⟨ps, h1, h2, h3⟩ := touch_owned (k := .read) hp ha
  have hv' : s.val = some v := by simpa [valAt, hs] using hv
  have hsl := slotAt_putSlot_same (s' := ⟨some v, ps⟩) hs
  refine ⟨m.putSlot b o ⟨some v, ps⟩, ?_, ⟨⟨some v, ps⟩, hsl, h2, h3⟩, ?_, rfl, ?_, ?_⟩
  · simp [Mem.read, hs, h1, hv']
  · simp [valAt, hsl]
  · simp [putSlot]
  · intro b' o' hne; exact slotAt_putSlot_other hne

theorem Owns.take {m : Mem} {b o v : Nat} {t : Tag} (h : m.Owns b o t) (hv : m.valAt b o = some v) :
    ∃ m', m.take ⟨b, o, t⟩ = some (v, m') ∧ m'.Owns b o t ∧ m'.valAt b o = none ∧ m'.next = m.next ∧
      m'.blocks.length = m.blocks.length ∧
      ∀ b' o', (b' ≠ b ∨ o' ≠ o) → m'.slotAt b' o' = m.slotAt b' o' := by
  obtain ⟨s, hs, hp, ha⟩ := h
  obtain ⟨ps, h1, h2, h3⟩ := touch_owned (k := .read) hp ha
  have hv' : s.val = some v := by simpa [valAt, hs] using hv
  have hsl := slotAt_putSlot_same (s' := ⟨none, ps⟩) hs
  refine ⟨m.putSlot b o ⟨none, ps⟩, ?_, ⟨⟨none, ps⟩, hsl, h2, h3⟩, ?_, rfl, ?_, ?_⟩
  · simp [Mem.take, hs, h1, hv']
  · simp [valAt, hsl]
  · simp [putSlot]
  · intro b' o' hne; exact slotAt_putSlot_other hne

theorem Owns.of_slot {m m' : Mem} {b o : Nat} {t : Tag} (h : m.Owns b o t) (e : m'.slotAt b o = m.slotAt b o) :
    m'.Owns b o t := by
  obtain ⟨s, hs, h2⟩ := h
  exact ⟨s, e.trans hs, h2⟩

theorem alloc_owns {m : Mem} {n o : Nat} (ho : o < n) :
    (m.alloc n).2.Owns (m.alloc n).1.block o (m.alloc n).1.tag ∧ (m.alloc n).2.valAt (m.alloc n).1.block o = none := by
  have hs : (m.alloc n).2.slotAt (m.alloc n).1.block o = some ⟨none, [([m.next], .active)]⟩ := by
    simp [alloc, slotAt, ho]
  exact ⟨⟨_, hs, by simp [permOf, alloc], by intro e he _; simp at he; subst he; rfl⟩, by simp [valAt, hs]⟩

theorem alloc_other {m : Mem} {n b o : Nat} (hb : b < m.blocks.length) :
    (m.alloc n).2.slotAt b o = m.slotAt b o := by
  simp [alloc, slotAt, List.getElem?_append_left hb]

theorem slotAt_lt {m : Mem} {b o : Nat} {s : Slot} (h : m.slotAt b o = some s) : b < m.blocks.length := by
  unfold slotAt at h
  cases hB : m.blocks[b]? with
  | none => rw [hB] at h; cases h
  | some B => exact (List.getElem?_eq_some_iff.mp hB).1

theorem free_other {m m' : Mem} {p : Ptr} {b o : Nat} (h : m.free p = some m') (hb : b ≠ p.block) :
    m'.slotAt b o = m.slotAt b o := by
  unfold free at h
  cases hB : m.blocks[p.block]? with
  | none => rw [hB] at h; cases h
  | some B =>
    rw [hB] at h
    simp only at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      have hb' : ¬ p.block = b := fun e => hb e.symm
      simp [slotAt, hb']
    · cases h

theorem free_gone {m m' : Mem} {p : Ptr} {o : Nat} (h : m.free p = some m') : m'.slotAt p.block o = none := by
  unfold free at h
  cases hB : m.blocks[p.block]? with
  | none => rw [hB] at h; cases h
  | some B =>
    rw [hB] at h
    simp only at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      simp [slotAt, hB]
    · cases h

def Fresh (m : Mem) : Prop :=
  ∀ b o s, m.slotAt b o = some s → ∀ e ∈ s.perms, ∀ n ∈ e.1, n < m.next

theorem fresh_empty : empty.Fresh := by intro b o s h; simp [empty, slotAt] at h

theorem Fresh.putSlot {m : Mem} {b o : Nat} {s s' : Slot} (h : m.Fresh) (hs : m.slotAt b o = some s)
    (hp : ∀ e ∈ s'.perms, ∀ n ∈ e.1, n < m.next) : (m.putSlot b o s').Fresh := by
  intro b' o' s₂ h₂ e he n hn
  by_cases hne : b' ≠ b ∨ o' ≠ o
  · rw [slotAt_putSlot_other hne] at h₂
    exact h b' o' s₂ h₂ e he n hn
  · have hb : b' = b := Classical.byContradiction (fun g => hne (.inl g))
    have ho : o' = o := Classical.byContradiction (fun g => hne (.inr g))
    subst hb; subst ho
    rw [slotAt_putSlot_same hs] at h₂
    cases h₂
    exact hp e he n hn

theorem fresh_judge {m : Mem} {b o : Nat} {s : Slot} {t : Tag} {k : Kind} {ps : Perms} (h : m.Fresh)
    (hs : m.slotAt b o = some s) (hj : judge t k s.perms = some ps) : ∀ e ∈ ps, ∀ n ∈ e.1, n < m.next := by
  intro e' he' n hn
  obtain ⟨e, he, h1, _⟩ := judge_mem hj e' he'
  exact h b o s hs e he n (by rw [h1]; exact hn)

theorem touch_judge {s : Slot} {t : Tag} {k : Kind} {ps : Perms} (h : s.touch t k = some ps) :
    judge t k s.perms = some ps := by
  unfold Slot.touch at h
  split at h
  · exact h
  · cases h

theorem Fresh.read {m m' : Mem} {p : Ptr} {v : Nat} (h : m.Fresh) (hr : m.read p = some (v, m')) : m'.Fresh := by
  unfold Mem.read at hr
  cases hs : m.slotAt p.block p.off with
  | none => rw [hs] at hr; cases hr
  | some s =>
    rw [hs] at hr
    simp only at hr
    split at hr
    · rename_i ps v' ht hv
      cases hr
      exact h.putSlot hs (fresh_judge h hs (touch_judge ht))
    · cases hr

theorem Fresh.take {m m' : Mem} {p : Ptr} {v : Nat} (h : m.Fresh) (hr : m.take p = some (v, m')) : m'.Fresh := by
  unfold Mem.take at hr
  cases hs : m.slotAt p.block p.off with
  | none => rw [hs] at hr; cases hr
  | some s =>
    rw [hs] at hr
    simp only at hr
    split at hr
    · rename_i ps v' ht hv
      cases hr
      exact h.putSlot hs (fresh_judge h hs (touch_judge ht))
    · cases hr

theorem Fresh.write {m m' : Mem} {p : Ptr} {v : Nat} (h : m.Fresh) (hw : m.write p v = some m') : m'.Fresh := by
  unfold Mem.write at hw
  cases hs : m.slotAt p.block p.off with
  | none => rw [hs] at hw; cases hw
  | some s =>
    rw [hs] at hw
    cases ht : s.touch p.tag .write with
    | none => simp [ht] at hw
    | some ps =>
      simp only [ht, Option.map_some, Option.some.injEq] at hw
      subst hw
      exact h.putSlot hs (fresh_judge h hs (touch_judge ht))

theorem Fresh.poke {m m' : Mem} {p : Ptr} {v : Nat} (h : m.Fresh) (hw : m.poke p v = some m') : m'.Fresh := by
  unfold Mem.poke at hw
  cases hs : m.slotAt p.block p.off with
  | none => rw [hs] at hw; cases hw
  | some s =>
    rw [hs] at hw
    cases ht : judge p.tag .write s.perms with
    | none => simp [ht] at hw
    | some ps =>
      simp only [ht, Option.map_some, Option.some.injEq] at hw
      subst hw
      exact h.putSlot hs (fresh_judge h hs ht)

theorem slotAt_alloc_cases {m : Mem} {n b o : Nat} {s : Slot} (h : (m.alloc n).2.slotAt b o = some s) :
    m.slotAt b o = some s ∨ (b = m.blocks.length ∧ o < n ∧ s = ⟨none, [([m.next], .active)]⟩) := by
  rcases Nat.lt_trichotomy b m.blocks.length with hb | hb | hb
  · left; rwa [alloc_other hb] at h
  · right
    subst hb
    simp only [alloc, slotAt, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, ite_true, List.getElem?_replicate] at h
    split at h
    · rename_i hlt; cases h; exact ⟨rfl, hlt, rfl⟩
    · cases h
  · exfalso
    have : (m.alloc n).2.blocks[b]? = none := by
      apply List.getElem?_eq_none; simp [alloc]; omega
    simp [slotAt, this] at h

theorem Fresh.alloc {m : Mem} (h : m.Fresh) (n : Nat) : (m.alloc n).2.Fresh := by
  intro b o s hs e he k hk
  have hnx : (m.alloc n).2.next = m.next + 1 := rfl
  rcases slotAt_alloc_cases hs with h1 | ⟨_, _, rfl⟩
  · have := h b o s h1 e he k hk; omega
  · simp at he; subst he; simp at hk; omega

theorem Fresh.free {m m' : Mem} {p : Ptr} (h : m.Fresh) (hf : m.free p = some m') : m'.Fresh := by
  intro b o s hs e he k hk
  have hnx : m'.next = m.next := by
    unfold Mem.free at hf
    split at hf
    · cases hf
    · split at hf
      · cases hf; rfl
      · cases hf
  rw [hnx]
  by_cases hb : b = p.block
  · subst hb; rw [free_gone hf] at hs; cases hs
  · rw [free_other hf hb] at hs; exact h b o s hs e he k hk

theorem permOf_mem {ps : Perms} {t : Tag} (h : (permOf ps t).isSome) : ∃ q, (t, q) ∈ ps := by
  unfold permOf at h
  cases hf : ps.find? (fun e => e.1 = t) with
  | none => simp [hf] at h
  | some e =>
    have h1 : e.1 = t := by simpa using List.find?_some hf
    exact ⟨e.2, by rw [← h1]; exact List.mem_of_find?_eq_some hf⟩

theorem not_above_new {n : Nat} {p t : Tag} (h : ∀ k ∈ t, k < n) : ¬ Above (n :: p) t := by
  intro ha
  have := h n (List.IsSuffix.subset ha List.mem_cons_self)
  omega

def Lendable (s : Slot) (t : Tag) : Prop :=
  (permOf s.perms t).isSome ∧ s.perms.all (fun e => Above e.1 t → e.2 ≠ .dead)

def _root_.Model.Slot.lend (s : Slot) (t : Tag) (q : Perm) : Slot := { s with perms := (t, q) :: s.perms }

theorem Owns.lendable {m : Mem} {b o : Nat} {t : Tag} (h : m.Owns b o t) :
    ∃ s, m.slotAt b o = some s ∧ Lendable s t := by
  obtain ⟨s, hs, hso, ha⟩ := h
  refine ⟨s, hs, hso, ?_⟩
  rw [List.all_eq_true]
  intro e he
  simp only [decide_eq_true_eq]
  intro hab hd
  have := ha e he hab
  rw [hd] at this
  cases this

theorem borrowSlots_char {p : Ptr} {q : Perm} : ∀ (n : Nat) {m : Mem},
    (∀ i, i < n → ∃ s, m.slotAt p.block (p.off + i) = some s ∧ Lendable s p.tag) →
    ∃ m', m.borrowSlots p q n = some m' ∧ m'.next = m.next ∧ m'.blocks.length = m.blocks.length ∧
      ∀ b o, m'.slotAt b o = if b = p.block ∧ p.off ≤ o ∧ o < p.off + n
        then (m.slotAt b o).map (fun s => s.lend (m.next :: p.tag) q) else m.slotAt b o
  | 0, m, _ => ⟨m, rfl, rfl, rfl, fun b o => by rw [ite_eq_right (by omega)]⟩
  | n + 1, m, ho => by
    obtain ⟨s, hs, hl⟩ := ho n (by omega)
    have hoth : ∀ b o, (b ≠ p.block ∨ o ≠ p.off + n) →
        (m.putSlot p.block (p.off + n) (s.lend (m.next :: p.tag) q)).slotAt b o = m.slotAt b o :=
      fun b o h => slotAt_putSlot_other h
    obtain ⟨m', h1, h2, h3, h4⟩ := borrowSlots_char n (m := m.putSlot p.block (p.off + n) (s.lend (m.next :: p.tag) q))
      (fun i hi => by
        obtain ⟨s₂, h₂, hl₂⟩ := ho i (by omega)
        exact ⟨s₂, by rw [hoth _ _ (.inr (by omega))]; exact h₂, hl₂⟩)
    refine ⟨m', ?_, h2, by rw [h3]; simp [putSlot], ?_⟩
    · simp only [borrowSlots, hs]
      rw [ite_eq_left (show (permOf s.perms p.tag).isSome ∧
        s.perms.all (fun e => Above e.1 p.tag → e.2 ≠ .dead) from hl)]
      exact h1
    · intro b o
      rw [h4 b o]
      by_cases hhere : b = p.block ∧ o = p.off + n
      · obtain ⟨rfl, rfl⟩ := hhere
        rw [ite_eq_right (by omega), ite_eq_left (by omega), slotAt_putSlot_same hs, hs]; rfl
      · have hne : b ≠ p.block ∨ o ≠ p.off + n := by
          rcases Decidable.em (b = p.block) with e | e
          · exact .inr (fun g => hhere ⟨e, g⟩)
          · exact .inl e
        rw [hoth b o hne, putSlot_next]
        by_cases hin : b = p.block ∧ p.off ≤ o ∧ o < p.off + n
        · rw [ite_eq_left hin, ite_eq_left (by omega)]
        · rw [ite_eq_right hin, ite_eq_right (by
            rintro ⟨h5, h6, h7⟩
            rcases hne with h8 | h8
            · exact h8 h5
            · exact hin ⟨h5, h6, by omega⟩)]

theorem borrow_owned {m : Mem} {p : Ptr} {n : Nat} {q : Perm} (hf : m.Fresh)
    (ho : ∀ i, i < n → m.Owns p.block (p.off + i) p.tag) :
    ∃ m', m.borrow p n q = some ({ p with tag := m.next :: p.tag }, m') ∧ m'.Fresh ∧ m'.next = m.next + 1 ∧
      m'.blocks.length = m.blocks.length ∧ (∀ b o, m'.valAt b o = m.valAt b o) ∧
      (∀ b o t, m.Owns b o t → m'.Owns b o t) ∧
      ((q.child .write).isSome → ∀ i, i < n → m'.Owns p.block (p.off + i) (m.next :: p.tag)) ∧
      (∀ i, i < n → ∃ s, m.slotAt p.block (p.off + i) = some s ∧
        m'.slotAt p.block (p.off + i) = some (s.lend (m.next :: p.tag) q)) ∧
      (∀ b o, (b ≠ p.block ∨ o < p.off ∨ p.off + n ≤ o) → m'.slotAt b o = m.slotAt b o) := by
  obtain ⟨m', h1, h2, h3, h4⟩ := borrowSlots_char n (q := q) (fun i hi => (ho i hi).lendable)
  have hs' : ∀ b o, ({ m' with next := m.next + 1 } : Mem).slotAt b o = m'.slotAt b o := fun _ _ => rfl
  have hptag : ∀ {b o : Nat} {t : Tag} {s : Slot}, m.slotAt b o = some s → (permOf s.perms t).isSome →
      ∀ k ∈ t, k < m.next := by
    intro b o t s hs hp
    obtain ⟨r, hr⟩ := permOf_mem hp
    exact hf _ _ _ hs _ hr
  refine ⟨{ m' with next := m.next + 1 }, by simp [borrow, h1], ?_, rfl, h3, ?_, ?_, ?_, ?_, ?_⟩
  · intro b o s hs e he k hk
    show k < m.next + 1
    rw [hs', h4] at hs
    split at hs
    · rename_i hin
      cases hso : m.slotAt b o with
      | none => rw [hso] at hs; cases hs
      | some s₀ =>
        rw [hso] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
        rcases List.mem_cons.mp he with rfl | he
        · obtain ⟨s₁, hs₁, hp₁, _⟩ := ho (o - p.off) (by omega)
          rcases List.mem_cons.mp hk with rfl | hk
          · omega
          · have := hptag hs₁ hp₁ k hk; omega
        · have := hf b o s₀ hso e he k hk; omega
    · have := hf b o s hs e he k hk; omega
  · intro b o
    unfold valAt
    rw [hs', h4]
    split
    · cases m.slotAt b o <;> rfl
    · rfl
  · intro b o t ⟨s, hs, hp, ha⟩
    have ht := hptag hs hp
    unfold Owns
    rw [hs', h4, hs]
    split
    · refine ⟨s.lend (m.next :: p.tag) q, rfl, ?_, ?_⟩
      · by_cases he : m.next :: p.tag = t
        · simp [Slot.lend, permOf, he]
        · simpa [Slot.lend, permOf, he] using hp
      · intro e he hab
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd hab (not_above_new ht)
        · exact ha e he hab
    · exact ⟨s, rfl, hp, ha⟩
  · intro hq i hi
    obtain ⟨s, hs, hp, ha⟩ := ho i hi
    unfold Owns
    rw [hs', h4, hs, ite_eq_left (by omega)]
    refine ⟨s.lend (m.next :: p.tag) q, rfl, by simp [Slot.lend, permOf], ?_⟩
    intro e he hab
    rcases List.mem_cons.mp he with rfl | he
    · exact hq
    · rcases List.suffix_cons_iff.mp hab with h5 | h5
      · have : m.next ∈ e.1 := by rw [h5]; exact List.mem_cons_self
        have := hf _ _ _ hs e he _ this
        omega
      · exact ha e he h5
  · intro i hi
    obtain ⟨s, hs, _⟩ := ho i hi
    exact ⟨s, hs, by rw [hs', h4, hs, ite_eq_left (by omega)]; rfl⟩
  · intro b o hout
    rw [hs', h4, ite_eq_right (by omega)]

end Mem

theorem read_inv {m m' : Mem} {p : Ptr} {v : Nat} (h : m.read p = some (v, m')) :
    ∃ s ps, m.slotAt p.block p.off = some s ∧ s.val = some v ∧ judge p.tag .read s.perms = some ps ∧
      m' = m.putSlot p.block p.off ⟨some v, ps⟩ := by
  unfold Mem.read at h
  cases hs : m.slotAt p.block p.off with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    simp only at h
    split at h
    · rename_i ps v' ht hv
      cases h
      exact ⟨s, ps, rfl, hv, Mem.touch_judge ht, rfl⟩
    · cases h

theorem take_inv {m m' : Mem} {p : Ptr} {v : Nat} (h : m.take p = some (v, m')) :
    ∃ s ps, m.slotAt p.block p.off = some s ∧ s.val = some v ∧ judge p.tag .read s.perms = some ps ∧
      m' = m.putSlot p.block p.off ⟨none, ps⟩ := by
  unfold Mem.take at h
  cases hs : m.slotAt p.block p.off with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    simp only at h
    split at h
    · rename_i ps v' ht hv
      cases h
      exact ⟨s, ps, rfl, hv, Mem.touch_judge ht, rfl⟩
    · cases h

theorem write_inv {m m' : Mem} {p : Ptr} {v : Nat} (h : m.write p v = some m') :
    ∃ s ps, m.slotAt p.block p.off = some s ∧ judge p.tag .write s.perms = some ps ∧
      m' = m.putSlot p.block p.off ⟨some v, ps⟩ := by
  unfold Mem.write at h
  cases hs : m.slotAt p.block p.off with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    cases ht : s.touch p.tag .write with
    | none => simp [ht] at h
    | some ps =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      exact ⟨s, ps, rfl, Mem.touch_judge ht, h.symm⟩

theorem poke_inv {m m' : Mem} {p : Ptr} {v : Nat} (h : m.poke p v = some m') :
    ∃ s ps, m.slotAt p.block p.off = some s ∧ judge p.tag .write s.perms = some ps ∧
      m' = m.putSlot p.block p.off ⟨some v, ps⟩ := by
  unfold Mem.poke at h
  cases hs : m.slotAt p.block p.off with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    cases ht : judge p.tag .write s.perms with
    | none => simp [ht] at h
    | some ps =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      exact ⟨s, ps, rfl, ht, h.symm⟩

end Model
