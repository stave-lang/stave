import Invariants.Loads

open Model

namespace Invariants

def Marked (m : Mem) (b o : Nat) (t : Tag) : Prop :=
  b < m.blocks.length ∧ ∀ s, m.slotAt b o = some s → ∃ k, (t, k) ∈ s.perms ∧ k ≠ .cell

def Keeps (m : Mem) (b o : Nat) (t : Tag) (v : Nat) : Prop :=
  b < m.blocks.length ∧
    ∀ s, m.slotAt b o = some s → ∃ k, (t, k) ∈ s.perms ∧ k ≠ .cell ∧ (k = .dead ∨ s.val = some v ∨ s.val = none)

def Sealed (m : Mem) (b o : Nat) (u : Tag) : Prop :=
  b < m.blocks.length ∧ ∀ s, m.slotAt b o = some s → ∃ k, (u, k) ∈ s.perms ∧ (k = .frozen ∨ k = .dead)

def Harmless (m : Mem) (b o : Nat) (t τ : Tag) : Prop :=
  ¬ Above t τ ∨ ∃ u, Above u τ ∧ Sealed m b o u

theorem Perm.child_not_cell {p q : Perm} {k : Kind} (h : p.child k = some q) (hp : p ≠ .cell) : q ≠ .cell := by
  cases p <;> cases k <;> simp [Perm.child] at h hp ⊢ <;> subst h <;> simp

theorem Perm.foreign_not_cell {p : Perm} {k : Kind} (hp : p ≠ .cell) : p.foreign k ≠ .cell := by
  cases p <;> cases k <;> simp [Perm.foreign] at hp ⊢

theorem judge_read_keeps {t u : Tag} {k : Perm} {ps ps' : Perms} (h : judge u .read ps = some ps')
    (hm : (t, k) ∈ ps) (hc : k ≠ .cell) : ∃ k', (t, k') ∈ ps' ∧ k' ≠ .cell ∧ (k = .dead → k' = .dead) := by
  obtain ⟨k', h1, h2 | h2⟩ := judge_member h hm
  · refine ⟨k', h1, Perm.child_not_cell h2.2 hc, fun e => ?_⟩
    rw [e] at h2; cases h2.2
  · refine ⟨k', h1, by rw [h2.2]; exact Perm.foreign_not_cell hc, fun e => ?_⟩
    rw [h2.2, e]; rfl

theorem judge_sealed {t u : Tag} {k : Perm} {κ : Kind} {ps ps' : Perms} (h : judge t κ ps = some ps')
    (hm : (u, k) ∈ ps) (hk : k = .frozen ∨ k = .dead) :
    (κ = .write → ¬ Above u t) ∧ ∃ k', (u, k') ∈ ps' ∧ (k' = .frozen ∨ k' = .dead) := by
  obtain ⟨k', h1, h2 | h2⟩ := judge_member h hm
  · rcases hk with rfl | rfl <;> cases κ <;> simp [Perm.child] at h2
    exact ⟨by simp, k', h1, .inl h2.2.symm⟩
  · refine ⟨fun _ => h2.1, k', h1, ?_⟩
    rw [h2.2]
    rcases hk with rfl | rfl <;> cases κ <;> simp [Perm.foreign]

theorem harmless_write_kills {m : Mem} {b o : Nat} {t τ : Tag} {k : Perm} {s : Slot} {ps' : Perms}
    (hh : Harmless m b o t τ) (hs : m.slotAt b o = some s) (h : judge τ .write s.perms = some ps')
    (hm : (t, k) ∈ s.perms) (hc : k ≠ .cell) : (t, .dead) ∈ ps' := by
  rcases hh with hh | ⟨u, hu, _, hf⟩
  · obtain ⟨k', h1, h2 | h2⟩ := judge_member h hm
    · exact absurd h2.1 hh
    · rw [h2.2, Perm.foreign_write hc] at h1; exact h1
  · obtain ⟨k₂, h1, h2⟩ := hf s hs
    exact absurd hu ((judge_sealed h h1 h2).1 rfl)

inductive Event where
  | deed (d : Deed)
  | take (p : Ptr)
deriving Repr

def event (m : Mem) : Event → Option Mem
  | .deed d => deed m d
  | .take p => (m.take p).map (·.2)

def events (m : Mem) : List Event → Option Mem
  | [] => some m
  | e :: es => (event m e).bind (fun m' => events m' es)

def Writes (p : Ptr) : Event → Prop := fun e =>
  ∃ v, e = .deed (.access (.write p v)) ∨ e = .deed (.outside p v)

theorem event_length {m m' : Mem} {e : Event} (h : event m e = some m') :
    m.blocks.length ≤ m'.blocks.length := by
  cases e with
  | deed d => exact deed_length h
  | take p =>
    obtain ⟨⟨v, m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s, ps, _, _, _, rfl⟩ := take_inv hr
    exact Nat.le_of_eq putSlot_length.symm

theorem event_none {m m' : Mem} {e : Event} {b o : Nat} (h : event m e = some m') (hb : b < m.blocks.length)
    (hs : m.slotAt b o = none) : m'.slotAt b o = none := by
  cases e with
  | deed d => exact deed_none h hb hs
  | take p =>
    obtain ⟨⟨v, m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s, ps, _, _, _, rfl⟩ := take_inv hr
    exact Mem.slotAt_putSlot_none hs

inductive Turns (m m' : Mem) (e : Event) (b o : Nat) (s s' : Slot) : Prop
  | written (p : Ptr) (w : Writes p e) (hb : p.block = b) (ho : p.off = o) (hv : ∃ v, s'.val = some v)
      (hj : judge p.tag .write s.perms = some s'.perms)
  | seen (p : Ptr) (hj : judge p.tag .read s.perms = some s'.perms) (hv : s'.val = s.val ∨ s'.val = none)
  | lent (τ : Tag) (q : Perm) (hp : s'.perms = (m.next :: τ, q) :: s.perms) (hv : s'.val = s.val)
      (hk : ∃ k, (τ, k) ∈ s.perms) (hn : m'.next = m.next + 1)
  | same (h : s' = s)

theorem event_turns {m m' : Mem} {e : Event} {b o : Nat} {s s' : Slot} (h : event m e = some m')
    (hs : m.slotAt b o = some s) (hs' : m'.slotAt b o = some s') : Turns m m' e b o s s' := by
  cases e with
  | deed d =>
    rcases deed_change h hs with ⟨p, v, ps, h1, h2, h3, h4, h5⟩ | ⟨p, ps, h1, h2, h3, h4, h5⟩ |
        ⟨p, n, q, h1, h2, h3, h4, h5⟩ | h5 | h5 <;> rw [hs'] at h5
    · cases h5
      exact .written p ⟨v, h1.elim (fun g => .inl (by rw [g])) (fun g => .inr (by rw [g]))⟩ h2 h3 ⟨v, rfl⟩ h4
    · cases h5; exact .seen p h4 (.inl rfl)
    · cases h5
      subst h1; subst h2
      obtain ⟨⟨p', m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .lent _ _ rfl rfl (borrow_knows hr hs h3 h4) (borrow_next hr)
    · cases h5; exact .same rfl
    · cases h5
  | take p =>
    obtain ⟨⟨v, m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s₁, ps, h1, h2, h3, rfl⟩ := take_inv hr
    rcases slotAt_touch (s' := ⟨none, ps⟩) hs h1 with ⟨_, rfl, h4⟩ | h4 <;>
      (have h4' := hs'.symm.trans h4; cases h4')
    · exact .seen p h3 (.inr rfl)
    · exact .same rfl

theorem marked_event {m m' : Mem} {e : Event} {b o : Nat} {t : Tag} (h : event m e = some m')
    (hk : Marked m b o t) : Marked m' b o t := by
  refine ⟨Nat.lt_of_lt_of_le hk.1 (event_length h), fun s' hs' => ?_⟩
  cases hs : m.slotAt b o with
  | none => rw [event_none h hk.1 hs] at hs'; cases hs'
  | some s =>
    obtain ⟨k, h1, h2⟩ := hk.2 s hs
    cases event_turns h hs hs' with
    | written p w hb ho hv hj =>
      obtain ⟨k', h3, h4 | h4⟩ := judge_member hj h1
      · exact ⟨k', h3, Perm.child_not_cell h4.2 h2⟩
      · exact ⟨k', h3, by rw [h4.2]; exact Perm.foreign_not_cell h2⟩
    | seen p hj hv =>
      obtain ⟨k', h3, h4, _⟩ := judge_read_keeps hj h1 h2
      exact ⟨k', h3, h4⟩
    | lent τ q hp hv _ _ => exact ⟨k, by rw [hp]; exact List.mem_cons_of_mem _ h1, h2⟩
    | same e => subst e; exact ⟨k, h1, h2⟩

theorem sealed_event {m m' : Mem} {e : Event} {b o : Nat} {u : Tag} (h : event m e = some m')
    (hk : Sealed m b o u) : Sealed m' b o u := by
  refine ⟨Nat.lt_of_lt_of_le hk.1 (event_length h), fun s' hs' => ?_⟩
  cases hs : m.slotAt b o with
  | none => rw [event_none h hk.1 hs] at hs'; cases hs'
  | some s =>
    obtain ⟨k, h1, h2⟩ := hk.2 s hs
    cases event_turns h hs hs' with
    | written p w hb ho hv hj => exact (judge_sealed hj h1 h2).2
    | seen p hj hv => exact (judge_sealed hj h1 h2).2
    | lent τ q hp hv _ _ => exact ⟨k, by rw [hp]; exact List.mem_cons_of_mem _ h1, h2⟩
    | same e => subst e; exact ⟨k, h1, h2⟩

theorem harmless_event {m m' : Mem} {e : Event} {b o : Nat} {t τ : Tag} (h : event m e = some m')
    (hh : Harmless m b o t τ) : Harmless m' b o t τ := by
  rcases hh with hh | ⟨u, hu, hs⟩
  · exact .inl hh
  · exact .inr ⟨u, hu, sealed_event h hs⟩

theorem keeps_event {m m' : Mem} {e : Event} {b o v : Nat} {t : Tag} (h : event m e = some m')
    (hw : ∀ p, Writes p e → p.block = b → p.off = o → Harmless m b o t p.tag)
    (hk : Keeps m b o t v) : Keeps m' b o t v := by
  refine ⟨Nat.lt_of_lt_of_le hk.1 (event_length h), fun s' hs' => ?_⟩
  cases hs : m.slotAt b o with
  | none => rw [event_none h hk.1 hs] at hs'; cases hs'
  | some s =>
    obtain ⟨k, h1, h2, h3⟩ := hk.2 s hs
    cases event_turns h hs hs' with
    | written p w hb ho hv hj =>
      exact ⟨.dead, harmless_write_kills (hw p w hb ho) hs hj h1 h2, by simp, .inl rfl⟩
    | seen p hj hv =>
      obtain ⟨k', h4, h5, h6⟩ := judge_read_keeps hj h1 h2
      refine ⟨k', h4, h5, h3.imp h6 (fun h3 => ?_)⟩
      rcases hv with hv | hv
      · rw [hv]; exact h3
      · exact .inr hv
    | lent τ q hp hv _ _ => exact ⟨k, by rw [hp]; exact List.mem_cons_of_mem _ h1, h2, by rw [hv]; exact h3⟩
    | same e => subst e; exact ⟨k, h1, h2, h3⟩

theorem keeps_read {m m' : Mem} {q : Ptr} {t : Tag} {v w : Nat} (hk : Keeps m q.block q.off t v)
    (hr : m.read q = some (w, m')) (hq : Above t q.tag) : w = v := by
  obtain ⟨s, ps, hs, hv, hj, _⟩ := read_inv hr
  obtain ⟨k, h1, h2, h3⟩ := hk.2 s hs
  obtain ⟨k', _, h4 | h4⟩ := judge_member hj h1
  · rcases h3 with rfl | h3 | h3
    · cases h4.2
    · rw [hv] at h3; exact Option.some.inj h3
    · rw [hv] at h3; cases h3
  · exact absurd hq h4.1

theorem read_keeps {m m' : Mem} {p : Ptr} {t : Tag} {v : Nat} {k : Perm} (hr : m.read p = some (v, m'))
    (hk : m.permAt p.block p.off t = some k) (hc : k ≠ .cell) : Keeps m' p.block p.off t v := by
  obtain ⟨s, ps, hs, hv, hj, rfl⟩ := read_inv hr
  refine ⟨by rw [putSlot_length]; exact Mem.slotAt_lt hs, fun s' hs' => ?_⟩
  rw [Mem.slotAt_putSlot_same hs] at hs'
  cases hs'
  have hp : permOf s.perms t = some k := by simpa [Mem.permAt, hs] using hk
  obtain ⟨k', h1, h2, _⟩ := judge_read_keeps hj (permOf_member hp) hc
  exact ⟨k', h1, h2, .inr (.inl rfl)⟩

theorem deeds_events {ds : List Deed} : ∀ {m : Mem}, deeds m ds = events m (ds.map .deed) := by
  induction ds with
  | nil => intro m; rfl
  | cons d ds ih =>
    intro m
    simp only [deeds, events, List.map_cons, event]
    cases deed m d with
    | none => rfl
    | some m' => exact ih

theorem keeps_events {b o v : Nat} {t : Tag} : ∀ {es : List Event} {m m' : Mem}, events m es = some m' →
    (∀ e ∈ es, ∀ p, Writes p e → p.block = b → p.off = o → ¬ Above t p.tag) →
    Keeps m b o t v → Keeps m' b o t v
  | [], m, m', h, _, hk => by cases h; exact hk
  | e :: es, m, m', h, hw, hk => by
    obtain ⟨m₁, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact keeps_events h2 (fun e' he' => hw e' (List.mem_cons_of_mem _ he'))
      (keeps_event h1 (fun p w hb ho => .inl (hw e List.mem_cons_self p w hb ho)) hk)

theorem reload_same_with_moves {m₀ m₁ m₂ m₃ : Mem} {p q : Ptr} {t : Tag} {v w : Nat} {es : List Event}
    (h₁ : m₀.read p = some (v, m₁)) (hd : events m₁ es = some m₂) (h₂ : m₂.read q = some (w, m₃))
    (hq : Above t q.tag) (hb : q.block = p.block) (ho : q.off = p.off)
    (ht : ∃ k, m₀.permAt p.block p.off t = some k ∧ k ≠ .cell)
    (hs : ∀ e ∈ es, ∀ r, Writes r e → r.block = p.block → r.off = p.off → ¬ Above t r.tag) : w = v := by
  obtain ⟨k, hk, hc⟩ := ht
  have h := keeps_events hd hs (read_keeps h₁ hk hc)
  rw [← hb, ← ho] at h
  exact keeps_read h h₂ hq

theorem reload_same {m₀ m₁ m₂ m₃ : Mem} {p q : Ptr} {t : Tag} {v w : Nat} {ds : List Deed}
    (h₁ : m₀.read p = some (v, m₁)) (hd : deeds m₁ ds = some m₂) (h₂ : m₂.read q = some (w, m₃))
    (hp : Above t p.tag) (hq : Above t q.tag) (hb : q.block = p.block) (ho : q.off = p.off)
    (ht : ∃ k, m₀.permAt p.block p.off t = some k ∧ k ≠ .cell)
    (hs : ∀ d ∈ ds, Spares t p.block p.off d) : w = v := by
  have _ := hp
  refine reload_same_with_moves h₁ (deeds_events ▸ hd) h₂ hq hb ho ht (fun e he r hr => ?_)
  obtain ⟨d, hd', rfl⟩ := List.mem_map.mp he
  obtain ⟨x, hx⟩ := hr
  exact hs d hd' r x (hx.imp (fun g => by cases g; rfl) (fun g => by cases g; rfl))

def sparing (t : Tag) (b o : Nat) : Deed → Bool
  | .access (.write p _) => ¬ (p.block = b ∧ p.off = o ∧ Above t p.tag)
  | .outside p _ => ¬ (p.block = b ∧ p.off = o ∧ Above t p.tag)
  | _ => true

theorem spares_of {t : Tag} {b o : Nat} {d : Deed} (h : sparing t b o d = true) : Spares t b o d := by
  intro p v hd hb ho ha
  rcases hd with rfl | rfl <;> simp only [sparing, decide_eq_true_eq] at h <;> exact h ⟨hb, ho, ha⟩

theorem reload_same_listed {m₀ m₁ m₂ m₃ : Mem} {p q : Ptr} {t : Tag} {v w : Nat} {k : Perm} {ds : List Deed}
    (h₁ : m₀.read p = some (v, m₁)) (hd : deeds m₁ ds = some m₂) (h₂ : m₂.read q = some (w, m₃))
    (hp : Above t p.tag) (hq : Above t q.tag) (hb : q.block = p.block) (ho : q.off = p.off)
    (ht : m₀.permAt p.block p.off t = some k) (hk : k ≠ .cell)
    (hs : ds.all (sparing t p.block p.off) = true) : w = v :=
  reload_same h₁ hd h₂ hp hq hb ho ⟨k, ht, hk⟩ (fun d hd => spares_of (List.all_eq_true.mp hs d hd))

theorem sealed_events {b o : Nat} {u : Tag} : ∀ {es : List Event} {m m' : Mem}, events m es = some m' →
    Sealed m b o u → Sealed m' b o u
  | [], m, m', h, hk => by cases h; exact hk
  | e :: es, m, m', h, hk => by
    obtain ⟨m₁, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact sealed_events h2 (sealed_event h1 hk)

theorem keeps_events_sealed {b o v : Nat} {t : Tag} : ∀ {es : List Event} {m m' : Mem}, events m es = some m' →
    Sealed m b o t → Keeps m b o t v → Keeps m' b o t v
  | [], m, m', h, _, hk => by cases h; exact hk
  | e :: es, m, m', h, hs, hk => by
    obtain ⟨m₁, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    refine keeps_events_sealed h2 (sealed_event h1 hs) (keeps_event h1 (fun p _ _ _ => ?_) hk)
    rcases Decidable.em (Above t p.tag) with g | g
    · exact .inr ⟨t, g, hs⟩
    · exact .inl g

theorem reload_shared {m₀ m₁ m₂ m₃ : Mem} {p q : Ptr} {t : Tag} {v w : Nat} {es : List Event}
    (h₁ : m₀.read p = some (v, m₁)) (hd : events m₁ es = some m₂) (h₂ : m₂.read q = some (w, m₃))
    (hq : Above t q.tag) (hb : q.block = p.block) (ho : q.off = p.off)
    (ht : m₀.permAt p.block p.off t = some .frozen) : w = v := by
  have hk := read_keeps h₁ ht (by simp)
  have hseal : Sealed m₁ p.block p.off t := by
    obtain ⟨s, ps, hs, hv, hj, rfl⟩ := read_inv h₁
    refine ⟨by rw [putSlot_length]; exact Mem.slotAt_lt hs, fun s' hs' => ?_⟩
    rw [Mem.slotAt_putSlot_same hs] at hs'
    cases hs'
    have hp : permOf s.perms t = some .frozen := by simpa [Mem.permAt, hs] using ht
    exact (judge_sealed hj (permOf_member hp) (.inl rfl)).2
  have h := keeps_events_sealed hd hseal hk
  rw [← hb, ← ho] at h
  exact keeps_read h h₂ hq

def cellMem : Mem := ⟨[⟨true, [⟨some 1, [([1, 0], .cell), ([2, 0], .cell), ([0], .active)]⟩]⟩], 3⟩

theorem reload_cell_differs : ∃ (m₀ m₁ m₂ m₃ : Mem) (p q : Ptr) (t : Tag) (v w : Nat) (ds : List Deed),
    m₀.read p = some (v, m₁) ∧ deeds m₁ ds = some m₂ ∧ m₂.read q = some (w, m₃) ∧
    Above t p.tag ∧ Above t q.tag ∧ q.block = p.block ∧ q.off = p.off ∧
    m₀.permAt p.block p.off t = some .cell ∧ (∀ d ∈ ds, Spares t p.block p.off d) ∧ w ≠ v := by
  refine ⟨cellMem, ⟨[⟨true, [⟨some 1, [([1, 0], .cell), ([2, 0], .cell), ([0], .active)]⟩]⟩], 3⟩,
    ⟨[⟨true, [⟨some 7, [([1, 0], .cell), ([2, 0], .cell), ([0], .active)]⟩]⟩], 3⟩,
    ⟨[⟨true, [⟨some 7, [([1, 0], .cell), ([2, 0], .cell), ([0], .active)]⟩]⟩], 3⟩,
    ⟨0, 0, [1, 0]⟩, ⟨0, 0, [1, 0]⟩, [1, 0], 1, 7, [.access (.write ⟨0, 0, [2, 0]⟩ 7)],
    by decide, by decide, by decide, by decide, by decide, rfl, rfl, by decide, ?_, by decide⟩
  intro d hd p v hp _ _
  simp only [List.mem_singleton] at hd
  subst hd
  rcases hp with hp | hp
  · cases hp; decide
  · cases hp

def ownMem : Mem := ⟨[⟨true, [⟨some 1, [([0], .active)]⟩]⟩], 1⟩

theorem reload_own_write_differs : ∃ (m₀ m₁ m₂ m₃ : Mem) (p : Ptr) (v w : Nat) (ds : List Deed),
    m₀.read p = some (v, m₁) ∧ deeds m₁ ds = some m₂ ∧ m₂.read p = some (w, m₃) ∧
    m₀.permAt p.block p.off p.tag = some .active ∧ w ≠ v :=
  ⟨ownMem, ownMem, ⟨[⟨true, [⟨some 7, [([0], .active)]⟩]⟩], 1⟩, ⟨[⟨true, [⟨some 7, [([0], .active)]⟩]⟩], 1⟩,
    ⟨0, 0, [0]⟩, 1, 7, [.access (.write ⟨0, 0, [0]⟩ 7)], by decide, by decide, by decide, by decide, by decide⟩

end Invariants
