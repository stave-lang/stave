import Invariants.Reload

open Model

namespace Invariants

def Old (m : Mem) (t : Tag) : Prop := ∀ k ∈ t, k < m.next

theorem borrowSlots_covers {p : Ptr} {q : Perm} {b o : Nat} : ∀ {n : Nat} {m m' : Mem} {s : Slot},
    m.borrowSlots p q n = some m' → m.slotAt b o = some s → p.block = b → p.off ≤ o → o < p.off + n →
    m'.slotAt b o = some ⟨s.val, (m.next :: p.tag, q) :: s.perms⟩
  | 0, m, m', s, h, hs, hb, h1, h2 => by omega
  | n + 1, m, m', s, h, hs, hb, h1, h2 => by
    simp only [Mem.borrowSlots] at h
    split at h
    · cases h
    · rename_i s₁ hs₁
      split at h
      · rcases slotAt_touch (s' := { s₁ with perms := (m.next :: p.tag, q) :: s₁.perms }) hs hs₁ with
          ⟨⟨_, ho⟩, he, hn⟩ | hn
        · subst he
          rcases borrowSlots_lends h hn with h3 | ⟨_, _, h4, _⟩
          · exact h3
          · omega
        · rcases Decidable.em (p.off + n = o) with g | g
          · subst g; subst hb
            rw [Mem.slotAt_putSlot_same hs₁] at hn
            rw [hs] at hs₁
            cases hs₁
            have := congrArg (fun s => (Option.map Slot.perms s).map List.length) hn
            simp at this
          · have h' := borrowSlots_covers h hn hb h1 (by omega)
            exact h'
      · cases h

theorem borrow_ptr {m m' : Mem} {p p' : Ptr} {n : Nat} {q : Perm} (h : m.borrow p n q = some (p', m')) :
    p' = { p with tag := m.next :: p.tag } := by
  obtain ⟨m₁, _, h1, _⟩ := borrow_inv h; exact h1

theorem borrow_covers {m m' : Mem} {p p' : Ptr} {n b o : Nat} {q : Perm} {s : Slot}
    (h : m.borrow p n q = some (p', m')) (hs : m.slotAt b o = some s) (hb : p.block = b) (h1 : p.off ≤ o)
    (h2 : o < p.off + n) : m'.slotAt b o = some ⟨s.val, (m.next :: p.tag, q) :: s.perms⟩ := by
  obtain ⟨m₁, h3, _, rfl⟩ := borrow_inv h
  exact borrowSlots_covers (m' := m₁) h3 hs hb h1 h2

theorem free_next {m m' : Mem} {p : Ptr} (h : m.free p = some m') : m'.next = m.next := by
  unfold Mem.free at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

theorem event_next {m m' : Mem} {e : Event} (h : event m e = some m') : m.next ≤ m'.next := by
  cases e with
  | take p =>
    obtain ⟨⟨v, m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s, ps, _, _, _, rfl⟩ := take_inv hr
    exact Nat.le_refl _
  | deed d =>
    cases d with
    | access a =>
      cases a with
      | read p =>
        obtain ⟨⟨v, m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨s, ps, _, _, _, rfl⟩ := read_inv hr
        exact Nat.le_refl _
      | write p v => obtain ⟨s, ps, _, _, rfl⟩ := write_inv h; exact Nat.le_refl _
    | borrow p n q =>
      obtain ⟨⟨p', m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [borrow_next hr]; exact Nat.le_succ _
    | alloc n => cases h; exact Nat.le_succ _
    | free p => exact Nat.le_of_eq (free_next h).symm
    | outside p v => obtain ⟨s, ps, _, _, rfl⟩ := poke_inv h; exact Nat.le_refl _

theorem old_event {m m' : Mem} {e : Event} {t : Tag} (h : event m e = some m') (ht : Old m t) : Old m' t :=
  fun k hk => Nat.lt_of_lt_of_le (ht k hk) (event_next h)

theorem harmless_child {m : Mem} {b o : Nat} {t τ : Tag} (ht : Old m t) (h : Harmless m b o t τ) :
    Harmless m b o t (m.next :: τ) := by
  rcases h with h | ⟨u, hu, hs⟩
  · refine .inl (fun g => ?_)
    rcases List.suffix_cons_iff.mp g with e | g
    · exact absurd (ht m.next (e ▸ List.mem_cons_self)) (Nat.lt_irrefl _)
    · exact h g
  · exact .inr ⟨u, hu.trans (List.suffix_cons _ _), hs⟩

theorem harmless_root {m : Mem} {b o : Nat} {t : Tag} (ht : Old m t) (hn : t ≠ []) :
    Harmless m b o t [m.next] := by
  refine .inl (fun g => ?_)
  rcases List.suffix_cons_iff.mp g with e | g
  · exact absurd (ht m.next (e ▸ List.mem_cons_self)) (Nat.lt_irrefl _)
  · exact hn (List.suffix_nil.mp g)

def Lost (m : Mem) (b o : Nat) (t : Tag) : Prop :=
  b < m.blocks.length ∧ ∀ s, m.slotAt b o = some s → (t, .dead) ∈ s.perms

theorem lost_event {m m' : Mem} {e : Event} {b o : Nat} {t : Tag} (h : event m e = some m')
    (hk : Lost m b o t) : Lost m' b o t := by
  refine ⟨Nat.lt_of_lt_of_le hk.1 (event_length h), fun s' hs' => ?_⟩
  cases hs : m.slotAt b o with
  | none => rw [event_none h hk.1 hs] at hs'; cases hs'
  | some s =>
    have h1 := hk.2 s hs
    have hj : ∀ {p : Ptr} {κ : Kind}, judge p.tag κ s.perms = some s'.perms → (t, .dead) ∈ s'.perms := by
      intro p κ hj
      obtain ⟨k', h2, h3 | h3⟩ := judge_member hj h1
      · rw [Perm.dead_child] at h3; cases h3.2
      · rw [h3.2, Perm.dead_foreign] at h2; exact h2
    cases event_turns h hs hs' with
    | written p w hb ho hv hj' => exact hj hj'
    | seen p hj' hv => exact hj hj'
    | lent τ q hp hv _ _ => rw [hp]; exact List.mem_cons_of_mem _ h1
    | same e => subst e; exact h1

def Uses (K : Tag → Prop) : Event → Prop
  | .deed (.access a) => K a.ptr.tag
  | .deed (.borrow p _ _) => K p.tag
  | .deed (.alloc _) => True
  | .deed (.free p) => K p.tag
  | .deed (.outside p _) => K p.tag
  | .take p => K p.tag

def Learns (K : Tag → Prop) (m : Mem) (e : Event) (τ : Tag) : Prop :=
  K τ ∨ match e with
    | .deed (.borrow p _ _) => τ = m.next :: p.tag
    | .deed (.alloc _) => τ = [m.next]
    | _ => False

def FreshAt (m : Mem) (b o : Nat) : Prop := ∀ s, m.slotAt b o = some s → ∀ e ∈ s.perms, Old m e.1

def Absent (m : Mem) (b o : Nat) (τ : Tag) : Prop :=
  Old m τ ∧ b < m.blocks.length ∧ ∀ s, m.slotAt b o = some s → ∀ k, (τ, k) ∉ s.perms

theorem freshAt_event {m m' : Mem} {e : Event} {b o : Nat} (h : event m e = some m') (hb : b < m.blocks.length)
    (hf : FreshAt m b o) : FreshAt m' b o := by
  intro s' hs' e' he'
  cases hs : m.slotAt b o with
  | none => rw [event_none h hb hs] at hs'; cases hs'
  | some s =>
    have hj : ∀ {p : Ptr} {κ : Kind}, judge p.tag κ s.perms = some s'.perms → Old m' e'.1 := by
      intro p κ hj
      obtain ⟨e₀, h1, h2, _⟩ := judge_mem hj e' he'
      exact h2 ▸ old_event h (hf s hs e₀ h1)
    cases event_turns h hs hs' with
    | written p w hb ho hv hj' => exact hj hj'
    | seen p hj' hv => exact hj hj'
    | lent τ q hp hv hk hn =>
      rw [hp] at he'
      rcases List.mem_cons.mp he' with rfl | he'
      · obtain ⟨k, hk⟩ := hk
        intro k' hk'
        rw [hn]
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hf s hs _ hk k' hk')
      · exact old_event h (hf s hs e' he')
    | same e => subst e; exact old_event h (hf _ hs e' he')

theorem absent_event {m m' : Mem} {e : Event} {b o : Nat} {τ : Tag} (h : event m e = some m')
    (ha : Absent m b o τ) : Absent m' b o τ := by
  refine ⟨old_event h ha.1, Nat.lt_of_lt_of_le ha.2.1 (event_length h), fun s' hs' k hk => ?_⟩
  cases hs : m.slotAt b o with
  | none => rw [event_none h ha.2.1 hs] at hs'; cases hs'
  | some s =>
    have hj : ∀ {p : Ptr} {κ : Kind}, judge p.tag κ s.perms = some s'.perms → False := by
      intro p κ hj
      obtain ⟨⟨u, k₀⟩, h1, h2, _⟩ := judge_mem hj _ hk
      simp only at h2
      subst h2
      exact ha.2.2 s hs k₀ h1
    cases event_turns h hs hs' with
    | written p w hb ho hv hj' => exact hj hj'
    | seen p hj' hv => exact hj hj'
    | lent τ' q hp hv _ _ =>
      rw [hp] at hk
      rcases List.mem_cons.mp hk with g | hk
      · have h1 : τ = m.next :: τ' := congrArg Prod.fst g
        exact absurd (ha.1 m.next (h1 ▸ List.mem_cons_self)) (Nat.lt_irrefl _)
      · exact ha.2.2 s hs k hk
    | same e => subst e; exact ha.2.2 _ hs k hk

theorem absent_new {m m' : Mem} {p p' : Ptr} {n b o : Nat} {q : Perm} (h : m.borrow p n q = some (p', m'))
    (hf : FreshAt m b o) (hb : b < m.blocks.length) (hp : Old m p.tag)
    (hn : p.block = b → p.off ≤ o → o < p.off + n → m.slotAt b o = none) : Absent m' b o p'.tag := by
  rw [borrow_ptr h]
  have he : event m (.deed (.borrow p n q)) = some m' := by simp [event, deed, h]
  refine ⟨fun k hk => ?_, by rw [borrow_length h]; exact hb, fun s' hs' k hk => ?_⟩
  · rw [borrow_next h]
    rcases List.mem_cons.mp hk with rfl | hk
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hp k hk)
  · cases hs : m.slotAt b o with
    | none => rw [event_none he hb hs] at hs'; cases hs'
    | some s =>
      rcases borrow_change h hs with h1 | ⟨h1, h2, h3, _⟩
      · rw [hs'] at h1
        cases h1
        exact absurd (hf _ hs _ hk m.next List.mem_cons_self) (Nat.lt_irrefl _)
      · rw [hn h1 h2 h3] at hs; cases hs

def Knows (m : Mem) (b o : Nat) (u : Tag) : Prop := ∀ s, m.slotAt b o = some s → ∃ k, (u, k) ∈ s.perms

def Quiet (F : Tag → Prop) (m : Mem) (b o : Nat) (t τ : Tag) : Prop :=
  Harmless m b o t τ ∨ (Absent m b o τ ∧ ∃ u, F u ∧ Above u τ ∧ Absent m b o u)

theorem Quiet.wider {F G : Tag → Prop} {m : Mem} {b o : Nat} {t τ : Tag} (h : Quiet F m b o t τ)
    (hF : ∀ u, F u → G u) : Quiet G m b o t τ :=
  h.imp (fun g => g) (fun ⟨g, u, hu, ha⟩ => ⟨g, u, hF u hu, ha⟩)

theorem quiet_event {F : Tag → Prop} {m m' : Mem} {e : Event} {b o : Nat} {t τ : Tag} (h : event m e = some m')
    (hq : Quiet F m b o t τ) : Quiet F m' b o t τ :=
  hq.imp (harmless_event h) (fun ⟨g, u, hu, ha, g'⟩ => ⟨absent_event h g, u, hu, ha, absent_event h g'⟩)

theorem absent_child {m m' : Mem} {p p' : Ptr} {n b o : Nat} {q : Perm} (h : m.borrow p n q = some (p', m'))
    (hf : FreshAt m b o) (ha : Absent m b o p.tag) : Absent m' b o p'.tag := by
  refine absent_new h hf ha.2.1 ha.1 (fun hb h1 h2 => ?_)
  cases hs : m.slotAt b o with
  | none => rfl
  | some s =>
    subst hb
    obtain ⟨k, hk⟩ := borrow_knows h hs h1 h2
    exact absurd hk (ha.2.2 s hs k)

theorem borrow_event {m m' : Mem} {q r : Ptr} {n : Nat} {k : Perm} (h : m.borrow q n k = some (r, m')) :
    event m (.deed (.borrow q n k)) = some m' := by simp [event, deed, h]

theorem quiet_child {F : Tag → Prop} {m m' : Mem} {p p' : Ptr} {n b o : Nat} {q : Perm} {t : Tag}
    (h : m.borrow p n q = some (p', m')) (ht : Old m t) (hf : FreshAt m b o) (hq : Quiet F m b o t p.tag) :
    Quiet F m' b o t p'.tag := by
  have he := borrow_event h
  rcases hq with hq | ⟨ha, u, hu, hab, hau⟩
  · rw [borrow_ptr h]; exact .inl (harmless_event he (harmless_child ht hq))
  · exact .inr ⟨absent_child h hf ha, u, hu, by rw [borrow_ptr h]; exact hab.trans (List.suffix_cons _ _),
      absent_event he hau⟩

def Fenced (F : Tag → Prop) (m : Mem) (e : Event) : Prop :=
  ∀ p v, e = .deed (.outside p v) → ∀ u, F u → Above u p.tag → Knows m p.block p.off u

theorem Fenced.fewer {F G : Tag → Prop} {m : Mem} {e : Event} (h : Fenced F m e) (hG : ∀ u, G u → F u) :
    Fenced G m e := fun p v he u hu => h p v he u (hG u hu)

theorem quiet_write {F : Tag → Prop} {m m' : Mem} {e : Event} {b o : Nat} {t : Tag} {p : Ptr}
    (h : event m e = some m') (hw : Writes p e) (hf : Fenced F m e) (hb : p.block = b) (ho : p.off = o)
    (hq : Quiet F m b o t p.tag) : Harmless m b o t p.tag := by
  rcases hq with hq | ⟨ha, u, hu, hab, hau⟩
  · exact hq
  · subst hb; subst ho
    obtain ⟨v, rfl | rfl⟩ := hw
    · obtain ⟨s, k, hs, hk⟩ := write_knows h
      exact absurd hk (ha.2.2 s hs k)
    · obtain ⟨s, ps, hs, _, _⟩ := poke_inv h
      obtain ⟨k, hk⟩ := hf p v rfl u hu hab s hs
      exact absurd hk (hau.2.2 s hs k)

def Later (m m' : Mem) : Prop := ∃ es, events m es = some m'

theorem Later.refl (m : Mem) : Later m m := ⟨[], rfl⟩

theorem Later.step {m m₁ m' : Mem} {e : Event} (h : event m e = some m₁) (h' : Later m₁ m') : Later m m' := by
  obtain ⟨es, hs⟩ := h'
  exact ⟨e :: es, by simp [events, h, hs]⟩

theorem Later.one {m m' : Mem} {e : Event} (h : event m e = some m') : Later m m' := .step h (.refl _)

theorem Later.carries {Q : Mem → Prop} (hQ : ∀ {m m' : Mem} {e : Event}, event m e = some m' → Q m → Q m')
    {m m' : Mem} (h : Later m m') : Q m → Q m' := by
  obtain ⟨es, hs⟩ := h
  induction es generalizing m with
  | nil => cases hs; exact fun h => h
  | cons e es ih =>
    obtain ⟨m₁, h1, h2⟩ := Option.bind_eq_some_iff.mp hs
    exact fun hm => ih h2 (hQ h1 hm)

theorem Later.trans {m₁ m₂ m₃ : Mem} (h : Later m₁ m₂) (h' : Later m₂ m₃) : Later m₁ m₃ := by
  obtain ⟨es, hs⟩ := h
  induction es generalizing m₁ with
  | nil => cases hs; exact h'
  | cons e es ih =>
    obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.mp hs
    exact .step h1 (ih h2)

theorem Later.next {m m' : Mem} (h : Later m m') : m.next ≤ m'.next :=
  h.carries (Q := fun m₁ => m.next ≤ m₁.next) (fun he hm => Nat.le_trans hm (event_next he)) (Nat.le_refl _)

theorem Later.marked {m m' : Mem} {b o : Nat} {t : Tag} (h : Later m m') : Marked m b o t → Marked m' b o t :=
  h.carries marked_event

theorem Later.old {m m' : Mem} {t : Tag} (h : Later m m') : Old m t → Old m' t := h.carries old_event

theorem Later.freshAt {m m' : Mem} {b o : Nat} (h : Later m m') (hb : b < m.blocks.length) (hf : FreshAt m b o) :
    FreshAt m' b o :=
  (h.carries (Q := fun m => b < m.blocks.length ∧ FreshAt m b o)
    (fun he hm => ⟨Nat.lt_of_lt_of_le hm.1 (event_length he), freshAt_event he hm.1 hm.2⟩) ⟨hb, hf⟩).2

theorem Later.quiet {F : Tag → Prop} {m m' : Mem} {b o : Nat} {t τ : Tag} (h : Later m m') :
    Quiet F m b o t τ → Quiet F m' b o t τ := h.carries quiet_event

theorem Later.absent {m m' : Mem} {b o : Nat} {τ : Tag} (h : Later m m') : Absent m b o τ → Absent m' b o τ :=
  h.carries absent_event

theorem Later.lost {m m' : Mem} {b o : Nat} {t : Tag} (h : Later m m') : Lost m b o t → Lost m' b o t :=
  h.carries lost_event

theorem Later.sealed {m m' : Mem} {b o : Nat} {t : Tag} (h : Later m m') : Sealed m b o t → Sealed m' b o t :=
  h.carries sealed_event

def Minted (m m' : Mem) (κ τ : Tag) : Prop := ∃ ns, τ = ns ++ κ ∧ ∀ n ∈ ns, m.next ≤ n ∧ n < m'.next

def Born (m m' : Mem) (K : Tag → Prop) (τ : Tag) : Prop := ∃ κ, (K κ ∨ κ = []) ∧ Minted m m' κ τ

theorem Minted.refl {m m' : Mem} (τ : Tag) : Minted m m' τ τ := ⟨[], rfl, fun _ h => by cases h⟩

theorem Minted.trans {m₀ m₁ m₂ : Mem} {κ τ σ : Tag} (h : Minted m₀ m₁ κ τ) (h' : Minted m₁ m₂ τ σ)
    (h₀₁ : m₀.next ≤ m₁.next) (h₁₂ : m₁.next ≤ m₂.next) : Minted m₀ m₂ κ σ := by
  obtain ⟨ns, rfl, h1⟩ := h
  obtain ⟨ks, rfl, h2⟩ := h'
  refine ⟨ks ++ ns, (List.append_assoc ..).symm, fun n hn => ?_⟩
  rcases List.mem_append.mp hn with hn | hn
  · exact ⟨Nat.le_trans h₀₁ (h2 n hn).1, (h2 n hn).2⟩
  · exact ⟨(h1 n hn).1, Nat.lt_of_lt_of_le (h1 n hn).2 h₁₂⟩

theorem Minted.child {m m' : Mem} (h : m.next < m'.next) (τ : Tag) : Minted m m' τ (m.next :: τ) :=
  ⟨[m.next], rfl, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact ⟨Nat.le_refl _, h⟩⟩

theorem Born.known {m m' : Mem} {K : Tag → Prop} {τ : Tag} (h : K τ) : Born m m' K τ := ⟨τ, .inl h, .refl τ⟩

theorem Born.root {m m' : Mem} {K : Tag → Prop} (h : m.next < m'.next) : Born m m' K [m.next] :=
  ⟨[], .inr rfl, .child h []⟩

theorem Born.after {m₀ m₁ m₂ : Mem} {K : Tag → Prop} {κ τ : Tag} (h : Born m₀ m₁ K κ) (h' : Minted m₁ m₂ κ τ)
    (h₀₁ : m₀.next ≤ m₁.next) (h₁₂ : m₁.next ≤ m₂.next) : Born m₀ m₂ K τ := by
  obtain ⟨σ, h1, h2⟩ := h
  exact ⟨σ, h1, h2.trans h' h₀₁ h₁₂⟩

theorem Born.bind {m₀ m₁ m₂ : Mem} {K L : Tag → Prop} {τ : Tag} (h : Born m₁ m₂ K τ)
    (hK : ∀ κ, K κ → Born m₀ m₁ L κ) (h₀₁ : m₀.next ≤ m₁.next) (h₁₂ : m₁.next ≤ m₂.next) : Born m₀ m₂ L τ := by
  obtain ⟨κ, h1 | rfl, h2⟩ := h
  · exact (hK κ h1).after h2 h₀₁ h₁₂
  · exact ⟨[], .inr rfl, (Minted.refl []).trans h2 h₀₁ h₁₂⟩

theorem not_above_minted {N : Nat} {t κ : Tag} (ht : ∀ k ∈ t, k < N) (h : ¬ Above t κ) :
    ∀ {ns : Tag}, (∀ n ∈ ns, N ≤ n) → ¬ Above t (ns ++ κ)
  | [], _ => h
  | n :: ns, hn => fun g => by
    rcases List.suffix_cons_iff.mp g with e | g
    · subst e
      exact absurd (ht n List.mem_cons_self) (Nat.not_lt.mpr (hn n List.mem_cons_self))
    · exact not_above_minted ht h (fun k hk => hn k (List.mem_cons_of_mem _ hk)) g

def Barren (N : Nat) (κ : Tag) (m : Mem) (b o : Nat) : Prop :=
  ∀ s, m.slotAt b o = some s → ∀ e ∈ s.perms, ∀ ns, (∀ n ∈ ns, N ≤ n) → e.1 ≠ ns ++ κ

theorem barren_event {N : Nat} {κ : Tag} {m m' : Mem} {e : Event} {b o : Nat} (h : event m e = some m')
    (hb : b < m.blocks.length) (hN : N ≤ m.next) (hκ : ∀ k ∈ κ, k < N) (hm : Barren N κ m b o) :
    Barren N κ m' b o := by
  intro s' hs' e' he' ns hns heq
  cases hs : m.slotAt b o with
  | none => rw [event_none h hb hs] at hs'; cases hs'
  | some s =>
    have hj : ∀ {p : Ptr} {κ' : Kind}, judge p.tag κ' s.perms = some s'.perms → False := by
      intro p κ' hj
      obtain ⟨e₀, h1, h2, _⟩ := judge_mem hj e' he'
      exact hm s hs e₀ h1 ns hns (h2.trans heq)
    cases event_turns h hs hs' with
    | written p w hb ho hv hj' => exact hj hj'
    | seen p hj' hv => exact hj hj'
    | lent τ q hp hv hk _ =>
      rw [hp] at he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases ns with
        | nil =>
          have : m.next ∈ κ := by simp only [List.nil_append] at heq; rw [← heq]; exact List.mem_cons_self
          exact absurd (hκ _ this) (Nat.not_lt.mpr hN)
        | cons n ns =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨k, hk⟩ := hk
          exact hm s hs _ hk ns (fun n hn => hns n (List.mem_cons_of_mem _ hn)) heq.2
      · exact hm s hs e' he' ns hns heq
    | same e => subst e; exact hm _ hs e' he' ns hns heq

theorem barren_absent {m : Mem} {b o : Nat} {κ : Tag} (ha : Absent m b o κ) (hf : FreshAt m b o) :
    Barren m.next κ m b o := by
  intro s hs e he ns hns heq
  cases ns with
  | nil => exact ha.2.2 s hs e.2 (by simp only [List.nil_append] at heq; rw [← heq]; exact he)
  | cons n ns =>
    have := hf s hs e he n (by rw [heq]; exact List.mem_cons_self)
    exact absurd this (Nat.not_lt.mpr (hns n List.mem_cons_self))

theorem absent_minted {m m' : Mem} {b o : Nat} {κ τ : Tag} (h : Later m m') (hf : FreshAt m b o)
    (ha : Absent m b o κ) (hm : Minted m m' κ τ) : Absent m' b o τ := by
  obtain ⟨ns, rfl, hns⟩ := hm
  have h1 := h.carries (Q := fun m₁ => b < m₁.blocks.length ∧ m.next ≤ m₁.next ∧ Barren m.next κ m₁ b o)
    (fun he hm => ⟨Nat.lt_of_lt_of_le hm.1 (event_length he), Nat.le_trans hm.2.1 (event_next he),
      barren_event he hm.1 hm.2.1 ha.1 hm.2.2⟩) ⟨ha.2.1, Nat.le_refl _, barren_absent ha hf⟩
  refine ⟨fun k hk => ?_, h1.1, fun s hs k hk => h1.2.2 s hs _ hk ns (fun n hn => (hns n hn).1) rfl⟩
  rcases List.mem_append.mp hk with hk | hk
  · exact (hns k hk).2
  · exact Nat.lt_of_lt_of_le (ha.1 k hk) h1.2.1

theorem quiet_minted {F : Tag → Prop} {m m' : Mem} {b o : Nat} {t κ τ : Tag} (h : Later m m') (ht : Old m t)
    (hf : FreshAt m b o) (hq : Quiet F m b o t κ) (hm : Minted m m' κ τ) : Quiet F m' b o t τ := by
  have hsub : Above κ τ := by obtain ⟨ns, rfl, _⟩ := hm; exact List.suffix_append _ _
  rcases hq with (hq | ⟨u, hu, hs⟩) | ⟨ha, u, hu, hab, hau⟩
  · obtain ⟨ns, rfl, hns⟩ := hm
    exact .inl (.inl (not_above_minted ht hq (fun n hn => (hns n hn).1)))
  · exact .inl (.inr ⟨u, hu.trans hsub, h.sealed hs⟩)
  · exact .inr ⟨absent_minted h hf ha hm, u, hu, hab.trans hsub, h.absent hau⟩

theorem quiet_born {F K : Tag → Prop} {m m' : Mem} {b o : Nat} {t τ : Tag} (h : Later m m') (ht : Old m t)
    (hn : t ≠ []) (hf : FreshAt m b o) (hK : ∀ κ, K κ → Quiet F m b o t κ) (hm : Born m m' K τ) :
    Quiet F m' b o t τ := by
  obtain ⟨κ, hk | rfl, hm⟩ := hm
  · exact quiet_minted h ht hf (hK κ hk) hm
  · exact quiet_minted h ht hf (.inl (.inl (fun g => hn (List.suffix_nil.mp g)))) hm

inductive Roams (E : Mem → Event → Prop) : (Tag → Prop) → Mem → (Tag → Prop) → Mem → Prop
  | stop {K : Tag → Prop} {m : Mem} : Roams E K m K m
  | move {K K' : Tag → Prop} {m m₁ m' : Mem} {e : Event} : Uses K e → E m e → event m e = some m₁ →
      Roams E (Learns K m e) m₁ K' m' → Roams E K m K' m'

theorem writer_used {K : Tag → Prop} {p : Ptr} {e : Event} (h : Uses K e) (hw : Writes p e) : K p.tag := by
  obtain ⟨v, rfl | rfl⟩ := hw <;> exact h

theorem Roams.later {E : Mem → Event → Prop} {K K' : Tag → Prop} {m m' : Mem} (h : Roams E K m K' m') :
    Later m m' := by
  induction h with
  | stop => exact .refl _
  | move _ _ he _ ih => exact .step he ih

theorem learns_born {K O : Tag → Prop} {m₀ m m₁ : Mem} {e : Event} (h₀ : m₀.next ≤ m.next) (hu : Uses K e)
    (he : event m e = some m₁) (hK : ∀ τ, K τ → Born m₀ m O τ) : ∀ τ, Learns K m e τ → Born m₀ m₁ O τ := by
  intro τ hτ
  rcases hτ with hτ | hτ
  · exact (hK τ hτ).after (.refl τ) h₀ (event_next he)
  · cases e with
    | take p => cases hτ
    | deed d =>
      cases d with
      | access a => cases hτ
      | borrow p n q =>
        simp only at hτ
        subst hτ
        obtain ⟨⟨p', m₂⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp he
        have hn := borrow_next hb
        exact (hK _ hu).after (.child (by simp only; omega) _) h₀ (by simp only; omega)
      | alloc n =>
        simp only at hτ
        subst hτ
        cases he
        exact ⟨[], .inr rfl, [m.next], rfl, fun n hn => by
          simp only [List.mem_singleton] at hn; subst hn; exact ⟨h₀, Nat.lt_succ_self _⟩⟩
      | free p => cases hτ
      | outside p v => cases hτ

theorem Roams.born {E : Mem → Event → Prop} {K K' : Tag → Prop} {m m' : Mem} (h : Roams E K m K' m') :
    ∀ {m₀ : Mem} {O : Tag → Prop}, m₀.next ≤ m.next → (∀ τ, K τ → Born m₀ m O τ) → ∀ τ, K' τ → Born m₀ m' O τ := by
  induction h with
  | stop => exact fun _ h => h
  | move hu _ he _ ih => exact fun h₀ hK => ih (Nat.le_trans h₀ (event_next he)) (learns_born h₀ hu he hK)

theorem Roams.carries {E : Mem → Event → Prop} {K K' : Tag → Prop} {m m' : Mem} (h : Roams E K m K' m') :
    ∀ {m₀ : Mem} {O : Tag → Prop} {Q : Mem → Prop}, Later m₀ m → (∀ τ, K τ → Born m₀ m O τ) →
    (∀ {m₁ m₂ : Mem} {e : Event}, Later m₀ m₁ → event m₁ e = some m₂ → E m₁ e →
      (∀ p, Writes p e → Born m₀ m₁ O p.tag) → Q m₁ → Q m₂) → Q m → Q m' := by
  induction h with
  | stop => exact fun _ _ _ h => h
  | move hu hE he _ ih =>
    intro m₀ O Q h₀ hK hQ hm
    exact ih (h₀.trans (.one he)) (learns_born h₀.next hu he hK) hQ
      (hQ h₀ he hE (fun p hw => hK _ (writer_used hu hw)) hm)

theorem Learns.mono {K L : Tag → Prop} {m : Mem} {e : Event} (h : ∀ τ, K τ → L τ) :
    ∀ τ, Learns K m e τ → Learns L m e τ := fun τ g => g.imp (h τ) (fun g => g)

theorem Uses.mono {K L : Tag → Prop} {e : Event} (h : ∀ τ, K τ → L τ) (g : Uses K e) : Uses L e := by
  cases e with
  | take p => exact h _ g
  | deed d => cases d <;> first | exact h _ g | trivial

theorem Roams.recast {E : Mem → Event → Prop} {K K' : Tag → Prop} {m m' : Mem} (h : Roams E K m K' m') :
    ∀ {E' : Mem → Event → Prop} {m₀ : Mem} {O L : Tag → Prop}, Later m₀ m → (∀ τ, K τ → Born m₀ m O τ) →
    (∀ τ, K τ → L τ) →
    (∀ {m₁ : Mem} {e : Event}, Later m₀ m₁ → (∀ p, Writes p e → Born m₀ m₁ O p.tag) → E m₁ e → E' m₁ e) →
    ∃ L', Roams E' L m L' m' ∧ (∀ τ, K' τ → L' τ) ∧ ∀ τ, L τ → L' τ := by
  induction h with
  | stop => exact fun _ _ hL _ => ⟨_, .stop, hL, fun _ h => h⟩
  | move hu hE he _ ih =>
    intro E' m₀ O L h₀ hK hL hE'
    obtain ⟨L', h1, h2, h3⟩ := ih (h₀.trans (.one he)) (learns_born h₀.next hu he hK) (Learns.mono hL) hE'
    exact ⟨L', .move (hu.mono hL) (hE' h₀ (fun p hw => hK _ (writer_used hu hw)) hE) he h1, h2,
      fun τ hτ => h3 τ (.inl hτ)⟩

theorem Roams.trans {E : Mem → Event → Prop} {K₁ K₂ K₃ : Tag → Prop} {m₁ m₂ m₃ : Mem}
    (h : Roams E K₁ m₁ K₂ m₂) (h' : Roams E K₂ m₂ K₃ m₃) : Roams E K₁ m₁ K₃ m₃ := by
  induction h with
  | stop => exact h'
  | move hu hE he _ ih => exact .move hu hE he (ih h')

def rootOf : Tag → Tag
  | [] => []
  | [n] => [n]
  | _ :: k :: τ => rootOf (k :: τ)

def Rooted (K : Tag → Prop) (τ : Tag) : Prop := ∃ κ, K κ ∧ (τ = κ ∨ τ = rootOf κ)

theorem rootOf_above : ∀ τ : Tag, Above (rootOf τ) τ
  | [] => Above.refl _
  | [_] => Above.refl _
  | _ :: k :: τ => (rootOf_above (k :: τ)).trans (List.suffix_cons _ _)

theorem rootOf_length : ∀ τ : Tag, (rootOf τ).length ≤ 1
  | [] => Nat.zero_le _
  | [_] => Nat.le_refl _
  | _ :: k :: τ => rootOf_length (k :: τ)

theorem rootOf_append {κ : Tag} (h : κ ≠ []) : ∀ ns : Tag, rootOf (ns ++ κ) = rootOf κ
  | [] => rfl
  | n :: ns => by
    have ih := rootOf_append h ns
    cases hk : ns ++ κ with
    | nil => exact absurd (List.append_eq_nil_iff.mp hk).2 h
    | cons k τ => rw [List.cons_append, hk]; rw [hk] at ih; exact ih

theorem rootOf_twice (τ : Tag) : rootOf (rootOf τ) = rootOf τ := by
  have h := rootOf_length τ
  match hr : rootOf τ, h with
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, h => simp at h

theorem Rooted.self {K : Tag → Prop} {τ : Tag} (h : K τ) : Rooted K τ := ⟨τ, h, .inl rfl⟩

theorem Rooted.root {K : Tag → Prop} {τ : Tag} (h : Rooted K τ) : Rooted K (rootOf τ) := by
  obtain ⟨κ, h1, rfl | rfl⟩ := h
  · exact ⟨_, h1, .inr rfl⟩
  · exact ⟨κ, h1, .inr (rootOf_twice κ)⟩

theorem Rooted.mono {K L : Tag → Prop} {τ : Tag} (h : Rooted K τ) (hL : ∀ κ, K κ → L κ) : Rooted L τ := by
  obtain ⟨κ, h1, h2⟩ := h
  exact ⟨κ, hL κ h1, h2⟩

theorem Born.root_of {m m' : Mem} {O : Tag → Prop} {τ : Tag} (h : Born m m' (Rooted O) τ) :
    Born m m' (Rooted O) (rootOf τ) := by
  obtain ⟨κ, h1, ns, rfl, hns⟩ := h
  rcases Decidable.em (κ = []) with rfl | hκ
  · refine ⟨[], .inr rfl, rootOf ns, by simp, fun n hn => hns n ((rootOf_above ns).subset hn)⟩
  · rw [rootOf_append hκ]
    exact .known (h1.resolve_right hκ).root

theorem Born.rooted {m₀ m₁ m₂ : Mem} {K O : Tag → Prop} {τ : Tag} (h : Born m₁ m₂ (Rooted K) τ)
    (hK : ∀ κ, K κ → Born m₀ m₁ (Rooted O) κ) (h₀₁ : m₀.next ≤ m₁.next) (h₁₂ : m₁.next ≤ m₂.next) :
    Born m₀ m₂ (Rooted O) τ := by
  refine h.bind (fun κ hκ => ?_) h₀₁ h₁₂
  obtain ⟨σ, h1, rfl | rfl⟩ := hκ
  · exact hK _ h1
  · exact (hK _ h1).root_of

def Closed (K : Tag → Prop) : Prop := ∀ τ, K τ → K (rootOf τ)

theorem Closed.rooted {K L : Tag → Prop} (h : Closed L) (hL : ∀ τ, K τ → L τ) : ∀ τ, Rooted K τ → L τ := by
  rintro τ ⟨κ, h1, rfl | rfl⟩
  · exact hL _ h1
  · exact h _ (hL _ h1)

theorem Learns.closed {K : Tag → Prop} {m : Mem} {e : Event} (h : Closed K) (hu : Uses K e) : Closed (Learns K m e) := by
  intro τ hτ
  rcases hτ with hτ | hτ
  · exact .inl (h τ hτ)
  · cases e with
    | take p => cases hτ
    | deed d =>
      cases d with
      | access a => cases hτ
      | borrow p n q =>
        simp only at hτ
        subst hτ
        cases hp : p.tag with
        | nil => exact .inr (by simp only; rw [hp]; rfl)
        | cons k τ =>
          refine .inl ?_
          have := h _ hu
          rw [hp] at this
          exact this
      | alloc n => simp only at hτ; subst hτ; exact .inr rfl
      | free p => cases hτ
      | outside p v => cases hτ

theorem Roams.closed {E : Mem → Event → Prop} {K K' : Tag → Prop} {m m' : Mem} (h : Roams E K m K' m') :
    Closed K → Closed K' := by
  induction h with
  | stop => exact fun h => h
  | move hu _ _ _ ih => exact fun h => ih (Learns.closed h hu)

theorem reload_across_outside {m₀ m₁ m₂ m₃ : Mem} {p q : Ptr} {t : Tag} {v w : Nat} {F K K' : Tag → Prop}
    (h₁ : m₀.read p = some (v, m₁)) (hd : Roams (Fenced F) K m₁ K' m₂) (h₂ : m₂.read q = some (w, m₃))
    (hq : Above t q.tag) (hb : q.block = p.block) (ho : q.off = p.off) (hn : t ≠ []) (hf : m₀.Fresh)
    (ht : ∃ k, m₀.permAt p.block p.off t = some k ∧ k ≠ .cell)
    (hold : Old m₀ t) (hk : ∀ τ, K τ → Quiet F m₁ p.block p.off t τ) : w = v := by
  obtain ⟨k, hk', hc⟩ := ht
  have hkeep := read_keeps h₁ hk' hc
  have hnext : m₁.next = m₀.next := by obtain ⟨s, ps, _, _, _, rfl⟩ := read_inv h₁; rfl
  have h := hd.carries (O := K) (Q := fun m => Keeps m p.block p.off t v) (.refl _) (fun τ hτ => .known hτ)
    (fun hl he hE hw g => keeps_event he (fun r hr hb ho => quiet_write he hr hE hb ho
      (quiet_born hl (fun k hk => hnext ▸ hold k hk) hn (hf.read h₁ _ _) hk (hw r hr))) g) hkeep
  rw [← hb, ← ho] at h
  exact keeps_read h h₂ hq

inductive Pours (F : Tag → Prop) : Mem → Ptr → List Nat → Mem → Prop
  | done {m : Mem} {p : Ptr} : Pours F m p [] m
  | next {m m₁ m' : Mem} {p : Ptr} {v : Nat} {vs : List Nat} {e : Event} :
      (e = .deed (.access (.write p v)) ∨ e = .deed (.outside p v)) → Fenced F m e → event m e = some m₁ →
      Pours F m₁ (p.add 1) vs m' → Pours F m p (v :: vs) m'

theorem Pours.later {F : Tag → Prop} {m m' : Mem} {p : Ptr} {vs : List Nat} (h : Pours F m p vs m') : Later m m' := by
  induction h with
  | done => exact .refl _
  | next _ _ he _ ih => exact .step he ih

theorem writes_by {p q : Ptr} {v : Nat} {e : Event}
    (h : e = .deed (.access (.write p v)) ∨ e = .deed (.outside p v)) (hw : Writes q e) : q = p := by
  obtain ⟨w, hw⟩ := hw
  rcases h with rfl | rfl <;> rcases hw with g | g <;> cases g <;> rfl

theorem Pours.misses {F : Tag → Prop} {m m' : Mem} {p : Ptr} {vs : List Nat} {b o : Nat} {t : Tag} {v : Nat}
    (h : Pours F m p vs m') : (∀ i, i < vs.length → p.block = b → p.off + i = o → Quiet F m b o t p.tag) →
    Keeps m b o t v → Keeps m' b o t v := by
  induction h with
  | done => exact fun _ h => h
  | next hw hf he _ ih =>
    intro hq hk
    refine ih (fun i hi hb ho => quiet_event he (hq (i + 1) (by simp only [List.length_cons]; omega) hb ?_))
      (keeps_event he (fun r hr hb ho => ?_) hk)
    · simp only [Ptr.add] at ho; omega
    · cases writes_by hw hr
      exact quiet_write he hr hf hb ho (hq 0 (Nat.succ_pos _) hb ho)

theorem written_keeps {m m' : Mem} {p : Ptr} {v b o : Nat} {t : Tag} {e : Event}
    (hw : e = .deed (.access (.write p v)) ∨ e = .deed (.outside p v)) (h : event m e = some m')
    (hm : Marked m b o t) (hb : p.block = b) (ho : p.off = o) : Keeps m' b o t v := by
  have hm' := marked_event h hm
  subst hb; subst ho
  have : ∃ ps, m.slotAt p.block p.off ≠ none ∧ m' = m.putSlot p.block p.off ⟨some v, ps⟩ := by
    rcases hw with rfl | rfl
    · obtain ⟨s, ps, hs, _, h'⟩ := write_inv h
      exact ⟨ps, by simp [hs], h'⟩
    · obtain ⟨s, ps, hs, _, h'⟩ := poke_inv h
      exact ⟨ps, by simp [hs], h'⟩
  obtain ⟨ps, hs, rfl⟩ := this
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hs
  refine ⟨hm'.1, fun s' hs' => ?_⟩
  obtain ⟨k, h1, h2⟩ := hm'.2 s' hs'
  rw [Mem.slotAt_putSlot_same hs] at hs'
  cases hs'
  exact ⟨k, h1, h2, .inr (.inl rfl)⟩

theorem Pours.hits {F : Tag → Prop} {m m' : Mem} {p : Ptr} {vs : List Nat} {b o : Nat} {t : Tag} {v : Nat}
    (h : Pours F m p vs m') : Marked m b o t → p.block = b → p.off ≤ o → vs[o - p.off]? = some v →
    Keeps m' b o t v := by
  induction h with
  | done => intro _ _ _ hv; cases hv
  | @next m m₁ m' p w vs e hw hf he hr ih =>
    intro hm hb ho hv
    rcases Nat.eq_or_lt_of_le ho with ho | ho
    · subst ho
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      exact hr.misses (fun i _ _ g => by simp only [Ptr.add] at g; omega) (written_keeps hw he hm hb rfl)
    · refine ih (marked_event he hm) hb ho ?_
      have : o - p.off = (o - (p.off + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ] at hv
      exact hv

theorem Pours.roams {F : Tag → Prop} {m m' : Mem} {p : Ptr} {vs : List Nat} (h : Pours F m p vs m') :
    ∀ {E : Mem → Event → Prop} {L : Tag → Prop} {m₀ : Mem}, L p.tag → Later m₀ m →
    (∀ {m₁ : Mem} {e : Event}, Later m₀ m₁ → Fenced F m₁ e →
      (∀ q, Writes q e → ∃ i, i < vs.length ∧ q = p.add i) → E m₁ e) →
    ∃ L', Roams E L m L' m' ∧ ∀ τ, L τ → L' τ := by
  induction h with
  | done => exact fun _ _ _ => ⟨_, .stop, fun _ h => h⟩
  | @next m m₁ m' p v vs e hw hf he _ ih =>
    intro E L m₀ hp h₀ hE
    obtain ⟨L', h1, h2⟩ := ih (E := E) (L := Learns L m e) (.inl hp) (h₀.trans (.one he)) (fun hl hf hq =>
      hE hl hf (fun q hq' => by
        obtain ⟨i, hi, rfl⟩ := hq q hq'
        refine ⟨i + 1, by simp only [List.length_cons]; omega, ?_⟩
        simp only [Ptr.add, Nat.add_assoc, Nat.add_comm 1 i]))
    refine ⟨L', .move ?_ (hE h₀ hf (fun q hq => ⟨0, Nat.succ_pos _, writes_by hw hq⟩)) he h1,
      fun τ hτ => h2 τ (.inl hτ)⟩
    rcases hw with rfl | rfl <;> exact hp

theorem read_spends_writer {m m' : Mem} {p : Ptr} {u τ t : Tag} {v : Nat} (hr : m.read p = some (v, m'))
    (hu : m.permAt p.block p.off u = some .active) (hp : ¬ Above u p.tag) (ha : Above u τ) :
    Harmless m' p.block p.off t τ := by
  refine .inr ⟨u, ha, ?_⟩
  obtain ⟨s, ps, hs, hv, hj, rfl⟩ := read_inv hr
  refine ⟨by rw [putSlot_length]; exact Mem.slotAt_lt hs, fun s' hs' => ?_⟩
  rw [Mem.slotAt_putSlot_same hs] at hs'
  cases hs'
  have hm : permOf s.perms u = some .active := by simpa [Mem.permAt, hs] using hu
  obtain ⟨k', h1, h2 | h2⟩ := judge_member hj (permOf_member hm)
  · exact absurd h2.1 hp
  · exact ⟨k', h1, .inl h2.2⟩

def lentMem : Mem := ⟨[⟨true, [⟨some 1, [([1, 0], .reserved), ([0], .active)]⟩]⟩], 2⟩

theorem kept_reserved_writes : ∃ (m₀ m₁ m₂ m₃ : Mem) (p kept : Ptr) (v w : Nat),
    m₀.permAt p.block p.off kept.tag = some .reserved ∧ ¬ Above kept.tag p.tag ∧
    m₀.read p = some (v, m₁) ∧ m₁.write kept w = some m₂ ∧ m₂.read p = some (w, m₃) ∧ w ≠ v :=
  ⟨lentMem, lentMem, ⟨[⟨true, [⟨some 7, [([1, 0], .active), ([0], .active)]⟩]⟩], 2⟩,
    ⟨[⟨true, [⟨some 7, [([1, 0], .frozen), ([0], .active)]⟩]⟩], 2⟩, ⟨0, 0, [0]⟩, ⟨0, 0, [1, 0]⟩, 1, 7,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

def lentActiveMem : Mem := ⟨[⟨true, [⟨some 1, [([1, 0], .active), ([0], .active)]⟩]⟩], 2⟩

theorem kept_active_is_refused : ∃ m₁, lentActiveMem.read ⟨0, 0, [0]⟩ = some (1, m₁) ∧
    ∀ v, m₁.write ⟨0, 0, [1, 0]⟩ v = none :=
  ⟨⟨[⟨true, [⟨some 1, [([1, 0], .frozen), ([0], .active)]⟩]⟩], 2⟩, by decide, fun _ => rfl⟩

def twoFields : Mem :=
  ⟨[⟨true, [⟨some 5, [([1, 0], .reserved), ([0], .active)]⟩, ⟨some 3, [([1, 0], .reserved), ([0], .active)]⟩]⟩], 2⟩

theorem field_borrow_reaches_sibling : ∃ (r : Ptr) (m₁ m₂ m₃ : Mem),
    twoFields.borrow ⟨0, 0, [1, 0]⟩ 1 .reserved = some (r, m₁) ∧ m₁.poke (r.add 1) 9 = some m₂ ∧
    m₂.read ⟨0, 1, [1, 0]⟩ = some (9, m₃) ∧ twoFields.valAt 0 1 = some 3 :=
  ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩

theorem field_borrow_inside_range_refused : ∃ (r : Ptr) (m₁ : Mem),
    twoFields.borrow ⟨0, 0, [1, 0]⟩ 1 .reserved = some (r, m₁) ∧ ∀ v, m₁.write (r.add 1) v = none :=
  ⟨_, _, rfl, fun _ => rfl⟩

end Invariants
