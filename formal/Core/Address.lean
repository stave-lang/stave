import Model.MemFacts

open Model

namespace Core.Address

def step (m : Mem) (p : Ptr) (n : Nat) : Ptr × Mem := (p.add n, m)

theorem step_no_event (m : Mem) (p : Ptr) (n : Nat) : (step m p n).2 = m := rfl

theorem step_tag (m : Mem) (p : Ptr) (n : Nat) :
    (step m p n).1.tag = p.tag ∧ (step m p n).1.block = p.block ∧ (step m p n).1.off = p.off + n :=
  ⟨rfl, rfl, rfl⟩

theorem step_step (m : Mem) (p : Ptr) (n k : Nat) :
    step (step m p n).2 (step m p n).1 k = step m p (n + k) := by
  simp [step, Ptr.add, Nat.add_assoc]

def drop (t : Tag) (ps : Perms) : Perms := ps.filter (fun e => e.1 ≠ t)

def without (t : Tag) (s : Slot) : Slot := { s with perms := drop t s.perms }

def up (n : Nat) (t τ : Tag) : Tag := if τ = n :: t then t else τ

theorem above_cons {a t : Tag} {n : Nat} (h : a ≠ n :: t) : Above a (n :: t) ↔ Above a t := by
  unfold Above
  rw [List.suffix_cons_iff]
  exact ⟨fun h' => h'.resolve_left h, Or.inr⟩

theorem above_up {a t τ : Tag} {n : Nat} (h : a ≠ n :: t) : Above a (up n t τ) ↔ Above a τ := by
  unfold up
  split
  · next e => subst e; exact (above_cons h).symm
  · exact Iff.rfl

theorem judge_drop {n : Nat} {t τ : Tag} {k : Kind} : ∀ {ps r : Perms}, judge τ k ps = some r →
    judge (up n t τ) k (drop (n :: t) ps) = some (drop (n :: t) r)
  | [], r, h => by simp [judge] at h; subst h; rfl
  | (a, p) :: rest, r, h => by
    simp only [judge] at h
    cases hr : judge τ k rest with
    | none => simp [hr] at h
    | some r' =>
      have ih := judge_drop (n := n) (t := t) hr
      simp only [hr] at h
      by_cases e : a = n :: t
      · have : drop (n :: t) r = drop (n :: t) r' := by
          split at h
          · cases hc : p.child k with
            | none => simp [hc] at h
            | some q => simp [hc] at h; subst h; simp [drop, e]
          · simp at h; subst h; simp [drop, e]
        rw [this]
        simpa [drop, e] using ih
      · have hd : drop (n :: t) ((a, p) :: rest) = (a, p) :: drop (n :: t) rest := by simp [drop, e]
        rw [hd]
        simp only [judge, ih]
        by_cases ha : Above a τ
        · rw [ite_eq_left ((above_up e).2 ha)]
          rw [ite_eq_left ha] at h
          cases hc : p.child k with
          | none => simp [hc] at h
          | some q => simp [hc] at h; subst h; simp [drop, e]
        · rw [ite_eq_right (fun x => ha ((above_up e).1 x))]
          rw [ite_eq_right ha] at h
          simp at h; subst h; simp [drop, e]

theorem permOf_drop {n : Nat} {t τ : Tag} {ps : Perms} (h : τ ≠ n :: t) :
    permOf (drop (n :: t) ps) τ = permOf ps τ := by
  induction ps with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨a, p⟩ := e
    by_cases ha : a = n :: t
    · have h1 : a ≠ τ := fun g => h (g.symm.trans ha)
      have h2 : drop (n :: t) ((a, p) :: rest) = drop (n :: t) rest := by simp [drop, ha]
      rw [h2, ih]
      simp [permOf, h1]
    · have h2 : drop (n :: t) ((a, p) :: rest) = (a, p) :: drop (n :: t) rest := by simp [drop, ha]
      rw [h2]
      by_cases hb : a = τ
      · simp [permOf, hb]
      · unfold permOf at ih ⊢
        simp only [List.find?_cons, hb, decide_false]
        exact ih

theorem self_ne_cons {n : Nat} {t : Tag} : t ≠ n :: t := by
  intro h
  have := congrArg List.length h
  simp at this

theorem permOf_up {n : Nat} {t τ : Tag} {ps : Perms} (h : (permOf ps τ).isSome)
    (hk : (permOf ps (n :: t)).isSome → (permOf ps t).isSome) :
    (permOf (drop (n :: t) ps) (up n t τ)).isSome := by
  unfold up
  split
  · next e => subst e; rw [permOf_drop self_ne_cons]; exact hk h
  · next e => rw [permOf_drop e]; exact h

theorem judge_tags {t : Tag} {k : Kind} : ∀ {ps r : Perms}, judge t k ps = some r →
    ∀ u, (permOf r u).isSome = (permOf ps u).isSome
  | [], r, h, u => by simp [judge] at h; subst h; rfl
  | (a, p) :: rest, r, h, u => by
    simp only [judge] at h
    cases hr : judge t k rest with
    | none => simp [hr] at h
    | some r' =>
      have ih := judge_tags hr u
      simp only [hr] at h
      have : ∃ q, r = (a, q) :: r' := by
        split at h
        · cases hc : p.child k with
          | none => simp [hc] at h
          | some q => simp [hc] at h; exact ⟨q, h.symm⟩
        · simp at h; exact ⟨_, h.symm⟩
      obtain ⟨q, rfl⟩ := this
      by_cases hb : a = u
      · simp [permOf, hb]
      · unfold permOf at ih ⊢
        simp only [List.find?_cons, hb, decide_false]
        exact ih

structure Same (n : Nat) (t : Tag) (m₁ m₂ : Mem) : Prop where
  slot : ∀ b o, m₂.slotAt b o = (m₁.slotAt b o).map (without (n :: t))
  under : ∀ b o s, m₁.slotAt b o = some s → (permOf s.perms (n :: t)).isSome → (permOf s.perms t).isSome

theorem Same.val {n : Nat} {t : Tag} {m₁ m₂ : Mem} (h : Same n t m₁ m₂) (b o : Nat) :
    m₂.valAt b o = m₁.valAt b o := by
  unfold Mem.valAt
  rw [h.slot]
  cases m₁.slotAt b o <;> rfl

theorem touch_without {n : Nat} {t τ : Tag} {k : Kind} {s : Slot} {r : Perms} (h : s.touch τ k = some r)
    (hk : (permOf s.perms (n :: t)).isSome → (permOf s.perms t).isSome) :
    (without (n :: t) s).touch (up n t τ) k = some (drop (n :: t) r) := by
  unfold Slot.touch at h ⊢
  split at h
  · next hp =>
    show (if (permOf (drop (n :: t) s.perms) (up n t τ)).isSome then judge (up n t τ) k (drop (n :: t) s.perms)
      else none) = some (drop (n :: t) r)
    rw [ite_eq_left (permOf_up hp hk)]; exact judge_drop h
  · cases h

theorem Same.put {n : Nat} {t : Tag} {m₁ m₂ : Mem} {b o : Nat} {s : Slot} {v : Option Nat} {r : Perms}
    (h : Same n t m₁ m₂) (hs : m₁.slotAt b o = some s) (hr : ∀ u, (permOf r u).isSome = (permOf s.perms u).isSome) :
    Same n t (m₁.putSlot b o ⟨v, r⟩) (m₂.putSlot b o ⟨v, drop (n :: t) r⟩) := by
  have hs₂ : m₂.slotAt b o = some (without (n :: t) s) := by rw [h.slot, hs]; rfl
  constructor
  · intro b' o'
    by_cases hne : b' ≠ b ∨ o' ≠ o
    · rw [Mem.slotAt_putSlot_other hne, Mem.slotAt_putSlot_other hne]; exact h.slot b' o'
    · have hb : b' = b := Classical.byContradiction (fun g => hne (.inl g))
      have ho : o' = o := Classical.byContradiction (fun g => hne (.inr g))
      subst hb; subst ho
      rw [Mem.slotAt_putSlot_same hs, Mem.slotAt_putSlot_same hs₂]; rfl
  · intro b' o' s' hs' hp
    by_cases hne : b' ≠ b ∨ o' ≠ o
    · rw [Mem.slotAt_putSlot_other hne] at hs'; exact h.under b' o' s' hs' hp
    · have hb : b' = b := Classical.byContradiction (fun g => hne (.inl g))
      have ho : o' = o := Classical.byContradiction (fun g => hne (.inr g))
      subst hb; subst ho
      rw [Mem.slotAt_putSlot_same hs] at hs'
      cases hs'
      simp only at hp ⊢
      rw [hr] at hp ⊢
      exact h.under _ _ s hs hp

def moved (n : Nat) (t : Tag) (p : Ptr) : Ptr := { p with tag := up n t p.tag }

theorem Same.read {n : Nat} {t : Tag} {m₁ m₂ m₁' : Mem} {p : Ptr} {v : Nat} (h : Same n t m₁ m₂)
    (hr : m₁.read p = some (v, m₁')) : ∃ m₂', m₂.read (moved n t p) = some (v, m₂') ∧ Same n t m₁' m₂' := by
  unfold Mem.read at hr
  cases hs : m₁.slotAt p.block p.off with
  | none => rw [hs] at hr; cases hr
  | some s =>
    rw [hs] at hr
    simp only at hr
    cases ht : s.touch p.tag .read with
    | none => rw [ht] at hr; cases hr
    | some r =>
      cases hv : s.val with
      | none => rw [ht, hv] at hr; cases hr
      | some w =>
        rw [ht, hv] at hr
        cases hr
        refine ⟨m₂.putSlot p.block p.off ⟨some v, drop (n :: t) r⟩, ?_, h.put hs (judge_tags (Mem.touch_judge ht))⟩
        have hs₂ : m₂.slotAt p.block p.off = some (without (n :: t) s) := by rw [h.slot, hs]; rfl
        have ht₂ := touch_without (n := n) (t := t) ht (h.under _ _ s hs)
        have hv₂ : (without (n :: t) s).val = some v := hv
        unfold Mem.read
        simp only [moved, hs₂, ht₂, hv₂]

theorem Same.write {n : Nat} {t : Tag} {m₁ m₂ m₁' : Mem} {p : Ptr} {v : Nat} (h : Same n t m₁ m₂)
    (hw : m₁.write p v = some m₁') : ∃ m₂', m₂.write (moved n t p) v = some m₂' ∧ Same n t m₁' m₂' := by
  unfold Mem.write at hw
  cases hs : m₁.slotAt p.block p.off with
  | none => rw [hs] at hw; cases hw
  | some s =>
    rw [hs] at hw
    simp only at hw
    cases ht : s.touch p.tag .write with
    | none => rw [ht] at hw; cases hw
    | some r =>
      rw [ht] at hw
      cases hw
      refine ⟨m₂.putSlot p.block p.off ⟨some v, drop (n :: t) r⟩, ?_, h.put hs (judge_tags (Mem.touch_judge ht))⟩
      have hs₂ : m₂.slotAt p.block p.off = some (without (n :: t) s) := by rw [h.slot, hs]; rfl
      have ht₂ := touch_without (n := n) (t := t) ht (h.under _ _ s hs)
      unfold Mem.write
      simp only [moved, hs₂, ht₂, Option.map_some]

def movedAccess (n : Nat) (t : Tag) : Access → Access
  | .read p => .read (moved n t p)
  | .write p v => .write (moved n t p) v

theorem Same.accesses {n : Nat} {t : Tag} : ∀ {as : List Access} {m₁ m₂ m₁' : Mem}, Same n t m₁ m₂ →
    m₁.accesses as = some m₁' → ∃ m₂', m₂.accesses (as.map (movedAccess n t)) = some m₂' ∧ Same n t m₁' m₂'
  | [], m₁, m₂, m₁', h, ha => by cases ha; exact ⟨m₂, rfl, h⟩
  | a :: as, m₁, m₂, m₁', h, ha => by
    unfold Mem.accesses at ha
    cases hx : m₁.access a with
    | none => rw [hx] at ha; cases ha
    | some mx =>
      rw [hx] at ha
      have : ∃ my, m₂.access (movedAccess n t a) = some my ∧ Same n t mx my := by
        cases a with
        | read p =>
          cases hr : m₁.read p with
          | none => simp [Mem.access, hr] at hx
          | some w =>
            obtain ⟨v, mw⟩ := w
            simp [Mem.access, hr] at hx
            subst hx
            obtain ⟨my, h1, h2⟩ := h.read hr
            exact ⟨my, by simp [Mem.access, movedAccess, h1], h2⟩
        | write p v => exact h.write hx
      obtain ⟨my, h1, h2⟩ := this
      obtain ⟨m₂', h3, h4⟩ := h2.accesses ha
      exact ⟨m₂', by simp only [List.map_cons, Mem.accesses, h1, Option.bind_some]; exact h3, h4⟩

theorem borrowSlots_lendable {p : Ptr} {q : Perm} : ∀ (k : Nat) {m m' : Mem}, m.borrowSlots p q k = some m' →
    ∀ i, i < k → ∃ s, m.slotAt p.block (p.off + i) = some s ∧ Mem.Lendable s p.tag
  | 0, _, _, _, i, hi => by omega
  | k + 1, m, m', h, i, hi => by
    unfold Mem.borrowSlots at h
    cases hs : m.slotAt p.block (p.off + k) with
    | none => rw [hs] at h; cases h
    | some s =>
      rw [hs] at h
      simp only at h
      split at h
      · next hl =>
        by_cases e : i = k
        · subst e; exact ⟨s, hs, hl⟩
        · obtain ⟨s', h1, h2⟩ := borrowSlots_lendable k h i (by omega)
          rw [Mem.slotAt_putSlot_other (.inr (by omega))] at h1
          exact ⟨s', h1, h2⟩
      · cases h

theorem borrow_same {m m' : Mem} {p p' : Ptr} {k : Nat} {q : Perm} (hf : m.Fresh)
    (h : m.borrow p k q = some (p', m')) : p' = { p with tag := m.next :: p.tag } ∧ Same m.next p.tag m' m := by
  unfold Mem.borrow at h
  cases hb : m.borrowSlots p q k with
  | none => rw [hb] at h; cases h
  | some mb =>
    rw [hb] at h
    cases h
    refine ⟨rfl, ?_⟩
    have hl := borrowSlots_lendable k hb
    obtain ⟨mc, h1, _, _, h4⟩ := Mem.borrowSlots_char k (q := q) hl
    rw [hb] at h1
    cases h1
    have hs' : ∀ b o, ({ mb with next := m.next + 1 } : Mem).slotAt b o = mb.slotAt b o := fun _ _ => rfl
    have fresh : ∀ b o s, m.slotAt b o = some s → drop (m.next :: p.tag) s.perms = s.perms := by
      intro b o s hs
      unfold drop
      rw [List.filter_eq_self]
      intro e he
      have : e.1 ≠ m.next :: p.tag := by
        intro g
        have := hf b o s hs e he m.next (by rw [g]; exact List.mem_cons_self)
        omega
      simpa using this
    constructor
    · intro b o
      rw [hs', h4]
      cases hs : m.slotAt b o with
      | none => split <;> rfl
      | some s =>
        have hd := fresh b o s hs
        split
        · simp only [Option.map_some, Option.some.injEq]
          show s = { s with perms := drop (m.next :: p.tag) ((m.next :: p.tag, q) :: s.perms) }
          have : drop (m.next :: p.tag) ((m.next :: p.tag, q) :: s.perms) = s.perms := by
            rw [← hd]; simp [drop]
          rw [this]
        · simp only [Option.map_some, Option.some.injEq]
          show s = { s with perms := drop (m.next :: p.tag) s.perms }
          rw [hd]
    · intro b o s hs hp
      rw [hs', h4] at hs
      split at hs
      · next hin =>
        obtain ⟨rfl, h5, h6⟩ := hin
        obtain ⟨s₀, h7, h8⟩ := hl (o - p.off) (by omega)
        rw [show p.off + (o - p.off) = o by omega] at h7
        rw [h7] at hs
        cases hs
        have hne : m.next :: p.tag ≠ p.tag := fun g => self_ne_cons g.symm
        simpa [Model.Slot.lend, permOf, hne] using h8.1
      · obtain ⟨r, hr⟩ := Mem.permOf_mem hp
        have := hf b o s hs _ hr m.next List.mem_cons_self
        omega

theorem address_keeps_defined {m m₁ m₂ : Mem} {p p' : Ptr} {n k : Nat} {q : Perm} {as : List Access} (hf : m.Fresh)
    (hb : m.borrow (p.add n) k q = some (p', m₁)) (ha : m₁.accesses as = some m₂) :
    ∃ m₃, (step m p n).2.accesses (as.map (movedAccess m.next p.tag)) = some m₃ ∧
      moved m.next p.tag p' = (step m p n).1 ∧ ∀ b o, m₃.valAt b o = m₂.valAt b o := by
  obtain ⟨rfl, hs⟩ := borrow_same hf hb
  obtain ⟨m₃, h1, h2⟩ := hs.accesses ha
  exact ⟨m₃, h1, by simp [moved, up, step, Ptr.add], h2.val⟩

theorem address_read_same {m m₁ m₂ : Mem} {p p' : Ptr} {n k v : Nat} {q : Perm} (hf : m.Fresh)
    (hb : m.borrow (p.add n) k q = some (p', m₁)) (hr : m₁.read p' = some (v, m₂)) :
    ∃ m₃, (step m p n).2.read (step m p n).1 = some (v, m₃) := by
  obtain ⟨rfl, hs⟩ := borrow_same hf hb
  obtain ⟨m₃, h1, _⟩ := hs.read hr
  refine ⟨m₃, ?_⟩
  simpa [moved, up, step, Ptr.add] using h1

theorem address_frozen_stays {m : Mem} {p : Ptr} {n v : Nat} {s : Slot}
    (hs : m.slotAt p.block (p.off + n) = some s) (hj : s.touch p.tag .write = none) :
    (step m p n).2.write (step m p n).1 v = none := by
  simp [step, Mem.write, Ptr.add, hs, hj]

namespace Lock

def start : Ptr × Mem :=
  let a := Mem.empty.alloc 2
  match a.2.write a.1 0 with
  | some m => (a.1, m)
  | none => a

def viaBorrow : Option Mem :=
  let (p, m) := start
  match m.borrow p 1 .reserved with
  | none => none
  | some (a, m) =>
    match m.borrow p 1 .reserved with
    | none => none
    | some (b, m) => m.accesses [.write a 1, .write b 0]

def viaAddress : Option Mem :=
  let (p, m) := start
  let (a, m) := step m p 0
  let (b, m) := step m p 0
  m.accesses [.write a 1, .write b 0, .write a 1, .read b]

theorem two_borrows_break : viaBorrow = none := by decide

theorem two_addresses_work : viaAddress.isSome = true := by decide

def dead : Option (Ptr × Mem) :=
  let (p, m) := start
  (m.free p).map (fun m => (p, m))

theorem borrow_of_dead_breaks : dead.bind (fun x => (x.2.borrow (x.1.add 1) 1 .reserved).map (·.1)) = none := by decide

theorem address_of_dead_is_a_number : (dead.map (fun x => (step x.2 x.1 1).1.off)) = some 1 := by decide

theorem read_through_it_breaks :
    dead.bind (fun x => ((step x.2 x.1 1).2.read (step x.2 x.1 1).1).map (·.1)) = none := by decide

def shared : Option Mem :=
  let (p, m) := start
  match m.borrow p 2 .frozen with
  | none => none
  | some (r, m) => (step m r 1).2.write (step m r 1).1 7

theorem address_from_shared_never_writes : shared = none := by decide

end Lock

end Core.Address
