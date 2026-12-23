import Invariants.Flow

open Model
open Checked (upd)

namespace Invariants.Flow

inductive Arg where
  | raw (q : Ptr)
  | ref (q : Ptr) (n : Nat) (k : Perm)
deriving DecidableEq, Repr

def Arg.ptr : Arg → Ptr
  | .raw q => q
  | .ref q _ _ => q

def enter (m : Mem) : List Arg → Option (List Ptr × Mem)
  | [] => some ([], m)
  | .raw q :: as => (enter m as).map (fun r => (q :: r.1, r.2))
  | .ref q n k :: as => (m.borrow q n k).bind (fun s => (enter s.2 as).map (fun r => (s.1 :: r.1, r.2)))

def arrived (ps : List Ptr) : Nat → Option Ptr := fun i => ps[i]?

theorem enter_later : ∀ {as : List Arg} {m m' : Mem} {ps : List Ptr}, enter m as = some (ps, m') → Later m m'
  | [], m, m', ps, h => by cases h; exact .refl _
  | .raw q :: as, m, m', ps, h => by
    obtain ⟨⟨ps', m₁⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    exact enter_later h1
  | .ref q n k :: as, m, m', ps, h => by
    obtain ⟨⟨r, m₁⟩, hb, hmap⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ps', m₂⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hmap
    cases h2
    exact .step (borrow_event hb) (enter_later h1)

theorem enter_arg : ∀ {as : List Arg} {m m' : Mem} {ps : List Ptr} {i : Nat} {p : Ptr},
    enter m as = some (ps, m') → ps[i]? = some p →
    ∃ x, as[i]? = some x ∧ p.block = x.ptr.block ∧ p.off = x.ptr.off ∧ Minted m m' x.ptr.tag p.tag
  | [], m, m', ps, i, p, h, hp => by cases h; simp at hp
  | .raw q :: as, m, m', ps, i, p, h, hp => by
    obtain ⟨⟨ps', m₁⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    cases i with
    | zero => cases hp; exact ⟨_, rfl, rfl, rfl, .refl _⟩
    | succ i => exact enter_arg (i := i) h1 hp
  | .ref q n k :: as, m, m', ps, i, p, h, hp => by
    obtain ⟨⟨r, m₁⟩, hb, hmap⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ps', m₂⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hmap
    cases h2
    have hn := borrow_next hb
    have hl := (enter_later h1).next
    simp only at hl
    cases i with
    | zero =>
      cases hp
      refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rw [borrow_ptr hb]
      · rfl
      · rfl
      · exact .child (by simp only; omega) _
    | succ i =>
      obtain ⟨x, h3, h4, h5, ns, h6, h7⟩ := enter_arg (i := i) h1 hp
      refine ⟨x, h3, h4, h5, ns, h6, fun n' hn' => ⟨?_, (h7 n' hn').2⟩⟩
      have := (h7 n' hn').1
      simp only at this
      omega

theorem fresh_event {m m' : Mem} {e : Event} (h : event m e = some m') (hm : m.Fresh) : m'.Fresh := by
  cases e with
  | take p =>
    obtain ⟨⟨v, m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hm.take hr
  | deed d =>
    cases d with
    | access a =>
      cases a with
      | read p =>
        obtain ⟨⟨v, m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        exact hm.read hr
      | write p v => exact hm.write h
    | borrow p n q =>
      obtain ⟨⟨r, m₁⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      intro b o s hs
      have hlt := Mem.slotAt_lt hs
      rw [borrow_length hb] at hlt
      exact freshAt_event h hlt (hm b o) s hs
    | alloc n => cases h; exact hm.alloc n
    | free p => exact hm.free h
    | outside p v => exact hm.poke h

theorem borrow_value {m m' : Mem} {p p' : Ptr} {n b o v : Nat} {k : Perm} (h : m.borrow p n k = some (p', m')) :
    m.valAt b o = some v → m'.valAt b o = some v := by
  intro hv
  obtain ⟨s, hs, hsv⟩ := Option.bind_eq_some_iff.mp hv
  rcases borrow_change h hs with h1 | ⟨_, _, _, h1⟩ <;> rw [Mem.valAt, h1] <;> exact hsv

theorem enter_value : ∀ {as : List Arg} {m m' : Mem} {ps : List Ptr} {b o v : Nat},
    enter m as = some (ps, m') → m.valAt b o = some v → m'.valAt b o = some v
  | [], m, m', ps, b, o, v, h, hv => by cases h; exact hv
  | .raw q :: as, m, m', ps, b, o, v, h, hv => by
    obtain ⟨⟨ps', m₁⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    exact enter_value h1 hv
  | .ref q n k :: as, m, m', ps, b, o, v, h, hv => by
    obtain ⟨⟨r, m₁⟩, hb, hmap⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ps', m₂⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hmap
    cases h2
    exact enter_value h1 (borrow_value hb hv)

theorem enter_split : ∀ {as : List Arg} {m m' : Mem} {ps : List Ptr} {h n : Nat} {q r : Ptr} {k : Perm},
    enter m as = some (ps, m') → as[h]? = some (.ref q n k) → ps[h]? = some r → (∀ x ∈ as, Old m x.ptr.tag) →
    ∃ ma mb, Later m ma ∧ ma.borrow q n k = some (r, mb) ∧ Later mb m' ∧
      ∀ i p, i ≠ h → ps[i]? = some p → ma.next ∉ p.tag
  | [], m, m', ps, h, n, q, r, k, he, ha, hp, ho => by simp at ha
  | a :: as, m, m', ps, h, n, q, r, k, he, ha, hp, ho => by
    have ho' : ∀ x ∈ as, Old m x.ptr.tag := fun x hx => ho x (List.mem_cons_of_mem _ hx)
    cases h with
    | zero =>
      cases ha
      obtain ⟨⟨s, m₁⟩, hb, hmap⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨⟨ps', m₂⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hmap
      cases h2
      cases hp
      refine ⟨m, m₁, .refl _, hb, enter_later h1, fun i p hi hp hmem => ?_⟩
      cases i with
      | zero => exact hi rfl
      | succ i =>
        obtain ⟨x, h3, _, _, ns, h6, h7⟩ := enter_arg (i := i) h1 hp
        have hn := borrow_next hb
        rw [h6] at hmem
        rcases List.mem_append.mp hmem with g | g
        · have := (h7 _ g).1; simp only at this; omega
        · exact absurd (ho' x (List.mem_of_getElem? h3) _ g) (Nat.lt_irrefl _)
    | succ h =>
      cases a with
      | raw q' =>
        obtain ⟨⟨ps', m₁⟩, h1, h2⟩ := Option.map_eq_some_iff.mp he
        cases h2
        obtain ⟨ma, mb, h3, h4, h5, h6⟩ := enter_split (h := h) h1 ha hp ho'
        refine ⟨ma, mb, h3, h4, h5, fun i p hi hp => ?_⟩
        cases i with
        | zero =>
          cases hp
          exact fun g => absurd (ho (.raw q') List.mem_cons_self _ g) (Nat.not_lt.mpr h3.next)
        | succ i => exact h6 i p (fun e => hi (e ▸ rfl)) hp
      | ref q' n' k' =>
        obtain ⟨⟨s, m₁⟩, hb, hmap⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨⟨ps', m₂⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hmap
        cases h2
        have hl : Later m m₁ := .one (borrow_event hb)
        obtain ⟨ma, mb, h3, h4, h5, h6⟩ := enter_split (h := h) h1 ha hp (fun x hx => hl.old (ho' x hx))
        refine ⟨ma, mb, hl.trans h3, h4, h5, fun i p hi hp => ?_⟩
        cases i with
        | zero =>
          cases hp
          rw [borrow_ptr hb]
          intro g
          have hn := borrow_next hb
          have := h3.next
          simp only at this
          rcases List.mem_cons.mp g with g | g
          · omega
          · have := ho (.ref q' n' k') List.mem_cons_self _ g
            omega
        | succ i => exact h6 i p (fun e => hi (e ▸ rfl)) hp

theorem borrowSlots_there {p : Ptr} {q : Perm} : ∀ {n : Nat} {m m' : Mem} {i : Nat},
    m.borrowSlots p q n = some m' → i < n → p.block < m.blocks.length
  | 0, m, m', i, h, hi => by omega
  | n + 1, m, m', i, h, _ => by
    simp only [Mem.borrowSlots] at h
    split at h
    · cases h
    · rename_i s hs
      exact Mem.slotAt_lt hs

def entryOk (C : List Cls) (own : Bool) (h : Nat) (params : List Nat) (shared : Bool) : Bool :=
  params.all (fun i =>
    if i = h then ((cls C i).at? = none ∨ (cls C i).at? = some 0) ∧ ((cls C i).view → shared) ∧
      ((cls C i).safe → shared ∧ own = false)
    else (cls C i).at? = none)

def acceptAs (own : Bool) (P : Prog) (c : Cert) (o h : Nat) (params : List Nat) (shared : Bool) (f : Fact) : Bool :=
  check P c own o && entryOk c.regs own h params shared &&
    match P[0]?, c.entry[0]? with
    | some B, some e => fits e f && block c own o e B
    | _, _ => false

abbrev accept (P : Prog) (c : Cert) (o h : Nat) (params : List Nat) (shared : Bool) (f : Fact) : Bool :=
  acceptAs false P c o h params shared f

abbrev acceptLocal (P : Prog) (c : Cert) (o h : Nat) (params : List Nat) : Bool := acceptAs true P c o h params false {}

structure Enters (own : Bool) (h : Nat) (params : List Nat) (l : Place) (m : Mem) (ptrs : Nat → Option Ptr)
    (K : Tag → Prop) : Prop where
  marked : Marked m l.base.block (l.base.off + l.off) l.base.tag
  old : Old m l.base.tag
  root : l.base.tag ≠ []
  deep : own = false → 2 ≤ l.base.tag.length
  fresh : FreshAt m l.base.block (l.base.off + l.off)
  holder : ∀ r, ptrs h = some r → r = l.base
  params : ∀ i r, ptrs i = some r → i ∈ params
  others : ∀ i r, ptrs i = some r → i ≠ h → ¬ Above l.base.tag r.tag
  known : ∀ τ, K τ → ¬ Above l.base.tag τ

theorem hushed_apart {F : Tag → Prop} {m : Mem} {l : Place} {τ : Tag} (h : ¬ Above l.base.tag τ) :
    Hushed F m l τ ∧ Hushed F m l (rootOf τ) :=
  ⟨.inl (.inl h), .inl (.inl (fun g => h (g.trans (rootOf_above τ))))⟩

theorem Enters.good {C : List Cls} {own : Bool} {h : Nat} {params : List Nat} {shared : Bool} {l : Place} {m : Mem}
    {ptrs : Nat → Option Ptr} {vals : Nat → Option Nat} {K F : Tag → Prop} {rest : List Op} {next : List Nat}
    (he : Enters own h params l m ptrs K) (hc : entryOk C own h params shared = true)
    (hs : shared = true → Sealed m l.base.block (l.base.off + l.off) l.base.tag) :
    Good C own l {} ⟨rest, next, m, ptrs, vals, K, F⟩ := by
  refine ⟨he.marked, he.old, he.root, he.deep, he.fresh, fun i q hq => ?_, fun _ τ hτ => hushed_apart (he.known τ hτ),
    fun r hr => by cases hr⟩
  have h1 := List.all_eq_true.mp hc i (he.params i q hq)
  rcases Decidable.em (i = h) with e | e
  · subst e
    have hb := he.holder q hq
    subst hb
    simp only [ite_true, decide_eq_true_eq] at h1
    refine ⟨fun j hj => ?_, fun g => .inl (.inr ⟨_, Above.refl _, hs (h1.2.1 g)⟩),
      fun g => ⟨.inl (.inr ⟨_, Above.refl _, hs (h1.2.2 g).1⟩), deep_root (he.deep (h1.2.2 g).2) _⟩⟩
    rcases h1.1 with h2 | h2 <;> rw [h2] at hj <;> cases hj
    exact ⟨rfl, rfl, Above.refl _, he.old⟩
  · simp only [e, ite_false, decide_eq_true_eq] at h1
    exact ⟨fun j hj => (by rw [h1] at hj; cases hj), fun _ => (hushed_apart (he.others i q hq e)).1,
      fun _ => hushed_apart (he.others i q hq e)⟩

def Known (m : Mem) (τ : Tag) : Prop := Old m τ ∧ τ ≠ []

theorem enter_enters {as : List Arg} {ps : List Ptr} {m₀ m₁ : Mem} {h n : Nat} {q₀ : Ptr} {k : Perm} {l : Place}
    {K : Tag → Prop} (he : enter m₀ as = some (ps, m₁)) (hf : m₀.Fresh) (hargs : ∀ x ∈ as, Known m₀ x.ptr.tag)
    (hK : ∀ τ, K τ → Old m₀ τ) (hh : as[h]? = some (.ref q₀ n k)) (hp : ps[h]? = some l.base) (hl : l.off < n)
    (hk : k ≠ .cell) :
    Enters false h (List.range as.length) l m₁ (arrived ps) K ∧
      (k = .frozen → Sealed m₁ l.base.block (l.base.off + l.off) l.base.tag) ∧
      ∀ v, m₀.valAt q₀.block (q₀.off + l.off) = some v → m₁.valAt l.base.block (l.base.off + l.off) = some v := by
  obtain ⟨ma, mb, h1, h2, h3, h4⟩ := enter_split he hh hp (fun x hx => (hargs x hx).1)
  have hbase := borrow_ptr h2
  have ht : l.base.tag = ma.next :: q₀.tag := by rw [hbase]
  have hblk : l.base.block = q₀.block := by rw [hbase]
  have hoff : l.base.off = q₀.off := by rw [hbase]
  have hq₀ : Old ma q₀.tag := h1.old (hargs _ (List.mem_of_getElem? hh)).1
  have hne : q₀.tag ≠ [] := (hargs _ (List.mem_of_getElem? hh)).2
  have hlt : l.base.block < ma.blocks.length := by
    obtain ⟨m₂, h5, _, _⟩ := borrow_inv h2
    rw [hblk]; exact borrowSlots_there h5 hl
  have hfa : FreshAt ma l.base.block (l.base.off + l.off) :=
    (h1.carries (Q := Mem.Fresh) (fun he hm => fresh_event he hm) hf) _ _
  have hslot : ∀ s', mb.slotAt l.base.block (l.base.off + l.off) = some s' → (l.base.tag, k) ∈ s'.perms := by
    intro s' hs'
    cases hs : ma.slotAt l.base.block (l.base.off + l.off) with
    | none => rw [event_none (borrow_event h2) hlt hs] at hs'; cases hs'
    | some s =>
      rw [borrow_covers h2 hs hblk.symm (by omega) (by omega)] at hs'
      cases hs'
      rw [ht]
      exact List.mem_cons_self
  have hlen : l.base.block < mb.blocks.length := by rw [borrow_length h2]; exact hlt
  have hold : Old mb l.base.tag := by
    intro i hi
    rw [borrow_next h2]
    rw [ht] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hq₀ i hi)
  have havoid : ∀ {τ : Tag}, ma.next ∉ τ → ¬ Above l.base.tag τ := fun hn g =>
    hn (g.subset (by rw [ht]; exact List.mem_cons_self))
  refine ⟨⟨h3.marked ⟨hlen, fun s' hs' => ⟨_, hslot s' hs', hk⟩⟩, h3.old hold, by rw [ht]; simp,
    fun _ => by rw [ht]; cases hq : q₀.tag with | nil => exact absurd hq hne | cons _ _ => simp,
    h3.freshAt hlen (freshAt_event (borrow_event h2) hlt hfa), fun r hr => ?_, fun i r hr => ?_,
    fun i r hr hi => havoid (h4 i r hi hr),
    fun τ hτ => havoid (fun g => absurd (hK τ hτ _ g) (Nat.not_lt.mpr h1.next))⟩, fun e => ?_, fun v hv => ?_⟩
  · exact Option.some.inj (hr.symm.trans hp)
  · obtain ⟨x, hx, _⟩ := enter_arg he hr
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp hx).1
  · subst e
    exact h3.sealed ⟨hlen, fun s' hs' => ⟨_, hslot s' hs', .inl rfl⟩⟩
  · rw [hblk, hoff]
    exact enter_value he hv

theorem Good.remembers {C : List Cls} {own : Bool} {l : Place} {r v : Nat} {c : Conf} (g : Good C own l {} c)
    (hr : c.vals r = some v) (hv : c.mem.valAt l.base.block (l.base.off + l.off) = some v) :
    Good C own l { same := some r } c := by
  refine ⟨g.marked, g.old, g.root, g.deep, g.fresh, g.regs, g.known, fun i hi => ?_⟩
  cases hi
  refine ⟨v, hr, g.marked.1, fun s hs => ?_⟩
  obtain ⟨k, h1, h2⟩ := g.marked.2 s hs
  exact ⟨k, h1, h2, .inr (.inl (by rw [Mem.valAt, hs] at hv; exact hv))⟩

theorem accept_sound {P : Prog} {c : Cert} {own : Bool} {h : Nat} {params : List Nat} {shared : Bool} {f : Fact} {l : Place}
    {B : Block} {m : Mem} {ptrs : Nat → Option Ptr} {vals : Nat → Option Nat} {K F : Tag → Prop}
    (ha : acceptAs own P c l.off h params shared f = true) (hB : P[0]? = some B)
    (g : Good c.regs own l f ⟨B.ops, B.next, m, ptrs, vals, K, F⟩) : Sound c own l ⟨B.ops, B.next, m, ptrs, vals, K, F⟩ := by
  simp only [acceptAs, Bool.and_eq_true] at ha
  obtain ⟨_, ha⟩ := ha
  rw [hB] at ha
  split at ha
  · rename_i B' e hB' _
    cases hB'
    simp only [Bool.and_eq_true] at ha
    have h1 := ha.2
    unfold block at h1
    split at h1
    · rename_i f' hf'
      exact ⟨e, f', g.weaker ha.1, hf', h1⟩
    · cases h1
  · cases ha

theorem claim_place {c : Cert} {own : Bool} {l : Place} {d p r : Nat} {rest : List Op} {next : List Nat} {m : Mem}
    {ptrs : Nat → Option Ptr} {vals : Nat → Option Nat} {K F : Tag → Prop} {q : Ptr}
    (g : Sound c own l ⟨.load d p (some r) :: rest, next, m, ptrs, vals, K, F⟩) (hq : ptrs p = some q) :
    q.block = l.base.block ∧ q.off = l.base.off + l.off := by
  obtain ⟨f, f', hg, ho, _⟩ := g
  obtain ⟨f₁, h1, _⟩ := Option.bind_eq_some_iff.mp ho
  simp only [op] at h1
  split at h1
  · rename_i hc
    rcases hc with hc | ⟨hit, _⟩
    · cases hc
    · obtain ⟨h2, h3, _⟩ := (hg.regs p q hq).at_ _ hit
      exact ⟨h2, h3⟩
  · cases h1

theorem accept_check {P : Prog} {c : Cert} {own : Bool} {o h : Nat} {params : List Nat} {shared : Bool} {f : Fact}
    (ha : acceptAs own P c o h params shared f = true) :
    check P c own o = true ∧ entryOk c.regs own h params shared = true := by
  simp only [acceptAs, Bool.and_eq_true] at ha
  exact ha.1

def entryKind (shared : Bool) : Perm := if shared then .frozen else .reserved

theorem entryKind_not_cell (shared : Bool) : entryKind shared ≠ .cell := by cases shared <;> simp [entryKind]

theorem repeated_load_of_param {P : Prog} {c : Cert} {h n : Nat} {shared : Bool} {l : Place} {B : Block}
    {as : List Arg} {ps : List Ptr} {m₀ m₁ m m' : Mem} {q₀ q : Ptr} {ptrs : Nat → Option Ptr}
    {vals₀ vals : Nat → Option Nat} {K₀ K F₀ F : Tag → Prop} {d p r w : Nat} {rest : List Op} {next : List Nat}
    (ha : accept P c l.off h (List.range as.length) shared {} = true) (hB : P[0]? = some B)
    (hf : m₀.Fresh) (hargs : ∀ x ∈ as, Known m₀ x.ptr.tag) (hK : ∀ τ, K₀ τ → Old m₀ τ)
    (he : enter m₀ as = some (ps, m₁)) (hh : as[h]? = some (.ref q₀ n (entryKind shared)))
    (hb : ps[h]? = some l.base) (hl : l.off < n)
    (hs : Steps P ⟨B.ops, B.next, m₁, arrived ps, vals₀, K₀, F₀⟩ ⟨.load d p (some r) :: rest, next, m, ptrs, vals, K, F⟩)
    (hq : ptrs p = some q) (hr : m.read q = some (w, m')) : vals r = some w := by
  have ⟨h1, h2⟩ := accept_check ha
  have ⟨h3, h4, _⟩ := enter_enters he hf hargs hK hh hb hl (entryKind_not_cell shared)
  exact claim_right (steps_sound h1 hs (accept_sound ha hB
    (h3.good h2 (fun e => h4 (by rw [e]; rfl))))) hq hr

theorem repeated_load_of_local {P : Prog} {c : Cert} {h n : Nat} {params : List Nat} {l : Place} {B : Block}
    {m₀ m m' : Mem} {q : Ptr} {ptrs₀ ptrs : Nat → Option Ptr} {vals₀ vals : Nat → Option Nat}
    {K₀ K F₀ F : Tag → Prop} {d p r w : Nat} {rest : List Op} {next : List Nat}
    (ha : acceptLocal P c l.off h params = true) (hB : P[0]? = some B)
    (hf : m₀.Fresh) (hold : ∀ i r, ptrs₀ i = some r → Old m₀ r.tag) (hK : ∀ τ, K₀ τ → Old m₀ τ)
    (hparams : ∀ i r, ptrs₀ i = some r → i ∈ params) (hh : h ∈ params) (hb : l.base = (m₀.alloc n).1)
    (hs : Steps P ⟨B.ops, B.next, (m₀.alloc n).2, upd ptrs₀ h (some l.base), vals₀, K₀, F₀⟩
      ⟨.load d p (some r) :: rest, next, m, ptrs, vals, K, F⟩)
    (hq : ptrs p = some q) (hr : m.read q = some (w, m')) : vals r = some w := by
  have ⟨h1, h2⟩ := accept_check ha
  have ht : l.base.tag = [m₀.next] := by rw [hb]; rfl
  have hblk : l.base.block = m₀.blocks.length := by rw [hb]; rfl
  have havoid : ∀ {τ : Tag}, Old m₀ τ → ¬ Above l.base.tag τ := fun hτ g =>
    Nat.lt_irrefl _ (hτ _ (g.subset (by rw [ht]; exact List.mem_cons_self)))
  have he : Enters true h params l (m₀.alloc n).2 (upd ptrs₀ h (some l.base)) K₀ := by
    refine ⟨⟨by rw [hblk]; simp [Mem.alloc], fun s' hs' => ?_⟩, fun k hk => ?_, by rw [ht]; simp, (fun e => by cases e),
      hf.alloc n _ _, fun r hr => ?_, fun i r hr => ?_, fun i r hr hi => ?_, fun τ hτ => havoid (hK τ hτ)⟩
    · rcases Mem.slotAt_alloc_cases hs' with h1 | ⟨_, _, rfl⟩
      · have := Mem.slotAt_lt h1; omega
      · exact ⟨.active, by rw [ht]; exact List.mem_cons_self, by simp⟩
    · rw [ht] at hk
      simp only [List.mem_singleton] at hk
      subst hk
      exact Nat.lt_succ_self _
    · simp only [upd, ite_true, Option.some.injEq] at hr; exact hr.symm
    · rcases Decidable.em (i = h) with e | e
      · exact e ▸ hh
      · simp only [upd, e, ite_false] at hr; exact hparams i r hr
    · simp only [upd, hi, ite_false] at hr; exact havoid (hold i r hr)
  exact claim_right (steps_sound h1 hs (accept_sound ha hB (he.good h2 (fun e => by cases e)))) hq hr

theorem second_test_passes {vals : Nat → Option Nat} {i r v w : Nat} (h : vals r = some w) (hv : vals r = some v)
    (hi : i < v) : i < w := by rw [h] at hv; cases hv; exact hi

theorem read_value {m m' : Mem} {p : Ptr} {v : Nat} (h : m.read p = some (v, m')) :
    m'.valAt p.block p.off = some v := by
  obtain ⟨s, ps, hs, _, _, rfl⟩ := read_inv h
  rw [Mem.valAt, Mem.slotAt_putSlot_same hs]; rfl

def leaves (g : Nat) (xs : List Op) : Bool :=
  xs.all (fun x => match x with | .load d _ _ => d ≠ g | .number d _ => d ≠ g | _ => true)

theorem leaves_steps {P : Prog} {g : Nat} {x y : Conf} (hP : ∀ B ∈ P, leaves g B.ops = true) (hs : Steps P x y)
    (hx : leaves g x.rest = true) : leaves g y.rest = true ∧ y.vals g = x.vals g := by
  induction hs with
  | refl => exact ⟨hx, rfl⟩
  | tail _ h2 ih =>
    obtain ⟨h3, h4⟩ := ih
    cases h2 with
    | load _ _ =>
      simp only [leaves, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h3
      have hne : ¬ g = _ := fun e => h3.1 e.symm
      exact ⟨h3.2, by rw [← h4]; simp [upd, hne]⟩
    | number _ =>
      simp only [leaves, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h3
      have hne : ¬ g = _ := fun e => h3.1 e.symm
      exact ⟨h3.2, by rw [← h4]; simp [upd, hne]⟩
    | jump _ hB => exact ⟨hP _ (List.mem_of_getElem? hB), h4⟩
    | _ =>
      simp only [leaves, List.all_cons, Bool.and_eq_true] at h3
      exact ⟨h3.2, h4⟩

theorem callee_keeps_promise {P : Prog} {c : Cert} {h n g v : Nat} {shared : Bool} {l : Place} {B : Block}
    {as : List Arg} {ps : List Ptr} {m₀ m₁ m m' : Mem} {q₀ q : Ptr} {ptrs : Nat → Option Ptr}
    {vals₀ vals : Nat → Option Nat} {K₀ K F₀ F : Tag → Prop} {d p w : Nat} {rest : List Op} {next : List Nat}
    (ha : accept P c l.off h (List.range as.length) shared { same := some g } = true) (hB : P[0]? = some B)
    (hf : m₀.Fresh) (hargs : ∀ x ∈ as, Known m₀ x.ptr.tag) (hK : ∀ τ, K₀ τ → Old m₀ τ)
    (he : enter m₀ as = some (ps, m₁)) (hh : as[h]? = some (.ref q₀ n (entryKind shared)))
    (hb : ps[h]? = some l.base) (hl : l.off < n)
    (hold : m₀.valAt q₀.block (q₀.off + l.off) = some v) (hg : vals₀ g = some v)
    (hs : Steps P ⟨B.ops, B.next, m₁, arrived ps, vals₀, K₀, F₀⟩ ⟨.load d p (some g) :: rest, next, m, ptrs, vals, K, F⟩)
    (hkeep : ∀ B ∈ P, leaves g B.ops = true)
    (hq : ptrs p = some q) (hr : m.read q = some (w, m')) :
    w = v ∧ m'.valAt q₀.block (q₀.off + l.off) = some v := by
  have ⟨h1, h2⟩ := accept_check ha
  have ⟨h3, h4, h5⟩ := enter_enters he hf hargs hK hh hb hl (entryKind_not_cell shared)
  have g1 := (h3.good (F := F₀) (vals := vals₀) (rest := B.ops) (next := B.next) h2
    (fun e => h4 (by rw [e]; rfl))).remembers hg (h5 v hold)
  have g2 := steps_sound h1 hs (accept_sound ha hB g1)
  have h6 := claim_right g2 hq hr
  have hat := claim_place g2 hq
  obtain ⟨x, hx, hxb, hxo, _⟩ := enter_arg he hb
  rw [hh] at hx
  cases hx
  rw [hxb, hxo] at hat
  have hk : vals g = vals₀ g := (leaves_steps hkeep hs (hkeep B (List.mem_of_getElem? hB))).2
  rw [hk, hg] at h6
  cases h6
  exact ⟨rfl, by
    have := read_value hr
    rw [hat.1, hat.2] at this
    exact this⟩

end Invariants.Flow
