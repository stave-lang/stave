import Threads.Lend

open Model

namespace Threads

section Scope

inductive Parent where
  | done
  | start (muts refs : Part) (body : Part → Part → Thread) (k : Parent)
  | join (i : Nat) (k : Parent)
  | read (p : Ptr) (k : Nat → Parent)
  | write (p : Ptr) (v : Nat) (k : Parent)
  | free (p : Ptr) (k : Parent)

inductive PMove : Mem → Parent → Pool → Mem → Parent → Pool → Prop
  | start {m m₁ m₂ : Mem} {ts : Pool} {muts refs own seen body k} : lend .reserved muts m = some (own, m₁) →
      lend .frozen refs m₁ = some (seen, m₂) → PMove m (.start muts refs body k) ts m₂ k (ts ++ [body own seen])
  | join {m : Mem} {ts : Pool} {i k} : ts[i]? = some .done → PMove m (.join i k) ts m k ts
  | read {m m' : Mem} {ts p k v} : m.read p = some (v, m') → PMove m (.read p k) ts m' (k v) ts
  | write {m m' : Mem} {ts p v k} : m.write p v = some m' → PMove m (.write p v k) ts m' k ts
  | free {m m' : Mem} {ts p k} : m.free p = some m' → PMove m (.free p k) ts m' k ts

inductive STurn : Mem → Parent → Pool → Mem → Parent → Pool → Prop
  | child {m ts m' ts' k} : Turn m ts m' ts' → STurn m k ts m' k ts'
  | parent {m k ts m' k' ts'} : PMove m k ts m' k' ts' → STurn m k ts m' k' ts'

inductive STurns : Mem → Parent → Pool → Mem → Parent → Pool → Prop
  | refl {m k ts} : STurns m k ts m k ts
  | step {m k ts m₁ k₁ ts₁ m₂ k₂ ts₂} : STurns m k ts m₁ k₁ ts₁ → STurn m₁ k₁ ts₁ m₂ k₂ ts₂ → STurns m k ts m₂ k₂ ts₂

def gone (f : Vals) (b' : Nat) : Vals := fun b o => if b = b' then none else f b o

def Region.inPart (r : Region) (P : Part) : Prop := ∀ b o, r.holds b o → P.has ⟨b, o, r.tag⟩

structure Lendable (home : Part) (ls : List Lease) (muts refs : Part) : Prop where
  inside : ∀ r ∈ muts ++ refs, r.inPart home
  apart : muts.Pairwise Region.apart
  aside : ∀ r ∈ muts, ∀ s ∈ refs, r.apart s
  unlent : ∀ r ∈ muts, ∀ s ∈ owned ls ++ viewed ls, r.apart s
  unowned : ∀ r ∈ refs, ∀ s ∈ owned ls, r.apart s

def Waits : Parent → Part → List Lease → Vals → Prop
  | .done, _, _, _ => True
  | .start muts refs body k, home, ls, f => Lendable home ls muts refs ∧ ∀ n n',
      Stays ⟨relabel n muts, relabel n' refs⟩ (body (relabel n muts) (relabel n' refs)) f ∧
      Waits k home (ls ++ [⟨relabel n muts, relabel n' refs⟩]) (solo (body (relabel n muts) (relabel n' refs)) f)
  | .join i k, home, ls, f => i < ls.length ∧ Waits k home (ls.set i ⟨[], []⟩) f
  | .read p k, home, ls, f => home.has p ∧ ¬ (owned ls).holds p.block p.off ∧ ∃ v, f p.block p.off = some v ∧ Waits (k v) home ls f
  | .write p v k, home, ls, f => home.has p ∧ ¬ (owned ls).holds p.block p.off ∧ ¬ (viewed ls).holds p.block p.off ∧
      Waits k home ls (put f p v)
  | .free p k, home, ls, f => (p.off = 0 ∧ p.tag.length = 1 ∧ ∃ r ∈ home, r.block = p.block ∧ r.tag = p.tag) ∧
      (∀ r ∈ owned ls ++ viewed ls, r.block ≠ p.block) ∧ Waits k (home.filter (·.block ≠ p.block)) ls (gone f p.block)

def serial : Parent → Nat → Vals → Vals
  | .done, _, f => f
  | .start muts refs body k, n, f =>
      serial k (n + muts.length + refs.length) (solo (body (relabel n muts) (relabel (n + muts.length) refs)) f)
  | .join _ k, n, f => serial k n f
  | .read p k, n, f => match f p.block p.off with
    | some v => serial (k v) n f
    | none => f
  | .write p v k, n, f => serial k n (put f p v)
  | .free p k, n, f => serial k n (gone f p.block)

def pnext : Parent → Option (Ptr × Kind)
  | .read p _ => some (p, .read)
  | .write p _ _ => some (p, .write)
  | _ => none

structure Home (m : Mem) (home : Part) : Prop where
  fresh : m.Fresh
  ready : ∀ r ∈ home, r.Ready m
  apart : home.Pairwise Region.apart
  whole : ∀ r ∈ home, r.tag.length = 1 → r.off = 0 ∧ extent m r.block = some r.len

structure Scoped (m : Mem) (k : Parent) (ts : Pool) (home : Part) (ls : List Lease) (f : Vals) : Prop where
  base : Home m home
  split : Split m ts ls
  under : ∀ r ∈ owned ls ++ viewed ls, ∀ h ∈ home, ∀ b o, r.holds b o → h.holds b o → Above h.tag r.tag
  same : ∀ b o, ¬ (owned ls).holds b o → f b o = m.valAt b o
  lent : ∀ (i : Nat) (t : Thread) (l : Lease), ts[i]? = some t → ls[i]? = some l → ∀ b o, l.own.holds b o → f b o = solo t m.valAt b o
  waits : Waits k home ls f

theorem Home.touch_read {m m' : Mem} {home : Part} (h : Home m home) {p : Ptr} {v : Nat} (hm : m.read p = some (v, m'))
    (ht : ∀ r ∈ home, r.holds p.block p.off → Above r.tag p.tag) : Home m' home :=
  ⟨h.fresh.read hm, fun r hr => ready_read (h.ready r hr) hm (ht r hr), h.apart,
    fun r hr hl => ⟨(h.whole r hr hl).1, (extent_read hm).trans (h.whole r hr hl).2⟩⟩

theorem Home.touch_write {m m' : Mem} {home : Part} (h : Home m home) {p : Ptr} {v : Nat} (hm : m.write p v = some m')
    (ht : ∀ r ∈ home, r.holds p.block p.off → Above r.tag p.tag) : Home m' home :=
  ⟨h.fresh.write hm, fun r hr => ready_write (h.ready r hr) hm (ht r hr), h.apart,
    fun r hr hl => ⟨(h.whole r hr hl).1, (extent_write hm).trans (h.whole r hr hl).2⟩⟩

theorem Home.only {m : Mem} {home : Part} (h : Home m home) {p : Ptr} (hp : home.has p) :
    ∀ r ∈ home, r.holds p.block p.off → Above r.tag p.tag := by
  intro r hr hh
  obtain ⟨s, hs, hp⟩ := hp
  rw [apart_same h.apart hr hs hh hp.holds, hp.2.1]
  exact Above.refl _

theorem turn_touches {m m' : Mem} {ts ts' : Pool} {ls : List Lease} (h : Split m ts ls) (hr : Turn m ts m' ts') :
    ∃ p, (∃ r ∈ owned ls ++ viewed ls, r.has p) ∧ ((∃ v, m.read p = some (v, m')) ∨ ∃ v, m.write p v = some m') := by
  cases hr with
  | go ht hm =>
    obtain ⟨l, hl, hs⟩ := h.lease_at ht
    have hin : ∀ {p : Ptr}, l.own.has p ∨ l.seen.has p → ∃ r ∈ owned ls ++ viewed ls, r.has p := by
      intro p hp
      exact part_append.mpr (lease_has hl hp)
    cases hm with
    | read hm => exact ⟨_, hin hs.1, .inl ⟨_, hm⟩⟩
    | write hm => exact ⟨_, hin (.inl hs.1), .inr ⟨_, hm⟩⟩

theorem not_owned {ls : List Lease} {b o : Nat} (h : ¬ (owned ls).holds b o) : ∀ l ∈ ls, ¬ l.own.holds b o :=
  fun _ hl hh => h (owned_holds hl hh)

theorem Scoped.child {m m' : Mem} {k : Parent} {ts ts' : Pool} {home : Part} {ls : List Lease} {f : Vals} (h : Scoped m k ts home ls f)
    (hr : Turn m ts m' ts') : Scoped m' k ts' home ls f := by
  obtain ⟨p, ⟨r, hr₀, hp⟩, hm⟩ := turn_touches h.split hr
  have ht : ∀ s ∈ home, s.holds p.block p.off → Above s.tag p.tag := fun s hs hh => by
    rw [hp.2.1]; exact h.under r hr₀ s hs _ _ hp.holds hh
  have hsplit := h.split.turn hr
  refine ⟨?_, hsplit, h.under, fun b o hn => (h.same b o hn).trans (turn_aside h.split hr (not_owned hn)).symm, ?_, h.waits⟩
  · rcases hm with ⟨v, hm⟩ | ⟨v, hm⟩
    · exact h.base.touch_read hm ht
    · exact h.base.touch_write hm ht
  · intro i t l hi hl b o hh
    obtain ⟨u, hu⟩ := partner (h.split.len.symm.trans hsplit.len) hi
    exact (h.lent i u l hu hl b o hh).trans (solo_turn h.split hr hu hi hl hh).symm

theorem split_of_vals {m m' : Mem} {ts : Pool} {ls : List Lease} (h : Split m ts ls) (hs : Stock m' (owned ls) (viewed ls))
    (hv : ∀ b o, (owned ls).holds b o ∨ (viewed ls).holds b o → m'.valAt b o = m.valAt b o) : Split m' ts ls :=
  ⟨h.len, fun i t l ht hl => stays_agree (h.stays i t l ht hl)
    (fun b o hh => (hv b o (hh.imp (owned_holds (mem_of_at hl)) (viewed_holds (mem_of_at hl)))).symm), hs⟩

theorem solo_kept {m m' : Mem} {ts : Pool} {ls : List Lease} (h : Split m ts ls)
    (hv : ∀ b o, (owned ls).holds b o ∨ (viewed ls).holds b o → m'.valAt b o = m.valAt b o) {i : Nat} {t : Thread} {l : Lease}
    (ht : ts[i]? = some t) (hl : ls[i]? = some l) {b o : Nat} (hh : l.own.holds b o) : solo t m'.valAt b o = solo t m.valAt b o :=
  (solo_agree (h.stays i t l ht hl) (fun b o hh => (hv b o (hh.imp (owned_holds (mem_of_at hl)) (viewed_holds (mem_of_at hl)))).symm)
    b o (.inl hh)).symm

theorem Scoped.read {m m' : Mem} {p : Ptr} {k : Nat → Parent} {ts : Pool} {home : Part} {ls : List Lease} {f : Vals} {v : Nat}
    (h : Scoped m (.read p k) ts home ls f) (hm : m.read p = some (v, m')) : Scoped m' (k v) ts home ls f ∧ f p.block p.off = some v := by
  obtain ⟨hp, hn, v', hv, hk⟩ := h.waits
  have hfv : f p.block p.off = some v := (h.same _ _ hn).trans (read_gives hm)
  rw [hfv] at hv; cases hv
  have hst := h.split.stock.touch_read hm (fun r hr hh => absurd ⟨r, hr, hh⟩ hn)
  refine ⟨⟨h.base.touch_read hm (h.base.only hp), split_of_vals h.split hst (fun b o _ => by rw [read_vals hm]), h.under, ?_, ?_, hk⟩, hfv⟩
  · intro b o hn; rw [read_vals hm]; exact h.same b o hn
  · intro i t l ht hl b o hh; rw [read_vals hm]; exact h.lent i t l ht hl b o hh

theorem Scoped.write {m m' : Mem} {p : Ptr} {v : Nat} {k : Parent} {ts : Pool} {home : Part} {ls : List Lease} {f : Vals}
    (h : Scoped m (.write p v k) ts home ls f) (hm : m.write p v = some m') : Scoped m' k ts home ls (put f p v) := by
  obtain ⟨hp, hn, hn', hk⟩ := h.waits
  have hst := h.split.stock.touch_write hm (fun r hr hh => absurd ⟨r, hr, hh⟩ hn) hn'
  have hoff : ∀ b o, (owned ls).holds b o ∨ (viewed ls).holds b o → ¬ (b = p.block ∧ o = p.off) := by
    rintro b o hh ⟨rfl, rfl⟩
    exact hh.elim hn hn'
  have hv : ∀ b o, (owned ls).holds b o ∨ (viewed ls).holds b o → m'.valAt b o = m.valAt b o := by
    intro b o hh; rw [write_vals hm]; exact put_other (hoff b o hh)
  refine ⟨h.base.touch_write hm (h.base.only hp), split_of_vals h.split hst hv, h.under, ?_, ?_, hk⟩
  · intro b o hn''
    rw [write_vals hm]
    unfold put
    split
    · rfl
    · exact h.same b o hn''
  · intro i t l ht hl b o hh
    rw [solo_kept h.split hv ht hl hh, put_other (hoff b o (.inl (owned_holds (mem_of_at hl) hh)))]
    exact h.lent i t l ht hl b o hh

theorem flatten_set_sublist {α : Type} : ∀ {L : List (List α)} {i : Nat}, ((L.set i []).flatten).Sublist L.flatten
  | [], _ => List.Sublist.refl _
  | a :: L, 0 => by simp only [List.set_cons_zero, List.flatten_cons, List.nil_append]; exact List.sublist_append_right _ _
  | a :: L, i + 1 => by
    simp only [List.set_cons_succ, List.flatten_cons]
    exact (List.Sublist.refl a).append flatten_set_sublist

theorem owned_set {ls : List Lease} {i : Nat} : (owned (ls.set i ⟨[], []⟩)).Sublist (owned ls) := by
  unfold owned
  rw [List.map_set]
  exact flatten_set_sublist

theorem viewed_set {ls : List Lease} {i : Nat} : (viewed (ls.set i ⟨[], []⟩)).Sublist (viewed ls) := by
  unfold viewed
  rw [List.map_set]
  exact flatten_set_sublist

theorem Stock.fewer {m : Mem} {mine shared mine' shared' : Part} (h : Stock m mine shared) (h1 : mine'.Sublist mine)
    (h2 : shared'.Sublist shared) : Stock m mine' shared' :=
  ⟨fun r hr => h.ready r (h1.subset hr), fun r hr => h.shown r (h2.subset hr), h.apart.sublist h1,
    fun r hr s hs => h.aside r (h1.subset hr) s (h2.subset hs)⟩

theorem Scoped.join {m : Mem} {i : Nat} {k : Parent} {ts : Pool} {home : Part} {ls : List Lease} {f : Vals}
    (h : Scoped m (.join i k) ts home ls f) (hd : ts[i]? = some .done) : Scoped m k ts home (ls.set i ⟨[], []⟩) f := by
  obtain ⟨hlt, hk⟩ := h.waits
  have hat : ls[i]? = some ls[i] := List.getElem?_eq_getElem hlt
  refine ⟨h.base, ⟨by simp [h.split.len], ?_, h.split.stock.fewer owned_set viewed_set⟩, ?_, ?_, ?_, hk⟩
  · intro j t l ht hl
    rcases set_at hat hl with ⟨rfl, rfl⟩ | ⟨_, hl⟩
    · rw [hd] at ht; cases ht; trivial
    · exact h.split.stays j t l ht hl
  · intro r hr
    exact h.under r ((List.mem_append.mp hr).elim (fun g => List.mem_append_left _ (owned_set.subset g))
      (fun g => List.mem_append_right _ (viewed_set.subset g)))
  · intro b o hn
    by_cases hx : (owned ls).holds b o
    · obtain ⟨r, hr, hh⟩ := hx
      obtain ⟨l, hl, hr⟩ := mem_owned.mp hr
      obtain ⟨j, hj⟩ := at_of_mem hl
      by_cases e : j = i
      · subst e
        exact h.lent j .done l hd hj b o ⟨r, hr, hh⟩
      · exact absurd (owned_holds (mem_of_at ((set_at_other e).trans hj)) ⟨r, hr, hh⟩) hn
    · exact h.same b o hx
  · intro j t l ht hl b o hh
    rcases set_at hat hl with ⟨rfl, rfl⟩ | ⟨_, hl⟩
    · obtain ⟨_, hr, _⟩ := hh; cases hr
    · exact h.lent j t l ht hl b o hh

theorem gone_other {f : Vals} {b' b o : Nat} (h : b ≠ b') : gone f b' b o = f b o := ite_eq_right h

theorem ready_slots {m m' : Mem} {r : Region} (h : r.Ready m) (he : ∀ b o, r.holds b o → m'.slotAt b o = m.slotAt b o) : r.Ready m' :=
  fun b o hh => (h b o hh).of_slot (he b o hh)

theorem shown_slots {m m' : Mem} {r : Region} (h : r.Shown m) (he : ∀ b o, r.holds b o → m'.slotAt b o = m.slotAt b o) : r.Shown m' := by
  intro b o hh
  rw [he b o hh]
  exact h b o hh

theorem Scoped.free {m m' : Mem} {p : Ptr} {k : Parent} {ts : Pool} {home : Part} {ls : List Lease} {f : Vals}
    (h : Scoped m (.free p k) ts home ls f) (hm : m.free p = some m') :
    Scoped m' k ts (home.filter (·.block ≠ p.block)) ls (gone f p.block) := by
  obtain ⟨_, hn, hk⟩ := h.waits
  have hslot : ∀ {r : Region}, r.block ≠ p.block → ∀ b o, r.holds b o → m'.slotAt b o = m.slotAt b o := by
    rintro r hne b o ⟨rfl, _⟩
    exact Mem.free_other hm hne
  have hfil : ∀ {r : Region}, r ∈ home.filter (·.block ≠ p.block) → r ∈ home ∧ r.block ≠ p.block := by
    intro r hr
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hr
    exact ⟨h1, of_decide_eq_true h2⟩
  have hfar : ∀ b o, (owned ls).holds b o ∨ (viewed ls).holds b o → b ≠ p.block := by
    rintro b o (⟨r, hr, rfl, _⟩ | ⟨r, hr, rfl, _⟩)
    · exact hn r (List.mem_append_left _ hr)
    · exact hn r (List.mem_append_right _ hr)
  have hv : ∀ b o, (owned ls).holds b o ∨ (viewed ls).holds b o → m'.valAt b o = m.valAt b o := by
    intro b o hh
    unfold Mem.valAt
    rw [Mem.free_other hm (hfar b o hh)]
  have hst : Stock m' (owned ls) (viewed ls) :=
    ⟨fun r hr => ready_slots (h.split.stock.ready r hr) (hslot (hn r (List.mem_append_left _ hr))),
      fun r hr => shown_slots (h.split.stock.shown r hr) (hslot (hn r (List.mem_append_right _ hr))), h.split.stock.apart, h.split.stock.aside⟩
  refine ⟨⟨h.base.fresh.free hm, fun r hr => ready_slots (h.base.ready r (hfil hr).1) (hslot (hfil hr).2),
      h.base.apart.sublist List.filter_sublist, fun r hr hl => ?_⟩, split_of_vals h.split hst hv,
    fun r hr s hs => h.under r hr s (hfil hs).1, ?_, ?_, hk⟩
  · obtain ⟨h1, h2⟩ := h.base.whole r (hfil hr).1 hl
    exact ⟨h1, (extent_free hm (hfil hr).2).trans h2⟩
  · intro b o hno
    by_cases e : b = p.block
    · subst e
      simp [gone, Mem.valAt, Mem.free_gone hm]
    · rw [gone_other e, h.same b o hno]
      unfold Mem.valAt
      rw [Mem.free_other hm e]
  · intro i t l ht hl b o hh
    rw [gone_other (hfar b o (.inl (owned_holds (mem_of_at hl) hh))), solo_kept h.split hv ht hl hh]
    exact h.lent i t l ht hl b o hh

theorem owned_append {ls ls' : List Lease} : owned (ls ++ ls') = owned ls ++ owned ls' := by simp [owned]

theorem viewed_append {ls ls' : List Lease} : viewed (ls ++ ls') = viewed ls ++ viewed ls' := by simp [viewed]

theorem owned_one {l : Lease} : owned [l] = l.own := by simp [owned]

theorem viewed_one {l : Lease} : viewed [l] = l.seen := by simp [viewed]

theorem append_at {α : Type} {l : List α} {a b : α} {i : Nat} (h : (l ++ [a])[i]? = some b) : l[i]? = some b ∨ (i = l.length ∧ b = a) := by
  rcases Nat.lt_trichotomy i l.length with g | g | g
  · rw [List.getElem?_append_left g] at h; exact .inl h
  · subst g; rw [List.getElem?_append_right (Nat.le_refl _)] at h
    simp at h; exact .inr ⟨rfl, h.symm⟩
  · rw [List.getElem?_append_right (Nat.le_of_lt g), List.getElem?_eq_none (by simp; omega)] at h
    cases h

theorem Scoped.start {m m₁ m₂ : Mem} {muts refs own seen : Part} {body : Part → Part → Thread} {k : Parent} {ts : Pool} {home : Part}
    {ls : List Lease} {f : Vals} (h : Scoped m (.start muts refs body k) ts home ls f) (hm₁ : lend .reserved muts m = some (own, m₁))
    (hm₂ : lend .frozen refs m₁ = some (seen, m₂)) :
    own = relabel m.next muts ∧ seen = relabel (m.next + muts.length) refs ∧ m₂.next = m.next + muts.length + refs.length ∧
      Scoped m₂ k (ts ++ [body own seen]) home (ls ++ [⟨own, seen⟩]) (solo (body own seen) f) := by
  obtain ⟨hl, hk⟩ := h.waits
  have hready : ∀ r ∈ muts ++ refs, r.Ready m := by
    intro r hr b o hh
    obtain ⟨s, hs, hp⟩ := hl.inside r hr b o hh
    have := h.base.ready s hs b o hp.holds
    rwa [← hp.2.1] at this
  obtain ⟨x₁, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := lend_works (q := .reserved) rfl h.base.fresh
    (fun r hr => hready r (List.mem_append_left _ hr))
  rw [a1] at hm₁; cases hm₁
  obtain ⟨x₂, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := lend_works (q := .frozen) (P := refs) rfl a2
    (fun r hr b o hh => a6 b o _ (hready r (List.mem_append_right _ hr) b o hh))
  rw [b1] at hm₂; cases hm₂
  rw [a3] at b3 b9 ⊢
  refine ⟨rfl, rfl, b3, ?_⟩
  obtain ⟨hs, hk⟩ := hk m.next (m.next + muts.length)
  have hval : m₂.valAt = m.valAt := b4.trans a4
  have hst := h.split.stock
  have hback : ∀ {r : Region} {n : Nat} {P : Part}, r ∈ relabel n P → ∃ s ∈ P, Above s.tag r.tag ∧ ∀ b o, r.holds b o → s.holds b o := by
    intro r n P hr
    obtain ⟨s, hs, ha, hh⟩ := relabel_mem hr
    exact ⟨s, hs, ha, fun b o => (hh b o).mp⟩
  have hfar : ∀ b o, (Part.holds (relabel m.next muts) b o ∨ Part.holds (relabel (m.next + muts.length) refs) b o) → ¬ (owned ls).holds b o := by
    rintro b o (⟨r, hr, hh⟩ | ⟨r, hr, hh⟩) ⟨s, hs, hh'⟩
    · obtain ⟨r', hr', _, hw⟩ := hback hr
      exact hl.unlent r' hr' s (List.mem_append_left _ hs) b o (hw b o hh) hh'
    · obtain ⟨r', hr', _, hw⟩ := hback hr
      exact hl.unowned r' hr' s hs b o (hw b o hh) hh'
  have hsm : Stays ⟨relabel m.next muts, relabel (m.next + muts.length) refs⟩ (body (relabel m.next muts) (relabel (m.next + muts.length) refs)) m₂.valAt := by
    rw [hval]
    exact stays_agree hs (fun b o hh => h.same b o (hfar b o hh))
  have hstock : Stock m₂ (owned (ls ++ [⟨relabel m.next muts, relabel (m.next + muts.length) refs⟩]))
      (viewed (ls ++ [⟨relabel m.next muts, relabel (m.next + muts.length) refs⟩])) := by
    rw [owned_append, viewed_append, owned_one, viewed_one]
    refine ⟨?_, ?_, List.pairwise_append.mpr ⟨hst.apart, relabel_apart hl.apart, ?_⟩, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact fun b o hh => b6 b o _ (a6 b o _ (hst.ready r hr b o hh))
      · exact fun b o hh => b6 b o _ (a8 rfl r hr b o hh)
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact b7 _ (a7 _ (hst.shown r hr))
      · exact b9 r hr
    · intro r hr s hs b o hh hh'
      obtain ⟨s', hs', _, hw⟩ := hback hs
      exact hl.unlent s' hs' r (List.mem_append_left _ hr) b o (hw b o hh') hh
    · intro r hr s hs b o hh hh'
      rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hs with hs | hs
      · exact hst.aside r hr s hs b o hh hh'
      · obtain ⟨s', hs', _, hw⟩ := hback hs
        exact hl.unowned s' hs' r hr b o (hw b o hh') hh
      · obtain ⟨r', hr', _, hw⟩ := hback hr
        exact hl.unlent r' hr' s (List.mem_append_right _ hs) b o (hw b o hh) hh'
      · obtain ⟨r', hr', _, hw⟩ := hback hr
        obtain ⟨s', hs', _, hw'⟩ := hback hs
        exact hl.aside r' hr' s' hs' b o (hw b o hh) (hw' b o hh')
  refine ⟨⟨b2, fun r hr b o hh => b6 b o _ (a6 b o _ (h.base.ready r hr b o hh)), h.base.apart, fun r hr hr' => ?_⟩,
    ⟨by simp [h.split.len], ?_, hstock⟩, ?_, ?_, ?_, hk⟩
  · obtain ⟨h1, h2⟩ := h.base.whole r hr hr'
    exact ⟨h1, ((b5 _).trans (a5 _)).trans h2⟩
  · intro i t l ht hl'
    rcases append_at ht with ht | ⟨rfl, rfl⟩ <;> rcases append_at hl' with hl' | ⟨e, rfl⟩
    · rw [hval]; exact h.split.stays i t l ht hl'
    · have := (List.getElem?_eq_some_iff.mp ht).1
      rw [e, h.split.len] at this; omega
    · have := (List.getElem?_eq_some_iff.mp hl').1
      rw [h.split.len] at this; omega
    · exact hsm
  · intro r hr s hs b o hh hh'
    rw [owned_append, viewed_append, owned_one, viewed_one] at hr
    have hnew : ∀ {n : Nat} {P : Part}, (∀ x ∈ P, x ∈ muts ++ refs) → r ∈ relabel n P → Above s.tag r.tag := by
      intro n P hP hr
      obtain ⟨r', hr', ha, hw⟩ := hback hr
      obtain ⟨x, hx, hp⟩ := hl.inside r' (hP r' hr') b o (hw b o hh)
      rw [apart_same h.base.apart hs hx hh' hp.holds, ← hp.2.1]
      exact ha
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hr with hr | hr
    · exact h.under r (List.mem_append_left _ hr) s hs b o hh hh'
    · exact hnew (fun x hx => List.mem_append_left _ hx) hr
    · exact h.under r (List.mem_append_right _ hr) s hs b o hh hh'
    · exact hnew (fun x hx => List.mem_append_right _ hx) hr
  · intro b o hn
    rw [owned_append, owned_one] at hn
    have hn₁ : ¬ (owned ls).holds b o := fun ⟨r, hr, hh⟩ => hn ⟨r, List.mem_append_left _ hr, hh⟩
    have hn₂ : ¬ Part.holds (relabel m.next muts) b o := fun ⟨r, hr, hh⟩ => hn ⟨r, List.mem_append_right _ hr, hh⟩
    rw [solo_aside (l := ⟨relabel m.next muts, relabel (m.next + muts.length) refs⟩) hn₂ hs, hval]
    exact h.same b o hn₁
  · intro i t l ht hl' b o hh
    rcases append_at ht with ht | ⟨rfl, rfl⟩ <;> rcases append_at hl' with hl' | ⟨e, rfl⟩
    · have hno : ¬ Part.holds (relabel m.next muts) b o := fun hx => hfar b o (.inl hx) (owned_holds (mem_of_at hl') hh)
      rw [solo_aside (l := ⟨relabel m.next muts, relabel (m.next + muts.length) refs⟩) hno hs, hval]
      exact h.lent i t l ht hl' b o hh
    · have := (List.getElem?_eq_some_iff.mp ht).1
      rw [e, h.split.len] at this; omega
    · have := (List.getElem?_eq_some_iff.mp hl').1
      rw [h.split.len] at this; omega
    · rw [hval]
      exact solo_agree hs (fun b o hh => h.same b o (hfar b o hh)) b o (.inl hh)

theorem Scoped.turn {m m' : Mem} {k k' : Parent} {ts ts' : Pool} {home : Part} {ls : List Lease} {f : Vals} (h : Scoped m k ts home ls f)
    (hr : STurn m k ts m' k' ts') : ∃ home' ls' f', Scoped m' k' ts' home' ls' f' ∧ serial k' m'.next f' = serial k m.next f := by
  cases hr with
  | child ht =>
    refine ⟨home, ls, f, h.child ht, ?_⟩
    obtain ⟨p, _, hm⟩ := turn_touches h.split ht
    rcases hm with ⟨v, hm⟩ | ⟨v, hm⟩
    · rw [next_read hm]
    · rw [next_write hm]
  | parent hp =>
    cases hp with
    | start h1 h2 =>
      obtain ⟨rfl, rfl, h3, h4⟩ := h.start h1 h2
      exact ⟨_, _, _, h4, by rw [h3]; rfl⟩
    | join hd => exact ⟨_, _, _, h.join hd, rfl⟩
    | read hm =>
      obtain ⟨h1, h2⟩ := h.read hm
      exact ⟨_, _, _, h1, by rw [next_read hm]; simp only [serial, h2]⟩
    | write hm => exact ⟨_, _, _, h.write hm, by rw [next_write hm]; rfl⟩
    | free hm => exact ⟨_, _, _, h.free hm, by rw [next_free hm]; rfl⟩

theorem scoped_from {m m' : Mem} {k k' : Parent} {ts' : Pool} {home : Part} (h : Home m home) (hw : Waits k home [] m.valAt)
    (hr : STurns m k [] m' k' ts') : ∃ home' ls' f', Scoped m' k' ts' home' ls' f' ∧ serial k' m'.next f' = serial k m.next m.valAt := by
  have h₀ : Scoped m k [] home [] m.valAt := by
    refine ⟨h, ⟨rfl, ?_, ⟨?_, ?_, List.Pairwise.nil, ?_⟩⟩, ?_, fun _ _ _ => rfl, ?_, hw⟩
    · intro _ _ _ ht; cases ht
    · intro _ hr; cases hr
    · intro _ hr; cases hr
    · intro _ hr; cases hr
    · intro _ hr; cases hr
    · intro _ _ _ ht; cases ht
  generalize hts : ([] : Pool) = ts at hr h₀
  clear hts
  induction hr with
  | refl => exact ⟨_, _, _, h₀, rfl⟩
  | step _ hs ih =>
    obtain ⟨_, _, _, h1, h2⟩ := ih
    obtain ⟨_, _, _, h3, h4⟩ := h1.turn hs
    exact ⟨_, _, _, h3, h4.trans h2⟩

theorem scope_never_races {m m' : Mem} {k k' : Parent} {ts' : Pool} {home : Part} (h : Home m home) (hw : Waits k home [] m.valAt)
    (hr : STurns m k [] m' k' ts') : ¬ Racy ts' ∧ ∀ (i : Nat) (t : Thread) (q : Ptr) (l : Kind), ts'[i]? = some t → next t = some (q, l) →
      (∀ p c, pnext k' = some (p, c) → p.block = q.block → p.off = q.off → c = .read ∧ l = .read) ∧
      (∀ p c, k' = .free p c → p.block ≠ q.block) := by
  obtain ⟨home', ls, f, h', _⟩ := scoped_from h hw hr
  refine ⟨h'.split.quiet, fun i t q l ht hq => ?_⟩
  obtain ⟨a, ha, hs⟩ := h'.split.lease_at ht
  have hu := stays_next hs hq
  refine ⟨fun p c hp hb ho => ?_, fun p c hf => ?_⟩
  · cases k' with
    | read _ _ =>
      cases hp
      rcases hu with hu | ⟨_, rfl⟩
      · exact absurd (by rw [hb, ho]; exact owned_holds (mem_of_at ha) hu.holds) h'.waits.2.1
      · exact ⟨rfl, rfl⟩
    | write _ _ _ =>
      cases hp
      rcases hu with hu | ⟨hu, _⟩
      · exact absurd (by rw [hb, ho]; exact owned_holds (mem_of_at ha) hu.holds) h'.waits.2.1
      · exact absurd (by rw [hb, ho]; exact viewed_holds (mem_of_at ha) hu.holds) h'.waits.2.2.1
    | _ => cases hp
  · subst hf
    have hn := h'.waits.2.1
    rcases hu with hu | ⟨hu, _⟩
    · obtain ⟨r, hr, hp⟩ := owned_has (mem_of_at ha) hu
      rw [hp.1]; exact (hn r (List.mem_append_left _ hr)).symm
    · obtain ⟨r, hr, hp⟩ := viewed_has (mem_of_at ha) hu
      rw [hp.1]; exact (hn r (List.mem_append_right _ hr)).symm

theorem Scoped.goes {m : Mem} {k : Parent} {ts : Pool} {home : Part} {ls : List Lease} {f : Vals} (h : Scoped m k ts home ls f)
    (hn : k ≠ .done) (hj : ∀ i k', k = .join i k' → ts[i]? = some .done) : ∃ m' k' ts', PMove m k ts m' k' ts' := by
  cases k with
  | done => exact absurd rfl hn
  | join i k => exact ⟨_, _, _, .join (hj i k rfl)⟩
  | start muts refs body k =>
    obtain ⟨hl, _⟩ := h.waits
    have hready : ∀ r ∈ muts ++ refs, r.Ready m := by
      intro r hr b o hh
      obtain ⟨s, hs, hp⟩ := hl.inside r hr b o hh
      have := h.base.ready s hs b o hp.holds
      rwa [← hp.2.1] at this
    obtain ⟨m₁, a1, a2, _, _, _, a6, _⟩ := lend_works (q := .reserved) rfl h.base.fresh
      (fun r hr => hready r (List.mem_append_left _ hr))
    obtain ⟨m₂, b1, _⟩ := lend_works (q := .frozen) (P := refs) rfl a2
      (fun r hr b o hh => a6 b o _ (hready r (List.mem_append_right _ hr) b o hh))
    exact ⟨_, _, _, .start a1 b1⟩
  | read p k =>
    obtain ⟨⟨r, hr, hp⟩, hn, v, hv, _⟩ := h.waits
    obtain ⟨m', hm⟩ := ready_reads (h.base.ready r hr) hp ((h.same _ _ hn).symm.trans hv)
    exact ⟨_, _, _, .read hm⟩
  | write p v k =>
    obtain ⟨⟨r, hr, hp⟩, _⟩ := h.waits
    obtain ⟨m', hm⟩ := ready_writes (h.base.ready r hr) hp v
    exact ⟨_, _, _, .write hm⟩
  | free p k =>
    obtain ⟨⟨h0, h1, r, hr, hb, ht⟩, _⟩ := h.waits
    obtain ⟨h2, h3⟩ := h.base.whole r hr (by rw [ht]; exact h1)
    rw [hb] at h3
    obtain ⟨m', hm⟩ := free_works h0 h1 h3 (fun o ho => by
      have := h.base.ready r hr p.block o ⟨hb, by omega, by omega⟩
      rwa [ht] at this)
    exact ⟨_, _, _, .free hm⟩

theorem scope_never_fails {m m' : Mem} {k k' : Parent} {ts' : Pool} {home : Part} (h : Home m home) (hw : Waits k home [] m.valAt)
    (hr : STurns m k [] m' k' ts') :
    (∀ (i : Nat) (t : Thread), ts'[i]? = some t → t ≠ .done → ∃ t' m'', Move i t m' t' m'') ∧
      (k' ≠ .done → (∀ i c, k' = .join i c → ts'[i]? = some .done) → ∃ m'' k'' ts'', PMove m' k' ts' m'' k'' ts'') := by
  obtain ⟨home', ls, f, h', _⟩ := scoped_from h hw hr
  exact ⟨fun i t ht hn => h'.split.goes ht hn, h'.goes⟩

theorem scope_never_stuck {m m' : Mem} {k k' : Parent} {ts' : Pool} {home : Part} (h : Home m home) (hw : Waits k home [] m.valAt)
    (hr : STurns m k [] m' k' ts') (hn : k' ≠ .done ∨ ∃ t ∈ ts', t ≠ .done) : ∃ m'' k'' ts'', STurn m' k' ts' m'' k'' ts'' := by
  obtain ⟨home', ls, f, h', _⟩ := scoped_from h hw hr
  have hchild : ∀ {i : Nat} {t : Thread}, ts'[i]? = some t → t ≠ .done → ∃ m'' k'' ts'', STurn m' k' ts' m'' k'' ts'' := by
    intro i t ht hd
    obtain ⟨t', m'', hm⟩ := h'.split.goes ht hd
    exact ⟨_, _, _, .child (.go ht hm)⟩
  by_cases hk : k' = .done
  · obtain ⟨t, ht, hd⟩ := hn.resolve_left (fun g => g hk)
    obtain ⟨i, hi⟩ := at_of_mem ht
    exact hchild hi hd
  · by_cases hj : ∀ i c, k' = .join i c → ts'[i]? = some .done
    · obtain ⟨_, _, _, hp⟩ := h'.goes hk hj
      exact ⟨_, _, _, .parent hp⟩
    · obtain ⟨i, hj⟩ := Classical.not_forall.mp hj
      obtain ⟨c, hj⟩ := Classical.not_forall.mp hj
      obtain ⟨e, hj⟩ := Classical.not_imp.mp hj
      subst e
      have hlt := h'.waits.1
      rw [h'.split.len] at hlt
      have hat := List.getElem?_eq_getElem hlt
      exact hchild hat (fun g => hj (fun _ => by rw [hat, g]))

theorem scope_is_serial {m m' : Mem} {k : Parent} {ts' : Pool} {home : Part} (h : Home m home) (hw : Waits k home [] m.valAt)
    (hr : STurns m k [] m' .done ts') (hf : Finished ts') : m'.valAt = serial k m.next m.valAt := by
  obtain ⟨home', ls, f, h', hs⟩ := scoped_from h hw hr
  rw [← hs]
  show m'.valAt = f
  funext b o
  by_cases hx : (owned ls).holds b o
  · obtain ⟨r, hr, hh⟩ := hx
    obtain ⟨l, hl, hr⟩ := mem_owned.mp hr
    obtain ⟨i, hi⟩ := at_of_mem hl
    obtain ⟨t, ht⟩ := partner h'.split.len.symm hi
    have := h'.lent i t l ht hi b o ⟨r, hr, hh⟩
    rw [hf t (mem_of_at ht)] at this
    exact this.symm
  · exact (h'.same b o hx).symm

theorem unlent_place_stays {m m' : Mem} {k : Parent} {ts ts' : Pool} {home : Part} {ls : List Lease} {f : Vals} (h : Scoped m k ts home ls f)
    (hr : Turn m ts m' ts') : Scoped m' k ts' home ls f ∧ ∀ b o, (∀ l ∈ ls, ¬ l.own.holds b o) → m'.valAt b o = m.valAt b o := by
  exact ⟨h.child hr, fun b o hn => turn_aside h.split hr hn⟩

end Scope

end Threads
