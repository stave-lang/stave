import Threads.Access

open Model

namespace Threads

section Pool

class Program (τ : Type) (σ : outParam Type) where
  over : τ
  next : τ → Option (Ptr × Kind)
  move : Nat → τ → σ → τ → σ → Prop

inductive Turn {τ σ : Type} [Program τ σ] : σ → List τ → σ → List τ → Prop
  | go {s s' : σ} {ts : List τ} {i : Nat} {t t' : τ} : ts[i]? = some t → Program.move i t s t' s' → Turn s ts s' (ts.set i t')

inductive Turns {τ σ : Type} [Program τ σ] : σ → List τ → σ → List τ → Prop
  | refl {s ts} : Turns s ts s ts
  | step {s ts s₁ ts₁ s₂ ts₂} : Turns s ts s₁ ts₁ → Turn s₁ ts₁ s₂ ts₂ → Turns s ts s₂ ts₂

def Finished {τ σ : Type} [Program τ σ] (ts : List τ) : Prop := ∀ t ∈ ts, t = Program.over

def Racy {τ σ : Type} [Program τ σ] (ts : List τ) : Prop := ∃ (i j : Nat) (t u : τ) (p q : Ptr) (k l : Kind), i ≠ j ∧
  ts[i]? = some t ∧ ts[j]? = some u ∧ Program.next t = some (p, k) ∧ Program.next u = some (q, l) ∧
  p.block = q.block ∧ p.off = q.off ∧ (k = .write ∨ l = .write)

inductive Thread where
  | done
  | read (p : Ptr) (k : Nat → Thread)
  | write (p : Ptr) (v : Nat) (k : Thread)

def next : Thread → Option (Ptr × Kind)
  | .done => none
  | .read p _ => some (p, .read)
  | .write p _ _ => some (p, .write)

inductive Move : Nat → Thread → Mem → Thread → Mem → Prop
  | read {i p k v m m'} : m.read p = some (v, m') → Move i (.read p k) m (k v) m'
  | write {i p v k m m'} : m.write p v = some m' → Move i (.write p v k) m k m'

instance : Program Thread Mem := ⟨.done, next, Move⟩

abbrev Pool := List Thread

structure Region where
  block : Nat
  off : Nat
  len : Nat
  tag : Tag

def Region.has (r : Region) (p : Ptr) : Prop :=
  p.block = r.block ∧ p.tag = r.tag ∧ r.off ≤ p.off ∧ p.off < r.off + r.len

def Region.holds (r : Region) (b o : Nat) : Prop := r.block = b ∧ r.off ≤ o ∧ o < r.off + r.len

def Region.apart (r s : Region) : Prop := ∀ b o, r.holds b o → s.holds b o → False

def Region.Ready (m : Mem) (r : Region) : Prop := ∀ b o, r.holds b o → m.Owns b o r.tag

def Region.Shown (m : Mem) (r : Region) : Prop := ∀ b o, r.holds b o →
  ∃ s, m.slotAt b o = some s ∧ (permOf s.perms r.tag).isSome ∧ ∀ e ∈ s.perms, Above e.1 r.tag → (e.2.child .read).isSome

abbrev Part := List Region

def Part.has (P : Part) (p : Ptr) : Prop := ∃ r ∈ P, r.has p

def Part.holds (P : Part) (b o : Nat) : Prop := ∃ r ∈ P, r.holds b o

structure Lease where
  own : Part
  seen : Part

def Stays (l : Lease) : Thread → Vals → Prop
  | .done, _ => True
  | .read p k, f => (l.own.has p ∨ l.seen.has p) ∧ ∃ v, f p.block p.off = some v ∧ Stays l (k v) f
  | .write p v k, f => l.own.has p ∧ Stays l k (put f p v)

structure Stock (m : Mem) (mine shared : Part) : Prop where
  ready : ∀ r ∈ mine, r.Ready m
  shown : ∀ r ∈ shared, r.Shown m
  apart : mine.Pairwise Region.apart
  aside : ∀ r ∈ mine, ∀ s ∈ shared, r.apart s

def owned (ls : List Lease) : Part := (ls.map Lease.own).flatten

def viewed (ls : List Lease) : Part := (ls.map Lease.seen).flatten

structure Split (m : Mem) (ts : Pool) (ls : List Lease) : Prop where
  len : ls.length = ts.length
  stays : ∀ (i : Nat) (t : Thread) (l : Lease), ts[i]? = some t → ls[i]? = some l → Stays l t m.valAt
  stock : Stock m (owned ls) (viewed ls)

theorem at_of_mem {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ i : Nat, l[i]? = some a := List.mem_iff_getElem?.mp h

theorem mem_of_at {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : a ∈ l :=
  List.mem_iff_getElem?.mpr ⟨i, h⟩

theorem set_at {α : Type} {l : List α} {i j : Nat} {a b c : α} (h : l[i]? = some a) (hj : (l.set i b)[j]? = some c) :
    (j = i ∧ c = b) ∨ (j ≠ i ∧ l[j]? = some c) := by
  by_cases e : j = i
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1] at hj
    exact .inl ⟨rfl, (Option.some.inj hj).symm⟩
  · rw [List.getElem?_set_ne (fun g => e g.symm)] at hj
    exact .inr ⟨e, hj⟩

theorem set_at_other {α : Type} {l : List α} {i j : Nat} {b : α} (h : j ≠ i) : (l.set i b)[j]? = l[j]? :=
  List.getElem?_set_ne (fun g => h g.symm)

theorem set_at_self {α : Type} {l : List α} {i : Nat} {a b : α} (h : l[i]? = some a) : (l.set i b)[i]? = some b :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1

theorem partner {α β : Type} {l : List α} {k : List β} (h : k.length = l.length) {i : Nat} {a : α} (ha : l[i]? = some a) :
    ∃ b, k[i]? = some b := by
  have := (List.getElem?_eq_some_iff.mp ha).1
  exact ⟨k[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩

theorem Turns.trans {τ σ : Type} [Program τ σ] {s₁ s₂ s₃ : σ} {t₁ t₂ t₃ : List τ} (h : Turns s₁ t₁ s₂ t₂) (h' : Turns s₂ t₂ s₃ t₃) :
    Turns s₁ t₁ s₃ t₃ := by
  induction h' with
  | refl => exact h
  | step _ hs ih => exact .step ih hs

theorem Region.has.holds {r : Region} {p : Ptr} (h : r.has p) : r.holds p.block p.off := ⟨h.1.symm, h.2.2⟩

theorem Part.has.holds {P : Part} {p : Ptr} (h : P.has p) : P.holds p.block p.off := by
  obtain ⟨r, hr, hp⟩ := h
  exact ⟨r, hr, hp.holds⟩

theorem part_append {P Q : Part} {p : Ptr} : Part.has (P ++ Q) p ↔ P.has p ∨ Q.has p := by
  simp only [Part.has, List.mem_append]
  constructor
  · rintro ⟨r, hr | hr, hp⟩
    · exact .inl ⟨r, hr, hp⟩
    · exact .inr ⟨r, hr, hp⟩
  · rintro (⟨r, hr, hp⟩ | ⟨r, hr, hp⟩)
    · exact ⟨r, .inl hr, hp⟩
    · exact ⟨r, .inr hr, hp⟩

theorem apart_of {r s : Region} (h : r.block ≠ s.block ∨ r.off + r.len ≤ s.off ∨ s.off + s.len ≤ r.off) : r.apart s := by
  intro b o ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
  rcases h with h | h | h
  · exact h (h1.trans h4.symm)
  · omega
  · omega

theorem Region.apart.symm {r s : Region} (h : r.apart s) : s.apart r := fun b o h1 h2 => h b o h2 h1

theorem apart_same {P : Part} (h : P.Pairwise Region.apart) {r s : Region} (hr : r ∈ P) (hs : s ∈ P) {b o : Nat}
    (h1 : r.holds b o) (h2 : s.holds b o) : r = s := by
  obtain ⟨i, hi⟩ := at_of_mem hr
  obtain ⟨j, hj⟩ := at_of_mem hs
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_trichotomy i j with g | g | g
  · have := h i j li lj g
    rw [ei, ej] at this
    exact (this b o h1 h2).elim
  · subst g; rw [hi] at hj; exact Option.some.inj hj
  · have := h j i lj li g
    rw [ei, ej] at this
    exact (this b o h2 h1).elim

theorem apart_index {Ps : List Part} (h : Ps.flatten.Pairwise Region.apart) {i j : Nat} {P Q : Part}
    (hi : Ps[i]? = some P) (hj : Ps[j]? = some Q) {b o : Nat} (hP : P.holds b o) (hQ : Q.holds b o) : i = j := by
  have h := (List.pairwise_flatten.mp h).2
  obtain ⟨r, hr, h1⟩ := hP
  obtain ⟨s, hs, h2⟩ := hQ
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_trichotomy i j with g | g | g
  · have := h i j li lj g
    rw [ei, ej] at this
    exact (this r hr s hs b o h1 h2).elim
  · exact g
  · have := h j i lj li g
    rw [ei, ej] at this
    exact (this s hs r hr b o h2 h1).elim

theorem lease_index {ls : List Lease} (h : (owned ls).Pairwise Region.apart) {i j : Nat} {l k : Lease}
    (hi : ls[i]? = some l) (hj : ls[j]? = some k) {b o : Nat} (h1 : l.own.holds b o) (h2 : k.own.holds b o) : i = j :=
  apart_index h (by rw [List.getElem?_map, hi]; rfl) (by rw [List.getElem?_map, hj]; rfl) h1 h2

theorem mem_owned {ls : List Lease} {r : Region} : r ∈ owned ls ↔ ∃ l ∈ ls, r ∈ l.own := by
  simp only [owned, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hr⟩; exact ⟨l, hl, hr⟩
  · rintro ⟨l, hl, hr⟩; exact ⟨_, ⟨l, hl, rfl⟩, hr⟩

theorem mem_viewed {ls : List Lease} {r : Region} : r ∈ viewed ls ↔ ∃ l ∈ ls, r ∈ l.seen := by
  simp only [viewed, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hr⟩; exact ⟨l, hl, hr⟩
  · rintro ⟨l, hl, hr⟩; exact ⟨_, ⟨l, hl, rfl⟩, hr⟩

theorem owned_has {ls : List Lease} {l : Lease} (hl : l ∈ ls) {p : Ptr} (h : l.own.has p) : (owned ls).has p := by
  obtain ⟨r, hr, hp⟩ := h
  exact ⟨r, mem_owned.mpr ⟨l, hl, hr⟩, hp⟩

theorem viewed_has {ls : List Lease} {l : Lease} (hl : l ∈ ls) {p : Ptr} (h : l.seen.has p) : (viewed ls).has p := by
  obtain ⟨r, hr, hp⟩ := h
  exact ⟨r, mem_viewed.mpr ⟨l, hl, hr⟩, hp⟩

theorem owned_holds {ls : List Lease} {l : Lease} (hl : l ∈ ls) {b o : Nat} (h : l.own.holds b o) : (owned ls).holds b o := by
  obtain ⟨r, hr, hp⟩ := h
  exact ⟨r, mem_owned.mpr ⟨l, hl, hr⟩, hp⟩

theorem viewed_holds {ls : List Lease} {l : Lease} (hl : l ∈ ls) {b o : Nat} (h : l.seen.holds b o) : (viewed ls).holds b o := by
  obtain ⟨r, hr, hp⟩ := h
  exact ⟨r, mem_viewed.mpr ⟨l, hl, hr⟩, hp⟩

theorem ready_read {m m' : Mem} {r : Region} {p : Ptr} {v : Nat} (h : r.Ready m) (hr : m.read p = some (v, m'))
    (ht : r.holds p.block p.off → Above r.tag p.tag) : r.Ready m' :=
  fun b o hh => owns_read (h b o hh) hr (fun e g => ht (by rw [← e, ← g]; exact hh))

theorem ready_write {m m' : Mem} {r : Region} {p : Ptr} {v : Nat} (h : r.Ready m) (hr : m.write p v = some m')
    (ht : r.holds p.block p.off → Above r.tag p.tag) : r.Ready m' :=
  fun b o hh => owns_write (h b o hh) hr (fun e g => ht (by rw [← e, ← g]; exact hh))

theorem child_read_again {p q : Perm} (h : p.child .read = some q) : (q.child .read).isSome := by
  cases p <;> simp [Perm.child] at h <;> subst h <;> rfl

theorem foreign_read_readable {p : Perm} (h : (p.child .read).isSome) : ((p.foreign .read).child .read).isSome := by
  cases p <;> first | rfl | cases h

theorem shown_read {m m' : Mem} {r : Region} {p : Ptr} {v : Nat} (h : r.Shown m) (hr : m.read p = some (v, m')) : r.Shown m' := by
  intro b o hh
  obtain ⟨s, h3, h5, h6⟩ := h b o hh
  by_cases hn : b = p.block ∧ o = p.off
  · obtain ⟨s', ps, hs, hv, hj, rfl⟩ := read_inv hr
    obtain ⟨rfl, rfl⟩ := hn
    rw [hs] at h3; cases h3
    refine ⟨_, Mem.slotAt_putSlot_same hs, ?_, ?_⟩
    · rw [permOf_isSome, judge_tags hj, ← permOf_isSome]; exact h5
    · intro e' he' ha
      obtain ⟨e, he, h7, h8⟩ := judge_mem hj e' he'
      rcases h8 with ⟨_, hc⟩ | ⟨_, hf⟩
      · exact child_read_again hc
      · rw [hf]; exact foreign_read_readable (h6 e he (by rw [h7]; exact ha))
  · exact ⟨s, by rw [read_other hr hn]; exact h3, h5, h6⟩

theorem shown_write {m m' : Mem} {r : Region} {p : Ptr} {v : Nat} (h : r.Shown m) (hr : m.write p v = some m')
    (ht : ¬ r.holds p.block p.off) : r.Shown m' := by
  intro b o hh
  obtain ⟨s, h3, h4⟩ := h b o hh
  exact ⟨s, by rw [write_other hr (fun hn => ht (by rw [← hn.1, ← hn.2]; exact hh))]; exact h3, h4⟩

theorem shown_reads {m : Mem} {r : Region} {p : Ptr} {v : Nat} (h : r.Shown m) (hp : r.has p) (hv : m.valAt p.block p.off = some v) :
    ∃ m', m.read p = some (v, m') := by
  obtain ⟨s, h5, h7, h8⟩ := h _ _ hp.holds
  obtain ⟨ps, hj⟩ := judge_some h8
  refine ⟨m.putSlot p.block p.off ⟨some v, ps⟩, ?_⟩
  rw [← hp.2.1] at h7 hj
  have h6 : s.val = some v := by simpa [Mem.valAt, h5] using hv
  simp [Mem.read, h5, Slot.touch, h7, hj, h6]

theorem ready_reads {m : Mem} {r : Region} {p : Ptr} {v : Nat} (h : r.Ready m) (hp : r.has p) (hv : m.valAt p.block p.off = some v) :
    ∃ m', m.read p = some (v, m') := by
  obtain ⟨m', h7, _⟩ := (h _ _ hp.holds).read hv
  exact ⟨m', by rw [← hp.2.1] at h7; exact h7⟩

theorem ready_writes {m : Mem} {r : Region} {p : Ptr} (h : r.Ready m) (hp : r.has p) (v : Nat) :
    ∃ m', m.write p v = some m' := by
  obtain ⟨m', h7, _⟩ := (h _ _ hp.holds).write v
  exact ⟨m', by rw [← hp.2.1] at h7; exact h7⟩

theorem Stock.touch_read {m m' : Mem} {mine shared : Part} (h : Stock m mine shared) {p : Ptr} {v : Nat}
    (hm : m.read p = some (v, m')) (ht : ∀ r ∈ mine, r.holds p.block p.off → Above r.tag p.tag) : Stock m' mine shared :=
  ⟨fun r hr => ready_read (h.ready r hr) hm (ht r hr), fun r hr => shown_read (h.shown r hr) hm, h.apart, h.aside⟩

theorem Stock.touch_write {m m' : Mem} {mine shared : Part} (h : Stock m mine shared) {p : Ptr} {v : Nat}
    (hm : m.write p v = some m') (ht : ∀ r ∈ mine, r.holds p.block p.off → Above r.tag p.tag)
    (hs : ¬ shared.holds p.block p.off) : Stock m' mine shared :=
  ⟨fun r hr => ready_write (h.ready r hr) hm (ht r hr), fun r hr => shown_write (h.shown r hr) hm (fun hh => hs ⟨r, hr, hh⟩),
    h.apart, h.aside⟩

theorem Stock.aside_holds {m : Mem} {mine shared : Part} (h : Stock m mine shared) {b o : Nat} (h1 : mine.holds b o)
    (h2 : shared.holds b o) : False := by
  obtain ⟨r, hr, h1⟩ := h1
  obtain ⟨s, hs, h2⟩ := h2
  exact h.aside r hr s hs b o h1 h2

theorem Stock.only {m : Mem} {mine shared : Part} (h : Stock m mine shared) {p : Ptr} (hp : mine.has p ∨ shared.has p)
    {r : Region} (hr : r ∈ mine) (hh : r.holds p.block p.off) : Above r.tag p.tag := by
  rcases hp with ⟨s, hs, hp⟩ | hp
  · rw [apart_same h.apart hr hs hh hp.holds, hp.2.1]; exact Above.refl _
  · exact (h.aside_holds ⟨r, hr, hh⟩ hp.holds).elim

theorem Stock.read {m m' : Mem} {mine shared : Part} (h : Stock m mine shared) {p : Ptr} {v : Nat} (hp : mine.has p ∨ shared.has p)
    (hm : m.read p = some (v, m')) : Stock m' mine shared := h.touch_read hm (fun _ hr hh => h.only hp hr hh)

theorem Stock.write {m m' : Mem} {mine shared : Part} (h : Stock m mine shared) {p : Ptr} {v : Nat} (hp : mine.has p)
    (hm : m.write p v = some m') : Stock m' mine shared :=
  h.touch_write hm (fun _ hr hh => h.only (.inl hp) hr hh) (fun hh => h.aside_holds hp.holds hh)

theorem Stock.reads {m : Mem} {mine shared : Part} (h : Stock m mine shared) {p : Ptr} {v : Nat} (hp : mine.has p ∨ shared.has p)
    (hv : m.valAt p.block p.off = some v) : ∃ m', m.read p = some (v, m') := by
  rcases hp with ⟨r, hr, hp⟩ | ⟨r, hr, hp⟩
  · exact ready_reads (h.ready r hr) hp hv
  · exact shown_reads (h.shown r hr) hp hv

theorem Stock.writes {m : Mem} {mine shared : Part} (h : Stock m mine shared) {p : Ptr} (hp : mine.has p) (v : Nat) :
    ∃ m', m.write p v = some m' := by
  obtain ⟨r, hr, hp⟩ := hp
  exact ready_writes (h.ready r hr) hp v

theorem put_other {f : Vals} {p : Ptr} {v b o : Nat} (h : ¬ (b = p.block ∧ o = p.off)) : put f p v b o = f b o := by
  unfold put
  exact ite_eq_right h

theorem put_agree {f g : Vals} {p : Ptr} {v : Nat} {S : Nat → Nat → Prop} (h : ∀ b o, S b o → f b o = g b o) :
    ∀ b o, S b o → put f p v b o = put g p v b o := by
  intro b o hs
  unfold put
  split
  · rfl
  · exact h b o hs

theorem stays_agree {l : Lease} {t : Thread} : ∀ {f g : Vals}, Stays l t f →
    (∀ b o, l.own.holds b o ∨ l.seen.holds b o → f b o = g b o) → Stays l t g := by
  induction t with
  | done => exact fun _ _ => trivial
  | read p k ih =>
    intro f g ⟨hp, v, hv, hk⟩ ha
    exact ⟨hp, v, (ha _ _ (hp.imp Part.has.holds Part.has.holds)).symm.trans hv, ih v hk ha⟩
  | write p v k ih =>
    intro f g ⟨hp, hk⟩ ha
    exact ⟨hp, ih hk (put_agree ha)⟩

theorem stays_next {l : Lease} {t : Thread} {f : Vals} {p : Ptr} {k : Kind} (h : Stays l t f)
    (hn : next t = some (p, k)) : l.own.has p ∨ (l.seen.has p ∧ k = .read) := by
  cases t with
  | done => cases hn
  | read q g => cases hn; exact h.1.imp id (fun g => ⟨g, rfl⟩)
  | write q v g => cases hn; exact .inl h.1

theorem Split.lease_at {m : Mem} {ts : Pool} {ls : List Lease} (h : Split m ts ls)
    {i : Nat} {t : Thread} (ht : ts[i]? = some t) : ∃ l, ls[i]? = some l ∧ Stays l t m.valAt := by
  obtain ⟨l, hl⟩ := partner h.len ht
  exact ⟨l, hl, h.stays i t l ht hl⟩

theorem lease_has {ls : List Lease} {i : Nat} {l : Lease} (hl : ls[i]? = some l) {p : Ptr} (h : l.own.has p ∨ l.seen.has p) :
    (owned ls).has p ∨ (viewed ls).has p := h.imp (owned_has (mem_of_at hl)) (viewed_has (mem_of_at hl))

theorem Stock.elsewhere {m : Mem} {ls : List Lease} (h : Stock m (owned ls) (viewed ls)) {i j : Nat} {l k : Lease} (hl : ls[i]? = some l)
    (hk : ls[j]? = some k) (hne : j ≠ i) {p : Ptr} (hp : l.own.has p) {b o : Nat} (hh : k.own.holds b o ∨ k.seen.holds b o) :
    ¬ (b = p.block ∧ o = p.off) := by
  rintro ⟨rfl, rfl⟩
  rcases hh with hh | hh
  · exact hne (lease_index h.apart hk hl hh hp.holds)
  · exact h.aside_holds (owned_holds (mem_of_at hl) hp.holds) (viewed_holds (mem_of_at hk) hh)

theorem Split.turn {m m' : Mem} {ts ts' : Pool} {ls : List Lease} (h : Split m ts ls) (hr : Turn m ts m' ts') : Split m' ts' ls := by
  cases hr with
  | go ht hm =>
    obtain ⟨l, hl, hs⟩ := h.lease_at ht
    cases hm with
    | read hm =>
      obtain ⟨hp, v', hv, hk⟩ := hs
      rw [read_gives hm] at hv; cases hv
      refine ⟨by simp [h.len], fun j t' l' hj hl' => ?_, h.stock.read (lease_has hl hp) hm⟩
      rw [read_vals hm]
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨_, hj⟩
      · rw [hl] at hl'; cases hl'; exact hk
      · exact h.stays j t' l' hj hl'
    | write hm =>
      obtain ⟨hp, hk⟩ := hs
      refine ⟨by simp [h.len], fun j t' l' hj hl' => ?_, h.stock.write (owned_has (mem_of_at hl) hp) hm⟩
      rw [write_vals hm]
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
      · rw [hl] at hl'; cases hl'; exact hk
      · exact stays_agree (h.stays j t' l' hj hl') (fun b o hh => (put_other (h.stock.elsewhere hl hl' hne hp hh)).symm)

theorem Split.turns {m m' : Mem} {ts ts' : Pool} {ls : List Lease} (h : Split m ts ls) (hr : Turns m ts m' ts') : Split m' ts' ls := by
  induction hr with
  | refl => exact h
  | step _ ht ih => exact ih.turn ht

theorem Split.quiet {m : Mem} {ts : Pool} {ls : List Lease} (h : Split m ts ls) : ¬ Racy ts := by
  rintro ⟨i, j, t, u, p, q, k, l, hne, hi, hj, hp, hq, hb, ho, hw⟩
  obtain ⟨a, ha, h1⟩ := h.lease_at hi
  obtain ⟨c, hc, h2⟩ := h.lease_at hj
  rcases stays_next h1 hp with h1 | ⟨h1, rfl⟩ <;> rcases stays_next h2 hq with h2 | ⟨h2, rfl⟩
  · exact h.stock.elsewhere ha hc hne.symm h1 (.inl h2.holds) ⟨hb.symm, ho.symm⟩
  · exact h.stock.elsewhere ha hc hne.symm h1 (.inr h2.holds) ⟨hb.symm, ho.symm⟩
  · exact h.stock.elsewhere hc ha hne h2 (.inr h1.holds) ⟨hb, ho⟩
  · rcases hw with hw | hw <;> cases hw

theorem split_never_races {m m' : Mem} {ts ts' : Pool} {ls : List Lease} (h : Split m ts ls) (hr : Turns m ts m' ts') :
    ¬ Racy ts' := (h.turns hr).quiet

theorem Split.goes {m : Mem} {ts : Pool} {ls : List Lease} (h : Split m ts ls) {i : Nat} {t : Thread} (ht : ts[i]? = some t)
    (hn : t ≠ .done) : ∃ t' m', Move i t m t' m' := by
  obtain ⟨l, hl, hs⟩ := h.lease_at ht
  cases t with
  | done => exact absurd rfl hn
  | read p k =>
    obtain ⟨hp, v, hv, _⟩ := hs
    obtain ⟨m', hm⟩ := h.stock.reads (lease_has hl hp) hv
    exact ⟨_, _, .read hm⟩
  | write p v k =>
    obtain ⟨m', hm⟩ := h.stock.writes (owned_has (mem_of_at hl) hs.1) v
    exact ⟨_, _, .write hm⟩

theorem split_never_fails {m m' : Mem} {ts ts' : Pool} {ls : List Lease} (h : Split m ts ls) (hr : Turns m ts m' ts') {i : Nat}
    {t : Thread} (ht : ts'[i]? = some t) (hn : t ≠ .done) :
    ∃ t' m'', Move i t m' t' m'' ∧ Turn m' ts' m'' (ts'.set i t') := by
  obtain ⟨t', m'', hm⟩ := (h.turns hr).goes ht hn
  exact ⟨t', m'', hm, .go ht hm⟩

def solo : Thread → Vals → Vals
  | .done, f => f
  | .read p k, f => match f p.block p.off with
    | some v => solo (k v) f
    | none => f
  | .write p v k, f => solo k (put f p v)

theorem solo_read {p : Ptr} {k : Nat → Thread} {f : Vals} {v : Nat} (h : f p.block p.off = some v) :
    solo (.read p k) f = solo (k v) f := by simp only [solo, h]

theorem solo_agree {l : Lease} {t : Thread} : ∀ {f g : Vals}, Stays l t f →
    (∀ b o, l.own.holds b o ∨ l.seen.holds b o → f b o = g b o) →
    ∀ b o, l.own.holds b o ∨ l.seen.holds b o → solo t f b o = solo t g b o := by
  induction t with
  | done => exact fun _ h => h
  | read p k ih =>
    intro f g ⟨hp, v, hv, hk⟩ h b o hh
    rw [solo_read hv, solo_read ((h _ _ (hp.imp Part.has.holds Part.has.holds)).symm.trans hv)]
    exact ih v hk h b o hh
  | write p v k ih =>
    intro f g ⟨_, hk⟩ h b o hh
    exact ih hk (put_agree h) b o hh

theorem solo_aside {l : Lease} {t : Thread} {b o : Nat} (hn : ¬ l.own.holds b o) : ∀ {f : Vals}, Stays l t f → solo t f b o = f b o := by
  induction t with
  | done => exact fun _ => rfl
  | read p k ih =>
    intro f ⟨_, v, hv, hk⟩
    rw [solo_read hv]
    exact ih v hk
  | write p v k ih =>
    intro f ⟨hp, hk⟩
    exact (ih hk).trans (put_other (fun e => hn (by rw [e.1, e.2]; exact hp.holds)))

theorem solo_turn {m m' : Mem} {ts ts' : Pool} {ls : List Lease} (h : Split m ts ls) (hr : Turn m ts m' ts') {i : Nat} {t t' : Thread}
    {l : Lease} (ht : ts[i]? = some t) (ht' : ts'[i]? = some t') (hi : ls[i]? = some l) {b o : Nat} (hh : l.own.holds b o) :
    solo t' m'.valAt b o = solo t m.valAt b o := by
  cases hr with
  | go hj hm =>
    obtain ⟨k, hk, hs⟩ := h.lease_at hj
    cases hm with
    | read hm =>
      rw [read_vals hm]
      rcases set_at hj ht' with ⟨rfl, rfl⟩ | ⟨_, hj'⟩
      · rw [hj] at ht; cases ht
        rw [solo_read (read_gives hm)]
      · rw [ht] at hj'; cases hj'; rfl
    | write hm =>
      rw [write_vals hm]
      rcases set_at hj ht' with ⟨rfl, rfl⟩ | ⟨hne, hj'⟩
      · rw [hj] at ht; cases ht; rfl
      · rw [ht] at hj'; cases hj'
        exact (solo_agree (h.stays i t l ht hi) (fun b o hh => (put_other (h.stock.elsewhere hk hi hne hs.1 hh)).symm) b o (.inl hh)).symm

theorem one_moves {m m' : Mem} {ts ts' : Pool} {ls : List Lease} (h : Split m ts ls) (hr : Turn m ts m' ts') :
    ∃ j, (∀ i, i ≠ j → ts'[i]? = ts[i]?) ∧
      ∀ (i : Nat) (l : Lease), i ≠ j → ls[i]? = some l → ∀ b o, l.own.holds b o ∨ l.seen.holds b o → m'.valAt b o = m.valAt b o := by
  cases hr with
  | @go _ _ j _ _ hj hm =>
    refine ⟨j, fun i hi => set_at_other hi, fun i l hne hl b o hh => ?_⟩
    obtain ⟨k, hk, hs⟩ := h.lease_at hj
    cases hm with
    | read hm => rw [read_vals hm]
    | write hm => rw [write_vals hm]; exact put_other (h.stock.elsewhere hk hl hne hs.1 hh)

theorem solo_turns {m m' : Mem} {ts ts' : Pool} {ls : List Lease} (h : Split m ts ls) (hr : Turns m ts m' ts') {i : Nat} {t t' : Thread}
    {l : Lease} (ht : ts[i]? = some t) (ht' : ts'[i]? = some t') (hi : ls[i]? = some l) {b o : Nat} (hh : l.own.holds b o) :
    solo t' m'.valAt b o = solo t m.valAt b o := by
  induction hr generalizing t' with
  | refl => rw [ht] at ht'; cases ht'; rfl
  | step hr₁ hr₂ ih =>
    have h₁ := h.turns hr₁
    obtain ⟨u, hu⟩ := partner (h₁.len.symm.trans h.len) ht
    rw [solo_turn h₁ hr₂ hu ht' hi hh]
    exact ih hu

theorem turn_aside {m m' : Mem} {ts ts' : Pool} {ls : List Lease} (h : Split m ts ls) (hr : Turn m ts m' ts') {b o : Nat}
    (hn : ∀ l ∈ ls, ¬ l.own.holds b o) : m'.valAt b o = m.valAt b o := by
  cases hr with
  | go hj hm =>
    obtain ⟨l, hl, hs⟩ := h.lease_at hj
    cases hm with
    | read hm => rw [read_vals hm]
    | write hm =>
      rw [write_vals hm]
      exact put_other (fun e => hn l (mem_of_at hl) (by rw [e.1, e.2]; exact hs.1.holds))

theorem turns_aside {m m' : Mem} {ts ts' : Pool} {ls : List Lease} (h : Split m ts ls) (hr : Turns m ts m' ts') {b o : Nat}
    (hn : ∀ l ∈ ls, ¬ l.own.holds b o) : m'.valAt b o = m.valAt b o := by
  induction hr with
  | refl => rfl
  | step hr₁ hr₂ ih => rw [turn_aside (h.turns hr₁) hr₂ hn, ih]

theorem split_result {m m' : Mem} {ts ts' : Pool} {ls : List Lease} (h : Split m ts ls) (hr : Turns m ts m' ts') (hf : Finished ts')
    {i : Nat} {t : Thread} {l : Lease} (ht : ts[i]? = some t) (hi : ls[i]? = some l) {b o : Nat} (hh : l.own.holds b o) :
    m'.valAt b o = solo t m.valAt b o := by
  obtain ⟨u, hu⟩ := partner ((h.turns hr).len.symm.trans h.len) ht
  have := solo_turns h hr ht hu hi hh
  rw [hf u (mem_of_at hu)] at this
  exact this

theorem split_same_result {m m₁ m₂ : Mem} {ts ts₁ ts₂ : Pool} {ls : List Lease} (h : Split m ts ls) (h₁ : Turns m ts m₁ ts₁)
    (h₂ : Turns m ts m₂ ts₂) (f₁ : Finished ts₁) (f₂ : Finished ts₂) : ∀ b o, m₁.valAt b o = m₂.valAt b o := by
  intro b o
  by_cases hx : ∃ l ∈ ls, l.own.holds b o
  · obtain ⟨l, hl, hh⟩ := hx
    obtain ⟨i, hi⟩ := at_of_mem hl
    obtain ⟨t, ht⟩ := partner h.len.symm hi
    rw [split_result h h₁ f₁ ht hi hh, split_result h h₂ f₂ ht hi hh]
  · have hn : ∀ l ∈ ls, ¬ l.own.holds b o := fun l hl hh => hx ⟨l, hl, hh⟩
    rw [turns_aside h h₁ hn, turns_aside h h₂ hn]

theorem split_returns_parts {m m' : Mem} {ts ts' : Pool} {ls : List Lease} (h : Split m ts ls) (hr : Turns m ts m' ts') {b o : Nat}
    {t : Tag} (ho : m.Owns b o t) (ht : ∀ l ∈ ls, ∀ r ∈ l.own ++ l.seen, r.holds b o → Above t r.tag) : m'.Owns b o t := by
  have hup : ∀ {l : Lease} {p : Ptr}, l ∈ ls → l.own.has p ∨ l.seen.has p → b = p.block → o = p.off → Above t p.tag := by
    intro l p hl hp e g
    have hin : ∃ r ∈ l.own ++ l.seen, r.has p := by
      rcases hp with ⟨r, hr, hp⟩ | ⟨r, hr, hp⟩
      · exact ⟨r, List.mem_append_left _ hr, hp⟩
      · exact ⟨r, List.mem_append_right _ hr, hp⟩
    obtain ⟨r, hr, hp⟩ := hin
    rw [hp.2.1]
    exact ht l hl r hr (by rw [e, g]; exact hp.holds)
  induction hr with
  | refl => exact ho
  | step hr₁ hr₂ ih =>
    have h₁ := h.turns hr₁
    cases hr₂ with
    | go hj hm =>
      obtain ⟨l, hl, hs⟩ := h₁.lease_at hj
      cases hm with
      | read hm => exact owns_read ih hm (hup (mem_of_at hl) hs.1)
      | write hm => exact owns_write ih hm (hup (mem_of_at hl) (.inl hs.1))

end Pool

end Threads
