import Buffers
import Threads.Access

open Model Buffers

namespace Core

structure Sl where
  p : Ptr
  room : Nat
  len : Nat
  tail : Nat
deriving DecidableEq, Repr

def Sl.part (s : Sl) : Part := ⟨s.p, s.room⟩

structure Sl.Has (m : Mem) (s : Sl) (xs : List Nat) : Prop where
  len : s.len = xs.length
  fits : s.len ≤ s.room
  owns : ∀ i, i < s.room → m.Owns s.p.block (s.p.off + i) s.p.tag
  vals : ∀ i, i < s.room → m.valAt s.p.block (s.p.off + i) = xs[i]?

def put (s : Sl) (x : Nat) : Act (Option Nat × Sl) :=
  if s.len ≥ s.room then pure (some x, s) else do
    Act.write (s.p.add s.len) x
    return (none, { s with len := s.len + 1 })

def append (s : Sl) (src : Part) : Act (Bool × Sl) :=
  if src.len > s.room - s.len then pure (false, s) else do
    copySlots src.ptr (s.p.add s.len) src.len
    return (true, { s with len := s.len + src.len })

def again (s : Sl) (k : Nat) : Act (Bool × Sl) :=
  if k > s.len ∨ k > s.room - s.len then pure (false, s) else do
    copySlots s.p (s.p.add s.len) k
    return (true, { s with len := s.len + k })

def writeRun (p : Ptr) (v : Nat) : Nat → Act Unit
  | 0 => pure ()
  | k + 1 => do
    writeRun p v k
    Act.write (p.add k) v

def double (cap : Nat) : Nat → Sl → Act Sl
  | 0, s => pure s
  | n + 1, s =>
    if s.len < s.room then do
      let (ok, s) ← again s (min (min s.len cap) (s.room - s.len))
      if ok then double cap n s else pure s
    else pure s

def fill (loop cap : Nat) (s : Sl) (v : Nat) : Act Sl := do
  let n := s.room - s.len
  let first := if s.len = 0 ∧ n > loop then 1 else n
  writeRun (s.p.add s.len) v first
  double cap s.room { s with len := s.len + first }

def split (s : Sl) (n : Nat) : Act (Sl × Sl) := do
  Act.guard (s.len = 0 ∧ n ≤ s.room)
  return (⟨s.p, n, 0, s.tail⟩, ⟨s.p.add n, s.room - n, 0, s.tail⟩)

structure Lay where
  base : Nat → Nat
  size : Nat

def Lay.at (L : Lay) (p : Ptr) : Nat := L.base p.block + L.size * p.off

def join (L : Lay) (s t : Sl) : Act Sl :=
  if t.room = 0 then pure s else if s.room = 0 then pure t else do
    Act.guard (s.tail = t.tail ∧ s.len = s.room ∧ L.at (s.p.add s.room) = L.at t.p)
    return ⟨s.p, s.room + t.room, s.len + t.len, s.tail⟩

def filled (s : Sl) : Act Part := do
  let q ← Act.borrow s.p s.len .reserved
  return ⟨q, s.len⟩

def lend (L : Lay) (r : Part) : Sl := ⟨r.ptr, r.len, 0, L.at r.ptr⟩

theorem covers_off {q : Part} {i : Nat} (h : i < q.len) : q.covers q.ptr.block (q.ptr.off + i) :=
  ⟨rfl, by omega, by omega⟩

theorem owns_reads {m : Mem} {b o v : Nat} {t : Tag} (h : m.Owns b o t) (hv : m.valAt b o = some v) : Reads m b o t v := by
  obtain ⟨s, hs, hp, ha⟩ := h
  exact ⟨s, hs, by simpa [Mem.valAt, hs] using hv, hp, fun e he hab => Mem.child_write_read (ha e he hab)⟩

theorem foreign_read {p : Perm} (h : (p.child .read).isSome) : ((p.foreign .read).child .read).isSome := by
  cases p <;> simp [Perm.child, Perm.foreign] at h ⊢

theorem reads_kept {m m' : Mem} {p : Ptr} {b o v v' : Nat} {t : Tag} (h : Reads m b o t v)
    (hr : m.read p = some (v', m')) : Reads m' b o t v := by
  by_cases hn : b = p.block ∧ o = p.off
  · obtain ⟨s, ps, hs, _, hj, rfl⟩ := read_inv hr
    obtain ⟨s', hs', hv, hp, ha⟩ := h
    obtain ⟨rfl, rfl⟩ := hn
    rw [hs] at hs'; cases hs'
    refine ⟨_, Mem.slotAt_putSlot_same hs, ?_, ?_, ?_⟩
    · obtain ⟨s'', _, hs'', hv'', _, _⟩ := read_inv hr
      rw [hs] at hs''; cases hs''; rw [← hv'', hv]
    · rw [Threads.permOf_isSome, Threads.judge_tags hj, ← Threads.permOf_isSome]; exact hp
    · intro e' he' hab
      obtain ⟨e, he, h1, h2⟩ := judge_mem hj e' he'
      rw [← h1] at hab
      rcases h2 with ⟨_, hc⟩ | ⟨_, hf⟩
      · rw [child_read_same hc]; exact ha e he hab
      · rw [hf]; exact foreign_read (ha e he hab)
  · exact reads_same h (Threads.read_other hr hn)

structure Moved (m m' : Mem) (q src : Part) : Prop where
  room : ∀ b o, (m'.slotAt b o).isSome = (m.slotAt b o).isSome
  fresh : m.Fresh → m'.Fresh
  out : ∀ b o, ¬ q.covers b o → ¬ src.covers b o → m'.slotAt b o = m.slotAt b o
  owns : ∀ b o t, (q.covers b o → Above t q.ptr.tag) → (src.covers b o → Above t src.ptr.tag) → m.Owns b o t →
    m'.Owns b o t
  vals : ∀ b o, ¬ q.covers b o → m'.valAt b o = m.valAt b o
  reads : ∀ b o t v, ¬ q.covers b o → Reads m b o t v → Reads m' b o t v

theorem Moved.refl (m : Mem) (q src : Part) : Moved m m q src :=
  ⟨fun _ _ => rfl, id, fun _ _ _ _ => rfl, fun _ _ _ _ _ h => h, fun _ _ _ => rfl, fun _ _ _ _ _ h => h⟩

theorem Moved.trans {m m' m'' : Mem} {q src : Part} (h : Moved m m' q src) (h' : Moved m' m'' q src) :
    Moved m m'' q src :=
  ⟨fun b o => (h'.room b o).trans (h.room b o), fun hf => h'.fresh (h.fresh hf), fun b o h1 h2 => (h'.out b o h1 h2).trans (h.out b o h1 h2),
    fun b o t h1 h2 ho => h'.owns b o t h1 h2 (h.owns b o t h1 h2 ho), fun b o h1 => (h'.vals b o h1).trans (h.vals b o h1),
    fun b o t v h1 hr => h'.reads b o t v h1 (h.reads b o t v h1 hr)⟩

theorem not_place {q : Part} {b o b' o' : Nat} (h : q.covers b' o') (hn : ¬ q.covers b o) : ¬ (b = b' ∧ o = o') := by
  rintro ⟨rfl, rfl⟩; exact hn h

theorem room_put {m : Mem} {b o : Nat} {s s' : Slot} (h : m.slotAt b o = some s) (b' o' : Nat) :
    ((m.putSlot b o s').slotAt b' o').isSome = (m.slotAt b' o').isSome := by
  by_cases hn : b' = b ∧ o' = o
  · obtain ⟨rfl, rfl⟩ := hn; rw [Mem.slotAt_putSlot_same h, h]; rfl
  · rw [Mem.slotAt_putSlot_other (Threads.place_ne hn)]

theorem room_write {m m' : Mem} {p : Ptr} {v : Nat} (h : m.write p v = some m') (b o : Nat) :
    (m'.slotAt b o).isSome = (m.slotAt b o).isSome := by
  obtain ⟨_, _, hs, _, rfl⟩ := write_inv h; exact room_put hs b o

theorem room_read {m m' : Mem} {p : Ptr} {v : Nat} (h : m.read p = some (v, m')) (b o : Nat) :
    (m'.slotAt b o).isSome = (m.slotAt b o).isSome := by
  obtain ⟨_, _, hs, _, _, rfl⟩ := read_inv h; exact room_put hs b o

theorem moved_write {m m' : Mem} {q src : Part} {i v : Nat} (hi : i < q.len)
    (h : m.write (q.ptr.add i) v = some m') : Moved m m' q src := by
  have hc : q.covers (q.ptr.add i).block (q.ptr.add i).off := covers_off hi
  refine ⟨room_write h, fun hf => hf.write h, fun b o h1 _ => Threads.write_other h (not_place hc h1),
    fun b o t h1 _ ho => Threads.owns_write ho h (fun e1 e2 => h1 ?_), fun b o h1 => ?_,
    fun b o t v' h1 hr => reads_same hr (Threads.write_other h (not_place hc h1))⟩
  · subst e1; subst e2; exact hc
  · unfold Mem.valAt; rw [Threads.write_other h (not_place hc h1)]

theorem moved_read {m m' : Mem} {q src : Part} {i v : Nat} (hi : i < src.len)
    (h : m.read (src.ptr.add i) = some (v, m')) : Moved m m' q src := by
  have hc : src.covers (src.ptr.add i).block (src.ptr.add i).off := covers_off hi
  refine ⟨room_read h, fun hf => hf.read h, fun b o _ h2 => Threads.read_other h (not_place hc h2),
    fun b o t _ h2 ho => Threads.owns_read ho h (fun e1 e2 => h2 ?_), fun b o _ => by rw [Threads.read_vals h],
    fun b o t v' _ hr => reads_kept hr h⟩
  subst e1; subst e2; exact hc

theorem has_write {w : World} {s : Sl} {xs : List Nat} (h : s.Has w.mem xs) (hl : s.len < s.room) (x : Nat) (src : Part) :
    ∃ m', Act.write (s.p.add s.len) x w = .ok () { w with mem := m' } ∧ Sl.Has m' { s with len := s.len + 1 } (xs ++ [x]) ∧
      Moved w.mem m' s.part src := by
  obtain ⟨m', h1, h2, h3, _, h5⟩ := write_kept (h.owns s.len hl) x
  have hx := h.len
  have h1' : w.mem.write (s.p.add s.len) x = some m' := h1
  refine ⟨m', by simp only [Act.write, Act.onMem, h1', Option.map_some],
    ⟨by simp [hx], hl, fun i hi => ?_, fun i hi => ?_⟩, moved_write (q := s.part) (i := s.len) hl h1⟩
  · by_cases e : i = s.len
    · subst e; exact h2
    · exact (h.owns i hi).of_slot (h5 _ _ (.inr (by omega)))
  · by_cases e : i = s.len
    · subst e; rw [h3, hx]; simp
    · have hi : i < s.room := hi
      have : m'.valAt s.p.block (s.p.off + i) = w.mem.valAt s.p.block (s.p.off + i) := by
        unfold Mem.valAt; rw [h5 _ _ (.inr (by omega))]
      show m'.valAt s.p.block (s.p.off + i) = _
      rw [this, h.vals i hi]
      by_cases e' : i < xs.length
      · rw [List.getElem?_append_left e']
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem has_read {m m' : Mem} {s : Sl} {xs : List Nat} {p : Ptr} {v : Nat} (h : s.Has m xs) (hr : m.read p = some (v, m'))
    (ha : s.part.covers p.block p.off → Above s.p.tag p.tag) : s.Has m' xs :=
  ⟨h.len, h.fits, fun i hi => Threads.owns_read (h.owns i hi) hr (fun e1 e2 => ha (by
    rw [← e1, ← e2]; exact covers_off (q := s.part) hi)), fun i hi => by rw [Threads.read_vals hr]; exact h.vals i hi⟩

theorem has_empty {m : Mem} {s : Sl} {xs : List Nat} (h : s.Has m xs) {i : Nat} (h1 : s.len ≤ i) (h2 : i < s.room) :
    m.valAt s.p.block (s.p.off + i) = none := by
  rw [h.vals i h2, List.getElem?_eq_none (by rw [← h.len]; exact h1)]

theorem reads_val {m : Mem} {b o v : Nat} {t : Tag} (h : Reads m b o t v) : m.valAt b o = some v := by
  obtain ⟨s, hs, hv, _⟩ := h; simp [Mem.valAt, hs, hv]

structure Src (m : Mem) (src : Part) (ys : List Nat) (n : Nat) : Prop where
  len : n ≤ ys.length
  room : n ≤ src.len
  reads : ∀ i (h : i < ys.length), i < n → Reads m src.ptr.block (src.ptr.off + i) src.ptr.tag ys[i]

theorem copy_has {s : Sl} {src : Part} {xs ys : List Nat} {n : Nat}
    (ha : ∀ i, i < n → s.part.covers src.ptr.block (src.ptr.off + i) → Above s.p.tag src.ptr.tag) : ∀ (k : Nat) {w : World},
    s.Has w.mem xs → Src w.mem src ys n → s.len + k ≤ s.room → k ≤ n →
    ∃ m', copySlots src.ptr (s.p.add s.len) k w = .ok () { w with mem := m' } ∧
      Sl.Has m' { s with len := s.len + k } (xs ++ ys.take k) ∧ Src m' src ys n ∧ Moved w.mem m' s.part src
  | 0, w, h, hs, _, _ => ⟨w.mem, rfl, by simpa using h, hs, Moved.refl _ _ _⟩
  | k + 1, w, h, hs, hr, hk => by
    obtain ⟨m₁, e₁, h₁, s₁, d₁⟩ := copy_has ha k h hs (by omega) (by omega)
    have hky : k < ys.length := by have := hs.len; omega
    obtain ⟨m₂, r₂, a₂, _⟩ := reads_read (s₁.reads k hky (by omega))
    have e₂ : Act.read (src.ptr.add k) { w with mem := m₁ } = .ok ys[k] { w with mem := m₂ } := by
      simp only [Act.read, Act.onMem, Ptr.add]; rw [r₂]
    have h₂ : Sl.Has m₂ { s with len := s.len + k } (xs ++ ys.take k) := has_read h₁ r₂ (ha k (by omega))
    have d₂ : Moved m₁ m₂ s.part src := moved_read (i := k) (by have := hs.room; omega) r₂
    obtain ⟨m₃, e₃, h₃, d₃⟩ := has_write (w := { w with mem := m₂ }) h₂ (show s.len + k < s.room by omega) ys[k] src
    have hp : (s.p.add s.len).add k = s.p.add (s.len + k) := by simp only [Ptr.add, Nat.add_assoc]
    refine ⟨m₃, ?_, ?_, ⟨hs.len, hs.room, fun i hi hin => ?_⟩, d₁.trans (d₂.trans d₃)⟩
    · unfold copySlots; rw [act_bind_ok e₁, act_bind_ok e₂, hp, e₃]
    · have : xs ++ ys.take k ++ [ys[k]] = xs ++ ys.take (k + 1) := by
        rw [List.append_assoc, List.take_append_getElem hky]
      rw [← this]; exact h₃
    · have hr₂ := reads_kept (s₁.reads i hi hin) r₂
      have hv := reads_val hr₂
      have hz := has_empty h₂ (i := s.len + k) (Nat.le_refl _) (show s.len + k < s.room by omega)
      obtain ⟨m₃', w₃, _, _, _, o₃⟩ := write_kept (h₂.owns (s.len + k) (show s.len + k < s.room by omega)) ys[k]
      have : m₃' = m₃ := by
        have w₃' : m₂.write (s.p.add (s.len + k)) ys[k] = some m₃' := w₃
        have e₃' := e₃
        simp only [Act.write, Act.onMem, w₃', Option.map_some] at e₃'
        injection e₃' with _ e; injection e
      subst this
      refine reads_same hr₂ (o₃ _ _ ?_)
      by_cases e1 : src.ptr.block = s.p.block
      · refine .inr (fun e2 => ?_)
        rw [e1, e2] at hv; rw [hv] at hz; cases hz
      · exact .inl e1

theorem put_ok {w : World} {s : Sl} {xs : List Nat} (h : s.Has w.mem xs) (x : Nat) :
    ∃ r s' m', put s x w = .ok (r, s') { w with mem := m' } ∧ Moved w.mem m' s.part ⟨s.p, 0⟩ ∧ s'.part = s.part ∧
      s'.tail = s.tail ∧ (if s.len < s.room then r = none ∧ s'.Has m' (xs ++ [x]) else r = some x ∧ s' = s ∧ m' = w.mem) := by
  unfold put
  by_cases hl : s.len < s.room
  · obtain ⟨m', h1, h2, h3⟩ := has_write h hl x ⟨s.p, 0⟩
    refine ⟨none, { s with len := s.len + 1 }, m', ?_, h3, rfl, rfl, ?_⟩
    · rw [ite_eq_right (by omega), act_bind_ok h1]; rfl
    · rw [ite_eq_left hl]; exact ⟨rfl, h2⟩
  · refine ⟨some x, s, w.mem, by rw [ite_eq_left (by omega)]; rfl, Moved.refl _ _ _, rfl, rfl, ?_⟩
    rw [ite_eq_right hl]; exact ⟨rfl, rfl, rfl⟩

theorem append_ok {w : World} {s : Sl} {src : Part} {xs ys : List Nat} (h : s.Has w.mem xs) (hs : Source w.mem src ys)
    (ha : ∀ i, i < src.len → s.part.covers src.ptr.block (src.ptr.off + i) → Above s.p.tag src.ptr.tag) :
    ∃ r s' m', append s src w = .ok (r, s') { w with mem := m' } ∧ Moved w.mem m' s.part src ∧ s'.part = s.part ∧
      s'.tail = s.tail ∧ Source m' src ys ∧
      (if src.len ≤ s.room - s.len then r = true ∧ s'.Has m' (xs ++ ys) else r = false ∧ s' = s ∧ m' = w.mem) := by
  unfold append
  by_cases hl : src.len ≤ s.room - s.len
  · have := h.fits
    have hy := hs.len
    obtain ⟨m', h1, h2, h3, h4⟩ := copy_has ha src.len h ⟨by omega, Nat.le_refl _, fun i hi _ => hs.reads i hi⟩ (by omega)
      (Nat.le_refl _)
    refine ⟨true, { s with len := s.len + src.len }, m', ?_, h4, rfl, rfl, ⟨hy, fun i hi => h3.reads i hi (by omega)⟩, ?_⟩
    · rw [ite_eq_right (by omega), act_bind_ok h1]; rfl
    · rw [ite_eq_left hl]
      rw [← hy, List.take_length] at h2
      exact ⟨rfl, by rw [← hy]; exact h2⟩
  · refine ⟨false, s, w.mem, by rw [ite_eq_left (by omega)]; rfl, Moved.refl _ _ _, rfl, rfl, hs, ?_⟩
    rw [ite_eq_right hl]; exact ⟨rfl, rfl, rfl⟩

theorem again_ok {w : World} {s : Sl} {xs : List Nat} (h : s.Has w.mem xs) (k : Nat) :
    ∃ r s' m', again s k w = .ok (r, s') { w with mem := m' } ∧ Moved w.mem m' s.part s.part ∧ s'.part = s.part ∧
      s'.tail = s.tail ∧ (if k ≤ s.len ∧ k ≤ s.room - s.len then r = true ∧ s'.Has m' (xs ++ xs.take k) else r = false ∧ s' = s ∧ m' = w.mem) := by
  unfold again
  by_cases hl : k ≤ s.len ∧ k ≤ s.room - s.len
  · have hx := h.len
    have hf := h.fits
    obtain ⟨m', h1, h2, h3, h4⟩ := copy_has (src := s.part) (ys := xs) (n := k) (fun _ _ _ => Above.refl _) k h
      ⟨by omega, show k ≤ s.room by omega, fun i hi _ => owns_reads (h.owns i (by omega))
        ((h.vals i (by omega)).trans (List.getElem?_eq_getElem hi))⟩ (by omega) (Nat.le_refl _)
    refine ⟨true, { s with len := s.len + k }, m', ?_, h4, rfl, rfl, by rw [ite_eq_left hl]; exact ⟨rfl, h2⟩⟩
    rw [ite_eq_right (by omega)]
    exact (act_bind_ok h1).trans rfl
  · refine ⟨false, s, w.mem, by rw [ite_eq_left (by omega)]; rfl, Moved.refl _ _ _, rfl, rfl, ?_⟩
    rw [ite_eq_right hl]; exact ⟨rfl, rfl, rfl⟩

theorem writeRun_ok {s : Sl} {xs : List Nat} (v : Nat) (src : Part) : ∀ (k : Nat) {w : World}, s.Has w.mem xs → s.len + k ≤ s.room →
    ∃ m', writeRun (s.p.add s.len) v k w = .ok () { w with mem := m' } ∧
      Sl.Has m' { s with len := s.len + k } (xs ++ List.replicate k v) ∧ Moved w.mem m' s.part src
  | 0, w, h, _ => ⟨w.mem, rfl, by simpa using h, Moved.refl _ _ _⟩
  | k + 1, w, h, hr => by
    obtain ⟨m₁, e₁, h₁, d₁⟩ := writeRun_ok v src k h (by omega)
    obtain ⟨m₂, e₂, h₂, d₂⟩ := has_write (w := { w with mem := m₁ }) h₁ (show s.len + k < s.room by omega) v src
    have hp : (s.p.add s.len).add k = s.p.add (s.len + k) := by simp only [Ptr.add, Nat.add_assoc]
    refine ⟨m₂, by unfold writeRun; rw [act_bind_ok e₁, hp, e₂], ?_, d₁.trans d₂⟩
    rw [List.replicate_succ', ← List.append_assoc]; exact h₂

theorem len_full {s : Sl} (e : s.len = s.room) : ({ s with len := s.room } : Sl) = s := by cases s; simp_all

theorem double_ok {v cap : Nat} (hc : 0 < cap) : ∀ (n : Nat) {w : World} {s : Sl}, s.Has w.mem (List.replicate s.len v) →
    0 < s.len ∨ s.room = 0 → s.room - s.len ≤ n →
    ∃ m', double cap n s w = .ok { s with len := s.room } { w with mem := m' } ∧
      Sl.Has m' { s with len := s.room } (List.replicate s.room v) ∧ Moved w.mem m' s.part s.part
  | 0, w, s, h, _, hn => by
    have hf := h.fits
    have e : s.len = s.room := by omega
    rw [e] at h
    exact ⟨w.mem, by rw [len_full e]; rfl, by rw [len_full e]; exact h, Moved.refl _ _ _⟩
  | n + 1, w, s, h, hp, hn => by
    have hf := h.fits
    unfold double
    by_cases hl : s.len < s.room
    · rw [ite_eq_left hl]
      have hk : min (min s.len cap) (s.room - s.len) ≤ s.len ∧ min (min s.len cap) (s.room - s.len) ≤ s.room - s.len := by omega
      obtain ⟨r, s₁, m₁, e₁, d₁, p₁, t₁, q₁⟩ := again_ok h (min (min s.len cap) (s.room - s.len))
      have hk0 : 0 < min (min s.len cap) (s.room - s.len) := by omega
      generalize min (min s.len cap) (s.room - s.len) = k at *
      rw [ite_eq_left hk] at q₁
      obtain ⟨rfl, h₁⟩ := q₁
      have hp1 : s₁.p = s.p := congrArg Part.ptr p₁
      have hr1 : s₁.room = s.room := congrArg Part.len p₁
      have hl1 : s₁.len = s.len + k := by have := h₁.len; simp at this; omega
      have h₁' : s₁.Has m₁ (List.replicate s₁.len v) := by
        have e : List.replicate s₁.len v = List.replicate s.len v ++ (List.replicate s.len v).take k := by
          rw [List.take_replicate, Nat.min_eq_left hk.1, List.replicate_append_replicate, hl1]
        rw [e]; exact h₁
      obtain ⟨m₂, e₂, h₂, d₂⟩ := double_ok hc n (w := { w with mem := m₁ }) h₁' (.inl (by omega)) (by omega)
      have hs : ({ s₁ with len := s₁.room } : Sl) = { s with len := s.room } := by
        cases s; cases s₁; simp_all
      rw [hs] at e₂ h₂
      rw [hr1] at h₂
      rw [p₁] at d₂
      refine ⟨m₂, ?_, h₂, d₁.trans d₂⟩
      rw [act_bind_ok e₁]; exact e₂
    · rw [ite_eq_right hl]
      have e : s.len = s.room := by omega
      rw [e] at h
      exact ⟨w.mem, by rw [len_full e]; rfl, by rw [len_full e]; exact h, Moved.refl _ _ _⟩

theorem fill_ok {w : World} {s : Sl} {xs : List Nat} (h : s.Has w.mem xs) (loop : Nat) {cap : Nat} (hc : 0 < cap) (v : Nat) :
    ∃ m', fill loop cap s v w = .ok { s with len := s.room } { w with mem := m' } ∧
      Sl.Has m' { s with len := s.room } (xs ++ List.replicate (s.room - s.len) v) ∧ Moved w.mem m' s.part s.part := by
  have hf := h.fits
  have hx := h.len
  unfold fill
  by_cases hl : s.len = 0 ∧ s.room - s.len > loop
  · rw [ite_eq_left hl]
    obtain ⟨m₁, e₁, h₁, d₁⟩ := writeRun_ok v s.part 1 h (by omega)
    have h0 : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    obtain ⟨m₂, e₂, h₂, d₂⟩ := double_ok hc s.room (w := { w with mem := m₁ }) (s := { s with len := s.len + 1 })
      (by simpa [hl.1] using h₁) (.inl (Nat.succ_pos _)) (Nat.sub_le _ _)
    exact ⟨m₂, (act_bind_ok e₁).trans e₂, by simpa [hl.1] using h₂, d₁.trans d₂⟩
  · rw [ite_eq_right hl]
    obtain ⟨m₁, e₁, h₁, d₁⟩ := writeRun_ok v s.part (s.room - s.len) h (by omega)
    have e : s.len + (s.room - s.len) = s.room := by omega
    rw [e] at h₁
    refine ⟨m₁, ?_, h₁, d₁⟩
    rw [act_bind_ok e₁, e]
    unfold double
    cases s.room <;> simp <;> rfl

end Core
