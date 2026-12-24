import Core.Slots

open Model Buffers

namespace Core

inductive Op where
  | put (i x : Nat)
  | append (i j : Nat)
  | again (i k : Nat)
  | fill (i v : Nat)
  | split (i n : Nat)
  | join (i j : Nat)
deriving DecidableEq, Repr

def pick {α : Type} : Nat → List α → Option (α × List α)
  | _, [] => none
  | 0, a :: l => some (a, l)
  | i + 1, a :: l => (pick i l).map (fun e => (e.1, a :: e.2))

structure Env where
  lay : Lay
  loop : Nat
  cap : Nat
  srcs : List (Part × List Nat)

def turn (E : Env) (pool : List Sl) : Op → Act (List Sl)
  | .put i x => match pick i pool with
    | none => pure pool
    | some (s, r) => do let (_, s) ← put s x; return s :: r
  | .append i j => match pick i pool, E.srcs[j]? with
    | some (s, r), some e => do let (_, s) ← append s e.1; return s :: r
    | _, _ => pure pool
  | .again i k => match pick i pool with
    | none => pure pool
    | some (s, r) => do let (_, s) ← again s k; return s :: r
  | .fill i v => match pick i pool with
    | none => pure pool
    | some (s, r) => do let s ← fill E.loop E.cap s v; return s :: r
  | .split i n => match pick i pool with
    | none => pure pool
    | some (s, r) => do let (a, b) ← split s n; return a :: b :: r
  | .join i j => match pick i pool with
    | none => pure pool
    | some (s, r) => match pick j r with
      | none => pure pool
      | some (t, r) => do let u ← join E.lay s t; return u :: r

def script (E : Env) : List Op → List Sl → Act (List Sl)
  | [], pool => pure pool
  | o :: os, pool => do
    let pool ← turn E pool o
    script E os pool

abbrev Spec := List (Nat × List Nat)

def turnS (srcs : List (Part × List Nat)) (pool : Spec) : Op → Spec
  | .put i x => match pick i pool with
    | none => pool
    | some (e, r) => (e.1, if e.2.length < e.1 then e.2 ++ [x] else e.2) :: r
  | .append i j => match pick i pool, srcs[j]? with
    | some (e, r), some y => (e.1, if y.2.length ≤ e.1 - e.2.length then e.2 ++ y.2 else e.2) :: r
    | _, _ => pool
  | .again i k => match pick i pool with
    | none => pool
    | some (e, r) => (e.1, if k ≤ e.2.length ∧ k ≤ e.1 - e.2.length then e.2 ++ e.2.take k else e.2) :: r
  | .fill i v => match pick i pool with
    | none => pool
    | some (e, r) => (e.1, e.2 ++ List.replicate (e.1 - e.2.length) v) :: r
  | .split i n => match pick i pool with
    | none => pool
    | some (e, r) => (n, []) :: (e.1 - n, []) :: r
  | .join i j => match pick i pool with
    | none => pool
    | some (e, r) => match pick j r with
      | none => pool
      | some (e', r) => (e.1 + e'.1, e.2 ++ e'.2) :: r

def scriptS (srcs : List (Part × List Nat)) : List Op → Spec → Spec
  | [], pool => pool
  | o :: os, pool => scriptS srcs os (turnS srcs pool o)

def Sep (p q : Part) : Prop := ∀ b o, p.covers b o → ¬ q.covers b o

theorem Sep.symm {p q : Part} (h : Sep p q) : Sep q p := fun b o h1 h2 => h b o h2 h1

structure From (L : Lay) (r : Part) (s : Sl) : Prop where
  block : s.p.block = r.ptr.block
  tag : s.p.tag = r.ptr.tag
  low : r.ptr.off ≤ s.p.off
  high : s.p.off + s.room ≤ r.ptr.off + r.len
  tail : s.tail = L.at r.ptr

structure Ground (E : Env) (regs : List Part) : Prop where
  cap : 0 < E.cap
  size : 0 < E.lay.size
  clear : ∀ e ∈ E.srcs, ∀ r ∈ regs, Sep e.1 r
  apart : ∀ r ∈ regs, ∀ r' ∈ regs, r = r' ∨ Sep r r'
  single : ∀ r ∈ regs, ∀ r' ∈ regs, 0 < r.len → 0 < r'.len → E.lay.at r.ptr = E.lay.at r'.ptr → r = r'

inductive Alike (m : Mem) : List Sl → Spec → Prop
  | nil : Alike m [] []
  | cons {s e pool spec} : s.Has m e.2 → s.room = e.1 → Alike m pool spec → Alike m (s :: pool) (e :: spec)

structure Stage (E : Env) (regs : List Part) (m : Mem) (pool : List Sl) (spec : Spec) : Prop where
  known : ∀ s ∈ pool, ∃ r ∈ regs, From E.lay r s
  sep : pool.Pairwise (fun s t => Sep s.part t.part)
  alike : Alike m pool spec
  owns : ∀ r ∈ regs, ∀ i, i < r.len → m.Owns r.ptr.block (r.ptr.off + i) r.ptr.tag
  srcs : ∀ e ∈ E.srcs, Source m e.1 e.2

theorem From.covers {L : Lay} {r : Part} {s : Sl} (h : From L r s) {b o : Nat} (hc : s.part.covers b o) : r.covers b o := by
  obtain ⟨h1, h2, h3⟩ := hc
  exact ⟨h.block.symm.trans h1, Nat.le_trans h.low h2, Nat.lt_of_lt_of_le h3 h.high⟩

theorem pick_perm {α : Type} : ∀ {i : Nat} {l : List α} {a : α} {r : List α}, pick i l = some (a, r) → l.Perm (a :: r)
  | _, [], _, _, h => by simp [pick] at h
  | 0, b :: l, a, r, h => by simp only [pick, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact List.Perm.refl _
  | i + 1, b :: l, a, r, h => by
    simp only [pick, Option.map_eq_some_iff] at h
    obtain ⟨⟨c, r'⟩, h1, h2⟩ := h
    cases h2
    exact ((pick_perm h1).cons b).trans (List.Perm.swap _ _ _)

theorem pick_alike {m : Mem} : ∀ {i : Nat} {pool : List Sl} {spec : Spec}, Alike m pool spec →
    (pick i pool = none ∧ pick i spec = none) ∨
    ∃ s r e t, pick i pool = some (s, r) ∧ pick i spec = some (e, t) ∧ s.Has m e.2 ∧ s.room = e.1 ∧ Alike m r t
  | _, _, _, .nil => .inl ⟨by simp [pick], by simp [pick]⟩
  | 0, _, _, .cons h1 h2 h3 => .inr ⟨_, _, _, _, rfl, rfl, h1, h2, h3⟩
  | i + 1, _, _, .cons h1 h2 h3 => by
    rcases pick_alike (i := i) h3 with ⟨e1, e2⟩ | ⟨s, r, e, t, e1, e2, g1, g2, g3⟩
    · exact .inl ⟨by simp [pick, e1], by simp [pick, e2]⟩
    · exact .inr ⟨s, _, e, _, by simp only [pick, e1, Option.map_some], by simp only [pick, e2, Option.map_some], g1, g2, .cons h1 h2 g3⟩

theorem has_out {m m' : Mem} {s : Sl} {xs : List Nat} (h : s.Has m xs)
    (hs : ∀ b o, s.part.covers b o → m'.slotAt b o = m.slotAt b o) : s.Has m' xs :=
  ⟨h.len, h.fits, fun i hi => (h.owns i hi).of_slot (hs _ _ (covers_off (q := s.part) hi)), fun i hi => by
    have e : m'.slotAt s.p.block (s.p.off + i) = m.slotAt s.p.block (s.p.off + i) := hs _ _ (covers_off (q := s.part) hi)
    rw [← h.vals i hi]; unfold Mem.valAt; rw [e]⟩

theorem alike_out {m m' : Mem} : ∀ {pool : List Sl} {spec : Spec}, Alike m pool spec →
    (∀ s ∈ pool, ∀ b o, s.part.covers b o → m'.slotAt b o = m.slotAt b o) → Alike m' pool spec
  | _, _, .nil, _ => .nil
  | _, _, .cons h1 h2 h3, hs => .cons (has_out h1 (hs _ List.mem_cons_self)) h2
      (alike_out h3 (fun s h => hs s (List.mem_cons_of_mem _ h)))

theorem stage_perm {E : Env} {regs : List Part} {m : Mem} {pool pool' : List Sl} {spec spec' : Spec}
    (h : Stage E regs m pool spec) (hp : pool.Perm pool') (ha : Alike m pool' spec') : Stage E regs m pool' spec' :=
  ⟨fun s hs => h.known s (hp.mem_iff.mpr hs), (hp.pairwise_iff (fun h => h.symm)).mp h.sep, ha, h.owns, h.srcs⟩

structure Quiet (E : Env) (regs : List Part) (m m' : Mem) : Prop where
  out : ∀ b o, (∀ r ∈ regs, ¬ r.covers b o) → (∀ e ∈ E.srcs, ¬ e.1.covers b o) → m'.slotAt b o = m.slotAt b o
  room : ∀ b o, (m'.slotAt b o).isSome = (m.slotAt b o).isSome

theorem stage_touch {E : Env} {regs : List Part} {m m' : Mem} {s s' : Sl} {r : List Sl} {t : Spec} {e e' : Nat × List Nat}
    {src : Part} (g : Ground E regs) (h : Stage E regs m (s :: r) (e :: t)) (hm : Moved m m' s.part src)
    (hs : ((∀ b o, src.covers b o → s.part.covers b o) ∧ src.ptr.tag = s.p.tag) ∨ ∃ y ∈ E.srcs, y.1 = src)
    (hp : s'.part = s.part) (ht : s'.tail = s.tail) (hh : s'.Has m' e'.2) (he : s'.room = e'.1) :
    Stage E regs m' (s' :: r) (e' :: t) ∧ Quiet E regs m m' := by
  obtain ⟨r₀, hr₀, f₀⟩ := h.known s List.mem_cons_self
  have hsep := List.pairwise_cons.mp h.sep
  have hsrc : ∀ b o, src.covers b o → s.part.covers b o ∨ ∀ r ∈ regs, ¬ r.covers b o := fun b o hc => by
    rcases hs with hs | ⟨y, hy, rfl⟩
    · exact .inl (hs.1 b o hc)
    · exact .inr (fun r hr => g.clear y hy r hr b o hc)
  have hp1 : s'.p = s.p := congrArg Part.ptr hp
  have hp2 : s'.room = s.room := congrArg Part.len hp
  refine ⟨⟨fun x hx => ?_, ?_, .cons hh he ?_, fun q hq i hi => ?_, fun y hy => ?_⟩, fun b o h1 h2 => ?_, hm.room⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨r₀, hr₀, by rw [hp1]; exact f₀.block, by rw [hp1]; exact f₀.tag, by rw [hp1]; exact f₀.low,
        by rw [hp1, hp2]; exact f₀.high, ht.trans f₀.tail⟩
    · exact h.known x (List.mem_cons_of_mem _ hx)
  · exact List.pairwise_cons.mpr ⟨fun x hx => by rw [hp]; exact hsep.1 x hx, hsep.2⟩
  · cases h.alike with
    | cons _ _ h3 =>
      refine alike_out h3 (fun x hx b o hc => hm.out b o (hsep.1 x hx b o |> fun g h => g h hc) (fun hsc => ?_))
      rcases hsrc b o hsc with h1 | h1
      · exact hsep.1 x hx b o h1 hc
      · obtain ⟨r₁, hr₁, f₁⟩ := h.known x (List.mem_cons_of_mem _ hx)
        exact h1 r₁ hr₁ (f₁.covers hc)
  · have htag : s.part.covers q.ptr.block (q.ptr.off + i) → q.ptr.tag = s.p.tag := fun hc => by
      rcases g.apart q hq r₀ hr₀ with rfl | hn
      · exact f₀.tag.symm
      · exact absurd (f₀.covers hc) (hn _ _ (covers_off hi))
    refine hm.owns _ _ _ (fun hc => by rw [htag hc]; exact Above.refl _) (fun hc => ?_) (h.owns q hq i hi)
    rcases hsrc _ _ hc with h1 | h1
    · rcases hs with hs | ⟨y, hy, rfl⟩
      · rw [hs.2, htag h1]; exact Above.refl _
      · exact absurd (covers_off hi) (g.clear y hy q hq _ _ hc)
    · exact absurd (covers_off hi) (h1 q hq)
  · have := h.srcs y hy
    refine ⟨this.len, fun i hi => hm.reads _ _ _ _ (fun hc => ?_) (this.reads i hi)⟩
    exact g.clear y hy r₀ hr₀ _ _ (covers_off (by rw [← this.len]; exact hi)) (f₀.covers hc)
  · refine hm.out b o (fun hc => h1 r₀ hr₀ (f₀.covers hc)) (fun hc => ?_)
    rcases hs with hs | ⟨y, hy, rfl⟩
    · exact h1 r₀ hr₀ (f₀.covers (hs.1 b o hc))
    · exact h2 y hy hc

theorem quiet_refl (E : Env) (regs : List Part) (m : Mem) : Quiet E regs m m := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem quiet_trans {E : Env} {regs : List Part} {m m' m'' : Mem} (h : Quiet E regs m m') (h' : Quiet E regs m' m'') :
    Quiet E regs m m'' :=
  ⟨fun b o h1 h2 => (h'.out b o h1 h2).trans (h.out b o h1 h2), fun b o => (h'.room b o).trans (h.room b o)⟩

theorem lay_add (L : Lay) (p : Ptr) (n : Nat) : L.at (p.add n) = L.at p + L.size * n := by
  simp only [Lay.at, Ptr.add, Nat.mul_add, Nat.add_assoc]

theorem same_place {L : Lay} (hs : 0 < L.size) {p q : Ptr} (hb : p.block = q.block) (h : L.at p = L.at q) : p.off = q.off := by
  simp only [Lay.at, hb] at h
  exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel h)

theorem has_none {m : Mem} {s : Sl} {xs : List Nat} (h : s.Has m xs) (h0 : s.room = 0) : xs = [] := by
  have := h.len; have := h.fits; exact List.eq_nil_of_length_eq_zero (by omega)

theorem join_ok {E : Env} {regs : List Part} (g : Ground E regs) {w : World} {s t : Sl} {xs ys : List Nat} {r₁ r₂ : Part}
    (h1 : r₁ ∈ regs) (h2 : r₂ ∈ regs) (f1 : From E.lay r₁ s) (f2 : From E.lay r₂ t) (hs : s.Has w.mem xs) (ht : t.Has w.mem ys) :
    join E.lay s t w = .stop w ∨ ∃ u, join E.lay s t w = .ok u w ∧ u.Has w.mem (xs ++ ys) ∧ u.room = s.room + t.room ∧
      (From E.lay r₁ u ∨ From E.lay r₂ u) ∧ ∀ b o, u.part.covers b o → s.part.covers b o ∨ t.part.covers b o := by
  unfold join
  by_cases ht0 : t.room = 0
  · rw [ite_eq_left ht0]
    exact .inr ⟨s, rfl, by rw [has_none ht ht0, List.append_nil]; exact hs, by omega, .inl f1, fun _ _ h => .inl h⟩
  rw [ite_eq_right ht0]
  by_cases hs0 : s.room = 0
  · rw [ite_eq_left hs0]
    exact .inr ⟨t, rfl, by rw [has_none hs hs0]; exact ht, by omega, .inr f2, fun _ _ h => .inr h⟩
  rw [ite_eq_right hs0]
  by_cases hc : s.tail = t.tail ∧ s.len = s.room ∧ E.lay.at (s.p.add s.room) = E.lay.at t.p
  · right
    obtain ⟨c1, c2, c3⟩ := hc
    have hr : r₁ = r₂ := g.single r₁ h1 r₂ h2 (by have := f1.high; have := f1.low; omega)
      (by have := f2.high; have := f2.low; omega) (by rw [← f1.tail, ← f2.tail, c1])
    subst hr
    have hb : t.p.block = s.p.block := f2.block.trans f1.block.symm
    have hg : t.p.tag = s.p.tag := f2.tag.trans f1.tag.symm
    have ho : s.p.off + s.room = t.p.off := same_place g.size (p := s.p.add s.room) hb.symm c3
    have hx := hs.len
    have hy := ht.len
    have hf := ht.fits
    refine ⟨⟨s.p, s.room + t.room, s.len + t.len, s.tail⟩, ?_, ⟨by simp [hx, hy], by show s.len + t.len ≤ s.room + t.room; omega,
      fun i hi => ?_, fun i hi => ?_⟩, rfl, .inl ⟨f1.block, f1.tag, f1.low, ?_, f1.tail⟩, fun b o hc => ?_⟩
    · rw [act_bind_ok (w' := w) (a := ()) (ite_eq_left ⟨c1, c2, c3⟩)]; rfl
    · have hi : i < s.room + t.room := hi
      by_cases e : i < s.room
      · exact hs.owns i e
      · have := ht.owns (i - s.room) (by omega)
        rw [hb, hg, show t.p.off + (i - s.room) = s.p.off + i by omega] at this
        exact this
    · have hi : i < s.room + t.room := hi
      by_cases e : i < s.room
      · rw [List.getElem?_append_left (by omega)]; exact hs.vals i e
      · have := ht.vals (i - s.room) (by omega)
        rw [hb, show t.p.off + (i - s.room) = s.p.off + i by omega] at this
        rw [List.getElem?_append_right (by omega), ← hx, c2]; exact this
    · have := f2.high; show s.p.off + (s.room + t.room) ≤ _; omega
    · obtain ⟨d1, d2, d3⟩ := hc
      have d1 : s.p.block = b := d1
      have d2 : s.p.off ≤ o := d2
      have d3 : o < s.p.off + (s.room + t.room) := d3
      by_cases e : o < s.p.off + s.room
      · exact .inl ⟨d1, d2, e⟩
      · exact .inr ⟨hb.trans d1, show t.p.off ≤ o by omega, show o < t.p.off + t.room by omega⟩
  · left
    rw [Act.bind_def]; simp only [Act.guard, ite_eq_right hc]

theorem split_has {w : World} {s : Sl} {xs : List Nat} (h : s.Has w.mem xs) (n : Nat) :
    (split s n w = .stop w ∧ ¬ (s.len = 0 ∧ n ≤ s.room)) ∨
    ∃ a b, split s n w = .ok (a, b) w ∧ a.Has w.mem [] ∧ b.Has w.mem [] ∧ a.room = n ∧ b.room = s.room - n ∧
      (∀ L r, From L r s → From L r a ∧ From L r b) ∧ Sep a.part b.part ∧
      ∀ c o, a.part.covers c o ∨ b.part.covers c o → s.part.covers c o := by
  unfold split
  by_cases hc : s.len = 0 ∧ n ≤ s.room
  · obtain ⟨h0, hn⟩ := hc
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by rw [← h.len]; exact h0)
    subst hx
    refine .inr ⟨⟨s.p, n, 0, s.tail⟩, ⟨s.p.add n, s.room - n, 0, s.tail⟩, ?_,
      ⟨rfl, Nat.zero_le _, fun i hi => h.owns i (Nat.lt_of_lt_of_le hi hn), fun i hi => h.vals i (Nat.lt_of_lt_of_le hi hn)⟩,
      ⟨rfl, Nat.zero_le _, fun i hi => ?_, fun i hi => ?_⟩, rfl, rfl, fun L r f => ⟨⟨f.block, f.tag, f.low, ?_, f.tail⟩,
        ⟨f.block, f.tag, ?_, ?_, f.tail⟩⟩, ?_, ?_⟩
    · rw [act_bind_ok (w' := w) (a := ()) (by simp only [Act.guard, h0, hn, and_self, ite_true])]; rfl
    · have hi : i < s.room - n := hi
      have := h.owns (n + i) (by omega)
      simp only [Ptr.add]; rw [Nat.add_assoc]; exact this
    · have hi : i < s.room - n := hi
      have := h.vals (n + i) (by omega)
      simp only [Ptr.add]; rw [Nat.add_assoc]; simpa using this
    · have := f.high; show s.p.off + n ≤ _; omega
    · have := f.low; show _ ≤ s.p.off + n; omega
    · have := f.high; show s.p.off + n + (s.room - n) ≤ _; omega
    · rintro b o ⟨_, _, h3⟩ ⟨_, h5, _⟩
      have h3 : o < s.p.off + n := h3
      have h5 : s.p.off + n ≤ o := h5
      omega
    · rintro b o (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · have h3 : o < s.p.off + n := h3
        exact ⟨h1, h2, show o < s.p.off + s.room by omega⟩
      · have h2 : s.p.off + n ≤ o := h2
        have h3 : o < s.p.off + n + (s.room - n) := h3
        exact ⟨h1, show s.p.off ≤ o by omega, show o < s.p.off + s.room by omega⟩
  · exact .inl ⟨by rw [Act.bind_def]; simp only [Act.guard, ite_eq_right hc], hc⟩

theorem neighbours_join (L : Lay) {w : World} {s t : Sl} (h1 : t.p = s.p.add s.room) (h2 : t.tail = s.tail) (h3 : s.len = s.room)
    (h4 : t.len ≤ t.room) : join L s t w = .ok ⟨s.p, s.room + t.room, s.len + t.len, s.tail⟩ w := by
  unfold join
  by_cases ht0 : t.room = 0
  · rw [ite_eq_left ht0, ht0, show t.len = 0 by omega]; rfl
  rw [ite_eq_right ht0]
  by_cases hs0 : s.room = 0
  · rw [ite_eq_left hs0, show s.len = 0 by omega, hs0, Nat.zero_add, Nat.zero_add]
    have : s.p = t.p := by rw [h1, hs0]; rfl
    rw [this, ← h2]; rfl
  rw [ite_eq_right hs0, act_bind_ok (w' := w) (a := ()) (ite_eq_left ⟨h2.symm, h3, by rw [h1]⟩)]; rfl

theorem parts_of_a_split_join (L : Lay) {w v : World} {s a b a' b' : Sl} {n : Nat} (hs : split s n w = .ok (a, b) w)
    (h1 : a'.part = a.part) (h2 : a'.tail = a.tail) (h3 : a'.len = a'.room) (h4 : b'.part = b.part) (h5 : b'.tail = b.tail)
    (h6 : b'.len ≤ b'.room) : join L a' b' v = .ok ⟨s.p, s.room, a'.len + b'.len, s.tail⟩ v := by
  unfold split at hs
  by_cases hc : s.len = 0 ∧ n ≤ s.room
  · rw [act_bind_ok (w' := w) (a := ()) (ite_eq_left hc)] at hs
    injection hs with hs
    injection hs with ha hb
    subst ha; subst hb
    simp only [Sl.part, Part.mk.injEq] at h1 h4
    rw [neighbours_join L (by rw [h4.1, h1.1, h1.2]) (by rw [h5, h2]) h3 h6, h1.1, h1.2, h4.2, h2, show n + (s.room - n) = s.room by omega]
  · rw [Act.bind_def] at hs; simp only [Act.guard, ite_eq_right hc] at hs; cases hs

def Goes {α : Type} (x : Act α) (w : World) (Q : α → Mem → Prop) : Prop :=
  x w = .stop w ∨ ∃ a m', x w = .ok a { w with mem := m' } ∧ Q a m'

theorem goes_ok {α : Type} {x : Act α} {w : World} {Q : α → Mem → Prop} {a : α} {m' : Mem}
    (h : x w = .ok a { w with mem := m' }) (hq : Q a m') : Goes x w Q := .inr ⟨a, m', h, hq⟩

theorem goes_same {E : Env} {regs : List Part} {w : World} {pool : List Sl} {spec : Spec} (h : Stage E regs w.mem pool spec) :
    Goes (pure pool) w (fun pool' m' => Stage E regs m' pool' spec ∧ Quiet E regs w.mem m') :=
  goes_ok (m' := w.mem) rfl ⟨h, quiet_refl _ _ _⟩

theorem turn_ok {E : Env} {regs : List Part} (g : Ground E regs) {w : World} {pool : List Sl} {spec : Spec}
    (h : Stage E regs w.mem pool spec) (o : Op) :
    Goes (turn E pool o) w (fun pool' m' => Stage E regs m' pool' (turnS E.srcs spec o) ∧ Quiet E regs w.mem m') := by
  cases o with
  | put i x =>
    unfold turn turnS
    rcases pick_alike (i := i) h.alike with ⟨e1, e2⟩ | ⟨s, r, e, t, e1, e2, g1, g2, g3⟩
    · simp only [e1, e2]; exact goes_same h
    · simp only [e1, e2]
      have h' := stage_perm h (pick_perm e1) (.cons g1 g2 g3)
      obtain ⟨a, s', m', q1, q2, q3, q4, q5⟩ := put_ok g1 x
      refine goes_ok (m' := m') ((act_bind_ok q1).trans rfl) ?_
      refine stage_touch g h' q2 (.inl ⟨fun b o hc => absurd hc.2.2 (by have := hc.2.1; simp only at this ⊢; omega), rfl⟩) q3 q4 ?_
        ((congrArg Part.len q3).trans g2)
      have hl := g1.len
      by_cases hr : s.len < s.room
      · rw [ite_eq_left hr] at q5; rw [ite_eq_left (by omega)]; exact q5.2
      · rw [ite_eq_right hr] at q5; rw [ite_eq_right (by omega)]
        obtain ⟨_, rfl, rfl⟩ := q5; exact g1
  | append i j =>
    unfold turn turnS
    rcases pick_alike (i := i) h.alike with ⟨e1, e2⟩ | ⟨s, r, e, t, e1, e2, g1, g2, g3⟩
    · simp only [e1, e2]; exact goes_same h
    · cases hj : E.srcs[j]? with
      | none => simp only [e1, e2, hj]; exact goes_same h
      | some y =>
        simp only [e1, e2, hj]
        have hy : y ∈ E.srcs := List.mem_of_getElem? hj
        have h' := stage_perm h (pick_perm e1) (.cons g1 g2 g3)
        obtain ⟨r₀, hr₀, f₀⟩ := h'.known s List.mem_cons_self
        obtain ⟨a, s', m', q1, q2, q3, q4, _, q5⟩ := append_ok g1 (h.srcs y hy)
          (fun k hk hc => absurd (f₀.covers hc) (g.clear y hy r₀ hr₀ _ _ (covers_off hk)))
        refine goes_ok (m' := m') ((act_bind_ok q1).trans rfl) ?_
        refine stage_touch g h' q2 (.inr ⟨y, hy, rfl⟩) q3 q4 ?_ ((congrArg Part.len q3).trans g2)
        have hl := g1.len
        have hy' := (h.srcs y hy).len
        by_cases hr : y.1.len ≤ s.room - s.len
        · rw [ite_eq_left hr] at q5; rw [ite_eq_left (by omega)]; exact q5.2
        · rw [ite_eq_right hr] at q5; rw [ite_eq_right (by omega)]
          obtain ⟨_, rfl, rfl⟩ := q5; exact g1
  | again i k =>
    unfold turn turnS
    rcases pick_alike (i := i) h.alike with ⟨e1, e2⟩ | ⟨s, r, e, t, e1, e2, g1, g2, g3⟩
    · simp only [e1, e2]; exact goes_same h
    · simp only [e1, e2]
      have h' := stage_perm h (pick_perm e1) (.cons g1 g2 g3)
      obtain ⟨a, s', m', q1, q2, q3, q4, q5⟩ := again_ok g1 k
      refine goes_ok (m' := m') ((act_bind_ok q1).trans rfl) ?_
      refine stage_touch g h' q2 (.inl ⟨fun _ _ hc => hc, rfl⟩) q3 q4 ?_ ((congrArg Part.len q3).trans g2)
      have hl := g1.len
      by_cases hr : k ≤ s.len ∧ k ≤ s.room - s.len
      · rw [ite_eq_left hr] at q5; rw [ite_eq_left (by omega)]; exact q5.2
      · rw [ite_eq_right hr] at q5; rw [ite_eq_right (by omega)]
        obtain ⟨_, rfl, rfl⟩ := q5; exact g1
  | fill i v =>
    unfold turn turnS
    rcases pick_alike (i := i) h.alike with ⟨e1, e2⟩ | ⟨s, r, e, t, e1, e2, g1, g2, g3⟩
    · simp only [e1, e2]; exact goes_same h
    · simp only [e1, e2]
      have h' := stage_perm h (pick_perm e1) (.cons g1 g2 g3)
      obtain ⟨m', q1, q2, q3⟩ := fill_ok g1 E.loop g.cap v
      refine goes_ok (m' := m') ((act_bind_ok q1).trans rfl) ?_
      refine stage_touch g h' q3 (.inl ⟨fun _ _ hc => hc, rfl⟩) rfl rfl ?_ g2
      rw [← g1.len, ← g2]; exact q2
  | split i n =>
    unfold turn turnS
    rcases pick_alike (i := i) h.alike with ⟨e1, e2⟩ | ⟨s, r, e, t, e1, e2, g1, g2, g3⟩
    · simp only [e1, e2]; exact goes_same h
    · simp only [e1, e2]
      have h' := stage_perm h (pick_perm e1) (.cons g1 g2 g3)
      rcases split_has g1 n with ⟨q1, _⟩ | ⟨a, b, q1, a1, b1, a2, b2, q3, q4, q5⟩
      · exact .inl (by rw [Act.bind_def, q1])
      · refine goes_ok (m' := w.mem) ((act_bind_ok q1).trans rfl) ⟨⟨fun x hx => ?_, ?_, .cons a1 a2 (.cons b1 (by rw [b2, g2]) g3),
          h'.owns, h'.srcs⟩, quiet_refl _ _ _⟩
        · obtain ⟨r₀, hr₀, f₀⟩ := h'.known s List.mem_cons_self
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨r₀, hr₀, (q3 _ _ f₀).1⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨r₀, hr₀, (q3 _ _ f₀).2⟩
            · exact h'.known x (List.mem_cons_of_mem _ hx)
        · have hsep := List.pairwise_cons.mp h'.sep
          refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨fun x hx b' o hc => ?_, hsep.2⟩⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact q4
            · exact fun b' o hc => hsep.1 x hx b' o (q5 _ _ (.inl hc))
          · exact hsep.1 x hx b' o (q5 _ _ (.inr hc))
  | join i j =>
    unfold turn turnS
    rcases pick_alike (i := i) h.alike with ⟨e1, e2⟩ | ⟨s, r, e, t, e1, e2, g1, g2, g3⟩
    · simp only [e1, e2]; exact goes_same h
    · simp only [e1, e2]
      rcases pick_alike (i := j) g3 with ⟨e3, e4⟩ | ⟨s₂, r₂, e', t₂, e3, e4, k1, k2, k3⟩
      · simp only [e3, e4]; exact goes_same h
      · simp only [e3, e4]
        have hp : pool.Perm (s :: s₂ :: r₂) := (pick_perm e1).trans ((pick_perm e3).cons s)
        have h' := stage_perm h hp (.cons g1 g2 (.cons k1 k2 k3))
        obtain ⟨r₀, hr₀, f₀⟩ := h'.known s List.mem_cons_self
        obtain ⟨r₁, hr₁, f₁⟩ := h'.known s₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        rcases join_ok g hr₀ hr₁ f₀ f₁ g1 k1 with q | ⟨u, q1, q2, q3, q4, q5⟩
        · exact .inl (by rw [Act.bind_def, q])
        · refine goes_ok (m' := w.mem) ((act_bind_ok q1).trans rfl) ⟨⟨fun x hx => ?_, ?_, .cons q2 (by rw [q3, g2, k2]) k3,
            h'.owns, h'.srcs⟩, quiet_refl _ _ _⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact q4.elim (fun f => ⟨r₀, hr₀, f⟩) (fun f => ⟨r₁, hr₁, f⟩)
            · exact h'.known x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
          · have hs1 := List.pairwise_cons.mp h'.sep
            have hs2 := List.pairwise_cons.mp hs1.2
            refine List.pairwise_cons.mpr ⟨fun x hx b o hc => ?_, hs2.2⟩
            exact (q5 b o hc).elim (hs1.1 x (List.mem_cons_of_mem _ hx) b o) (hs2.1 x hx b o)

theorem script_ok {E : Env} {regs : List Part} (g : Ground E regs) : ∀ (os : List Op) {w : World} {pool : List Sl} {spec : Spec},
    Stage E regs w.mem pool spec →
    Act.Ensures (script E os pool) w
      (fun pool' w' => Stage E regs w'.mem pool' (scriptS E.srcs os spec) ∧ Quiet E regs w.mem w'.mem ∧ w'.gone = w.gone)
      (fun w' => (∃ pool' spec', Stage E regs w'.mem pool' spec') ∧ Quiet E regs w.mem w'.mem ∧ w'.gone = w.gone)
  | [], w, pool, spec, h => ⟨h, quiet_refl _ _ _, rfl⟩
  | o :: os, w, pool, spec, h => by
    unfold script
    rcases turn_ok g h o with e | ⟨pool', m', e, h1, h2⟩
    · unfold Act.Ensures; rw [Act.bind_def, e]; exact ⟨⟨_, _, h⟩, quiet_refl _ _ _, rfl⟩
    · refine ensures_step e (Act.ensures_mono (script_ok g os h1) ?_ ?_)
      · rintro _ _ ⟨g1, g2, g3⟩; exact ⟨g1, quiet_trans h2 g2, g3⟩
      · rintro _ ⟨g1, g2, g3⟩; exact ⟨g1, quiet_trans h2 g2, g3⟩

theorem alone {m : Mem} {pool : List Sl} : ∀ {spec : Spec}, Alike m pool spec → pool.length = spec.length
  | _, .nil => rfl
  | _, .cons _ _ h => by simp [alone h]

def Lay.Fits (L : Lay) (m : Mem) : Prop :=
  0 < L.size ∧ ∀ p q : Ptr, (m.slotAt p.block p.off).isSome → (m.slotAt q.block q.off).isSome → L.at p = L.at q → p.block = q.block

structure Region (m : Mem) (r : Part) : Prop where
  owns : ∀ i, i < r.len → m.Owns r.ptr.block (r.ptr.off + i) r.ptr.tag
  none : ∀ i, i < r.len → m.valAt r.ptr.block (r.ptr.off + i) = none

theorem region_apart {regs : List Part} (h : regs.Pairwise Sep) {r r' : Part} (hr : r ∈ regs) (hr' : r' ∈ regs) :
    r = r' ∨ Sep r r' := by
  induction h with
  | nil => cases hr
  | cons h _ ih =>
    rcases List.mem_cons.mp hr with e | hr₁
    · rcases List.mem_cons.mp hr' with e' | hr₂
      · exact .inl (e.trans e'.symm)
      · rw [e]; exact .inr (h _ hr₂)
    · rcases List.mem_cons.mp hr' with e' | hr₂
      · rw [e']; exact .inr (h _ hr₁).symm
      · exact ih hr₁ hr₂

theorem ground_ok {E : Env} {regs : List Part} {m : Mem} (hc : 0 < E.cap) (hL : E.lay.Fits m) (hd : regs.Pairwise Sep)
    (hr : ∀ r ∈ regs, Region m r) (hs : ∀ e ∈ E.srcs, ∀ r ∈ regs, Sep e.1 r) : Ground E regs := by
  refine ⟨hc, hL.1, hs, fun r h r' h' => region_apart hd h h', fun r h r' h' h1 h2 he => ?_⟩
  have hb := hL.2 r.ptr r'.ptr (owns_some ((hr r h).owns 0 h1)) (owns_some ((hr r' h').owns 0 h2)) he
  have ho := same_place hL.1 hb he
  rcases region_apart hd h h' with e | e
  · exact e
  · exact absurd (show r'.covers r.ptr.block r.ptr.off from ⟨hb.symm, by omega, by omega⟩) (e _ _ ⟨rfl, Nat.le_refl _, by omega⟩)

def one (s : Sl) (x : Nat) : Act Part := do
  Act.guard (s.len < s.room)
  Act.write (s.p.add s.len) x
  let q ← Act.borrow (s.p.add s.len) 1 .reserved
  return ⟨q, 1⟩

theorem one_ok {w : World} {s : Sl} {xs : List Nat} (hf : w.mem.Fresh) (h : s.Has w.mem xs) (x : Nat) :
    (one s x w = .stop w ∧ s.room ≤ s.len) ∨
    ∃ q m', one s x w = .ok q { w with mem := m' } ∧ m'.Fresh ∧ q.len = 1 ∧ Full m' q ∧ m'.valAt q.ptr.block q.ptr.off = some x ∧
      ∀ b o, q.covers b o → s.part.covers b o := by
  unfold one
  by_cases hl : s.len < s.room
  · obtain ⟨m₁, e₁, h₁, _⟩ := has_write h hl x ⟨s.p, 0⟩
    have hx := h.len
    have hv : m₁.valAt s.p.block (s.p.off + s.len) = some x := by
      rw [h₁.vals s.len hl]; simp [hx]
    have hfull : Full m₁ ⟨s.p.add s.len, 1⟩ := fun i hi => by
      have hi : i = 0 := Nat.lt_one_iff.mp hi
      subst hi
      exact ⟨h₁.owns s.len hl, by show (m₁.valAt s.p.block (s.p.off + s.len)).isSome; rw [hv]; rfl⟩
    have hf₁ : Mem.Fresh m₁ := by
      cases hw : w.mem.write (s.p.add s.len) x with
      | none => simp [Act.write, Act.onMem, hw] at e₁
      | some m =>
        simp only [Act.write, Act.onMem, hw, Option.map_some] at e₁
        injection e₁ with _ e; injection e with e; subst e; exact hf.write hw
    obtain ⟨m₂, e₂, g1, g2, _, _, _, _, g3, _, _⟩ := borrow_part (w := { w with mem := m₁ }) (o := 0) (n := 1) hf₁ hfull (by simp)
    refine .inr ⟨subPart ⟨s.p.add s.len, 1⟩ 0 1 m₁.next, m₂, ?_, g1, rfl, g2, ?_, fun b o hc => ?_⟩
    · rw [act_bind_ok (w' := w) (a := ()) (ite_eq_left hl), act_bind_ok e₁]
      exact (act_bind_ok (show Act.borrow (s.p.add s.len) 1 .reserved { w with mem := m₁ } = _ from e₂)).trans rfl
    · rw [g3]; exact hv
    · obtain ⟨c1, c2, c3⟩ := hc
      have c2 : s.p.off + s.len ≤ o := c2
      have c3 : o < s.p.off + s.len + 1 := c3
      exact ⟨c1, show s.p.off ≤ o by omega, show o < s.p.off + s.room by omega⟩
  · exact .inl ⟨by rw [Act.bind_def]; simp only [Act.guard, ite_eq_right hl], by omega⟩

def zero (s : Sl) : Act Sl := do
  writeRun (s.p.add s.len) 0 (s.room - s.len)
  return { s with len := s.room }

theorem zero_ok {w : World} {s : Sl} {xs : List Nat} (h : s.Has w.mem xs) :
    ∃ m', zero s w = .ok { s with len := s.room } { w with mem := m' } ∧
      Sl.Has m' { s with len := s.room } (xs ++ List.replicate (s.room - s.len) 0) ∧ Moved w.mem m' s.part s.part := by
  have := h.fits
  obtain ⟨m₁, e₁, h₁, d₁⟩ := writeRun_ok 0 s.part (s.room - s.len) h (by omega)
  rw [show s.len + (s.room - s.len) = s.room by omega] at h₁
  exact ⟨m₁, (act_bind_ok e₁).trans rfl, h₁, d₁⟩

def spare (r : Part) : Nat × List Nat := (r.len, [])

theorem lend_from (L : Lay) (r : Part) : From L r (lend L r) := ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩

theorem lend_alike {L : Lay} {m : Mem} : ∀ {regs : List Part}, (∀ r ∈ regs, Region m r) →
    Alike m (regs.map (lend L)) (regs.map spare)
  | [], _ => .nil
  | r :: _, h => .cons ⟨rfl, Nat.zero_le _, (h r List.mem_cons_self).owns, (h r List.mem_cons_self).none⟩ rfl
      (lend_alike (fun r hr => h r (List.mem_cons_of_mem _ hr)))

theorem stage_start {E : Env} {regs : List Part} {m : Mem} (hd : regs.Pairwise Sep) (hr : ∀ r ∈ regs, Region m r)
    (hs : ∀ e ∈ E.srcs, Source m e.1 e.2) : Stage E regs m (regs.map (lend E.lay)) (regs.map spare) := by
  refine ⟨fun s h => ?_, ?_, lend_alike hr, fun r h => (hr r h).owns, hs⟩
  · obtain ⟨r, h, rfl⟩ := List.mem_map.mp h; exact ⟨r, ‹_›, lend_from _ _⟩
  · rw [List.pairwise_map]; exact hd.imp (fun h => h)

theorem slots_ok {E : Env} {regs : List Part} {w : World} (hc : 0 < E.cap) (hL : E.lay.Fits w.mem) (hd : regs.Pairwise Sep)
    (hr : ∀ r ∈ regs, Region w.mem r) (hs : ∀ e ∈ E.srcs, Source w.mem e.1 e.2 ∧ ∀ r ∈ regs, Sep e.1 r) (os : List Op) :
    Act.Ensures (script E os (regs.map (lend E.lay))) w
      (fun pool w' => Stage E regs w'.mem pool (scriptS E.srcs os (regs.map spare)) ∧ Quiet E regs w.mem w'.mem ∧
        w'.gone = w.gone)
      (fun w' => (∃ pool spec, Stage E regs w'.mem pool spec) ∧ Quiet E regs w.mem w'.mem ∧ w'.gone = w.gone) :=
  script_ok (ground_ok hc hL hd hr (fun e he => (hs e he).2)) os (stage_start hd hr (fun e he => (hs e he).1))

theorem filled_ok {w : World} {s : Sl} {xs : List Nat} (hf : w.mem.Fresh) (h : s.Has w.mem xs) :
    ∃ q m', filled s w = .ok q { w with mem := m' } ∧ m'.Fresh ∧ q.len = xs.length ∧ Full m' q ∧
      (∀ i, i < q.len → m'.valAt q.ptr.block (q.ptr.off + i) = xs[i]?) ∧ (∀ b o, q.covers b o → s.part.covers b o) ∧
      ∀ b o, ¬ s.part.covers b o → m'.slotAt b o = w.mem.slotAt b o := by
  have hx := h.len
  have hr := h.fits
  have hfull : Full w.mem ⟨s.p, s.len⟩ := fun i hi => ⟨h.owns i (Nat.lt_of_lt_of_le hi hr), by
    have hi : i < s.len := hi
    rw [h.vals i (by omega), List.getElem?_eq_getElem (by omega)]; rfl⟩
  obtain ⟨m', e, h1, h2, _, _, _, _, h3, _, h4⟩ := borrow_part (o := 0) (n := s.len) hf hfull (by simp)
  have hin : ∀ b o, (subPart ⟨s.p, s.len⟩ 0 s.len w.mem.next).covers b o → s.part.covers b o := fun b o hc =>
    ⟨hc.1, hc.2.1, Nat.lt_of_lt_of_le hc.2.2 (Nat.add_le_add_left hr _)⟩
  refine ⟨subPart ⟨s.p, s.len⟩ 0 s.len w.mem.next, m', (act_bind_ok (show Act.borrow s.p s.len .reserved w = _ from e)).trans rfl, h1, hx, h2, fun i hi => ?_, hin,
    fun b o hc => h4 b o (fun g => hc (hin b o g))⟩
  have hi : i < s.len := hi
  rw [h3]; simpa [subPart] using h.vals i (by omega)

def lentBy (b : Buf) (max : Nat) : Part := ⟨b.ptr.add b.len, min max (b.cap - b.len)⟩

def adopt (L : Lay) (b : Buf) (max i : Nat) (pool : List Sl) : Act (Buf × List Sl) :=
  match pick i pool with
  | none => Act.trap
  | some (got, pool) => do
    Act.guard (L.at got.p = L.at (b.ptr.add b.len) ∧ got.len ≤ (lentBy b max).len)
    return ({ b with len := b.len + got.len }, pool)

def appendBy (E : Env) (b : Buf) (max : Nat) (rest : List Part) (os : List Op) (i : Nat) : Act (Buf × List Sl) := do
  let pool ← script E os ((lentBy b max :: rest).map (lend E.lay))
  adopt E.lay b max i pool

theorem stage_room {E : Env} {regs : List Part} {m : Mem} {pool : List Sl} {spec : Spec} (h : Stage E regs m pool spec)
    {r : Part} (hr : r ∈ regs) {i : Nat} (hi : i < r.len) : (m.slotAt r.ptr.block (r.ptr.off + i)).isSome := owns_some (h.owns r hr i hi)

def Alone (E : Env) (regs : List Part) (b : Buf) (q : Part) : Prop :=
  ∀ o, o < b.cap → ¬ q.covers b.ptr.block o →
    (∀ r ∈ regs, ¬ r.covers b.ptr.block o) ∧ ∀ e ∈ E.srcs, ¬ e.1.covers b.ptr.block o

theorem lentBy_covers {m : Mem} {b : Buf} (h : b.Room m) (max : Nat) (B o : Nat) :
    (lentBy b max).covers B o ↔ B = b.ptr.block ∧ b.len ≤ o ∧ o < b.len + (lentBy b max).len := by
  have := h.off
  show b.ptr.block = B ∧ b.ptr.off + b.len ≤ o ∧ o < b.ptr.off + b.len + (lentBy b max).len ↔ _
  rw [this, Nat.zero_add]
  exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩

theorem lentBy_len (b : Buf) (max : Nat) : (lentBy b max).len ≤ b.cap - b.len := Nat.min_le_right _ _

theorem lender_same {E : Env} {regs : List Part} {w w' : World} {b : Buf} {xs : List Nat} {max : Nat} {pool : List Sl} {spec : Spec}
    (h : Stage E regs w'.mem pool spec) (hq : Quiet E regs w.mem w'.mem) (hb : b.Holds w.mem xs)
    (hr : lentBy b max ∈ regs) (hown : Alone E regs b (lentBy b max)) : b.Holds w'.mem xs := by
  have hbc := hb.room.len
  have hbo := hb.room.off
  have hn := lentBy_len b max
  have hsame : ∀ o, o < b.cap → ¬ (b.len ≤ o ∧ o < b.len + (lentBy b max).len) →
      w'.mem.slotAt b.ptr.block o = w.mem.slotAt b.ptr.block o := fun o ho hc => by
    obtain ⟨h1, h2⟩ := hown o ho (fun hh => hc ((lentBy_covers hb.room max _ o).mp hh).2)
    exact hq.out _ _ h1 h2
  refine ⟨⟨hbc, hbo, hb.room.root, fun o ho => ?_, fun hc => ?_⟩, hb.len, fun o ho => ?_⟩
  · by_cases hin : b.len ≤ o ∧ o < b.len + (lentBy b max).len
    · have := h.owns _ hr (o - b.len) (by omega)
      have hp : (lentBy b max).ptr.off + (o - b.len) = o := by simp only [lentBy, Ptr.add, hbo]; omega
      rw [hp] at this; exact this
    · exact (hb.room.owns o ho).of_slot (hsame o ho hin)
  · rw [exact_iff hc]
    obtain ⟨h1, h2⟩ := (exact_iff hc).mp (hb.room.exact hc)
    refine ⟨fun o ho => by rw [hq.room]; exact h1 o ho, ?_⟩
    have h3 := hq.room b.ptr.block b.cap
    rw [h2] at h3
    exact Option.not_isSome_iff_eq_none.mp (by rw [h3]; decide)
  · rw [← hb.elems o ho]; unfold Mem.valAt; rw [hsame o (by omega) (by omega)]

theorem adopt_ok {E : Env} {regs : List Part} {w w' : World} {b : Buf} {xs : List Nat} {max i : Nat}
    {pool : List Sl} {spec : Spec} (h : Stage E regs w'.mem pool spec) (hq : Quiet E regs w.mem w'.mem) (hb : b.Holds w.mem xs)
    (hL : E.lay.Fits w.mem) (hr : lentBy b max ∈ regs) (hown : Alone E regs b (lentBy b max)) :
    Act.Ensures (adopt E.lay b max i pool) w'
      (fun r v => v = w' ∧ ∃ e t, pick i spec = some (e, t) ∧ r.1.Holds v.mem (xs ++ e.2) ∧ r.1.ptr = b.ptr ∧ r.1.cap = b.cap)
      (fun v => v = w') := by
  unfold adopt
  rcases pick_alike (i := i) h.alike with ⟨e1, _⟩ | ⟨s, r, e, t, e1, e2, g1, g2, g3⟩
  · rw [e1]; rfl
  · rw [e1]
    simp only
    refine Act.ensures_bind (R := fun _ v => (E.lay.at s.p = E.lay.at (b.ptr.add b.len) ∧ s.len ≤ (lentBy b max).len) ∧ v = w')
      (Act.ensures_guard (fun hc => ⟨hc, rfl⟩) (fun _ => rfl)) ?_
    rintro _ v ⟨⟨c1, c2⟩, rfl⟩
    refine ⟨rfl, e, t, e2, ?_, rfl, rfl⟩
    have hb' := lender_same h hq hb hr hown
    have hbl := hb.len
    have hbc := hb.room.len
    have hbo := hb.room.off
    have hn := lentBy_len b max
    have hsx := g1.len
    have hsf := g1.fits
    by_cases h0 : s.len = 0
    · have he : e.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [he, List.append_nil, h0]
      exact hb'
    · have hlive : (v.mem.slotAt s.p.block s.p.off).isSome := owns_some (g1.owns 0 (by omega))
      have hlive' := stage_room h hr (i := 0) (by omega)
      rw [hq.room] at hlive hlive'
      have hblk : s.p.block = b.ptr.block := hL.2 s.p (b.ptr.add b.len) hlive hlive' c1
      have hoff : s.p.off = b.len := by
        have := same_place hL.1 (q := b.ptr.add b.len) hblk c1
        simp only [Ptr.add, hbo] at this; omega
      refine ⟨room_len hb'.room _ (by omega), by simp only [List.length_append]; omega, fun o ho => ?_⟩
      have ho : o < b.len + s.len := ho
      show v.mem.valAt b.ptr.block o = _
      by_cases hlt : o < b.len
      · rw [List.getElem?_append_left (by omega)]; exact hb'.elems o hlt
      · have := g1.vals (o - b.len) (by omega)
        rw [hblk, hoff, show b.len + (o - b.len) = o by omega] at this
        rw [List.getElem?_append_right (by omega), ← hbl]; exact this

theorem appendBy_ok {E : Env} {w : World} {b : Buf} {xs : List Nat} {max : Nat} {rest : List Part} (hc : 0 < E.cap)
    (hL : E.lay.Fits w.mem) (hb : b.Holds w.mem xs) (hfree : ∀ o, b.len ≤ o → o < b.cap → w.mem.valAt b.ptr.block o = none)
    (hd : rest.Pairwise Sep) (hr : ∀ r ∈ rest, Region w.mem r ∧ (0 < b.cap → 0 < r.len → r.ptr.block ≠ b.ptr.block))
    (hs : ∀ e ∈ E.srcs, Source w.mem e.1 e.2 ∧ (∀ r ∈ rest, Sep e.1 r) ∧ (0 < b.cap → 0 < e.1.len → e.1.ptr.block ≠ b.ptr.block))
    (os : List Op) (i : Nat) :
    Act.Ensures (appendBy E b max rest os i) w
      (fun r w' => ∃ e t, pick i (scriptS E.srcs os ((lentBy b max :: rest).map spare)) = some (e, t) ∧
        r.1.Holds w'.mem (xs ++ e.2) ∧ r.1.ptr = b.ptr ∧ r.1.cap = b.cap ∧ w'.gone = w.gone)
      (fun w' => Buf.Holds w'.mem b xs ∧ w'.gone = w.gone) := by
  have hbo := hb.room.off
  have hbc := hb.room.len
  have hlen : (lentBy b max).len ≤ b.cap - b.len := Nat.min_le_right _ _
  have hreg : Region w.mem (lentBy b max) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := hb.room.owns (b.len + i) (by omega)
      simp only [lentBy, Ptr.add, hbo]; rw [Nat.zero_add]; exact this
    · have := hfree (b.len + i) (by omega) (by omega)
      simp only [lentBy, Ptr.add, hbo]; rw [Nat.zero_add]; exact this
  have hfar : ∀ q : Part, (0 < b.cap → 0 < q.len → q.ptr.block ≠ b.ptr.block) → ∀ o, o < b.cap → ¬ q.covers b.ptr.block o :=
    fun q h o ho hc => h (by omega) (by have := hc.2.1; have := hc.2.2; omega) hc.1
  have hpos : ∀ b' o, (lentBy b max).covers b' o → b' = b.ptr.block ∧ o < b.cap := fun b' o hc => by
    obtain ⟨h1, h2, h3⟩ := (lentBy_covers hb.room max b' o).mp hc
    exact ⟨h1, by omega⟩
  have hd' : (lentBy b max :: rest).Pairwise Sep := List.pairwise_cons.mpr ⟨fun r h b' o hc hc' => by
    obtain ⟨rfl, ho⟩ := hpos _ _ hc
    exact hfar r (hr r h).2 o ho hc', hd⟩
  have hr' : ∀ r ∈ lentBy b max :: rest, Region w.mem r := fun r h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact hreg
    · exact (hr r h).1
  have hs' : ∀ e ∈ E.srcs, ∀ r ∈ lentBy b max :: rest, Sep e.1 r := fun e he r h => by
    rcases List.mem_cons.mp h with rfl | h
    · intro b' o hc hc'
      obtain ⟨rfl, ho⟩ := hpos _ _ hc'
      exact hfar e.1 (hs e he).2.2 o ho hc
    · exact (hs e he).2.1 r h
  have g := ground_ok hc hL hd' hr' hs'
  have hown : Alone E (lentBy b max :: rest) b (lentBy b max) := fun o ho hn =>
    ⟨fun r h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact hn
      · exact hfar r (hr r h).2 o ho, fun e he => hfar e.1 (hs e he).2.2 o ho⟩
  unfold appendBy
  refine Act.ensures_bind (Act.ensures_mono (script_ok g os (stage_start hd' hr' (fun e he => (hs e he).1))) (fun _ _ h => h) ?_) ?_
  · rintro w' ⟨⟨_, _, h1⟩, h2, h3⟩; exact ⟨lender_same h1 h2 hb List.mem_cons_self hown, h3⟩
  · rintro pool w' ⟨h1, h2, h3⟩
    refine Act.ensures_mono (adopt_ok h1 h2 hb hL List.mem_cons_self hown) ?_ ?_
    · rintro r v ⟨rfl, e, t, g1, g2, g3, g4⟩; exact ⟨e, t, g1, g2, g3, g4, h3⟩
    · rintro v rfl; exact ⟨lender_same h1 h2 hb List.mem_cons_self hown, h3⟩

end Core
