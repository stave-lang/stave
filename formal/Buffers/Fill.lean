import Buffers.Ops

open Model

namespace Buffers

def withCapacity (n : Nat) : Act Buf := if n = 0 then pure Buf.fresh else growTo Buf.fresh n

def fillNext (f : Nat → Act Nat) (b : Buf) : Nat → Act Buf
  | 0 => pure b
  | k + 1 => do
    let x ← f b.len
    Act.write (b.ptr.add b.len) x
    fillNext f { b with len := b.len + 1 } k

def fromFn (n : Nat) (f : Nat → Act Nat) : Act Buf := do
  let b ← withCapacity n
  fillNext f b n

def fillAt (f : Nat → Act Nat) (b : Buf) : List Nat → Act Unit
  | [] => pure ()
  | i :: is => do
    let x ← f i
    Act.write (b.ptr.add i) x
    fillAt f b is

def fromFnAny (n : Nat) (order : List Nat) (f : Nat → Act Nat) : Act Buf := do
  let b ← withCapacity n
  fillAt f b order
  return { b with len := n }

structure Elsewhere (L : Nat) (v v' : World) : Prop where
  gone : v'.gone = v.gone
  ask : v'.ask = v.ask
  fresh : v.mem.Fresh → v'.mem.Fresh
  same : ∀ B i, B ≠ L → v'.mem.slotAt B i = v.mem.slotAt B i

structure Polite (f : Nat → Act Nat) (P : Nat → Nat → Prop) (L : Nat) (I S : World → Prop) : Prop where
  steady : ∀ v v', Elsewhere L v v' → I v → I v'
  stops : ∀ v, I v → S v
  call : ∀ i v, L < v.mem.blocks.length → I v → Act.Ensures (f i) v (fun x v' => P i x ∧ I v' ∧
    v.mem.blocks.length ≤ v'.mem.blocks.length ∧ ∀ j, v'.mem.slotAt L j = v.mem.slotAt L j) S

theorem withCapacity_ok (w : World) (n : Nat) :
    Act.Ensures (withCapacity n) w
      (fun b w' => b.Holds w'.mem [] ∧ b.cap = n ∧ (0 < n → b.ptr.block = w.mem.blocks.length) ∧
        Elsewhere w.mem.blocks.length w w')
      (Elsewhere w.mem.blocks.length w) := by
  have hh : Buf.fresh.Holds w.mem [] :=
    ⟨⟨Nat.le_refl _, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl _)⟩, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  unfold withCapacity
  split
  · rename_i h0
    exact ⟨hh, h0.symm, fun h => by omega, rfl, rfl, id, fun _ _ _ => rfl⟩
  · have hn : 0 < n := by omega
    unfold growTo
    refine Act.ensures_bind (R := fun r w' => Elsewhere w.mem.blocks.length w w' ∧ match r with
      | none => True
      | some p => p = (w.mem.alloc n).1 ∧ w'.mem = (w.mem.alloc n).2)
      (ensures_alloc ⟨⟨rfl, rfl, id, fun _ _ _ => rfl⟩, trivial⟩
        ⟨⟨rfl, rfl, fun hf => hf.alloc n, fun B i hB => alloc_elsewhere hB⟩, rfl, rfl⟩) ?_
    rintro r w₁ ⟨hg, hr⟩
    cases r with
    | none => exact hg
    | some p =>
      obtain ⟨rfl, hm⟩ := hr
      have hz : Buf.fresh.cap = 0 := rfl
      simp only [hz, ite_true]
      exact ⟨⟨by rw [hm]; exact alloc_room w.mem n 0 (Nat.zero_le _), rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, rfl,
        fun _ => rfl, hg⟩

theorem only_elsewhere {v : World} {m : Mem} {L o : Nat} (h : Only v.mem m L o) :
    Elsewhere L v { v with mem := m } := ⟨rfl, rfl, h.fresh, fun B i hB => h.other B i (.inl hB)⟩

theorem fillNext_ok {f : Nat → Act Nat} {P : Nat → Nat → Prop} {I S : World → Prop} :
    ∀ (k : Nat) {b : Buf} {xs : List Nat} {w : World},
    b.Holds w.mem xs → b.len + k ≤ b.cap → I w → (0 < k → Polite f P b.ptr.block I S) →
    (∀ i (h : i < xs.length), P i xs[i]) →
    Act.Ensures (fillNext f b k) w
      (fun b' w' => ∃ ys, b'.Holds w'.mem ys ∧ ys.length = xs.length + k ∧ (∀ i (h : i < ys.length), P i ys[i]) ∧ I w')
      S
  | 0, b, xs, w, h, _, hI, _, hP => ⟨xs, h, rfl, hP, hI⟩
  | k + 1, b, xs, w, h, hc, hI, hf, hP => by
    unfold fillNext
    have hlt := room_lt h.room (by omega)
    refine Act.ensures_bind ((hf (by omega)).call b.len w hlt hI) ?_
    rintro x w₁ ⟨hx, hI₁, _, hs⟩
    obtain ⟨m₂, e₂, hr₂, ht₂, hv₂⟩ := act_write (w := w₁) (room_same h.room hs) (by omega : b.len < b.cap) x
    refine ensures_step e₂ ?_
    have hl := h.len
    refine Act.ensures_mono (fillNext_ok k (b := { b with len := b.len + 1 }) (xs := xs ++ [x])
      ⟨room_len hr₂ _ (by omega), by simp [hl], fun i hi => ?_⟩ (by simp only; omega)
      ((hf (by omega)).steady _ _ (only_elsewhere ht₂) hI₁) (fun _ => hf (by omega)) (fun i hi => ?_)) ?_ (fun _ h => h)
    · simp only at hi ⊢
      by_cases hil : i = b.len
      · rw [hil, hv₂, hl]; simp
      · rw [ht₂.val (.inr hil), List.getElem?_append_left (by omega), ← h.elems i (by omega)]
        unfold Mem.valAt; rw [hs]
    · by_cases hil : i < xs.length
      · rw [List.getElem_append_left hil]; exact hP i hil
      · have : i = xs.length := by simp at hi; omega
        subst this
        rw [List.getElem_concat_length rfl, ← hl]; exact hx
    · rintro b' w' ⟨ys, h1, h2, h3, h4⟩
      exact ⟨ys, h1, by rw [h2]; simp; omega, h3, h4⟩

theorem fromFn_ok {w : World} {n : Nat} {f : Nat → Act Nat} {P : Nat → Nat → Prop} {I S : World → Prop}
    (hf : Polite f P w.mem.blocks.length I S) (hI : I w) :
    Act.Ensures (fromFn n f) w
      (fun b w' => ∃ ys, b.Holds w'.mem ys ∧ ys.length = n ∧ (∀ i (h : i < ys.length), P i ys[i]) ∧ I w') S := by
  unfold fromFn
  refine Act.ensures_bind (Act.ensures_mono (withCapacity_ok w n) (fun _ _ h => h)
    (fun _ h => hf.stops _ (hf.steady _ _ h hI))) ?_
  rintro b w₁ ⟨h1, h2, h3, h4⟩
  have hl : b.len = 0 := h1.len
  refine Act.ensures_mono (fillNext_ok n h1 (by omega) (hf.steady _ _ h4 hI) (fun hn => by rw [h3 hn]; exact hf)
    (fun _ h => absurd h (Nat.not_lt_zero _))) ?_ (fun _ h => h)
  rintro b' w' ⟨ys, g1, g2, g3, g4⟩
  exact ⟨ys, g1, by simpa using g2, g3, g4⟩

theorem fillAt_ok {f : Nat → Act Nat} {P : Nat → Nat → Prop} {I S : World → Prop} :
    ∀ (is : List Nat) {b : Buf} {w : World}, b.Room w.mem → I w → (∀ i ∈ is, i < b.cap) →
    (is ≠ [] → Polite f P b.ptr.block I S) →
    Act.Ensures (fillAt f b is) w
      (fun _ w' => b.Room w'.mem ∧ I w' ∧ ∀ i, i < b.cap →
        (i ∈ is ∨ ∃ x, w.mem.valAt b.ptr.block i = some x ∧ P i x) → ∃ x, w'.mem.valAt b.ptr.block i = some x ∧ P i x) S
  | [], b, w, h, hI, _, _ => ⟨h, hI, fun _ _ h => h.elim (fun g => absurd g List.not_mem_nil) id⟩
  | j :: is, b, w, h, hI, hc, hf => by
    unfold fillAt
    have hj := hc j List.mem_cons_self
    have hlt := room_lt h (by omega)
    have hp := hf (List.cons_ne_nil _ _)
    refine Act.ensures_bind (hp.call j w hlt hI) ?_
    rintro x w₁ ⟨hx, hI₁, _, hs⟩
    obtain ⟨m₂, e₂, hr₂, ht₂, hv₂⟩ := act_write (w := w₁) (room_same h hs) hj x
    refine ensures_step e₂ (Act.ensures_mono (fillAt_ok is (w := { w₁ with mem := m₂ }) hr₂
      (hp.steady _ _ (only_elsewhere ht₂) hI₁)
      (fun i hi => hc i (List.mem_cons_of_mem _ hi)) (fun _ => hp)) ?_ (fun _ h => h))
    rintro _ w' ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i hi hdone => h3 i hi ?_⟩
    by_cases hij : i = j
    · right; rw [hij]; exact ⟨x, hv₂, hx⟩
    · rcases hdone with hd | ⟨y, hy, hp⟩
      · exact .inl ((List.mem_cons.mp hd).resolve_left hij)
      · right
        refine ⟨y, ?_, hp⟩
        rw [ht₂.val (.inr hij), ← hy]; unfold Mem.valAt; rw [hs]

theorem fromFnAny_ok {w : World} {n : Nat} {order : List Nat} (hord : order.Perm (List.range n)) {f : Nat → Act Nat}
    {P : Nat → Nat → Prop} {I S : World → Prop} (hf : Polite f P w.mem.blocks.length I S) (hI : I w) :
    Act.Ensures (fromFnAny n order f) w
      (fun b w' => ∃ ys, b.Holds w'.mem ys ∧ ys.length = n ∧ (∀ i (h : i < ys.length), P i ys[i]) ∧ I w') S := by
  have hmem : ∀ i, i ∈ order ↔ i < n := fun i => by rw [hord.mem_iff, List.mem_range]
  unfold fromFnAny
  refine Act.ensures_bind (Act.ensures_mono (withCapacity_ok w n) (fun _ _ h => h)
    (fun _ h => hf.stops _ (hf.steady _ _ h hI))) ?_
  rintro b w₁ ⟨h1, h2, h3, h4⟩
  refine Act.ensures_bind (fillAt_ok (P := P) order h1.room (hf.steady _ _ h4 hI)
    (fun i hi => by rw [h2]; exact (hmem i).mp hi) (fun hne => ?_)) ?_
  · have hn : 0 < n := by
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
      have := (hmem i).mp hi; omega
    rw [h3 hn]; exact hf
  · rintro _ w₂ ⟨g1, g2, g3⟩
    have hall : ∀ i, i < n → ∃ x, w₂.mem.valAt b.ptr.block i = some x ∧ P i x := fun i hi =>
      g3 i (by omega) (.inl ((hmem i).mpr hi))
    refine ⟨(List.range n).map (fun i => (w₂.mem.valAt b.ptr.block i).getD 0),
      ⟨room_len g1 n (by omega), by simp, fun i hi => ?_⟩, by simp, fun i hi => ?_, g2⟩
    · simp only at hi ⊢
      obtain ⟨x, hx, _⟩ := hall i hi
      rw [List.getElem?_map, List.getElem?_range hi, hx]; simp [hx]
    · simp only [List.length_map, List.length_range] at hi
      obtain ⟨x, hx, hp⟩ := hall i hi
      simp only [List.getElem_map, List.getElem_range, hx, Option.getD_some]
      exact hp

theorem ensures_both {α : Type} {x : Act α} {w : World} {Q Q' : α → World → Prop} {S S' : World → Prop}
    (h : Act.Ensures x w Q S) (h' : Act.Ensures x w Q' S') :
    Act.Ensures x w (fun a v => Q a v ∧ Q' a v) (fun v => S v ∧ S' v) := by
  unfold Act.Ensures at *
  cases e : x w with
  | ok a v => rw [e] at h h'; exact ⟨h, h'⟩
  | stop v => rw [e] at h h'; exact ⟨h, h'⟩
  | ub => rw [e] at h; exact h

theorem get_only {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (i : Nat) :
    Act.Ensures (get b i) w (fun _ w' => 0 < b.cap ∧ Only w.mem w'.mem b.ptr.block i) := by
  unfold get
  refine Act.ensures_bind (R := fun _ w' => i < b.len ∧ w = w')
    (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun _ => trivial)) ?_
  rintro _ _ ⟨hi, rfl⟩
  obtain ⟨hc, hv⟩ := holds_val h (by rw [← h.len]; exact hi)
  obtain ⟨m₁, e₁, _, ht₁, _⟩ := act_read h.room hc hv
  exact ensures_of_ok e₁ ⟨by omega, ht₁⟩

theorem copier_polite {w : World} {c : Buf} {zs : List Nat} (hc : c.Holds w.mem zs) (g : Nat → Nat) :
    Polite (fun i => do let v ← get c i; return g v) (fun i x => ∃ v, zs[i]? = some v ∧ x = g v) w.mem.blocks.length
      (fun v => c.Holds v.mem zs ∧ v.gone = w.gone) (fun v => v.gone = w.gone) := by
  have hsame : ∀ {m m' : Mem}, c.Holds m zs → (∀ B i, B ≠ w.mem.blocks.length → m'.slotAt B i = m.slotAt B i) →
      c.Holds m' zs := fun h hs => by
    by_cases hz : c.cap = 0
    · exact ⟨⟨h.room.len, h.room.off, h.room.root, fun i hi => by omega, fun hp => by omega⟩, h.len, fun i hi => by
        have := h.room.len; omega⟩
    · exact holds_same h (fun i => hs _ i (Nat.ne_of_lt (room_lt hc.room (by omega))))
  refine ⟨fun v v' he ⟨h1, h2⟩ => ⟨hsame h1 he.same, he.gone.trans h2⟩, fun _ h => h.2, fun i v hL ⟨h1, h2⟩ => ?_⟩
  refine Act.ensures_bind (Act.ensures_mono (ensures_both (get_full h1 i) (get_only h1 i)) (fun _ _ h => h)
    (fun v' h => by rw [h.1.2]; exact h2)) ?_
  rintro x v' ⟨⟨g1, g2, g3, g4⟩, g5, g6⟩
  exact ⟨⟨x, g1, rfl⟩, ⟨g2, g4.trans h2⟩, g3.size, fun j => g6.other _ _ (.inl (Nat.ne_of_gt (room_lt hc.room g5)))⟩

theorem fromFn_copies {w : World} {c : Buf} {zs : List Nat} (hc : c.Holds w.mem zs) (g : Nat → Nat) (n : Nat) :
    Act.Ensures (fromFn n (fun i => do let v ← get c i; return g v)) w
      (fun b w' => b.Holds w'.mem ((zs.take n).map g) ∧ c.Holds w'.mem zs ∧ w'.gone = w.gone)
      (fun w' => w'.gone = w.gone) := by
  refine Act.ensures_mono (fromFn_ok (copier_polite hc g) ⟨hc, rfl⟩) ?_ (fun _ h => h)
  rintro b w' ⟨ys, h1, h2, h3, h4, h5⟩
  have : ys = (zs.take n).map g := by
    refine List.ext_getElem? (fun i => ?_)
    by_cases hi : i < ys.length
    · obtain ⟨v, hv, he⟩ := h3 i hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_map, List.getElem?_take_of_lt (by omega), hv, he]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  exact ⟨this ▸ h1, h4, h5⟩

theorem dropper_polite (w : World) (d g : Nat → Nat) (L : Nat) :
    Polite (fun i => do release L (d i); return g i) (fun i x => x = g i) L
      (fun v => ∃ ds, v.gone = w.gone ++ ds ∧ ∀ x ∈ ds, ∃ i, x = d i)
      (fun v => ∃ ds, v.gone = w.gone ++ ds ∧ ∀ x ∈ ds, ∃ i, x = d i) := by
  refine ⟨fun v v' he ⟨ds, h1, h2⟩ => ⟨ds, he.gone.trans h1, h2⟩, fun _ h => h, fun i v _ ⟨ds, h1, h2⟩ => ?_⟩
  have key : ∀ v', Released L (d i) v v' → ∃ ds, v'.gone = w.gone ++ ds ∧ ∀ x ∈ ds, ∃ i, x = d i := fun v' r =>
    ⟨ds ++ [d i], by rw [r.gone, h1, List.append_assoc], fun x hx => (List.mem_append.mp hx).elim (h2 x)
      (fun h => ⟨i, List.mem_singleton.mp h⟩)⟩
  refine Act.ensures_bind (Act.ensures_mono (release_ok L (d i) v) (fun _ _ h => h) key) ?_
  exact fun _ v' r => ⟨rfl, key v' r, (r.frame ⟨⟨L, 0, []⟩, 0, 0⟩ rfl).size, r.same⟩

end Buffers
