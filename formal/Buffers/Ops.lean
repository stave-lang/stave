import Buffers.Grow

open Model

namespace Buffers

theorem push_full {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (x : Nat) :
    Act.Ensures (push b x) w
      (fun b' w' => b'.Holds w'.mem (xs ++ [x]) ∧ Frame w b w' b' ∧ w'.gone = w.gone)
      (fun w' => w'.mem = w.mem ∧ w'.gone = w.gone) := by
  unfold push
  refine Act.ensures_bind (reserve_ok h 1) ?_
  rintro b₁ w₁ ⟨h₁, hl, hc, hf, hg, _⟩
  obtain ⟨m₂, e₂, hr₂, ht₂, hv₂⟩ := act_write (w := w₁) h₁.room (by omega : b₁.len < b₁.cap) x
  refine ensures_step e₂ ?_
  have hx := h₁.len
  refine ⟨⟨room_len hr₂ _ (by omega), by simp [hx], fun i hi => ?_⟩,
    (hf.trans (Frame.only (b' := b₁) rfl rfl (by omega) ht₂)).len _, hg⟩
  simp only at hi ⊢
  by_cases hil : i = b₁.len
  · rw [hil, hv₂, hx]; simp
  · rw [ht₂.val (.inr hil), h₁.elems i (by omega), List.getElem?_append_left (by omega)]

theorem take_last {w : World} {b : Buf} {ys : List Nat} {v : Nat} (h : b.Holds w.mem (ys ++ [v])) :
    b.len = ys.length + 1 ∧ ∃ m', Act.take (b.ptr.add (b.len - 1)) w = .ok v { w with mem := m' } ∧
      Buf.Holds m' { b with len := b.len - 1 } ys ∧ Frame w b { w with mem := m' } { b with len := b.len - 1 } := by
  have hl : b.len = ys.length + 1 := by have := h.len; simpa using this
  have hc := h.room.len
  refine ⟨hl, ?_⟩
  have hv := (holds_val h (i := b.len - 1) (by simp; omega)).2
  simp only [hl, Nat.add_sub_cancel, List.getElem_concat_length] at hv
  obtain ⟨m₁, e₁, hr₁, ht₁, _⟩ := act_take (w := w) h.room (by omega : b.len - 1 < b.cap) (by rw [hl]; exact hv)
  refine ⟨m₁, e₁, ⟨room_len hr₁ _ (by omega), by simp [hl], fun i hi => ?_⟩,
    (Frame.only (b' := b) rfl rfl (by omega) ht₁).len _⟩
  simp only at hi ⊢
  rw [ht₁.val (.inr (by omega)), h.elems i (by omega), List.getElem?_append_left (by omega)]

theorem split_last {xs : List Nat} (h : xs ≠ []) : ∃ ys v, xs = ys ++ [v] :=
  ⟨xs.dropLast, xs.getLast h, (List.dropLast_concat_getLast h).symm⟩

theorem pop_full {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) :
    Act.Ensures (pop b) w (fun r w' => r.1 = xs.getLast? ∧ r.2.Holds w'.mem xs.dropLast ∧ Frame w b w' r.2 ∧
      w'.gone = w.gone) (fun _ => False) := by
  unfold pop
  by_cases hz : b.len = 0
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero (by rw [← h.len]; exact hz)
    subst hx
    simp only [hz, ite_true]
    exact ⟨rfl, h, Frame.refl _ _, rfl⟩
  · simp only [hz, ite_false]
    obtain ⟨ys, v, rfl⟩ := split_last (xs := xs) (fun e => hz (by rw [h.len, e]; rfl))
    obtain ⟨_, m₁, e₁, h₁, hf⟩ := take_last h
    refine ensures_step e₁ ⟨by simp, by simpa using h₁, hf, rfl⟩

theorem dropTail_full {ys : List Nat} : ∀ (zs : List Nat) {w : World} {b : Buf}, b.Holds w.mem (ys ++ zs.reverse) →
    Act.Ensures (dropTail b zs.length) w
      (fun b' w' => b'.Holds w'.mem ys ∧ b'.ptr = b.ptr ∧ b'.cap = b.cap ∧ Frame w b w' b' ∧
        w'.gone = w.gone ++ zs)
      (fun w' => Others w b w' ∧ ∃ k, w'.gone = w.gone ++ zs.take k ∧
        Buf.Holds w'.mem { b with len := b.len - k } (ys ++ (zs.drop k).reverse))
  | [], w, b, h => by
    refine ⟨by simpa using h, rfl, rfl, Frame.refl _ _, by simp⟩
  | v :: zs, w, b, h => by
    rw [List.reverse_cons, ← List.append_assoc] at h
    obtain ⟨hl, m₁, e₁, h₁, hf₁⟩ := take_last h
    simp only [List.length_cons]
    unfold dropTail
    rw [ite_eq_right (by omega)]
    refine ensures_step e₁ (Act.ensures_bind (Act.ensures_mono (release_ok b.ptr.block v _) (fun _ _ h => h)
      (fun w' r => ⟨(hf₁.trans (r.frame _ rfl)).other, 1, by rw [r.gone]; simp, by
        simpa using holds_same h₁ r.same⟩)) ?_)
    rintro _ w₂ r
    have hf₂ := hf₁.trans (r.frame { b with len := b.len - 1 } rfl)
    refine Act.ensures_mono (dropTail_full zs (w := w₂) (b := { b with len := b.len - 1 }) (holds_same h₁ r.same)) ?_ ?_
    · rintro b' w' ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, hf₂.trans h4, by rw [h5, r.gone]; simp⟩
    · rintro w' ⟨h1, k, h2, h3⟩
      exact ⟨Others.trans hf₂ h1, k + 1, by rw [h2, r.gone]; simp, by
        simpa [Nat.sub_sub, Nat.add_comm 1 k] using h3⟩

theorem truncate_full {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (n : Nat) :
    Act.Ensures (truncate b n) w
      (fun b' w' => b'.Holds w'.mem (xs.take n) ∧ b'.ptr = b.ptr ∧ b'.cap = b.cap ∧ Frame w b w' b' ∧
        w'.gone = w.gone ++ (xs.drop n).reverse)
      (fun w' => Others w b w' ∧ ∃ k, w'.gone = w.gone ++ ((xs.drop n).reverse).take k ∧
        Buf.Holds w'.mem { b with len := b.len - k } (xs.take n ++ (((xs.drop n).reverse).drop k).reverse)) := by
  have hl : b.len - n = (xs.drop n).reverse.length := by rw [h.len]; simp
  unfold truncate
  rw [hl]
  exact dropTail_full _ (by simpa using h)

theorem get_full {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (i : Nat) :
    Act.Ensures (get b i) w (fun v w' => xs[i]? = some v ∧ b.Holds w'.mem xs ∧ Frame w b w' b ∧ w'.gone = w.gone)
      (fun w' => xs.length ≤ i ∧ w' = w) := by
  unfold get
  refine Act.ensures_bind (R := fun _ w' => i < b.len ∧ w = w')
    (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun hi => ⟨by rw [← h.len]; omega, rfl⟩)) ?_
  rintro _ _ ⟨hi, rfl⟩
  have hx : i < xs.length := by rw [← h.len]; exact hi
  obtain ⟨hc, hv⟩ := holds_val h hx
  obtain ⟨m₁, e₁, hr₁, ht₁, hv₁⟩ := act_read h.room hc hv
  refine ensures_of_ok e₁ ⟨List.getElem?_eq_getElem hx, ⟨hr₁, h.len, fun j hj => ?_⟩, Frame.only rfl rfl hc ht₁, rfl⟩
  by_cases hji : j = i
  · rw [hji, hv₁, List.getElem?_eq_getElem hx]
  · rw [ht₁.val (.inr hji)]; exact h.elems j hj

structure Hole (m : Mem) (b : Buf) (xs : List Nat) (i : Nat) : Prop where
  room : b.Room m
  len : b.len = xs.length
  elems : ∀ j, j < b.len → j ≠ i → m.valAt b.ptr.block j = xs[j]?

theorem hole_same {m m' : Mem} {b : Buf} {xs : List Nat} {i : Nat} (h : Hole m b xs i)
    (hs : ∀ j, m'.slotAt b.ptr.block j = m.slotAt b.ptr.block j) : Hole m' b xs i :=
  ⟨room_same h.room hs, h.len, fun j hj hne => by rw [← h.elems j hj hne]; unfold Mem.valAt; rw [hs]⟩

theorem take_hole {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) {i : Nat} (hi : i < xs.length) :
    ∃ m', Act.take (b.ptr.add i) w = .ok xs[i] { w with mem := m' } ∧ Hole m' b xs i ∧ Only w.mem m' b.ptr.block i := by
  obtain ⟨hc, hv⟩ := holds_val h hi
  obtain ⟨m₁, e₁, hr₁, ht₁, _⟩ := act_take h.room hc hv
  exact ⟨m₁, e₁, ⟨hr₁, h.len, fun j hj hne => by rw [ht₁.val (.inr hne)]; exact h.elems j hj⟩, ht₁⟩

theorem fill_hole {w : World} {b : Buf} {xs : List Nat} {i : Nat} (h : Hole w.mem b xs i) (hi : i < xs.length)
    (x : Nat) : ∃ m', Act.write (b.ptr.add i) x w = .ok () { w with mem := m' } ∧ b.Holds m' (xs.set i x) ∧
      Only w.mem m' b.ptr.block i := by
  have hl := h.len
  have hc := h.room.len
  obtain ⟨m₁, e₁, hr₁, ht₁, hv₁⟩ := act_write h.room (by omega : i < b.cap) x
  refine ⟨m₁, e₁, ⟨hr₁, by simp [hl], fun j hj => ?_⟩, ht₁⟩
  by_cases hji : j = i
  · subst hji; rw [hv₁]; simp [hi]
  · rw [ht₁.val (.inr hji), h.elems j hj hji, List.getElem?_set_ne (fun e => hji e.symm)]

theorem set_full {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (i x : Nat) :
    Act.Ensures (set b i x) w
      (fun _ w' => ∃ hi : i < xs.length, b.Holds w'.mem (xs.set i x) ∧ Frame w b w' b ∧
        w'.gone = w.gone ++ [xs[i]])
      (fun w' => Others w b w' ∧ (w'.gone = w.gone ∨ ∃ hi : i < xs.length, w'.gone = w.gone ++ [xs[i]])) := by
  unfold set
  refine Act.ensures_bind (R := fun _ w' => i < b.len ∧ w = w')
    (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun _ => ⟨fun _ _ _ _ _ => rfl, .inl rfl⟩)) ?_
  rintro _ _ ⟨hi, rfl⟩
  have hx : i < xs.length := by rw [← h.len]; exact hi
  have hc := (holds_val h hx).1
  obtain ⟨m₁, e₁, h₁, ht₁⟩ := take_hole h hx
  have hf₁ : Frame w b { w with mem := m₁ } b := Frame.only rfl rfl hc ht₁
  refine ensures_step e₁ (Act.ensures_bind (Act.ensures_mono (release_ok b.ptr.block xs[i] _) (fun _ _ h => h)
    (fun w' r => ⟨(hf₁.trans (r.frame b rfl)).other, .inr ⟨hx, r.gone⟩⟩)) ?_)
  rintro _ w₂ r
  obtain ⟨m₃, e₃, h₃, ht₃⟩ := fill_hole (w := w₂) (hole_same h₁ r.same) hx x
  exact ensures_of_ok e₃ ⟨hx, h₃, (hf₁.trans (r.frame b rfl)).trans (Frame.only rfl rfl hc ht₃), r.gone⟩

theorem setLate_full {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (i x : Nat) :
    Act.Ensures (setLate b i x) w
      (fun _ w' => ∃ hi : i < xs.length, b.Holds w'.mem (xs.set i x) ∧ Frame w b w' b ∧
        w'.gone = w.gone ++ [xs[i]])
      (fun w' => Others w b w' ∧ (w'.gone = w.gone ∨ ∃ hi : i < xs.length, w'.gone = w.gone ++ [xs[i]] ∧
        b.Holds w'.mem (xs.set i x))) := by
  unfold setLate
  refine Act.ensures_bind (R := fun _ w' => i < b.len ∧ w = w')
    (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun _ => ⟨fun _ _ _ _ _ => rfl, .inl rfl⟩)) ?_
  rintro _ _ ⟨hi, rfl⟩
  have hx : i < xs.length := by rw [← h.len]; exact hi
  have hc := (holds_val h hx).1
  obtain ⟨m₁, e₁, h₁, ht₁⟩ := take_hole h hx
  obtain ⟨m₂, e₂, h₂, ht₂⟩ := fill_hole (w := { w with mem := m₁ }) h₁ hx x
  have hf : Frame w b { w with mem := m₂ } b := Frame.trans (Frame.only rfl rfl hc ht₁) (Frame.only rfl rfl hc ht₂)
  exact ensures_step e₁ (ensures_step e₂ (Act.ensures_mono (release_ok b.ptr.block xs[i] _)
    (fun _ w' r => ⟨hx, holds_same h₂ r.same, hf.trans (r.frame b rfl), r.gone⟩)
    (fun w' r => ⟨(hf.trans (r.frame b rfl)).other, .inr ⟨hx, r.gone, holds_same h₂ r.same⟩⟩)))

theorem swap_full {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (i j : Nat) :
    Act.Ensures (swap b i j) w
      (fun _ w' => ∃ (hi : i < xs.length) (hj : j < xs.length), b.Holds w'.mem ((xs.set i xs[j]).set j xs[i]) ∧
        Frame w b w' b ∧ w'.gone = w.gone)
      (fun w' => w' = w) := by
  unfold swap
  refine Act.ensures_bind (R := fun _ w' => (i < b.len ∧ j < b.len) ∧ w = w')
    (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun _ => rfl)) ?_
  rintro _ _ ⟨⟨hi, hj⟩, rfl⟩
  have hl := h.len
  have hc := h.room.len
  have hxi : i < xs.length := by omega
  have hxj : j < xs.length := by omega
  by_cases hij : i = j
  · simp only [hij, ite_true]
    subst hij
    exact ⟨hxi, hxi, by simpa using h, Frame.refl _ _, rfl⟩
  · simp only [hij, ite_false]
    obtain ⟨m₁, e₁, h₁, ht₁⟩ := take_hole h hxi
    have hv : m₁.valAt b.ptr.block j = some xs[j] := by
      rw [h₁.elems j hj (fun e => hij e.symm), List.getElem?_eq_getElem hxj]
    obtain ⟨m₂, e₂, hr₂, ht₂, hv₂⟩ := act_take (w := { w with mem := m₁ }) h₁.room (by omega : j < b.cap) hv
    obtain ⟨m₃, e₃, hr₃, ht₃, hv₃⟩ := act_write (w := { w with mem := m₂ }) hr₂ (by omega : i < b.cap) xs[j]
    have h₃ : Hole m₃ b (xs.set i xs[j]) j := ⟨hr₃, by simp [hl], fun k hk hne => by
      by_cases hki : k = i
      · subst hki; rw [hv₃]; simp [hxi]
      · rw [ht₃.val (.inr hki), ht₂.val (.inr hne), h₁.elems k hk hki, List.getElem?_set_ne (fun e => hki e.symm)]⟩
    obtain ⟨m₄, e₄, h₄, ht₄⟩ := fill_hole (w := { w with mem := m₃ }) h₃ (by simp [hxj]) xs[i]
    refine ensures_step e₁ (ensures_step e₂ (ensures_step e₃ (ensures_of_ok e₄ ⟨hxi, hxj, h₄, ?_, rfl⟩)))
    exact Frame.trans (Frame.only (b' := b) rfl rfl (by omega) ht₁) (Frame.trans (Frame.only (b' := b) rfl rfl (by omega) ht₂)
      (Frame.trans (Frame.only (b' := b) rfl rfl (by omega) ht₃) (Frame.only (b' := b) rfl rfl (by omega) ht₄)))

theorem swapRemove_full {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (i : Nat) :
    Act.Ensures (swapRemove b i) w
      (fun r w' => ∃ hi : i < xs.length, r.1 = xs[i] ∧
        r.2.Holds w'.mem ((xs.set i (xs[xs.length - 1]'(by omega))).take (xs.length - 1)) ∧
        Frame w b w' r.2 ∧ w'.gone = w.gone)
      (fun w' => w' = w) := by
  unfold swapRemove
  refine Act.ensures_bind (R := fun _ w' => i < b.len ∧ w = w')
    (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun _ => rfl)) ?_
  rintro _ _ ⟨hi, rfl⟩
  have hl := h.len
  have hc := h.room.len
  have hxi : i < xs.length := by omega
  obtain ⟨m₁, e₁, h₁, ht₁⟩ := take_hole h hxi
  refine ensures_step e₁ ?_
  have hf₁ : Frame w b { w with mem := m₁ } b := Frame.only rfl rfl (by omega) ht₁
  by_cases hij : i = b.len - 1
  · simp only [hij, ne_eq, not_true, ite_false]
    refine ⟨by omega, rfl, ⟨room_len h₁.room _ (by omega), by simp [hl], fun k hk => ?_⟩, hf₁.len _, rfl⟩
    simp only at hk ⊢
    rw [h₁.elems k (by omega) (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_set_ne (by omega)]
  · simp only [hij, ne_eq, not_false_eq_true, ite_true]
    have hv : m₁.valAt b.ptr.block (b.len - 1) = some (xs[xs.length - 1]'(by omega)) := by
      rw [h₁.elems _ (by omega) (fun e => hij e.symm), List.getElem?_eq_getElem (by omega)]; simp only [hl]
    obtain ⟨m₂, e₂, hr₂, ht₂, hv₂⟩ := act_take (w := { w with mem := m₁ }) h₁.room (by omega : b.len - 1 < b.cap) hv
    obtain ⟨m₃, e₃, hr₃, ht₃, hv₃⟩ := act_write (w := { w with mem := m₂ }) hr₂ (by omega : i < b.cap)
      (xs[xs.length - 1]'(by omega))
    refine ensures_step e₂ (ensures_step e₃ ⟨hxi, rfl, ⟨room_len hr₃ _ (by omega), by simp [hl], fun k hk => ?_⟩, ?_, rfl⟩)
    · simp only at hk ⊢
      rw [List.getElem?_take_of_lt (by omega)]
      by_cases hki : k = i
      · subst hki; rw [hv₃]; simp [hxi]
      · rw [ht₃.val (.inr hki), ht₂.val (.inr (by omega)), h₁.elems k (by omega) hki,
          List.getElem?_set_ne (fun e => hki e.symm)]
    · exact Frame.len (Frame.trans hf₁ (Frame.trans (Frame.only (b' := b) rfl rfl (by omega) ht₂)
        (Frame.only (b' := b) rfl rfl (by omega) ht₃))) _

theorem dropBuf_full {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) :
    Act.Ensures (dropBuf b) w
      (fun _ w' => Frame w b w' ⟨b.ptr, 0, 0⟩ ∧ w'.gone = w.gone ++ xs.reverse)
      (fun w' => Others w b w' ∧ ∃ k, w'.gone = w.gone ++ xs.reverse.take k) := by
  unfold dropBuf
  refine Act.ensures_bind (Act.ensures_mono (truncate_full h 0) (fun _ _ h => h)
    (fun w' ⟨h1, k, h2, _⟩ => ⟨h1, k, by simpa using h2⟩)) ?_
  rintro b₁ w₁ ⟨h₁, _, _, hf₁, hg₁⟩
  have hg₁ : w₁.gone = w.gone ++ xs.reverse := by simpa using hg₁
  by_cases hc : b₁.cap = 0
  · simp only [hc, ne_eq, not_true, ite_false]
    exact ⟨⟨hf₁.size, hf₁.ask, hf₁.fresh, fun h => absurd h (Nat.lt_irrefl _), hf₁.other, fun B hB _ =>
      hf₁.gone B hB (fun hm => by have := hm.1; omega)⟩, hg₁⟩
  · simp only [hc, ne_eq, not_false_eq_true, ite_true]
    obtain ⟨m₂, e₂, hl₂, _, ho₂, hd₂, hr₂⟩ := act_free h₁.room (by omega)
    refine ensures_of_ok e₂ ⟨Frame.trans hf₁ ⟨Nat.le_of_eq hl₂.symm, rfl, hr₂, fun h => absurd h (Nat.lt_irrefl _),
      fun B i _ hn _ => ho₂ B i (fun e => hn ⟨by omega, e⟩), fun B hB _ => ?_⟩, hg₁⟩
    show alive m₂ B = false
    rw [hd₂]
    split
    · rfl
    · rename_i hm
      exact hB.elim (fun g => absurd g.2 hm) id

end Buffers
