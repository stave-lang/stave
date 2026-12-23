import Buffers.Parts

open Model

namespace Buffers

def ascend (n : Nat) : List Nat → Bool
  | [] => true
  | [a] => a ≤ n
  | a :: b :: rest => a ≤ b && ascend n (b :: rest)

def spans : List Nat → List (Nat × Nat)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b - a) :: spans (b :: rest)

def lendAll (q : Part) : List (Nat × Nat) → Act (List Part)
  | [] => pure []
  | (o, n) :: rs => do
    let a ← Act.borrow (q.ptr.add o) n .reserved
    let ps ← lendAll q rs
    return ⟨a, n⟩ :: ps

def splitMany (q : Part) (offs : List Nat) : Act (List Part) := do
  Act.guard (ascend q.len offs = true)
  lendAll q (spans offs)

inductive Matched {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Matched R [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} : R x y → Matched R xs ys → Matched R (x :: xs) (y :: ys)

theorem Matched.get {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Matched R xs ys) :
    ys.length = xs.length ∧ ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ R x y := by
  induction h with
  | nil => exact ⟨rfl, fun i x h => by simp at h⟩
  | cons h1 _ ih =>
    refine ⟨by simp [ih.1], fun i x h => ?_⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; subst h; exact ⟨_, rfl, h1⟩
    | succ i => simp only [List.getElem?_cons_succ] at h ⊢; exact ih.2 i x h

def SubOf (q : Part) (r : Nat × Nat) (p : Part) : Prop :=
  p.ptr.block = q.ptr.block ∧ p.ptr.off = q.ptr.off + r.1 ∧ p.len = r.2 ∧ Above q.ptr.tag p.ptr.tag

theorem lendAll_ok {q : Part} : ∀ (rs : List (Nat × Nat)) {w : World}, w.mem.Fresh →
    (∀ r ∈ rs, Full w.mem ⟨q.ptr.add r.1, r.2⟩) → ∃ ps m', lendAll q rs w = .ok ps { w with mem := m' } ∧ m'.Fresh ∧
      Matched (SubOf q) rs ps ∧ (∀ p ∈ ps, Full m' p) ∧ ∀ p, Full w.mem p → Full m' p
  | [], w, hf, _ => ⟨[], w.mem, rfl, hf, .nil, fun _ h => absurd h List.not_mem_nil, fun _ h => h⟩
  | (o, n) :: rs, w, hf, hr => by
    obtain ⟨m₁, e₁, f₁, a₁, k₁, _⟩ := borrow_part (o := 0) (n := n) hf (hr (o, n) List.mem_cons_self)
      (Nat.le_of_eq (Nat.zero_add _))
    obtain ⟨ps, m₂, e₂, f₂, s₂, a₂, k₂⟩ := lendAll_ok rs (w := { w with mem := m₁ }) f₁
      (fun r hm => k₁ _ (hr r (List.mem_cons_of_mem _ hm)))
    refine ⟨subPart ⟨q.ptr.add o, n⟩ 0 n w.mem.next :: ps, m₂, ?_, f₂, .cons ⟨rfl, rfl, rfl, List.suffix_cons _ _⟩ s₂, ?_,
      fun p hp => k₂ p (k₁ p hp)⟩
    · unfold lendAll
      rw [act_bind_ok (show Act.borrow (q.ptr.add o) n .reserved w = _ from e₁), act_bind_ok e₂]; rfl
    · intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · rw [hp]; exact k₂ _ a₁
      · exact a₂ p hp

theorem matched_mem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Matched R xs ys) {y : β}
    (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons h1 _ ih =>
    rcases List.mem_cons.mp hy with e | hy
    · rw [e]; exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨x, hx, h2⟩ := ih hy; exact ⟨x, List.mem_cons_of_mem _ hx, h2⟩

theorem matched_pairwise {α β : Type} {R : α → β → Prop} {S : α → α → Prop} {T : β → β → Prop}
    (hst : ∀ a a' b b', R a b → R a' b' → S a a' → T b b') {xs : List α} {ys : List β} (h : Matched R xs ys)
    (hp : xs.Pairwise S) : ys.Pairwise T := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 ih =>
    rw [List.pairwise_cons] at hp
    refine .cons (fun y hy => ?_) (ih hp.2)
    obtain ⟨x, hx, h3⟩ := matched_mem h2 hy
    exact hst _ _ _ _ h1 h3 (hp.1 x hx)

theorem lend_apart {w : World} {q : Part} {rs : List (Nat × Nat)} (hf : w.mem.Fresh)
    (hr : ∀ r ∈ rs, Full w.mem ⟨q.ptr.add r.1, r.2⟩) (hd : rs.Pairwise (fun r s => r.1 + r.2 ≤ s.1)) :
    ∃ ps m', lendAll q rs w = .ok ps { w with mem := m' } ∧ m'.Fresh ∧ Matched (SubOf q) rs ps ∧ ps.Pairwise Apart ∧
      ∀ as, (∀ a ∈ as, ∃ p ∈ ps, Through p a) → ∃ m, m'.accesses as = some m ∧ (∀ p ∈ ps, Full m p) ∧
        ∀ p, Full w.mem p → p.ptr.tag = q.ptr.tag → Full m p := by
  obtain ⟨ps, m', e, f', s', a', k'⟩ := lendAll_ok rs hf hr
  have hd' : ps.Pairwise Apart := matched_pairwise (fun r s p p' h1 h2 h3 =>
    .inr (.inl (by have := h1.2.1; have := h1.2.2.1; have := h2.2.1; omega))) s' hd
  refine ⟨ps, m', e, f', s', hd', fun as has => ?_⟩
  obtain ⟨m, e₂, g1, g2, g3⟩ := accesses_parts hd' as (m := m') a' has
  exact ⟨m, e₂, g1, fun p hp ht => parent_full (k' p hp) g2 g1 (fun p' hp' => by
    obtain ⟨r, _, hr⟩ := matched_mem s' hp'; rw [ht]; exact hr.2.2.2) g3⟩

theorem full_sub {m : Mem} {q : Part} (h : Full m q) {o n : Nat} (hr : o + n ≤ q.len) : Full m ⟨q.ptr.add o, n⟩ := by
  intro i hi
  simp only [Ptr.add] at hi ⊢
  rw [Nat.add_assoc]
  exact h (o + i) (by omega)

theorem spans_ok {n : Nat} : ∀ (a : Nat) (os : List Nat), ascend n (a :: os) = true →
    a ≤ n ∧ (∀ r ∈ spans (a :: os), a ≤ r.1 ∧ r.1 + r.2 ≤ n) ∧ (spans (a :: os)).Pairwise (fun r s => r.1 + r.2 ≤ s.1)
  | a, [], h => ⟨by simpa [ascend] using h, by simp [spans], by simp [spans]⟩
  | a, b :: os, h => by
    simp only [ascend, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := spans_ok b os h.2
    have hab := h.1
    refine ⟨by omega, ?_, ?_⟩
    · intro r hr
      simp only [spans] at hr
      rcases List.mem_cons.mp hr with e | hr
      · rw [e]; exact ⟨Nat.le_refl _, by simp only; omega⟩
      · have := h2 r hr; exact ⟨by omega, this.2⟩
    · simp only [spans]
      refine .cons (fun r hr => ?_) h3
      have := (h2 r hr).1
      simp only; omega

theorem spans_length : ∀ (offs : List Nat), (spans offs).length = offs.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by simp only [spans, List.length_cons]; have := spans_length (b :: rest); simp at this; omega

theorem spans_get : ∀ (offs : List Nat) (c : Nat) (h : c + 1 < offs.length),
    (spans offs)[c]? = some (offs[c], offs[c + 1] - offs[c])
  | a :: b :: rest, 0, _ => rfl
  | a :: b :: rest, c + 1, h => by
    simp only [spans, List.getElem?_cons_succ]
    exact spans_get (b :: rest) c (by simp only [List.length_cons] at h ⊢; omega)

theorem splitMany_accepts {w : World} {q : Part} (hf : w.mem.Fresh) (h : Full w.mem q) {offs : List Nat}
    (ha : ascend q.len offs = true) : ∃ ps m', splitMany q offs w = .ok ps { w with mem := m' } := by
  have hs : ∀ r ∈ spans offs, r.1 + r.2 ≤ q.len := by
    cases offs with
    | nil => simp [spans]
    | cons a os => exact fun r hr => ((spans_ok a os ha).2.1 r hr).2
  obtain ⟨ps, m', e, _⟩ := lendAll_ok (q := q) (spans offs) hf (fun r hr => full_sub h (hs r hr))
  refine ⟨ps, m', ?_⟩
  unfold splitMany
  rw [act_bind_ok (show Act.guard (ascend q.len offs = true) w = .ok () w by simp [Act.guard, ha])]
  exact e

theorem splitMany_refuses {w : World} {q : Part} {offs : List Nat} (ha : ascend q.len offs = false) :
    splitMany q offs w = .stop w := by
  unfold splitMany
  rw [Act.bind_def]
  simp [Act.guard, ha]

theorem splitMany_ok {w : World} {q : Part} (hf : w.mem.Fresh) (h : Full w.mem q) (offs : List Nat) :
    Act.Ensures (splitMany q offs) w (fun ps w' => ps.length = offs.length - 1 ∧
      (∀ (c : Nat) (hc : c + 1 < offs.length), ∃ p, ps[c]? = some p ∧ SubOf q (offs[c], offs[c + 1] - offs[c]) p) ∧
      ps.Pairwise Apart ∧
      w'.mem.Fresh ∧ ∀ as, (∀ a ∈ as, ∃ p ∈ ps, Through p a) →
        ∃ m, w'.mem.accesses as = some m ∧ (∀ p ∈ ps, Full m p) ∧ Full m q) (fun w' => w' = w) := by
  unfold splitMany
  refine Act.ensures_bind (R := fun _ w' => ascend q.len offs = true ∧ w = w')
    (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun _ => rfl)) ?_
  rintro _ _ ⟨ha, rfl⟩
  have hs : (∀ r ∈ spans offs, r.1 + r.2 ≤ q.len) ∧ (spans offs).Pairwise (fun r s => r.1 + r.2 ≤ s.1) := by
    cases offs with
    | nil => exact ⟨by simp [spans], by simp [spans]⟩
    | cons a os =>
      obtain ⟨_, h2, h3⟩ := spans_ok a os ha
      exact ⟨fun r hr => (h2 r hr).2, h3⟩
  obtain ⟨ps, m', e, f', s', hd, hacc⟩ := lend_apart hf (fun r hr => full_sub h (hs.1 r hr)) hs.2
  refine ensures_of_ok e ⟨by rw [s'.get.1, spans_length], fun c hc => s'.get.2 c _ (spans_get offs c hc), hd, f',
    fun as has => ?_⟩
  obtain ⟨m, h1, h2, h3⟩ := hacc as has
  exact ⟨m, h1, h2, h3 q h rfl⟩

end Buffers
