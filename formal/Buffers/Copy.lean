import Buffers.Ops

open Model

namespace Buffers

def copySlots (src dst : Ptr) : Nat → Act Unit
  | 0 => pure ()
  | n + 1 => do
    copySlots src dst n
    let v ← Act.read (src.add n)
    Act.write (dst.add n) v

def extend (b : Buf) (src : Part) : Act Buf := do
  let b ← reserve b src.len
  copySlots src.ptr (b.ptr.add b.len) src.len
  return { b with len := b.len + src.len }

def Reads (m : Mem) (b o : Nat) (t : Tag) (v : Nat) : Prop :=
  ∃ s, m.slotAt b o = some s ∧ s.val = some v ∧ (permOf s.perms t).isSome ∧
    ∀ e ∈ s.perms, Above e.1 t → (e.2.child .read).isSome

structure Source (m : Mem) (src : Part) (ys : List Nat) : Prop where
  len : ys.length = src.len
  reads : ∀ i (h : i < ys.length), Reads m src.ptr.block (src.ptr.off + i) src.ptr.tag ys[i]

theorem reads_same {m m' : Mem} {b o v : Nat} {t : Tag} (h : Reads m b o t v) (e : m'.slotAt b o = m.slotAt b o) :
    Reads m' b o t v := by
  obtain ⟨s, hs, h2⟩ := h; exact ⟨s, e.trans hs, h2⟩

theorem child_read_same {p q : Perm} (h : p.child .read = some q) : q = p := by
  cases p <;> simp [Perm.child] at h <;> exact h.symm

theorem reads_read {m : Mem} {b o v : Nat} {t : Tag} (h : Reads m b o t v) :
    ∃ m', m.read ⟨b, o, t⟩ = some (v, m') ∧ Reads m' b o t v ∧ Only m m' b o := by
  obtain ⟨s, hs, hv, hp, ha⟩ := h
  obtain ⟨ps, hj⟩ := judge_some (t := t) (k := .read) ha
  have ht : s.touch t .read = some ps := by simp [Slot.touch, hp, hj]
  have hsl := Mem.slotAt_putSlot_same (s' := ⟨some v, ps⟩) hs
  have hr : m.read ⟨b, o, t⟩ = some (v, m.putSlot b o ⟨some v, ps⟩) := by simp [Mem.read, hs, ht, hv]
  refine ⟨_, hr, ⟨_, hsl, rfl, ?_, ?_⟩, only_read hr⟩
  · rw [judge_permOf hj]
    obtain ⟨p, hpp⟩ := Option.isSome_iff_exists.mp hp
    rw [hpp, Option.bind_some, ite_eq_left (Above.refl t)]
    exact ha _ (permOf_some_mem hpp) (Above.refl t)
  · intro e' he' hab
    obtain ⟨e, he, h1, h2⟩ := judge_mem hj e' he'
    rw [← h1] at hab
    rcases h2 with ⟨_, hc⟩ | ⟨hn, _⟩
    · rw [child_read_same hc]; exact ha e he hab
    · exact absurd hab hn

theorem copySlots_ok {b : Buf} {src : Part} {ys : List Nat} (hne : 0 < src.len → src.ptr.block ≠ b.ptr.block) {l : Nat} :
    ∀ (k : Nat) {w : World}, b.Room w.mem → Source w.mem src ys → l + k ≤ b.cap → k ≤ src.len →
    ∃ m', copySlots src.ptr (b.ptr.add l) k w = .ok () { w with mem := m' } ∧ b.Room m' ∧ Source m' src ys ∧
      m'.blocks.length = w.mem.blocks.length ∧ (∀ i, i < k → m'.valAt b.ptr.block (l + i) = ys[i]?) ∧
      (∀ i, i < l → m'.valAt b.ptr.block i = w.mem.valAt b.ptr.block i) ∧
      (∀ B i, B ≠ b.ptr.block → B ≠ src.ptr.block → m'.slotAt B i = w.mem.slotAt B i) ∧ (k = 0 → m' = w.mem)
  | 0, w, h, hs, _, _ =>
    ⟨w.mem, rfl, h, hs, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩
  | k + 1, w, h, hs, hc, hk => by
    have hne := hne (by omega)
    obtain ⟨m₁, e₁, h₁, s₁, l₁, v₁, k₁, o₁, _⟩ := copySlots_ok (l := l) (fun _ => hne) k h hs (by omega) (by omega)
    have hky : k < ys.length := by rw [hs.len]; omega
    obtain ⟨m₂, r₂, a₂, t₂⟩ := reads_read (s₁.reads k hky)
    have e₂ : Act.read (src.ptr.add k) { w with mem := m₁ } = .ok ys[k] { w with mem := m₂ } := by
      simp only [Act.read, Act.onMem, Ptr.add]; rw [r₂]
    have h₂ : b.Room m₂ := room_same h₁ (fun i => t₂.other _ _ (.inl hne.symm))
    obtain ⟨m₃, e₃, h₃, t₃, v₃⟩ := act_write (w := { w with mem := m₂ }) h₂ (by omega : l + k < b.cap) ys[k]
    have hp : (b.ptr.add l).add k = b.ptr.add (l + k) := by simp only [Ptr.add, Nat.add_assoc]
    refine ⟨m₃, ?_, h₃, ⟨hs.len, fun i hi => ?_⟩, by rw [t₃.size, t₂.size]; exact l₁, fun i hi => ?_, fun i hi => ?_,
      fun B i h5 h6 => ?_, fun h => absurd h (Nat.succ_ne_zero _)⟩
    · unfold copySlots; rw [act_bind_ok e₁, act_bind_ok e₂, hp, e₃]
    · refine reads_same ?_ (t₃.other _ _ (.inl hne))
      by_cases hik : i = k
      · subst hik; exact a₂
      · exact reads_same (s₁.reads i hi) (t₂.other _ _ (.inr (by omega)))
    · by_cases hik : i = k
      · subst hik; rw [v₃, List.getElem?_eq_getElem hky]
      · rw [t₃.val (.inr (by omega)), t₂.val (.inl hne.symm)]; exact v₁ i (by omega)
    · rw [t₃.val (.inr (by omega)), t₂.val (.inl hne.symm)]; exact k₁ i hi
    · rw [t₃.other _ _ (.inl h5), t₂.other _ _ (.inl h6)]; exact o₁ B i h5 h6

theorem extend_ok {w : World} {b : Buf} {xs ys : List Nat} {src : Part} (h : b.Holds w.mem xs)
    (hs : Source w.mem src ys) (hne : 0 < src.len → 0 < b.cap → src.ptr.block ≠ b.ptr.block) :
    Act.Ensures (extend b src) w
      (fun b' w' => b'.Holds w'.mem (xs ++ ys) ∧ Source w'.mem src ys ∧ w'.gone = w.gone ∧
        ∀ B i, B < w.mem.blocks.length → ¬ Mine b B → B ≠ src.ptr.block → w'.mem.slotAt B i = w.mem.slotAt B i)
      (fun w' => w'.mem = w.mem ∧ w'.gone = w.gone) := by
  unfold extend
  refine Act.ensures_bind (reserve_ok h src.len) ?_
  rintro b₁ w₁ ⟨h₁, hl, hc, hf, hg, ho⟩
  have hlt : 0 < src.len → src.ptr.block < w.mem.blocks.length ∧ ¬ Mine b src.ptr.block := fun hn => by
    obtain ⟨s, hs', _⟩ := hs.reads 0 (by rw [hs.len]; exact hn)
    exact ⟨Mem.slotAt_lt hs', fun hm => hne hn hm.1 hm.2⟩
  have hs₁ : Source w₁.mem src ys := ⟨hs.len, fun i hi => by
    have hn : 0 < src.len := by have := hs.len; omega
    exact reads_same (hs.reads i hi) (ho _ _ (hlt hn).1 (hlt hn).2)⟩
  have hne₁ : 0 < src.len → src.ptr.block ≠ b₁.ptr.block := fun hn e => by
    rcases hf.home (by omega) with g | g
    · rw [← e] at g; exact (hlt hn).2 g
    · have := (hlt hn).1; omega
  obtain ⟨m₂, e₂, h₂, s₂, _, v₂, k₂, o₂, z₂⟩ := copySlots_ok hne₁ (l := b₁.len) src.len h₁.room hs₁ (by omega) (Nat.le_refl _)
  have hx := h₁.len
  have hy := hs.len
  refine ensures_step e₂ ⟨⟨room_len h₂ _ (by omega), by simp only [List.length_append]; omega, fun i hi => ?_⟩, s₂, hg,
    fun B i h5 h6 h7 => ?_⟩
  · simp only at hi ⊢
    by_cases hil : i < b₁.len
    · rw [k₂ i hil, h₁.elems i hil, List.getElem?_append_left (by omega)]
    · have := v₂ (i - b₁.len) (by omega)
      rw [show b₁.len + (i - b₁.len) = i by omega] at this
      rw [this, List.getElem?_append_right (by omega), hx]
  · show m₂.slotAt B i = _
    by_cases hz : src.len = 0
    · rw [z₂ hz]; exact ho B i h5 h6
    · rw [o₂ B i (fun e => ?_) h7]
      · exact ho B i h5 h6
      · rcases hf.home (by omega) with g | g
        · rw [← e] at g; exact h6 g
        · omega

end Buffers
