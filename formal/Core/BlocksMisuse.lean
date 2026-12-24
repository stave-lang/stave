import Core.Blocks

namespace Core.Blocks

variable (size : Nat → Nat)

def lone (b : Blk) : State := grant start b

theorem lone_holds {b : Blk} (h : b.at_ ≠ 0) : Inv size (lone b) :=
  grant_keeps size (start_holds size) h (by simp [State.idle, start])
    fun _ hx _ => hx.elim (fun h => h.elim) (fun h => absurd h List.not_mem_nil)

theorem twice_given_breaks (_ : ∀ c, 0 < size c) : ∃ s : State, Inv size s ∧ ∃ b, s.live b ∧ ¬ Inv size { push s b with live := s.live } :=
  ⟨lone ⟨1, 0⟩, lone_holds size (by simp), ⟨1, 0⟩, .inr rfl, fun h => h.sides ⟨1, 0⟩ (.inr rfl) (by simp [State.idle, push])⟩

theorem freed_twice_is_given_twice (s : State) (b : Blk) :
    (push (push s b) b).heads b.cls = b.at_ ∧ (pop (push (push s b) b) b.cls).heads b.cls = b.at_ := by
  simp [push, pop, put]

theorem freed_twice_is_given_for_ever (s : State) (b : Blk) : ∀ n : Nat,
    (Nat.repeat (pop · b.cls) n (push (push s b) b)).heads b.cls = b.at_ ∧ (Nat.repeat (pop · b.cls) n (push (push s b) b)).mem b.at_ = b.at_
  | 0 => by simp [Nat.repeat, push, put]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := freed_twice_is_given_for_ever s b n
    refine ⟨?_, h2⟩
    show put _ b.cls (State.mem _ (State.heads _ b.cls)) b.cls = b.at_
    rw [h1]
    simpa [put] using h2

theorem a_second_free_breaks : ¬ ∀ (s : State) (b : Blk), Inv size s → s.live b → Inv size (push (push s b) b) := by
  intro h
  have := (h (lone ⟨1, 0⟩) ⟨1, 0⟩ (lone_holds size (by simp)) (.inr rfl)).once 0
  simp [push, lone, grant, start] at this

theorem a_free_with_a_bigger_class_breaks (pos : ∀ c, 0 < size c) (c d : Nat) (h : size c < size d) :
    ¬ ∀ (s : State) (b : Blk), Inv size s → s.live b → b.cls = c → Inv size (pop (push { s with live := fun x => s.live x ∧ x ≠ b } ⟨b.at_, d⟩) d) := by
  intro hk
  have hs : Inv size (grant (lone ⟨1, c⟩) ⟨1 + size c, c⟩) := by
    refine grant_keeps size (lone_holds size (by simp)) (by simp) (by simp [State.idle, lone, grant, start]) ?_
    intro x hx _ y h1 h2
    have hxe : x = ⟨1, c⟩ := by
      rcases hx with (hx | hx) | hx
      · exact hx.elim
      · exact hx
      · simp [State.idle, lone, grant, start] at hx
    subst hxe
    obtain ⟨_, h3⟩ := h1
    obtain ⟨h4, _⟩ := h2
    simp only at h3 h4
    omega
  have := hk _ ⟨1, c⟩ hs (.inl (.inr rfl)) rfl
  have hne : (⟨1, d⟩ : Blk) ≠ ⟨1 + size c, c⟩ := by
    intro e; have := congrArg Blk.at_ e; simp at this; have := pos c; omega
  refine this.apart ⟨1, d⟩ ⟨1 + size c, c⟩ (.inl (.inr ?_)) (.inl (.inl ⟨⟨.inr rfl, ?_⟩, hne.symm⟩)) hne (1 + size c) ?_ ?_
  · simp [push, put]
  · intro e; have := congrArg Blk.at_ e; simp at this; have := pos c; omega
  · exact ⟨by simp, by simp only; omega⟩
  · exact ⟨Nat.le_refl _, by have := pos c; simp only; omega⟩

theorem a_region_given_twice_breaks (pos : ∀ c, 0 < size c) : ¬ ∀ (s : State) (lo len c : Nat), Inv size s → lo ≠ 0 → 0 < len / size c →
    Inv size (grant (cut size s lo c (len / size c - 1)) (part size lo c 0)) := by
  intro h
  have hd : ∀ k, 0 < k → (k * size 0) / size 0 = k := fun k _ => Nat.mul_div_cancel _ (pos 0)
  have h1 := h start 1 (1 * size 0) 0 (start_holds size) (by simp) (by rw [hd 1 (by omega)]; omega)
  have h2 := h _ 1 (2 * size 0) 0 h1 (by simp) (by rw [hd 2 (by omega)]; omega)
  have h3 := h _ 1 (2 * size 0) 0 h2 (by simp) (by rw [hd 2 (by omega)]; omega)
  have := h3.once 0
  rw [hd 1 (by omega), hd 2 (by omega)] at this
  simp [cut, push, grant, start, part] at this

end Core.Blocks
