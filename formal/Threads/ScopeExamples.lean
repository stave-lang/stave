import Threads.Scope

open Model

namespace Threads

section ScopeExamples

def Region.at (r : Region) (i : Nat) : Ptr := ⟨r.block, r.off + i, r.tag⟩

def firstOf (P : Part) : Region := P.headD ⟨0, 0, 0, []⟩

theorem first_has {n i : Nat} {r : Region} (h : i < r.len) : Part.has (relabel n [r]) ((firstOf (relabel n [r])).at i) :=
  ⟨_, List.mem_cons_self, rfl, rfl, Nat.le_add_right _ _, Nat.add_lt_add_left h _⟩

def freshIn (m : Mem) : Bool := m.blocks.all (fun B => B.slots.all (fun s => s.perms.all (fun e => e.1.all (fun n => decide (n < m.next)))))

theorem fresh_of_check {m : Mem} (h : freshIn m = true) : m.Fresh := by
  intro b o s hs e he n hn
  unfold Mem.slotAt at hs
  cases hB : m.blocks[b]? with
  | none => rw [hB] at hs; cases hs
  | some B =>
    rw [hB] at hs
    simp only at hs
    split at hs
    · have h1 := List.all_eq_true.mp h B (mem_of_at hB)
      have h2 := List.all_eq_true.mp h1 s (mem_of_at hs)
      have h3 := List.all_eq_true.mp h2 e he
      exact of_decide_eq_true (List.all_eq_true.mp h3 n hn)
    · cases hs

theorem home_of_check {m : Mem} {home : Part} (h : (freshIn m && home.all (Region.readyIn m) && spread home &&
    home.all (fun r => !decide (r.tag.length = 1) || (decide (r.off = 0) && decide (extent m r.block = some r.len)))) = true) : Home m home := by
  simp only [Bool.and_eq_true] at h
  refine ⟨fresh_of_check h.1.1.1, all_ready h.1.1.2, spread_apart h.1.2, fun r hr hl => ?_⟩
  have := List.all_eq_true.mp h.2 r hr
  simpa [hl] using this

theorem inPart_of {r s : Region} {P : Part} (hs : s ∈ P) (h : r.block = s.block ∧ r.tag = s.tag ∧ s.off ≤ r.off ∧ r.off + r.len ≤ s.off + s.len) :
    r.inPart P := by
  rintro b o ⟨h1, h2, h3⟩
  exact ⟨s, hs, h1.symm.trans h.1, h.2.1, by show s.off ≤ o; omega, by show o < _; omega⟩

def oneSlot : Mem := ⟨[⟨true, [⟨some 3, [([0], .active)]⟩]⟩], 1⟩

def slotRoot : Region := ⟨0, 0, 1, [0]⟩

theorem oneSlot_home : Home oneSlot [slotRoot] := home_of_check (by decide)

def clears (own _ : Part) : Thread := .write ((firstOf own).at 0) 0 .done

theorem slot_lendable {ls : List Lease} (h1 : owned ls = []) (h2 : viewed ls = []) : Lendable [slotRoot] ls [slotRoot] [] := by
  refine ⟨fun r hr => ?_, List.pairwise_singleton _ _, fun _ _ _ hs => (by cases hs), fun _ _ _ hs => ?_, fun _ hr => (by cases hr)⟩
  · rw [List.append_nil] at hr
    rw [List.mem_singleton.mp hr]
    exact inPart_of List.mem_cons_self ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · rw [h1, h2] at hs; cases hs

def lendThen (k : Parent) : Parent := .start [slotRoot] [] clears k

theorem lendThen_waits {f : Vals} {k : Parent}
    (h : ∀ n, Waits k [slotRoot] [⟨relabel n [slotRoot], []⟩] (put f ⟨0, 0, [n, 0]⟩ 0)) : Waits (lendThen k) [slotRoot] [] f :=
  ⟨slot_lendable rfl rfl, fun n _ => ⟨⟨first_has (r := slotRoot) (i := 0) (by decide), trivial⟩, h n⟩⟩

def readAfter : Parent := .read ⟨0, 0, [0]⟩ fun _ => .done

theorem join_first_accepted : Waits (lendThen (.join 0 readAfter)) [slotRoot] [] oneSlot.valAt :=
  lendThen_waits fun _ => ⟨Nat.lt_succ_self _, by decide, fun ⟨_, h, _⟩ => (by cases h), 0, rfl, trivial⟩

theorem no_join_refused : ¬ Waits (lendThen readAfter) [slotRoot] [] oneSlot.valAt :=
  fun h => (h.2 1 2).2.2.1 ⟨_, List.mem_cons_self, rfl, by decide, by decide⟩

theorem join_missing_races : ∃ (m m' : Mem) (k k' : Parent) (ts' : Pool) (home : Part) (p q : Ptr) (t : Thread), Home m home ∧
    STurns m k [] m' k' ts' ∧ pnext k' = some (p, .read) ∧ ts'[0]? = some t ∧ next t = some (q, .write) ∧ p.block = q.block ∧ p.off = q.off :=
  ⟨oneSlot, _, lendThen readAfter, readAfter, _, _, ⟨0, 0, [0]⟩, ⟨0, 0, [1, 0]⟩, _, oneSlot_home, .step .refl (.parent (.start rfl rfl)),
    rfl, rfl, rfl, rfl, rfl⟩

theorem lent_place_changes : ∃ (m₁ m₂ : Mem) (ts : Pool), oneSlot.valAt 0 0 = some 3 ∧
    Waits (.read ⟨0, 0, [0]⟩ fun _ => lendThen (.join 0 readAfter)) [slotRoot] [] oneSlot.valAt ∧
    STurns oneSlot (.read ⟨0, 0, [0]⟩ fun _ => lendThen (.join 0 readAfter)) [] m₁ (lendThen (.join 0 readAfter)) [] ∧
    STurns m₁ (lendThen (.join 0 readAfter)) [] m₂ readAfter ts ∧ m₂.valAt 0 0 = some 0 :=
  ⟨_, _, _, rfl, ⟨by decide, by decide, 3, rfl, join_first_accepted⟩, .step .refl (.parent (.read rfl)),
    .step (.step (.step .refl (.parent (.start rfl rfl))) (.child (.go (i := 0) rfl (.write rfl)))) (.parent (.join (i := 0) rfl)), rfl⟩

theorem free_after_join_accepted : Waits (lendThen (.join 0 (.free ⟨0, 0, [0]⟩ .done))) [slotRoot] [] oneSlot.valAt :=
  lendThen_waits fun _ => ⟨Nat.lt_succ_self _, ⟨rfl, rfl, slotRoot, List.mem_cons_self, rfl, rfl⟩, fun _ h => (by cases h), trivial⟩

theorem early_free_refused : ¬ Waits (lendThen (.free ⟨0, 0, [0]⟩ .done)) [slotRoot] [] oneSlot.valAt :=
  fun h => (h.2 1 2).2.2.1 _ List.mem_cons_self rfl

theorem early_free_fails : ∃ (m' : Mem) (ts' : Pool) (t : Thread), Home oneSlot [slotRoot] ∧
    STurns oneSlot (lendThen (.free ⟨0, 0, [0]⟩ .done)) [] m' .done ts' ∧ ts'[0]? = some t ∧ t ≠ .done ∧ ¬ ∃ t' m'', Move 0 t m' t' m'' := by
  refine ⟨_, _, _, oneSlot_home, .step (.step .refl (.parent (.start rfl rfl))) (.parent (.free rfl)), rfl, Thread.noConfusion, ?_⟩
  rintro ⟨_, _, h⟩
  cases h with
  | write h => cases h

def twoLocals : Mem := ⟨[⟨true, [⟨some 0, [([0], .active)]⟩]⟩, ⟨true, [⟨some 0, [([1], .active)]⟩, ⟨some 0, [([1], .active)]⟩]⟩], 2⟩

def localA : Region := ⟨0, 0, 1, [0]⟩

def localB : Region := ⟨1, 0, 2, [1]⟩

def setsFirst (own _ : Part) : Thread := .write ((firstOf own).at 0) 1 .done

def copiesUp (own _ : Part) : Thread := .read ((firstOf own).at 0) fun v => .write ((firstOf own).at 1) (v + 1) .done

def worksBetween : Parent :=
  .start [localA] [] setsFirst (.write ⟨1, 0, [1]⟩ 5 (.start [localB] [] copiesUp (.join 0 (.join 1 .done))))

theorem twoLocals_home : Home twoLocals [localA, localB] := home_of_check (by decide)

theorem worksBetween_waits : Waits worksBetween [localA, localB] [] twoLocals.valAt := by
  refine ⟨⟨fun r hr => ?_, List.pairwise_singleton _ _, fun _ _ _ hs => (by cases hs), fun _ _ _ hs => (by cases hs), fun _ hr => (by cases hr)⟩,
    fun n n' => ⟨⟨first_has (r := localA) (i := 0) (by decide), trivial⟩, by decide, ?_, ?_,
      ⟨fun r hr => ?_, List.pairwise_singleton _ _, fun _ _ _ hs => (by cases hs), all_apart rfl, fun _ hr => (by cases hr)⟩,
      fun l l' => ⟨⟨.inl (first_has (r := localB) (i := 0) (by decide)), 5, rfl, first_has (r := localB) (i := 1) (by decide), trivial⟩,
        (by decide : 0 < 2), (by decide : 1 < 2), trivial⟩⟩⟩
  · rw [List.mem_singleton.mp hr]
    exact inPart_of List.mem_cons_self ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · rintro ⟨r, hr, h, _⟩
    rw [List.mem_singleton.mp hr] at h; cases h
  · rintro ⟨r, hr, _⟩
    cases hr
  · rw [List.mem_singleton.mp hr]
    exact inPart_of (List.mem_cons_of_mem _ List.mem_cons_self) ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem worksBetween_result {m' : Mem} {ts' : Pool} (hr : STurns twoLocals worksBetween [] m' .done ts') (hf : Finished ts') :
    m'.valAt 0 0 = some 1 ∧ m'.valAt 1 0 = some 5 ∧ m'.valAt 1 1 = some 6 := by
  rw [scope_is_serial twoLocals_home worksBetween_waits hr hf]
  exact ⟨rfl, rfl, rfl⟩

theorem worksBetween_never_races {m' : Mem} {k' : Parent} {ts' : Pool} (hr : STurns twoLocals worksBetween [] m' k' ts') : ¬ Racy ts' :=
  (scope_never_races twoLocals_home worksBetween_waits hr).1

end ScopeExamples

end Threads
