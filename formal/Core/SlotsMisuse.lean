import Core.Pool

open Model Buffers

namespace Core

inductive End where
  | done
  | trapped
  | undefined
deriving DecidableEq, Repr

def ends {α : Type} (x : Act α) (w : World) : End :=
  match x w with
  | .ok _ _ => .done
  | .stop _ => .trapped
  | .ub => .undefined

def touching : Lay := ⟨fun B => 4096 + 16 * B, 8⟩

def hollow (t : Nat) : Slot := ⟨none, [([t], .active)]⟩

def pairMem : Mem := ⟨[⟨true, [hollow 0, hollow 0]⟩, ⟨true, [hollow 1, hollow 1]⟩], 2⟩

def fullMem : Mem := ⟨[⟨true, [⟨some 7, [([0], .active)]⟩, ⟨some 8, [([0], .active)]⟩]⟩, ⟨true, [hollow 1, hollow 1]⟩], 2⟩

def tailA : Part := ⟨⟨0, 0, [0]⟩, 2⟩

def tailB : Part := ⟨⟨1, 0, [1]⟩, 2⟩

def noneA : Part := ⟨⟨0, 2, [0]⟩, 0⟩

def plain : Env := ⟨touching, 16, 512, []⟩

theorem two_blocks {bs : List MemBlock} {n b o : Nat} (h : (Mem.slotAt ⟨bs, n⟩ b o).isSome) (hb : bs.length = 2)
    (hs : ∀ B ∈ bs, B.slots.length = 2) : b < 2 ∧ o < 2 := by
  obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨B, h1, _, h3⟩ := block_of_slot hs'
  have h1 : bs[b]? = some B := h1
  have h4 := (List.getElem?_eq_some_iff.mp h1).1
  rw [hs B (List.mem_of_getElem? h1)] at h3
  omega

theorem touching_fits {bs : List MemBlock} {n : Nat} (hb : bs.length = 2) (hs : ∀ B ∈ bs, B.slots.length = 2) :
    touching.Fits ⟨bs, n⟩ := by
  refine ⟨by decide, fun p q hp hq he => ?_⟩
  have h1 := two_blocks hp hb hs
  have h2 := two_blocks hq hb hs
  simp only [Lay.at, touching] at he
  omega

theorem region_of_check {m : Mem} {r : Part} (h : ∀ i, i < r.len → (match m.slotAt r.ptr.block (r.ptr.off + i) with
    | none => false
    | some s => s.val.isNone && (permOf s.perms r.ptr.tag).isSome && s.perms.all (fun e => (e.2.child .write).isSome)) = true) :
    Region m r := by
  have key : ∀ i, i < r.len → ∃ s, m.slotAt r.ptr.block (r.ptr.off + i) = some s ∧ s.val = none ∧
      (permOf s.perms r.ptr.tag).isSome ∧ ∀ e ∈ s.perms, (e.2.child .write).isSome := fun i hi => by
    have := h i hi
    split at this
    · cases this
    · rename_i s hs
      simp only [Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at this
      exact ⟨s, hs, this.1.1, this.1.2, this.2⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨s, h1, _, h3, h4⟩ := key i hi; exact ⟨s, h1, h3, fun e he _ => h4 e he⟩
  · obtain ⟨s, h1, h2, _⟩ := key i hi; simp [Mem.valAt, h1, h2]

theorem pair_lent : touching.Fits pairMem ∧ [tailA, tailB].Pairwise Sep ∧ ∀ r ∈ [tailA, tailB], Region pairMem r := by
  refine ⟨touching_fits rfl (by decide), ?_, ?_⟩
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true,
      List.Pairwise.nil, and_true]
    rintro b o ⟨h1, _⟩ ⟨h2, _⟩
    rw [← h1] at h2; cases h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨region_of_check (by decide), region_of_check (by decide)⟩

theorem full_lent : touching.Fits fullMem ∧ [noneA, tailB].Pairwise Sep ∧ ∀ r ∈ [noneA, tailB], Region fullMem r := by
  refine ⟨touching_fits rfl (by decide), ?_, ?_⟩
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true,
      List.Pairwise.nil, and_true]
    rintro b o ⟨h1, _⟩ ⟨h2, _⟩
    rw [← h1] at h2; cases h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨region_of_check (by decide), region_of_check (by decide)⟩

def joinByAddress (L : Lay) (s t : Sl) : Act Sl :=
  if t.room = 0 then pure s else if s.room = 0 then pure t else do
    Act.guard (s.len = s.room ∧ L.at (s.p.add s.room) = L.at t.p)
    return ⟨s.p, s.room + t.room, s.len + t.len, s.tail⟩

def joinNoEmpty (L : Lay) (s t : Sl) : Act Sl := do
  Act.guard (s.tail = t.tail ∧ s.len = s.room ∧ L.at (s.p.add s.room) = L.at t.p)
  return ⟨s.p, s.room + t.room, s.len + t.len, s.tail⟩

def joinEmptyLate (L : Lay) (s t : Sl) : Act Sl := do
  Act.guard (s.tail = t.tail ∧ s.len = s.room ∧ L.at (s.p.add s.room) = L.at t.p)
  if t.room = 0 then pure s else if s.room = 0 then pure t else
    return ⟨s.p, s.room + t.room, s.len + t.len, s.tail⟩

def fillBoth (j : Sl → Sl → Act Sl) : Act Part := do
  let a ← fill 16 512 (lend touching tailA) 1
  let b ← fill 16 512 (lend touching tailB) 2
  filled (← j a b)

theorem join_by_address_spans_two_blocks :
    ends (fillBoth (joinByAddress touching)) { mem := pairMem } = .undefined ∧
    ends (fillBoth (join touching)) { mem := pairMem } = .trapped := by decide +kernel

theorem join_by_address_breaks : ¬ ∀ (E : Env) (regs : List Part) (w : World) (s t : Sl) (xs ys : List Nat) (r₁ r₂ : Part),
    Ground E regs → r₁ ∈ regs → r₂ ∈ regs → From E.lay r₁ s → From E.lay r₂ t → s.Has w.mem xs → t.Has w.mem ys →
    Act.Ensures (joinByAddress E.lay s t) w (fun u w' => u.Has w'.mem (xs ++ ys)) := by
  intro h
  have g : Ground plain [tailA, tailB] := by
    obtain ⟨h1, h2, h3⟩ := pair_lent
    exact ground_ok (by decide) h1 h2 h3 (fun e he => absurd he List.not_mem_nil)
  obtain ⟨_, h2, h3⟩ := pair_lent
  have r₁ := h3 tailA List.mem_cons_self
  have r₂ := h3 tailB (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨m₁, e₁, h₁, d₁⟩ := fill_ok (w := { mem := pairMem }) (s := lend touching tailA) (xs := [])
    ⟨rfl, Nat.zero_le _, r₁.owns, r₁.none⟩ 16 (cap := 512) (by decide) 1
  have k₂ : (lend touching tailB).Has m₁ [] := by
    refine has_out ⟨rfl, Nat.zero_le _, r₂.owns, r₂.none⟩ (fun b o hc => d₁.out b o ?_ ?_) <;>
      exact fun hc' => by have e₁ : 1 = b := hc.1; have e₂ : 0 = b := hc'.1; omega
  obtain ⟨m₂, e₂, h₂, d₂⟩ := fill_ok (w := { mem := m₁ }) k₂ 16 (cap := 512) (by decide) 2
  have k₁ : Sl.Has m₂ { lend touching tailA with len := (lend touching tailA).room } [1, 1] := by
    refine has_out h₁ (fun b o hc => d₂.out b o ?_ ?_) <;>
      exact fun hc' => by have e₁ : 0 = b := hc.1; have e₂ : 1 = b := hc'.1; omega
  have := h plain [tailA, tailB] { mem := m₂ } _ _ _ _ tailA tailB g List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self) ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩
    ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩ k₁ h₂
  have ho : Mem.Owns m₂ 0 2 [0] := Sl.Has.owns (show Sl.Has m₂ ⟨⟨0, 0, [0]⟩, 4, 4, _⟩ _ from this) 2 (by decide)
  have hs := owns_some ho
  rw [d₂.room, d₁.room] at hs
  exact absurd hs (by decide)

theorem join_without_giving_back_leaves_the_block :
    ends (do let s ← joinNoEmpty touching (lend touching noneA) (lend touching tailB); put s 5) { mem := fullMem } = .undefined ∧
    ends (do let s ← join touching (lend touching noneA) (lend touching tailB); put s 5) { mem := fullMem } = .done := by
  decide +kernel

theorem comparing_first_refuses_an_empty_part :
    ends (joinEmptyLate touching (lend touching tailB) (lend touching noneA)) { mem := fullMem } = .trapped ∧
    ends (join touching (lend touching tailB) (lend touching noneA)) { mem := fullMem } = .done := by decide +kernel

theorem example_is_tight : touching.at (tailA.ptr.add 2) = touching.at tailB.ptr ∧ touching.at noneA.ptr = touching.at tailB.ptr :=
  ⟨rfl, rfl⟩

def adoptAnyLen (L : Lay) (b : Buf) (i : Nat) (pool : List Sl) : Act Buf :=
  match pick i pool with
  | none => Act.trap
  | some (got, _) => do
    Act.guard (L.at got.p = L.at (b.ptr.add b.len))
    return { b with len := b.len + got.len }

def adoptAnyPart (b : Buf) (max i : Nat) (pool : List Sl) : Act Buf :=
  match pick i pool with
  | none => Act.trap
  | some (got, _) => do
    Act.guard (got.len ≤ (lentBy b max).len)
    return { b with len := b.len + got.len }

def bufA (n : Nat) : Buf := ⟨⟨0, 0, [0]⟩, n, 2⟩

theorem adopting_more_than_was_lent_passes_the_end :
    ends (do let pool ← script plain [.fill 1 5] ([noneA, tailB].map (lend touching))
             let b ← adoptAnyLen touching (bufA 2) 0 pool
             get b 2) { mem := fullMem } = .undefined ∧
    ends (do let pool ← script plain [.fill 1 5] ([noneA, tailB].map (lend touching))
             let (b, _) ← adopt touching (bufA 2) 2 0 pool
             get b 2) { mem := fullMem } = .trapped := by decide +kernel

theorem adopting_another_part_counts_empty_slots :
    ends (do let pool ← script plain [.split 0 1, .fill 1 5] [lend touching tailA]
             let b ← adoptAnyPart (bufA 0) 2 0 pool
             get b 0) { mem := pairMem } = .undefined ∧
    ends (do let pool ← script plain [.split 0 1, .fill 1 5] [lend touching tailA]
             let (b, _) ← adopt touching (bufA 0) 2 0 pool
             get b 0) { mem := pairMem } = .trapped := by decide +kernel

def halves : Act (Nat × Nat) := do
  let pool ← script plain [.split 0 1, .fill 1 5, .fill 1 6, .join 0 0] [lend touching tailA]
  let (b, _) ← adopt touching (bufA 0) 2 0 pool
  return (← get b 0, ← get b 1)

theorem halves_join : (match halves { mem := pairMem } with | .ok r _ => some r | _ => none) = some (6, 5) := by decide +kernel

end Core
