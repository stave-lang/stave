import Checked.Facts
import Model

open Checked Model

namespace Linear

abbrev Lin := List (Int × Node)

def Lin.eval (ρ : Node → Int) : Lin → Int
  | [] => 0
  | (c, n) :: rest => c * ρ n + Lin.eval ρ rest

structure Row where
  terms : Lin
  bound : Int
deriving DecidableEq, Repr

def Row.Holds (ρ : Node → Int) (r : Row) : Prop := r.terms.eval ρ ≤ r.bound

structure Use where
  mul : Nat
  fact : Nat
deriving DecidableEq, Repr

def WIDTH : Nat := 16

structure Timed (α : Type) where
  val : α
  cost : Nat
deriving DecidableEq, Repr

def usesSize (facts : List Row) (uses : List Use) : Nat :=
  (uses.map (fun u => 1 + ((facts[u.fact]?).map (fun r => r.terms.length)).getD 0)).sum

def scaled (c : Nat) (r : Row) : Row := ⟨r.terms.map (fun t => ((c : Int) * t.1, t.2)), c * r.bound⟩

def Lin.times (c : Int) (ts : Lin) : Lin := ts.map (fun t => (c * t.1, t.2))

def addTerm (t : Int × Node) : Lin → Lin
  | [] => if t.1 = 0 then [] else [t]
  | s :: rest =>
    if s.2 = t.2 then (if s.1 + t.1 = 0 then rest else (s.1 + t.1, s.2) :: rest)
    else s :: addTerm t rest

def addAll : Lin → Lin → Timed (Option Lin)
  | [], sum => ⟨some sum, 0⟩
  | t :: ts, sum =>
    let next := addTerm t sum
    if next.length ≤ WIDTH then
      let rest := addAll ts next
      ⟨rest.val, sum.length + 1 + rest.cost⟩
    else ⟨none, sum.length + 1⟩

def addUses (facts : List Row) : List Use → Row → Timed (Option Row)
  | [], sum => ⟨some sum, 0⟩
  | u :: us, sum =>
    match facts[u.fact]? with
    | none => ⟨none, 1⟩
    | some fact =>
      let part := scaled u.mul fact
      let terms := addAll part.terms sum.terms
      match terms.val with
      | none => ⟨none, terms.cost + 1⟩
      | some ts =>
        let rest := addUses facts us ⟨ts, sum.bound + part.bound⟩
        ⟨rest.val, terms.cost + 1 + rest.cost⟩

def factorOf (sum goal : Lin) : Int :=
  match goal with
  | [] => 1
  | (c, n) :: _ => ((sum.find? (fun t => decide (t.2 = n))).map (·.1)).getD 0 / c

def prove (facts : List Row) (uses : List Use) (goal : Row) : Timed Bool :=
  let sum := addUses facts uses ⟨[], 0⟩
  let want := addAll goal.terms []
  match sum.val, want.val with
  | some s, some w =>
    let d := factorOf s.terms w
    let left := addAll (Lin.times (-d) w) s.terms
    ⟨decide (0 ≤ d) && decide (left.val = some []) && decide (s.bound ≤ d * goal.bound + (d - 1)),
      sum.cost + want.cost + s.terms.length + left.cost + 1⟩
  | _, _ => ⟨false, sum.cost + want.cost + 1⟩

theorem eval_append (ρ : Node → Int) (a b : Lin) : Lin.eval ρ (a ++ b) = Lin.eval ρ a + Lin.eval ρ b := by
  induction a with
  | nil => simp [Lin.eval]
  | cons t a ih => simp only [List.cons_append, Lin.eval, ih]; omega

theorem eval_times (ρ : Node → Int) (c : Int) (a : Lin) : Lin.eval ρ (a.times c) = c * Lin.eval ρ a := by
  induction a with
  | nil => simp [Lin.eval, Lin.times]
  | cons t a ih =>
    simp only [Lin.times, List.map_cons, Lin.eval] at ih ⊢
    rw [ih, Int.mul_add, Int.mul_assoc]

theorem scaled_holds {ρ : Node → Int} {r : Row} (c : Nat) (h : r.Holds ρ) : (scaled c r).Holds ρ := by
  have e := eval_times ρ c r.terms
  unfold Row.Holds at *
  simp only [scaled]
  unfold Lin.times at e
  rw [e]
  exact Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg c)

theorem addTerm_eval (ρ : Node → Int) (t : Int × Node) (sum : Lin) :
    Lin.eval ρ (addTerm t sum) = t.1 * ρ t.2 + Lin.eval ρ sum := by
  induction sum with
  | nil =>
    unfold addTerm
    split
    · rename_i h; simp [Lin.eval, h]
    · simp [Lin.eval]
  | cons s rest ih =>
    unfold addTerm
    split
    · rename_i h
      split
      · rename_i h0
        have e : s.1 * ρ s.2 + t.1 * ρ t.2 = 0 := by rw [← h, ← Int.add_mul, h0, Int.zero_mul]
        simp only [Lin.eval]; omega
      · simp only [Lin.eval, Int.add_mul]; rw [h]; omega
    · simp only [Lin.eval, ih]; omega

theorem addAll_eval (ρ : Node → Int) {ts sum out : Lin} (h : (addAll ts sum).val = some out) :
    Lin.eval ρ out = Lin.eval ρ ts + Lin.eval ρ sum := by
  induction ts generalizing sum with
  | nil => simp [addAll] at h; subst h; simp [Lin.eval]
  | cons t ts ih =>
    unfold addAll at h
    simp only at h
    split at h
    · rw [ih h, addTerm_eval]; simp only [Lin.eval]; omega
    · cases h

theorem addUses_holds {ρ : Node → Int} {facts : List Row} (hf : ∀ r ∈ facts, r.Holds ρ) {uses : List Use}
    {sum out : Row} (hs : sum.Holds ρ) (h : (addUses facts uses sum).val = some out) : out.Holds ρ := by
  induction uses generalizing sum with
  | nil => simp [addUses] at h; subst h; exact hs
  | cons u us ih =>
    unfold addUses at h
    split at h
    · cases h
    · rename_i fact hu
      simp only at h
      split at h
      · cases h
      · rename_i ts ht
        refine ih ?_ h
        have h1 := addAll_eval ρ ht
        have h2 := scaled_holds u.mul (hf fact (List.mem_of_getElem? hu))
        unfold Row.Holds at *
        simp only
        omega

theorem prove_sound {facts : List Row} {uses : List Use} {goal : Row} {ρ : Node → Int}
    (h : (prove facts uses goal).val = true) (hf : ∀ r ∈ facts, r.Holds ρ) : goal.Holds ρ := by
  unfold prove at h
  simp only at h
  split at h
  · rename_i s w hs hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, hl⟩, hb⟩ := h
    generalize factorOf s.terms w = d at *
    have h1 := addUses_holds hf (by simp [Row.Holds, Lin.eval]) hs
    have h2 := addAll_eval ρ hw
    have h3 := addAll_eval ρ hl
    rw [eval_times] at h3
    unfold Row.Holds at *
    simp only [Lin.eval, Int.add_zero] at h2 h3
    rw [h2] at h3
    generalize Lin.eval ρ goal.terms = g at *
    rcases Int.lt_or_le goal.bound g with hg | hg
    · exfalso
      have : d * (goal.bound + 1) ≤ d * g := Int.mul_le_mul_of_nonneg_left hg hd
      rw [Int.mul_add, Int.mul_one] at this
      rw [Int.neg_mul] at h3
      omega
    · exact hg
  · cases h

theorem addAll_cost (ts sum : Lin) (hs : sum.length ≤ WIDTH) :
    (addAll ts sum).cost ≤ (WIDTH + 1) * ts.length ∧
      ∀ out, (addAll ts sum).val = some out → out.length ≤ WIDTH := by
  induction ts generalizing sum with
  | nil => simp only [addAll]; exact ⟨by simp, fun out h => by cases h; exact hs⟩
  | cons t ts ih =>
    unfold addAll
    simp only
    split
    · rename_i hn
      have ⟨h1, h2⟩ := ih _ hn
      refine ⟨?_, h2⟩
      simp only [List.length_cons]
      rw [Nat.mul_add]; omega
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [List.length_cons]
      rw [Nat.mul_add]; omega

theorem addUses_cost (facts : List Row) (uses : List Use) (sum : Row) (hs : sum.terms.length ≤ WIDTH) :
    (addUses facts uses sum).cost ≤ (WIDTH + 1) * usesSize facts uses ∧
      ∀ out, (addUses facts uses sum).val = some out → out.terms.length ≤ WIDTH := by
  induction uses generalizing sum with
  | nil => simp only [addUses]; exact ⟨by simp, fun out h => by cases h; exact hs⟩
  | cons u us ih =>
    have hsize : usesSize facts (u :: us) =
        1 + ((facts[u.fact]?).map (fun r => r.terms.length)).getD 0 + usesSize facts us := by
      simp [usesSize]
    unfold addUses
    split
    · refine ⟨?_, fun out h => by cases h⟩
      simp only
      rw [hsize, Nat.mul_add, Nat.mul_add]; simp only [WIDTH]; omega
    · rename_i fact hu
      rw [hu] at hsize
      simp only [Option.map_some, Option.getD_some] at hsize
      simp only
      have ⟨h1, h2⟩ := addAll_cost (scaled u.mul fact).terms sum.terms hs
      have hl : (scaled u.mul fact).terms.length = fact.terms.length := by simp [scaled]
      rw [hl] at h1
      split
      · refine ⟨?_, fun out h => by cases h⟩
        simp only [WIDTH] at *
        rw [hsize]; omega
      · rename_i ts ht
        have ⟨h3, h4⟩ := ih ⟨ts, sum.bound + (scaled u.mul fact).bound⟩ (h2 _ ht)
        refine ⟨?_, h4⟩
        simp only [WIDTH] at *
        rw [hsize]; omega

theorem prove_work (facts : List Row) (uses : List Use) (goal : Row) :
    (prove facts uses goal).cost ≤ 17 * usesSize facts uses + 17 * goal.terms.length + 17 * min goal.terms.length 16 + 17 := by
  have ⟨h1, h2⟩ := addUses_cost facts uses ⟨[], 0⟩ (by simp)
  have ⟨h3, h4⟩ := addAll_cost goal.terms [] (by simp)
  have hlen : ∀ (ts sum out : Lin), (addAll ts sum).val = some out → out.length ≤ ts.length + sum.length := by
    intro ts
    have hone : ∀ (t : Int × Node) (sum : Lin), (addTerm t sum).length ≤ sum.length + 1 := by
      intro t sum
      induction sum with
      | nil => unfold addTerm; split <;> simp
      | cons s rest ih => unfold addTerm; split <;> (try split) <;> simp <;> omega
    induction ts with
    | nil => intro sum out h; cases h; simp
    | cons t ts ih =>
      intro sum out h
      unfold addAll at h
      simp only at h
      split at h
      · have := ih _ _ h
        have := hone t sum
        simp only [List.length_cons]; omega
      · cases h
  unfold prove
  simp only
  split
  · rename_i s w hs hw
    simp only
    have hw1 := h4 _ hw
    have hw2 := hlen _ _ _ hw
    have hs1 := h2 _ hs
    have ⟨h5, _⟩ := addAll_cost (Lin.times (-factorOf s.terms w) w) s.terms hs1
    have hl : (Lin.times (-factorOf s.terms w) w).length = w.length := by simp [Lin.times]
    rw [hl] at h5
    simp only [WIDTH, List.length_nil] at *
    omega
  · simp only [WIDTH] at *; omega

theorem prove_cost (facts : List Row) (uses : List Use) (goal : Row) :
    (prove facts uses goal).cost ≤ (4 * WIDTH + 4) * (usesSize facts uses + goal.terms.length + 1) := by
  have := prove_work facts uses goal
  simp only [WIDTH]
  omega

end Linear
