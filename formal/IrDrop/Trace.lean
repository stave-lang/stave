import IrDrop.Rows
set_option autoImplicit false

namespace Ir.Drop

def noSite : Nat := 4294967295

def siteOf (I : Module) (f : FnId) : Nat := ((I.head? f).bind (·.site)).getD noSite

def traceOf (I : Module) (base : Nat) (rows : List Row) : List (Nat × Nat) := rows.map fun r => (base + r.lo, siteOf I r.fn)

def found (t : List (Nat × Nat)) (pc : Nat) : Option Nat := ((t.filter fun e => decide (e.1 ≤ pc)).getLast?).map (·.2)

theorem later {a : Row} : ∀ {l : List Row}, inOrder (a :: l) = true → (∀ r ∈ a :: l, r.lo < r.hi) → ∀ s ∈ l, a.hi ≤ s.lo
  | [], _, _, _, h => by cases h
  | b :: l, o, z, s, h => by
    simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq] at o
    rcases List.mem_cons.mp h with rfl | h
    · exact o.1
    · have h1 := later o.2 (fun r hr => z r (List.mem_cons_of_mem _ hr)) s h
      have h2 := z b (by simp)
      omega

theorem tail_ordered {a : Row} {l : List Row} (o : inOrder (a :: l) = true) : inOrder l = true := by
  cases l with
  | nil => rfl
  | cons b l => simp only [inOrder, Bool.and_eq_true] at o; exact o.2

theorem trace_found (I : Module) (base : Nat) {pc : Nat} {r : Row} : ∀ {rows : List Row}, inOrder rows = true → (∀ r ∈ rows, r.lo < r.hi) →
    r ∈ rows → base + r.lo ≤ pc → pc < base + r.hi → found (traceOf I base rows) pc = some (siteOf I r.fn)
  | [], _, _, h, _, _ => by cases h
  | a :: l, o, z, h, h1, h2 => by
    have hl := later o z
    have za := z a (by simp)
    unfold found traceOf
    rw [List.map_cons, List.filter_cons]
    rcases List.mem_cons.mp h with rfl | h
    · rw [ite_eq_left (by simpa using h1)]
      have : (l.map fun r => (base + r.lo, siteOf I r.fn)).filter (fun e => decide (e.1 ≤ pc)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun e he => ?_
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
        have := hl s hs
        simp only [decide_eq_true_eq]
        omega
      rw [this]
      rfl
    · have ih := trace_found I base (tail_ordered o) (fun r hr => z r (List.mem_cons_of_mem _ hr)) h h1 h2
      have hr := hl r h
      rw [ite_eq_left (by simp only [decide_eq_true_eq]; omega), List.getLast?_cons]
      unfold found traceOf at ih
      cases hg : ((l.map fun r => (base + r.lo, siteOf I r.fn)).filter fun e => decide (e.1 ≤ pc)).getLast? with
      | none => rw [hg] at ih; cases ih
      | some x => rw [hg] at ih; exact ih

def word (b : ByteArray) (at_ n : Nat) : Nat := (List.range n).foldr (fun k s => (b.get! (at_ + k)).toNat + 256 * s) 0

def readTrace (b : ByteArray) : Option (List (Nat × Nat)) :=
  if b.size < 8 then none
  else
    let n := word b 0 8
    if b.size = 8 + 16 * n ∧ (List.range n).all (fun k => word b (8 + 16 * k + 12) 4 == 0) then
      some ((List.range n).map fun k => (word b (8 + 16 * k) 8, word b (8 + 16 * k + 8) 4))
    else none

def traceFlaw (I : Module) (base : Nat) (rows : List Row) (b : ByteArray) : Option String :=
  match readTrace b with
  | none => some "the table for stack traces can not be read"
  | some t =>
    if t = traceOf I base rows then none
    else some s!"the table for stack traces has {t.length} entries for {rows.length} functions, the first wrong one is number {((t.zip (traceOf I base rows)).findIdx? fun p => p.1 != p.2).getD (min t.length rows.length)}"

def readStacks (b : ByteArray) : Option (List Nat) :=
  if b.size < 24 then none
  else
    let n := word b 16 8
    if b.size = 24 + 16 * n then some ((List.range n).map fun k => word b (24 + 16 * k) 8) else none

def stackFlaw (base : Nat) (rows : List Row) (b : ByteArray) : Option String :=
  match readStacks b with
  | none => some "the stack table can not be read"
  | some t => match t.find? fun c => !(rows.any fun r => base + r.lo == c) with
    | some c => some s!"the stack table has the code address {c}, where no function of the map starts"
    | none => none

theorem stack_right {base : Nat} {rows : List Row} {b : ByteArray} (h : stackFlaw base rows b = none) :
    ∃ t, readStacks b = some t ∧ ∀ c ∈ t, ∃ r ∈ rows, base + r.lo = c := by
  unfold stackFlaw at h
  split at h
  · cases h
  · rename_i t ht
    split at h
    · cases h
    · rename_i hn
      refine ⟨t, ht, fun c hc => ?_⟩
      have := List.find?_eq_none.mp hn c hc
      simpa using this

theorem trace_right {I : Module} {base : Nat} {rows : List Row} {b : ByteArray} (h : rowFlaw I rows = none)
    (k : traceFlaw I base rows b = none) :
    ∃ t, readTrace b = some t ∧ t.length = rows.length ∧
      ∀ r ∈ rows, ∀ pc, base + r.lo ≤ pc → pc < base + r.hi → found t pc = some (siteOf I r.fn) := by
  unfold traceFlaw at k
  split at k
  · cases k
  · rename_i t ht
    split at k
    · rename_i e
      exact ⟨t, ht, by rw [e]; simp [traceOf], fun r hr pc h1 h2 => e ▸ trace_found I base (rows_ordered h) (rows_sized h) hr h1 h2⟩
    · cases k

end Ir.Drop
