import Std.Data.TreeMap
set_option autoImplicit false

namespace Ir

structure Span where
  lo : Nat
  hi : Nat
deriving DecidableEq, Repr

def Span.has (s : Span) (a : Nat) : Bool := s.lo ≤ a && a < s.hi
def Span.sub (s c : Span) : List Span := [⟨s.lo, min s.hi c.lo⟩, ⟨max s.lo c.hi, s.hi⟩].filter fun s => decide (s.lo < s.hi)

theorem Span.has_iff (s : Span) (a : Nat) : s.has a = true ↔ s.lo ≤ a ∧ a < s.hi := by simp [Span.has]

structure Bytes where
  map : Std.TreeMap Nat (Option UInt8)
  zeros : List Span

namespace Bytes

instance : EmptyCollection Bytes := ⟨⟨∅, []⟩⟩

def rest (b : Bytes) (a : Nat) : Option UInt8 := if b.zeros.any (·.has a) then some 0 else none

def get? (b : Bytes) (a : Nat) : Option UInt8 := (b.map[a]?).getD (b.rest a)

instance : GetElem? Bytes Nat UInt8 fun b a => (b.get? a).isSome = true where
  getElem b a h := (b.get? a).get h
  getElem? b a := b.get? a

def insert (b : Bytes) (a : Nat) (x : UInt8) : Bytes := { b with map := b.map.insert a (some x) }

def erase (b : Bytes) (a : Nat) : Bytes :=
  if (b.rest a).isSome then { b with map := b.map.insert a none } else { b with map := b.map.erase a }

def misses (s : Span) (a : Nat) (_ : Option UInt8) : Bool := !s.has a

def drops (m : Std.TreeMap Nat (Option UInt8)) (a : Nat) : Nat → Std.TreeMap Nat (Option UInt8)
  | 0 => m
  | n + 1 => drops (m.erase a) (a + 1) n

def drop (b : Bytes) (s : Span) : Std.TreeMap Nat (Option UInt8) :=
  if s.hi - s.lo ≤ b.map.size then drops b.map s.lo (s.hi - s.lo) else b.map.filter (misses s)

def cut (b : Bytes) (s : Span) : Bytes := ⟨b.drop s, b.zeros.flatMap (·.sub s)⟩

def clear (b : Bytes) (s : Span) : Bytes := ⟨b.drop s, s :: b.zeros⟩

theorem get?_empty (a : Nat) : (∅ : Bytes).get? a = none := by
  show ((∅ : Std.TreeMap Nat (Option UInt8))[a]?).getD none = none
  rw [Std.TreeMap.getElem?_emptyc]; rfl

theorem get?_insert (b : Bytes) (a x : Nat) (v : UInt8) :
    (b.insert a v).get? x = if a = x then some v else b.get? x := by
  simp only [get?, insert, rest, Std.TreeMap.getElem?_insert, Nat.compare_eq_eq]
  split <;> rfl

theorem get?_erase (b : Bytes) (a x : Nat) : (b.erase a).get? x = if a = x then none else b.get? x := by
  unfold erase
  split
  · simp only [get?, Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, rest]
    split <;> rfl
  · rename_i h
    simp only [get?, Std.TreeMap.getElem?_erase, Nat.compare_eq_eq, rest] at h ⊢
    split
    · rename_i he
      subst he
      simp only [Option.getD_none]
      split
      · rename_i hz; rw [hz] at h; exact absurd rfl h
      · rfl
    · rfl

theorem drops_get (n : Nat) : ∀ (m : Std.TreeMap Nat (Option UInt8)) (a x : Nat),
    (drops m a n)[x]? = if a ≤ x ∧ x < a + n then none else m[x]? := by
  induction n with
  | zero => intro m a x; rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    intro m a x
    rw [drops, ih, Std.TreeMap.getElem?_erase]
    simp only [Nat.compare_eq_eq]
    by_cases h1 : a + 1 ≤ x ∧ x < a + 1 + n
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : a = x
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem drop_get (b : Bytes) (s : Span) (x : Nat) : (b.drop s)[x]? = if s.has x then none else b.map[x]? := by
  unfold drop
  by_cases h : s.hi - s.lo ≤ b.map.size
  · rw [ite_eq_left h, drops_get]
    by_cases hx : s.has x = true
    · have := (Span.has_iff _ _).mp hx
      rw [ite_eq_left hx, ite_eq_left (by omega)]
    · have := mt (Span.has_iff _ _).mpr hx
      rw [ite_eq_right hx, ite_eq_right (by omega)]
  rw [ite_eq_right h, Std.TreeMap.getElem?_filter']
  cases b.map[x]? with
  | none => simp
  | some c => cases h : s.has x <;> simp [misses, h]

theorem sub_has (s c : Span) (a : Nat) : (s.sub c).any (·.has a) = (s.has a && !c.has a) := by
  simp only [Span.sub, Span.has, List.any_filter, List.any_cons, List.any_nil, Bool.or_false]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  omega

theorem get?_cut (b : Bytes) (s : Span) (x : Nat) : (b.cut s).get? x = if s.has x then none else b.get? x := by
  simp only [get?, cut, drop_get, rest, List.any_flatMap, sub_has]
  cases h : s.has x <;> simp

theorem get?_clear (b : Bytes) (s : Span) (x : Nat) : (b.clear s).get? x = if s.has x then some 0 else b.get? x := by
  simp only [get?, clear, drop_get, rest, List.any_cons]
  by_cases h : s.has x = true <;> simp [h]

@[simp] theorem getElem?_empty (a : Nat) : (∅ : Bytes)[a]? = none := get?_empty a
theorem getElem?_insert (b : Bytes) (a x : Nat) (v : UInt8) :
    (b.insert a v)[x]? = if a = x then some v else b[x]? := get?_insert b a x v
theorem getElem?_erase (b : Bytes) (a x : Nat) : (b.erase a)[x]? = if a = x then none else b[x]? := get?_erase b a x
theorem getElem?_cut (b : Bytes) (s : Span) (x : Nat) : (b.cut s)[x]? = if s.has x then none else b[x]? := get?_cut b s x
theorem getElem?_clear (b : Bytes) (s : Span) (x : Nat) :
    (b.clear s)[x]? = if s.has x then some 0 else b[x]? := get?_clear b s x

end Bytes
end Ir
