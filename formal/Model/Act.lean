import Model.MemFacts

namespace Model

structure Reply where
  ret : Int := 0
  writes : List (Ptr × Nat) := []
  stops : Bool := false

structure World where
  mem : Mem := Mem.empty
  gone : List Nat := []
  time : Nat := 0
  ask : Nat → Ptr → Nat → Reply := fun _ _ _ => {}

inductive Res (α : Type) where
  | ok (a : α) (w : World)
  | stop (w : World)
  | ub

def Act (α : Type) := World → Res α

namespace Act

def pure {α : Type} (a : α) : Act α := fun w => .ok a w

def bind {α β : Type} (x : Act α) (f : α → Act β) : Act β := fun w =>
  match x w with
  | .ok a w' => f a w'
  | .stop w' => .stop w'
  | .ub => .ub

instance : Monad Act where
  pure := Act.pure
  bind := Act.bind

def trap {α : Type} : Act α := fun w => .stop w

def guard (c : Prop) [Decidable c] : Act Unit := fun w => if c then .ok () w else .stop w

def onMem {α : Type} (f : Mem → Option (α × Mem)) : Act α := fun w =>
  match f w.mem with
  | some (a, m) => .ok a { w with mem := m }
  | none => .ub

def read (p : Ptr) : Act Nat := onMem (fun m => m.read p)

def write (p : Ptr) (v : Nat) : Act Unit := onMem (fun m => (m.write p v).map (fun m' => ((), m')))

def take (p : Ptr) : Act Nat := onMem (fun m => m.take p)

def free (p : Ptr) : Act Unit := onMem (fun m => (m.free p).map (fun m' => ((), m')))

def borrow (p : Ptr) (n : Nat) (q : Perm) : Act Ptr := onMem (fun m => m.borrow p n q)

def reply (p : Ptr) (n : Nat) : Act Reply := fun w => .ok (w.ask w.time p n) { w with time := w.time + 1 }

def nowhere : Ptr := ⟨0, 0, []⟩

def alloc (n : Nat) : Act (Option Ptr) := do
  let r ← reply nowhere 0
  if r.stops then return none
  let p ← onMem (fun m => some (m.alloc n))
  return some p

def outside : Act Unit := do
  let r ← reply nowhere 0
  if r.stops then trap

def drop (v : Nat) : Act Unit := fun w => outside { w with gone := w.gone ++ [v] }

def pokes (m : Mem) : List (Ptr × Nat) → Option Mem
  | [] => some m
  | (p, v) :: rest => (m.poke p v).bind (fun m' => pokes m' rest)

def foreign (p : Ptr) (n : Nat) : Act Int := do
  let r ← reply p n
  onMem (fun m => (pokes m r.writes).map (fun m' => ((), m')))
  if r.stops then trap
  return r.ret

def Ensures {α : Type} (x : Act α) (w : World) (Q : α → World → Prop) (S : World → Prop := fun _ => True) : Prop :=
  match x w with
  | .ok a w' => Q a w'
  | .stop w' => S w'
  | .ub => False

theorem pure_def {α : Type} (a : α) (w : World) : (Pure.pure a : Act α) w = .ok a w := rfl

theorem bind_def {α β : Type} (x : Act α) (f : α → Act β) (w : World) :
    (x >>= f) w = match x w with | .ok a w' => f a w' | .stop w' => .stop w' | .ub => .ub := rfl

theorem ensures_pure {α : Type} {a : α} {w : World} {Q : α → World → Prop} {S : World → Prop} (h : Q a w) :
    Ensures (Pure.pure a) w Q S := h

theorem ensures_bind {α β : Type} {x : Act α} {f : α → Act β} {w : World} {R : α → World → Prop}
    {Q : β → World → Prop} {S : World → Prop} (hx : Ensures x w R S) (hf : ∀ a w', R a w' → Ensures (f a) w' Q S) :
    Ensures (x >>= f) w Q S := by
  unfold Ensures at hx ⊢
  rw [bind_def]
  cases h : x w with
  | ok a w' => rw [h] at hx; exact hf a w' hx
  | stop w' => rw [h] at hx; exact hx
  | ub => rw [h] at hx; exact hx

theorem ensures_mono {α : Type} {x : Act α} {w : World} {R Q : α → World → Prop} {S T : World → Prop}
    (h : Ensures x w R S) (hq : ∀ a w', R a w' → Q a w') (hs : ∀ w', S w' → T w') : Ensures x w Q T := by
  unfold Ensures at h ⊢
  cases e : x w with
  | ok a w' => rw [e] at h; exact hq a w' h
  | stop w' => rw [e] at h; exact hs w' h
  | ub => rw [e] at h; exact h

theorem ensures_guard {c : Prop} [Decidable c] {w : World} {Q : Unit → World → Prop} {S : World → Prop}
    (h : c → Q () w) (hs : ¬ c → S w) : Ensures (guard c) w Q S := by
  unfold Ensures guard
  by_cases hc : c
  · simp only [hc, ite_true]; exact h hc
  · simp only [hc, ite_false]; exact hs hc

theorem ensures_onMem {α : Type} {f : Mem → Option (α × Mem)} {w : World} {Q : α → World → Prop} {S : World → Prop}
    {a : α} {m : Mem} (h : f w.mem = some (a, m)) (hq : Q a { w with mem := m }) : Ensures (onMem f) w Q S := by
  unfold Ensures onMem
  rw [h]; exact hq

end Act

structure Buf where
  ptr : Ptr
  len : Nat
  cap : Nat
deriving DecidableEq, Repr

structure Buf.Room (m : Mem) (b : Buf) : Prop where
  len : b.len ≤ b.cap
  off : b.ptr.off = 0
  root : b.ptr.tag.length = 1
  owns : ∀ i, i < b.cap → m.Owns b.ptr.block i b.ptr.tag
  exact : 0 < b.cap → ∃ B, m.blocks[b.ptr.block]? = some B ∧ B.live = true ∧ B.slots.length = b.cap

structure Buf.Holds (m : Mem) (b : Buf) (xs : List Nat) : Prop where
  room : b.Room m
  len : b.len = xs.length
  elems : ∀ i, i < b.len → m.valAt b.ptr.block i = xs[i]?

def SameElse (m m' : Mem) (b : Nat) : Prop :=
  m.blocks.length ≤ m'.blocks.length ∧ ∀ b' o, b' < m.blocks.length → b' ≠ b → m'.slotAt b' o = m.slotAt b' o

def Inside (p : Ptr) (n : Nat) (r : Reply) : Prop :=
  ∀ e ∈ r.writes, e.1.block = p.block ∧ e.1.tag = p.tag ∧ p.off ≤ e.1.off ∧ e.1.off < p.off + n

end Model
