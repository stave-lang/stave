import Ir.Bytes
import Ir.Value
set_option autoImplicit false

namespace Ir

inductive Kind | slot | heap | static | text deriving DecidableEq, Repr

structure Region where
  base : Word
  size : Nat
  kind : Kind
deriving DecidableEq, Repr

structure Mem where
  bytes : Bytes
  live : List Region
  thread : Word

def Mem.byte (m : Mem) (a : Word) : Option UInt8 := m.bytes[a.toNat]?

def Mem.Less (n m : Mem) : Prop :=
  (∀ a b, n.byte a = some b → m.byte a = some b) ∧ (∀ r ∈ n.live, r ∈ m.live) ∧ n.thread = m.thread

def Region.apart (a b : Region) : Bool :=
  a.base != b.base && (a.base.toNat + a.size ≤ b.base.toNat || b.base.toNat + b.size ≤ a.base.toNat)

def Region.has (r : Region) (a : Word) (n : Nat) : Bool :=
  r.base.toNat ≤ a.toNat && a.toNat + n ≤ r.base.toNat + r.size

structure Mem.Ok (m : Mem) : Prop where
  apart : m.live.Pairwise fun a b => a.apart b = true
  fits : ∀ r ∈ m.live, r.base.toNat + r.size ≤ 2 ^ 64
  tidy : ∀ a b, m.byte a = some b → ∃ r ∈ m.live, r.has a 1 = true

inductive Wrong
  | dead | readOnly | overlap | unreachable | badFn | stuck
deriving DecidableEq, Repr

def Mem.reach (m : Mem) (a : Word) (n : Nat) (w : Bool) : Option Wrong :=
  if n = 0 then none
  else if m.live.any fun r => r.has a n && (!w || r.kind != .text) then none
  else if m.live.any (·.has a n) then some .readOnly
  else some .dead

def Mem.raw (m : Mem) (a : Word) (fill : Raw) : Raw := fun i => (m.byte (a + BitVec.ofNat 64 i)).getD (fill i)

def near : Nat := 4611686018427387904

theorem near_add {a : Word} {i : Nat} (h : a.toNat < near ∧ i < near) : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  unfold near at h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def Mem.raw.quick (m : Mem) (a : Word) (fill : Raw) : Raw := fun i =>
  if a.toNat < near ∧ i < near then (m.bytes[a.toNat + i]?).getD (fill i)
  else (m.byte (a + BitVec.ofNat 64 i)).getD (fill i)

@[csimp] theorem Mem.raw_quick : @Mem.raw = @Mem.raw.quick := by
  funext m a fill i
  unfold Mem.raw Mem.raw.quick Mem.byte
  by_cases h : a.toNat < near ∧ i < near
  · rw [ite_eq_left h, near_add h]
  · rw [ite_eq_right h]

def Mem.poke (m : Mem) (a : Word) (c : Option UInt8) : Mem :=
  match c with
  | some b => { m with bytes := m.bytes.insert a.toNat b }
  | none => { m with bytes := m.bytes.erase a.toNat }

def Mem.write (m : Mem) (a : Word) : Cells → Mem
  | [] => m
  | c :: cs => (m.poke a c).write (a + 1) cs

def Mem.cells (m : Mem) (a : Word) (n : Nat) : Cells := (List.range n).map fun i => m.byte (a + BitVec.ofNat 64 i)

def pokes (b : Bytes) (n : Nat) : Cells → Bytes
  | [] => b
  | some x :: cs => pokes (b.insert n x) (n + 1) cs
  | none :: cs => pokes (b.erase n) (n + 1) cs

def Mem.write.quick (m : Mem) (a : Word) (cs : Cells) : Mem :=
  if a.toNat < near ∧ cs.length < near then { m with bytes := pokes m.bytes a.toNat cs } else m.write a cs

theorem Mem.write_pokes (cs : Cells) : ∀ (m : Mem) (a : Word), a.toNat + cs.length < 2 ^ 64 →
    m.write a cs = { m with bytes := pokes m.bytes a.toNat cs } := by
  induction cs with
  | nil => intro m a _; rfl
  | cons c cs ih =>
    intro m a h
    rw [List.length_cons] at h
    have e : (a + 1).toNat = a.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl]; omega
    rw [Mem.write, ih _ _ (by rw [e]; omega), e]
    cases c <;> rfl

@[csimp] theorem Mem.write_quick : @Mem.write = @Mem.write.quick := by
  funext m a cs
  unfold Mem.write.quick
  by_cases h : a.toNat < near ∧ cs.length < near
  · rw [ite_eq_left h]
    unfold near at h
    exact Mem.write_pokes cs m a (by omega)
  · rw [ite_eq_right h]

def Mem.cells.quick (m : Mem) (a : Word) (n : Nat) : Cells :=
  if a.toNat < near ∧ n < near then (List.range n).map fun i => m.bytes[a.toNat + i]?
  else (List.range n).map fun i => m.byte (a + BitVec.ofNat 64 i)

@[csimp] theorem Mem.cells_quick : @Mem.cells = @Mem.cells.quick := by
  funext m a n
  unfold Mem.cells Mem.cells.quick
  by_cases h : a.toNat < near ∧ n < near
  · rw [ite_eq_left h]
    refine List.map_congr_left fun i hi => ?_
    rw [Mem.byte, near_add ⟨h.1, Nat.lt_trans (List.mem_range.mp hi) h.2⟩]
  · rw [ite_eq_right h]

def place : List Lay → List Word → List Region → Option (List Region)
  | [], [], _ => some []
  | l :: ls, a :: as, live =>
    let r : Region := ⟨a, l.size, .slot⟩
    if a ≠ 0 ∧ a.toNat % l.align = 0 ∧ a.toNat + l.size < 2 ^ 64 ∧ live.all (r.apart ·) then
      (place ls as (r :: live)).map (r :: ·)
    else none
  | _, _, _ => none

def Mem.open (m : Mem) (rs : List Region) : Mem := { m with live := rs ++ m.live }

def Region.span (r : Region) : Span := ⟨r.base.toNat, r.base.toNat + r.size⟩

def Mem.close (m : Mem) (rs : List Region) : Mem where
  bytes := rs.foldl (fun b r => (List.range r.size).foldl (fun b i => b.erase (r.base.toNat + i)) b) m.bytes
  live := m.live.filter (· ∉ rs)
  thread := m.thread

def Mem.close.quick (m : Mem) (rs : List Region) : Mem := if rs.isEmpty then m else m.close rs

@[csimp] theorem Mem.close_quick : @Mem.close = @Mem.close.quick := by
  funext m rs
  cases rs with
  | nil =>
    show Mem.mk m.bytes (m.live.filter fun x => decide (x ∉ [])) m.thread = m
    rw [List.filter_eq_self.mpr fun x _ => decide_eq_true List.not_mem_nil]
  | cons r rs => rfl

end Ir
