import Ir.Bytes
import Ir.Value
import Wasm.Syntax

set_option autoImplicit false

namespace Wasm

inductive Value
  | i32 (v : BitVec 32) | i64 (v : BitVec 64) | f32 (bits : BitVec 32) | f64 (bits : BitVec 64) | v128 (bits : BitVec 128)
deriving DecidableEq, Repr

def ValTy.zero : ValTy → Value
  | .i32 => .i32 0 | .i64 => .i64 0 | .f32 => .f32 0 | .f64 => .f64 0 | .v128 => .v128 0

def Value.type : Value → ValTy
  | .i32 _ => .i32 | .i64 _ => .i64 | .f32 _ => .f32 | .f64 _ => .f64 | .v128 _ => .v128

def pageSize : Nat := 65536
def maxPages : Nat := 65536

structure Memory where
  bytes : Ir.Bytes
  pages : Nat

namespace Memory

def size (m : Memory) : Nat := m.pages * pageSize

def get (m : Memory) (a : Nat) : UInt8 := (m.bytes[a]?).getD 0

def put (m : Memory) (a : Nat) : List UInt8 → Memory
  | [] => m
  | b :: bs => put { m with bytes := m.bytes.insert a b } (a + 1) bs

def slice (m : Memory) (a n : Nat) : List UInt8 := (List.range n).map fun i => m.get (a + i)

def load (m : Memory) (a n : Nat) : Option Nat := if a + n ≤ m.size then some (Ir.nat (m.slice a n)) else none

def store (m : Memory) (a n v : Nat) : Option Memory := if a + n ≤ m.size then some (m.put a (Ir.bytes n v)) else none

def grown (m : Memory) (n : Nat) : Memory := { m with pages := m.pages + n }

def fn (m : Memory) (a : BitVec 64) : Option (BitVec 8) :=
  if a.toNat < m.size then some (BitVec.ofNat 8 (m.get a.toNat).toNat) else none

theorem get_put (bs : List UInt8) : ∀ (m : Memory) (a x : Nat),
    (m.put a bs).get x = if a ≤ x then (bs[x - a]?).getD (m.get x) else m.get x := by
  induction bs with
  | nil => intro m a x; simp [put]
  | cons b bs ih =>
    intro m a x
    rw [put, ih]
    have hg : get { m with bytes := m.bytes.insert a b } x = if a = x then b else m.get x := by
      unfold get
      rw [Ir.Bytes.getElem?_insert]
      split <;> rfl
    rw [hg]
    rcases Nat.lt_trichotomy a x with h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, x = a + 1 + k := ⟨x - (a + 1), by omega⟩
      have e1 : a + 1 + k - (a + 1) = k := by omega
      have e2 : a + 1 + k - a = k + 1 := by omega
      simp [e1, e2, show a ≤ a + 1 + k by omega, show a ≠ a + 1 + k by omega]
    · subst h
      simp [show ¬ a + 1 ≤ a by omega]
    · simp [show ¬ a + 1 ≤ x by omega, show ¬ a ≤ x by omega, show a ≠ x by omega]

theorem put_pages (bs : List UInt8) : ∀ (m : Memory) (a : Nat), (m.put a bs).pages = m.pages := by
  induction bs with
  | nil => intro m a; rfl
  | cons b bs ih => intro m a; rw [put, ih]

theorem put_size (m : Memory) (a : Nat) (bs : List UInt8) : (m.put a bs).size = m.size := by
  unfold size; rw [put_pages]

theorem fn_some {m : Memory} {a : BitVec 64} {b : BitVec 8} (h : m.fn a = some b) : a.toNat < m.size := by
  unfold fn at h
  split at h
  · assumption
  · cases h

end Memory

structure Label where
  cont : Nat
  arity : Nat
  height : Nat
deriving DecidableEq, Repr

structure Frame where
  fn : Nat
  pc : Nat
  arity : Nat
  locals : List Value
  stack : List Value
  labels : List Label
deriving DecidableEq, Repr

structure State where
  frames : List Frame
  globals : List Value
  mem : Memory
  left : Nat

inductive Trap
  | unreachable | memory | divZero | divOverflow | table | null | signature
deriving DecidableEq, Repr

inductive Ask
  | grow (pages : Nat)
  | number
deriving DecidableEq, Repr

inductive Stuck
  | noFrame | noCode | badStack | badIndex | badLabel | host (f : Nat) | unmodeled (i : Instr)
deriving DecidableEq, Repr

inductive Out
  | next (s : State)
  | done (vs : List Value) (s : State)
  | trap (k : Trap)
  | full
  | ask (q : Ask) (resume : Value → Option State)
  | stuck (why : Stuck)

inductive Eff
  | ok (stack : List Value) (mem : Memory)
  | trap (k : Trap)
  | ask (q : Ask) (resume : Value → Option (List Value × Memory))
  | stuck (why : Stuck)

def Module.activation (M : Module) (f : Nat) (args : List Value) : Option Frame := do
  let b ← M.body? f
  let t ← M.sig? f
  pure ⟨f, 0, t.results.length, args ++ (b.locals.flatMap fun p => List.replicate p.1 p.2.zero), [], []⟩

def State.sp? (s : State) : Option (BitVec 32) :=
  match s.globals with
  | .i32 v :: _ => some v
  | _ => none

def State.at? (s : State) : Option (Nat × Nat) := s.frames.head?.map fun fr => (fr.fn, fr.pc)

end Wasm
