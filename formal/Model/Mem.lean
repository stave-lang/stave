namespace Model

abbrev Tag := List Nat

inductive Kind where
  | read
  | write
deriving DecidableEq, Repr

inductive Perm where
  | reserved
  | active
  | frozen
  | cell
  | dead
deriving DecidableEq, Repr

def Perm.child : Perm → Kind → Option Perm
  | .reserved, .read => some .reserved
  | .reserved, .write => some .active
  | .active, _ => some .active
  | .frozen, .read => some .frozen
  | .frozen, .write => none
  | .cell, _ => some .cell
  | .dead, _ => none

def Perm.foreign : Perm → Kind → Perm
  | .cell, _ => .cell
  | .dead, _ => .dead
  | .reserved, .read => .reserved
  | .active, .read => .frozen
  | .frozen, .read => .frozen
  | .reserved, .write => .dead
  | .active, .write => .dead
  | .frozen, .write => .dead

def Above (a t : Tag) : Prop := a <:+ t

instance (a t : Tag) : Decidable (Above a t) := inferInstanceAs (Decidable (a <:+ t))

abbrev Perms := List (Tag × Perm)

def judge (t : Tag) (k : Kind) : Perms → Option Perms
  | [] => some []
  | (a, p) :: rest =>
    match judge t k rest with
    | none => none
    | some rest' =>
      if Above a t then (p.child k).map (fun q => (a, q) :: rest')
      else some ((a, p.foreign k) :: rest')

def permOf (ps : Perms) (t : Tag) : Option Perm := (ps.find? (fun e => e.1 = t)).map (·.2)

structure Slot where
  val : Option Nat
  perms : Perms
deriving DecidableEq, Repr

def Slot.touch (s : Slot) (t : Tag) (k : Kind) : Option Perms :=
  if (permOf s.perms t).isSome then judge t k s.perms else none

structure MemBlock where
  live : Bool
  slots : List Slot
deriving DecidableEq, Repr

structure Ptr where
  block : Nat
  off : Nat
  tag : Tag
deriving DecidableEq, Repr

def Ptr.add (p : Ptr) (n : Nat) : Ptr := { p with off := p.off + n }

structure Mem where
  blocks : List MemBlock
  next : Nat
deriving DecidableEq, Repr

namespace Mem

def empty : Mem := ⟨[], 0⟩

def slotAt (m : Mem) (b o : Nat) : Option Slot :=
  match m.blocks[b]? with
  | some B => if B.live then B.slots[o]? else none
  | none => none

def valAt (m : Mem) (b o : Nat) : Option Nat := (m.slotAt b o).bind (·.val)

def permAt (m : Mem) (b o : Nat) (t : Tag) : Option Perm := (m.slotAt b o).bind (fun s => permOf s.perms t)

def putSlot (m : Mem) (b o : Nat) (s : Slot) : Mem :=
  { m with blocks := m.blocks.modify b (fun B => { B with slots := B.slots.set o s }) }

def read (m : Mem) (p : Ptr) : Option (Nat × Mem) :=
  match m.slotAt p.block p.off with
  | none => none
  | some s =>
    match s.touch p.tag .read, s.val with
    | some ps, some v => some (v, m.putSlot p.block p.off ⟨some v, ps⟩)
    | _, _ => none

def write (m : Mem) (p : Ptr) (v : Nat) : Option Mem :=
  match m.slotAt p.block p.off with
  | none => none
  | some s => (s.touch p.tag .write).map (fun ps => m.putSlot p.block p.off ⟨some v, ps⟩)

def take (m : Mem) (p : Ptr) : Option (Nat × Mem) :=
  match m.slotAt p.block p.off with
  | none => none
  | some s =>
    match s.touch p.tag .read, s.val with
    | some ps, some v => some (v, m.putSlot p.block p.off ⟨none, ps⟩)
    | _, _ => none

def poke (m : Mem) (p : Ptr) (v : Nat) : Option Mem :=
  match m.slotAt p.block p.off with
  | none => none
  | some s => (judge p.tag .write s.perms).map (fun ps => m.putSlot p.block p.off ⟨some v, ps⟩)

def alloc (m : Mem) (n : Nat) : Ptr × Mem :=
  (⟨m.blocks.length, 0, [m.next]⟩,
    ⟨m.blocks ++ [⟨true, List.replicate n ⟨none, [([m.next], .active)]⟩⟩], m.next + 1⟩)

def free (m : Mem) (p : Ptr) : Option Mem :=
  match m.blocks[p.block]? with
  | none => none
  | some B =>
    if B.live ∧ p.off = 0 ∧ p.tag.length = 1 ∧
        B.slots.all (fun s => (permOf s.perms p.tag).any (· ≠ .dead)) then
      some { m with blocks := m.blocks.modify p.block (fun B => { B with live := false }) }
    else none

def borrowSlots (m : Mem) (p : Ptr) (q : Perm) : Nat → Option Mem
  | 0 => some m
  | n + 1 =>
    match m.slotAt p.block (p.off + n) with
    | none => none
    | some s =>
      if (permOf s.perms p.tag).isSome ∧ s.perms.all (fun e => Above e.1 p.tag → e.2 ≠ .dead) then
        borrowSlots (m.putSlot p.block (p.off + n) { s with perms := (m.next :: p.tag, q) :: s.perms }) p q n
      else none

def borrow (m : Mem) (p : Ptr) (n : Nat) (q : Perm) : Option (Ptr × Mem) :=
  (m.borrowSlots p q n).map (fun m' => ({ p with tag := m.next :: p.tag }, { m' with next := m.next + 1 }))

end Mem

inductive Access where
  | read (p : Ptr)
  | write (p : Ptr) (v : Nat)
deriving DecidableEq, Repr

def Access.ptr : Access → Ptr
  | .read p => p
  | .write p _ => p

def Access.kind : Access → Kind
  | .read _ => .read
  | .write _ _ => .write

def Mem.access (m : Mem) : Access → Option Mem
  | .read p => (m.read p).map (·.2)
  | .write p v => m.write p v

def Mem.accesses (m : Mem) : List Access → Option Mem
  | [] => some m
  | a :: as => (m.access a).bind (fun m' => m'.accesses as)

end Model
