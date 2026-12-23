import Model

open Model

namespace Buffers

def Buf.fresh : Buf := ⟨⟨0, 0, [0]⟩, 0, 0⟩

def deed (m : Mem) : Ptr × Nat → Option Mem
  | (p, 0) => m.free p
  | (p, 1) => (m.read p).map (·.2)
  | (p, v + 2) => m.write p v

def deeds (home : Nat) (m : Mem) : List (Ptr × Nat) → Mem
  | [] => m
  | e :: es => deeds home (if e.1.block = home then m else (deed m e).getD m) es

def release (home v : Nat) : Act Unit := fun w =>
  let r := w.ask w.time Act.nowhere 0
  let w' := { w with mem := deeds home w.mem r.writes, gone := w.gone ++ [v], time := w.time + 1 }
  if r.stops then .stop w' else .ok () w'

def sized (m : Mem) (p : Ptr) (n : Nat) : Bool := (m.blocks[p.block]?).any (·.slots.length = n)

def freeSized (p : Ptr) (n : Nat) : Act Unit :=
  Act.onMem (fun m => if sized m p n then (m.free p).map (fun m' => ((), m')) else none)

def moveSlots (src dst : Ptr) : Nat → Act Unit
  | 0 => pure ()
  | n + 1 => do
    moveSlots src dst n
    let v ← Act.take (src.add n)
    Act.write (dst.add n) v

def growTo (b : Buf) (cap : Nat) : Act Buf := do
  match ← Act.alloc cap with
  | none => Act.trap
  | some p =>
    if b.cap = 0 then return ⟨p, b.len, cap⟩
    moveSlots b.ptr p b.len
    freeSized b.ptr b.cap
    return ⟨p, b.len, cap⟩

def grown (b : Buf) (extra : Nat) : Nat := max (b.len + extra) (if b.cap < 4 then 4 else 2 * b.cap)

def reserve (b : Buf) (extra : Nat) : Act Buf :=
  if b.cap - b.len ≥ extra then pure b else growTo b (grown b extra)

def push (b : Buf) (x : Nat) : Act Buf := do
  let b ← reserve b 1
  Act.write (b.ptr.add b.len) x
  return { b with len := b.len + 1 }

def pop (b : Buf) : Act (Option Nat × Buf) :=
  if b.len = 0 then pure (none, b) else do
    let v ← Act.take (b.ptr.add (b.len - 1))
    return (some v, { b with len := b.len - 1 })

def dropTail (b : Buf) : Nat → Act Buf
  | 0 => pure b
  | k + 1 =>
    if b.len = 0 then pure b else do
      let b' : Buf := { b with len := b.len - 1 }
      let v ← Act.take (b.ptr.add b'.len)
      release b.ptr.block v
      dropTail b' k

def truncate (b : Buf) (n : Nat) : Act Buf := dropTail b (b.len - n)

def get (b : Buf) (i : Nat) : Act Nat := do
  Act.guard (i < b.len)
  Act.read (b.ptr.add i)

def set (b : Buf) (i x : Nat) : Act Unit := do
  Act.guard (i < b.len)
  let old ← Act.take (b.ptr.add i)
  release b.ptr.block old
  Act.write (b.ptr.add i) x

def setLate (b : Buf) (i x : Nat) : Act Unit := do
  Act.guard (i < b.len)
  let old ← Act.take (b.ptr.add i)
  Act.write (b.ptr.add i) x
  release b.ptr.block old

def swap (b : Buf) (i j : Nat) : Act Unit := do
  Act.guard (i < b.len ∧ j < b.len)
  if i = j then return ()
  let x ← Act.take (b.ptr.add i)
  let y ← Act.take (b.ptr.add j)
  Act.write (b.ptr.add i) y
  Act.write (b.ptr.add j) x

def swapRemove (b : Buf) (i : Nat) : Act (Nat × Buf) := do
  Act.guard (i < b.len)
  let x ← Act.take (b.ptr.add i)
  if i ≠ b.len - 1 then
    let y ← Act.take (b.ptr.add (b.len - 1))
    Act.write (b.ptr.add i) y
  return (x, { b with len := b.len - 1 })

def dropBuf (b : Buf) : Act Unit := do
  let b ← truncate b 0
  if b.cap ≠ 0 then freeSized b.ptr b.cap

inductive Op where
  | push (x : Nat)
  | pop
  | truncate (n : Nat)
  | reserve (n : Nat)
  | get (i : Nat)
  | set (i x : Nat)
  | swap (i j : Nat)
  | swapRemove (i : Nat)
deriving DecidableEq, Repr

def step (b : Buf) : Op → Act (List Nat × Buf)
  | .push x => return ([], ← push b x)
  | .pop => do let (r, b) ← pop b; return (r.toList, b)
  | .truncate n => return ([], ← truncate b n)
  | .reserve n => return ([], ← reserve b n)
  | .get i => do let _ ← get b i; return ([], b)
  | .set i x => do set b i x; return ([], b)
  | .swap i j => do swap b i j; return ([], b)
  | .swapRemove i => do let (x, b) ← swapRemove b i; return ([x], b)

def script (b : Buf) : List Op → Act (List Nat × Buf)
  | [] => return ([], b)
  | o :: os => do
    let (r, b) ← step b o
    let (rs, b) ← script b os
    return (r ++ rs, b)

def given : List Op → List Nat
  | [] => []
  | .push x :: os => x :: given os
  | .set _ x :: os => x :: given os
  | _ :: os => given os

def life (ops : List Op) : Act (List Nat) := do
  let (out, b) ← script Buf.fresh ops
  dropBuf b
  return out

def AtMostOnce (before : List Nat) (w : World) : Prop := ∃ rest, (w.gone ++ rest).Perm before

structure Part where
  ptr : Ptr
  len : Nat
deriving DecidableEq, Repr

def Part.covers (q : Part) (b o : Nat) : Prop := q.ptr.block = b ∧ q.ptr.off ≤ o ∧ o < q.ptr.off + q.len

def Full (m : Mem) (q : Part) : Prop :=
  ∀ i, i < q.len → m.Owns q.ptr.block (q.ptr.off + i) q.ptr.tag ∧ (m.valAt q.ptr.block (q.ptr.off + i)).isSome

def splitAt (q : Part) (mid : Nat) : Act (Part × Part) := do
  Act.guard (mid ≤ q.len)
  let a ← Act.borrow q.ptr mid .reserved
  let b ← Act.borrow (q.ptr.add mid) (q.len - mid) .reserved
  return (⟨a, mid⟩, ⟨b, q.len - mid⟩)

def Through (q : Part) (a : Access) : Prop := a.ptr.tag = q.ptr.tag ∧ q.covers a.ptr.block a.ptr.off

structure Arena where
  base : Nat
  cap : Nat
  used : Nat
deriving DecidableEq, Repr

def pad (a : Arena) (al : Nat) : Nat := (al - (a.base + a.used) % al) % al

def takeN (a : Arena) (al total : Nat) : Option (Nat × Arena) :=
  if pad a al > a.cap - a.used ∨ total > a.cap - a.used - pad a al then none
  else some (a.used + pad a al, { a with used := a.used + pad a al + total })

def takes (a : Arena) : List (Nat × Nat) → List (Nat × Nat) × Arena
  | [] => ([], a)
  | (al, total) :: rs =>
    match takeN a al total with
    | none => takes a rs
    | some (at', a') => let (qs, z) := takes a' rs; ((at', total) :: qs, z)

end Buffers
