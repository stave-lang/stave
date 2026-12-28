import Wasm.VecRun

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

structure Regs where
  a : Nat
  b : Nat
  d : Nat
  x : Nat → Nat
  y : Nat → Nat
  t : Nat → Nat

structure Free (R : Regs) (n i : Nat) : Prop where
  size : i < n
  a : i ≠ R.a
  b : i ≠ R.b
  d : i ≠ R.d

structure Held (R : Regs) (n : Nat) (pa : BitVec 32) (w : Value) (pd : BitVec 32) (ls : List Value) : Prop where
  size : ls.length = n
  a : ls[R.a]? = some (.i32 pa)
  b : ls[R.b]? = some w
  d : ls[R.d]? = some (.i32 pd)

section

variable {R : Regs} {most N : Nat} {pa pb pd : BitVec 32} {w : Value}

theorem Held.set {ls : List Value} (h : Held R N pa w pd ls) {i : Nat} (hi : Free R N i) (v : Value) : Held R N pa w pd (ls.set i v) := by
  constructor
  · rw [List.length_set]; exact h.size
  · rw [List.getElem?_set_ne hi.a]; exact h.a
  · rw [List.getElem?_set_ne hi.b]; exact h.b
  · rw [List.getElem?_set_ne hi.d]; exact h.d

theorem line_cons {i : Instr} {is : List Instr} {c c' : Cfg} (h : line most [i] c = some c') : line most (i :: is) c = line most is c' := by
  have e := line_append most [i] is c
  rw [h] at e
  exact e

theorem line_set {x : Nat} {ls st : List Value} {v : Value} {m : Memory} (h : x < ls.length) :
    line most [.localSet x] ⟨ls, v :: st, m⟩ = some ⟨ls.set x v, st, m⟩ := by
  simp only [line, one, Option.bind_some, ite_eq_left h]

theorem line_tee {x : Nat} {ls st : List Value} {v : Value} {m : Memory} (h : x < ls.length) : line most [.localTee x] ⟨ls, v :: st, m⟩ = some ⟨ls.set x v, v :: st, m⟩ := by
  simp only [line, one, Option.bind_some, ite_eq_left h]

theorem line_load {op : LoadOp} {ma : MemArg} {ls st : List Value} {p : BitVec 32} {m : Memory} {z : Nat}
    (h : m.load (p.toNat + ma.offset) op.bytes = some z) :
    line most [.load op ma] ⟨ls, .i32 p :: st, m⟩ = some ⟨ls, op.value z :: st, m⟩ := by
  simp only [line, one, plain, h, Option.bind_some]

theorem line_store {op : StoreOp} {ma : MemArg} {ls st : List Value} {p : BitVec 32} {m m' : Memory} {v : Value} {z : Nat}
    (hv : op.number v = some z) (h : m.store (p.toNat + ma.offset) op.bytes z = some m') :
    line most [.store op ma] ⟨ls, v :: .i32 p :: st, m⟩ = some ⟨ls, st, m'⟩ := by
  simp only [line, one, plain, hv, h, Option.bind_some]

def width : Shape → Nat | .b8 => 0 | .b16 => 1 | .b32 => 2 | .b64 => 3

def laneOut (R : Regs) (so : StoreOp) (al b j : Nat) : List Instr :=
  [.localSet (R.t j), .localGet R.d, .localGet (R.t j), .store so ⟨al, j * b⟩]

theorem laneOut_line {ls st : List Value} (h : Held R N pa w pd ls) {so : StoreOp} {al b n j : Nat} {f : Nat → Nat} {m : Memory} {v : Value} {z : Nat}
    (ht : Free R N (R.t j)) (hb : so.bytes = b) (hj : j < n) (hs : pd.toNat + n * b ≤ m.size) (hv : so.number v = some z)
    (hz : z % 256 ^ b = f j % 256 ^ b) :
    ∃ ls', Held R N pa w pd ls' ∧ line most (laneOut R so al b j) ⟨ls, v :: st, m.puts pd.toNat b f j⟩ = some ⟨ls', st, m.puts pd.toNat b f (j + 1)⟩ := by
  have h' := h.set ht v
  refine ⟨_, h', ?_⟩
  unfold laneOut
  rw [line_cons (line_set (by rw [h.size]; exact ht.size)), line_cons (line_get (c := ⟨_, st, _⟩) h'.d),
    line_cons (line_get (c := ⟨_, .i32 pd :: st, _⟩) (v := v) (by rw [List.getElem?_set_self (by rw [h.size]; exact ht.size)]))]
  exact line_store hv (by rw [hb]; exact Memory.store_puts hs hj hz)

theorem lanes_line {st : List Value} {m : Memory} {b n : Nat} {f : Nat → Nat} {code : Nat → List Instr}
    (h : ∀ j, j < n → ∀ ls, Held R N pa w pd ls → ∃ ls', Held R N pa w pd ls' ∧
      line most (code j) ⟨ls, st, m.puts pd.toNat b f j⟩ = some ⟨ls', st, m.puts pd.toNat b f (j + 1)⟩) :
    ∀ k, k ≤ n → ∀ ls, Held R N pa w pd ls → ∃ ls', Held R N pa w pd ls' ∧
      line most ((List.range k).flatMap code) ⟨ls, st, m⟩ = some ⟨ls', st, m.puts pd.toNat b f k⟩
  | 0, _, ls, hl => ⟨ls, hl, rfl⟩
  | k + 1, hk, ls, hl => by
    obtain ⟨l1, h1, e1⟩ := lanes_line h k (by omega) ls hl
    obtain ⟨l2, h2, e2⟩ := h k hk l1 h1
    refine ⟨l2, h2, ?_⟩
    rw [List.range_succ, List.flatMap_append, line_append, e1, Option.bind_some]
    simpa using e2

def laneIn (r : Nat) (lo : LoadOp) (al b j : Nat) : List Instr := [.localGet r, .load lo ⟨al, j * b⟩]

theorem laneIn_line {ls st : List Value} {r : Nat} {p : BitVec 32} (hr : ls[r]? = some (.i32 p)) {lo : LoadOp} {al b n j b' k : Nat} {f : Nat → Nat}
    {q : Nat} {m : Memory} (hb : lo.bytes = b) (hj : j < n) (hs : p.toNat + n * b ≤ m.size)
    (hd : p.toNat + n * b ≤ q ∨ q + k * b' ≤ p.toNat) :
    line most (laneIn r lo al b j) ⟨ls, st, m.puts q b' f k⟩ =
      some ⟨ls, lo.value (cell b (m.slice p.toNat (n * b)) j) :: st, m.puts q b' f k⟩ := by
  unfold laneIn
  rw [line_cons (line_get (c := ⟨ls, st, _⟩) hr)]
  exact line_load (by rw [hb]; exact Memory.load_apart hs hj hd)

def Apart (p a q b : Nat) : Prop := p + a ≤ q ∨ q + b ≤ p

theorem Apart.part {p a q n b j : Nat} (h : Apart p a q (n * b)) (hj : j ≤ n) : p + a ≤ q ∨ q + j * b ≤ p := by
  have := Nat.mul_le_mul_right b hj
  rcases h with h | h
  · exact .inl h
  · exact .inr (by omega)

def unLane (R : Regs) (lo : LoadOp) (so : StoreOp) (al b ar b' : Nat) (at_ : Nat → Nat) (mid : Nat → List Instr) (j : Nat) : List Instr :=
  laneIn R.a lo al b (at_ j) ++ mid j ++ laneOut R so ar b' j

theorem un_line {st : List Value} {m : Memory} {lo : LoadOp} {so : StoreOp} {al b ar b' n n' : Nat} {at_ : Nat → Nat} {mid : Nat → List Instr} {f : Nat → Nat}
    (hb : lo.bytes = b) (hb' : so.bytes = b') (ht : ∀ j, j < n → Free R N (R.t j)) (hi : ∀ j, j < n → at_ j < n') (ha : pa.toNat + n' * b ≤ m.size) (hd : pd.toNat + n * b' ≤ m.size)
    (had : Apart pa.toNat (n' * b) pd.toNat (n * b'))
    (hm : ∀ j, j < n → ∀ ls m', Held R N pa w pd ls → ∃ ls' v z, Held R N pa w pd ls' ∧
      line most (mid j) ⟨ls, lo.value (cell b (m.slice pa.toNat (n' * b)) (at_ j)) :: st, m'⟩ = some ⟨ls', v :: st, m'⟩ ∧
      so.number v = some z ∧ z % 256 ^ b' = f j % 256 ^ b') {ls : List Value} (hl : Held R N pa w pd ls) :
    ∃ ls', Held R N pa w pd ls' ∧
      line most ((List.range n).flatMap (unLane R lo so al b ar b' at_ mid)) ⟨ls, st, m⟩ = some ⟨ls', st, m.puts pd.toNat b' f n⟩ := by
  refine lanes_line (fun j hj ls hl => ?_) n (Nat.le_refl n) ls hl
  obtain ⟨l1, v, z, h1, e1, hv, hz⟩ := hm j hj ls (m.puts pd.toNat b' f j) hl
  obtain ⟨l2, h2, e2⟩ := laneOut_line (most := most) (st := st) (al := ar) h1 (ht j hj) hb' hj hd hv hz
  refine ⟨l2, h2, ?_⟩
  unfold unLane
  rw [line_append, line_append, laneIn_line hl.a hb (hi j hj) ha (had.part (Nat.le_of_lt hj)), Option.bind_some, e1, Option.bind_some, e2]

def binLane (R : Regs) (lo : LoadOp) (so : StoreOp) (al b ar b' : Nat) (mid : Nat → List Instr) (j : Nat) : List Instr :=
  laneIn R.a lo al b j ++ [.localSet (R.x j)] ++ laneIn R.b lo al b j ++ [.localSet (R.y j)] ++ mid j ++ laneOut R so ar b' j

theorem bin_line {st : List Value} {m : Memory} {lo : LoadOp} {so : StoreOp} {al b ar b' n : Nat} {mid : Nat → List Instr} {f : Nat → Nat}
    (hb : lo.bytes = b) (hb' : so.bytes = b') (ht : ∀ j, j < n → Free R N (R.t j)) (hx : ∀ j, j < n → Free R N (R.x j))
    (hy : ∀ j, j < n → Free R N (R.y j)) (hxy : ∀ j, j < n → R.x j ≠ R.y j) (ha : pa.toNat + n * b ≤ m.size)
    (hp : pb.toNat + n * b ≤ m.size) (hd : pd.toNat + n * b' ≤ m.size)
    (had : Apart pa.toNat (n * b) pd.toNat (n * b')) (hbd : Apart pb.toNat (n * b) pd.toNat (n * b'))
    (hm : ∀ j, j < n → ∀ ls m', Held R N pa (.i32 pb) pd ls → ls[R.x j]? = some (lo.value (cell b (m.slice pa.toNat (n * b)) j)) →
      ls[R.y j]? = some (lo.value (cell b (m.slice pb.toNat (n * b)) j)) → ∃ ls' v z, Held R N pa (.i32 pb) pd ls' ∧
      line most (mid j) ⟨ls, st, m'⟩ = some ⟨ls', v :: st, m'⟩ ∧ so.number v = some z ∧ z % 256 ^ b' = f j % 256 ^ b')
    {ls : List Value} (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls', Held R N pa (.i32 pb) pd ls' ∧
      line most ((List.range n).flatMap (binLane R lo so al b ar b' mid)) ⟨ls, st, m⟩ = some ⟨ls', st, m.puts pd.toNat b' f n⟩ := by
  refine lanes_line (fun j hj ls hl => ?_) n (Nat.le_refl n) ls hl
  have k1 := hl.set (hx j hj) (lo.value (cell b (m.slice pa.toNat (n * b)) j))
  have k2 := k1.set (hy j hj) (lo.value (cell b (m.slice pb.toNat (n * b)) j))
  have sx : R.x j < ls.length := by rw [hl.size]; exact (hx j hj).size
  have sy : R.y j < (ls.set (R.x j) (lo.value (cell b (m.slice pa.toNat (n * b)) j))).length := by rw [k1.size]; exact (hy j hj).size
  obtain ⟨l1, v, z, h1, e1, hv, hz⟩ := hm j hj _ (m.puts pd.toNat b' f j) k2
    (by rw [List.getElem?_set_ne (hxy j hj).symm, List.getElem?_set_self sx]) (by rw [List.getElem?_set_self sy])
  obtain ⟨l2, h2, e2⟩ := laneOut_line (most := most) (st := st) (al := ar) h1 (ht j hj) hb' hj hd hv hz
  refine ⟨l2, h2, ?_⟩
  unfold binLane
  rw [line_append, line_append, line_append, line_append, line_append, laneIn_line hl.a hb hj ha (had.part (Nat.le_of_lt hj)), Option.bind_some,
    line_set sx, Option.bind_some, laneIn_line k1.b hb hj hp (hbd.part (Nat.le_of_lt hj)), Option.bind_some, line_set sy, Option.bind_some,
    e1, Option.bind_some, e2]

end

end Wasm.VecIr
