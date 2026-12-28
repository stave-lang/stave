import Wasm.VecProg

set_option autoImplicit false

namespace Wasm

namespace Memory

def Wrote (m m' : Memory) (q : Nat) (bs : List UInt8) : Prop :=
  m'.slice q bs.length = bs ∧ m'.size = m.size ∧ ∀ x, x < q ∨ q + bs.length ≤ x → m'.get x = m.get x

theorem puts_wrote (m : Memory) (q n : Nat) {b : Nat} (hb : 0 < b) (f : Nat → Nat) : Wrote m (m.puts q b f n) q (VecIr.row n b f) := by
  have hl := VecIr.row_len n b f
  refine ⟨by rw [hl]; exact puts_slice m q hb f n, puts_size m q b f n, fun x hx => ?_⟩
  rw [hl] at hx
  exact puts_out m q b f n hx

theorem put_wrote (m : Memory) (q : Nat) (bs : List UInt8) : Wrote m (m.put q bs) q bs := by
  refine ⟨slice_ext rfl fun i hi => ?_, put_size m q bs, fun x hx => ?_⟩
  · rw [get_put, ite_eq_left (by omega), show q + i - q = i by omega, List.getElem?_eq_getElem hi]; rfl
  · rw [get_put]
    split
    · rw [List.getElem?_eq_none (by omega)]; rfl
    · rfl

end Memory

namespace VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

def wordTy (s : Shape) : IntTy := if s = .b64 then .i64 else .i32

structure Wide (s : Shape) (u : Nat) (mk : BitVec u → Value) : Prop where
  low : s.bits ≤ u
  pos : 0 < u
  load : ∀ g x, (laneLoad g s).value x = mk (lift g u s.bits x)
  store : ∀ v, (laneStore s).number (mk v) = some v.toNat
  bin : ∀ most op a b r st m, op.eval a b = .ok r → plain most (.intBin (wordTy s) op) (mk b :: mk a :: st) m = .ok (mk r :: st) m
  rel : ∀ most op a b st m, plain most (.intRel (wordTy s) op) (mk b :: mk a :: st) m = .ok (bool (op.eval a b) :: st) m
  un : ∀ most op a st m, plain most (.intUn (wordTy s) op) (mk a :: st) m = .ok (mk (op.eval a) :: st) m

theorem wide32 {s : Shape} (hs : s ≠ .b64) : Wide s 32 .i32 := by
  have e : wordTy s = .i32 := by unfold wordTy; rw [ite_eq_right hs]
  refine ⟨by cases s <;> first | exact absurd rfl hs | decide, by decide, fun g x => laneLoad_value g s hs x, laneStore_number s hs, ?_, ?_, ?_⟩
  · intro most op a b r st m h; rw [e]; simp only [plain, h]
  · intro most op a b st m; rw [e]; rfl
  · intro most op a st m; rw [e]; rfl

theorem wide64 : Wide .b64 64 .i64 := by
  refine ⟨by decide, by decide, fun g x => laneLoad_word g x, laneStore_word, ?_, ?_, ?_⟩
  · intro most op a b r st m h; simp only [wordTy, ite_true, plain, h]
  · intro most op a b st m; rfl
  · intro most op a st m; rfl

theorem wide_any (s : Shape) : ∃ u mk, Wide s u mk := by
  by_cases hs : s = .b64
  · subst hs; exact ⟨64, .i64, wide64⟩
  · exact ⟨32, .i32, wide32 hs⟩

theorem line_plain {most : Nat} {i : Instr} {ls st st' : List Value} {m m' : Memory} (h : plain most i st m = .ok st' m')
    (h1 : ∀ x, i ≠ .localGet x) (h2 : ∀ x, i ≠ .localSet x) (h3 : ∀ x, i ≠ .localTee x) :
    line most [i] ⟨ls, st, m⟩ = some ⟨ls, st', m'⟩ := by
  have e : one most i ⟨ls, st, m⟩ = some ⟨ls, st', m'⟩ := by
    unfold one
    split
    · exact absurd rfl (h1 _)
    · exact absurd rfl (h2 _)
    · exact absurd rfl (h3 _)
    · dsimp only
      rw [h]
  simp only [line, e, Option.bind_some]

structure Fits (R : Regs) (N n : Nat) : Prop where
  t : ∀ j, j < n → Free R N (R.t j)
  x : ∀ j, j < n → Free R N (R.x j)
  y : ∀ j, j < n → Free R N (R.y j)
  xy : ∀ j, j < n → R.x j ≠ R.y j

structure Room (m : Memory) (pa pd : BitVec 32) (la ld : Nat) : Prop where
  a : pa.toNat + la ≤ m.size
  d : pd.toNat + ld ≤ m.size
  apart : Apart pa.toNat la pd.toNat ld

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr : Ir.Key} {g : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

def binMid (R : Regs) (s : Shape) (op : IntBin) (j : Nat) : List Instr := [.localGet (R.x j), .localGet (R.y j), .intBin (wordTy s) op]

theorem bin_plain {o : LaneOp} {op : IntBin} (ho : laneBin o = some op) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n)
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hb : Room m pb pd (n * s.bytes) (n * s.bytes)) {al ar : Nat}
    (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      line most ((List.range n).flatMap (binLane R (laneLoad g s) (laneStore s) al s.bytes ar s.bytes (binMid R s op))) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T o [k, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] = .ok bs := by
  obtain ⟨u, mk, W⟩ := wide_any s
  have hr : ∀ i, ∃ r, op.eval (lift g u s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) i))
      (lift g u s.bits (cell s.bytes (m.slice pb.toNat (n * s.bytes)) i)) = .ok r := fun i => by
    cases o <;> simp only [laneBin] at ho <;> first | contradiction | (cases ho; exact ⟨_, rfl⟩)
  let r := fun i => Classical.choose (hr i)
  have hc : ∀ i, _ = Except.ok (r i) := fun i => Classical.choose_spec (hr i)
  obtain ⟨ls', h1, h2⟩ := bin_line (most := most) (st := st) (m := m) (al := al) (ar := ar) (f := fun i => (r i).toNat) (mid := binMid R s op)
    (laneLoad_bytes g s) (laneStore_bytes s) hf.t hf.x hf.y hf.xy ha.a hb.a ha.d ha.apart hb.apart
    (fun j hj ls m' hl hx hy => ⟨ls, mk (r j), (r j).toNat, hl, by
      unfold binMid
      rw [W.load] at hx hy
      rw [line_cons (line_get (c := ⟨ls, st, m'⟩) hx), line_cons (line_get (c := ⟨ls, _, m'⟩) hy)]
      exact line_plain (W.bin most op _ _ _ st m' (hc j)) (by intro x h; cases h) (by intro x h; cases h) (by intro x h; cases h), W.store _, rfl⟩) hl
  exact ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos s) _, lanes_bin ho W.low hk _ _ fun i _ => hc i⟩

def pickMid (R : Regs) (s : Shape) (r : IntRel) (j : Nat) : List Instr :=
  [.localGet (R.x j), .localGet (R.y j), .localGet (R.x j), .localGet (R.y j), .intRel (wordTy s) r, .select]

theorem line_select {b a : Value} {p : Bool} : line most [.select] ⟨ls, bool p :: b :: a :: st, m⟩ = some ⟨ls, (if p then a else b) :: st, m⟩ := by
  cases p <;> rfl

theorem minmax_plain (less : Bool) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n)
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hb : Room m pb pd (n * s.bytes) (n * s.bytes)) {al ar : Nat}
    (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      line most ((List.range n).flatMap (binLane R (laneLoad g s) (laneStore s) al s.bytes ar s.bytes
        (pickMid R s (if less then (if g then IntRel.ltS else .ltU) else if g then .gtS else .gtU)))) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T (if less then .vecMin else .vecMax) [k, k, k]
        [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] = .ok bs := by
  obtain ⟨u, mk, W⟩ := wide_any s
  obtain ⟨ls', h1, h2⟩ := bin_line (most := most) (st := st) (m := m) (al := al) (ar := ar)
    (f := fun i =>
      let x := lift g u s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) i)
      let y := lift g u s.bits (cell s.bytes (m.slice pb.toNat (n * s.bytes)) i)
      (if (if less then (if g then IntRel.ltS else .ltU) else if g then .gtS else .gtU).eval x y then x else y).toNat)
    (mid := pickMid R s (if less then (if g then IntRel.ltS else .ltU) else if g then .gtS else .gtU))
    (laneLoad_bytes g s) (laneStore_bytes s) hf.t hf.x hf.y hf.xy ha.a hb.a ha.d ha.apart hb.apart
    (fun j hj ls m' hl hx hy => ⟨ls, _, _, hl, by
      unfold pickMid
      rw [W.load] at hx hy
      rw [line_cons (line_get (c := ⟨ls, st, m'⟩) hx), line_cons (line_get (c := ⟨ls, _, m'⟩) hy),
        line_cons (line_get (c := ⟨ls, _, m'⟩) hx), line_cons (line_get (c := ⟨ls, _, m'⟩) hy),
        line_cons (line_plain (W.rel most _ _ _ _ m') (by intro x h; cases h) (by intro x h; cases h) (by intro x h; cases h))]
      rw [line_select, ← apply_ite mk], W.store _, rfl⟩) hl
  exact ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos s) _, lanes_minmax less W.pos W.low hk _ _⟩

end

end VecIr

end Wasm
