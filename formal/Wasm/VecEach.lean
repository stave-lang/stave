import Wasm.VecPlain

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr : Ir.Key} {g : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

def castMid (g : Bool) (s sd : Shape) : List Instr :=
  if s = .b64 then (if sd = .b64 then [] else [.cvt .wrap]) else if sd = .b64 then [.cvt (if g then .extendS else .extendU)] else []

theorem lift_num {u : Nat} (hu : s.bits ≤ u) (g : Bool) (x : Nat) :
    lift g u s.bits x = BitVec.ofInt u (num g (BitVec.ofNat s.bits x)) := ext_ofInt g u _ (.inr hu)

theorem castMid_line (g : Bool) (s sd : Shape) (x : Nat) : ∃ v z, line most (castMid g s sd) ⟨ls, (laneLoad g s).value x :: st, m⟩ = some ⟨ls, v :: st, m⟩ ∧
    (laneStore sd).number v = some z ∧ z % 256 ^ sd.bytes = (BitVec.ofInt sd.bits (num g (BitVec.ofNat s.bits x))).toNat := by
  unfold castMid
  rw [octet_pow]
  by_cases hs : s = .b64
  · subst hs
    rw [laneLoad_word]
    by_cases hd : sd = .b64
    · subst hd
      refine ⟨_, _, rfl, laneStore_word _, ?_⟩
      have h : lift g 64 64 x = BitVec.ofInt 64 (num g (BitVec.ofNat Shape.b64.bits x)) := lift_num (s := .b64) (by decide) g x
      rw [h]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    · rw [ite_eq_left rfl, ite_eq_right hd]
      refine ⟨.i32 ((lift g 64 Shape.b64.bits x).setWidth 32), _, rfl, laneStore_number sd hd _, low_same _ _ ?_⟩
      have h32 : sd.bits ≤ 32 := by cases sd <;> first | exact absurd rfl hd | decide
      rw [lift_num (by decide), low_ofInt (by decide), low_ofInt h32]
  · have h32 : s.bits ≤ 32 := by cases s <;> first | exact absurd rfl hs | decide
    rw [laneLoad_value g s hs]
    by_cases hd : sd = .b64
    · subst hd
      rw [ite_eq_right hs, ite_eq_left rfl]
      refine ⟨.i64 (Vec.ext g 64 (lift g 32 s.bits x)), _, by cases g <;> rfl, laneStore_word _, ?_⟩
      have e : Vec.ext g 64 (lift g 32 s.bits x) = BitVec.ofInt 64 (num g (BitVec.ofNat s.bits x)) := by
        rw [ext_ofInt g 64 _ (.inr (by decide)), lift, num_lift (by decide) h32]
      rw [e]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    · rw [ite_eq_right hs, ite_eq_right hd]
      have h' : sd.bits ≤ 32 := by cases sd <;> first | exact absurd rfl hd | decide
      refine ⟨_, _, rfl, laneStore_number sd hd _, low_same _ _ ?_⟩
      rw [lift_num h32, low_ofInt h']

theorem cast_line {gd : Bool} {sd : Shape} {n' : Nat} {at_ : Nat → Nat} {al ar : Nat} (hf : Fits R N n) (hi : ∀ j, j < n → at_ j < n')
    (ha : Room m pa pd (n' * s.bytes) (n * sd.bytes)) (hl : Held R N pa w pd ls) :
    ∃ ls' m', Held R N pa w pd ls' ∧
      line most ((List.range n).flatMap (unLane R (laneLoad g s) (laneStore sd) al s.bytes ar sd.bytes at_ fun _ => castMid g s sd)) ⟨ls, st, m⟩ =
        some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat (row n sd.bytes fun i =>
        (tyOf gd sd.bits).rep ((tyOf g s.bits).wrap (cell s.bytes (m.slice pa.toNat (n' * s.bytes)) (at_ i) : Nat))) := by
  obtain ⟨ls', h1, h2⟩ := un_line (most := most) (st := st) (m := m) (al := al) (ar := ar)
    (f := fun i => (tyOf gd sd.bits).rep ((tyOf g s.bits).wrap (cell s.bytes (m.slice pa.toNat (n' * s.bytes)) (at_ i) : Nat)))
    (mid := fun _ => castMid g s sd) (laneLoad_bytes g s) (laneStore_bytes sd) hf.t hi ha.a ha.d ha.apart
    (fun j hj ls m' hl => by
      obtain ⟨v, z, e1, e2, e3⟩ := castMid_line (most := most) (ls := ls) (st := st) (m := m') g s sd (cell s.bytes (m.slice pa.toNat (n' * s.bytes)) (at_ j))
      refine ⟨ls, v, z, hl, e1, e2, ?_⟩
      have e := wrap_num s.pos g (BitVec.ofNat s.bits (cell s.bytes (m.slice pa.toNat (n' * s.bytes)) (at_ j)))
      rw [cell_word] at e
      rw [e3, e, rep_eq, octet_pow, Nat.mod_eq_of_lt (BitVec.isLt _)]) hl
  exact ⟨ls', _, h1, h2, m.puts_wrote _ n (bytes_pos sd) _⟩

theorem cast_plain {gd : Bool} {sd : Shape} {o : LaneOp} (ho : o = .vecCast ∨ o = .vecCastWrap) {al ar : Nat} (hf : Fits R N n)
    (hr : Ir.Soft.shape T kr = ⟨laneTy gd sd, n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩)
    (ha : Room m pa pd (n * s.bytes) (n * sd.bytes)) (hl : Held R N pa w pd ls) :
    ∃ ls' m' bs, Held R N pa w pd ls' ∧
      line most ((List.range n).flatMap (unLane R (laneLoad g s) (laneStore sd) al s.bytes ar sd.bytes id fun _ => castMid g s sd)) ⟨ls, st, m⟩ =
        some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat bs ∧ Ir.Soft.lane T o [kr, k] [.bits (m.slice pa.toNat (n * s.bytes))] = .ok bs := by
  obtain ⟨ls', m', h1, h2, h3⟩ := cast_line (most := most) (st := st) (gd := gd) (at_ := id) (al := al) (ar := ar) hf (fun j hj => hj) ha hl
  refine ⟨ls', m', _, h1, h2, h3, ?_⟩
  rcases ho with rfl | rfl <;> (rw [lane_cell1 rfl hr hk, laneTy_bytes, laneTy_bytes]; rfl)

theorem widen_plain (hi : Bool) {gd : Bool} {sd : Shape} {al ar : Nat} (hf : Fits R N n)
    (hr : Ir.Soft.shape T kr = ⟨laneTy gd sd, n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n + n⟩)
    (ha : Room m pa pd ((n + n) * s.bytes) (n * sd.bytes)) (hl : Held R N pa w pd ls) :
    ∃ ls' m' bs, Held R N pa w pd ls' ∧
      line most ((List.range n).flatMap (unLane R (laneLoad g s) (laneStore sd) al s.bytes ar sd.bytes (fun j => if hi then n + j else j)
        fun _ => castMid g s sd)) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T (if hi then .vecWidenHi else .vecWidenLo) [kr, k] [.bits (m.slice pa.toNat ((n + n) * s.bytes))] = .ok bs := by
  obtain ⟨ls', m', h1, h2, h3⟩ := cast_line (most := most) (st := st) (gd := gd) (at_ := fun j => if hi then n + j else j) (al := al) (ar := ar) hf
    (fun j hj => by show (if hi then n + j else j) < n + n; split <;> omega) ha hl
  refine ⟨ls', m', _, h1, h2, h3, ?_⟩
  cases hi
  · simp only [Bool.false_eq_true, ite_false]
    rw [lane_widenLo hr hk, laneTy_bytes, laneTy_bytes]; rfl
  · simp only [ite_true]
    rw [lane_widenHi hr hk, laneTy_bytes, laneTy_bytes]; rfl

def cmpLane (R : Regs) (g : Bool) (s sm : Shape) (r : IntRel) (al ar j : Nat) : List Instr :=
  laneIn R.a (laneLoad g s) al s.bytes j ++ laneIn R.b (laneLoad g s) al s.bytes j ++
    ([.intRel (wordTy s) r, .localSet (R.t j)] ++ ([.localGet R.d, .i32Const 0, .localGet (R.t j), .intBin .i32 .sub] ++
      ((if sm = .b64 then [.cvt .extendS] else []) ++ [.store (laneStore sm) ⟨ar, j * sm.bytes⟩])))

theorem mask_line (sm : Shape) (p : Bool) : ∃ v z, line most (if sm = .b64 then [.cvt .extendS] else []) ⟨ls, .i32 (0 - if p then 1 else 0) :: st, m⟩ =
      some ⟨ls, v :: st, m⟩ ∧ (laneStore sm).number v = some z ∧ z = bitMask sm p := by
  by_cases hs : sm = .b64
  · subst hs
    exact ⟨.i64 ((0 - if p then 1 else 0 : BitVec 32).signExtend 64), _, rfl, rfl, by simp only [bitMask, ite_true]⟩
  · rw [ite_eq_right hs]
    exact ⟨_, _, rfl, laneStore_number sm hs _, by simp only [bitMask, ite_eq_right hs]⟩

theorem cmp_plain {o : LaneOp} {c : Ir.Total} {r : IntRel} {sm : Shape} (ho : cmpOf o = some c) (hr : relOf g c = some r)
    (hm : Ir.Soft.shape T kr = ⟨laneTy false sm, n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n)
    (ha : Room m pa pd (n * s.bytes) (n * sm.bytes)) (hb : Room m pb pd (n * s.bytes) (n * sm.bytes)) {al ar : Nat}
    (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      line most ((List.range n).flatMap (cmpLane R g s sm r al ar)) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T o [kr, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] = .ok bs := by
  obtain ⟨u, mk, W⟩ := wide_any s
  let f := fun i => bitMask sm (r.eval (lift g u s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) i))
    (lift g u s.bits (cell s.bytes (m.slice pb.toNat (n * s.bytes)) i)))
  obtain ⟨ls', h1, h2⟩ := lanes_line (most := most) (R := R) (N := N) (pa := pa) (w := .i32 pb) (pd := pd) (st := st) (m := m) (b := sm.bytes)
    (n := n) (f := f) (code := cmpLane R g s sm r al ar) (fun j hj ls hl => by
      have k1 := hl.set (hf.t j hj) (bool (r.eval (lift g u s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j))
        (lift g u s.bits (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j))))
      refine ⟨_, k1, ?_⟩
      have st' : R.t j < ls.length := by rw [hl.size]; exact (hf.t j hj).size
      unfold cmpLane
      rw [line_append, line_append, laneIn_line hl.a (laneLoad_bytes g s) hj ha.a (ha.apart.part (Nat.le_of_lt hj)), Option.bind_some,
        laneIn_line hl.b (laneLoad_bytes g s) hj hb.a (hb.apart.part (Nat.le_of_lt hj)), Option.bind_some, W.load, W.load, line_append,
        line_cons (line_plain (W.rel most r _ _ st _) (by intro x h; cases h) (by intro x h; cases h) (by intro x h; cases h)), line_set st',
        Option.bind_some, line_append, line_cons (line_get (c := ⟨_, st, _⟩) k1.d)]
      have hfj : f j = bitMask sm (r.eval (lift g u s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j))
        (lift g u s.bits (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j))) := rfl
      generalize r.eval (lift g u s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j))
        (lift g u s.bits (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j)) = p at *
      have hq : ∀ st m, line most [.i32Const 0, .localGet (R.t j), .intBin .i32 .sub] ⟨ls.set (R.t j) (bool p), st, m⟩ =
          some ⟨ls.set (R.t j) (bool p), .i32 (0 - if p then 1 else 0) :: st, m⟩ := by
        intro st m
        have h1 : line most [.i32Const 0] ⟨ls.set (R.t j) (bool p), st, m⟩ = some ⟨ls.set (R.t j) (bool p), .i32 0 :: st, m⟩ := rfl
        rw [line_cons h1, line_cons (line_get (c := ⟨_, _, m⟩) (v := bool p) (by rw [List.getElem?_set_self st']))]
        rfl
      rw [hq, Option.bind_some, line_append]
      obtain ⟨v, z, e1, e2, e3⟩ := mask_line (most := most) (ls := ls.set (R.t j) (bool p)) (st := .i32 pd :: st)
        (m := m.puts pd.toNat sm.bytes f j) sm p
      rw [e1, Option.bind_some]
      exact line_store e2 (by rw [laneStore_bytes]; exact Memory.store_puts ha.d hj (by rw [e3, hfj]))) n (Nat.le_refl n) ls hl
  exact ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos sm) f, lanes_cmp W.pos W.low ho hr hm hk _ _⟩

end

end Wasm.VecIr
