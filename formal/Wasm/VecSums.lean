import Wasm.VecRest

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

inductive LaneEx
  | lane (second : Bool) (i : Nat)
  | add (x y : LaneEx)
  | mul (x y : LaneEx)

def LaneEx.within (n : Nat) : LaneEx → Prop
  | .lane _ i => i < n
  | .add x y | .mul x y => x.within n ∧ y.within n

def LaneEx.code (R : Regs) (g : Bool) (s sd : Shape) (al : Nat) : LaneEx → List Instr
  | .lane second i => laneIn (if second then R.b else R.a) (laneLoad g s) al s.bytes i ++ castMid g s sd
  | .add x y => x.code R g s sd al ++ y.code R g s sd al ++ [.intBin (wordTy sd) .add]
  | .mul x y => x.code R g s sd al ++ y.code R g s sd al ++ [.intBin (wordTy sd) .mul]

def LaneEx.val (g : Bool) (s : Shape) (a b : List UInt8) : LaneEx → Int
  | .lane second i => num g (BitVec.ofNat s.bits (cell s.bytes (if second then b else a) i))
  | .add x y => x.val g s a b + y.val g s a b
  | .mul x y => x.val g s a b * y.val g s a b

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr kb : Ir.Key} {g : Bool} {s sd : Shape}
  {ls st : List Value} {m : Memory}

theorem num_word (hs : s.bits ≤ sd.bits) (g : Bool) : ∃ u mk, Wide sd u mk ∧ (∀ x : Nat, ∀ (ls st : List Value) (m : Memory),
    line most (castMid g s sd) ⟨ls, (laneLoad g s).value x :: st, m⟩ = some ⟨ls, mk (BitVec.ofInt u (num g (BitVec.ofNat s.bits x))) :: st, m⟩) := by
  by_cases hd : sd = .b64
  · subst hd
    refine ⟨64, .i64, wide64, fun x ls st m => ?_⟩
    unfold castMid
    by_cases h : s = .b64
    · subst h
      rw [laneLoad_word]
      have h : lift g 64 64 x = BitVec.ofInt 64 (num g (BitVec.ofNat Shape.b64.bits x)) := lift_num (s := .b64) (by decide) g x
      rw [h]; rfl
    · have h32 : s.bits ≤ 32 := by cases s <;> first | exact absurd rfl h | decide
      rw [laneLoad_value g s h, ite_eq_right h, ite_eq_left rfl]
      have e : Vec.ext g 64 (lift g 32 s.bits x) = BitVec.ofInt 64 (num g (BitVec.ofNat s.bits x)) := by
        rw [ext_ofInt g 64 _ (.inr (by decide)), lift, num_lift (by decide) h32]
      rw [← e]
      cases g <;> rfl
  · have hs' : s ≠ .b64 := by
      rintro rfl
      cases sd <;> first | exact hd rfl | exact absurd hs (by decide)
    have h32 : s.bits ≤ 32 := by cases s <;> first | exact absurd rfl hs' | decide
    refine ⟨32, .i32, wide32 hd, fun x ls st m => ?_⟩
    unfold castMid
    rw [laneLoad_value g s hs', ite_eq_right hs', ite_eq_right hd, lift_num h32]; rfl

theorem LaneEx.runs {n' : Nat} (hs : s.bits ≤ sd.bits) {q b' i : Nat} {f : Nat → Nat} {al : Nat}
    (h1 : pa.toNat + n' * s.bytes ≤ m.size) (h2 : pb.toNat + n' * s.bytes ≤ m.size)
    (d1 : pa.toNat + n' * s.bytes ≤ q ∨ q + i * b' ≤ pa.toNat) (d2 : pb.toNat + n' * s.bytes ≤ q ∨ q + i * b' ≤ pb.toNat)
    (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ u mk, Wide sd u mk ∧ ∀ (e : LaneEx) (st : List Value), e.within n' → line most (e.code R g s sd al) ⟨ls, st, m.puts q b' f i⟩ =
      some ⟨ls, mk (BitVec.ofInt u (e.val g s (m.slice pa.toNat (n' * s.bytes)) (m.slice pb.toNat (n' * s.bytes)))) :: st, m.puts q b' f i⟩ := by
  obtain ⟨u, mk, W, hc⟩ := num_word (most := most) hs g
  refine ⟨u, mk, W, fun e => ?_⟩
  induction e with
  | lane second j =>
    intro st hj
    unfold LaneEx.code LaneEx.val
    cases second
    · simp only [Bool.false_eq_true, ite_false]
      rw [line_append, laneIn_line hl.a (laneLoad_bytes g s) hj h1 d1, Option.bind_some, hc]
    · simp only [ite_true]
      rw [line_append, laneIn_line hl.b (laneLoad_bytes g s) hj h2 d2, Option.bind_some, hc]
  | add x y ix iy =>
    intro st hj
    unfold LaneEx.code LaneEx.val
    rw [line_append, line_append, ix st hj.1, Option.bind_some, iy _ hj.2, Option.bind_some, BitVec.ofInt_add]
    exact line_do rfl (W.bin most _ _ _ _ st _ rfl)
  | mul x y ix iy =>
    intro st hj
    unfold LaneEx.code LaneEx.val
    rw [line_append, line_append, ix st hj.1, Option.bind_some, iy _ hj.2, Option.bind_some, BitVec.ofInt_mul]
    exact line_do rfl (W.bin most _ _ _ _ st _ rfl)

theorem ex_plain {n' : Nat} (hs : s.bits ≤ sd.bits) (e : Nat → LaneEx) (he : ∀ j, j < n → (e j).within n') (hf : Fits R N n) {al ar : Nat}
    (ha : Room m pa pd (n' * s.bytes) (n * sd.bytes)) (hb : Room m pb pd (n' * s.bytes) (n * sd.bytes)) (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m', Held R N pa (.i32 pb) pd ls' ∧
      line most ((List.range n).flatMap fun j => (e j).code R g s sd al ++ laneOut R (laneStore sd) ar sd.bytes j) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat (row n sd.bytes fun j =>
        (BitVec.ofInt sd.bits ((e j).val g s (m.slice pa.toNat (n' * s.bytes)) (m.slice pb.toNat (n' * s.bytes)))).toNat) := by
  obtain ⟨ls', h1, h2⟩ := calc_line (R := R) (N := N) (pa := pa) (w := .i32 pb) (pd := pd) (most := most) (st := st) (m := m) (ar := ar) (n := n)
    (calc_ := fun j => (e j).code R g s sd al)
    (f := fun j => (BitVec.ofInt sd.bits ((e j).val g s (m.slice pa.toNat (n' * s.bytes)) (m.slice pb.toNat (n' * s.bytes)))).toNat)
    (laneStore_bytes sd) hf.t ha.d
    (fun j hj ls hl => by
      obtain ⟨u, mk, W, h⟩ := LaneEx.runs (most := most) (g := g) (al := al) (m := m) hs ha.a hb.a
        (ha.apart.part (Nat.le_of_lt hj)) (hb.apart.part (Nat.le_of_lt hj)) hl
      refine ⟨ls, _, _, hl, h (e j) st (he j hj), W.store _, ?_⟩
      rw [octet_pow, low_same _ _ (low_ofInt W.low _), Nat.mod_eq_of_lt (BitVec.isLt _)]) hl
  exact ⟨ls', _, h1, h2, m.puts_wrote _ n (bytes_pos sd) _⟩

theorem val_wide (g : Bool) (s : Shape) (l : List UInt8) (i : Nat) :
    wide (laneTy g s) (cell s.bytes l i) = num g (BitVec.ofNat s.bits (cell s.bytes l i)) := by
  have e := wrap_num s.pos g (BitVec.ofNat s.bits (cell s.bytes l i))
  rw [cell_word] at e
  exact e

theorem put_rep (g : Bool) (s : Shape) (z : Int) : put (laneTy g s) z = (BitVec.ofInt s.bits z).toNat := rep_eq g z

def pairEx (o : LaneOp) (n j : Nat) : Option LaneEx :=
  match o with
  | .vecMulWideLo => some (.mul (.lane false j) (.lane true j))
  | .vecMulWideHi => some (.mul (.lane false (n + j)) (.lane true (n + j)))
  | .vecAddPairs => some (.add (.lane false (2 * j)) (.lane false (2 * j + 1)))
  | .vecDotPairsWrap => some (.add (.mul (.lane false (2 * j)) (.lane true (2 * j))) (.mul (.lane false (2 * j + 1)) (.lane true (2 * j + 1))))
  | _ => none

theorem pairs_plain {gd : Bool} {o : LaneOp} {e : Nat → LaneEx} (ho : ∀ j, pairEx o n j = some (e j)) (hs : s.bits ≤ sd.bits)
    (hr : Ir.Soft.shape T kr = ⟨laneTy gd sd, n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n + n⟩) (hf : Fits R N n) {al ar : Nat}
    (ha : Room m pa pd ((n + n) * s.bytes) (n * sd.bytes)) (hb : Room m pb pd ((n + n) * s.bytes) (n * sd.bytes))
    (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      line most ((List.range n).flatMap fun j => (e j).code R g s sd al ++ laneOut R (laneStore sd) ar sd.bytes j) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T o (if o = .vecAddPairs then [kr, k] else [kr, k, k])
        (if o = .vecAddPairs then [.bits (m.slice pa.toNat ((n + n) * s.bytes))]
          else [.bits (m.slice pa.toNat ((n + n) * s.bytes)), .bits (m.slice pb.toNat ((n + n) * s.bytes))]) = .ok bs := by
  have he : ∀ j, j < n → (e j).within (n + n) := by
    intro j hj
    have := ho j
    cases o <;> simp only [pairEx] at this <;> first | contradiction | skip
    all_goals
      rw [← Option.some.inj this]
      simp only [LaneEx.within]
      omega
  obtain ⟨ls', m', h1, h2, h3⟩ := ex_plain (most := most) (st := st) (g := g) hs e he hf (al := al) (ar := ar) ha hb hl
  refine ⟨ls', m', _, h1, h2, h3, ?_⟩
  have h := ho
  cases o <;> simp only [pairEx] at h <;> first | (have h0 := h 0; contradiction) | skip
  · rw [ite_eq_left rfl, ite_eq_left rfl, lane_addPairs hr hk, laneTy_bytes, laneTy_bytes]
    refine congrArg _ (row_congr fun i hi => ?_)
    rw [← Option.some.inj (h i), put_rep, val_wide, val_wide]; rfl
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), lane_mulWideLo hr hk, laneTy_bytes, laneTy_bytes]
    refine congrArg _ (row_congr fun i hi => ?_)
    rw [← Option.some.inj (h i), put_rep, val_wide, val_wide]; rfl
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), lane_mulWideHi hr hk, laneTy_bytes, laneTy_bytes]
    refine congrArg _ (row_congr fun i hi => ?_)
    rw [← Option.some.inj (h i), put_rep, val_wide, val_wide]; rfl
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), lane_dot hr hk, laneTy_bytes, laneTy_bytes]
    refine congrArg _ (row_congr fun i hi => ?_)
    rw [← Option.some.inj (h i), put_rep, val_wide, val_wide, val_wide, val_wide]; rfl

def highMid (R : Regs) (g : Bool) (s : Shape) (j : Nat) : List Instr :=
  [.localGet (R.x j), .cvt (if g then .extendS else .extendU), .localGet (R.y j), .cvt (if g then .extendS else .extendU), .intBin .i64 .mul,
    .i64Const (BitVec.ofNat 64 s.bits), .intBin .i64 (if g then .shrS else .shrU), .cvt .wrap]

theorem num_high (hs : s ≠ .b64) (g : Bool) (x y : BitVec s.bits) : num g (BitVec.ofInt 64 (num g x * num g y)) = num g x * num g y := by
  have h := num_range s.wide.pos g (BitVec.ofInt s.wide.bits (num g x * num g y))
  rw [num_mul s hs g x y] at h
  refine num_ofInt (by decide) g (Int.le_trans ?_ h.1) (Int.le_trans h.2 ?_)
  · cases s <;> first | exact absurd rfl hs | (cases g <;> decide)
  · cases s <;> first | exact absurd rfl hs | (cases g <;> decide)

theorem high_plain (hs : s ≠ .b64) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n)
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hb : Room m pb pd (n * s.bytes) (n * s.bytes)) {al ar : Nat}
    (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      line most ((List.range n).flatMap (binLane R (laneLoad g s) (laneStore s) al s.bytes ar s.bytes (highMid R g s))) ⟨ls, st, m⟩ =
        some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .vecMulHi [k, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] = .ok bs := by
  have h32 : s.bits ≤ 32 := by cases s <;> first | exact absurd rfl hs | decide
  let F := fun i => (BitVec.ofInt s.bits (num g (BitVec.ofNat s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) i)) *
      num g (BitVec.ofNat s.bits (cell s.bytes (m.slice pb.toNat (n * s.bytes)) i)) / 2 ^ s.bits)).toNat
  obtain ⟨ls', h1, h2⟩ := bin_line (most := most) (st := st) (m := m) (al := al) (ar := ar) (f := F) (mid := highMid R g s)
    (laneLoad_bytes g s) (laneStore_bytes s) hf.t hf.x hf.y hf.xy ha.a hb.a ha.d ha.apart hb.apart
    (fun j hj ls m' hl hx hy => by
      rw [laneLoad_value g s hs] at hx hy
      have hF : F j = (BitVec.ofInt s.bits (num g (BitVec.ofNat s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j)) *
        num g (BitVec.ofNat s.bits (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j)) / 2 ^ s.bits)).toNat := rfl
      rw [hF]
      clear hF
      unfold lift at hx hy
      generalize BitVec.ofNat s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j) = x at *
      generalize BitVec.ofNat s.bits (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j) = y at *
      have hext : ∀ (x : BitVec s.bits) (st : List Value), line most [.cvt (if g then .extendS else .extendU)] ⟨ls, .i32 (Vec.ext g 32 x) :: st, m'⟩ =
          some ⟨ls, .i64 (BitVec.ofInt 64 (num g x)) :: st, m'⟩ := by
        intro x st
        have e : Vec.ext g 64 (Vec.ext g 32 x) = BitVec.ofInt 64 (num g x) := by rw [ext_ofInt g 64 _ (.inr (by decide)), num_lift (by decide) h32]
        rw [← e]; cases g <;> rfl
      refine ⟨ls, .i32 ((BitVec.ofInt 64 (num g x * num g y / 2 ^ s.bits)).setWidth 32), _, hl, ?_, laneStore_number s hs _, ?_⟩
      · unfold highMid
        rw [line_cons (line_get (c := ⟨ls, st, m'⟩) hx), line_cons (hext x st), line_cons (line_get (c := ⟨ls, _, m'⟩) hy), line_cons (hext y _),
          line_cons (c' := ⟨ls, .i64 (BitVec.ofInt 64 (num g x * num g y)) :: st, m'⟩) (by rw [BitVec.ofInt_mul]; rfl),
          line_cons (c' := ⟨ls, .i64 (BitVec.ofNat 64 s.bits) :: .i64 (BitVec.ofInt 64 (num g x * num g y)) :: st, m'⟩) rfl]
        have hv : (if g then IntBin.shrS else .shrU).eval (BitVec.ofInt 64 (num g x * num g y)) (BitVec.ofNat 64 s.bits) =
            .ok (BitVec.ofInt 64 (num g x * num g y / 2 ^ s.bits)) := by
          have e : (BitVec.ofNat 64 s.bits).toNat % 64 = s.bits := by cases s <;> first | exact absurd rfl hs | rfl
          have h := shr_ofInt g (BitVec.ofInt 64 (num g x * num g y)) s.bits
          rw [num_high hs] at h
          rw [h]
          cases g <;> simp only [Bool.false_eq_true, ite_false, ite_true, IntBin.eval, e]
        rw [line_cons (line_do rfl (st' := .i64 (BitVec.ofInt 64 (num g x * num g y / 2 ^ s.bits)) :: st) (m' := m') (by simp only [plain, hv]))]
        rfl
      · rw [octet_pow, Nat.mod_eq_of_lt (a := BitVec.toNat _) (b := 2 ^ s.bits) (BitVec.isLt _)]
        exact low_same _ _ (by rw [low_ofInt (by decide), low_ofInt h32])) hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos s) F, ?_⟩
  rw [lane_cell2 rfl hk hk hk, laneTy_bytes]
  refine congrArg _ (row_congr fun i hi => ?_)
  show (tyOf g s.bits).rep ((tyOf g s.bits).wrap _ * (tyOf g s.bits).wrap _ / 2 ^ s.bits) = _
  rw [← cell_word s (m.slice pa.toNat _) i, ← cell_word s (m.slice pb.toNat _) i, wrap_num s.pos, wrap_num s.pos, rep_eq]

end

end Wasm.VecIr
