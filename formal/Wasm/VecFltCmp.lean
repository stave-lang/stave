import Wasm.VecFltInt

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp)

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {ls st : List Value} {m : Memory} {t : FltTy} {T : Ir.Types} {kr k : Ir.Key}

theorem rel_line (op : FltRel) {x y : Nat} (hx : x < 2 ^ t.shape.bits) (hy : y < 2 ^ t.shape.bits) :
    line most [.fltRel t op] ⟨ls, t.value y :: t.value x :: st, m⟩ = some ⟨ls, bool (op.eval t.fmt x y) :: st, m⟩ := by
  refine line_plain ?_ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  show (match t.number? (t.value x), t.number? (t.value y) with | some x, some y => Eff.ok (bool (op.eval t.fmt x y) :: st) m | _, _ => .stuck .badStack) = _
  rw [number_value t hx, number_value t hy]

def cmpFLane (R : Regs) (t : FltTy) (sm : Shape) (r : FltRel) (al ar j : Nat) : List Instr :=
  laneIn R.a (FltTy.ld t) al t.shape.bytes j ++ (laneIn R.b (FltTy.ld t) al t.shape.bytes j ++
    ([.fltRel t r] ++ (.localSet (R.t j) :: ([.localGet R.d, .i32Const 0, .localGet (R.t j), .intBin .i32 .sub] ++
      ((if sm = .b64 then [.cvt .extendS] else []) ++ [.store (laneStore sm) ⟨ar, j * sm.bytes⟩])))))

theorem rel_ir (t : FltTy) (sm : Shape) {o : LaneOp} {op : FltRel} (ho : fltRel o = some op) (hr : Ir.Soft.shape T kr = ⟨laneTy false sm, n⟩) (hk : Ir.Soft.shape T k = ⟨fltEl t, n⟩)
    (a b : List UInt8) : Ir.Soft.lane T o [kr, k, k] [.bits a, .bits b] =
      .ok (row n sm.bytes fun i => bitMask sm (op.eval t.fmt (cell t.shape.bytes a i) (cell t.shape.bytes b i))) := by
  have hq : ∀ p : Bool, flag (laneTy false sm) p % 256 ^ sm.bytes = bitMask sm p % 256 ^ sm.bytes := fun p => by
    rw [bitMask_low]; exact Nat.mod_eq_of_lt (by cases sm <;> cases p <;> decide)
  have hf : Ir.Soft.fmt t.width = t.fmt := by cases t <;> rfl
  cases o <;> simp only [fltRel] at ho <;> first | contradiction | skip
  all_goals
    cases ho
    rw [lane_cell2 rfl hr hk hk, laneTy_bytes, fltEl_bytes]
    refine congrArg _ (row_low fun i hi => ?_)
    rw [hq]
    congr 2
    simp only [Ir.Soft.total, fltEl, flag_ne, hf, FltRel.eval]
    try
      cases t.fmt.order (cell t.shape.bytes a i) (cell t.shape.bytes b i) with
      | none => rfl
      | some o => cases o <;> rfl

theorem cmpF_plain {o : LaneOp} {op : FltRel} {sm : Shape} (ho : fltRel o = some op) (hr : Ir.Soft.shape T kr = ⟨laneTy false sm, n⟩) (hk : Ir.Soft.shape T k = ⟨fltEl t, n⟩)
    (hf : Fits R N n) (ha : Room m pa pd (n * t.shape.bytes) (n * sm.bytes)) (hb : Room m pb pd (n * t.shape.bytes) (n * sm.bytes)) {al ar : Nat} (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      line most ((List.range n).flatMap (cmpFLane R t sm op al ar)) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T o [kr, k, k] [.bits (m.slice pa.toNat (n * t.shape.bytes)), .bits (m.slice pb.toNat (n * t.shape.bytes))] = .ok bs := by
  let A := cell t.shape.bytes (m.slice pa.toNat (n * t.shape.bytes))
  let B := cell t.shape.bytes (m.slice pb.toNat (n * t.shape.bytes))
  let f := fun i => bitMask sm (op.eval t.fmt (A i) (B i))
  obtain ⟨ls', h1, h2⟩ := lanes_line (most := most) (R := R) (N := N) (pa := pa) (w := .i32 pb) (pd := pd) (st := st) (m := m) (b := sm.bytes)
    (n := n) (f := f) (code := cmpFLane R t sm op al ar) (fun j hj ls hl => by
      let p := op.eval t.fmt (A j) (B j)
      have k1 := hl.set (hf.t j hj) (bool p)
      refine ⟨_, k1, ?_⟩
      have st' : R.t j < ls.length := by rw [hl.size]; exact (hf.t j hj).size
      unfold cmpFLane
      rw [line_append, laneIn_line hl.a (ld_bytes t) hj ha.a (ha.apart.part (Nat.le_of_lt hj)), Option.bind_some,
        line_append, laneIn_line hl.b (ld_bytes t) hj hb.a (hb.apart.part (Nat.le_of_lt hj)), Option.bind_some, ld_value, ld_value,
        line_append, rel_line op (cell_flt t _ _) (cell_flt t _ _), Option.bind_some, line_cons (line_set st'), line_append, line_cons (line_get (c := ⟨_, st, _⟩) k1.d)]
      have hfj : f j = bitMask sm p := rfl
      have hq : ∀ st m, line most [.i32Const 0, .localGet (R.t j), .intBin .i32 .sub] ⟨ls.set (R.t j) (bool p), st, m⟩ =
          some ⟨ls.set (R.t j) (bool p), .i32 (0 - if p then 1 else 0) :: st, m⟩ := by
        intro st m
        have h1 : line most [.i32Const 0] ⟨ls.set (R.t j) (bool p), st, m⟩ = some ⟨ls.set (R.t j) (bool p), .i32 0 :: st, m⟩ := rfl
        rw [line_cons h1, line_cons (line_get (c := ⟨_, _, m⟩) (v := bool p) (by rw [List.getElem?_set_self st']))]
        rfl
      show (line most [.i32Const 0, .localGet (R.t j), .intBin .i32 .sub] ⟨ls.set (R.t j) (bool p), .i32 pd :: st, _⟩).bind _ = _
      rw [hq, Option.bind_some, line_append]
      obtain ⟨v, z, e1, e2, e3⟩ := mask_line (most := most) (ls := ls.set (R.t j) (bool p)) (st := .i32 pd :: st)
        (m := m.puts pd.toNat sm.bytes f j) sm p
      rw [e1, Option.bind_some]
      exact line_store e2 (by rw [laneStore_bytes]; exact Memory.store_puts ha.d hj (by rw [e3, hfj]))) n (Nat.le_refl n) ls hl
  exact ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos sm) f, rel_ir t sm ho hr hk _ _⟩

def twoF (R : Regs) (t : FltTy) (al j : Nat) (is : List Instr) : List Instr :=
  (laneIn R.a (FltTy.ld t) al t.shape.bytes j ++ [.localSet (R.x j)]) ++ ((laneIn R.b (FltTy.ld t) al t.shape.bytes j ++ [.localSet (R.y j)]) ++ is)

theorem twoF_line (hf : Fits R N n) {j : Nat} (hj : j < n) {al : Nat} {is : List Instr} {m' : Memory} (hh : Held R N pa (.i32 pb) pd ls)
    (ha : Room m pa pd (n * t.shape.bytes) (n * t.shape.bytes)) (hb : Room m pb pd (n * t.shape.bytes) (n * t.shape.bytes)) (hr : Reads m m' pd.toNat (n * t.shape.bytes)) :
    let x := cell t.shape.bytes (m.slice pa.toNat (n * t.shape.bytes)) j
    let y := cell t.shape.bytes (m.slice pb.toNat (n * t.shape.bytes)) j
    let l := (ls.set (R.x j) (t.value x)).set (R.y j) (t.value y)
    Held R N pa (.i32 pb) pd l ∧ l[R.x j]? = some (t.value x) ∧ l[R.y j]? = some (t.value y) ∧ line most (twoF R t al j is) ⟨ls, st, m'⟩ = line most is ⟨l, st, m'⟩ := by
  dsimp only
  have k1 := hh.set (hf.x j hj) (t.value (cell t.shape.bytes (m.slice pa.toNat (n * t.shape.bytes)) j))
  have k2 := k1.set (hf.y j hj) (t.value (cell t.shape.bytes (m.slice pb.toNat (n * t.shape.bytes)) j))
  have sx : R.x j < ls.length := by rw [hh.size]; exact (hf.x j hj).size
  have sy : R.y j < (ls.set (R.x j) (t.value (cell t.shape.bytes (m.slice pa.toNat (n * t.shape.bytes)) j))).length := by rw [k1.size]; exact (hf.y j hj).size
  refine ⟨k2, by rw [List.getElem?_set_ne (Ne.symm (hf.xy j hj))]; exact List.getElem?_set_self sx, List.getElem?_set_self sy, ?_⟩
  unfold twoF
  rw [line_append, line_append, read_line (ld_bytes t) hh.a hj ha.a hr ha.apart, Option.bind_some, line_set sx, Option.bind_some, ld_value,
    line_append, line_append, read_line (ld_bytes t) k1.b hj hb.a hr hb.apart, Option.bind_some, ld_value, line_set sy, Option.bind_some]

def lessOf (less : Bool) : FltRel := if less then .lt else .gt

theorem minmaxF_plain (less : Bool) (hk : Ir.Soft.shape T k = ⟨fltEl t, n⟩) {al ar : Nat} (hf : Fits R N n)
    (ha : Room m pa pd (n * t.shape.bytes) (n * t.shape.bytes)) (hb : Room m pb pd (n * t.shape.bytes) (n * t.shape.bytes)) (hl : Held R N pa (.i32 pb) pd ls) :
    Meets most ((List.range n).flatMap fun j => twoF R t al j ([.localGet (R.x j), .localGet (R.y j)] ++ [.fltBin t (if less then .min else .max)]) ++ laneOut R (FltTy.sd t) ar t.shape.bytes j) ⟨ls, st, m⟩
      fun c => c.stack = st ∧ Held R N pa (.i32 pb) pd c.locals ∧ ∃ bs, m.Wrote c.mem pd.toNat bs ∧
        Nears t n (Ir.Soft.lane T (if less then .vecMin else .vecMax) [k, k, k] [.bits (m.slice pa.toNat (n * t.shape.bytes)), .bits (m.slice pb.toNat (n * t.shape.bytes))]) bs := by
  let A := cell t.shape.bytes (m.slice pa.toNat (n * t.shape.bytes))
  let B := cell t.shape.bytes (m.slice pb.toNat (n * t.shape.bytes))
  refine (floats_plain (g := fun i => FltBin.eval (if less then .min else .max) t.fmt (A i) (B i)) hf.t ha.d hl fun j hj ls m' hh hr => ?_).imp ?_
  · unfold twoF
    rw [← List.append_assoc, ← List.append_assoc]
    refine Meets.append _ _ _ ?_
    obtain ⟨k1, gx, gy, e⟩ := twoF_line (most := most) (st := st) (al := al) (is := [.localGet (R.x j), .localGet (R.y j)]) hf hj hh ha hb hr
    refine Meets.line (d := ⟨(ls.set (R.x j) (t.value (A j))).set (R.y j) (t.value (B j)), t.value (B j) :: t.value (A j) :: st, m'⟩) ?_ ?_
    · unfold twoF at e
      rw [← List.append_assoc] at e
      rw [e, line_cons (line_get (c := ⟨_, st, m'⟩) gx), line_get (c := ⟨_, _, m'⟩) gy]
    · exact fltBin_meets _ (cell_flt t _ _) (cell_flt t _ _) fun z hz hn => ⟨_, z, k1, rfl, hz, hn⟩
  · rintro c ⟨h1, h2, f, h3, h4⟩
    refine ⟨h1, h2, _, h3, fun i => FltBin.eval (if less then .min else .max) t.fmt (A i) (B i), f, ?_, rfl, h4⟩
    cases less
    all_goals
      rw [lane_cell2 rfl hk hk hk, fltEl_bytes]
      rfl

theorem minmaxX_plain (less : Bool) (hk : Ir.Soft.shape T k = ⟨fltEl t, n⟩) {al ar : Nat} (hf : Fits R N n)
    (ha : Room m pa pd (n * t.shape.bytes) (n * t.shape.bytes)) (hb : Room m pb pd (n * t.shape.bytes) (n * t.shape.bytes)) (hl : Held R N pa (.i32 pb) pd ls) :
    Meets most ((List.range n).flatMap fun j => twoF R t al j ([.localGet (R.x j), .localGet (R.y j), .localGet (R.x j), .localGet (R.y j)] ++ [.fltRel t (lessOf less), .select]) ++
        laneOut R (FltTy.sd t) ar t.shape.bytes j) ⟨ls, st, m⟩
      fun c => c.stack = st ∧ Held R N pa (.i32 pb) pd c.locals ∧ ∃ bs, m.Wrote c.mem pd.toNat bs ∧
        Nears t n (Ir.Soft.lane T (if less then .vecMinX86 else .vecMaxX86) [k, k, k] [.bits (m.slice pa.toNat (n * t.shape.bytes)), .bits (m.slice pb.toNat (n * t.shape.bytes))]) bs := by
  let A := cell t.shape.bytes (m.slice pa.toNat (n * t.shape.bytes))
  let B := cell t.shape.bytes (m.slice pb.toNat (n * t.shape.bytes))
  let F := fun i => if (lessOf less).eval t.fmt (A i) (B i) then A i else B i
  refine (floats_plain (g := F) hf.t ha.d hl fun j hj ls m' hh hr => ?_).imp ?_
  · obtain ⟨k1, gx, gy, e⟩ := twoF_line (most := most) (st := st) (al := al)
      (is := [.localGet (R.x j), .localGet (R.y j), .localGet (R.x j), .localGet (R.y j)] ++ [.fltRel t (lessOf less), .select]) hf hj hh ha hb hr
    have hF : F j < 2 ^ t.shape.bits := by
      show (if _ then A j else B j) < _
      split <;> exact cell_flt t _ _
    refine Meets.line (d := ⟨(ls.set (R.x j) (t.value (A j))).set (R.y j) (t.value (B j)), t.value (F j) :: st, m'⟩) ?_
      ⟨_, F j, k1, rfl, hF, .inl (Nat.mod_eq_of_lt hF).symm⟩
    rw [e, line_append, line_cons (line_get (c := ⟨_, st, m'⟩) gx), line_cons (line_get (c := ⟨_, _, m'⟩) gy), line_cons (line_get (c := ⟨_, _, m'⟩) gx), line_get (c := ⟨_, _, m'⟩) gy,
      Option.bind_some, line_cons (rel_line _ (cell_flt t _ _) (cell_flt t _ _))]
    have hs : F j = if (lessOf less).eval t.fmt (A j) (B j) then A j else B j := rfl
    rw [hs]
    show line most [.select] ⟨_, bool ((lessOf less).eval t.fmt (A j) (B j)) :: t.value (B j) :: t.value (A j) :: st, m'⟩ = _
    cases (lessOf less).eval t.fmt (A j) (B j) <;> rfl
  · rintro c ⟨h1, h2, f, h3, h4⟩
    refine ⟨h1, h2, _, h3, F, f, ?_, rfl, h4⟩
    have hf : Ir.Soft.fmt t.width = t.fmt := by cases t <;> rfl
    cases less
    all_goals
      simp only [Bool.false_eq_true, ite_true, ite_false]
      rw [lane_cell2 rfl hk hk hk, fltEl_bytes]
      refine congrArg _ (row_congr fun i _ => ?_)
      show (if _ then A i else B i) = if _ then A i else B i
      simp only [Ir.Soft.total, fltEl, flag_ne, hf, lessOf, FltRel.eval, Bool.false_eq_true, ite_true, ite_false]
      cases t.fmt.order (A i) (B i) with
      | none => rfl
      | some o => cases o <;> rfl

end

end Wasm.VecIr
