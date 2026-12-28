import Wasm.VecAddr

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {R : Regs} {most N n : Nat} {pa pb pc pd : BitVec 32} {w : Value} {si : Shape}
  {ls st : List Value} {m : Memory}

structure Slice (tb tl : Nat) (ptr len : BitVec 64) (ls : List Value) : Prop where
  base : ls[tb]? = some (.i64 ptr)
  len : ls[tl]? = some (.i64 len)

theorem Slice.set {tb tl : Nat} {ptr len : BitVec 64} (h : Slice tb tl ptr len ls) {i : Nat} (h1 : i ≠ tb) (h2 : i ≠ tl) (v : Value) : Slice tb tl ptr len (ls.set i v) :=
  ⟨by rw [List.getElem?_set_ne h1]; exact h.base, by rw [List.getElem?_set_ne h2]; exact h.len⟩

theorem index_line {j iv ai : Nat} {m1 : Memory} (hl : ls[R.b]? = some (.i32 pb)) (hj : j < n) (hiv : iv < ls.length) (hs : pb.toNat + n * si.bytes ≤ m.size)
    (hq : m1.size = m.size) (hp : m1.slice (pb.toNat + j * si.bytes) si.bytes = m.slice (pb.toNat + j * si.bytes) si.bytes) :
    ∃ v : BitVec 64, v.toNat = cell si.bytes (m.slice pb.toNat (n * si.bytes)) j ∧
      line most (laneIn R.b (laneLoad false si) ai si.bytes j ++ extCode false si ++ [.localTee iv]) ⟨ls, st, m1⟩ = some ⟨ls.set iv (.i64 v), .i64 v :: st, m1⟩ := by
  have hj1 : j * si.bytes + si.bytes ≤ n * si.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  have hload : m1.load (pb.toNat + j * si.bytes) si.bytes = some (cell si.bytes (m.slice pb.toNat (n * si.bytes)) j) := by
    unfold Memory.load cell
    rw [ite_eq_left (by omega), hp, ← Memory.slice_part m pb.toNat (n := n * si.bytes) hj1]
  refine ⟨BitVec.ofInt 64 (num false (BitVec.ofNat si.bits (cell si.bytes (m.slice pb.toNat (n * si.bytes)) j))), ?_, ?_⟩
  · show (BitVec.ofInt 64 ((BitVec.ofNat si.bits _).toNat : Int)).toNat = _
    have h64 : 2 ^ si.bits ≤ 2 ^ 64 := by cases si <;> decide
    rw [ofInt_nat, cell_word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by rw [← octet_pow]; exact cell_lt) h64)]
  · rw [line_append, line_append]
    unfold laneIn
    rw [line_cons (line_get (c := ⟨ls, st, m1⟩) hl), line_load (by rw [laneLoad_bytes]; exact hload), Option.bind_some, extCode, word_line, Option.bind_some, line_tee hiv]

def indexCode (R : Regs) (tl iv ai : Nat) (si : Shape) (trap : List Instr) (j : Nat) : List Part :=
  [.do_ ((laneIn R.b (laneLoad false si) ai si.bytes j ++ extCode false si ++ [.localTee iv]) ++ [.localGet tl, .intRel .i64 .geU]), .when_ trap]

theorem index_run {tb tl iv ai : Nat} {ptr len : BitVec 64} {trap : List Instr} (ht : trap.all Instr.open_ = true) {j : Nat} {m1 : Memory} (hl : ls[R.b]? = some (.i32 pb))
    (hsl : Slice tb tl ptr len ls) (h1 : iv ≠ tb) (h2 : iv ≠ tl) (hj : j < n) (hiv : iv < ls.length) (hs : pb.toNat + n * si.bytes ≤ m.size)
    (hq : m1.size = m.size) (hp : m1.slice (pb.toNat + j * si.bytes) si.bytes = m.slice (pb.toNat + j * si.bytes) si.bytes) (ps : List Part) :
    ∃ v : BitVec 64, v.toNat = cell si.bytes (m.slice pb.toNat (n * si.bytes)) j ∧
      if v.toNat < len.toNat then run most (indexCode R tl iv ai si trap j ++ ps) ⟨ls, st, m1⟩ = run most ps ⟨ls.set iv (.i64 v), st, m1⟩
      else Stops most (indexCode R tl iv ai si trap j ++ ps) ⟨ls, st, m1⟩ trap := by
  obtain ⟨v, hv, e⟩ := index_line (most := most) (st := st) (ai := ai) hl hj hiv hs hq hp
  refine ⟨v, hv, ?_⟩
  have hge : IntRel.geU.eval v len = decide (¬ v.toNat < len.toNat) := by
    rw [rel_num false (o := .ge) (r := .geU) rfl]
    exact decide_eq_decide.mpr (Int.ofNat_le.trans Nat.not_lt.symm)
  have first : line most ((laneIn R.b (laneLoad false si) ai si.bytes j ++ extCode false si ++ [.localTee iv]) ++ [.localGet tl, .intRel .i64 .geU]) ⟨ls, st, m1⟩ =
      some ⟨ls.set iv (.i64 v), bool (decide (¬ v.toNat < len.toNat)) :: st, m1⟩ := by
    rw [line_append, e, Option.bind_some, line_cons (line_get (c := ⟨_, .i64 v :: st, m1⟩) (hsl.set h1 h2 _).len), ← hge]; rfl
  by_cases h : v.toNat < len.toNat
  · rw [ite_eq_left h]
    rw [decide_eq_false (fun q => q h)] at first
    unfold indexCode
    show run most (.do_ _ :: .when_ trap :: ps) _ = _
    rw [run_do first]
    refine run_cons ?_
    show (if trap.all Instr.open_ then _ else none) = _
    rw [ite_eq_left ht]; rfl
  · rw [ite_eq_right h]
    obtain ⟨u, e', hu⟩ := bool_true (p := decide (¬ v.toNat < len.toNat)) (decide_eq_true h)
    rw [e'] at first
    exact Stops.at_ _ first rfl hu

def gatherLane (R : Regs) (tb tl iv el ai al ar b : Nat) (si : Shape) (lo : LoadOp) (so : StoreOp) (trap : List Instr) (j : Nat) : List Part :=
  indexCode R tl iv ai si trap j ++
    [.do_ (addrCode [.localGet tb, .cvt .wrap] [.localGet iv, .cvt .wrap] b el ++ (laneIn el lo al b 0 ++ laneOut R so ar b j))]

theorem gather_plain {lo : LoadOp} {so : StoreOp} {b : Nat} (hc : Copies lo so b) (hb0 : 0 < b) {tb tl iv el ai al ar : Nat} {ptr len : BitVec 64} {trap : List Instr}
    (ht : trap.all Instr.open_ = true) (hf : Fits R N n) (hiv : Free R N iv) (hel : Free R N el) (htb : ∀ j, j < n → R.t j ≠ tb ∧ R.t j ≠ tl) (h1 : iv ≠ tb ∧ iv ≠ tl)
    (h2 : el ≠ tb ∧ el ≠ tl) (hms : m.size < 2 ^ 32) (hi : pb.toNat + n * si.bytes ≤ m.size) (hia : Apart pb.toNat (n * si.bytes) pd.toNat (n * b))
    (hta : ptr.toNat + len.toNat * b ≤ m.size) (hd : pd.toNat + n * b ≤ m.size) (hap : Apart ptr.toNat (len.toNat * b) pd.toNat (n * b))
    (hl : Held R N pa (.i32 pb) pd ls) (hsl : Slice tb tl ptr len ls) :
    let I := cell si.bytes (m.slice pb.toNat (n * si.bytes))
    let code := (List.range n).flatMap (gatherLane R tb tl iv el ai al ar b si lo so trap)
    ((∀ j, j < n → I j < len.toNat) ∧ ∃ ls' m', Held R N pa (.i32 pb) pd ls' ∧ Slice tb tl ptr len ls' ∧ run most code ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat (row n b fun j => cell b (m.slice ptr.toNat (len.toNat * b)) (I j))) ∨
    ((∃ j, j < n ∧ len.toNat ≤ I j) ∧ Stops most code ⟨ls, st, m⟩ trap) := by
  dsimp only
  let I := cell si.bytes (m.slice pb.toNat (n * si.bytes))
  let A := cell b (m.slice ptr.toNat (len.toNat * b))
  let D := cell b (m.slice pd.toNat (n * b))
  let J := fun (j : Nat) (ls : List Value) (m' : Memory) =>
    (Held R N pa (.i32 pb) pd ls ∧ Slice tb tl ptr len ls) ∧ m.Wrote m' pd.toNat (row n b fun i => if i < j then A (I i) else D i)
  have idx : ∀ j, j < n → ∀ ls m1, J j ls m1 → ∀ ps, ∃ v : BitVec 64, v.toNat = I j ∧
      if v.toNat < len.toNat then run most (indexCode R tl iv ai si trap j ++ ps) ⟨ls, st, m1⟩ = run most ps ⟨ls.set iv (.i64 v), st, m1⟩
      else Stops most (indexCode R tl iv ai si trap j ++ ps) ⟨ls, st, m1⟩ trap := by
    intro j hj ls m1 ⟨⟨hl, hsl⟩, hw⟩ ps
    have hj1 : j * si.bytes + si.bytes ≤ n * si.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    refine index_run ht hl.b hsl h1.1 h1.2 hj (by rw [hl.size]; exact hiv.size) hi hw.2.1 (hw.apart ?_) ps
    rw [row_len]
    rcases hia with x | x
    · left; omega
    · right; omega
  have good : ∀ j, j < n → I j < len.toNat → ∀ ls m1, J j ls m1 → ∃ ls' m', J (j + 1) ls' m' ∧
      run most (gatherLane R tb tl iv el ai al ar b si lo so trap j) ⟨ls, st, m1⟩ = some ⟨ls', st, m'⟩ := by
    intro j hj hlt ls m1 hJ
    obtain ⟨v, hv, e⟩ := idx j hj ls m1 hJ [.do_ (addrCode [.localGet tb, .cvt .wrap] [.localGet iv, .cvt .wrap] b el ++ (laneIn el lo al b 0 ++ laneOut R so ar b j))]
    rw [ite_eq_left (by rw [hv]; exact hlt)] at e
    obtain ⟨⟨hl, hsl⟩, hw⟩ := hJ
    have hI : I j * b + b ≤ len.toNat * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
    have k1 := hl.set hiv (.i64 v)
    have s1 := hsl.set h1.1 h1.2 (.i64 v)
    let u := BitVec.ofNat 32 (ptr.toNat + I j * b)
    have hu : u.toNat = ptr.toNat + I j * b := by
      show (BitVec.ofNat 32 (ptr.toNat + I j * b)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have k2 := k1.set hel (.i32 u)
    have s2 := s1.set h2.1 h2.2 (.i32 u)
    have sel : el < (ls.set iv (.i64 v)).length := by rw [k1.size]; exact hel.size
    have siv : iv < ls.length := by rw [hl.size]; exact hiv.size
    have a1 := addr_line (most := most) (st := st) (m := m1) (base := [.localGet tb, .cvt .wrap]) (idx := [.localGet iv, .cvt .wrap]) (p := ptr.toNat) (i := I j) (b := b) sel
      (fun st m => wrapped s1.base) (fun st m => by rw [← hv]; exact wrapped (List.getElem?_set_self siv))
    obtain ⟨l2, m2, k3, e2, w2⟩ := move_line (most := most) (st := st) (al := al) (ar := ar) (r := el) (p := u) (o := 0) (sa := ptr.toNat) hc hb0 k2 (hf.t j hj) hta hd hap hw hlt hj
      (List.getElem?_set_self sel) (by rw [hu]; omega)
    have hl2 : l2 = ((ls.set iv (.i64 v)).set el (.i32 u)).set (R.t j) (lo.value (cell b (m.slice ptr.toNat (len.toNat * b)) (I j))) := by
      have hj2 : j * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
      have := e2
      unfold laneIn laneOut at this
      have hload : m1.load (u.toNat + 0 * b) b = some (cell b (m.slice ptr.toNat (len.toNat * b)) (I j)) := by
        unfold Memory.load cell
        rw [hu, Nat.zero_mul, Nat.add_zero, ite_eq_left (by have := hw.2.1; omega), Memory.slice_part _ _ hI, hw.apart]
        rw [row_len]
        rcases hap with x | x
        · left; omega
        · right; omega
      rw [List.cons_append, List.cons_append, List.nil_append, line_cons (line_get (c := ⟨_, st, m1⟩) (List.getElem?_set_self sel)),
        line_cons (line_load (by rw [hc.load]; exact hload)), line_cons (line_set (by rw [k2.size]; exact (hf.t j hj).size)),
        line_cons (line_get (c := ⟨_, st, _⟩) (k2.set (hf.t j hj) _).d),
        line_cons (line_get (c := ⟨_, .i32 pd :: st, _⟩) (v := lo.value (cell b (m.slice ptr.toNat (len.toNat * b)) (I j)))
          (by rw [List.getElem?_set_self (by rw [k2.size]; exact (hf.t j hj).size)]))] at this
      obtain ⟨z', q1, q2⟩ := hc.same _ (cell_lt (b := b) (i := I j) (bs := m.slice ptr.toNat (len.toNat * b)))
      have hst : m1.store (pd.toNat + j * b) so.bytes z' = some (m1.put (pd.toNat + j * b) (Ir.bytes b z')) := by
        rw [hc.store]; unfold Memory.store
        rw [ite_eq_left (by have := hw.2.1; omega)]
      rw [line_store q1 hst] at this
      cases this; rfl
    refine ⟨l2, m2, ⟨⟨k3, ?_⟩, ?_⟩, ?_⟩
    · rw [hl2]; exact s2.set (htb j hj).1 (htb j hj).2 _
    · have : (fun i => if i < j + 1 then A (I i) else D i) = fun x => if x = j then A (I j) else if x < j then A (I x) else D x := by
        funext i
        by_cases h : i = j
        · subst h; simp
        · rw [ite_eq_right h]
          by_cases h' : i < j
          · rw [ite_eq_left h', ite_eq_left (by omega)]
          · rw [ite_eq_right h', ite_eq_right (by omega)]
      rw [this]; exact w2
    · unfold gatherLane
      rw [e, run_one, line_append, a1, Option.bind_some, e2]
  have start : J 0 ls m := ⟨⟨hl, hsl⟩, by
    have e : (row n b fun i => if i < 0 then A (I i) else D i) = m.slice pd.toNat (n * b) := by
      have : (fun i => if i < 0 then A (I i) else D i) = D := by funext i; rw [ite_eq_right (Nat.not_lt_zero i)]
      rw [this]; exact row_cells hb0 (Memory.slice_len _ _ _)
    rw [e]
    exact ⟨by rw [Memory.slice_len], rfl, fun _ _ => rfl⟩⟩
  rcases first_error (fun j => if I j < len.toNat then Except.ok (ε := Unit) () else .error ()) n with hok | ⟨c, _, hc', he, hok⟩
  · have hall : ∀ j, j < n → I j < len.toNat := fun j hj => by
      obtain ⟨y, hy⟩ := hok j hj
      by_cases h : I j < len.toNat
      · exact h
      · rw [ite_eq_right h] at hy; cases hy
    obtain ⟨ls', m', ⟨⟨r1, r2⟩, r3⟩, r4⟩ := loop_run (most := most) (st := st) (I := J) (fun j hj => good j hj (hall j hj)) n (Nat.le_refl n) ls m start
    refine .inl ⟨hall, ls', m', r1, r2, r4, ?_⟩
    have e : (row n b fun i => if i < n then A (I i) else D i) = row n b fun i => A (I i) := row_congr fun i hi => by rw [ite_eq_left hi]
    rw [e] at r3; exact r3
  · have hbad : ¬ I c < len.toNat := by
      intro h; rw [ite_eq_left h] at he; cases he
    refine .inr ⟨⟨c, hc', Nat.not_lt.mp hbad⟩, ?_⟩
    refine loop_stops (I := J) hc' (fun j hj => good j (by omega) ?_) (fun ls m1 hJ => ?_) start
    · obtain ⟨y, hy⟩ := hok j hj
      by_cases h : I j < len.toNat
      · exact h
      · rw [ite_eq_right h] at hy; cases hy
    · obtain ⟨v, hv, e⟩ := idx c hc' ls m1 hJ [.do_ (addrCode [.localGet tb, .cvt .wrap] [.localGet iv, .cvt .wrap] b el ++ (laneIn el lo al b 0 ++ laneOut R so ar b c))]
      rw [ite_eq_right (by rw [hv]; exact hbad)] at e
      exact e

end

end Wasm.VecIr
