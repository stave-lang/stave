import Wasm.VecEachShift

set_option autoImplicit false

namespace Wasm

namespace Memory

theorem Wrote.apart {m m' : Memory} {q p k : Nat} {bs : List UInt8} (h : Wrote m m' q bs) (hd : p + k ≤ q ∨ q + bs.length ≤ p) : m'.slice p k = m.slice p k := by
  refine slice_ext (slice_len m p k) fun i hi => ?_
  rw [slice_get m p k hi, h.2.2 (p + i) (by omega)]

theorem Wrote.set {m m' : Memory} {q n b : Nat} (hb : 0 < b) {f : Nat → Nat} (h : Wrote m m' q (VecIr.row n b f)) {j : Nat} (hj : j < n) (v : Nat) :
    Wrote m (m'.put (q + j * b) (Ir.bytes b v)) q (VecIr.row n b fun i => if i = j then v else f i) := by
  have hl : ∀ f, (VecIr.row n b f).length = n * b := VecIr.row_len n b
  have hj1 : j * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  have hbl : (Ir.bytes b v).length = b := VecIr.bytes_len b v
  obtain ⟨h1, h2, h3⟩ := h
  rw [hl] at h1 h3
  refine ⟨?_, by rw [put_size, h2], fun x hx => ?_⟩
  · rw [hl]
    refine VecIr.list_rows hb (slice_len _ _ _) fun i hi => ?_
    have hi1 : i * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    rw [slice_part _ _ hi1]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have := (put_wrote m' (q + i * b) (Ir.bytes b v)).1
      rwa [hbl] at this
    · rw [ite_eq_right hij, slice_put_out, ← slice_part _ _ hi1, h1, VecIr.row_part f hi]
      rw [hbl]
      rcases Nat.lt_or_gt_of_ne hij with k | k
      · left
        have : (i + 1) * b ≤ j * b := Nat.mul_le_mul_right _ k
        rw [Nat.succ_mul] at this; omega
      · right
        have : (j + 1) * b ≤ i * b := Nat.mul_le_mul_right _ k
        rw [Nat.succ_mul] at this; omega
  · rw [hl] at hx
    rw [get_put]
    split
    · rw [List.getElem?_eq_none (by rw [hbl]; omega)]; exact h3 x hx
    · exact h3 x hx

theorem Wrote.after {m m1 m2 : Memory} {q : Nat} {bs cs : List UInt8} (h : Wrote m m1 q bs) (k : Wrote m1 m2 q cs) (hl : bs.length = cs.length) : Wrote m m2 q cs :=
  ⟨k.1, k.2.1.trans h.2.1, fun x hx => (k.2.2 x hx).trans (h.2.2 x (by rw [hl]; exact hx))⟩

end Memory

namespace VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {R : Regs} {most N n : Nat} {pa pb pc pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr ka kb : Ir.Key} {g : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

theorem loop_run {I : Nat → List Value → Memory → Prop} {code : Nat → List Part}
    (h : ∀ j, j < n → ∀ ls m, I j ls m → ∃ ls' m', I (j + 1) ls' m' ∧ run most (code j) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩) :
    ∀ k, k ≤ n → ∀ ls m, I 0 ls m → ∃ ls' m', I k ls' m' ∧ run most ((List.range k).flatMap code) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩
  | 0, _, ls, m, hi => ⟨ls, m, hi, rfl⟩
  | k + 1, hk, ls, m, hi => by
    obtain ⟨l1, m1, h1, e1⟩ := loop_run h k (by omega) ls m hi
    obtain ⟨l2, m2, h2, e2⟩ := h k hk l1 m1 h1
    refine ⟨l2, m2, h2, ?_⟩
    rw [List.range_succ, List.flatMap_append, run_append, e1, Option.bind_some]
    simpa using e2

theorem loop_stops {I : Nat → List Value → Memory → Prop} {code : Nat → List Part} {k : Nat} {is : List Instr} (hk : k < n)
    (h : ∀ j, j < k → ∀ ls m, I j ls m → ∃ ls' m', I (j + 1) ls' m' ∧ run most (code j) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩)
    (hs : ∀ ls m, I k ls m → Stops most (code k) ⟨ls, st, m⟩ is) {ls : List Value} {m : Memory} (hi : I 0 ls m) :
    Stops most ((List.range n).flatMap code) ⟨ls, st, m⟩ is := by
  obtain ⟨l1, m1, h1, e1⟩ := loop_run h k (Nat.le_refl k) ls m hi
  have hr : List.range n = List.range k ++ k :: (List.range (n - k - 1)).map (k + 1 + ·) := by
    have e : n = k + (1 + (n - k - 1)) := by omega
    conv => lhs; rw [e, List.range_add, List.range_add]
    rw [List.map_append, List.map_map]
    simp [Function.comp_def, Nat.add_assoc]
  rw [hr, List.flatMap_append, List.flatMap_cons]
  exact Stops.after e1 ((hs l1 m1 h1).more _)

structure Copies (lo : LoadOp) (so : StoreOp) (b : Nat) : Prop where
  load : lo.bytes = b
  store : so.bytes = b
  same : ∀ z, z < 256 ^ b → ∃ z', so.number (lo.value z) = some z' ∧ z' % 256 ^ b = z % 256 ^ b

theorem copies_int (s : Shape) : Copies (laneLoad false s) (laneStore s) s.bytes := by
  refine ⟨laneLoad_bytes false s, laneStore_bytes s, fun z hz => ?_⟩
  obtain ⟨u, mk, W⟩ := wide_any s
  refine ⟨_, by rw [W.load]; exact W.store _, ?_⟩
  rw [ext_test W.low _ 0 (by rw [← octet_pow]; exact hz)]

theorem copies_f32 : Copies .f32 .f32 4 := by
  refine ⟨rfl, rfl, fun z hz => ⟨z, ?_, rfl⟩⟩
  have hz' : z < 2 ^ 32 := hz
  show some (BitVec.ofNat 32 z).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz']

theorem copies_f64 : Copies .f64 .f64 8 := by
  refine ⟨rfl, rfl, fun z hz => ⟨z, ?_, rfl⟩⟩
  have hz' : z < 2 ^ 64 := hz
  show some (BitVec.ofNat 64 z).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz']

theorem move_line {lo : LoadOp} {so : StoreOp} {b n' i j sa : Nat} (hc : Copies lo so b) (hb : 0 < b) {m1 : Memory} {f : Nat → Nat} (hl : Held R N pa w pd ls)
    (ht : Free R N (R.t j)) (ha : sa + n' * b ≤ m.size) (hd : pd.toNat + n * b ≤ m.size) (hap : Apart sa (n' * b) pd.toNat (n * b))
    (hm : m.Wrote m1 pd.toNat (row n b f)) (hi : i < n') (hj : j < n) {r al ar o : Nat} {p : BitVec 32} (hr : ls[r]? = some (.i32 p))
    (hp : p.toNat + o * b = sa + i * b) :
    ∃ ls' m2, Held R N pa w pd ls' ∧ line most (laneIn r lo al b o ++ laneOut R so ar b j) ⟨ls, st, m1⟩ = some ⟨ls', st, m2⟩ ∧
      m.Wrote m2 pd.toNat (row n b fun x => if x = j then cell b (m.slice sa (n' * b)) i else f x) := by
  have hi1 : i * b + b ≤ n' * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  have hj1 : j * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  have hs := hm.2.1
  have hload : m1.load (p.toNat + o * b) b = some (cell b (m.slice sa (n' * b)) i) := by
    rw [hp]
    unfold Memory.load cell
    rw [ite_eq_left (by omega), Memory.slice_part _ _ hi1, hm.apart]
    rw [row_len]
    rcases hap with q | q
    · left; omega
    · right; omega
  obtain ⟨z', e1, e2⟩ := hc.same _ (cell_lt (b := b) (i := i) (bs := m.slice sa (n' * b)))
  have h' := hl.set ht (lo.value (cell b (m.slice sa (n' * b)) i))
  refine ⟨_, _, h', ?_, hm.set hb hj _⟩
  unfold laneIn laneOut
  rw [List.cons_append, List.cons_append, List.nil_append, line_cons (line_get (c := ⟨ls, st, m1⟩) hr),
    line_cons (line_load (by rw [hc.load]; exact hload)), line_cons (line_set (by rw [hl.size]; exact ht.size)), line_cons (line_get (c := ⟨_, st, _⟩) h'.d),
    line_cons (line_get (c := ⟨_, .i32 pd :: st, _⟩) (v := lo.value (cell b (m.slice sa (n' * b)) i))
      (by rw [List.getElem?_set_self (by rw [hl.size]; exact ht.size)]))]
  have hst : m1.store (pd.toNat + j * b) b z' = some (m1.put (pd.toNat + j * b) (Ir.bytes b (cell b (m.slice sa (n' * b)) i))) := by
    unfold Memory.store
    rw [ite_eq_left (by omega), Memory.put_congr e2]
  refine line_store e1 ?_
  rw [hc.store]
  exact hst

theorem byte_value {x : Nat} (h : x < 256) : LoadOp.u8.value x = .i32 (BitVec.ofNat 32 x) := by
  refine congrArg Value.i32 (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 8 from h)]

def selectLane (R : Regs) (c : Nat) (sm : Shape) (lo : LoadOp) (so : StoreOp) (b al ar j : Nat) : List Part :=
  [.do_ [.localGet R.b, .load .u8 ⟨0, j * sm.bytes⟩, .i32Const 1, .intBin .i32 .and, .localSet c, .localGet c],
    .when_ (laneIn R.a lo al b j ++ laneOut R so ar b j)]

theorem move_open (r al ar b o j : Nat) (R : Regs) (lo : LoadOp) (so : StoreOp) : (laneIn r lo al b o ++ laneOut R so ar b j).all Instr.open_ = true := rfl

theorem select_plain {e : El} {sm : Shape} {p : Nat → Bool} {lo : LoadOp} {so : StoreOp} (hc : Copies lo so e.bytes) (hb0 : 0 < e.bytes) (hr : Ir.Soft.shape T kr = ⟨e, n⟩)
    (hm : Ir.Soft.shape T ka = ⟨laneTy g sm, n⟩) (hb : Ir.Soft.shape T kb = ⟨e, n⟩) (hf : Fits R N n) {c cb al ar : Nat} (hcf : Free R N c)
    (hn : n * e.bytes < 2 ^ 32) (ha : Room m pa pd (n * e.bytes) (n * e.bytes)) (hbm : Room m pb pd (n * sm.bytes) (n * e.bytes)) (hcm : pc.toNat + n * e.bytes ≤ m.size)
    (hcb : ls[cb]? = some (.i32 pc)) (hfl : Flags sm.bytes n (m.slice pb.toNat (n * sm.bytes)) p) (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      run most (.do_ (copyCode R.d cb (n * e.bytes)) :: (List.range n).flatMap (selectLane R c sm lo so e.bytes al ar)) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .maskSelect [kr, ka, kb, kb] [.bits (m.slice pb.toNat (n * sm.bytes)), .bits (m.slice pa.toNat (n * e.bytes)), .bits (m.slice pc.toNat (n * e.bytes))] = .ok bs := by
  let A := cell e.bytes (m.slice pa.toNat (n * e.bytes))
  let C := cell e.bytes (m.slice pc.toNat (n * e.bytes))
  have hc0 : row n e.bytes C = m.slice pc.toNat (n * e.bytes) := row_cells hb0 (Memory.slice_len _ _ _)
  have hw0 := m.put_wrote pd.toNat (m.slice pc.toNat (n * e.bytes))
  rw [← hc0] at hw0
  let I := fun (j : Nat) (ls : List Value) (m' : Memory) => Held R N pa (.i32 pb) pd ls ∧ m.Wrote m' pd.toNat (row n e.bytes fun i => if i < j ∧ p i then A i else C i)
  obtain ⟨ls', m', ⟨h1, h2⟩, h3⟩ := loop_run (most := most) (st := st) (n := n) (I := I) (code := selectLane R c sm lo so e.bytes al ar) (fun j hj ls m1 hi => by
      obtain ⟨hl, hw⟩ := hi
      have hj1 : j * sm.bytes + sm.bytes ≤ n * sm.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
      have hsb := bytes_pos sm
      have hload : m1.load (pb.toNat + j * sm.bytes) 1 = some ((if p j then 256 ^ sm.bytes - 1 else 0) % 256) := by
        unfold Memory.load
        have hq := hbm.a
        rw [ite_eq_left (by have := hw.2.1; omega), hw.apart, ← Memory.slice_part m pb.toNat (n := n * sm.bytes) (by omega), first_byte hsb _ _ (by rw [Memory.slice_len]; exact hj1), hfl j hj]
        rw [row_len]
        rcases hbm.apart with q | q
        · left; omega
        · right; omega
      have hsc : c < ls.length := by rw [hl.size]; exact hcf.size
      have k1 := hl.set hcf (.i32 (if p j then 1 else 0))
      have hbit : BitVec.ofNat 32 ((if p j then 256 ^ sm.bytes - 1 else 0) % 256) &&& 1#32 = if p j then 1 else 0 := by
        apply BitVec.eq_of_toNat_eq
        have h9 := flag_first hsb (p j)
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)), show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod, h9]
        cases p j <;> rfl
      have hpre : line most [.localGet R.b, .load .u8 ⟨0, j * sm.bytes⟩, .i32Const 1, .intBin .i32 .and, .localSet c, .localGet c] ⟨ls, st, m1⟩ =
          some ⟨ls.set c (.i32 (if p j then 1 else 0)), .i32 (if p j then 1 else 0) :: st, m1⟩ := by
        rw [line_cons (line_get (c := ⟨ls, st, m1⟩) hl.b), line_cons (line_load (op := .u8) (ma := ⟨0, j * sm.bytes⟩) hload), byte_value (Nat.mod_lt _ (by decide)),
          line_cons (c' := ⟨ls, .i32 1 :: .i32 (BitVec.ofNat 32 ((if p j then 256 ^ sm.bytes - 1 else 0) % 256)) :: st, m1⟩) rfl,
          line_cons (c' := ⟨ls, .i32 (if p j then 1 else 0) :: st, m1⟩) (line_do rfl (by simp only [plain, IntBin.eval]; rw [← hbit]; rfl)), line_cons (line_set hsc)]
        exact line_get (c := ⟨_, st, m1⟩) (List.getElem?_set_self hsc)
      unfold selectLane
      rw [run_do hpre]
      cases hp : p j with
      | true =>
        obtain ⟨l2, m2, k2, e2, w2⟩ := move_line (most := most) (st := st) (al := al) (ar := ar) hc hb0 k1 (hf.t j hj) ha.a ha.d ha.apart hw hj hj k1.a rfl
        refine ⟨l2, m2, ⟨k2, ?_⟩, ?_⟩
        · have e : (row n e.bytes fun i => if i < j + 1 ∧ p i then A i else C i) =
              row n e.bytes fun x => if x = j then cell e.bytes (m.slice pa.toNat (n * e.bytes)) j else if x < j ∧ p x then A x else C x := by
            refine row_congr fun i hi => ?_
            by_cases h : i = j
            · subst h; simp [hp, A]
            · have : (i < j + 1 ∧ p i = true) ↔ (i < j ∧ p i = true) := by
                constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩)
              rw [ite_eq_right h]
              simp only [this]
          rw [e]; exact w2
        · simp only [hp, ite_true] at e2
          have : run most [.when_ (laneIn R.a lo al e.bytes j ++ laneOut R so ar e.bytes j)] ⟨ls.set c (.i32 (if true then 1 else 0)), .i32 (if true then 1 else 0) :: st, m1⟩ =
              line most (laneIn R.a lo al e.bytes j ++ laneOut R so ar e.bytes j) ⟨ls.set c (.i32 1), st, m1⟩ := by
            simp only [run, Part.run, move_open, ite_true]
            rw [ite_eq_left (by decide)]
            cases line most (laneIn R.a lo al e.bytes j ++ laneOut R so ar e.bytes j) ⟨ls.set c (.i32 1), st, m1⟩ <;> rfl
          exact this.trans e2
      | false =>
        rw [hp] at k1
        refine ⟨_, m1, ⟨k1, ?_⟩, ?_⟩
        · have e : (row n e.bytes fun i => if i < j + 1 ∧ p i then A i else C i) = row n e.bytes fun i => if i < j ∧ p i then A i else C i := by
            refine row_congr fun i hi => ?_
            by_cases h : i = j
            · subst h; simp [hp]
            · have : (i < j + 1 ∧ p i = true) ↔ (i < j ∧ p i = true) := by
                constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩)
              simp only [this]
          rw [e]; exact hw
        · simp only [run, Part.run, move_open, ite_true, Bool.false_eq_true, ite_false]
          rw [ite_eq_right (by decide)]; rfl)
    n (Nat.le_refl n) ls (m.put pd.toNat (m.slice pc.toNat (n * e.bytes))) ⟨hl, by
      have e : (row n e.bytes fun i => if i < 0 ∧ p i then A i else C i) = row n e.bytes C := row_congr fun i hi => by simp
      rw [e]; rw [hc0] at hw0 ⊢; exact hw0⟩
  refine ⟨ls', m', _, h1, ?_, h2, ?_⟩
  · rw [run_do (copy_line hl.d hcb hn hcm ha.d), h3]
  · rw [lanes_select hr hm hb hfl]
    exact congrArg _ (row_congr fun i hi => by simp [hi, A, C])

end

end VecIr

end Wasm
