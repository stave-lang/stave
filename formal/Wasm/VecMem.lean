import Wasm.VecLast

set_option autoImplicit false

namespace Ir

theorem raw_step (m : Mem) (a : Word) (fill : Raw) (i k : Nat) : m.raw (a + BitVec.ofNat 64 i) fill k = (m.byte (a + BitVec.ofNat 64 (i + k))).getD (fill k) := by
  unfold Mem.raw
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem at_part (r : Raw) (o n k : Nat) : r.at o (n + k) = r.at o n ++ r.at (o + n) k := by
  unfold Raw.at
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by simp only [Function.comp]; rw [Nat.add_assoc]

theorem loadLanes_whole (m : Mem) (fill : Raw) (w : Nat) (a : Word) : ∀ (n c d : Nat) (bs : List UInt8),
    loadLanes m fill w c ((List.range' d n).map fun k => some (a + BitVec.ofNat 64 (k * w))) = .ok bs →
      bs = (List.range (n * w)).map fun i => (m.byte (a + BitVec.ofNat 64 (d * w + i))).getD (fill (c * w + i))
  | 0, c, d, bs, h => by cases h; simp
  | n + 1, c, d, bs, h => by
    rw [List.range'_succ, List.map_cons, loadLanes] at h
    cases hr : m.reach (a + BitVec.ofNat 64 (d * w)) w false with
    | some e => rw [hr] at h; cases h
    | none =>
      rw [hr] at h
      dsimp only at h
      cases ht : loadLanes m fill w (c + 1) ((List.range' (d + 1) n).map fun k => some (a + BitVec.ofNat 64 (k * w))) with
      | error e => rw [ht] at h; cases h
      | ok cs =>
        rw [ht] at h
        cases h
        rw [loadLanes_whole m fill w a n (c + 1) (d + 1) cs ht, show (n + 1) * w = w + n * w by rw [Nat.succ_mul, Nat.add_comm], List.range_add,
          List.map_append, List.map_map]
        show _ ++ _ = _ ++ _
        congr 1
        · unfold Raw.at
          refine List.map_congr_left fun i _ => ?_
          rw [raw_step, Nat.zero_add]
        · refine List.map_congr_left fun i _ => ?_
          simp only [Function.comp, Nat.succ_mul, Nat.add_assoc]

theorem write_app (xs ys : Cells) : ∀ (m : Mem) (a : Word), m.write a (xs ++ ys) = (m.write a xs).write (a + BitVec.ofNat 64 xs.length) ys := by
  induction xs with
  | nil => intro m a; simp [Mem.write]
  | cons x xs ih =>
    intro m a
    rw [List.cons_append, Mem.write, Mem.write, ih, List.length_cons, BitVec.add_assoc, Nat.add_comm xs.length 1, BitVec.ofNat_add]
    rfl

theorem fit_len (bs : List UInt8) : fit bs.length (cells bs) = cells bs := by
  unfold fit cells
  rw [List.length_map, Nat.sub_self, List.replicate_zero, List.append_nil, List.take_of_length_le (by rw [List.length_map]; exact Nat.le_refl _)]

theorem storeLanes_whole {w : Nat} (a : Word) (l : List UInt8) : ∀ (n d : Nat) (m m' : Mem), l.length = (d + n) * w →
    storeLanes m w ((List.range' d n).map fun k => (some (a + BitVec.ofNat 64 (k * w)), (l.drop (k * w)).take w)) = .ok m' →
      m' = m.write (a + BitVec.ofNat 64 (d * w)) (cells (l.drop (d * w)))
  | 0, d, m, m', hl, h => by
    cases h
    rw [List.drop_eq_nil_of_le (by rw [hl, Nat.add_zero]; exact Nat.le_refl _)]; rfl
  | n + 1, d, m, m', hl, h => by
    rw [List.range'_succ, List.map_cons, storeLanes] at h
    cases hr : m.reach (a + BitVec.ofNat 64 (d * w)) w true with
    | some e => rw [hr] at h; cases h
    | none =>
      rw [hr] at h
      dsimp only at h
      have h1 : (d + (n + 1)) * w = d * w + w + n * w := by rw [Nat.add_mul, Nat.succ_mul]; omega
      have hp : ((l.drop (d * w)).take w).length = w := by rw [List.length_take, List.length_drop, hl]; omega
      have hf := fit_len ((l.drop (d * w)).take w)
      rw [hp] at hf
      rw [hf] at h
      rw [storeLanes_whole a l n (d + 1) _ m' (by rw [hl]; congr 1; omega) h]
      have hs : l.drop (d * w) = (l.drop (d * w)).take w ++ l.drop ((d + 1) * w) := by
        rw [Nat.succ_mul, ← List.drop_drop, List.take_append_drop]
      conv => rhs; rw [hs]
      unfold cells
      rw [List.map_append, write_app, List.length_map, hp, Nat.succ_mul, BitVec.ofNat_add, BitVec.add_assoc]

theorem whole_load {T : Types} {m : Mem} {fill : Raw} {t : Ty} {tys : List (Option Ty)} {base i : Val} {n w : Nat} (hl : T.lanes t = ⟨n, w⟩)
    {o : VecMem} (ho : o = .load ∨ o = .loadAligned) {r : Option Val} {m' : Mem} (h : vecMem T m fill o (some t) tys [base, i] = .val r m') :
    m' = m ∧ r = some (T.load t fun k => if k < n * w then m.raw (base.word + BitVec.ofNat 64 (i.toInt.toNat * w)) fill k else 0) := by
  have key : ∀ p, vecPlan T o (some t) tys [base, i] = some p →
      p = ⟨t, w, (List.range n).map fun k => some (offset base.word (i.toInt.toNat + k) w)⟩ := by
    intro p hp
    unfold vecPlan at hp
    rcases ho with rfl | rfl
    all_goals
      simp only [VecMem.loads, VecMem.tests, ite_true, Bool.false_and, Bool.false_eq_true, ite_false, Option.getD_some, hl] at hp
      split at hp
      · cases hp
      · cases hp
        simp only [List.map_map]; rfl
  unfold vecMem at h
  cases hp : vecPlan T o (some t) tys [base, i] with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    dsimp only at h
    have hlo : o.loads = true := by rcases ho with rfl | rfl <;> rfl
    rw [hlo, ite_eq_left rfl, key p hp] at h
    unfold runLoad at h
    dsimp only at h
    have hr : ((List.range n).map fun k => some (offset base.word (i.toInt.toNat + k) w)) =
        (List.range' 0 n).map fun k => some ((base.word + BitVec.ofNat 64 (i.toInt.toNat * w)) + BitVec.ofNat 64 (k * w)) := by
      rw [List.range_eq_range']
      refine List.map_congr_left fun k _ => ?_
      unfold offset
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_mul]
    rw [hr] at h
    cases hb : loadLanes m fill w 0 ((List.range' 0 n).map fun k => some ((base.word + BitVec.ofNat 64 (i.toInt.toNat * w)) + BitVec.ofNat 64 (k * w))) with
    | error e => rw [hb] at h; cases h
    | ok bs =>
      rw [hb] at h
      cases h
      refine ⟨rfl, congrArg _ (congrArg _ (funext fun k => ?_))⟩
      rw [loadLanes_whole m fill w _ n 0 0 bs hb]
      by_cases hk : k < n * w
      · rw [ite_eq_left hk, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
        simp only [Option.map_some, Option.getD_some, Nat.zero_mul, Nat.zero_add]; rfl
      · rw [ite_eq_right hk, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

theorem whole_store {T : Types} {m : Mem} {fill : Raw} {ty : Option Ty} {t : Ty} {t0 t1 : Option Ty} {base i : Val} {bs : List UInt8} {n w : Nat}
    (hl : T.lanes t = ⟨n, w⟩) (hb : bs.length = n * w) {o : VecMem} (ho : o = .store ∨ o = .storeAligned ∨ o = .storeStream) {r : Option Val} {m' : Mem}
    (h : vecMem T m fill o ty [t0, t1, some t] [base, i, .bits bs] = .val r m') :
    r = none ∧ m' = m.write (base.word + BitVec.ofNat 64 (i.toInt.toNat * w)) (cells bs) := by
  have key : ∀ p, vecPlan T o ty [t0, t1, some t] [base, i, .bits bs] = some p →
      p = ⟨t, w, (List.range n).map fun k => some (offset base.word (i.toInt.toNat + k) w)⟩ := by
    intro p hp
    unfold vecPlan at hp
    rcases ho with rfl | rfl | rfl
    all_goals
      simp only [VecMem.loads, VecMem.tests, Bool.false_and, Bool.false_eq_true, ite_false, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero, hl] at hp
      split at hp
      · cases hp
      · cases hp
        simp only [List.map_map]; rfl
  unfold vecMem at h
  cases hp : vecPlan T o ty [t0, t1, some t] [base, i, .bits bs] with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    dsimp only at h
    have hlo : o.loads = false := by rcases ho with rfl | rfl | rfl <;> rfl
    rw [hlo, ite_eq_right (by decide), key p hp] at h
    unfold runStore at h
    dsimp only at h
    have hr : ((List.range n).map fun k => some (offset base.word (i.toInt.toNat + k) w)).zipIdx.map
          (fun x => (x.1, (Val.bits bs).lane w x.2)) =
        (List.range' 0 n).map fun k => (some ((base.word + BitVec.ofNat 64 (i.toInt.toNat * w)) + BitVec.ofNat 64 (k * w)), (bs.drop (k * w)).take w) := by
      rw [Wasm.VecIr.zipIdx_range, List.map_map, List.range_eq_range']
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp, offset, Val.lane]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_mul]
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h
    rw [hr] at h
    cases hs : storeLanes m w ((List.range' 0 n).map fun k =>
        (some ((base.word + BitVec.ofNat 64 (i.toInt.toNat * w)) + BitVec.ofNat 64 (k * w)), (bs.drop (k * w)).take w)) with
    | error e => rw [hs] at h; cases h
    | ok m2 =>
      rw [hs] at h
      cases h
      have e := storeLanes_whole _ bs n 0 m m' (by rw [Nat.zero_add]; exact hb) hs
      rw [e, Nat.zero_mul, List.drop_zero]
      exact ⟨rfl, by simp⟩

end Ir
