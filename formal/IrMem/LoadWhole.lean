import IrMem.LoadPiece
set_option autoImplicit false

namespace Ir.Opt.Load

variable {T : Types} {r : Raw}

def OverAt (c : Cells) (r : Raw) (o : Nat) : Prop := ∀ (i : Nat) (b : UInt8), c[i]? = some (some b) → r (o + i) = b

theorem OverAt.over {c : Cells} {o : Nat} (h : OverAt c r o) : Over c fun i => r (o + i) := h

theorem fit_length (n : Nat) (c : Cells) : (fit n c).length = n := by
  unfold fit
  rw [List.length_take, List.length_append, List.length_replicate]
  omega

theorem OverAt.fit {c : Cells} {o s : Nat} (h : OverAt (fit s c) r o) (l : c.length ≤ s) : OverAt c r o := fun i b hb => by
  have hi : i < c.length := (List.getElem?_eq_some_iff.mp hb).1
  refine h i b ?_
  unfold Ir.fit
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_append_left hi, hb]

theorem OverAt.left {c d : Cells} {o : Nat} (h : OverAt (c ++ d) r o) : OverAt c r o := fun i b hb =>
  h i b (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1, hb])

theorem OverAt.right {c d : Cells} {o : Nat} (h : OverAt (c ++ d) r o) : OverAt d r (o + c.length) := fun i b hb => by
  rw [Nat.add_assoc]
  exact h _ b (by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hb])

def seqd (T : Types) (good : Ty → Bool) (top : Nat) : Nat → List (Ty × Nat) → Bool
  | cur, [] => decide (cur ≤ top)
  | cur, (u, x) :: l => decide (cur ≤ x) && good u && seqd T good top (x + (T.lay u).size) l

def neat (T : Types) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => match T.key t with
    | .array u k => neat T n u && decide (k * (T.lay u).size ≤ (T.lay t).size)
    | .tuple us => us.length == ((T.lay t).offs.headD []).length && seqd T (neat T n) (T.lay t).size 0 (us.zip ((T.lay t).offs.headD []))
    | .adt _ _ => match T.shape t with
      | .struct us => us.length == ((T.lay t).offs.headD []).length && seqd T (neat T n) (T.lay t).size 0 (us.zip ((T.lay t).offs.headD []))
      | .enum vs => decide (4 ≤ (T.lay t).size) && (List.range vs.length).all fun k => (vs.getD k []).length == ((T.lay t).offs.getD k []).length &&
          seqd T (neat T n) (T.lay t).size 4 ((vs.getD k []).zip ((T.lay t).offs.getD k []))
    | _ => flat T t

theorem flat_fuel {t : Ty} (h : flat T t = true) (n m : Nat) : (∀ r o, T.decode (n + 1) t r o = T.decode (m + 1) t r o) ∧
    ∀ v, T.encode (n + 1) t v = T.encode (m + 1) t v ∧ T.has (n + 1) t v = T.has (m + 1) t v := by
  unfold flat at h
  refine ⟨fun r o => ?_, fun v => ⟨?_, ?_⟩⟩
  · unfold Types.decode; cases hk : T.key t <;> simp only [hk] at h ⊢ <;> first | rfl | (cases h; done)
  · unfold Types.encode; cases hk : T.key t <;> simp only [hk] at h ⊢ <;> first | rfl | (cases v <;> rfl) | (exact absurd h (by simp))
  · unfold Types.has; cases hk : T.key t <;> simp only [hk] at h ⊢ <;> first | rfl | (cases v <;> rfl) | (exact absurd h (by simp))

theorem encode_length {n : Nat} {t : Ty} {v : Val} : (T.encode (n + 1) t v).length = (T.lay t).size := by
  unfold Types.encode
  exact fit_length _ _

structure Kept (T : Types) (n : Nat) (u : Ty) : Prop where
  len : ∀ v, (T.encode n u v).length = (T.lay u).size
  back : ∀ v r o, T.has n u v = true → OverAt (T.encode n u v) r o → T.decode n u r o = v

theorem fields_back {n top : Nat} (ih : ∀ u, neat T n u = true → Kept T n u) : ∀ (us : List Ty) (os : List Nat) (vs : List Val) (cur : Nat), us.length = os.length →
    seqd T (neat T n) top cur (us.zip os) = true → all2 (T.has n) us vs = true →
    (fields (T.encode n) cur ((us.zip os).zip vs)).length + cur ≤ top ∧ ∀ o, OverAt (fields (T.encode n) cur ((us.zip os).zip vs)) r (o + cur) →
      (us.zip os).map (fun p => T.decode n p.1 r (o + p.2)) = vs
  | [], _, [], cur, _, h, _ => ⟨by simpa [fields, seqd] using h, fun _ _ => rfl⟩
  | [], _, _ :: _, _, _, _, h => by cases h
  | _ :: _, _, [], _, _, _, h => by cases h
  | _ :: _, [], _ :: _, _, h, _, _ => by cases h
  | u :: us, x :: os, v :: vs, cur, hl, h, k => by
    simp only [List.zip_cons_cons, seqd, Bool.and_eq_true, decide_eq_true_eq, all2] at h k
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have q := ih u h2
    have rest := fields_back ih us os vs (x + (T.lay u).size) (by simpa using hl) h3 k.2
    simp only [List.zip_cons_cons, fields, q.len]
    refine ⟨?_, fun o ov => ?_⟩
    · have := rest.1
      simp only [List.length_append, List.length_replicate, q.len]
      omega
    · have a := ov.left.right
      have b := ov.right
      simp only [List.length_append, List.length_replicate, q.len] at a b
      rw [show o + cur + (x - cur) = o + x by omega] at a
      rw [show o + cur + (x - cur + (T.lay u).size) = o + (x + (T.lay u).size) by omega] at b
      rw [List.map_cons, q.back v r _ k.1 a, rest.2 o b]

theorem array_back {n : Nat} {u : Ty} (q : Kept T n u) : ∀ (vs : List Val) (o : Nat), vs.all (T.has n u) = true → OverAt (vs.flatMap (T.encode n u)) r o →
    (List.range vs.length).map (fun i => T.decode n u r (o + i * (T.lay u).size)) = vs
  | [], _, _, _ => rfl
  | v :: vs, o, h, ov => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons] at ov
    have b := ov.right
    rw [q.len] at b
    have rest := array_back q vs _ h.2 b
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_mul, Nat.add_zero, q.back v r _ h.1 ov.left]
    refine congrArg (v :: ·) (Eq.trans (List.map_congr_left fun i _ => ?_) rest)
    simp only [Function.comp, Nat.succ_mul]
    congr 1
    omega

theorem flat_length {n : Nat} {u : Ty} : ∀ vs : List Val, (∀ v, (T.encode n u v).length = (T.lay u).size) → (vs.flatMap (T.encode n u)).length = vs.length * (T.lay u).size
  | [], _ => by simp
  | v :: vs, h => by rw [List.flatMap_cons, List.length_append, h, flat_length vs h, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem neat_kept : ∀ (n : Nat) (t : Ty), neat T n t = true → Kept T n t
  | 0, _, h => by cases h
  | n + 1, t, h => by
    have ih := neat_kept n
    refine ⟨fun _ => encode_length, fun v r o hv ov => ?_⟩
    have leaf : flat T t = true → T.decode (n + 1) t r o = v := fun f => by
      obtain ⟨f1, f2⟩ := flat_fuel f n T.keys.size
      obtain ⟨f3, f4⟩ := f2 v
      rw [f1, show o = o + 0 from rfl, decode_shift]
      exact flat_store f (by unfold Types.ok Types.depth; rw [← f4]; exact hv) (by unfold Types.store Types.depth; rw [← f3]; exact ov.over)
    unfold neat at h
    cases hk : T.key t <;> simp only [hk] at h <;> first | exact leaf h | skip
    case array u k =>
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      unfold Types.has at hv
      unfold Types.encode at ov
      unfold Types.decode
      simp only [hk] at hv ov ⊢
      cases v <;> simp only at hv <;> first | (cases hv; done) | skip
      rename_i vs
      rw [Bool.and_eq_true, beq_iff_eq] at hv
      simp only at ov
      have q := ih u h.1
      rw [← hv.1]
      exact congrArg Val.agg (array_back q vs o hv.2 (ov.fit (by rw [flat_length vs q.len, hv.1]; exact h.2)))
    case tuple us =>
      rw [Bool.and_eq_true, beq_iff_eq] at h
      unfold Types.has at hv
      unfold Types.encode at ov
      unfold Types.decode
      simp only [hk] at hv ov ⊢
      cases v <;> simp only at hv <;> first | (cases hv; done) | skip
      rename_i vs
      simp only at ov
      obtain ⟨p1, p2⟩ := fields_back (r := r) ih us _ vs 0 h.1 h.2 hv
      exact congrArg Val.agg (p2 o (ov.fit p1))
    case adt =>
      cases hs : T.shape t with
      | struct us =>
        rw [hs] at h
        dsimp only at h
        rw [Bool.and_eq_true, beq_iff_eq] at h
        unfold Types.has at hv
        unfold Types.encode at ov
        unfold Types.decode
        simp only [hk, hs] at hv ov ⊢
        cases v <;> simp only at hv <;> first | (cases hv; done) | skip
        rename_i vs
        simp only at ov
        obtain ⟨p1, p2⟩ := fields_back (r := r) ih us _ vs 0 h.1 h.2 hv
        exact congrArg Val.agg (p2 o (ov.fit p1))
      | enum ts =>
        rw [hs] at h
        dsimp only at h
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        unfold Types.has at hv
        unfold Types.encode at ov
        unfold Types.decode
        simp only [hk, hs] at hv ov ⊢
        cases v <;> simp only at hv <;> first | (cases hv; done) | skip
        rename_i k vs
        simp only at ov
        rw [Bool.and_eq_true, decide_eq_true_eq] at hv
        have both : (fields (T.encode n) 4 (((ts.getD k []).zip ((T.lay t).offs.getD k [])).zip vs)).length + 4 ≤ (T.lay t).size ∧
            ∀ o, OverAt (fields (T.encode n) 4 (((ts.getD k []).zip ((T.lay t).offs.getD k [])).zip vs)) r (o + 4) →
              ((ts.getD k []).zip ((T.lay t).offs.getD k [])).map (fun p => T.decode n p.1 r (o + p.2)) = vs := by
          by_cases hi : k < ts.length
          · have := List.all_eq_true.mp h.2 k (List.mem_range.mpr hi)
            rw [Bool.and_eq_true, beq_iff_eq] at this
            exact fields_back ih _ _ vs 4 this.1 this.2 hv.2
          · have e : ts.getD k [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            have hv2 := hv.2
            rw [e] at hv2 ⊢
            cases vs with
            | nil => exact ⟨by simpa [fields] using h.1, fun _ _ => rfl⟩
            | cons _ _ => cases hv2
        have ov := ov.fit (by rw [List.length_append, cells_length, bytes_length]; omega)
        have tag : r.nat o 4 = k := by
          have := over_nat ov.left.over
          rw [show r.nat o 4 = Raw.nat (fun i => r (o + i)) 0 4 by unfold Raw.nat; rw [← at_shift]; rfl, this]
          exact Nat.mod_eq_of_lt (by omega)
        have ov2 := ov.right
        rw [cells_length, bytes_length] at ov2
        rw [tag, both.2 o ov2]

theorem Reads.stored_whole {n : Mem} {a : Word} {t : Ty} {v : Val} (h : neat T T.depth t = true) (ok : T.ok t v)
    (small : (T.lay t).size ≤ 2 ^ 64) (hr : n.reach a (T.lay t).size false = none) : Reads T (n.write a (T.store t v)) a t v := by
  have len := store_length T t v
  refine ⟨by rw [reach_write]; exact hr, (n.write a (T.store t v)).raw a (fun _ => 0), fun i _ b hb => ?_, ?_⟩
  · simp only [Mem.raw, hb, Option.getD_some]
  · refine (neat_kept _ t h).back v _ 0 ok fun i b hb => ?_
    have hb : (T.store t v)[i]? = some (some b) := hb
    have hi : i < (T.store t v).length := (List.getElem?_eq_some_iff.mp hb).1
    simp only [Mem.raw]
    rw [Nat.zero_add, Ir.Code.write_byte _ _ _ _ (by omega)]
    have e : (a + BitVec.ofNat 64 i - a).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [e, ite_eq_left hi, List.getD_eq_getElem?_getD, hb]
    rfl

end Ir.Opt.Load
