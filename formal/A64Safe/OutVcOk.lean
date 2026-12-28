import A64Safe.OutVc

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

theorem within_ok {B : Bufs} {M : Mem} (hc : Covers B M) {k : Nat} {a : BitVec 64} (h : InBufs k a B) :
    ∀ i, i < k → (M (a + BitVec.ofNat 64 i)).isSome = true := by
  intro i hi
  induction B with
  | nil => cases h
  | cons b t ih =>
    rcases h with h | h
    · refine hc b List.mem_cons_self _ ?_
      have h1 : a + BitVec.ofNat 64 i - b.1 = (a - b.1) + BitVec.ofNat 64 i := by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i)]
      rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h2 := Nat.mod_le ((a - b.1).toNat + i % 2 ^ 64) (2 ^ 64)
      have h3 := Nat.mod_le i (2 ^ 64)
      omega
    · exact ih (fun b' hb => hc b' (List.mem_cons_of_mem _ hb)) h

theorem within_push {B : Bufs} {M : Mem} (hc : Covers B M) {mw : MemWidth} {a : BitVec 64} (h : InBufs mw.bytes a B) (v : BitVec 64) :
    ∃ M', push M mw a v = some M' ∧ Covers B M' := by
  have h1 := within_ok hc h
  refine ⟨wr M a mw.bytes v, ?_, fun b hb x hx => ?_⟩
  · unfold push
    refine ite_eq_left ?_
    rw [List.all_eq_true]
    exact fun i hi => h1 i (List.mem_range.1 hi)
  · rw [wr_isSome h1]
    exact hc b hb x hx

theorem covers_on {B : Bufs} {M : Mem} (hc : Covers B M) (a : Answer) : Covers B (a.on M) := fun b hb x hx => by
  unfold Answer.on
  rw [Option.isSome_map]
  exact hc b hb x hx

theorem raw_some (l : Pull) {s : State} {a : BitVec 64} (h : ∀ i, i < l.mw.bytes → (s.mem (a + BitVec.ofNat 64 i)).isSome = true) :
    ∃ v, l.raw s a = some v ∧ (l.sg = false → v.toNat < topOf l) := by
  obtain ⟨mw, sg, wd⟩ := l
  have get (i : Nat) (hi : i < mw.bytes) : ∃ b, s.mem (a + BitVec.ofNat 64 i) = some b := Option.isSome_iff_exists.1 (h i hi)
  cases mw with
  | b =>
    obtain ⟨b0, h0⟩ := get 0 (by decide)
    have h0 : s.mem a = some b0 := by rw [show a = a + BitVec.ofNat 64 0 from (BitVec.add_zero a).symm]; exact h0
    cases sg
    · refine ⟨b0.setWidth 64, by simp only [Pull.raw, Bool.false_eq_true, ite_false, readMem, State.readU8, h0, Option.map_some], fun _ => ?_⟩
      have := b0.isLt
      rw [BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this
    · exact ⟨State.maskWidth wd (b0.signExtend 64), by simp only [Pull.raw, ite_true, readMemSigned, State.readU8, h0, Option.map_some], fun h => by cases h⟩
  | h =>
    obtain ⟨b0, h0⟩ := get 0 (by decide)
    obtain ⟨b1, h1⟩ := get 1 (by decide)
    have h0 : s.mem a = some b0 := by rw [show a = a + BitVec.ofNat 64 0 from (BitVec.add_zero a).symm]; exact h0
    have h1 : s.mem (a + 1#64) = some b1 := h1
    have hr : s.readU16 a = some ((b1.setWidth 16 <<< 8) ||| b0.setWidth 16) := by
      simp only [State.readU16, h0, h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    cases sg
    · refine ⟨_, by simp only [Pull.raw, Bool.false_eq_true, ite_false, readMem, hr, Option.map_some]; rfl, fun _ => ?_⟩
      rw [BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
    · exact ⟨_, by simp only [Pull.raw, ite_true, readMemSigned, hr, Option.map_some]; rfl, fun h => by cases h⟩
  | w =>
    obtain ⟨b0, h0⟩ := get 0 (by decide)
    obtain ⟨b1, h1⟩ := get 1 (by decide)
    obtain ⟨b2, h2⟩ := get 2 (by decide)
    obtain ⟨b3, h3⟩ := get 3 (by decide)
    have h0 : s.mem a = some b0 := by rw [show a = a + BitVec.ofNat 64 0 from (BitVec.add_zero a).symm]; exact h0
    have h1 : s.mem (a + 1#64) = some b1 := h1
    have h2 : s.mem (a + 2#64) = some b2 := h2
    have h3 : s.mem (a + 3#64) = some b3 := h3
    obtain ⟨r, hr⟩ : ∃ r, s.readU32 a = some r := by
      refine Option.isSome_iff_exists.1 ?_
      simp only [State.readU32, h0, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rfl
    cases sg
    · refine ⟨_, by simp only [Pull.raw, Bool.false_eq_true, ite_false, readMem, hr, Option.map_some]; rfl, fun _ => ?_⟩
      rw [BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
    · exact ⟨_, by simp only [Pull.raw, ite_true, readMemSigned, hr, Option.map_some]; rfl, fun h => by cases h⟩
  | x =>
    obtain ⟨b0, h0⟩ := get 0 (by decide)
    obtain ⟨b1, h1⟩ := get 1 (by decide)
    obtain ⟨b2, h2⟩ := get 2 (by decide)
    obtain ⟨b3, h3⟩ := get 3 (by decide)
    obtain ⟨b4, h4⟩ := get 4 (by decide)
    obtain ⟨b5, h5⟩ := get 5 (by decide)
    obtain ⟨b6, h6⟩ := get 6 (by decide)
    obtain ⟨b7, h7⟩ := get 7 (by decide)
    have h0 : s.mem a = some b0 := by rw [show a = a + BitVec.ofNat 64 0 from (BitVec.add_zero a).symm]; exact h0
    have h1 : s.mem (a + 1#64) = some b1 := h1
    have h2 : s.mem (a + 2#64) = some b2 := h2
    have h3 : s.mem (a + 3#64) = some b3 := h3
    have h4 : s.mem (a + 4#64) = some b4 := h4
    have h5 : s.mem (a + 5#64) = some b5 := h5
    have h6 : s.mem (a + 6#64) = some b6 := h6
    have h7 : s.mem (a + 7#64) = some b7 := h7
    obtain ⟨r, hr⟩ : ∃ r, s.readU64 a = some r := by
      obtain ⟨lo, hlo⟩ : ∃ r, s.readU32 a = some r := by
        refine Option.isSome_iff_exists.1 ?_
        simp only [State.readU32, h0, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rfl
      have e5 : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
      have e6 : a + 4#64 + 2#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
      have e7 : a + 4#64 + 3#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
      obtain ⟨hi, hhi⟩ : ∃ r, s.readU32 (a + 4#64) = some r := by
        refine Option.isSome_iff_exists.1 ?_
        simp only [State.readU32, e5, e6, e7, h4, h5, h6, h7, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rfl
      refine Option.isSome_iff_exists.1 ?_
      simp only [State.readU64, hlo, hhi, h0, h1, h2, h3, h4, h5, h6, h7, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rfl
    cases sg
    · exact ⟨r, by simp only [Pull.raw, Bool.false_eq_true, ite_false, readMem, hr], fun _ => r.isLt⟩
    · exact ⟨r, by simp only [Pull.raw, ite_true, readMemSigned, hr], fun h => by cases h⟩

theorem of64_le (w : Width) (v : BitVec 64) : (of64 w v).toNat ≤ v.toNat := by
  cases w with
  | w => exact Nat.le_trans (Nat.le_of_eq (BitVec.toNat_setWidth 32 v)) (Nat.mod_le _ _)
  | x => exact Nat.le_refl _

theorem fits_use {l : Pull} {v : Nat} {k : Prop} (h : FitsP l v k) (hv : l.sg = false → v < topOf l) : k := by
  unfold FitsP at h
  split at h
  · exact h
  · rename_i hs
    exact h (hv hs)

theorem pull_some {B : Bufs} {M : Mem} (hc : Covers B M) (l : Pull) (w : Width) {a : BitVec 64} (h : InBufs l.mw.bytes a B) :
    ∃ v, (l.raw { State.empty with mem := M } a).map (of64 w) = some v ∧ (l.sg = false → v.toNat < topOf l) := by
  obtain ⟨v, h1, h2⟩ := raw_some l (s := { State.empty with mem := M }) (within_ok hc h)
  exact ⟨of64 w v, by rw [h1]; rfl, fun hs => Nat.lt_of_le_of_lt (of64_le w v) (h2 hs)⟩

def Halt.isOut : Halt → Bool
  | .outside _ => true
  | _ => false

theorem wr_dword_apart {M : Mem} {mw : MemWidth} {a p v : BitVec 64} (h : Apart mw a p) :
    dwordAt (wr M a mw.bytes v) p = dwordAt M p := by
  have byte (j : Nat) (hj : j < 8) : wr M a mw.bytes v (p + BitVec.ofNat 64 j) = M (p + BitVec.ofNat 64 j) :=
    wr_out fun i hi => (h i hi j hj).symm
  have b0 : wr M a mw.bytes v p = M p := by
    have := byte 0 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have b1 := byte 1 (by decide)
  have b2 := byte 2 (by decide)
  have b3 := byte 3 (by decide)
  have b4 := byte 4 (by decide)
  have b5 := byte 5 (by decide)
  have b6 := byte 6 (by decide)
  have b7 := byte 7 (by decide)
  have e5 : p + 4#64 + 1#64 = p + 5#64 := by rw [BitVec.add_assoc]; rfl
  have e6 : p + 4#64 + 2#64 = p + 6#64 := by rw [BitVec.add_assoc]; rfl
  have e7 : p + 4#64 + 3#64 = p + 7#64 := by rw [BitVec.add_assoc]; rfl
  simp only [dwordAt, State.readU64, State.readU32, e5, e6, e7, b0, b1, b2, b3, b4, b5, b6, b7]

theorem fields_push {F : Fields} {M : Mem} {mw : MemWidth} {a v : BitVec 64}
    (hF : FieldsHold F M) (hA : ApartFields mw a F) : FieldsHold F (wr M a mw.bytes v) := fun p hp => by
  rw [wr_dword_apart (hA p hp)]
  exact hF p hp

theorem loadField_use {F : Fields} {M : Mem} {l : Pull} {a : BitVec 64} {w : Width} {v : BitVec w.bits} {k : Prop}
    (hF : FieldsHold F M) (hl : (l.raw { State.empty with mem := M } a).map (of64 w) = some v)
    (hk : LoadFieldP F l a v k) : k := by
  unfold LoadFieldP at hk
  cases F with
  | nil => exact hk
  | cons f fs =>
    cases l with
    | mk mw sg wd =>
      cases mw <;> cases sg <;> cases wd <;> cases w <;> try exact hk
      refine hk fun p hp ha => ?_
      have hd : dwordAt M a = some v := by
        simp only [Pull.raw, Bool.false_eq_true, ite_false, readMem, of64, Option.map_eq_some_iff] at hl
        obtain ⟨v', hv', rfl⟩ := hl
        exact hv'
      rw [ha, hF p hp] at hd
      exact (Option.some.inj hd).symm

theorem storeField_use {F : Fields} {M : Mem} {mw : MemWidth} {a v : BitVec 64} {k : Prop}
    (hF : FieldsHold F M) (hk : StoreFieldP F mw a k) : k ∧ FieldsHold F (wr M a mw.bytes v) := by
  unfold StoreFieldP at hk
  cases F with
  | nil => exact ⟨hk, fun p hp => nomatch hp⟩
  | cons f fs => exact ⟨hk.2, fields_push hF hk.1⟩

theorem moves_ok_fields {B : Bufs} {F : Fields} {K : Nat → Env → Prop} (l : List Move) :
    ∀ {n : Nat} {ρ : Env} {M : Mem} {ans : List Answer},
    Covers B M → FieldsHold F M → MovesP B K l n ρ F →
    (∃ q, runs l ⟨n, ρ, M, ans⟩ = .ok q ∧ K q.n q.ρ ∧ Covers B q.M ∧ FieldsHold F q.M) ∨ runs l ⟨n, ρ, M, ans⟩ = .error .asked := by
  induction l with
  | nil => exact fun hc hF h => .inl ⟨_, rfl, h, hc, hF⟩
  | cons s t ih =>
    intro n ρ M ans hc hF h
    cases s with
    | bind w r => exact ih hc hF (rhs_use (h (r.ev ρ w)))
    | load pc l a =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h3, h4⟩ := pull_some hc l l.wd h1
      have h3' : l.get M (a.ev ρ .x) = some v := h3
      simp only [runs, Move.run, h3']
      exact ih hc hF (fits_use (loadField_use hF h3 (h2 v)) h4)
    | store pc mw a w v =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h2', hF'⟩ := storeField_use (v := zx w (v.ev ρ w)) hF h2
      obtain ⟨M', h3, h4⟩ := within_push hc h1 (zx w (v.ev ρ w))
      have hM' : M' = wr M (a.ev ρ .x) mw.bytes (zx w (v.ev ρ w)) := by
        unfold push at h3
        split at h3
        · exact (Option.some.inj h3).symm
        · cases h3
      rw [hM'] at h3 h4
      simp only [runs, Move.run, h3]
      exact ih h4 hF' h2'
    | ask pc g =>
      cases F with
      | nil =>
        cases ans with
        | nil => exact .inr rfl
        | cons a u => exact ih (covers_on hc a) (fun p hp => nomatch hp) (h a.r a.d)
      | cons f fs => exact False.elim h
    | fop w g as => exact ih hc hF (h _)

theorem moves_ok {B : Bufs} {K : Nat → Env → Prop} (l : List Move) : ∀ {n : Nat} {ρ : Env} {M : Mem} {ans : List Answer},
    Covers B M → MovesP B K l n ρ →
    (∃ q, runs l ⟨n, ρ, M, ans⟩ = .ok q ∧ K q.n q.ρ ∧ Covers B q.M) ∨ runs l ⟨n, ρ, M, ans⟩ = .error .asked := by
  intro n ρ M ans hc h
  rcases moves_ok_fields (F := []) l hc (fun p hp => nomatch hp) h with ⟨q, h1, h2, h3, _⟩ | h1
  · exact .inl ⟨q, h1, h2, h3⟩
  · exact .inr h1

theorem body_ok_fields {rw : Width} {B : Bufs} {F : Fields} {I : Nat → List Val → Prop} {C : Calls} {M : Mem}
    (hc : Covers B M) (hF : FieldsHold F M) (p : Prog) :
    ∀ {n : Nat} {ρ : Env} {m : Mem}, BodyP B I p n ρ F →
    (∃ r, p.go (rw := rw) (C.on M) n ρ m = .ok (.ret r)) ∨ (∃ h as m', p.go (rw := rw) (C.on M) n ρ m = .ok (.jump h as m') ∧ I h as) ∨
      p.go (rw := rw) (C.on M) n ρ m = .error .inner := by
  induction p with
  | ret e => exact fun _ => .inl ⟨_, rfl⟩
  | bind w r k ih => exact fun {n ρ m} h => ih (rhs_use (h (r.ev ρ w)))
  | ite c t f iht ihf =>
    intro n ρ m h
    unfold Prog.go
    cases hc : c.ev ρ with
    | true => exact iht (h.1 ((cnd_iff ρ c).2 hc))
    | false => exact ihf (h.2 (cnd_not ρ c hc))
  | jump h as => exact fun hi => .inr (.inl ⟨_, _, _, rfl, hi⟩)
  | callT w g as k ih => exact fun h => ih (h _)
  | callP w g as k ih =>
    intro n ρ m h
    unfold BodyP at h
    split at h
    · rename_i hg
      have hg : g < outBase := Nat.le_of_ble_eq_true hg
      unfold Prog.go
      split
      · rename_i v _
        exact ih (h v)
      · refine .inr (.inr ?_)
        rw [ite_eq_left hg]
    · rename_i a t hg
      have hg : ¬ g < outBase := fun hh => by
        have : Nat.blt g outBase = true := Nat.ble_eq_true_of_le hh
        rw [this] at hg
        exact Bool.noConfusion hg
      generalize hl : pullOf w (g - outBase) = l at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h3, h4⟩ := pull_some hc l w h1
      have h5 : (C.on M).p w g (argVals ρ ((.x, a) :: t)) = some v := by
        show (if g < outBase then _ else _) = _
        rw [ite_eq_right hg]
        show ((pullOf w (g - outBase)).raw _ _).map _ = _
        rw [hl]
        exact h3
      unfold Prog.go
      rw [h5]
      exact ih (fits_use (loadField_use hF h3 (h2 v)) h4)
    · cases h
  | load w off k ih =>
    intro n ρ m h
    unfold Prog.go
    cases ldW m (off.ev ρ .x) w with
    | none => exact .inr (.inr rfl)
    | some v => exact ih (h v)
  | store w size off v k ih =>
    intro n ρ m h
    unfold Prog.go
    cases stW size m (off.ev ρ .x) w (v.ev ρ w) with
    | none => exact .inr (.inr rfl)
    | some v => exact ih h

theorem body_ok {rw : Width} {B : Bufs} {I : Nat → List Val → Prop} {C : Calls} {M : Mem} (hc : Covers B M) (p : Prog) :
    ∀ {n : Nat} {ρ : Env} {m : Mem}, BodyP B I p n ρ →
    (∃ r, p.go (rw := rw) (C.on M) n ρ m = .ok (.ret r)) ∨ (∃ h as m', p.go (rw := rw) (C.on M) n ρ m = .ok (.jump h as m') ∧ I h as) ∨
      p.go (rw := rw) (C.on M) n ρ m = .error .inner :=
  body_ok_fields (F := []) hc (fun _ hp => nomatch hp) p

theorem stays_in_fields {rw : Width} {B : Bufs} {F : Fields} {I : Nat → List Val → Prop} {C : Calls} {bs : List Blk}
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F) (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer},
    I h as → Covers B M → FieldsHold F M → ∀ pc, outer rw C bs k h as m M ans ≠ .error (.outside pc) := by
  induction k with
  | zero => exact fun _ _ _ _ h => by cases h
  | succ k ih =>
    intro h as m M ans hi hc hF pc he
    unfold outer at he
    rcases moves_ok_fields (B := B) (F := F) (ans := ans) _ hc hF (hb h as hi) with ⟨q, h1, h2, h3, h4⟩ | h1
    · rw [h1] at he
      dsimp only at he
      rcases body_ok_fields (rw := rw) (C := C) (m := m) h3 h4 _ h2 with ⟨r, h5⟩ | ⟨h', as', m', h5, h6⟩ | h5
      · rw [h5] at he; cases he
      · rw [h5] at he
        exact ih h6 h3 h4 pc he
      · rw [h5] at he; cases he
    · rw [h1] at he
      cases he

theorem stays_in {rw : Width} {B : Bufs} {I : Nat → List Val → Prop} {C : Calls} {bs : List Blk}
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as) (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer},
    I h as → Covers B M → ∀ pc, outer rw C bs k h as m M ans ≠ .error (.outside pc) :=
  fun hi hc pc => stays_in_fields (F := []) hb k hi hc (fun _ hp => nomatch hp) pc

end A64Safe
