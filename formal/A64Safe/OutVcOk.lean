import A64Safe.OutVc
import A64Safe.KnowOk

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

theorem apart_of_diff {mw : MemWidth} {a p : BitVec 64} (h1 : 8 ≤ (a - p).toNat) (h2 : mw.bytes ≤ (p - a).toNat) : Apart mw a p := by
  intro i hi j hj heq
  cases mw <;> bv_omega

theorem apartFields_at {mw : MemWidth} {a : BitVec 64} : ∀ {F : Fields}, ApartFields mw a F → ∀ p, p ∈ F → Apart mw a p.1
  | [], _, p, hp => (by cases hp)
  | q :: t, h, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact apart_of_diff h.1.1 h.1.2
    · exact apartFields_at h.2 p hp

theorem fields_push {F : Fields} {M : Mem} {mw : MemWidth} {a v : BitVec 64}
    (hF : FieldsHold F M) (hA : ApartFields mw a F) : FieldsHold F (wr M a mw.bytes v) := fun p hp => by
  rw [wr_dword_apart (apartFields_at hA p hp)]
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
      refine hk (fieldEq_iff.2 fun p hp ha => ?_)
      have hd : dwordAt M a = some v := by
        simp only [Pull.raw, Bool.false_eq_true, ite_false, readMem, of64, Option.map_eq_some_iff] at hl
        obtain ⟨v', hv', rfl⟩ := hl
        exact hv'
      rw [ha, hF p hp] at hd
      exact (Option.some.inj hd).symm

section

variable {M z : Mem} {vs : List Got} {D : Deal}

theorem cells_use {B : Bufs} {F : Fields} {k : List Got → Prop} (hc : Covers B M) (hF : FieldsHold F M) :
    ∀ (l : List (Nat × Nat × Width)) (acc : List Got), CellsP B F vs acc l k → ∃ gs, cellsAt M z vs l = some gs ∧ k (acc ++ gs)
  | [], acc, h => ⟨[], rfl, by rw [List.append_nil]; exact h⟩
  | c :: t, acc, h => by
    unfold CellsP at h
    unfold cellsAt cellAt
    split at h
    · rename_i a ha hw
      obtain ⟨v, h1, _⟩ := pull_some hc ⟨.w, false, .w⟩ .w h.1
      obtain ⟨gs, h2, h3⟩ := cells_use hc hF t _ (h.2 v)
      have h4 : ld32 M (a + BitVec.ofNat 64 c.2.1) = some v := by
        simp only [Pull.raw, Bool.false_eq_true, ite_false, readMem, of64, Option.map_eq_some_iff] at h1
        obtain ⟨v', ⟨v2, h5, rfl⟩, rfl⟩ := h1
        rw [show ld32 M (a + BitVec.ofNat 64 c.2.1) = some v2 from h5]
        congr 1
        bv_omega
      refine ⟨.val (.w v) :: gs, ?_, by rw [List.append_assoc] at h3; exact h3⟩
      rw [ha]
      simp only [hw, ldCell, h4, h2, Option.map_some]
      rfl
    · rename_i a ha hw
      obtain ⟨v, h1, _⟩ := pull_some hc ⟨.x, false, .x⟩ .x h.1
      obtain ⟨gs, h2, h3⟩ := cells_use hc hF t _ (loadField_use hF h1 (h.2 v))
      have h4 : ld64 M (a + BitVec.ofNat 64 c.2.1) = some v := by
        simp only [Pull.raw, Bool.false_eq_true, ite_false, readMem, of64, Option.map_eq_some_iff] at h1
        obtain ⟨v', h5, rfl⟩ := h1
        exact h5
      refine ⟨.val (.x v) :: gs, ?_, by rw [List.append_assoc] at h3; exact h3⟩
      rw [ha]
      simp only [hw, ldCell, h4, h2, Option.map_some]
      rfl
    · exact h.elim

theorem all_use {B : Bufs} {F : Fields} {k : List Got → Prop} (hc : Covers B M) (hF : FieldsHold F M) (h : CellsP B F vs vs D.cells k) :
    ∃ vs', D.all M z vs = some vs' ∧ k vs' := by
  obtain ⟨gs, h1, h2⟩ := cells_use (z := z) hc hF D.cells vs h
  exact ⟨vs ++ gs, by unfold Deal.all; rw [h1]; rfl, h2⟩

theorem deal_use {B : Bufs} {F : Fields} {Z : Zeros} {ρ : Env} {n pc g up : Nat} {as : List Given} {ans : List Answer} {hp : HeapB}
    {k : BitVec 64 → BitVec 64 → Prop} (hc : Covers B M) (hF : FieldsHold F M) (hZ : ZerosHold Z M)
    (h : DealP B F Z D (as.map (Given.ev ρ)) k) :
    (∃ e, (Move.deal pc g D up as).run ⟨n, ρ, M, ans, z, hp⟩ = .error e ∧ (e = .inner ∨ e = .asked ∨ (e = .gone pc ∧ D.gone = true))) ∨
      ∃ v d M' u z' hp', (Move.deal pc g D up as).run ⟨n, ρ, M, ans, z, hp⟩ = .ok ⟨n + 2, (ρ.set n (.x v)).set (n + 1) (.x d), M', u, z', hp'⟩ ∧
        k v d ∧ Covers B M' ∧ FieldsHold F M' ∧ ZerosHold Z M' := by
  generalize hvs : as.map (Given.ev ρ) = vs0 at h
  unfold DealP at h
  obtain ⟨vs, hall, h⟩ := all_use (z := z) hc hF h
  split at h
  · cases h
  · rename_i hfit
    cases hown : D.ownOk M z vs with
    | false => exact .inl ⟨.inner, by simp only [Move.run, hvs, hall, hown, Bool.false_eq_true, ite_false], .inl rfl⟩
    | true =>
      have hstr : ∀ i, i ∈ D.strs → ownStr z vs i = true := by
        unfold Deal.ownOk at hown
        simp only [Bool.and_eq_true] at hown
        exact List.all_eq_true.1 hown.1.2
      obtain ⟨js, h1, h2, h3⟩ := strs_use hZ D.strs [] hstr (fun i hi => by cases hi) h
      have hk : Knows M z vs js D := ⟨h2, fun r hr => h3 r (.inl hr), hfit⟩
      obtain ⟨h4, h5, h6, h7, h8⟩ := h1
      have hlent := lentOk_of hc hk h4 h5 h6 hp
      cases hgo : D.gone with
      | true => exact .inl ⟨.gone pc, by simp only [Move.run, hvs, hall, hown, hlent, hgo, ite_true], .inr (.inr ⟨rfl, rfl⟩)⟩
      | false =>
        rw [hgo] at h8
        dsimp only at h8
        cases ans with
        | nil => exact .inl ⟨.asked, by simp only [Move.run, hvs, hall, hown, hlent, hgo, Bool.false_eq_true, ite_true, ite_false], .inr (.inl rfl)⟩
        | cons a u =>
          cases hs : D.back.said M z vs a.r with
          | false => exact .inl ⟨.asked, by simp only [Move.run, hvs, hall, hown, hlent, hgo, hs, Bool.false_eq_true, ite_true, ite_false], .inr (.inl rfl)⟩
          | true =>
            have hf := fun hp r => (free_use h6 hp r).2
            obtain ⟨h9, h10⟩ := lend_keeps hk hs hf h7 hF hZ hp
            exact .inr ⟨a.r, a.d, D.lend M z hp vs a, u, D.own M z vs up a, D.heap M z hp vs a, by simp only [Move.run, hvs, hall, hown, hlent, hgo, hs, Bool.false_eq_true, ite_true, ite_false],
              back_use hk (h8 a.r a.d) hs, lend_covers hc hf hp a, h9, h10⟩

end

theorem storeField_use {F : Fields} {M : Mem} {mw : MemWidth} {a v : BitVec 64} {k : Prop}
    (hF : FieldsHold F M) (hk : StoreFieldP F mw a k) : k ∧ FieldsHold F (wr M a mw.bytes v) := by
  unfold StoreFieldP at hk
  cases F with
  | nil => exact ⟨hk, fun p hp => nomatch hp⟩
  | cons f fs => exact ⟨hk.2, fields_push hF hk.1⟩

def Halt.rests : Halt → Bool
  | .asked | .inner | .gone _ => true
  | _ => false

theorem moves_ok_all {B : Bufs} {F : Fields} {Z : Zeros} {K : Nat → Env → Prop} (l : List Move) :
    ∀ {n : Nat} {ρ : Env} {M : Mem} {ans : List Answer} {z : Mem} {hp : HeapB},
    Covers B M → FieldsHold F M → ZerosHold Z M → MovesP B K l n ρ F Z →
    (∃ q, runs l ⟨n, ρ, M, ans, z, hp⟩ = .ok q ∧ K q.n q.ρ ∧ Covers B q.M ∧ FieldsHold F q.M ∧ ZerosHold Z q.M) ∨
      ∃ e, runs l ⟨n, ρ, M, ans, z, hp⟩ = .error e ∧ Halt.rests e = true := by
  induction l with
  | nil => exact fun hc hF hZ h => .inl ⟨_, rfl, h, hc, hF, hZ⟩
  | cons s t ih =>
    intro n ρ M ans z hp hc hF hZ h
    cases s with
    | bind w r => exact ih hc hF hZ (rhs_use (h (r.ev ρ w)))
    | load pc l a =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h3, h4⟩ := pull_some hc l l.wd h1
      have h3' : l.get M (a.ev ρ .x) = some v := h3
      simp only [runs, Move.run, h3']
      exact ih hc hF hZ (loadZero_use hZ h3 (fits_use (loadField_use hF h3 (h2 v)) h4))
    | store pc mw a w v =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h2', hF'⟩ := storeField_use (v := zx w (v.ev ρ w)) hF h2
      obtain ⟨h2', hZ'⟩ := storeZero_use (v := zx w (v.ev ρ w)) hZ (within_ok hc h1) h2'
      obtain ⟨M', h3, h4⟩ := within_push hc h1 (zx w (v.ev ρ w))
      have hM' : M' = wr M (a.ev ρ .x) mw.bytes (zx w (v.ev ρ w)) := by
        unfold push at h3
        split at h3
        · exact (Option.some.inj h3).symm
        · cases h3
      rw [hM'] at h3 h4
      simp only [runs, Move.run, h3]
      exact ih h4 hF' hZ' h2'
    | ask pc g =>
      unfold MovesP at h
      split at h
      · cases ans with
        | nil => exact .inr ⟨.asked, rfl, rfl⟩
        | cons a u => exact ih (covers_on hc a) (fun p hp => nomatch hp) (fun p hp => nomatch hp) (h a.r a.d)
      · exact False.elim h
    | deal pc g D up as =>
      rcases deal_use (pc := pc) (g := g) (up := up) (ans := ans) (z := z) (hp := hp) (n := n) hc hF hZ h with
        ⟨e, h1, h2⟩ | ⟨v, d, M', u, z', hp', h1, h2, h3, h4, h5⟩
      · refine .inr ⟨e, by rw [runs, h1], ?_⟩
        rcases h2 with rfl | rfl | ⟨rfl, _⟩ <;> rfl
      · rw [runs, h1]
        exact ih h3 h4 h5 h2
    | live pc a =>
      rw [runs, show (Move.live pc a).run ⟨n, ρ, M, ans, z, hp⟩ = .ok ⟨n, ρ, M, ans, z, hp⟩ from ite_eq_right fun hh => h.1 (beq_iff_eq.1 hh)]
      exact ih hc hF hZ h.2
    | fop w g as => exact ih hc hF hZ (h _)
    | free =>
      cases ans with
      | nil => exact .inr ⟨.asked, rfl, rfl⟩
      | cons a u => exact ih hc hF hZ (h a.r)

theorem moves_ok_fields {B : Bufs} {F : Fields} {K : Nat → Env → Prop} (l : List Move) {n : Nat} {ρ : Env} {M : Mem} {ans : List Answer}
    {z : Mem} {hp : HeapB} (hc : Covers B M) (hF : FieldsHold F M) (h : MovesP B K l n ρ F) :
    (∃ q, runs l ⟨n, ρ, M, ans, z, hp⟩ = .ok q ∧ K q.n q.ρ ∧ Covers B q.M ∧ FieldsHold F q.M) ∨
      ∃ e, runs l ⟨n, ρ, M, ans, z, hp⟩ = .error e ∧ Halt.rests e = true := by
  rcases moves_ok_all (Z := []) l hc hF (fun p hp => nomatch hp) h with ⟨q, h1, h2, h3, h4, _⟩ | h1
  · exact .inl ⟨q, h1, h2, h3, h4⟩
  · exact .inr h1

theorem moves_ok {B : Bufs} {K : Nat → Env → Prop} (l : List Move) {n : Nat} {ρ : Env} {M : Mem} {ans : List Answer} {z : Mem} {hp : HeapB}
    (hc : Covers B M) (h : MovesP B K l n ρ) :
    (∃ q, runs l ⟨n, ρ, M, ans, z, hp⟩ = .ok q ∧ K q.n q.ρ ∧ Covers B q.M) ∨ ∃ e, runs l ⟨n, ρ, M, ans, z, hp⟩ = .error e ∧ Halt.rests e = true := by
  rcases moves_ok_fields (F := []) l hc (fun p hp => nomatch hp) h with ⟨q, h1, h2, h3, _⟩ | h1
  · exact .inl ⟨q, h1, h2, h3⟩
  · exact .inr h1

theorem body_ok_all {rw : Width} {B : Bufs} {F : Fields} {Z : Zeros} {I : Nat → List Val → Prop} {C : Calls} {M : Mem}
    (hc : Covers B M) (hF : FieldsHold F M) (hZ : ZerosHold Z M) (p : Prog) :
    ∀ {n : Nat} {ρ : Env} {m : Mem}, BodyP B I p n ρ F Z →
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
      exact ih (loadZero_use hZ h3 (fits_use (loadField_use hF h3 (h2 v)) h4))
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
  | loadN hf off k ih =>
    intro n ρ m h
    unfold Prog.go
    cases hv : ldN m (off.ev ρ .x) hf with
    | none => exact .inr (.inr rfl)
    | some v => exact ih (h v (ldN_lt hv))
  | storeN hf size off v k ih =>
    intro n ρ m h
    unfold Prog.go
    cases stN size m (off.ev ρ .x) hf (v.ev ρ .w) with
    | none => exact .inr (.inr rfl)
    | some v => exact ih h

theorem body_ok_fields {rw : Width} {B : Bufs} {F : Fields} {I : Nat → List Val → Prop} {C : Calls} {M : Mem}
    (hc : Covers B M) (hF : FieldsHold F M) (p : Prog) {n : Nat} {ρ : Env} {m : Mem} (h : BodyP B I p n ρ F) :
    (∃ r, p.go (rw := rw) (C.on M) n ρ m = .ok (.ret r)) ∨ (∃ h as m', p.go (rw := rw) (C.on M) n ρ m = .ok (.jump h as m') ∧ I h as) ∨
      p.go (rw := rw) (C.on M) n ρ m = .error .inner :=
  body_ok_all (Z := []) hc hF (fun _ hp => nomatch hp) p h

theorem body_ok {rw : Width} {B : Bufs} {I : Nat → List Val → Prop} {C : Calls} {M : Mem} (hc : Covers B M) (p : Prog) :
    ∀ {n : Nat} {ρ : Env} {m : Mem}, BodyP B I p n ρ →
    (∃ r, p.go (rw := rw) (C.on M) n ρ m = .ok (.ret r)) ∨ (∃ h as m', p.go (rw := rw) (C.on M) n ρ m = .ok (.jump h as m') ∧ I h as) ∨
      p.go (rw := rw) (C.on M) n ρ m = .error .inner :=
  fun h => body_ok_fields (F := []) hc (fun _ hp => nomatch hp) p h

theorem stays_in_all {rw : Width} {B : Bufs} {F : Fields} {Z : Zeros} {I : Nat → List Val → Prop} {C : Calls} {bs : List Blk}
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F Z) (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB},
    I h as → Covers B M → FieldsHold F M → ZerosHold Z M → ∀ pc, outer rw C bs k h as m M ans hp ≠ .error (.outside pc) := by
  induction k with
  | zero => exact fun _ _ _ _ _ h => by cases h
  | succ k ih =>
    intro h as m M ans hp hi hc hF hZ pc he
    unfold outer at he
    rcases moves_ok_all (B := B) (F := F) (Z := Z) (ans := ans) (z := m) (hp := hp) _ hc hF hZ (hb h as hi) with ⟨q, h1, h2, h3, h4, h7⟩ | ⟨e, h1, h8⟩
    · rw [h1] at he
      dsimp only at he
      rcases body_ok_all (rw := rw) (C := C) (m := q.z) h3 h4 h7 _ h2 with ⟨r, h5⟩ | ⟨h', as', m', h5, h6⟩ | h5
      · rw [h5] at he; cases he
      · rw [h5] at he
        exact ih h6 h3 h4 h7 pc he
      · rw [h5] at he; cases he
    · rw [h1] at he
      cases he
      cases h8

theorem stays_in_fields {rw : Width} {B : Bufs} {F : Fields} {I : Nat → List Val → Prop} {C : Calls} {bs : List Blk}
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F) (k : Nat) {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB}
    (hi : I h as) (hc : Covers B M) (hF : FieldsHold F M) : ∀ pc, outer rw C bs k h as m M ans hp ≠ .error (.outside pc) :=
  stays_in_all (Z := []) hb k hi hc hF (fun _ hp => nomatch hp)

theorem stays_in {rw : Width} {B : Bufs} {I : Nat → List Val → Prop} {C : Calls} {bs : List Blk}
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as) (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB},
    I h as → Covers B M → ∀ pc, outer rw C bs k h as m M ans hp ≠ .error (.outside pc) :=
  fun hi hc pc => stays_in_fields (F := []) hb k hi hc (fun _ hp => nomatch hp) pc

end A64Safe
