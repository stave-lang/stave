import A64Safe.OutEnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Need

open A64 A64Run A64Safe

def Got (M : Mem) (l : Pull) {w : Width} (a : BitVec 64) (v : BitVec w.bits) : Prop :=
  (l.raw { State.empty with mem := M } a).map (of64 w) = some v

def Cell (M : Mem) (n : Nat) (a v : BitVec 64) : Prop :=
  ∀ i, i < n → M (a + BitVec.ofNat 64 i) = some (byteOf v i)

def Keeps (W : Bufs) (M0 M : Mem) : Prop :=
  ∀ x : BitVec 64, (∀ b, b ∈ W → b.2 ≤ (x - b.1).toNat) → M x = M0 x

def SameMap (M M' : Mem) : Prop := ∀ x, (M' x).isSome = (M x).isSome

def MovesN (B W : Bufs) (K : Nat → Env → Mem → Prop) : List Move → Nat → Env → Mem → Prop
  | [], n, ρ, M => K n ρ M
  | .bind w r :: t, n, ρ, M => ∀ v : BitVec w.bits, RhsP ρ w v (MovesN B W K t (n + 1) (ρ.set n (Val.mk w v)) M) r
  | .load _ l a :: t, n, ρ, M => InBufs l.mw.bytes (a.ev ρ .x) B ∧
      ∀ v : BitVec l.wd.bits, Got M l (a.ev ρ .x) v → MovesN B W K t (n + 1) (ρ.set n (Val.mk l.wd v)) M
  | .store _ mw a w v :: t, n, ρ, M => InBufs mw.bytes (a.ev ρ .x) W ∧
      ∀ M', M' = wr M (a.ev ρ .x) mw.bytes (zx w (v.ev ρ w)) → MovesN B W K t n ρ M'
  | .fop w _ _ :: t, n, ρ, M => ∀ v : BitVec w.bits, MovesN B W K t (n + 1) (ρ.set n (Val.mk w v)) M
  | _ :: _, _, _, _ => False

def BodyN (B : Bufs) (I : Nat → List Val → Mem → Prop) (Q : BitVec 64 → Mem → Prop) (rw : Width) : Prog → Nat → Env → Mem → Prop
  | .ret e, _, ρ, M => Q (zx rw (e.ev ρ rw)) M
  | .bind w r k, n, ρ, M => ∀ v : BitVec w.bits, RhsP ρ w v (BodyN B I Q rw k (n + 1) (ρ.set n (Val.mk w v)) M) r
  | .ite c t f, n, ρ, M => (CndP ρ c → BodyN B I Q rw t n ρ M) ∧ (¬ CndP ρ c → BodyN B I Q rw f n ρ M)
  | .jump h as, _, ρ, M => I h (argVals ρ as) M
  | .callT w _ _ k, n, ρ, M => ∀ v : BitVec w.bits, BodyN B I Q rw k (n + 1) (ρ.set n (Val.mk w v)) M
  | .callP w g as k, n, ρ, M =>
    match Nat.blt g outBase, as with
    | true, _ => ∀ v : BitVec w.bits, BodyN B I Q rw k (n + 1) (ρ.set n (Val.mk w v)) M
    | false, (.x, a) :: _ => InBufs (pullOf w (g - outBase)).mw.bytes (a.ev ρ .x) B ∧
        ∀ v : BitVec w.bits, Got M (pullOf w (g - outBase)) (a.ev ρ .x) v → BodyN B I Q rw k (n + 1) (ρ.set n (Val.mk w v)) M
    | false, _ => False
  | .load w _ k, n, ρ, M => ∀ v : BitVec w.bits, BodyN B I Q rw k (n + 1) (ρ.set n (Val.mk w v)) M
  | .store _ _ _ _ k, n, ρ, M => BodyN B I Q rw k n ρ M
  | .loadN h _ k, n, ρ, M => ∀ v : BitVec 32, v.toNat < 2 ^ (8 * nBytes h) → BodyN B I Q rw k (n + 1) (ρ.set n (Val.mk .w v)) M
  | .storeN _ _ _ _ k, n, ρ, M => BodyN B I Q rw k n ρ M

def BlkN (B W : Bufs) (I : Nat → List Val → Mem → Prop) (Q : BitVec 64 → Mem → Prop) (rw : Width) (b : Blk) (as : List Val) (M : Mem) : Prop :=
  MovesN B W (BodyN B I Q rw b.body) b.moves as.length (envOf as) M

theorem Keeps.refl (W : Bufs) (M : Mem) : Keeps W M M := fun _ _ => rfl

theorem inBufs_out {W : Bufs} {k : Nat} {a x : BitVec 64} (h : InBufs k a W) (hx : ∀ b, b ∈ W → b.2 ≤ (x - b.1).toNat) :
    k ≤ (x - a).toNat := by
  induction W with
  | nil => cases h
  | cons b t ih =>
    rcases h with h | h
    · have h1 := hx b List.mem_cons_self
      generalize b.1 = p at h h1
      bv_omega
    · exact ih h fun c hc => hx c (List.mem_cons_of_mem _ hc)

theorem Keeps.wr {W : Bufs} {M0 M : Mem} (h : Keeps W M0 M) {n : Nat} {a v : BitVec 64} (ha : InBufs n a W) : Keeps W M0 (wr M a n v) := by
  intro x hx
  rw [← h x hx]
  unfold A64Run.wr
  exact ite_eq_right (Nat.not_lt.2 (inBufs_out ha hx))

theorem SameMap.covers {M M' : Mem} (h : SameMap M M') {B : Bufs} (hc : Covers B M) : Covers B M' := fun b hb x hx => by
  rw [h x]
  exact hc b hb x hx

theorem push_some {B : Bufs} {M : Mem} (hc : Covers B M) {mw : MemWidth} {a : BitVec 64} (h : InBufs mw.bytes a B) (v : BitVec 64) :
    push M mw a v = some (wr M a mw.bytes v) ∧ SameMap M (wr M a mw.bytes v) := by
  have h1 := within_ok hc h
  refine ⟨?_, fun x => wr_isSome h1 x⟩
  unfold push
  refine ite_eq_left ?_
  rw [List.all_eq_true]
  exact fun i hi => h1 i (List.mem_range.1 hi)

theorem got_some {B : Bufs} {M : Mem} (hc : Covers B M) (l : Pull) (w : Width) {a : BitVec 64} (h : InBufs l.mw.bytes a B) :
    ∃ v : BitVec w.bits, Got M l a v := by
  obtain ⟨v, h1, _⟩ := pull_some hc l w h
  exact ⟨v, h1⟩

theorem movesN_ok {B W : Bufs} {K : Nat → Env → Mem → Prop} {M0 : Mem} (l : List Move) :
    ∀ {n : Nat} {ρ : Env} {M : Mem} {ans : List Answer} {z : Mem} {hp : HeapB}, Covers B M → Covers W M → Keeps W M0 M → MovesN B W K l n ρ M →
    ∃ q, runs l ⟨n, ρ, M, ans, z, hp⟩ = .ok q ∧ K q.n q.ρ q.M ∧ Covers B q.M ∧ Covers W q.M ∧ Keeps W M0 q.M := by
  induction l with
  | nil => exact fun hc hw hk h => ⟨_, rfl, h, hc, hw, hk⟩
  | cons s t ih =>
    intro n ρ M ans z hp hc hw hk h
    cases s
    case bind w r => exact ih hc hw hk (rhs_use (h (r.ev ρ w)))
    case load pc l a =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h3⟩ := got_some hc l l.wd h1
      have h3' : l.get M (a.ev ρ .x) = some v := h3
      simp only [runs, Move.run, h3']
      exact ih hc hw hk (h2 v h3)
    case store pc mw a w v =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h3, h4⟩ := push_some hw h1 (zx w (v.ev ρ w))
      simp only [runs, Move.run, h3]
      exact ih (h4.covers hc) (h4.covers hw) (hk.wr h1) (h2 _ rfl)
    case fop w g as => exact ih hc hw hk (h _)
    all_goals exact absurd h (by simp only [MovesN, not_false_eq_true])

theorem bodyN_ok {rw : Width} {B : Bufs} {I : Nat → List Val → Mem → Prop} {Q : BitVec 64 → Mem → Prop} {C : Calls} {M : Mem}
    (hc : Covers B M) (p : Prog) :
    ∀ {n : Nat} {ρ : Env} {m : Mem}, BodyN B I Q rw p n ρ M →
    (∃ r, p.go (rw := rw) (C.on M) n ρ m = .ok (.ret r) ∧ Q (zx rw r) M) ∨
      (∃ h as m', p.go (rw := rw) (C.on M) n ρ m = .ok (.jump h as m') ∧ I h as M) ∨
      p.go (rw := rw) (C.on M) n ρ m = .error .inner := by
  induction p with
  | ret e => exact fun h => .inl ⟨_, rfl, h⟩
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
    unfold BodyN at h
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
      obtain ⟨v, h3⟩ := got_some hc l w h1
      have h5 : (C.on M).p w g (argVals ρ ((.x, a) :: t)) = some v := by
        show (if g < outBase then _ else _) = _
        rw [ite_eq_right hg]
        show ((pullOf w (g - outBase)).raw _ _).map _ = _
        rw [hl]
        exact h3
      unfold Prog.go
      rw [h5]
      exact ih (h2 v h3)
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

theorem stays_need {rw : Width} {B W : Bufs} {I : Nat → List Val → Mem → Prop} {Q : BitVec 64 → Mem → Prop} {C : Calls} {bs : List Blk} {M0 : Mem}
    (hb : ∀ h as M, I h as M → BlkN B W I Q rw (blockAt bs h) as M) (k : Nat) :
    ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB}, I h as M → Covers B M → Covers W M → Keeps W M0 M →
      (∀ pc, outer rw C bs k h as m M ans hp ≠ .error (.outside pc)) ∧
      ∀ r M', outer rw C bs k h as m M ans hp = .ok (r, M') → Q (zx rw r) M' ∧ Keeps W M0 M' := by
  induction k with
  | zero => exact fun _ _ _ _ => ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | succ k ih =>
    intro h as m M ans hp hi hc hw hk
    obtain ⟨q, h1, h2, h3, h4, h5⟩ := movesN_ok (M0 := M0) (ans := ans) (z := m) (hp := hp) _ hc hw hk (hb h as M hi)
    unfold outer
    rw [h1]
    dsimp only
    rcases bodyN_ok (C := C) (m := q.z) h3 _ h2 with ⟨r, h6, h7⟩ | ⟨h', as', m', h6, h7⟩ | h6
    · rw [h6]
      refine ⟨fun _ h => (by cases h), fun r' M' h => ?_⟩
      cases h
      exact ⟨h7, h5⟩
    · rw [h6]
      exact ih h7 h3 h4 h5
    · rw [h6]
      exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem got_fits {M : Mem} {l : Pull} {w : Width} {a : BitVec 64} {v : BitVec w.bits} (h : Got M l a v) (hs : l.sg = false) :
    v.toNat < topOf l := by
  unfold Got at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  refine Nat.lt_of_le_of_lt (of64_le w r) ?_
  obtain ⟨mw, sg, wd⟩ := l
  cases hs
  simp only [Pull.raw, Bool.false_eq_true, ite_false] at hr
  cases mw with
  | b =>
    simp only [readMem, Option.map_eq_some_iff] at hr
    obtain ⟨x, _, rfl⟩ := hr
    have := x.isLt
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this
  | h =>
    simp only [readMem, Option.map_eq_some_iff] at hr
    obtain ⟨x, _, rfl⟩ := hr
    have := x.isLt
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this
  | w =>
    simp only [readMem, Option.map_eq_some_iff] at hr
    obtain ⟨x, _, rfl⟩ := hr
    have := x.isLt
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this
  | x => exact r.isLt

theorem raw_cell {M : Mem} {mw : MemWidth} {a v : BitVec 64} (h : Cell M mw.bytes a v) :
    readMem { State.empty with mem := M } mw a = some (BitVec.ofNat 64 (v.toNat % 2 ^ (8 * mw.bytes))) := by
  cases mw with
  | b =>
    have h0 := h 0 (by decide)
    rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
    simp only [readMem, State.readU8, h0, Option.map_some, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    simp [byteOf, MemWidth.bytes]
  | h =>
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
    simp only [readMem, State.readU16, h0, h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.map_some, Option.some.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have e (k : Nat) : (BitVec.ofNat 64 (v.toNat % 2 ^ (8 * MemWidth.h.bytes))).getLsbD k = (decide (k < 16) && v.getLsbD k) := by
      simp only [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, MemWidth.bytes, BitVec.testBit_toNat]
      by_cases hk : k < 16
      · simp [hk, show k < 64 by omega]
      · simp [hk]
    rw [e]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · rw [getLsbD_byteOf v 0 i h8]
      simp [h8, show i < 16 by omega]
    · by_cases h16 : i < 16
      · rw [getLsbD_byteOf v 1 (i - 8) (by omega), show 8 * 1 + (i - 8) = i by omega, BitVec.getLsbD_of_ge (byteOf v 0) i (by omega)]
        simp [h8, h16, show i - 8 < 16 by omega]
      · simp [h16]
  | w =>
    rw [show readMem { State.empty with mem := M } .w a = (State.readU32 { State.empty with mem := M } a).map (·.setWidth 64) from rfl,
      read32 { State.empty with mem := M } a v h]
    simp only [Option.map_some, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    simp [MemWidth.bytes]
  | x =>
    rw [show readMem { State.empty with mem := M } .x a = State.readU64 { State.empty with mem := M } a from rfl, read64 { State.empty with mem := M } a v h]
    simp only [Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    show v.toNat = v.toNat % 2 ^ 64 % 2 ^ 64
    rw [Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]

theorem got_cell {M : Mem} {mw : MemWidth} {wd w : Width} {a p t : BitVec 64} {v : BitVec w.bits} (hg : Got M ⟨mw, false, wd⟩ a v)
    (hc : Cell M mw.bytes p t) (he : a = p) (hw : 8 * mw.bytes ≤ w.bits) : v.toNat = t.toNat % 2 ^ (8 * mw.bytes) := by
  subst he
  unfold Got at hg
  simp only [Pull.raw, Bool.false_eq_true, ite_false, raw_cell hc, Option.map_some, Option.some.injEq] at hg
  subst hg
  have h1 : t.toNat % 2 ^ (8 * mw.bytes) < 2 ^ (8 * mw.bytes) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : 2 ^ (8 * mw.bytes) ≤ 2 ^ w.bits := Nat.pow_le_pow_right (by decide) hw
  cases w with
  | w =>
    have h2 : 2 ^ (8 * mw.bytes) ≤ 2 ^ 32 := h2
    show ((BitVec.ofNat 64 _).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  | x =>
    have h2 : 2 ^ (8 * mw.bytes) ≤ 2 ^ 64 := h2
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat]
    omega

theorem got_ptr {M : Mem} {a p t v : BitVec 64} (hg : Got M ⟨.x, false, .x⟩ (w := .x) a v) (hc : Cell M 8 p t) (he : a = p) : v = t := by
  have h : v.toNat = t.toNat % 2 ^ 64 := got_cell (mw := .x) (w := .x) hg hc he (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [h]
  exact Nat.mod_eq_of_lt t.isLt

theorem cell_keep {M : Mem} {n k : Nat} {a p v t : BitVec 64} (hc : Cell M k p t) (hk : k ≤ 8) (h1 : k ≤ (a - p).toNat) (h2 : n ≤ (p - a).toNat) :
    Cell (wr M a n v) k p t := by
  intro i hi
  rw [← hc i hi]
  unfold wr
  refine ite_eq_right fun h => ?_
  bv_omega

theorem cell_new (M : Mem) (n : Nat) (a v : BitVec 64) (hn : n ≤ 8) : Cell (wr M a n v) n a v := by
  intro i hi
  have h : (a + BitVec.ofNat 64 i - a).toNat = i := by bv_omega
  unfold wr
  rw [h]
  exact ite_eq_left hi

theorem cell_exists {M : Mem} {B : Bufs} (hc : Covers B M) (mw : MemWidth) {a : BitVec 64} (h : InBufs mw.bytes a B) :
    ∃ t, Cell M mw.bytes a t ∧ t.toNat < 2 ^ (8 * mw.bytes) := by
  have h1 := within_ok hc h
  obtain ⟨f, hf⟩ : ∃ f : Nat → BitVec 8, ∀ i, i < mw.bytes → M (a + BitVec.ofNat 64 i) = some (f i) :=
    ⟨fun i => (M (a + BitVec.ofNat 64 i)).getD 0, fun i hi => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h1 i hi)
      show _ = some ((M (a + BitVec.ofNat 64 i)).getD 0)
      rw [hb]
      rfl⟩
  have key : ∀ n, n ≤ 8 → ∃ t : BitVec 64, t.toNat < 2 ^ (8 * n) ∧ ∀ i, i < n → byteOf t i = f i := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨0#64, by decide, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      intro hn
      obtain ⟨t, ht, hb⟩ := ih (by omega)
      have hl := (f n).isLt
      have hpow : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by rw [Nat.mul_add, Nat.pow_add]
      have hle : 2 ^ (8 * (n + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      have hv : t.toNat + 2 ^ (8 * n) * (f n).toNat < 2 ^ (8 * (n + 1)) := by
        rw [hpow]
        have : 2 ^ (8 * n) * (f n).toNat ≤ 2 ^ (8 * n) * 255 := Nat.mul_le_mul_left _ (by omega)
        omega
      have hN : (BitVec.ofNat 64 (t.toNat + 2 ^ (8 * n) * (f n).toNat)).toNat = 2 ^ (8 * n) * (f n).toNat + t.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨BitVec.ofNat 64 (t.toNat + 2 ^ (8 * n) * (f n).toNat), by rw [hN]; omega, fun i hi => ?_⟩
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [getLsbD_byteOf _ _ _ hj, BitVec.getLsbD, hN, Nat.testBit_two_pow_mul_add _ ht]
      by_cases hin : i < n
      · rw [ite_eq_left (by omega), ← hb i hin, getLsbD_byteOf _ _ _ hj]
        rfl
      · have : i = n := by omega
        subst this
        rw [ite_eq_right (by omega), show 8 * i + j - 8 * i = j by omega]
        rfl
  have h8 : mw.bytes ≤ 8 := by cases mw <;> decide
  obtain ⟨t, ht, hb⟩ := key mw.bytes h8
  exact ⟨t, fun i hi => by rw [hf i hi, hb i hi], ht⟩

end A64Safe.Need
