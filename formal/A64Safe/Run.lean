import A64Safe.Go
import A64Safe.Quest

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

structure Inv where
  bs : List Rng
  fs : List Fact
  z : Nat
  rank : Rank
  up : List (Nat × Lin) := []
  deriving DecidableEq, Repr

structure Cfg where
  M : List Nat
  sk : List Nat
  term : Bool
  ps : List (List Width)
  invs : List Inv
  cs : List (Option (List Width × Width))
  cut : Nat := 0
  cells : List (List (Nat × Width)) := []
  room : List (Nat × Nat × Nat) := []
  deriving DecidableEq, Repr

def fork : Nat → Q → Q
  | _, .ret e => .ret e
  | 0, .bind w r k => .bind w r k
  | c + 1, .bind w (.val e) k => .bind w (.val e) (fork (c + 1) k)
  | c + 1, .bind w (.sel g a b) k => let k := fork c k; .ite g (.bind w (.val a) k) (.bind w (.val b) k)
  | c, .ite g t f => .ite g (fork c t) (fork c f)
  | _, .jump h as => .jump h as
  | c, .callT w g as k => .callT w g as (fork c k)
  | c, .callP pc w g as k => .callP pc w g as (fork c k)
  | c, .load pc w s o k => .load pc w s o (fork c k)
  | c, .store pc w s o v k => .store pc w s o v (fork c k)
  | c, .loadN pc h s o k => .loadN pc h s o (fork c k)
  | c, .storeN pc h s o v k => .storeN pc h s o v (fork c k)
  | c, .note pc t k => .note pc t (fork c k)

theorem fork_run {rw : Width} {sk : Nat → Bool} {C : Calls} {F : Nat → List Val → Mem → Out rw} (q : Q) :
    ∀ (c n : Nat) (ρ : Env) (m : Mem), (fork c q).run sk C F n ρ m = q.run sk C F n ρ m := by
  induction q with
  | ret e => intro c n ρ m; cases c <;> rfl
  | bind w r k ih =>
    intro c n ρ m
    cases c with
    | zero => rfl
    | succ c =>
      cases r with
      | val e => exact ih _ _ _ _
      | sel g a b =>
        simp only [fork, Q.run, Rhs.ev, ih]
        cases g.ev ρ <;> rfl
  | ite g t f iht ihf => intro c n ρ m; cases c <;> simp only [fork, Q.run, iht, ihf]
  | jump h as => intro c n ρ m; cases c <;> rfl
  | callT w g as k ih => intro c n ρ m; cases c <;> simp only [fork, Q.run, ih]
  | callP pc w g as k ih => intro c n ρ m; cases c <;> simp only [fork, Q.run, ih]
  | load pc w s o k ih => intro c n ρ m; cases c <;> simp only [fork, Q.run, ih]
  | store pc w s o v k ih => intro c n ρ m; cases c <;> simp only [fork, Q.run, ih]
  | loadN pc hf s o k ih => intro c n ρ m; cases c <;> simp only [fork, Q.run, ih]
  | storeN pc hf s o v k ih => intro c n ρ m; cases c <;> simp only [fork, Q.run, ih]
  | note pc t k ih => intro c n ρ m; cases c <;> simp only [fork, Q.run, ih]

def split (c : Cfg) (q : Q) : Q := if c.cut = 0 then q else fork c.cut q

theorem split_run {rw : Width} {sk : Nat → Bool} {C : Calls} {F : Nat → List Val → Mem → Out rw} (c : Cfg) (q : Q) (n : Nat) (ρ : Env) (m : Mem) :
    (split c q).run sk C F n ρ m = q.run sk C F n ρ m := by
  unfold split
  split
  · rfl
  · exact fork_run q _ _ _ _

def seat : List Width → List Rng → Nat → List (Nat × AV)
  | [], _, _ => []
  | w :: ws, bs, i => (i, ⟨w, .atom i, bs.headD (full w)⟩) :: seat ws bs.tail (i + 1)

def grains : List Fact → List (Nat × Nat × Nat)
  | [] => []
  | f :: fs => match f.l with
    | ⟨0, [(i, m)]⟩ =>
      let e := Nat.log2 m
      if f.hi = 0 ∧ m = 2 ^ e ∧ e ≤ f.w.bits then (i, 0, (2 ^ (64 - (f.w.bits - e)) - 1) <<< (f.w.bits - e)) :: grains fs else grains fs
    | _ => grains fs

theorem nat_mod (w : Width) (x : BitVec 64) : nat w x = x.toNat % 2 ^ w.bits := by
  cases w with
  | w => exact BitVec.toNat_setWidth _ _
  | x => exact (Nat.mod_eq_of_lt x.isLt).symm

theorem grain_on {σ : Sub} {w : Width} {i e : Nat} (he : e ≤ w.bits) (h : nat w ((⟨0, [(i, 2 ^ e)]⟩ : Lin).val σ) = 0) :
    Bits (0, (2 ^ (64 - (w.bits - e)) - 1) <<< (w.bits - e)) (σ i).toNat := by
  have h1 : (⟨0, [(i, 2 ^ e)]⟩ : Lin).val σ = BitVec.ofNat 64 (2 ^ e) * σ i := by simp [Lin.val, vals]
  have h2 : nat w (σ i) = (σ i).toNat % 2 ^ w.bits := nat_mod _ _
  have h3 : 2 ^ w.bits = 2 ^ e * 2 ^ (w.bits - e) := by rw [← Nat.pow_add]; congr 1; omega
  rw [h1, nat_mul, nat_ofNat, h2, ← Nat.mul_mod, h3, Nat.mul_mod_mul_left] at h
  have h4 : (σ i).toNat % 2 ^ (w.bits - e) = 0 := by
    rcases Nat.mul_eq_zero.1 h with h | h
    · exact absurd h (Nat.ne_of_gt (Nat.two_pow_pos e))
    · exact h
  have h5 := low_bits (t := w.bits - e) (σ i).isLt
  rwa [h4, Nat.zero_or] at h5

theorem grains_on {σ : Sub} : ∀ {fs : List Fact}, (∀ f ∈ fs, f.on σ) → ∀ p ∈ grains fs, Bits p.2 (σ p.1).toNat
  | [], _, p, hp => by cases hp
  | f :: fs, h, p, hp => by
    have ih := grains_on (fs := fs) fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨w, l, lo, hi⟩ := f
    unfold grains at hp
    dsimp only at hp
    split at hp
    · split at hp
      · rename_i i m hc
        rcases List.mem_cons.1 hp with rfl | hp
        · have h1 := (h _ List.mem_cons_self).2
          obtain ⟨c1, c2, c3⟩ := hc
          dsimp only at h1 c1
          rw [c1, c2] at h1
          exact grain_on c3 (Nat.le_zero.1 h1)
        · exact ih p hp
      · exact ih p hp
    · exact ih p hp

def open_ (ws : List Width) (I : Inv) : Abs := ⟨seat ws I.bs 0, I.fs, I.z, [], I.up, [], [], grains I.fs⟩

def InvOk (ws : List Width) (I : Inv) (as : List Val) (m : Mem) : Prop :=
  as.map Val.wd = ws ∧ ∀ ρ', Agree as.length ρ' (envOf as) → (open_ ws I).on ρ' m

def mask (a n : Nat) : Nat := (2 ^ n - 1) * 2 ^ a

def covers (z : Nat) (r : Rng) (n : Nat) : Bool :=
  let k := mask r.1 (r.2 - r.1 + n)
  z &&& k == k

theorem mask_bit {a n j : Nat} (h1 : a ≤ j) (h2 : j < a + n) : (mask a n).testBit j = true := by
  unfold mask
  rw [Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem mask_out {a n j : Nat} (h : (mask a n).testBit j = true) : a ≤ j ∧ j < a + n := by
  unfold mask at h
  rw [Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem covers_ok {z : Nat} {r : Rng} {n j : Nat} (h : covers z r n = true) (h1 : r.1 ≤ j) (h2 : j < r.2 + n) (h3 : r.1 ≤ r.2) :
    z.testBit j = true := by
  unfold covers at h
  dsimp only at h
  rw [beq_iff_eq] at h
  have h4 := mask_bit (a := r.1) (n := r.2 - r.1 + n) (j := j) h1 (by omega)
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at h4
  exact h4.1

theorem ldW_some {m : Mem} {o : BitVec 64} {w : Width} (h : ∀ i, i < widthBytes w → (m (o + BitVec.ofNat 64 i)).isSome = true) :
    ∃ v, ldW m o w = some v := by
  have r32 (a : BitVec 64) (h : ∀ i, i < 4 → (m (a + BitVec.ofNat 64 i)).isSome = true) : ∃ v, ld32 m a = some v := by
    obtain ⟨b0, h0⟩ := Option.isSome_iff_exists.1 (h 0 (by decide))
    obtain ⟨b1, h1⟩ := Option.isSome_iff_exists.1 (h 1 (by decide))
    obtain ⟨b2, h2⟩ := Option.isSome_iff_exists.1 (h 2 (by decide))
    obtain ⟨b3, h3⟩ := Option.isSome_iff_exists.1 (h 3 (by decide))
    rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
    unfold ld32 State.readU32
    simp only [h0, h1, h2, h3, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl⟩
  cases w with
  | w => exact r32 o h
  | x =>
    obtain ⟨a, ha⟩ := r32 o fun i hi => h i (Nat.lt_trans hi (by decide))
    obtain ⟨b, hb⟩ := r32 (o + 4#64) fun i hi => by
      rw [show o + 4#64 + BitVec.ofNat 64 i = o + BitVec.ofNat 64 (4 + i) from add_off o 4 i]
      exact h (4 + i) (by show 4 + i < 8; omega)
    unfold ld32 at ha hb
    unfold ldW ld64 State.readU64
    simp only [ha, hb, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl⟩

theorem stW_some {size : Nat} {m : Mem} {o : BitVec 64} {w : Width} (v : BitVec w.bits) (h : o.toNat + widthBytes w ≤ size) :
    ∃ m', stW size m o w v = some m' := by
  cases w
  · exact ⟨_, ite_eq_left h⟩
  · exact ⟨_, ite_eq_left h⟩

theorem n_pos (h : Bool) : 0 < nBytes h ∧ nBytes h ≤ 2 := by cases h <;> decide

theorem ldN_some {m : Mem} {o : BitVec 64} {h : Bool} (e : ∀ i, i < nBytes h → (m (o + BitVec.ofNat 64 i)).isSome = true) :
    ∃ v, ldN m o h = some v := by
  obtain ⟨b0, h0⟩ := Option.isSome_iff_exists.1 (e 0 (n_pos h).1)
  rw [show o + BitVec.ofNat 64 0 = o by simp] at h0
  cases h with
  | false =>
    refine ⟨b0.setWidth 32, ?_⟩
    simp only [ldN, State.readU8, h0, Option.map_some]
  | true =>
    obtain ⟨b1, h1⟩ := Option.isSome_iff_exists.1 (e 1 (by decide))
    refine ⟨((b1.setWidth 16 <<< 8) ||| b0.setWidth 16 : BitVec 16).setWidth 32, ?_⟩
    simp only [ldN, State.readU16, h0, h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]

theorem stN_some {size : Nat} {m : Mem} {o : BitVec 64} {h : Bool} (v : BitVec 32) (e : o.toNat + nBytes h ≤ size) :
    ∃ m', stN size m o h v = some m' := ⟨_, ite_eq_left e⟩

theorem wr_in (m : Mem) (a v : BitVec 64) {n j : Nat} (h1 : a.toNat ≤ j) (h2 : j < a.toNat + n) (h3 : n ≤ 8) :
    (wr m a n v (BitVec.ofNat 64 j)).isSome = true := by
  have h4 := a.isLt
  unfold wr
  rw [ite_eq_left]
  · rfl
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

theorem at_off (a : BitVec 64) (i : Nat) : a + BitVec.ofNat 64 i = BitVec.ofNat 64 (a.toNat + i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.add_mod_mod _ _ _

def boundsOk (M : List Nat) (A : Abs) : List Arg → List Rng → Bool
  | [], _ => true
  | a :: as, bs =>
    let b := bs.headD (full a.w)
    let r := match a.e.l with
      | some L => meet a.e.r (bnd M A a.w L)
      | none => a.e.r
    (decide (b.1 ≤ r.1) && decide (r.2 ≤ b.2)) && boundsOk M A as bs.tail

theorem bounds_in {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) : ∀ (as : List (Width × E)) (rs : List Rng),
    boundsOk M A (as.map (argOf M A)) rs = true → inside (argVals ρ as) rs = true
  | [], _, _ => by unfold argVals inside; rfl
  | _ :: _, [], _ => by unfold argVals inside; rfl
  | (w, e) :: as, b :: bs, hb => by
    simp only [List.map_cons, boundsOk, argOf, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    have h5 := ae_on M h e w
    have h6 : Rng.has (match (ae M A e w).l with
        | some L => meet (ae M A e w).r (bnd M A w L)
        | none => (ae M A e w).r) (e.ev ρ w).toNat := by
      split
      · rename_i L hL
        refine meet_has h5.2 ?_
        have h7 := bnd_has (M := M) (w := w) h L
        rwa [← lin_nat h5 L hL] at h7
      · exact h5.2
    have h4 : (Val.mk w (e.ev ρ w)).at64.toNat = (e.ev ρ w).toNat := by rw [mk_at64, zx_toNat]
    have ih := bounds_in h as bs h3
    show ((decide (b.1 ≤ (Val.mk w (e.ev ρ w)).at64.toNat) && decide ((Val.mk w (e.ev ρ w)).at64.toNat ≤ b.2)) && inside (argVals ρ as) bs) = true
    rw [ih, h4, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨Nat.le_trans h1 h6.1, Nat.le_trans h6.2 h2⟩

def factOk (M : List Nat) (A : Abs) (av : List Arg) (f : Fact) : Bool :=
  match f.l.sub? f.w av with
  | none => false
  | some L => let r := bnd M A f.w L; decide (f.lo ≤ r.1) && decide (r.2 ≤ f.hi)

def lowOk (A : Abs) (as : List (Width × E)) (f : Fact) : Bool :=
  match f.l with
  | ⟨0, [(i, m)]⟩ =>
    let e := Nat.log2 m
    match as[i]? with
    | some (w, a) => decide (f.lo = 0 ∧ m = 2 ^ e ∧ e ≤ f.w.bits ∧ (kb A 5 a w).1 % 2 ^ (f.w.bits - e) = 0 ∧ (kb A 5 a w).2 % 2 ^ (f.w.bits - e) = 0)
    | none => false
  | _ => false

theorem lowOk_ok {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) (as : List (Width × E)) (f : Fact) (e : lowOk A as f = true) :
    f.on fun i => (envOf (argVals ρ as) i).at64 := by
  obtain ⟨w, l, lo, hi⟩ := f
  unfold lowOk at e
  dsimp only at e
  split at e
  · rename_i i k
    split at e
    · rename_i v a hi'
      rw [decide_eq_true_eq] at e
      obtain ⟨e1, e2, e3, e4, e5⟩ := e
      have h1 : (envOf (argVals ρ as) i).at64 = zx v (a.ev ρ v) := by
        have : (argVals ρ as)[i]? = some (Val.mk v (a.ev ρ v)) := by unfold argVals; rw [List.getElem?_map, hi']; rfl
        rw [envOf, List.getD_eq_getElem?_getD, this, Option.getD_some, mk_at64]
      have h2 := mod_of_bits (kb_on h 5 a v) (e4.trans e5.symm)
      rw [e4] at h2
      have h3 : (envOf (argVals ρ as) i).at64.toNat % 2 ^ (w.bits - Nat.log2 k) = 0 := by rw [h1, zx_toNat]; exact h2
      have h4 : nat w ((⟨0, [(i, k)]⟩ : Lin).val fun i => (envOf (argVals ρ as) i).at64) = 0 := by
        have h5 : (⟨0, [(i, k)]⟩ : Lin).val (fun i => (envOf (argVals ρ as) i).at64) = BitVec.ofNat 64 k * (envOf (argVals ρ as) i).at64 := by simp [Lin.val, vals]
        have h6 : 2 ^ w.bits = 2 ^ Nat.log2 k * 2 ^ (w.bits - Nat.log2 k) := by rw [← Nat.pow_add]; congr 1; omega
        have h7 : nat w (envOf (argVals ρ as) i).at64 = (envOf (argVals ρ as) i).at64.toNat % 2 ^ w.bits := nat_mod _ _
        rw [h5, nat_mul, nat_ofNat, h7, ← Nat.mul_mod, e2, h6, Nat.mul_mod_mul_left]
        have h8 : 2 ^ Nat.log2 (2 ^ Nat.log2 k) = 2 ^ Nat.log2 k := by rw [Nat.log2_two_pow]
        first
          | rw [h3, Nat.mul_zero]
          | (rw [h8] ; rw [h3, Nat.mul_zero])
      show lo ≤ nat w _ ∧ nat w _ ≤ hi
      rw [h4]
      exact ⟨Nat.le_of_eq e1, Nat.zero_le _⟩
    · cases e
  · cases e

def noteOk (M : List Nat) (A : Abs) : Note → Bool
  | .div w b => decide (1 ≤ (ar M A b w fun r => decide (1 ≤ r.1)).1)
  | .sdiv w a b =>
    let ra := ar M A a w fun r => decide (r.2 < 2 ^ (w.bits - 1)) || decide (2 ^ (w.bits - 1) < r.1)
    let rb := ar M A b w fun r => decide (r.2 < 2 ^ w.bits - 1)
    decide (rb.2 < 2 ^ w.bits - 1) || decide (ra.2 < 2 ^ (w.bits - 1)) || decide (2 ^ (w.bits - 1) < ra.1) ||
      (match (ae M A a w).l with
        | some L => decide (1 ≤ (bnd M A w ((L.sub (.num (2 ^ (w.bits - 1)))).norm w)).1)
        | none => false) ||
      (match (ae M A b w).l with
        | some L => decide (1 ≤ (bnd M A w ((L.sub (.num (2 ^ w.bits - 1))).norm w)).1)
        | none => false)
  | .shift w b => decide ((ar M A b w fun r => decide (r.2 < w.bits)).2 < w.bits)
  | .cross o lo hi => let r := ar M A o .x fun r => decide (lo ≤ r.1) && decide (r.2 < hi); decide (lo ≤ r.1) && decide (r.2 < hi)
  | .near o lo hi => let r := ar M A o .x fun r => decide (lo ≤ r.1) && decide (r.2 < hi); decide (lo ≤ r.1) && decide (r.2 < hi)
  | .wrap _ _ _ _ => true
  | .args as rs => boundsOk M A (as.map (argOf M A)) rs.rs && rs.fs.all fun f => lowOk A as f || factOk M A (as.map (argOf M A)) f

theorem held_ok {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) (as : List (Width × E)) (fs : List Fact)
    (e : (fs.all fun f => lowOk A as f || factOk M A (as.map (argOf M A)) f) = true) : held (argVals ρ as) fs = true := by
  unfold held
  rw [List.all_eq_true] at e ⊢
  intro f hf
  have h3 := e f hf
  rw [Bool.or_eq_true] at h3
  rcases h3 with h3 | h3
  · have h4 := lowOk_ok h as f h3
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact h4
  unfold factOk at h3
  split at h3
  · cases h3
  · rename_i L hL
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    have h4 := bnd_has (M := M) (w := f.w) h L
    have h5 : Agree as.length (envOf (argVals ρ as)) (envOf (argVals ρ as)) := Agree.refl _ _
    rw [← sub_ok h h5 hL] at h4
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.le_trans h3.1 h4.1, Nat.le_trans h4.2 h3.2⟩

theorem noteOk_ok {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) (c : Note) (e : noteOk M A c = true) : c.ok ρ = true := by
  cases c with
  | div w b =>
    have := (ar_has (M := M) h b w fun r => decide (1 ≤ r.1)).1
    rw [noteOk, decide_eq_true_eq] at e
    simp only [Note.ok, bne_iff_ne]
    omega
  | sdiv w a b =>
    have ha := ar_has (M := M) h a w fun r => decide (r.2 < 2 ^ (w.bits - 1)) || decide (2 ^ (w.bits - 1) < r.1)
    have hb := ar_has (M := M) h b w fun r => decide (r.2 < 2 ^ w.bits - 1)
    have hne {x : E} {k : Nat} (hk : k < 2 ^ w.bits)
        (hl : (match (ae M A x w).l with | some L => decide (1 ≤ (bnd M A w ((L.sub (.num k)).norm w)).1) | none => false) = true) :
        (x.ev ρ w).toNat ≠ k := by
      intro eq
      split at hl
      · rename_i L hL
        rw [decide_eq_true_eq] at hl
        have hb' := (bnd_has (M := M) (w := w) h ((L.sub (.num k)).norm w)).1
        rw [nat_norm, Lin.val_sub, Lin.val_num, nat_sub, ← lin_nat (ae_on M h x w) L hL, nat_ofNat, eq,
          Nat.mod_eq_of_lt hk, Nat.sub_add_cancel (Nat.le_of_lt hk), Nat.mod_self] at hb'
        omega
      · cases hl
    unfold noteOk at e
    dsimp only at e
    simp only [Bool.or_eq_true, decide_eq_true_eq] at e
    simp only [Note.ok, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    rcases e with (((e | e) | e) | e) | e
    · exact .inr (by have := hb.2; omega)
    · exact .inl (by have := ha.2; omega)
    · exact .inl (by have := ha.1; omega)
    · exact .inl (hne (Nat.pow_lt_pow_right (by decide) (by cases w <;> decide)) e)
    · exact .inr (hne (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) e)
  | shift w b =>
    have := (ar_has (M := M) h b w fun r => decide (r.2 < w.bits)).2
    rw [noteOk, decide_eq_true_eq] at e
    simp only [Note.ok, decide_eq_true_eq]
    omega
  | cross o lo hi | near o lo hi =>
    have := ar_has (M := M) h o .x fun r => decide (lo ≤ r.1) && decide (r.2 < hi)
    unfold noteOk at e
    dsimp only at e
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at e
    simp only [Note.ok, Bool.and_eq_true, decide_eq_true_eq]
    have h3 := this.1; have h4 := this.2
    omega
  | wrap o w a b => rfl
  | args as rs =>
    rw [noteOk, Bool.and_eq_true] at e
    show meets (argVals ρ as) rs = true
    rw [meets, bounds_in h as rs.rs e.1, held_ok h as rs.fs e.2]
    rfl

def upOk (M : List Nat) (A : Abs) (av : List Arg) (p : Nat × Lin) : Bool :=
  match p.2.sub? .x av with
  | none => false
  | some L =>
    let r := bnd M A .x L
    (if p.1 < 2 ^ 64 then decide (r.2 < 2 ^ 20) && covers A.z (p.1, p.1) r.2
      else decide (p.1 - 2 ^ 64 ≤ r.1) || (decide (p.1 - 2 ^ 64 < 2 ^ 20) && covers A.z (r.1, r.1) (p.1 - 2 ^ 64 - r.1))) ||
      A.up.any fun q => decide (q.1 = p.1) && decide (q.2.norm .x = L)

def grow (M : List Nat) (A : Abs) (l : Option Lin) (n : Nat) : List (Nat × Lin) :=
  match l with
  | none => []
  | some o => A.up.filterMap fun p =>
    if p.1 < 2 ^ 64 then
      if ((Lin.num p.1).add p.2).norm .x = o.norm .x ∧ (bnd M A .x p.2).2 + p.1 + n < 2 ^ 64 then some (p.1, (p.2.add (.num n)).norm .x) else none
    else if (o.add (.num n)).norm .x = p.2.norm .x ∧ (bnd M A .x o).2 + n < 2 ^ 64 then some (p.1, o.norm .x) else none

def reach (M : List Nat) (A : Abs) (o : E) (r : Rng) (n : Nat) : Bool := match (ae M A o .x).l with
  | none => false
  | some O => A.up.any fun p =>
    if p.1 < 2 ^ 64 then
      decide (p.1 ≤ r.1) && (decide ((bnd M A .x p.2).2 + p.1 < 2 ^ 64) &&
        decide ((bnd M A .x ((((Lin.num p.1).add p.2).sub (O.add (.num n))).norm .x)).2 + r.2 + n < 2 ^ 64))
    else decide (r.2 + n ≤ p.1 - 2 ^ 64) && decide ((bnd M A .x ((O.sub p.2).norm .x)).2 + (bnd M A .x p.2).2 < 2 ^ 64)

def Abs.sure (M : List Nat) (A : Abs) : Nat :=
  A.up.foldr (fun p z => let r := bnd M A .x p.2
    if p.1 < 2 ^ 64 then (if r.1 < 2 ^ 20 then z ||| mask p.1 r.1 else z)
    else if r.2 < p.1 - 2 ^ 64 ∧ p.1 - 2 ^ 64 < 2 ^ 20 then z ||| mask r.2 (p.1 - 2 ^ 64 - r.2) else z) A.z

def filled (M : List Nat) (A : Abs) (r : Rng) (n : Nat) : Bool :=
  covers A.z r n || (A.up.any fun p =>
    if p.1 < 2 ^ 64 then decide (p.1 ≤ r.1) && decide (r.2 + n ≤ p.1 + (bnd M A .x p.2).1)
    else decide ((bnd M A .x p.2).2 ≤ r.1) && decide (r.2 + n ≤ p.1 - 2 ^ 64)) || (!A.up.isEmpty && covers (A.sure M) r n)

theorem sure_on {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) :
    ∀ j, (A.sure M).testBit j = true → (m (BitVec.ofNat 64 j)).isSome = true := by
  intro j
  unfold Abs.sure
  have key : ∀ l : List (Nat × Lin), (∀ p ∈ l, p ∈ A.up) →
      (l.foldr (fun p z => let r := bnd M A .x p.2
        if p.1 < 2 ^ 64 then (if r.1 < 2 ^ 20 then z ||| mask p.1 r.1 else z)
        else if r.2 < p.1 - 2 ^ 64 ∧ p.1 - 2 ^ 64 < 2 ^ 20 then z ||| mask r.2 (p.1 - 2 ^ 64 - r.2) else z) A.z).testBit j = true →
      (m (BitVec.ofNat 64 j)).isSome = true := by
    intro l
    induction l with
    | nil => exact fun _ hj => h.z j hj
    | cons p t ih =>
      intro hl hj
      have ht := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      rw [List.foldr_cons] at hj
      dsimp only at hj
      have h3 := bnd_has (M := M) (w := .x) h p.2
      have h4 := h.up p (hl p List.mem_cons_self) j
      unfold Filled at h4
      split at hj
      · rename_i hp
        rw [ite_eq_left hp] at h4
        split at hj
        · rw [Nat.testBit_or, Bool.or_eq_true] at hj
          rcases hj with hj | hj
          · exact ht hj
          · obtain ⟨h1, h2⟩ := mask_out hj
            exact h4 ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left h3.1 _)⟩
        · exact ht hj
      · rename_i hp
        rw [ite_eq_right hp] at h4
        split at hj
        · rw [Nat.testBit_or, Bool.or_eq_true] at hj
          rcases hj with hj | hj
          · exact ht hj
          · obtain ⟨h1, h2⟩ := mask_out hj
            exact h4 ⟨Nat.le_trans h3.2 h1, by omega⟩
        · exact ht hj
  exact key A.up fun _ h => h

def jumpOk (c : Cfg) (src : Rank) (A : Abs) (n h : Nat) (as : List (Width × E)) : Bool :=
  match c.ps[h]?, c.invs[h]? with
  | some ws, some I =>
    let av := as.map (argOf c.M A)
    decide (as.map Prod.fst = ws) && as.all (fun p => ebelow n p.2) && boundsOk c.M A av I.bs && I.fs.all (factOk c.M A av) &&
      (I.z &&& A.sure c.M == I.z) && I.up.all (upOk c.M A av) && (!c.term || (lexDec c.M A av src I.rank && src.length == I.rank.length))
  | _, _ => false

def Abs.writeB (M : List Nat) (A : Abs) (n : Nat) (size : Nat) (o : E) : Abs :=
  let a := ae M A o .x
  let A := { A with up := grow M A a.l n ++ A.up }
  if a.r.1 = a.r.2 ∧ a.r.2 + n ≤ size then { A with z := A.z ||| mask a.r.1 n } else A

def Abs.write (M : List Nat) (A : Abs) (w : Width) (size : Nat) (o : E) : Abs := A.writeB M (widthBytes w) size o

def has (c : Cfg) (y : Why) (pc : Nat) : Bool := c.sk.contains (code y pc)

def landing (M : List Nat) (A : Abs) (o : E) (w : Width) (size : Nat) : Rng := ar M A o .x fun r => decide (r.2 + widthBytes w ≤ size)

def landingN (M : List Nat) (A : Abs) (o : E) (h : Bool) (size : Nat) : Rng := ar M A o .x fun r => decide (r.2 + nBytes h ≤ size)

def smallE (h : Bool) : AE := ⟨none, (0, 2 ^ (8 * nBytes h) - 1)⟩

def fixedArgs (M : List Nat) (A : Abs) : List (Width × E) → Option (List Val)
  | [] => some []
  | (w, e) :: as =>
    let r := (ae M A e w).r
    if r.1 = r.2 then (fixedArgs M A as).map (Val.mk w (BitVec.ofNat w.bits r.1) :: ·) else none

def FloatsOk (C : Calls) : Prop := ∀ w j as, C.t w (j + fbase) as = fopT w (j + fbase) as

def callE (M : List Nat) (A : Abs) (w : Width) (g : Nat) (as : List (Width × E)) : AE :=
  if fbase ≤ g then
    if w = .w ∧ g = fbase + 2 then
      match fixedArgs M A as with
      | some vs => let v := (fopT w g vs).toNat; ⟨some (.num v), (v, v)⟩
      | none => ⟨none, (0, 3)⟩
    else match fixedArgs M A as with
      | some vs => let v := (fopT w g vs).toNat; ⟨some (.num v), (v, v)⟩
      | none => ⟨none, full w⟩
  else ⟨none, full w⟩

theorem fixedArgs_eq {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) : ∀ (as : List (Width × E)) (vs : List Val), fixedArgs M A as = some vs → argVals ρ as = vs
  | [], vs, e => by cases e; rfl
  | (w, e) :: as, vs, h1 => by
    unfold fixedArgs at h1
    dsimp only at h1
    split at h1
    · rename_i hr
      cases h2 : fixedArgs M A as with
      | none => rw [h2] at h1; cases h1
      | some us =>
        rw [h2] at h1
        cases h1
        have h3 := (ae_on M h e w).2
        have h4 : e.ev ρ w = BitVec.ofNat w.bits (ae M A e w).r.1 := by
          apply BitVec.eq_of_toNat_eq
          have h5 := h3.1
          have h6 := h3.2
          have h7 : (e.ev ρ w).toNat = (ae M A e w).r.1 := by omega
          rw [BitVec.toNat_ofNat, ← h7, Nat.mod_eq_of_lt (e.ev ρ w).isLt]
        show Val.mk w (e.ev ρ w) :: argVals ρ as = _
        rw [fixedArgs_eq h as us h2, h4]
    · cases h1

theorem cmpCode_le (f : Arm64.Nzcv) : (cmpCode f).toNat ≤ 3 := by
  unfold cmpCode
  split
  · decide
  · split
    · decide
    · split <;> decide

theorem num_on {ρ : Env} {w : Width} (v : BitVec w.bits) : AE.on ρ w ⟨some (.num v.toNat), (v.toNat, v.toNat)⟩ v := by
  refine ⟨fun L hL => ?_, Nat.le_refl _, Nat.le_refl _⟩
  cases hL
  rw [Lin.val_num, of64_lit, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem callE_on {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} {C : Calls} (h : A.on ρ m) (hC : FloatsOk C) (w : Width) (g : Nat) (as : List (Width × E)) (ρ' : Env) :
    (callE M A w g as).on ρ' w (C.t w g (argVals ρ as)) := by
  unfold callE
  split
  · rename_i hg
    have h1 : C.t w g (argVals ρ as) = fopT w g (argVals ρ as) := by
      have := hC w (g - fbase) (argVals ρ as)
      rwa [Nat.sub_add_cancel hg] at this
    rw [h1]
    split
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      split
      · rename_i vs hv
        rw [fixedArgs_eq h as vs hv]
        exact num_on _
      · exact ⟨fun L e => (by cases e), Nat.zero_le _, cmpCode_le _⟩
    · split
      · rename_i vs hv
        rw [fixedArgs_eq h as vs hv]
        exact num_on _
      · exact ⟨fun L e => (by cases e), full_lt (BitVec.isLt _)⟩
  · exact ⟨fun L e => (by cases e), full_lt (BitVec.isLt _)⟩

theorem Good.float {M : List Nat} {A : Abs} {ρ : Env} {n : Nat} {m : Mem} {C : Calls} (h : Good n A ρ m) (hC : FloatsOk C) (w : Width) (g : Nat) (as : List (Width × E)) :
    Good (n + 1) (A.push n w (callE M A w g as)) (ρ.set n (Val.mk w (C.t w g (argVals ρ as)))) m := by
  intro ρ' hρ
  obtain ⟨h1, h2⟩ := Agree.set hρ
  exact push_on (h ρ' h1) (callE_on h.here hC w g as ρ') h2

theorem Good.small {A : Abs} {ρ : Env} {n : Nat} {m : Mem} (g : Good n A ρ m) {h : Bool} {v : BitVec 32} (e : v.toNat < 2 ^ (8 * nBytes h)) :
    Good (n + 1) (A.push n .w (smallE h)) (ρ.set n (Val.mk .w v)) m := by
  intro ρ' hρ
  obtain ⟨h1, h2⟩ := Agree.set hρ
  exact push_on (g ρ' h1) ⟨fun L e => (by cases e), Nat.zero_le _, Nat.le_sub_one_of_lt e⟩ h2

def go (c : Cfg) (src : Rank) : Abs → Nat → Q → Bool
  | _, _, .ret _ => true
  | A, n, .bind w r k => rbelow n r && go c src (A.bind c.M n w r) (n + 1) k
  | A, n, .ite g t f => cbelow n g &&
    ((match grasp c.M A g true with | some A => go c src A n t | none => true) &&
      (match grasp c.M A g false with | some A => go c src A n f | none => true))
  | A, n, .jump h as => jumpOk c src A n h as
  | A, n, .callT w g as k => go c src (A.push n w (callE c.M A w g as)) (n + 1) k
  | A, n, .callP pc w g as k => (has c .callee pc || decide (c.cs[g]? = some (some (as.map Prod.fst, w)))) &&
    go c src (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .load pc w size o k =>
    let r := landing c.M A o w size
    ((decide (r.2 + widthBytes w ≤ size) || has c .wild pc) &&
      (has c .raw pc || decide (size < r.1 + widthBytes w) || (decide (size < 2 ^ 20) && filled c.M A (r.1, min r.2 (size - widthBytes w)) (widthBytes w)) || reach c.M A o r (widthBytes w))) &&
      go c src (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .store pc w size o _ k =>
    (decide ((landing c.M A o w size).2 + widthBytes w ≤ size) || has c .wild pc) && ebelow n o && go c src (A.write c.M w size o) n k
  | A, n, .loadN pc h size o k =>
    let r := landingN c.M A o h size
    ((decide (r.2 + nBytes h ≤ size) || has c .wild pc) &&
      (has c .raw pc || decide (size < r.1 + nBytes h) || (decide (size < 2 ^ 20) && filled c.M A (r.1, min r.2 (size - nBytes h)) (nBytes h)) || reach c.M A o r (nBytes h))) &&
      go c src (A.push n .w (smallE h)) (n + 1) k
  | A, n, .storeN pc h size o _ k =>
    (decide ((landingN c.M A o h size).2 + nBytes h ≤ size) || has c .wild pc) && ebelow n o && go c src (A.writeB c.M (nBytes h) size o) n k
  | A, n, .note pc t k => (noteOk c.M A t || has c t.why pc) && go c src A n k

def Fin {rw : Width} (sk : Nat → Bool) (x : Out rw) : Prop :=
  (∃ r, x = .ok r) ∨ ∃ y pc, x = .error (.at y pc) ∧ sk (code y pc) = true ∧ y.num < 3

def Next (c : Cfg) (R : List Nat) (h : Nat) (as : List Val) (m : Mem) : Prop :=
  ∃ ws I, c.ps[h]? = some ws ∧ c.invs[h]? = some I ∧ InvOk ws I as m ∧
    (c.term = true → lexlt (rk (envOf as) I.rank) R ∧ I.rank.length = R.length)

variable {c : Cfg} {src : Rank} {R : List Nat} {C : Calls}

theorem seat_on {A : Abs} {ρ ρ' : Env} {m : Mem} (h : A.on ρ m) : ∀ (as : List (Width × E)) (bs : List Rng) (i : Nat),
    boundsOk c.M A (as.map (argOf c.M A)) bs = true → (∀ j p, as[j]? = some p → sig ρ' (i + j) = zx p.1 (p.2.ev ρ p.1)) →
    ∀ q ∈ seat (as.map Prod.fst) bs i, q.2.on ρ' q.1
  | [], _, _, _, _, q, hq => by cases hq
  | (w, e) :: as, bs, i, hb, hs, q, hq => by
    simp only [List.map_cons, boundsOk, argOf, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    have h4 : sig ρ' i = zx w (e.ev ρ w) := by have := hs 0 _ rfl; rwa [Nat.add_zero] at this
    rcases List.mem_cons.1 hq with rfl | hq
    · refine ⟨?_, ?_⟩
      · show sig ρ' i = zx w (of64 w ((Lin.atom i).val (sig ρ')))
        rw [Lin.val_atom, h4, of64_zx]
      · show Rng.has (bs.headD (full w)) (sig ρ' i).toNat
        rw [h4, zx_toNat]
        have h5 := ae_on c.M h e w
        have h6 : Rng.has (match (ae c.M A e w).l with
            | some L => meet (ae c.M A e w).r (bnd c.M A w L)
            | none => (ae c.M A e w).r) (e.ev ρ w).toNat := by
          split
          · rename_i L hL
            refine meet_has h5.2 ?_
            have h7 := bnd_has (M := c.M) (w := w) h L
            rwa [← lin_nat h5 L hL] at h7
          · exact h5.2
        exact ⟨Nat.le_trans h1 h6.1, Nat.le_trans h6.2 h2⟩
    · refine seat_on h as bs.tail (i + 1) h3 (fun j p hj => ?_) q hq
      have := hs (j + 1) p hj
      rwa [show i + (j + 1) = i + 1 + j by omega] at this

theorem upOk_ok {M : List Nat} {A : Abs} {ρ ρ' : Env} {m : Mem} {as : List (Width × E)} {p : Nat × Lin} (h : A.on ρ m)
    (hρ : Agree as.length ρ' (envOf (argVals ρ as))) (e : upOk M A (as.map (argOf M A)) p = true) :
    ∀ j, Filled (sig ρ') p j → (m (BitVec.ofNat 64 j)).isSome = true := by
  intro j hj
  unfold upOk at e
  split at e
  · cases e
  · rename_i L hL
    unfold Filled at hj
    rw [sub_ok h hρ hL] at hj
    have h3 := bnd_has (M := M) (w := .x) h L
    dsimp only at e
    rw [Bool.or_eq_true] at e
    rcases e with e | e
    · split at e
      · rename_i hp
        rw [ite_eq_left hp] at hj
        rw [Bool.and_eq_true] at e
        exact h.z j (covers_ok (r := (p.1, p.1)) e.2 hj.1 (Nat.lt_of_lt_of_le hj.2 (Nat.add_le_add_left h3.2 _)) (Nat.le_refl _))
      · rename_i hp
        rw [ite_eq_right hp] at hj
        have h4 := h3.1
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at e
        rcases e with e | e
        · omega
        · exact h.z j (covers_ok (r := ((bnd M A .x L).1, (bnd M A .x L).1)) e.2 (Nat.le_trans h4 hj.1) (by show j < (bnd M A .x L).1 + _; omega) (Nat.le_refl _))
    · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at e
      obtain ⟨q, hq, e1, e2⟩ := e
      refine h.up q hq j ?_
      unfold Filled
      rw [← e2, nat_norm] at hj
      rw [e1]
      exact hj

theorem grow_on {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) {o : E} {n : Nat} (hn : n ≤ 8) (v : BitVec 64) {p : Nat × Lin}
    (hp : p ∈ grow M A (ae M A o .x).l n) {j : Nat} (hj : Filled (sig ρ) p j) : (wr m (o.ev ρ .x) n v (BitVec.ofNat 64 j)).isSome = true := by
  have keep : ∀ j, (m (BitVec.ofNat 64 j)).isSome = true → (wr m (o.ev ρ .x) n v (BitVec.ofNat 64 j)).isSome = true :=
    fun j hj => isSome_wr _ _ _ _ _ hj
  have h4 := ae_on M h o .x
  unfold grow at hp
  split at hp
  · cases hp
  · rename_i L hL
    have e3 : @BitVec.toNat 64 (o.ev ρ .x) = nat .x (L.val (sig ρ)) := congrArg BitVec.toNat (h4.1 L hL)
    rw [List.mem_filterMap] at hp
    obtain ⟨q, hq, e⟩ := hp
    have hu := h.up q hq j
    unfold Filled at hu hj
    split at e
    · rename_i hp1
      rw [ite_eq_left hp1] at hu
      split at e
      · rename_i hc
        obtain ⟨c1, c2⟩ := hc
        cases e
        rw [ite_eq_left hp1] at hj
        have b1 := (bnd_has (M := M) (w := .x) h q.2).2
        have e1 : @BitVec.toNat 64 (o.ev ρ .x) = q.1 + nat .x (q.2.val (sig ρ)) := by
          have e2 : nat .x (L.val (sig ρ)) = nat .x (((Lin.num q.1).add q.2).val (sig ρ)) := by
            rw [← nat_norm _ .x L, ← c1, nat_norm]
          rw [Lin.val_add, Lin.val_num, nat_add, nat_ofNat] at e2
          rw [e3, e2]
          simp only [Width.bits]
          omega
        have e4 : nat .x (((q.2.add (.num n)).norm .x).val (sig ρ)) = nat .x (q.2.val (sig ρ)) + n := by
          rw [nat_norm, Lin.val_add, Lin.val_num, nat_add, nat_ofNat]
          simp only [Width.bits]
          omega
        obtain ⟨h1, h2⟩ := hj
        have h1 : q.1 ≤ j := h1
        have h2 : j < q.1 + nat .x (((q.2.add (.num n)).norm .x).val (sig ρ)) := h2
        rw [e4] at h2
        by_cases hj : j < q.1 + nat .x (q.2.val (sig ρ))
        · exact keep j (hu ⟨h1, hj⟩)
        · exact wr_in _ _ _ (by omega) (by omega) hn
      · cases e
    · rename_i hp1
      rw [ite_eq_right hp1] at hu
      split at e
      · rename_i hc
        obtain ⟨c1, c2⟩ := hc
        cases e
        rw [ite_eq_right hp1] at hj
        have b1 := (bnd_has (M := M) (w := .x) h L).2
        obtain ⟨h1, h2⟩ := hj
        have h1 : nat .x ((L.norm .x).val (sig ρ)) ≤ j := h1
        have h2 : j < q.1 - 2 ^ 64 := h2
        rw [nat_norm] at h1
        have e4 : nat .x (q.2.val (sig ρ)) = nat .x (L.val (sig ρ)) + n := by
          rw [← nat_norm _ .x q.2, ← c1, nat_norm, Lin.val_add, Lin.val_num, nat_add, nat_ofNat]
          simp only [Width.bits]
          omega
        by_cases hj : nat .x (q.2.val (sig ρ)) ≤ j
        · exact keep j (hu ⟨hj, h2⟩)
        · exact wr_in _ _ _ (by omega) (by omega) hn
      · cases e

theorem writeB_on {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) {n : Nat} (h10 : n ≤ 8) (size : Nat) (o : E) (v : BitVec 64) :
    (A.writeB M n size o).on ρ (wr m (o.ev ρ .x) n v) := by
  have keep : ∀ j, (m (BitVec.ofNat 64 j)).isSome = true → (wr m (o.ev ρ .x) n v (BitVec.ofNat 64 j)).isSome = true :=
    fun j hj => isSome_wr _ _ _ _ _ hj
  have h4 := ae_on M h o .x
  have h5 : (ae M A o .x).r.1 ≤ @BitVec.toNat 64 (o.ev ρ .x) := h4.2.1
  have h6 : @BitVec.toNat 64 (o.ev ρ .x) ≤ (ae M A o .x).r.2 := h4.2.2
  have hup : ∀ p ∈ grow M A (ae M A o .x).l n ++ A.up, ∀ j, Filled (sig ρ) p j →
      (wr m (o.ev ρ .x) n v (BitVec.ofNat 64 j)).isSome = true := by
    intro p hp j hj
    rcases List.mem_append.1 hp with hp | hp
    · exact grow_on h h10 v hp hj
    · exact keep j (h.up p hp j hj)
  unfold Abs.writeB
  dsimp only
  split
  · rename_i hc
    refine ⟨h.vs, h.fs, fun j hj => ?_, h.ds, hup, h.lt, h.le, h.bit⟩
    have hj : (A.z ||| mask _ _).testBit j = true := hj
    rw [Nat.testBit_or, Bool.or_eq_true] at hj
    rcases hj with hj | hj
    · exact keep j (h.z j hj)
    · obtain ⟨h2, h3⟩ := mask_out hj
      exact wr_in _ _ _ (by omega) (by omega) h10
  · exact ⟨h.vs, h.fs, fun j hj => keep j (h.z j hj), h.ds, hup, h.lt, h.le, h.bit⟩

theorem write_on {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) (w : Width) (size : Nat) (o : E) (v : BitVec 64) :
    (A.write M w size o).on ρ (wr m (o.ev ρ .x) (bytesOf w) v) := by
  rw [show bytesOf w = widthBytes w by cases w <;> rfl]
  exact writeB_on h (by cases w <;> decide) size o v

theorem filled_ok {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) {r : Rng} {n j : Nat} (e : filled M A r n = true)
    (h1 : r.1 ≤ j) (h2 : j < r.2 + n) (h3 : r.1 ≤ r.2) : (m (BitVec.ofNat 64 j)).isSome = true := by
  unfold filled at e
  rw [Bool.or_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at e
  rcases e with (e | ⟨p, hp, e⟩) | ⟨_, e⟩
  · exact h.z j (covers_ok e h1 h2 h3)
  rotate_left
  · exact sure_on h j (covers_ok e h1 h2 h3)
  · have h4 := bnd_has (M := M) (w := .x) h p.2
    have hu := h.up p hp j
    obtain ⟨h5, h6⟩ := h4
    unfold Filled at hu
    split at e
    · rename_i hp1
      rw [ite_eq_left hp1] at hu
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at e
      exact hu ⟨by omega, by omega⟩
    · rename_i hp1
      rw [ite_eq_right hp1] at hu
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at e
      exact hu ⟨by omega, by omega⟩

theorem reach_ok {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) {o : E} {r : Rng} {n j : Nat} (e : reach M A o r n = true)
    (hr : Rng.has r (o.ev ρ .x).toNat) (h1 : @BitVec.toNat 64 (o.ev ρ .x) ≤ j) (h2 : j < @BitVec.toNat 64 (o.ev ρ .x) + n) :
    (m (BitVec.ofNat 64 j)).isSome = true := by
  unfold reach at e
  split at e
  · cases e
  · rename_i O hO
    have e3 : @BitVec.toNat 64 (o.ev ρ .x) = nat .x (O.val (sig ρ)) := congrArg BitVec.toNat ((ae_on M h o .x).1 O hO)
    have r1 : r.1 ≤ @BitVec.toNat 64 (o.ev ρ .x) := hr.1
    have r2 : @BitVec.toNat 64 (o.ev ρ .x) ≤ r.2 := hr.2
    rw [List.any_eq_true] at e
    obtain ⟨p, hp, e⟩ := e
    have hu := h.up p hp j
    have b1 := (bnd_has (M := M) (w := .x) h p.2).2
    unfold Filled at hu
    split at e
    · rename_i hp1
      rw [ite_eq_left hp1] at hu
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at e
      obtain ⟨c1, c2, c3⟩ := e
      have b2 := (bnd_has (M := M) (w := .x) h ((((Lin.num p.1).add p.2).sub (O.add (.num n))).norm .x)).2
      rw [nat_norm] at b2
      have h5 : nat .x (((Lin.num p.1).add p.2).val (sig ρ)) =
          (nat .x ((((Lin.num p.1).add p.2).sub (O.add (.num n))).val (sig ρ)) + nat .x ((O.add (.num n)).val (sig ρ))) % 2 ^ Width.x.bits := by
        rw [← nat_add, Lin.val_sub, BitVec.sub_add_cancel]
      rw [Lin.val_add _ (Lin.num p.1) p.2, Lin.val_num, nat_add, nat_ofNat, Lin.val_add _ O, Lin.val_num, nat_add _ (O.val _), nat_ofNat] at h5
      simp only [Width.bits] at h5
      exact hu ⟨by omega, by omega⟩
    · rename_i hp1
      rw [ite_eq_right hp1] at hu
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at e
      obtain ⟨c1, c2⟩ := e
      have b2 := (bnd_has (M := M) (w := .x) h ((O.sub p.2).norm .x)).2
      rw [nat_norm] at b2
      have h5 : nat .x (O.val (sig ρ)) = (nat .x ((O.sub p.2).val (sig ρ)) + nat .x (p.2.val (sig ρ))) % 2 ^ Width.x.bits := by
        rw [← nat_add, Lin.val_sub, BitVec.sub_add_cancel]
      simp only [Width.bits] at h5
      exact hu ⟨by omega, by omega⟩

theorem jump_next {A : Abs} {n h : Nat} {as : List (Width × E)} {ρ : Env} {m : Mem} (hg : Good n A ρ m) (hr : rk ρ src = R)
    (e : jumpOk c src A n h as = true) : Next c R h (argVals ρ as) m := by
  unfold jumpOk at e
  split at e
  · rename_i ws I h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at e
    obtain ⟨⟨⟨⟨⟨⟨e1, _⟩, e3⟩, e4⟩, e5⟩, e7⟩, e6⟩ := e
    have hA := hg.here
    have hlen : (argVals ρ as).length = as.length := by simp [argVals]
    refine ⟨ws, I, h1, h2, ⟨by rw [argVals_wd]; exact e1, fun ρ' hρ => ?_⟩, fun ht => ?_⟩
    · rw [hlen] at hρ
      have hfs : ∀ f ∈ I.fs, f.on (sig ρ') := by
        intro f hf
        have h3 := e4 f hf
        unfold factOk at h3
        split at h3
        · cases h3
        · rename_i L hL
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
          have h4 := bnd_has (M := c.M) (w := f.w) hA L
          rw [← sub_ok hA hρ hL] at h4
          exact ⟨Nat.le_trans h3.1 h4.1, Nat.le_trans h4.2 h3.2⟩
      refine ⟨fun q hq => ?_, hfs, fun j hj => ?_, fun q hq => (by cases hq), fun q hq j hj => ?_, fun q hq => (by cases hq), fun q hq => (by cases hq), grains_on hfs⟩
      · rw [open_, ← e1] at hq
        refine seat_on hA as I.bs 0 e3 (fun j p hj => ?_) q hq
        obtain ⟨p', h3, _, h4⟩ := arg_at (M := c.M) (A := A) hρ (j := j) (a := argOf c.M A p) (by rw [List.getElem?_map, hj]; rfl)
        rw [hj] at h3
        cases h3
        rw [Nat.zero_add]
        exact h4
      · refine sure_on (M := c.M) hA j ?_
        have hj : I.z.testBit j = true := hj
        rw [← e5, Nat.testBit_and, Bool.and_eq_true] at hj
        exact hj.2
      · exact upOk_ok hA hρ (e7 q hq) j hj
    · rw [ht] at e6
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at e6
      refine ⟨?_, ?_⟩
      · rw [← hr]
        exact lexDec_ok hA (hlen ▸ Agree.refl _ _) _ _ e6.1
      · rw [← hr, ← e6.2]; simp [rk]
  · cases e

def CallsOk (c : Cfg) (C : Calls) : Prop :=
  FloatsOk C ∧ ∀ g ws w, c.cs[g]? = some (some (ws, w)) → ∀ as, as.map Val.wd = ws → ∃ v, C.p w g as = some v

theorem go_ok {rw : Width} (hC : CallsOk c C) (q : Q) : ∀ (A : Abs) (n : Nat) (ρ : Env) (m : Mem), go c src A n q = true → Good n A ρ m →
    (∀ ρ', Agree n ρ' ρ → rk ρ' src = R) →
    (∃ x, Fin c.sk.contains x ∧ ∀ F, q.run (rw := rw) c.sk.contains C F n ρ m = x) ∨
      ∃ h as' m', Next c R h as' m' ∧ ∀ F, q.run (rw := rw) c.sk.contains C F n ρ m = F h as' m' := by
  have step {n : Nat} {ρ : Env} {v : Val} (hr : ∀ ρ', Agree n ρ' ρ → rk ρ' src = R) : ∀ ρ', Agree (n + 1) ρ' (ρ.set n v) → rk ρ' src = R :=
    fun ρ' hρ => hr ρ' (Agree.set hρ).1
  induction q with
  | ret e => exact fun A n ρ m _ _ _ => .inl ⟨_, .inl ⟨_, rfl⟩, fun _ => rfl⟩
  | bind w r k ih =>
    intro A n ρ m e hg hr
    simp only [go, Bool.and_eq_true] at e
    exact ih _ _ _ _ e.2 (hg.bind e.1 w) (step hr)
  | ite g t f iht ihf =>
    intro A n ρ m e hg hr
    simp only [go, Bool.and_eq_true] at e
    obtain ⟨e1, e2, e3⟩ := e
    simp only [Q.run]
    cases hc : g.ev ρ with
    | true =>
      obtain ⟨A', h1, h2⟩ := hg.grasp (M := c.M) e1 hc
      rw [h1] at e2
      simp only [ite_true]
      exact iht _ _ _ _ e2 h2 hr
    | false =>
      obtain ⟨A', h1, h2⟩ := hg.grasp (M := c.M) e1 hc
      rw [h1] at e3
      simp only [Bool.false_eq_true, ite_false]
      exact ihf _ _ _ _ e3 h2 hr
  | jump h as =>
    intro A n ρ m e hg hr
    exact .inr ⟨h, _, m, jump_next hg (hr ρ (Agree.refl _ _)) e, fun _ => rfl⟩
  | callT w g as k ih =>
    intro A n ρ m e hg hr
    exact ih _ _ _ _ e (hg.float hC.1 w g as) (step hr)
  | callP pc w g as k ih =>
    intro A n ρ m e hg hr
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    simp only [Q.run]
    cases hv : C.p w g (argVals ρ as) with
    | some v => exact ih _ _ _ _ e.2 (hg.any w v) (step hr)
    | none =>
      rcases e.1 with e1 | e1
      · exact .inl ⟨_, .inr ⟨_, _, rfl, e1, by decide⟩, fun _ => rfl⟩
      · obtain ⟨v, h⟩ := hC.2 g _ _ e1 (argVals ρ as) (argVals_wd _ _)
        rw [hv] at h; cases h
  | load pc w size o k ih =>
    intro A n ρ m e hg hr
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    simp only [Q.run]
    have h1 : Rng.has (landing c.M A o w size) (o.ev ρ .x).toNat := ar_has hg.here o .x _
    cases hv : ldW m (o.ev ρ .x) w with
    | some v => exact ih _ _ _ _ e.2 (hg.any w v) (step hr)
    | none =>
      obtain ⟨⟨e1, e2⟩, _⟩ := e
      have h4 : (landing c.M A o w size).1 ≤ @BitVec.toNat 64 (o.ev ρ .x) := h1.1
      have h5 : @BitVec.toNat 64 (o.ev ρ .x) ≤ (landing c.M A o w size).2 := h1.2
      refine .inl ⟨_, .inr ⟨_, _, rfl, ?_, by unfold missed; split <;> decide⟩, fun _ => rfl⟩
      unfold missed
      split
      · rename_i h2
        have h2 : @BitVec.toNat 64 (o.ev ρ .x) + widthBytes w ≤ size := h2
        rcases e2 with ((e2 | e2) | e2) | e2
        · exact e2
        · omega
        rotate_left
        · exfalso
          obtain ⟨v, h⟩ := ldW_some (m := m) (o := o.ev ρ .x) (w := w) fun i hi => by
            refine Eq.mpr (congrArg (fun x => (m x).isSome = true) (at_off (o.ev ρ .x) i)) ?_
            exact reach_ok hg.here e2 h1 (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)
          rw [hv] at h; cases h
        · exfalso
          obtain ⟨v, h⟩ := ldW_some (m := m) (o := o.ev ρ .x) (w := w) fun i hi => by
            refine Eq.mpr (congrArg (fun x => (m x).isSome = true) (at_off (o.ev ρ .x) i)) ?_
            refine filled_ok hg.here e2.2 ?_ ?_ ?_
            · show (landing c.M A o w size).1 ≤ _; omega
            · show _ < min _ _ + _; omega
            · show (landing c.M A o w size).1 ≤ min _ _; omega
          rw [hv] at h; cases h
      · rename_i h2
        have h2 : ¬ @BitVec.toNat 64 (o.ev ρ .x) + widthBytes w ≤ size := h2
        rcases e1 with e1 | e1
        · omega
        · exact e1
  | store pc w size o v k ih =>
    intro A n ρ m e hg hr
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    simp only [Q.run]
    cases hv : stW size m (o.ev ρ .x) w (v.ev ρ w) with
    | none =>
      rcases e.1.1 with e1 | e1
      · have h1 : (o.ev ρ .x).toNat ≤ (landing c.M A o w size).2 := (ar_has hg.here o .x _).2
        obtain ⟨m', h⟩ := stW_some (size := size) (m := m) (o := o.ev ρ .x) (v.ev ρ w) (Nat.le_trans (Nat.add_le_add_right h1 _) e1)
        rw [hv] at h; cases h
      · exact .inl ⟨_, .inr ⟨_, _, rfl, e1, by decide⟩, fun _ => rfl⟩
    | some m' =>
      obtain ⟨_, rfl⟩ := st_wr w size m m' _ _ hv
      exact ih _ _ _ _ e.2 (fun ρ' hρ => (ev_agree hρ o e.1.2 .x) ▸ write_on (hg ρ' hρ) w size o _) hr
  | loadN pc hf size o k ih =>
    intro A n ρ m e hg hr
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    simp only [Q.run]
    have h1 : Rng.has (landingN c.M A o hf size) (o.ev ρ .x).toNat := ar_has hg.here o .x _
    cases hv : ldN m (o.ev ρ .x) hf with
    | some v => exact ih _ _ _ _ e.2 (hg.small (ldN_lt hv)) (step hr)
    | none =>
      obtain ⟨⟨e1, e2⟩, _⟩ := e
      have h4 : (landingN c.M A o hf size).1 ≤ @BitVec.toNat 64 (o.ev ρ .x) := h1.1
      have h5 : @BitVec.toNat 64 (o.ev ρ .x) ≤ (landingN c.M A o hf size).2 := h1.2
      refine .inl ⟨_, .inr ⟨_, _, rfl, ?_, by unfold missedN; split <;> decide⟩, fun _ => rfl⟩
      unfold missedN
      split
      · rename_i h2
        have h2 : @BitVec.toNat 64 (o.ev ρ .x) + nBytes hf ≤ size := h2
        rcases e2 with ((e2 | e2) | e2) | e2
        · exact e2
        · omega
        rotate_left
        · exfalso
          obtain ⟨v, h⟩ := ldN_some (m := m) (o := o.ev ρ .x) (h := hf) fun i hi => by
            refine Eq.mpr (congrArg (fun x => (m x).isSome = true) (at_off (o.ev ρ .x) i)) ?_
            exact reach_ok hg.here e2 h1 (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)
          rw [hv] at h; cases h
        · exfalso
          obtain ⟨v, h⟩ := ldN_some (m := m) (o := o.ev ρ .x) (h := hf) fun i hi => by
            refine Eq.mpr (congrArg (fun x => (m x).isSome = true) (at_off (o.ev ρ .x) i)) ?_
            refine filled_ok hg.here e2.2 ?_ ?_ ?_
            · show (landingN c.M A o hf size).1 ≤ _; omega
            · show _ < min _ _ + _; omega
            · show (landingN c.M A o hf size).1 ≤ min _ _; omega
          rw [hv] at h; cases h
      · rename_i h2
        have h2 : ¬ @BitVec.toNat 64 (o.ev ρ .x) + nBytes hf ≤ size := h2
        rcases e1 with e1 | e1
        · omega
        · exact e1
  | storeN pc hf size o v k ih =>
    intro A n ρ m e hg hr
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    simp only [Q.run]
    cases hv : stN size m (o.ev ρ .x) hf (v.ev ρ .w) with
    | none =>
      rcases e.1.1 with e1 | e1
      · have h1 : (o.ev ρ .x).toNat ≤ (landingN c.M A o hf size).2 := (ar_has hg.here o .x _).2
        obtain ⟨m', h⟩ := stN_some (size := size) (m := m) (o := o.ev ρ .x) (h := hf) (v.ev ρ .w) (Nat.le_trans (Nat.add_le_add_right h1 _) e1)
        rw [hv] at h; cases h
      · exact .inl ⟨_, .inr ⟨_, _, rfl, e1, by decide⟩, fun _ => rfl⟩
    | some m' =>
      obtain ⟨_, rfl⟩ := stN_wr size m m' _ hf _ hv
      exact ih _ _ _ _ e.2 (fun ρ' hρ => (ev_agree hρ o e.1.2 .x) ▸ writeB_on (hg ρ' hρ) (Nat.le_trans (n_pos hf).2 (by decide)) size o _) hr
  | note pc t k ih =>
    intro A n ρ m e hg hr
    simp only [go, Bool.and_eq_true, Bool.or_eq_true] at e
    simp only [Q.run]
    cases hv : (t.ok ρ || c.sk.contains (code t.why pc)) with
    | true => simp only [ite_true]; exact ih _ _ _ _ e.2 hg hr
    | false =>
      exfalso
      rw [Bool.or_eq_false_iff] at hv
      rcases e.1 with e1 | e1
      · rw [noteOk_ok hg.here t e1] at hv; cases hv.1
      · rw [show c.sk.contains (code t.why pc) = true from e1] at hv; cases hv.2

def rankBelow (n : Nat) (r : Rank) : Bool := r.all fun p => p.2.l.all fun q => decide (q.1 < n)

def headOk (c : Cfg) (h : Nat) (q : Q) : Bool :=
  match c.ps[h]?, c.invs[h]? with
  | some ws, some I => rankBelow ws.length I.rank && go c I.rank (open_ ws I) ws.length q
  | _, _ => false

def free (ws : List Width) (bs : List Rng) (pre : List Rng := []) : Bool :=
  match ws, bs with
  | [], _ => true
  | w :: ws, b :: bs => let p := pre.headD (full w); decide (b.1 ≤ p.1) && decide (min p.2 (2 ^ w.bits - 1) ≤ b.2) && free ws bs pre.tail
  | _ :: ws, [] => free ws [] pre.tail

def passes (c : Cfg) (qs : List Q) (pre : Ask := {}) : Bool :=
  decide (0 < c.ps.length) && (List.range c.ps.length).all (fun h => headOk c h (split c (body qs h))) &&
  match c.ps[0]?, c.invs[0]? with
  | some ws, some I => free ws I.bs pre.rs && I.fs.all (fun f => pre.fs.contains f && rankBelow ws.length [(f.w, f.l)]) && decide (I.z = 0 ∧ I.up = [])
  | _, _ => false

theorem rk_agree {n : Nat} {ρ ρ' : Env} (h : Agree n ρ' ρ) : ∀ (r : Rank), rankBelow n r = true → rk ρ' r = rk ρ r
  | [], _ => rfl
  | (w, L) :: t, hb => by
    simp only [rankBelow, List.all_cons, Bool.and_eq_true] at hb
    have ih := rk_agree h t hb.2
    have hl : ∀ l : List (Nat × Nat), l.all (fun q => decide (q.1 < n)) = true → vals (sig ρ') l = vals (sig ρ) l := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons p t ih =>
        intro hl
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
        simp only [vals, ih hl.2, sig, h p.1 hl.1]
    show nat w (L.val (sig ρ')) :: rk ρ' t = nat w (L.val (sig ρ)) :: rk ρ t
    rw [ih]
    simp only [Lin.val, hl L.l hb.1]

variable {rw : Width} {qs : List Q} {pre : Ask}

theorem head_ok (hC : CallsOk c C) (hp : passes c qs pre = true) {h : Nat} {ws : List Width} {I : Inv} {as : List Val} {m : Mem}
    (h1 : c.ps[h]? = some ws) (h2 : c.invs[h]? = some I) (h3 : InvOk ws I as m) :
    (∃ x, Fin c.sk.contains x ∧ ∀ F, (body qs h).run (rw := rw) c.sk.contains C F as.length (envOf as) m = x) ∨
      ∃ h' as' m', Next c (rk (envOf as) I.rank) h' as' m' ∧
        ∀ F, (body qs h).run (rw := rw) c.sk.contains C F as.length (envOf as) m = F h' as' m' := by
  simp only [passes, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hp
  have hh : h < c.ps.length := by
    rcases Nat.lt_or_ge h c.ps.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h1; cases h1
  have h4 := hp.1.2 h hh
  unfold headOk at h4
  rw [h1, h2] at h4
  simp only [Bool.and_eq_true] at h4
  have h5 : as.length = ws.length := by rw [← h3.1, List.length_map]
  rw [← h5] at h4
  have h6 := go_ok (rw := rw) hC _ _ _ _ _ h4.2 h3.2 fun ρ' hρ => rk_agree hρ _ h4.1
  simp only [split_run] at h6
  exact h6

theorem first_ok (hp : passes c qs pre = true) {as : List Val} (hw : some (as.map Val.wd) = c.ps[0]?) (hi : meets as pre = true) :
    ∃ ws I, c.ps[0]? = some ws ∧ c.invs[0]? = some I ∧ InvOk ws I as noMem := by
  simp only [passes, Bool.and_eq_true] at hp
  simp only [meets, Bool.and_eq_true] at hi
  obtain ⟨hi, hf⟩ := hi
  have h1 := hp.2
  split at h1
  · rename_i ws I e1 e2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨h1, h2⟩, h3⟩ := h1
    rw [e1] at hw
    cases hw
    refine ⟨_, I, e1, e2, rfl, fun ρ' hρ => ?_⟩
    have hfs : ∀ f ∈ I.fs, f.on (sig ρ') := by
      intro f hm
      have h4 := List.all_eq_true.1 h2 f hm
      rw [Bool.and_eq_true] at h4
      have h5 := List.all_eq_true.1 hf f (List.contains_iff_mem.1 h4.1)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
      have h6 := rk_agree hρ _ (by rw [List.length_map] at h4; exact h4.2)
      simp only [rk, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h6
      show _ ≤ nat f.w _ ∧ nat f.w _ ≤ _
      rw [h6]
      exact h5
    refine ⟨?_, hfs, ?_, fun q hq => (by cases hq), fun q hq => ?_, fun q hq => (by cases hq), fun q hq => (by cases hq), grains_on hfs⟩
    · have key : ∀ (l : List Val) (bs pre : List Rng) (i : Nat), free (l.map Val.wd) bs pre = true → inside l pre = true → (∀ j v, l[j]? = some v → ρ' (i + j) = v) →
          ∀ q ∈ seat (l.map Val.wd) bs i, q.2.on ρ' q.1 := by
        intro l
        induction l with
        | nil => intro bs pre i _ _ _ q hq; cases hq
        | cons v t ih =>
          intro bs pre i hf hin hs q hq
          have h4 : ρ' i = v := by have := hs 0 v rfl; rwa [Nat.add_zero] at this
          have h5 : sig ρ' i = zx v.wd (of64 v.wd (sig ρ' i)) ∧ (sig ρ' i).toNat < 2 ^ v.wd.bits := by
            unfold sig
            rw [h4]
            cases v with
            | w v => exact ⟨congrArg (BitVec.setWidth 64) (of64_zx .w v).symm, by
                show (v.setWidth 64).toNat < 2 ^ 32
                rw [BitVec.toNat_setWidth]; have := v.isLt; omega⟩
            | x v => exact ⟨rfl, v.isLt⟩
          have hin' : inside t pre.tail = true := by
            cases pre with
            | nil => unfold inside; cases t <;> rfl
            | cons p ps => simp only [inside, Bool.and_eq_true] at hin; exact hin.2
          have hat : (pre.headD (full v.wd)).1 ≤ (sig ρ' i).toNat ∧ (sig ρ' i).toNat ≤ (pre.headD (full v.wd)).2 := by
            cases pre with
            | nil => exact full_lt h5.2
            | cons p ps =>
              simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at hin
              have e : sig ρ' i = v.at64 := by unfold sig; rw [h4]
              rw [e]
              exact hin.1
          have rest : free (t.map Val.wd) bs.tail pre.tail = true := by
            cases bs with
            | nil => exact hf
            | cons b bs => simp only [List.map_cons, free, Bool.and_eq_true] at hf; exact hf.2
          rcases List.mem_cons.1 hq with rfl | hq
          · refine ⟨?_, ?_⟩
            · show sig ρ' i = zx _ (of64 _ ((Lin.atom i).val (sig ρ')))
              rw [Lin.val_atom]; exact h5.1
            · show Rng.has (bs.headD (full v.wd)) (sig ρ' i).toNat
              cases bs with
              | nil => exact full_lt h5.2
              | cons b bs =>
                simp only [List.map_cons, free, Bool.and_eq_true, decide_eq_true_eq] at hf
                exact ⟨by show b.1 ≤ _; omega, by show _ ≤ b.2; omega⟩
          · refine ih _ _ (i + 1) rest hin' (fun j u hj => ?_) q hq
            have := hs (j + 1) u hj
            rwa [show i + (j + 1) = i + 1 + j by omega] at this
      refine key as I.bs pre.rs 0 h1 hi fun j v hj => ?_
      have hj' : j < as.length := by
        rcases Nat.lt_or_ge j as.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hj; cases hj
      rw [Nat.zero_add, hρ j hj']
      simp only [envOf, List.getD_eq_getElem?_getD, hj, Option.getD_some]
    · intro j hj
      have : I.z.testBit j = true := hj
      rw [h3.1, Nat.zero_testBit] at this; cases this
    · have hq : q ∈ I.up := hq
      rw [h3.2] at hq; cases hq
  · cases h1

theorem never (hC : CallsOk c C) (hp : passes c qs pre = true) (k : Nat) : ∀ {h : Nat} {ws : List Width} {I : Inv} {as : List Val} {m : Mem},
    c.ps[h]? = some ws → c.invs[h]? = some I → InvOk ws I as m →
    iterQ (rw := rw) c.sk.contains qs C k h as m = .error .fuel ∨ Fin c.sk.contains (iterQ (rw := rw) c.sk.contains qs C k h as m) := by
  induction k with
  | zero => exact fun _ _ _ => .inl rfl
  | succ k ih =>
    intro h ws I as m h1 h2 h3
    rcases head_ok (rw := rw) hC hp h1 h2 h3 with ⟨x, h4, h5⟩ | ⟨h', as', m', ⟨ws', I', h4, h5, h6, _⟩, h7⟩
    · right
      show Fin _ ((body qs h).run _ C _ _ _ _)
      rw [h5]; exact h4
    · show (body qs h).run _ C _ _ _ _ = _ ∨ Fin _ ((body qs h).run _ C _ _ _ _)
      rw [h7]
      exact ih h4 h5 h6

theorem ends (hC : CallsOk c C) (hp : passes c qs pre = true) (ht : c.term = true) (N : Nat) :
    ∀ {h : Nat} {ws : List Width} {I : Inv} {as : List Val} {m : Mem}, enc (rk (envOf as) I.rank) = N →
      c.ps[h]? = some ws → c.invs[h]? = some I → InvOk ws I as m →
      ∃ k, Fin c.sk.contains (iterQ (rw := rw) c.sk.contains qs C k h as m) := by
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro h ws I as m hN h1 h2 h3
    rcases head_ok (rw := rw) hC hp h1 h2 h3 with ⟨x, h4, h5⟩ | ⟨h', as', m', ⟨ws', I', h4, h5, h6, h7⟩, h8⟩
    · refine ⟨1, ?_⟩
      show Fin _ ((body qs h).run _ C _ _ _ _)
      rw [h5]; exact h4
    · obtain ⟨h9, h10⟩ := h7 ht
      have h11 := enc_mono (rk_lt _ _) (by rw [rk, List.length_map]; exact h10) h9
      rw [hN] at h11
      obtain ⟨k, h12⟩ := ih _ h11 rfl h4 h5 h6
      refine ⟨k + 1, ?_⟩
      show Fin _ ((body qs h).run _ C _ _ _ _)
      rw [h8]; exact h12

end A64Safe

#print axioms A64Safe.never
#print axioms A64Safe.ends
