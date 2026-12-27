import A64Safe.Go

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
  deriving DecidableEq, Repr

def seat : List Width → List Rng → Nat → List (Nat × AV)
  | [], _, _ => []
  | w :: ws, bs, i => (i, ⟨w, .atom i, bs.headD (full w)⟩) :: seat ws bs.tail (i + 1)

def open_ (ws : List Width) (I : Inv) : Abs := ⟨seat ws I.bs 0, I.fs, I.z, [], I.up, []⟩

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

def noteOk (M : List Nat) (A : Abs) : Note → Bool
  | .div w b => decide (1 ≤ (ae M A b w).r.1)
  | .sdiv w a b => decide ((ae M A b w).r.2 < 2 ^ w.bits - 1) || decide ((ae M A a w).r.2 < 2 ^ (w.bits - 1)) ||
      decide (2 ^ (w.bits - 1) < (ae M A a w).r.1)
  | .shift w b => decide ((ae M A b w).r.2 < w.bits)
  | .cross o lo hi => let r := (ae M A o .x).r; decide (lo ≤ r.1) && decide (r.2 < hi)
  | .near o lo hi => let r := (ae M A o .x).r; decide (lo ≤ r.1) && decide (r.2 < hi)
  | .wrap _ _ _ _ => true

theorem noteOk_ok {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) (c : Note) (e : noteOk M A c = true) : c.ok ρ = true := by
  cases c with
  | div w b =>
    have := (ae_on M h b w).2.1
    simp only [noteOk, decide_eq_true_eq] at e
    simp only [Note.ok, bne_iff_ne]
    omega
  | sdiv w a b =>
    have h1 := (ae_on M h a w).2
    have h2 := (ae_on M h b w).2.2
    simp only [noteOk, Bool.or_eq_true, decide_eq_true_eq] at e
    simp only [Note.ok, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    have h3 := h1.1; have h4 := h1.2
    omega
  | shift w b =>
    have := (ae_on M h b w).2.2
    simp only [noteOk, decide_eq_true_eq] at e
    simp only [Note.ok, decide_eq_true_eq]
    omega
  | cross o lo hi | near o lo hi =>
    have := (ae_on M h o .x).2
    simp only [noteOk, Bool.and_eq_true, decide_eq_true_eq] at e
    simp only [Note.ok, Bool.and_eq_true, decide_eq_true_eq]
    have h3 := this.1; have h4 := this.2
    omega
  | wrap o w a b => rfl

def boundsOk (M : List Nat) (A : Abs) : List Arg → List Rng → Bool
  | [], _ => true
  | a :: as, bs =>
    let b := bs.headD (full a.w)
    let r := match a.e.l with
      | some L => meet a.e.r (bnd M A a.w L)
      | none => a.e.r
    (decide (b.1 ≤ r.1) && decide (r.2 ≤ b.2)) && boundsOk M A as bs.tail

def factOk (M : List Nat) (A : Abs) (av : List Arg) (f : Fact) : Bool :=
  match f.l.sub? f.w av with
  | none => false
  | some L => let r := bnd M A f.w L; decide (f.lo ≤ r.1) && decide (r.2 ≤ f.hi)

def upOk (M : List Nat) (A : Abs) (av : List Arg) (p : Nat × Lin) : Bool :=
  match p.2.sub? .x av with
  | none => false
  | some L => let r := bnd M A .x L; (decide (r.2 < 2 ^ 20) && covers A.z (p.1, p.1) r.2) || A.up.any fun q => decide (q.1 = p.1) && decide (q.2.norm .x = L)

def grow (M : List Nat) (A : Abs) (l : Option Lin) (n : Nat) : List (Nat × Lin) :=
  match l with
  | none => []
  | some o => A.up.filterMap fun p =>
    if ((Lin.num p.1).add p.2).norm .x = o.norm .x ∧ (bnd M A .x p.2).2 + p.1 + n < 2 ^ 64 then some (p.1, (p.2.add (.num n)).norm .x) else none

def filled (M : List Nat) (A : Abs) (r : Rng) (n : Nat) : Bool :=
  covers A.z r n || A.up.any fun p => decide (p.1 ≤ r.1) && decide (r.2 + n ≤ p.1 + (bnd M A .x p.2).1)

def Abs.sure (M : List Nat) (A : Abs) : Nat :=
  A.up.foldr (fun p z => let r := bnd M A .x p.2; if r.1 < 2 ^ 20 then z ||| mask p.1 r.1 else z) A.z

theorem sure_on {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) :
    ∀ j, (A.sure M).testBit j = true → (m (BitVec.ofNat 64 j)).isSome = true := by
  intro j
  unfold Abs.sure
  have key : ∀ l : List (Nat × Lin), (∀ p ∈ l, p ∈ A.up) →
      (l.foldr (fun p z => let r := bnd M A .x p.2; if r.1 < 2 ^ 20 then z ||| mask p.1 r.1 else z) A.z).testBit j = true →
      (m (BitVec.ofNat 64 j)).isSome = true := by
    intro l
    induction l with
    | nil => exact fun _ hj => h.z j hj
    | cons p t ih =>
      intro hl hj
      have ht := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      rw [List.foldr_cons] at hj
      dsimp only at hj
      split at hj
      · rw [Nat.testBit_or, Bool.or_eq_true] at hj
        rcases hj with hj | hj
        · exact ht hj
        · obtain ⟨h1, h2⟩ := mask_out hj
          have h3 := (bnd_has (M := M) (w := .x) h p.2).1
          exact h.up p (hl p List.mem_cons_self) j h1 (by omega)
      · exact ht hj
  exact key A.up fun _ h => h

def jumpOk (c : Cfg) (src : Rank) (A : Abs) (n h : Nat) (as : List (Width × E)) : Bool :=
  match c.ps[h]?, c.invs[h]? with
  | some ws, some I =>
    let av := as.map (argOf c.M A)
    decide (as.map Prod.fst = ws) && as.all (fun p => ebelow n p.2) && boundsOk c.M A av I.bs && I.fs.all (factOk c.M A av) &&
      (I.z &&& A.sure c.M == I.z) && I.up.all (upOk c.M A av) && (!c.term || (lexDec c.M A av src I.rank && src.length == I.rank.length))
  | _, _ => false

def Abs.write (M : List Nat) (A : Abs) (w : Width) (size : Nat) (o : E) : Abs :=
  let a := ae M A o .x
  let n := widthBytes w
  let A := { A with up := grow M A a.l n ++ A.up }
  if a.r.1 = a.r.2 ∧ a.r.2 + n ≤ size then { A with z := A.z ||| mask a.r.1 n } else A

def has (c : Cfg) (y : Why) (pc : Nat) : Bool := c.sk.contains (code y pc)

def go (c : Cfg) (src : Rank) : Abs → Nat → Q → Bool
  | _, _, .ret _ => true
  | A, n, .bind w r k => rbelow n r && go c src (A.bind c.M n w r) (n + 1) k
  | A, n, .ite g t f => cbelow n g &&
    ((match assume c.M A g true with | some A => go c src A n t | none => true) &&
      (match assume c.M A g false with | some A => go c src A n f | none => true))
  | A, n, .jump h as => jumpOk c src A n h as
  | A, n, .callT w _ _ k => go c src (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .callP pc w g as k => (has c .callee pc || decide (c.cs[g]? = some (some (as.map Prod.fst, w)))) &&
    go c src (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .load pc w size o k =>
    let r := (ae c.M A o .x).r
    ((decide (r.2 + widthBytes w ≤ size) || has c .wild pc) &&
      (has c .raw pc || decide (size < r.1 + widthBytes w) || (decide (size < 2 ^ 20) && filled c.M A (r.1, min r.2 (size - widthBytes w)) (widthBytes w)))) &&
      go c src (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .store pc w size o _ k =>
    (decide ((ae c.M A o .x).r.2 + widthBytes w ≤ size) || has c .wild pc) && ebelow n o && go c src (A.write c.M w size o) n k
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
    ∀ j, p.1 ≤ j → j < p.1 + nat .x (p.2.val (sig ρ')) → (m (BitVec.ofNat 64 j)).isSome = true := by
  intro j h1 h2
  unfold upOk at e
  split at e
  · cases e
  · rename_i L hL
    rw [sub_ok h hρ hL] at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at e
    rcases e with ⟨_, e⟩ | ⟨q, hq, e1, e2⟩
    · have h3 := (bnd_has (M := M) (w := .x) h L).2
      exact h.z j (covers_ok (r := (p.1, p.1)) e h1 (by show j < p.1 + _; omega) (Nat.le_refl _))
    · refine h.up q hq j (by omega) ?_
      rw [← e2, nat_norm] at h2
      omega

theorem write_on {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) (w : Width) (size : Nat) (o : E) (v : BitVec 64) :
    (A.write M w size o).on ρ (wr m (o.ev ρ .x) (bytesOf w) v) := by
  have h9 : widthBytes w = bytesOf w := by cases w <;> rfl
  have h10 : bytesOf w ≤ 8 := by cases w <;> decide
  have keep : ∀ j, (m (BitVec.ofNat 64 j)).isSome = true → (wr m (o.ev ρ .x) (bytesOf w) v (BitVec.ofNat 64 j)).isSome = true :=
    fun j hj => isSome_wr _ _ _ _ _ hj
  have h4 := ae_on M h o .x
  have h5 : (ae M A o .x).r.1 ≤ @BitVec.toNat 64 (o.ev ρ .x) := h4.2.1
  have h6 : @BitVec.toNat 64 (o.ev ρ .x) ≤ (ae M A o .x).r.2 := h4.2.2
  have hup : ∀ p ∈ grow M A (ae M A o .x).l (widthBytes w) ++ A.up, ∀ j, p.1 ≤ j → j < p.1 + nat .x (p.2.val (sig ρ)) →
      (wr m (o.ev ρ .x) (bytesOf w) v (BitVec.ofNat 64 j)).isSome = true := by
    intro p hp j h1 h2
    rcases List.mem_append.1 hp with hp | hp
    · unfold grow at hp
      split at hp
      · cases hp
      · rename_i L hL
        rw [List.mem_filterMap] at hp
        obtain ⟨q, hq, e⟩ := hp
        split at e
        · rename_i hc
          obtain ⟨c1, c2⟩ := hc
          cases e
          have b1 := (bnd_has (M := M) (w := .x) h q.2).2
          have e1 : @BitVec.toNat 64 (o.ev ρ .x) = q.1 + nat .x (q.2.val (sig ρ)) := by
            have : o.ev ρ .x = of64 .x (L.val (sig ρ)) := h4.1 L hL
            have e2 : nat .x (L.val (sig ρ)) = nat .x (((Lin.num q.1).add q.2).val (sig ρ)) := by
              rw [← nat_norm _ .x L, ← c1, nat_norm]
            rw [Lin.val_add, Lin.val_num, nat_add, nat_ofNat] at e2
            have e3 : @BitVec.toNat 64 (o.ev ρ .x) = nat .x (L.val (sig ρ)) := congrArg BitVec.toNat this
            rw [e3, e2]
            simp only [Width.bits]
            omega
          have e4 : nat .x (((q.2.add (.num (widthBytes w))).norm .x).val (sig ρ)) = nat .x (q.2.val (sig ρ)) + widthBytes w := by
            rw [nat_norm, Lin.val_add, Lin.val_num, nat_add, nat_ofNat]
            simp only [Width.bits]
            omega
          have h1 : q.1 ≤ j := h1
          have h2 : j < q.1 + nat .x (((q.2.add (.num (widthBytes w))).norm .x).val (sig ρ)) := h2
          rw [e4] at h2
          by_cases hj : j < q.1 + nat .x (q.2.val (sig ρ))
          · exact keep j (h.up q hq j h1 hj)
          · exact wr_in _ _ _ (by omega) (by omega) h10
        · cases e
    · exact keep j (h.up p hp j h1 h2)
  unfold Abs.write
  dsimp only
  split
  · rename_i hc
    refine ⟨h.vs, h.fs, fun j hj => ?_, h.ds, hup, h.lt⟩
    have hj : (A.z ||| mask _ _).testBit j = true := hj
    rw [Nat.testBit_or, Bool.or_eq_true] at hj
    rcases hj with hj | hj
    · exact keep j (h.z j hj)
    · obtain ⟨h2, h3⟩ := mask_out hj
      exact wr_in _ _ _ (by omega) (by omega) h10
  · exact ⟨h.vs, h.fs, fun j hj => keep j (h.z j hj), h.ds, hup, h.lt⟩

theorem filled_ok {M : List Nat} {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) {r : Rng} {n j : Nat} (e : filled M A r n = true)
    (h1 : r.1 ≤ j) (h2 : j < r.2 + n) (h3 : r.1 ≤ r.2) : (m (BitVec.ofNat 64 j)).isSome = true := by
  unfold filled at e
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at e
  rcases e with e | ⟨p, hp, e1, e2⟩
  · exact h.z j (covers_ok e h1 h2 h3)
  · have := (bnd_has (M := M) (w := .x) h p.2).1
    exact h.up p hp j (by omega) (by omega)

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
      refine ⟨fun q hq => ?_, fun f hf => ?_, fun j hj => ?_, fun q hq => (by cases hq), fun q hq j j1 j2 => ?_, fun q hq => (by cases hq)⟩
      · rw [open_, ← e1] at hq
        refine seat_on hA as I.bs 0 e3 (fun j p hj => ?_) q hq
        obtain ⟨p', h3, _, h4⟩ := arg_at (M := c.M) (A := A) hρ (j := j) (a := argOf c.M A p) (by rw [List.getElem?_map, hj]; rfl)
        rw [hj] at h3
        cases h3
        rw [Nat.zero_add]
        exact h4
      · have h3 := e4 f hf
        unfold factOk at h3
        split at h3
        · cases h3
        · rename_i L hL
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
          have h4 := bnd_has (M := c.M) (w := f.w) hA L
          rw [← sub_ok hA hρ hL] at h4
          exact ⟨Nat.le_trans h3.1 h4.1, Nat.le_trans h4.2 h3.2⟩
      · refine sure_on (M := c.M) hA j ?_
        have hj : I.z.testBit j = true := hj
        rw [← e5, Nat.testBit_and, Bool.and_eq_true] at hj
        exact hj.2
      · exact upOk_ok hA hρ (e7 q hq) j j1 j2
    · rw [ht] at e6
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at e6
      refine ⟨?_, ?_⟩
      · rw [← hr]
        exact lexDec_ok hA (hlen ▸ Agree.refl _ _) _ _ e6.1
      · rw [← hr, ← e6.2]; simp [rk]
  · cases e

def CallsOk (c : Cfg) (C : Calls) : Prop :=
  ∀ g ws w, c.cs[g]? = some (some (ws, w)) → ∀ as, as.map Val.wd = ws → ∃ v, C.p w g as = some v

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
      obtain ⟨A', h1, h2⟩ := hg.when (M := c.M) e1 hc
      rw [h1] at e2
      simp only [ite_true]
      exact iht _ _ _ _ e2 h2 hr
    | false =>
      obtain ⟨A', h1, h2⟩ := hg.when (M := c.M) e1 hc
      rw [h1] at e3
      simp only [Bool.false_eq_true, ite_false]
      exact ihf _ _ _ _ e3 h2 hr
  | jump h as =>
    intro A n ρ m e hg hr
    exact .inr ⟨h, _, m, jump_next hg (hr ρ (Agree.refl _ _)) e, fun _ => rfl⟩
  | callT w g as k ih =>
    intro A n ρ m e hg hr
    exact ih _ _ _ _ e (hg.any w _) (step hr)
  | callP pc w g as k ih =>
    intro A n ρ m e hg hr
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    simp only [Q.run]
    cases hv : C.p w g (argVals ρ as) with
    | some v => exact ih _ _ _ _ e.2 (hg.any w v) (step hr)
    | none =>
      rcases e.1 with e1 | e1
      · exact .inl ⟨_, .inr ⟨_, _, rfl, e1, by decide⟩, fun _ => rfl⟩
      · obtain ⟨v, h⟩ := hC g _ _ e1 (argVals ρ as) (argVals_wd _ _)
        rw [hv] at h; cases h
  | load pc w size o k ih =>
    intro A n ρ m e hg hr
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    simp only [Q.run]
    have h1 := (ae_on c.M hg.here o .x).2
    cases hv : ldW m (o.ev ρ .x) w with
    | some v => exact ih _ _ _ _ e.2 (hg.any w v) (step hr)
    | none =>
      obtain ⟨⟨e1, e2⟩, _⟩ := e
      have h4 : (ae c.M A o .x).r.1 ≤ @BitVec.toNat 64 (o.ev ρ .x) := h1.1
      have h5 : @BitVec.toNat 64 (o.ev ρ .x) ≤ (ae c.M A o .x).r.2 := h1.2
      refine .inl ⟨_, .inr ⟨_, _, rfl, ?_, by unfold missed; split <;> decide⟩, fun _ => rfl⟩
      unfold missed
      split
      · rename_i h2
        have h2 : @BitVec.toNat 64 (o.ev ρ .x) + widthBytes w ≤ size := h2
        rcases e2 with (e2 | e2) | e2
        · exact e2
        · omega
        · exfalso
          obtain ⟨v, h⟩ := ldW_some (m := m) (o := o.ev ρ .x) (w := w) fun i hi => by
            refine Eq.mpr (congrArg (fun x => (m x).isSome = true) (at_off (o.ev ρ .x) i)) ?_
            refine filled_ok hg.here e2.2 ?_ ?_ ?_
            · show (ae c.M A o .x).r.1 ≤ _; omega
            · show _ < min _ _ + _; omega
            · show (ae c.M A o .x).r.1 ≤ min _ _; omega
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
      · have h1 := (ae_on c.M hg.here o .x).2.2
        obtain ⟨m', h⟩ := stW_some (size := size) (m := m) (o := o.ev ρ .x) (v.ev ρ w) (Nat.le_trans (Nat.add_le_add_right h1 _) e1)
        rw [hv] at h; cases h
      · exact .inl ⟨_, .inr ⟨_, _, rfl, e1, by decide⟩, fun _ => rfl⟩
    | some m' =>
      obtain ⟨_, rfl⟩ := st_wr w size m m' _ _ hv
      exact ih _ _ _ _ e.2 (fun ρ' hρ => (ev_agree hρ o e.1.2 .x) ▸ write_on (hg ρ' hρ) w size o _) hr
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

def free (ws : List Width) (bs : List Rng) : Bool :=
  match ws, bs with
  | [], _ => true
  | w :: ws, b :: bs => decide (b.1 = 0) && decide (2 ^ w.bits - 1 ≤ b.2) && free ws bs
  | _ :: ws, [] => free ws []

def passes (c : Cfg) (qs : List Q) : Bool :=
  decide (0 < c.ps.length) && (List.range c.ps.length).all (fun h => headOk c h (body qs h)) &&
  match c.ps[0]?, c.invs[0]? with
  | some ws, some I => free ws I.bs && decide (I.fs = []) && decide (I.z = 0 ∧ I.up = [])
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

variable {rw : Width} {qs : List Q}

theorem head_ok (hC : CallsOk c C) (hp : passes c qs = true) {h : Nat} {ws : List Width} {I : Inv} {as : List Val} {m : Mem}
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
  exact go_ok hC _ _ _ _ _ h4.2 h3.2 fun ρ' hρ => rk_agree hρ _ h4.1

theorem first_ok (hp : passes c qs = true) {as : List Val} (hw : some (as.map Val.wd) = c.ps[0]?) :
    ∃ ws I, c.ps[0]? = some ws ∧ c.invs[0]? = some I ∧ InvOk ws I as noMem := by
  simp only [passes, Bool.and_eq_true] at hp
  have h1 := hp.2
  split at h1
  · rename_i ws I e1 e2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨h1, h2⟩, h3⟩ := h1
    rw [e1] at hw
    cases hw
    refine ⟨_, I, e1, e2, rfl, fun ρ' hρ => ⟨?_, ?_, ?_, fun q hq => (by cases hq), fun q hq => ?_, fun q hq => (by cases hq)⟩⟩
    · have key : ∀ (l : List Val) (bs : List Rng) (i : Nat), free (l.map Val.wd) bs = true → (∀ j v, l[j]? = some v → ρ' (i + j) = v) →
          ∀ q ∈ seat (l.map Val.wd) bs i, q.2.on ρ' q.1 := by
        intro l
        induction l with
        | nil => intro bs i _ _ q hq; cases hq
        | cons v t ih =>
          intro bs i hf hs q hq
          have h4 : ρ' i = v := by have := hs 0 v rfl; rwa [Nat.add_zero] at this
          have h5 : sig ρ' i = zx v.wd (of64 v.wd (sig ρ' i)) ∧ (sig ρ' i).toNat < 2 ^ v.wd.bits := by
            unfold sig
            rw [h4]
            cases v with
            | w v => exact ⟨congrArg (BitVec.setWidth 64) (of64_zx .w v).symm, by
                show (v.setWidth 64).toNat < 2 ^ 32
                rw [BitVec.toNat_setWidth]; have := v.isLt; omega⟩
            | x v => exact ⟨rfl, v.isLt⟩
          have rest : free (t.map Val.wd) bs.tail = true := by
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
          · refine ih _ (i + 1) rest (fun j u hj => ?_) q hq
            have := hs (j + 1) u hj
            rwa [show i + (j + 1) = i + 1 + j by omega] at this
      refine key as I.bs 0 h1 fun j v hj => ?_
      have hj' : j < as.length := by
        rcases Nat.lt_or_ge j as.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hj; cases hj
      rw [Nat.zero_add, hρ j hj']
      simp only [envOf, List.getD_eq_getElem?_getD, hj, Option.getD_some]
    · intro f hf
      have : f ∈ I.fs := hf
      rw [h2] at this; cases this
    · intro j hj
      have : I.z.testBit j = true := hj
      rw [h3.1, Nat.zero_testBit] at this; cases this
    · have hq : q ∈ I.up := hq
      rw [h3.2] at hq; cases hq
  · cases h1

theorem never (hC : CallsOk c C) (hp : passes c qs = true) (k : Nat) : ∀ {h : Nat} {ws : List Width} {I : Inv} {as : List Val} {m : Mem},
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

theorem ends (hC : CallsOk c C) (hp : passes c qs = true) (ht : c.term = true) (N : Nat) :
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
