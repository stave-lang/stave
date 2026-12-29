import A64Safe.DealRun
import A64Safe.Raise

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Chk

open A64 A64Run

def fitC (l : Pull) (n : Nat) : Cnd :=
  match l.mw, l.sg with
  | .b, false => .cmp .ule l.wd (.var l.wd n) (.lit 255)
  | .h, false => .cmp .ule l.wd (.var l.wd n) (.lit 65535)
  | .w, false => if l.wd = .x then .cmp .ule .x (.var .x n) (.lit 4294967295) else .tt
  | .b, true => .cmp .ule l.wd (.bin .add (.var l.wd n) (.lit 128)) (.lit 255)
  | .h, true => .cmp .ule l.wd (.bin .add (.var l.wd n) (.lit 32768)) (.lit 65535)
  | .w, true => if l.wd = .x then .cmp .ule .x (.bin .add (.var .x n) (.lit 2147483648)) (.lit 4294967295) else .tt
  | .x, _ => .tt

def fitQ (l : Pull) (n : Nat) (k : Q) : Q := match fitC l n with
  | .tt => k
  | c => .ite c k (.ret (.lit 0))

structure Want where
  pc : Nat
  lo : Nat
  hi : Nat
  g : Nat
  a : Bool := false
  deriving DecidableEq, Repr

def Want.cnd (x : Want) (n : Nat) : Cnd :=
  .and (.and (.cmp .ule .x (.lit x.lo) (.var .x n)) (.cmp .ule .x (.var .x n) (.lit x.hi))) (.cmp .eq .x (.shi .lsl (.var .x n) (64 - x.g)) (.lit 0))

def wantC (L : List Want) (w : Width) (pc n : Nat) : Cnd := match L.find? (fun x => !x.a && x.pc == pc) with
  | some x => if w = .x then x.cnd n else .tt
  | none => .tt

def reachC (L : List Want) (pc : Nat) (e : E) : Cnd := match L.find? (fun x => x.a && x.pc == pc) with
  | some x => .and (.cmp .ule .x (.lit x.lo) e) (.cmp .ule .x e (.lit x.hi))
  | none => .tt

def pairAt : Nat := 2 ^ 32

def spotM (pc : Nat) : List Move → Nat
  | .load q _ _ :: _ => if q = pc then pc + pairAt else pc
  | _ => pc

def spotB (as : List (Width × E)) : Prog → Nat
  | .callP _ _ bs _ => if askedPc bs = askedPc as then askedPc as + pairAt else askedPc as
  | _ => askedPc as

def headE : List (Width × E) → E
  | (_, e) :: _ => e
  | [] => .lit 0

def holdQ (c : Cnd) (k : Q) : Q := match c with
  | .tt => k
  | c => .ite c k (.ret (.lit 0))

def heedB (L : List Want) (C : Calls) : Prog → Nat → Env → Mem → Prop
  | .ret _, _, _, _ | .jump _ _, _, _, _ => True
  | .bind w r k, n, ρ, m => heedB L C k (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) m
  | .ite c t f, n, ρ, m => if c.ev ρ = true then heedB L C t n ρ m else heedB L C f n ρ m
  | .callT w g as k, n, ρ, m => heedB L C k (n + 1) (ρ.set n (Val.mk w (C.t w g (argVals ρ as)))) m
  | .callP w g as k, n, ρ, m => match C.p w g (argVals ρ as) with
    | some v => (reachC L (askedPc as) (headE as)).ev ρ = true ∧ (wantC L w (spotB as k) n).ev (ρ.set n (Val.mk w v)) = true ∧ heedB L C k (n + 1) (ρ.set n (Val.mk w v)) m
    | none => True
  | .load w o k, n, ρ, m => match ldW m (o.ev ρ .x) w with
    | some v => heedB L C k (n + 1) (ρ.set n (Val.mk w v)) m
    | none => True
  | .store w size o v k, n, ρ, m => match stW size m (o.ev ρ .x) w (v.ev ρ w) with
    | some m' => heedB L C k n ρ m'
    | none => True
  | .loadN h o k, n, ρ, m => match ldN m (o.ev ρ .x) h with
    | some v => heedB L C k (n + 1) (ρ.set n (Val.mk .w v)) m
    | none => True
  | .storeN h size o v k, n, ρ, m => match stN size m (o.ev ρ .x) h (v.ev ρ .w) with
    | some m' => heedB L C k n ρ m'
    | none => True

def told (L : List Want) (t : List Move) : Move → Now → Now → Prop
  | .load pc l a, s, q => (reachC L pc a).ev s.ρ = true ∧ (wantC L l.wd (spotM pc t) (q.n - 1)).ev q.ρ = true
  | .store pc _ a _ _, s, _ => (reachC L pc a).ev s.ρ = true
  | .ask pc _, _, q => (wantC L .x pc (q.n - 2)).ev q.ρ = true
  | .deal pc _ _ _ _, _, q => (wantC L .x pc (q.n - 2)).ev q.ρ = true
  | _, _, _ => True

def heedM (L : List Want) : List Move → Now → Prop
  | [], _ => True
  | a :: t, q => match a.run q with
    | .ok q' => told L t a q q' ∧ heedM L t q'
    | .error _ => True

def Heeds (rw : Width) (L : List Want) (bs : List Blk) : Nat → Nat → List Val → Mem → Mem → List Answer → (hp : HeapB := []) → Prop
  | 0, _, _, _, _, _, _ => True
  | k + 1, h, as, m, M, ans, hp => heedM L (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ ∧
    match runs (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
    | .error _ => True
    | .ok q => heedB L (noCalls.on q.M) (blockAt bs h).body q.n q.ρ q.z ∧
      match (blockAt bs h).body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z with
      | .ok (.jump h' as' m') => Heeds rw L bs k h' as' m' q.M q.ans q.hp
      | _ => True

def trapOf : List (Width × E) → Option Nat
  | [(.w, .lit 0), (.x, .lit pc)] => some pc
  | _ => none

def mems : Prog → Nat
  | .ret _ | .jump _ _ => 0
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ k => mems k
  | .ite _ t f => mems t + mems f
  | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => mems k + 1

def bodyQ (L : List Want) (P : List Nat) (z : Nat) : Prog → Nat → Nat → Option Q
  | .ret e, _, _ => some (.ret e)
  | .bind w r k, p, n => (bodyQ L P z k p (n + 1)).map (.bind w r)
  | .ite c t f, p, n => match bodyQ L P z t p n, bodyQ L P z f (p + mems t) n with
    | some t, some f => some (.ite c t f)
    | _, _ => none
  | .jump h as, _, _ => some (.jump h as)
  | .callT w g as k, p, n => if g < fbase then none else (bodyQ L P z k p (n + 1)).map (.callT w g as)
  | .callP w g as k, p, n =>
    if g < outBase then none
    else match trapOf as with
      | some pc => some (if P.contains pc then .note pc (.div .w (.lit 0)) (.ret (.lit 0)) else .ret (.lit 0))
      | none =>
        if P.contains (askedPc as) || decide (fbase ≤ n) then none
        else (bodyQ L P z k p (n + 1)).map fun q => holdQ (reachC L (askedPc as) (headE as)) (.callT w n [] (fitQ (pullOf w (g - outBase)) n (holdQ (wantC L w (spotB as k) n) q)))
  | .load w o k, p, n => (bodyQ L P z k (p + 1) (n + 1)).map (.load p w z o)
  | .store w size o v k, p, n => (bodyQ L P z k (p + 1) n).map (.store p w size o v)
  | .loadN h o k, p, n => (bodyQ L P z k (p + 1) (n + 1)).map (.loadN p h z o)
  | .storeN h size o v k, p, n => (bodyQ L P z k (p + 1) n).map (.storeN p h size o v)

def movesQ (L : List Want) (P : List Nat) (z : Nat) (b : Prog) (p : Nat) : List Move → Nat → Option Q
  | [], n => bodyQ L P z b p n
  | .bind w r :: t, n => (movesQ L P z b p t (n + 1)).map (.bind w r)
  | .load pc l a :: t, n =>
    if P.contains pc || decide (fbase ≤ n) then none else (movesQ L P z b p t (n + 1)).map fun k => holdQ (reachC L pc a) (.callT l.wd n [] (fitQ l n (holdQ (wantC L l.wd (spotM pc t) n) k)))
  | .store pc _ a _ _ :: t, n => if P.contains pc then none else (movesQ L P z b p t n).map (holdQ (reachC L pc a))
  | .ask pc _ :: t, n =>
    if fbase ≤ n + 1 then none else (movesQ L P z b p t (n + 2)).map fun k => .callT .x n [] (.callT .x (n + 1) [] (holdQ (wantC L .x pc n) k))
  | .deal pc _ _ _ as :: t, n =>
    if P.contains pc || decide (fbase ≤ n + 1) || !valsOnly as then none else (movesQ L P z b p t (n + 2)).map fun k => .callT .x n [] (.callT .x (n + 1) [] (holdQ (wantC L .x pc n) k))
  | .live pc _ :: t, n => if P.contains pc then none else movesQ L P z b p t n
  | .fop w g as :: t, n => if g < fbase then none else (movesQ L P z b p t (n + 1)).map (.callT w g as)
  | .free :: t, n => if fbase ≤ n then none else (movesQ L P z b p t (n + 1)).map (.callT .x n [])

def blkQ (L : List Want) (P : List Nat) (z p n : Nat) (b : Blk) : Option Q := movesQ L P z b.body p b.moves n

abbrev Sigma := Nat → BitVec 64

def src (σ : Sigma) : Calls where
  t := fun w g as => if g < fbase then of64 w (σ g) else fopT w g as
  p := fun _ _ _ => none

theorem src_low (σ : Sigma) (w : Width) {g : Nat} (as : List Val) (h : g < fbase) : (src σ).t w g as = of64 w (σ g) := by
  simp only [src, h, ite_true]

theorem src_high (σ : Sigma) (w : Width) {g : Nat} (as : List Val) (h : ¬ g < fbase) : (src σ).t w g as = fopT w g as := by
  simp only [src, h, ite_false]

theorem src_floats (σ : Sigma) : FloatsOk (src σ) := fun w j as => src_high σ w as (by omega)

variable {rw : Width} {α : Type}

def tr (P : List Nat) : Except Halt α → Out rw
  | .error (.outside pc) => if P.contains pc then .error (.at .div0 pc) else .error .fuel
  | _ => .error .fuel

def outB (P : List Nat) (G : Nat → List Val → Mem → Out rw) : Except Halt (Exit rw) → Out rw
  | .ok (.jump h as m) => G h as m
  | .ok (.ret _) => .error .fuel
  | .error e => tr (α := Unit) P (.error e)

theorem tr_other {P : List Nat} {pc : Nat} (h : P.contains pc = false) : tr (rw := rw) (α := α) P (.error (.outside pc)) = .error .fuel := by
  show (if P.contains pc = true then _ else _) = _
  rw [h]
  rfl

theorem mk_of_get (w : Width) (v : BitVec w.bits) (ρ : Env) (n : Nat) : (E.var w n).ev (ρ.set n (Val.mk w v)) w = v := by
  have h : (ρ.set n (Val.mk w v)) n = Val.mk w v := by unfold Env.set; rw [Nat.beq_refl]; rfl
  cases w
  · show of32 .w ((ρ.set n _) n).at32 = v
    rw [h]; rfl
  · show of64 .x ((ρ.set n _) n).at64 = v
    rw [h]; rfl

theorem ule_of {n : Nat} {x y : BitVec n} (h : x.toNat ≤ y.toNat) : x.ule y = true := by
  rw [BitVec.ule]; exact decide_eq_true h

theorem low8 (w : Width) (v : BitVec 8) : (of64 w (v.setWidth 64)).toNat ≤ 255 := by
  have := v.isLt
  cases w <;> simp only [of64, BitVec.toNat_setWidth, Width.bits] <;> omega

theorem low16 (w : Width) (v : BitVec 16) : (of64 w (v.setWidth 64)).toNat ≤ 65535 := by
  have := v.isLt
  cases w <;> simp only [of64, BitVec.toNat_setWidth, Width.bits] <;> omega

theorem sx_near {k n : Nat} (v : BitVec k) (h0 : 0 < k) (h : k < n) (hn : n ≤ 64) : (v.signExtend n + BitVec.ofNat n (2 ^ (k - 1))).toNat ≤ 2 ^ k - 1 := by
  have h1 : (2 : Nat) ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have h2 : (2 : Nat) ^ k ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : (2 : Nat) ^ n = 2 * 2 ^ (n - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hv := v.isLt
  rw [BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h5 : v.toNat % 2 ^ n = v.toNat := Nat.mod_eq_of_lt (by omega)
  have h6 : 2 ^ (k - 1) % 2 ^ n = 2 ^ (k - 1) := Nat.mod_eq_of_lt (by omega)
  rw [h5, h6]
  cases hm : v.msb
  · rw [BitVec.msb_eq_false_iff_two_mul_lt] at hm
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [BitVec.msb_eq_true_iff_two_mul_ge] at hm
    simp only [ite_true]
    rw [show v.toNat + (2 ^ n - 2 ^ k) + 2 ^ (k - 1) = (v.toNat - 2 ^ (k - 1)) + 2 ^ n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem sx_mask (k : Nat) (w : Width) (v : BitVec k) (h : k ≤ w.bits) : of64 w (State.maskWidth w (v.signExtend 64)) = v.signExtend w.bits := by
  rw [maskWidth_eq, of64_zx]
  cases w
  · show (v.signExtend 64).setWidth 32 = v.signExtend 32
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
    simp only [hi, show i < 64 by omega, decide_true, Bool.true_and]
  · rfl

theorem var_ule {w : Width} (v : BitVec w.bits) (ρ : Env) (n b : Nat) (h : v.toNat ≤ (BitVec.ofNat w.bits b).toNat) :
    (Cnd.cmp .ule w (.var w n) (.lit b)).ev (ρ.set n (Val.mk w v)) = true := by
  show ((E.var w n).ev _ w).ule (BitVec.ofNat w.bits b) = true
  rw [mk_of_get]
  exact ule_of h

theorem add_ule {w : Width} (v : BitVec w.bits) (ρ : Env) (n a b : Nat) (h : (v + BitVec.ofNat w.bits a).toNat ≤ (BitVec.ofNat w.bits b).toNat) :
    (Cnd.cmp .ule w (.bin .add (.var w n) (.lit a)) (.lit b)).ev (ρ.set n (Val.mk w v)) = true := by
  show ((E.var w n).ev _ w + BitVec.ofNat w.bits a).ule (BitVec.ofNat w.bits b) = true
  rw [mk_of_get]
  exact ule_of h

theorem fit_ok {l : Pull} {M : Mem} {a : BitVec 64} {v : BitVec l.wd.bits} (h : l.get M a = some v) (ρ : Env) (n : Nat) :
    (fitC l n).ev (ρ.set n (Val.mk l.wd v)) = true := by
  obtain ⟨mw, sg, wd⟩ := l
  unfold Pull.get Pull.raw at h
  dsimp only at h v ⊢
  cases sg <;> cases mw <;> simp only [Bool.false_eq_true, ite_false, ite_true, readMem, readMemSigned, Option.map_map, Option.map_eq_some_iff, Function.comp] at h
  · obtain ⟨u, _, rfl⟩ := h
    exact var_ule _ _ _ _ (by rw [show (BitVec.ofNat wd.bits 255).toNat = 255 by cases wd <;> rfl]; exact low8 _ _)
  · obtain ⟨u, _, rfl⟩ := h
    exact var_ule _ _ _ _ (by rw [show (BitVec.ofNat wd.bits 65535).toNat = 65535 by cases wd <;> rfl]; exact low16 _ _)
  · obtain ⟨u, _, rfl⟩ := h
    cases wd
    · rfl
    · refine var_ule (w := .x) _ _ _ _ ?_
      have := u.isLt
      show (u.setWidth 64).toNat ≤ 4294967295
      rw [BitVec.toNat_setWidth]
      omega
  · rfl
  · obtain ⟨u, _, rfl⟩ := h
    cases wd
    · refine add_ule (w := .w) _ _ _ _ _ ?_
      rw [sx_mask _ _ _ (by decide)]
      exact sx_near (n := 32) u (by decide) (by decide) (by decide)
    · refine add_ule (w := .x) _ _ _ _ _ ?_
      rw [sx_mask _ _ _ (by decide)]
      exact sx_near (n := 64) u (by decide) (by decide) (by decide)
  · obtain ⟨u, _, rfl⟩ := h
    cases wd
    · refine add_ule (w := .w) _ _ _ _ _ ?_
      rw [sx_mask _ _ _ (by decide)]
      exact sx_near (n := 32) u (by decide) (by decide) (by decide)
    · refine add_ule (w := .x) _ _ _ _ _ ?_
      rw [sx_mask _ _ _ (by decide)]
      exact sx_near (n := 64) u (by decide) (by decide) (by decide)
  · obtain ⟨u, _, rfl⟩ := h
    cases wd
    · rfl
    · refine add_ule (w := .x) _ _ _ _ _ ?_
      rw [sx_mask _ _ _ (by decide)]
      exact sx_near (n := 64) u (by decide) (by decide) (by decide)
  · rfl

theorem fitQ_run {sk : Nat → Bool} {C : Calls} {F : Nat → List Val → Mem → Out rw} {l : Pull} {n i : Nat} {k : Q} {ρ : Env} {m : Mem}
    (h : (fitC l n).ev ρ = true) : (fitQ l n k).run sk C F i ρ m = k.run sk C F i ρ m := by
  unfold fitQ
  split
  · rfl
  · show (if (fitC l n).ev ρ = true then _ else _) = _
    rw [ite_eq_left h]

theorem holdQ_run {sk : Nat → Bool} {C : Calls} {F : Nat → List Val → Mem → Out rw} {c : Cnd} {i : Nat} {k : Q} {ρ : Env} {m : Mem}
    (h : c.ev ρ = true) : (holdQ c k).run sk C F i ρ m = k.run sk C F i ρ m := by
  unfold holdQ
  split
  · rfl
  · show (if Cnd.ev ρ _ = true then _ else _) = _
    rw [ite_eq_left h]

theorem pullOf_wd (w : Width) (i : Nat) : (pullOf w i).wd = w := by
  unfold pullOf
  split <;> rfl

theorem pull_on {C : Calls} {M : Mem} {w : Width} {g : Nat} {as : List Val} {v : BitVec w.bits} (hg : ¬ g < outBase) (h : (C.on M).p w g as = some v)
    (ρ : Env) (n : Nat) : (fitC (pullOf w (g - outBase)) n).ev (ρ.set n (Val.mk w v)) = true := by
  simp only [Calls.on, hg, ite_false] at h
  split at h
  · rename_i a _
    have h1 := pullOf_wd w (g - outBase)
    revert h h1
    generalize pullOf w (g - outBase) = l
    obtain ⟨mw, sg, wd⟩ := l
    intro h h1
    cases h1
    exact fit_ok (l := ⟨mw, sg, wd⟩) (a := a) h ρ n
  · cases h

theorem agree_up {σ σ' : Sigma} {n : Nat} {v : BitVec 64} (h : ∀ i, n ≤ i → σ' i = (if i = n then v else σ i)) :
    σ' n = v ∧ ∀ i, n + 1 ≤ i → σ' i = σ i :=
  ⟨by rw [h n (Nat.le_refl _), ite_eq_left rfl], fun i hi => by rw [h i (by omega), ite_eq_right (by omega)]⟩

variable {L : List Want} {P : List Nat} {z : Nat} {sk : Nat → Bool}

theorem free_run {F : Nat → List Val → Mem → Out rw} {σ : Sigma} {w : Width} {n : Nat} (hn : n < fbase) (v : BitVec w.bits) (h : σ n = (Val.mk w v).at64)
    (k : Q) (ρ : Env) (m : Mem) : (Q.callT w n [] k).run sk (src σ) F n ρ m = k.run sk (src σ) F (n + 1) (ρ.set n (Val.mk w v)) m := by
  simp only [Q.run, src_low σ w _ hn, h, mk_back]

theorem body_sim (hs : ∀ pc, P.contains pc = true → sk (code .div0 pc) = false) (G : Nat → List Val → Mem → Out rw) (M : Mem) (b : Prog) :
    ∀ (p n : Nat) (q : Q) (ρ : Env) (m : Mem), bodyQ L P z b p n = some q → heedB L (noCalls.on M) b n ρ m →
      ∃ σ : Sigma, ∀ σ' : Sigma, (∀ i, n ≤ i → σ' i = σ i) →
        outB P G (b.go (noCalls.on M) n ρ m) = .error .fuel ∨ q.run sk (src σ') G n ρ m = outB P G (b.go (noCalls.on M) n ρ m) := by
  induction b with
  | ret e => exact fun p n q ρ m h _ => ⟨fun _ => 0, fun _ _ => .inl rfl⟩
  | bind w r k ih =>
    intro p n q ρ m h hd
    simp only [bodyQ, Option.map_eq_some_iff] at h
    obtain ⟨k', hk, rfl⟩ := h
    obtain ⟨σ, h1⟩ := ih _ _ _ (ρ.set n (Val.mk w (r.ev ρ w))) m hk hd
    exact ⟨σ, fun σ' h2 => h1 σ' fun i hi => h2 i (by omega)⟩
  | ite c t f iht ihf =>
    intro p n q ρ m h hd
    simp only [bodyQ] at h
    split at h
    · rename_i t' f' h1 h2
      cases h
      simp only [heedB] at hd
      simp only [Prog.go, Q.run]
      split
      · rename_i hc
        rw [ite_eq_left hc] at hd
        exact iht _ _ _ ρ m h1 hd
      · rename_i hc
        rw [ite_eq_right hc] at hd
        exact ihf _ _ _ ρ m h2 hd
    · cases h
  | jump h as => exact fun p n q ρ m h _ => by cases h; exact ⟨fun _ => 0, fun _ _ => .inr rfl⟩
  | callT w g as k ih =>
    intro p n q ρ m h hd
    simp only [bodyQ] at h
    split at h
    · cases h
    · rename_i hg
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨k', hk, rfl⟩ := h
      obtain ⟨σ, h1⟩ := ih _ _ _ (ρ.set n (Val.mk w (fopT w g (argVals ρ as)))) m hk hd
      refine ⟨σ, fun σ' h2 => ?_⟩
      have h3 := h1 σ' fun i hi => h2 i (by omega)
      simp only [Q.run, src_high σ' w _ hg]
      exact h3
  | callP w g as k ih =>
    intro p n q ρ m h hd
    simp only [bodyQ] at h
    split at h
    · cases h
    · rename_i hg
      split at h
      · rename_i pc htr
        cases h
        have has : as = [(.w, .lit 0), (.x, .lit pc)] := by
          unfold trapOf at htr
          split at htr
          · cases htr; rfl
          · cases htr
        subst has
        have hn : (noCalls.on M).p w g (argVals ρ [(.w, .lit 0), (.x, .lit pc)]) = none := by
          simp only [Calls.on, hg, ite_false, argVals, List.map_cons, List.map_nil, Val.mk]
        have hgo : (Prog.callP w g [(.w, .lit 0), (.x, .lit pc)] k).go (rw := rw) (noCalls.on M) n ρ m = .error (.outside pc) := by
          simp only [Prog.go, hn, hg, ite_false, askedPc]
        rw [hgo]
        refine ⟨fun _ => 0, fun _ _ => ?_⟩
        cases hP : P.contains pc
        · exact .inl (tr_other (α := Unit) hP)
        · right
          have h1 : (Note.div .w (.lit 0)).ok ρ = false := rfl
          have h2 : sk (code (Note.div .w (.lit 0)).why pc) = false := hs pc hP
          simp only [ite_true, Q.run, h1, h2, Bool.or_false, Bool.false_eq_true, ite_false]
          simp only [outB, tr, hP, ite_true]
          rfl
      · split at h
        · cases h
        · rename_i htr hc
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨k', hk, rfl⟩ := h
          cases hv : (noCalls.on M).p w g (argVals ρ as) with
          | none =>
            refine ⟨fun _ => 0, fun _ _ => .inl ?_⟩
            simp only [Prog.go, hv, hg, ite_false]
            exact tr_other (α := Unit) hc.1
          | some v =>
            simp only [heedB, hv] at hd
            obtain ⟨σ, h1⟩ := ih _ _ _ (ρ.set n (Val.mk w v)) m hk hd.2.2
            refine ⟨fun i => if i = n then (Val.mk w v).at64 else σ i, fun σ' h2 => ?_⟩
            obtain ⟨h3, h4⟩ := agree_up h2
            rcases h1 σ' h4 with h5 | h5
            · left; simp only [Prog.go, hv]; exact h5
            · right
              simp only [Prog.go, hv]
              rw [holdQ_run hd.1, free_run (by omega) v h3, ← h5]
              refine (fitQ_run ?_).trans (holdQ_run hd.2.1)
              exact pull_on hg hv ρ n
  | load w o k ih =>
    intro p n q ρ m h hd
    simp only [bodyQ, Option.map_eq_some_iff] at h
    obtain ⟨k', hk, rfl⟩ := h
    cases hv : ldW m (o.ev ρ .x) w with
    | none => exact ⟨fun _ => 0, fun _ _ => .inl (by simp only [Prog.go, hv]; rfl)⟩
    | some v =>
      simp only [heedB, hv] at hd
      obtain ⟨σ, h1⟩ := ih _ _ _ (ρ.set n (Val.mk w v)) m hk hd
      refine ⟨σ, fun σ' h2 => ?_⟩
      simp only [Prog.go, Q.run, hv]
      exact h1 σ' fun i hi => h2 i (by omega)
  | store w size o v k ih =>
    intro p n q ρ m h hd
    simp only [bodyQ, Option.map_eq_some_iff] at h
    obtain ⟨k', hk, rfl⟩ := h
    cases hv : stW size m (o.ev ρ .x) w (v.ev ρ w) with
    | none => exact ⟨fun _ => 0, fun _ _ => .inl (by simp only [Prog.go, hv]; rfl)⟩
    | some m' =>
      simp only [heedB, hv] at hd
      obtain ⟨σ, h1⟩ := ih _ _ _ ρ m' hk hd
      refine ⟨σ, fun σ' h2 => ?_⟩
      simp only [Prog.go, Q.run, hv]
      exact h1 σ' h2
  | loadN hf o k ih =>
    intro p n q ρ m h hd
    simp only [bodyQ, Option.map_eq_some_iff] at h
    obtain ⟨k', hk, rfl⟩ := h
    cases hv : ldN m (o.ev ρ .x) hf with
    | none => exact ⟨fun _ => 0, fun _ _ => .inl (by simp only [Prog.go, hv]; rfl)⟩
    | some v =>
      simp only [heedB, hv] at hd
      obtain ⟨σ, h1⟩ := ih _ _ _ (ρ.set n (Val.mk .w v)) m hk hd
      refine ⟨σ, fun σ' h2 => ?_⟩
      simp only [Prog.go, Q.run, hv]
      exact h1 σ' fun i hi => h2 i (by omega)
  | storeN hf size o v k ih =>
    intro p n q ρ m h hd
    simp only [bodyQ, Option.map_eq_some_iff] at h
    obtain ⟨k', hk, rfl⟩ := h
    cases hv : stN size m (o.ev ρ .x) hf (v.ev ρ .w) with
    | none => exact ⟨fun _ => 0, fun _ _ => .inl (by simp only [Prog.go, hv]; rfl)⟩
    | some m' =>
      simp only [heedB, hv] at hd
      obtain ⟨σ, h1⟩ := ih _ _ _ ρ m' hk hd
      refine ⟨σ, fun σ' h2 => ?_⟩
      simp only [Prog.go, Q.run, hv]
      exact h1 σ' h2

theorem moves_err {b : Prog} {p : Nat} (l : List Move) : ∀ (n : Nat) (q : Q) (s : Now) (e : Halt), movesQ L P z b p l n = some q → runs l s = .error e →
    tr (rw := rw) (α := α) P (.error e) = .error .fuel := by
  induction l with
  | nil => intro n q s e _ h; cases h
  | cons a t ih =>
    intro n q s e h hr
    cases a with
    | bind w r =>
      simp only [movesQ, Option.map_eq_some_iff] at h
      obtain ⟨k, hk, _⟩ := h
      exact ih _ _ _ _ hk hr
    | fop w g as =>
      simp only [movesQ] at h
      split at h
      · cases h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨k, hk, _⟩ := h
        exact ih _ _ _ _ hk hr
    | load pc l a =>
      simp only [movesQ] at h
      split at h
      · cases h
      · rename_i hc
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨k, hk, _⟩ := h
        simp only [runs, Move.run] at hr
        cases hv : l.get s.M (a.ev s.ρ .x) with
        | none => rw [hv] at hr; cases hr; exact tr_other (α := Unit) hc.1
        | some v => rw [hv] at hr; exact ih _ _ _ _ hk hr
    | store pc mw a w v =>
      simp only [movesQ] at h
      split at h
      · cases h
      · rename_i hc
        simp only [runs, Move.run] at hr
        cases hv : push s.M mw (a.ev s.ρ .x) (zx w (v.ev s.ρ w)) with
        | none => rw [hv] at hr; cases hr; exact tr_other (by simpa using hc)
        | some v =>
          rw [hv] at hr
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨k, hk, _⟩ := h
          exact ih _ _ _ _ hk hr
    | ask pc g =>
      simp only [movesQ] at h
      split at h
      · cases h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨k, hk, _⟩ := h
        simp only [runs, Move.run] at hr
        cases hv : s.ans with
        | nil => rw [hv] at hr; cases hr; rfl
        | cons x t => rw [hv] at hr; exact ih _ _ _ _ hk hr
    | deal pc g D up as =>
      simp only [movesQ] at h
      split at h
      · cases h
      · rename_i hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_false'] at hc
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨k, hk, _⟩ := h
        simp only [runs] at hr
        rcases deal_run (pc := pc) (g := g) (D := D) (up := up) hc.2 s with ⟨e', h1, h2⟩ | ⟨_, x, M, t', hp, h1⟩
        · rw [h1] at hr
          cases hr
          rcases h2 with rfl | rfl | ⟨rfl, _⟩
          · exact tr_other (α := Unit) hc.1.1
          · rfl
          · rfl
        · rw [h1] at hr
          exact ih _ _ _ _ hk hr
    | live pc a =>
      simp only [movesQ] at h
      split at h
      · cases h
      · rename_i hc
        simp only [runs, Move.run] at hr
        split at hr
        · rename_i q' hq
          split at hq
          · cases hq
          · cases hq; exact ih _ _ _ _ h hr
        · rename_i e' hq
          split at hq
          · cases hq; cases hr; exact tr_other (α := Unit) (by simpa using hc)
          · cases hq
    | free =>
      simp only [movesQ] at h
      split at h
      · cases h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨k, hk, _⟩ := h
        simp only [runs, Move.run] at hr
        cases hv : s.ans with
        | nil => rw [hv] at hr; cases hr; rfl
        | cons x t => rw [hv] at hr; exact ih _ _ _ _ hk hr

theorem moves_ok (hs : ∀ pc, P.contains pc = true → sk (code .div0 pc) = false) (G : Nat → List Val → Mem → Out rw) {b : Prog} {p : Nat} (l : List Move) :
    ∀ (n : Nat) (q : Q) (s s' : Now), s.n = n → movesQ L P z b p l n = some q → runs l s = .ok s' → heedM L l s → heedB L (noCalls.on s'.M) b s'.n s'.ρ s'.z →
      ∃ σ : Sigma, ∀ σ' : Sigma, (∀ i, n ≤ i → σ' i = σ i) →
        outB P G (b.go (noCalls.on s'.M) s'.n s'.ρ s'.z) = .error .fuel ∨ q.run sk (src σ') G n s.ρ s.z = outB P G (b.go (noCalls.on s'.M) s'.n s'.ρ s'.z) := by
  induction l with
  | nil =>
    intro n q s s' hn h hr hd hb
    cases hr
    subst hn
    exact body_sim hs G s.M b _ _ _ _ _ h hb
  | cons a t ih =>
    intro n q s s' hn h hr hd hb
    subst hn
    cases a with
    | bind w r =>
      simp only [movesQ, Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      obtain ⟨σ, h1⟩ := ih (s.n + 1) _ { s with n := s.n + 1, ρ := s.ρ.set s.n (Val.mk w (r.ev s.ρ w)) } s' rfl hk hr hd.2 hb
      exact ⟨σ, fun σ' h2 => h1 σ' fun i hi => h2 i (by omega)⟩
    | fop w g as =>
      simp only [movesQ] at h
      split at h
      · cases h
      · rename_i hg
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨k, hk, rfl⟩ := h
        obtain ⟨σ, h1⟩ := ih (s.n + 1) _ { s with n := s.n + 1, ρ := s.ρ.set s.n (Val.mk w (fopT w g (argVals s.ρ as))) } s' rfl hk hr hd.2 hb
        refine ⟨σ, fun σ' h2 => ?_⟩
        have h3 := h1 σ' fun i hi => h2 i (by omega)
        simp only [Q.run, src_high σ' w _ hg]
        exact h3
    | load pc l a =>
      simp only [movesQ] at h
      split at h
      · cases h
      · rename_i hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hc
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨k, hk, rfl⟩ := h
        simp only [runs, Move.run] at hr
        cases hv : l.get s.M (a.ev s.ρ .x) with
        | none => rw [hv] at hr; cases hr
        | some v =>
          rw [hv] at hr
          simp only [heedM, Move.run, hv, told, Nat.add_sub_cancel] at hd
          obtain ⟨σ, h1⟩ := ih (s.n + 1) _ { s with n := s.n + 1, ρ := s.ρ.set s.n (Val.mk l.wd v) } s' rfl hk hr hd.2 hb
          refine ⟨fun i => if i = s.n then (Val.mk l.wd v).at64 else σ i, fun σ' h2 => ?_⟩
          obtain ⟨h3, h4⟩ := agree_up h2
          rw [holdQ_run hd.1.1, free_run (by omega) v h3, fitQ_run (fit_ok hv s.ρ s.n), holdQ_run hd.1.2]
          exact h1 σ' h4
    | store pc mw a w v =>
      simp only [movesQ] at h
      split at h
      · cases h
      · simp only [runs, Move.run] at hr
        cases hv : push s.M mw (a.ev s.ρ .x) (zx w (v.ev s.ρ w)) with
        | none => rw [hv] at hr; cases hr
        | some M =>
          rw [hv] at hr
          simp only [heedM, Move.run, hv, told] at hd
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨k, hk, rfl⟩ := h
          obtain ⟨σ, h1⟩ := ih _ _ { s with M := M } s' rfl hk hr hd.2 hb
          exact ⟨σ, fun σ' h2 => Or.imp_right (fun h => (holdQ_run hd.1).trans h) (h1 σ' h2)⟩
    | ask pc g =>
      simp only [movesQ] at h
      split at h
      · cases h
      · rename_i hc
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨k, hk, rfl⟩ := h
        simp only [runs, Move.run] at hr
        cases hv : s.ans with
        | nil => rw [hv] at hr; cases hr
        | cons x t' =>
          rw [hv] at hr
          simp only [heedM, Move.run, hv, told, Nat.add_sub_cancel] at hd
          obtain ⟨σ, h1⟩ := ih (s.n + 2) _ ⟨s.n + 2, (s.ρ.set s.n (.x x.r)).set (s.n + 1) (.x x.d), x.on s.M, t', s.z, s.hp⟩ s' rfl hk hr hd.2 hb
          refine ⟨fun i => if i = s.n then x.r else if i = s.n + 1 then x.d else σ i, fun σ' h2 => ?_⟩
          obtain ⟨h3, h4⟩ := agree_up h2
          obtain ⟨h5, h6⟩ := agree_up (σ := σ) (σ' := σ') (n := s.n + 1) (v := x.d) h4
          rw [free_run (w := .x) (by omega) x.r h3, free_run (w := .x) (by omega) x.d h5]
          refine Or.imp_right (fun h => (holdQ_run hd.1).trans h) ?_
          exact h1 σ' h6
    | deal pc g D up as =>
      simp only [movesQ] at h
      split at h
      · cases h
      · rename_i hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_false'] at hc
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨k, hk, rfl⟩ := h
        simp only [runs] at hr
        rcases deal_run (pc := pc) (g := g) (D := D) (up := up) hc.2 s with ⟨e', h1, _⟩ | ⟨_, x, M, t', hp, h1⟩
        · rw [h1] at hr; cases hr
        · rw [h1] at hr
          simp only [heedM, h1, told, Nat.add_sub_cancel] at hd
          obtain ⟨σ, h1⟩ := ih (s.n + 2) _ ⟨s.n + 2, (s.ρ.set s.n (.x x.r)).set (s.n + 1) (.x x.d), M, t', s.z, hp⟩ s' rfl hk hr hd.2 hb
          refine ⟨fun i => if i = s.n then x.r else if i = s.n + 1 then x.d else σ i, fun σ' h2 => ?_⟩
          obtain ⟨h3, h4⟩ := agree_up h2
          obtain ⟨h5, h6⟩ := agree_up (σ := σ) (σ' := σ') (n := s.n + 1) (v := x.d) h4
          rw [free_run (w := .x) (by omega) x.r h3, free_run (w := .x) (by omega) x.d h5]
          refine Or.imp_right (fun h => (holdQ_run hd.1).trans h) ?_
          exact h1 σ' h6
    | live pc a =>
      simp only [movesQ] at h
      split at h
      · cases h
      · simp only [runs, Move.run] at hr
        simp only [heedM, Move.run] at hd
        split at hr
        · rename_i q' hq
          split at hq
          · cases hq
          · rename_i hz
            cases hq
            rw [ite_eq_right hz] at hd
            exact ih s.n _ s s' rfl h hr hd.2 hb
        · cases hr
    | free =>
      simp only [movesQ] at h
      split at h
      · cases h
      · rename_i hc
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨k, hk, rfl⟩ := h
        simp only [runs, Move.run] at hr
        cases hv : s.ans with
        | nil => rw [hv] at hr; cases hr
        | cons x t' =>
          rw [hv] at hr
          simp only [heedM, Move.run, hv] at hd
          obtain ⟨σ, h1⟩ := ih (s.n + 1) _ { s with n := s.n + 1, ρ := s.ρ.set s.n (.x x.r), ans := t' } s' rfl hk hr hd.2 hb
          refine ⟨fun i => if i = s.n then x.r else σ i, fun σ' h2 => ?_⟩
          obtain ⟨h3, h4⟩ := agree_up h2
          rw [free_run (w := .x) (by omega) x.r h3]
          exact h1 σ' h4

end A64Safe.Chk
