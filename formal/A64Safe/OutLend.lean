import A64Safe.Raise
import A64Safe.DealRun
import A64Run.KnowRule
import A64Run.Narrow
import A64Run.MemS

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.All

open A64 A64Run

def src (σ : Nat → BitVec 64) : Calls where
  t := fun w g as => if fbase ≤ g then fopT w g as else of64 w (σ g)
  p := fun _ _ _ => none

def bad (p : Nat) : Q := .store p .x 0 (.lit 0) (.lit 0) (.ret (.lit 0))

def Trap {rw : Width} (x : Out rw) : Prop := ∃ y pc, x = .error (.at y pc)

def mvQ (p c : Nat) : Q → Q
  | .ret e => .ret (mvE p c e)
  | .bind w r k => .bind w (mvR p c r) (mvQ p c k)
  | .ite g t f => .ite (mvC p c g) (mvQ p c t) (mvQ p c f)
  | .jump h as => .jump h (mvA p c as)
  | .callT w g as k => if fbase ≤ g then .callT w g (mvA p c as) (mvQ p c k) else if g + c < fbase then .callT w (g + c) (mvA p c as) (mvQ p c k) else bad 0
  | .callP pc w g as k => .callP pc w g (mvA p c as) (mvQ p c k)
  | .load pc w z o k => .load pc w z (mvE p c o) (mvQ p c k)
  | .store pc w z o v k => .store pc w z (mvE p c o) (mvE p c v) (mvQ p c k)
  | .loadN pc h z o k => .loadN pc h z (mvE p c o) (mvQ p c k)
  | .storeN pc h z o v k => .storeN pc h z (mvE p c o) (mvE p c v) (mvQ p c k)
  | .note pc t k => .note pc (mvN p c t) (mvQ p c k)

structure Piece where
  z : Nat
  e : E
  cs : List MemWidth
  len : Nat
  rd : Bool
  wr : Bool
  deriving DecidableEq, Repr

def total : List MemWidth → Nat
  | [] => 0
  | c :: t => c.bytes + total t

def offE (e : E) (j : Nat) : E := match e with
  | .lit a => .lit ((a + j) % 2 ^ 64)
  | e => .bin .add e (.lit j)

def rdQ (pc z : Nat) (mw : MemWidth) (o : E) (k : Q) : Q := match mw with
  | .b => .loadN pc false z o k
  | .h => .loadN pc true z o k
  | .w => .load pc .w z o k
  | .x => .load pc .x z o k

def wrQ (pc z : Nat) (mw : MemWidth) (o v : E) (k : Q) : Q := match mw with
  | .b => .storeN pc false z o v k
  | .h => .storeN pc true z o v k
  | .w => .store pc .w z o v k
  | .x => .store pc .x z o v k

def readsQ (pc z : Nat) (e : E) : List MemWidth → Nat → Nat → (Nat → Q) → Q
  | [], _, n, k => k n
  | c :: t, j, n, k => rdQ pc z c (offE e j) (readsQ pc z e t (j + c.bytes) (n + 1) k)

def fillsQ (pc z : Nat) (e : E) : List MemWidth → Nat → Nat → (Nat → Q) → Q
  | [], _, n, k => k n
  | c :: t, j, n, k =>
    if n < fbase then .callT c.toWidth n [] (wrQ pc z c (offE e j) (.var c.toWidth n) (fillsQ pc z e t (j + c.bytes) (n + 1) k)) else bad pc

def loadsP (pc : Nat) : List Piece → Nat → (Nat → Q) → Q
  | [], n, k => k n
  | p :: t, n, k =>
    if p.rd then readsQ pc p.z p.e p.cs 0 n fun n' => .note pc (.args [(.x, p.e)] ⟨[(0, p.z - p.len)], []⟩) (loadsP pc t n' k)
    else loadsP pc t n k

def storesP (pc : Nat) : List Piece → Nat → (Nat → Q) → Q
  | [], n, k => k n
  | p :: t, n, k => if p.wr then fillsQ pc p.z p.e p.cs 0 n fun n' => storesP pc t n' k else storesP pc t n k

def litOfG : Option Given → Option Nat
  | some (.val w (.lit n)) => some (n % 2 ^ w.bits)
  | _ => none

def litSize (as : List Given) : Size → Option Nat
  | .lit n => some n
  | .arg i => litOfG as[i]?
  | .add a b => (litSize as a).bind fun x => (litSize as b).map fun y => x + y
  | .mul a b => (litSize as a).bind fun x => (litSize as b).map fun y => x * y
  | .sub a b => (litSize as a).bind fun x => (litSize as b).map fun y => x - y
  | .min a b => (litSize as a).bind fun x => (litSize as b).map fun y => Nat.min x y
  | _ => none

def cutL (n : Nat) : List MemWidth :=
  List.replicate (n / 8) .x ++ (if 4 ≤ n % 8 then [.w] else []) ++ (if 2 ≤ n % 4 then [.h] else []) ++ if n % 2 = 1 then [.b] else []

def sureOn (as : List Given) (L : Nat) : Option Size → Bool
  | none => true
  | some f => match litSize as f with
    | some k => decide (L ≤ k)
    | none => false

structure Sym where
  z : Nat
  e : E
  s : Nat
  c : E
  deriving DecidableEq, Repr

def cntE : Option Given → Option E
  | some (.val .w e) => some (.low e)
  | some (.val .x e) => some e
  | _ => none

def sizeE (as : List Given) : Size → Option (Nat × E)
  | .arg i => (cntE as[i]?).map fun e => (1, e)
  | .mul (.lit s) (.arg i) => (cntE as[i]?).map fun e => (s, e)
  | _ => none

def symOf (n : Nat) (as : List Given) (p : Span) : Option Sym :=
  match as[p.at_]?, p.off, sizeE as p.size with
  | some (.own z e), .lit a, some (s, c) =>
    if p.wr = false ∧ p.zero = false ∧ p.when_ = .tt ∧ litSize as p.size = none ∧ 0 < s ∧ z < 2 ^ 63 ∧ ebelow n (offE e a) = true ∧ ebelow n c = true ∧ p.stop = false then some ⟨z, offE e a, s, c⟩ else none
  | _, _, _ => none

def symsQ (pc : Nat) : List Sym → Nat → (Nat → Q) → Q
  | [], n, k => k n
  | r :: t, n, k =>
    .note pc (.args [(.x, r.e), (.x, r.c)] ⟨[(0, r.z), (0, r.z / r.s)], [⟨.x, ⟨0, [(0, 1), (1, r.s)]⟩, 0, r.z⟩]⟩)
      (if n < fbase then .callT .x n [] (.ite (.cmp .ult .x (.var .x n) (.bin .mul r.c (.lit r.s))) (.loadN pc false r.z (.bin .add r.e (.var .x n)) (.ret (.lit 0))) (symsQ pc t (n + 1) k)) else bad pc)

def lendQ (pc : Nat) (rs : List Sym) (ps : List Piece) (n : Nat) (k : Q) : Q :=
  symsQ pc rs n fun n0 => loadsP pc ps n0 fun n1 => storesP pc ps n1 fun n2 => mvQ n (n2 - n) k

def pieceOf (n : Nat) (as : List Given) (p : Span) : Option (List Piece) :=
  match as[p.at_]? with
  | some (.own z e) => if (symOf n as p).isSome then some [] else match p.off, litSize as p.size with
    | .lit a, some L =>
      let o := offE e a
      let cs := cutL L
      if p.when_ = .tt ∧ p.zero = false ∧ 0 < L ∧ L ≤ 4096 ∧ L ≤ z ∧ z < 2 ^ 64 ∧ total cs = L ∧ ebelow n o = true ∧ p.stop = false then
        some [⟨z, o, cs, L, !p.wr || !sureOn as L p.fill, p.wr⟩]
      else none
    | _, _ => none
  | _ => some []

def piecesOf (n : Nat) (as : List Given) : List Span → Option (List Piece)
  | [] => some []
  | p :: t => (pieceOf n as p).bind fun l => (piecesOf n as t).map (l ++ ·)

def ownAt (as : List Given) (i : Nat) : Bool := match as[i]? with
  | some (.own _ _) => true
  | _ => false

def spotOf (as : List Given) (p : Span) : Option (Nat × Nat) :=
  if p.stop then none else match as[p.at_]?, p.off, litSize as p.size with
  | some (.own _ (.lit e)), .lit a, some L => some ((e + a) % 2 ^ 64, L)
  | _, _, _ => none

def farOf (as : List Given) (p q : Span) : Bool :=
  !(ownAt as p.at_ && ownAt as q.at_) || match spotOf as p, spotOf as q with
    | some (a, k), some (b, l) => clear (BitVec.ofNat 64 a) k (BitVec.ofNat 64 b) l
    | _, _ => false

def lendOf (n : Nat) (as : List Given) (D : Deal) : Option (List Piece) :=
  if D.cells.isEmpty && D.strs.all (fun i => !ownAt as i) && D.apart.all fun (i, j) => match D.spans[i]?, D.spans[j]? with
      | some p, some q => farOf as p q
      | _, _ => true then piecesOf n as D.spans
  else none

theorem len_plain {M z : Mem} {vs : List Got} {p : Span} (h : p.stop = false ∨ p.wr = true) : p.len M z vs = p.size.ev M z vs 0 := by
  have h1 : p.till = false := by
    unfold Span.till
    rcases h with h | h
    · rw [h]; rfl
    · rw [h, Bool.not_true, Bool.and_false]
  unfold Span.len
  rw [h1]

def evx (e : E) (ρ : Env) : BitVec 64 := e.ev ρ .x

def patch (m : Mem) (a : BitVec 64) (n : Nat) (g : BitVec 64 → BitVec 8) : Mem := fun x => if (x - a).toNat < n then some (g x) else m x

def patches (ρ : Env) (g : BitVec 64 → BitVec 8) : List Piece → Mem → Mem
  | [], m => m
  | p :: t, m => patches ρ g t (if p.wr then patch m (evx p.e ρ) p.len g else m)

theorem patches_at (ρ : Env) (g : BitVec 64 → BitVec 8) (x : BitVec 64) : ∀ (ps : List Piece) (m : Mem),
    patches ρ g ps m x = if (ps.any fun p => p.wr && decide ((x - evx p.e ρ).toNat < p.len)) = true then some (g x) else m x
  | [], m => rfl
  | p :: t, m => by
    unfold patches
    rw [patches_at ρ g x t, List.any_cons]
    cases h1 : (t.any fun p => p.wr && decide ((x - evx p.e ρ).toNat < p.len)) with
    | true => rw [Bool.or_true]; exact (ite_eq_left rfl).trans (ite_eq_left rfl).symm
    | false =>
      rw [Bool.or_false, ite_eq_right Bool.false_ne_true]
      cases p.wr with
      | false => rfl
      | true =>
        show patch m (evx p.e ρ) p.len g x = _
        unfold patch
        rw [Bool.true_and]
        by_cases h : (x - evx p.e ρ).toNat < p.len
        · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
        · rw [ite_eq_right h, ite_eq_right (by rw [decide_eq_false h]; exact Bool.false_ne_true)]

def pack (f : Nat → BitVec 8) : Nat → BitVec 64
  | 0 => 0#64
  | k + 1 => pack f k ||| ((f k).setWidth 64 <<< (8 * k))

theorem pack_bit (f : Nat → BitVec 8) (i j : Nat) (hi : i < 8) (hj : j < 8) : ∀ k, k ≤ 8 → (pack f k).getLsbD (8 * i + j) = (decide (i < k) && (f i).getLsbD j) := by
  intro k
  induction k with
  | zero => intro _; simp [pack]
  | succ k ih =>
    intro hk
    unfold pack
    rw [BitVec.getLsbD_or, ih (by omega), BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have h64 : 8 * i + j < 64 := by omega
    rcases Nat.lt_trichotomy i k with h | h | h
    · rw [decide_eq_true h, decide_eq_true (show i < k + 1 by omega), decide_eq_true (show 8 * i + j < 8 * k by omega)]
      simp
    · subst h
      rw [decide_eq_false (Nat.lt_irrefl i), decide_eq_true (Nat.lt_succ_self i), decide_eq_false (show ¬ 8 * i + j < 8 * i by omega), decide_eq_true h64,
        show 8 * i + j - 8 * i = j by omega, decide_eq_true (show j < 64 by omega)]
      simp
    · rw [decide_eq_false (show ¬ i < k by omega), decide_eq_false (show ¬ i < k + 1 by omega), decide_eq_false (show ¬ 8 * i + j < 8 * k by omega),
        BitVec.getLsbD_of_ge (f k) (8 * i + j - 8 * k) (by omega)]
      simp

theorem pack_byte (f : Nat → BitVec 8) (i : Nat) (hi : i < 8) : byteOf (pack f 8) i = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_byteOf _ _ _ hj, pack_bit f i j hi hj 8 (Nat.le_refl _), decide_eq_true hi, Bool.true_and]

theorem wr_low (m : Mem) (a v : BitVec 64) (mw : MemWidth) : wr m a mw.bytes (zx mw.toWidth (of64 mw.toWidth v)) = wr m a mw.bytes v := by
  funext x
  unfold wr
  split
  · rename_i h
    rw [byteOf_zx _ _ _ (Nat.lt_of_lt_of_le h (mwb_pos mw).2)]
  · rfl

theorem offE_ev (e : E) (j : Nat) (ρ : Env) : (offE e j).ev ρ .x = evx e ρ + BitVec.ofNat 64 j := by
  cases e with
  | lit a =>
    show BitVec.ofNat 64 ((a + j) % 2 ^ 64) = BitVec.ofNat 64 a + BitVec.ofNat 64 j
    rw [ofNat_add64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]
  | _ => rfl

theorem offE_below {n : Nat} {e : E} (h : ebelow n e = true) (j : Nat) : ebelow n (offE e j) = true := by
  cases e with
  | lit a => rfl
  | _ => exact Bool.and_eq_true_iff.2 ⟨h, rfl⟩

def Temp (n0 n : Nat) (ρ' ρ : Env) : Prop := ∀ i, i < n0 ∨ n ≤ i → ρ' i = ρ i

theorem Temp.set {n0 n : Nat} {ρ' ρ : Env} (h : Temp n0 n ρ' ρ) (hn : n0 ≤ n) (v : Val) : Temp n0 (n + 1) (ρ'.set n v) ρ := by
  intro i hi
  rw [← h i (by omega)]
  unfold Env.set
  rw [show Nat.beq i n = false from Bool.eq_false_iff.2 fun c => by have := Nat.eq_of_beq_eq_true c; omega]
  rfl

theorem Temp.ev {n0 n : Nat} {ρ' ρ : Env} (h : Temp n0 n ρ' ρ) {e : E} (he : ebelow n0 e = true) : evx e ρ' = evx e ρ :=
  ev_agree (fun i hi => h i (.inl hi)) e he .x

def Blank (n : Nat) (ρ : Env) : Prop := ∀ i, n ≤ i → ρ i = .x 0#64

theorem Blank.set {n : Nat} {ρ : Env} (h : Blank n ρ) (v : Val) : Blank (n + 1) (ρ.set n v) := by
  intro i hi
  unfold Env.set
  rw [show Nat.beq i n = false from Bool.eq_false_iff.2 fun c => by have := Nat.eq_of_beq_eq_true c; omega]
  exact h i (by omega)

theorem blank_env (as : List Val) : Blank as.length (envOf as) := by
  intro i hi
  unfold envOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

theorem Temp.moved {n T : Nat} {ρ' ρ : Env} (h : Temp n (n + T) ρ' ρ) (hb : Blank n ρ) : Moved n T ρ ρ' := by
  intro i
  split
  · rename_i hi; exact h i (.inl hi)
  · rename_i hi
    rw [h (i + T) (.inr (by omega)), hb i (by omega), hb (i + T) (by omega)]

section

variable {rw : Width} {sk : List Nat} {F : Nat → List Val → Mem → Out rw} {σ : Nat → BitVec 64}

theorem bad_run {C : Calls} (p n : Nat) (ρ : Env) (m : Mem) : Trap ((bad p).run (rw := rw) sk.contains C F n ρ m) := by
  refine ⟨.wild, p, ?_⟩
  simp only [bad, Q.run]
  have : stW 0 m ((E.lit 0).ev ρ .x) .x ((E.lit 0).ev ρ .x) = none := by
    show st64 0 m _ _ = none
    unfold st64
    rw [ite_eq_right (by omega)]
  rw [this]

theorem set_same (ρ : Env) (n : Nat) (v : Val) : (ρ.set n v) n = v := by
  unfold Env.set
  rw [show Nat.beq n n = true from Nat.beq_refl n]
  rfl

theorem var_set (ρ : Env) (n : Nat) (w : Width) (v : BitVec w.bits) : (E.var w n).ev (ρ.set n (Val.mk w v)) w = v := by
  cases w <;> simp only [E.ev, set_same, Val.mk, Val.at32, Val.at64, of32, of64]

theorem mvQ_run {p c : Nat} (hk : sk = []) (q : Q) : ∀ {n : Nat} {ρ ρ' : Env} {m : Mem}, p ≤ n → Moved p c ρ ρ' →
    (mvQ p c q).run (rw := rw) sk.contains (src σ) F (n + c) ρ' m = q.run sk.contains (src fun i => σ (i + c)) F n ρ m ∨
      Trap ((mvQ p c q).run (rw := rw) sk.contains (src σ) F (n + c) ρ' m) := by
  subst hk
  have next {n : Nat} : n + c + 1 = n + 1 + c := by omega
  induction q with
  | ret e => intro n ρ ρ' m _ h; exact .inl (congrArg Except.ok (mvE_ev h e rw))
  | jump h as =>
    intro n ρ ρ' m _ hm
    refine .inl ?_
    simp only [mvQ, Q.run, mvA_ev hm]
  | bind w r k ih =>
    intro n ρ ρ' m hn h
    simp only [mvQ, Q.run, mvR_ev h, next]
    exact ih (by omega) (h.set hn _)
  | ite g t f iht ihf =>
    intro n ρ ρ' m hn h
    simp only [mvQ, Q.run, mvC_ev h]
    split
    · exact iht hn h
    · exact ihf hn h
  | callT w g as k ih =>
    intro n ρ ρ' m hn h
    unfold mvQ
    split
    · rename_i hg
      have e (σ : Nat → BitVec 64) (as : List Val) : (src σ).t w g as = fopT w g as := ite_eq_left hg
      simp only [Q.run, e, mvA_ev h, next]
      exact ih (by omega) (h.set hn _)
    · split
      · rename_i hg hc
        have e1 : (src σ).t w (g + c) (argVals ρ' (mvA p c as)) = of64 w (σ (g + c)) := ite_eq_right (by omega)
        have e2 : (src fun i => σ (i + c)).t w g (argVals ρ as) = of64 w (σ (g + c)) := ite_eq_right hg
        simp only [Q.run, e1, e2, next]
        exact ih (by omega) (h.set hn _)
      · exact .inr (bad_run _ _ _ _)
  | callP pc w g as k ih => intro n ρ ρ' m hn h; exact .inl rfl
  | load pc w z o k ih =>
    intro n ρ ρ' m hn h
    simp only [mvQ, Q.run, mvE_ev h, next]
    split
    · exact ih (by omega) (h.set hn _)
    · exact .inl rfl
  | store pc w z o v k ih =>
    intro n ρ ρ' m hn h
    simp only [mvQ, Q.run, mvE_ev h]
    split
    · exact ih hn h
    · exact .inl rfl
  | loadN pc hf z o k ih =>
    intro n ρ ρ' m hn h
    simp only [mvQ, Q.run, mvE_ev h, next]
    split
    · exact ih (by omega) (h.set hn _)
    · exact .inl rfl
  | storeN pc hf z o v k ih =>
    intro n ρ ρ' m hn h
    simp only [mvQ, Q.run, mvE_ev h]
    split
    · exact ih hn h
    · exact .inl rfl
  | note pc t k ih =>
    intro n ρ ρ' m hn h
    simp only [mvQ, Q.run, mvN_ok h, mvN_why]
    split
    · exact ih hn h
    · exact .inl rfl

theorem rdQ_run {C : Calls} (pc z : Nat) (mw : MemWidth) (o : E) (k : Q) (n : Nat) (ρ : Env) (m : Mem) :
    Trap ((rdQ pc z mw o k).run (rw := rw) sk.contains C F n ρ m) ∨ ∃ v, ldM m (o.ev ρ .x) mw = some v ∧
      (rdQ pc z mw o k).run (rw := rw) sk.contains C F n ρ m = k.run sk.contains C F (n + 1) (ρ.set n (Val.mk mw.toWidth v)) m := by
  cases mw <;> simp only [rdQ, Q.run, ldM, MemWidth.toWidth] <;> split <;> first
    | exact .inr ⟨_, by assumption, rfl⟩
    | exact .inl ⟨_, _, rfl⟩

theorem wrQ_run {C : Calls} (pc z : Nat) (mw : MemWidth) (o v : E) (k : Q) (n : Nat) (ρ : Env) (m : Mem) :
    (∀ F, Trap ((wrQ pc z mw o v k).run (rw := rw) sk.contains C F n ρ m)) ∨ (o.ev ρ .x).toNat + mw.bytes ≤ z ∧
      ∀ F, (wrQ pc z mw o v k).run (rw := rw) sk.contains C F n ρ m =
        k.run sk.contains C F n ρ (wr m (o.ev ρ .x) mw.bytes (zx mw.toWidth (v.ev ρ mw.toWidth))) := by
  cases mw with
  | b =>
    cases hs : stN z m (o.ev ρ .x) false (v.ev ρ .w) with
    | none => exact .inl fun F => ⟨.wild, pc, by simp only [wrQ, Q.run, hs]⟩
    | some m' =>
      obtain ⟨h1, h2⟩ := stM_wr .b z m m' _ _ hs
      have e (F : Nat → List Val → Mem → Out rw) : (wrQ pc z .b o v k).run (rw := rw) sk.contains C F n ρ m = k.run sk.contains C F n ρ m' := by simp only [wrQ, Q.run, hs]
      exact .inr ⟨h1, fun F => (e F).trans (congrArg (fun m => k.run sk.contains C F n ρ m) h2)⟩
  | h =>
    cases hs : stN z m (o.ev ρ .x) true (v.ev ρ .w) with
    | none => exact .inl fun F => ⟨.wild, pc, by simp only [wrQ, Q.run, hs]⟩
    | some m' =>
      obtain ⟨h1, h2⟩ := stM_wr .h z m m' _ _ hs
      have e (F : Nat → List Val → Mem → Out rw) : (wrQ pc z .h o v k).run (rw := rw) sk.contains C F n ρ m = k.run sk.contains C F n ρ m' := by simp only [wrQ, Q.run, hs]
      exact .inr ⟨h1, fun F => (e F).trans (congrArg (fun m => k.run sk.contains C F n ρ m) h2)⟩
  | w =>
    cases hs : stW z m (o.ev ρ .x) .w (v.ev ρ .w) with
    | none => exact .inl fun F => ⟨.wild, pc, by simp only [wrQ, Q.run, hs]⟩
    | some m' =>
      obtain ⟨h1, h2⟩ := stM_wr .w z m m' _ _ hs
      have e (F : Nat → List Val → Mem → Out rw) : (wrQ pc z .w o v k).run (rw := rw) sk.contains C F n ρ m = k.run sk.contains C F n ρ m' := by simp only [wrQ, Q.run, hs]
      exact .inr ⟨h1, fun F => (e F).trans (congrArg (fun m => k.run sk.contains C F n ρ m) h2)⟩
  | x =>
    cases hs : stW z m (o.ev ρ .x) .x (v.ev ρ .x) with
    | none => exact .inl fun F => ⟨.wild, pc, by simp only [wrQ, Q.run, hs]⟩
    | some m' =>
      obtain ⟨h1, h2⟩ := stM_wr .x z m m' _ _ hs
      have e (F : Nat → List Val → Mem → Out rw) : (wrQ pc z .x o v k).run (rw := rw) sk.contains C F n ρ m = k.run sk.contains C F n ρ m' := by simp only [wrQ, Q.run, hs]
      exact .inr ⟨h1, fun F => (e F).trans (congrArg (fun m => k.run sk.contains C F n ρ m) h2)⟩

theorem ldM_got {m : Mem} {o : BitVec 64} : ∀ {mw : MemWidth} {v : BitVec mw.toWidth.bits}, ldM m o mw = some v → ∀ i, i < mw.bytes → (m (o + BitVec.ofNat 64 i)).isSome = true := by
  have r32 {o : BitVec 64} {v : BitVec 32} (h : ld32 m o = some v) : ∀ i, i < 4 → (m (o + BitVec.ofNat 64 i)).isSome = true := by
    unfold ld32 State.readU32 at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b0, h0, b1, h1, b2, h2, b3, h3, _⟩ := h
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [show o + BitVec.ofNat 64 0 = o by simp]; exact Option.isSome_iff_exists.2 ⟨_, h0⟩
    · exact Option.isSome_iff_exists.2 ⟨_, h1⟩
    · exact Option.isSome_iff_exists.2 ⟨_, h2⟩
    · exact Option.isSome_iff_exists.2 ⟨_, h3⟩
  intro mw v h i hi
  cases mw with
  | b =>
    obtain ⟨v, h⟩ : ∃ v : BitVec 32, ldN m o false = some v := ⟨v, h⟩
    simp only [ldN, State.readU8, Option.map_eq_some_iff] at h
    obtain ⟨b, h0, _⟩ := h
    have hi : i < 1 := hi
    rw [show i = 0 by omega, show o + BitVec.ofNat 64 0 = o by simp]
    exact Option.isSome_iff_exists.2 ⟨_, h0⟩
  | h =>
    obtain ⟨v, h⟩ : ∃ v : BitVec 32, ldN m o true = some v := ⟨v, h⟩
    simp only [ldN, State.readU16, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, ⟨b0, h0, b1, h1, _⟩, _⟩ := h
    have hi : i < 2 := hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [show o + BitVec.ofNat 64 0 = o by simp]; exact Option.isSome_iff_exists.2 ⟨_, h0⟩
    · exact Option.isSome_iff_exists.2 ⟨_, h1⟩
  | w => exact r32 (show ld32 m o = some v from h) i hi
  | x =>
    obtain ⟨v, h⟩ : ∃ v : BitVec 64, ld64 m o = some v := ⟨v, h⟩
    unfold ld64 State.readU64 at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, h0, _, h1, _⟩ := h
    have hi : i < 8 := hi
    rcases Nat.lt_or_ge i 4 with h4 | h4
    · exact r32 h0 i h4
    · have := r32 h1 (i - 4) (by omega)
      rwa [show (4#64) = BitVec.ofNat 64 4 from rfl, add_off, show 4 + (i - 4) = i by omega] at this

theorem reads_run {C : Calls} {pc z n0 : Nat} {e : E} {k : Nat → Q} {ρ : Env} {m : Mem} (he : ebelow n0 e = true) : ∀ (cs : List MemWidth) (j : Nat) {n : Nat} {ρ' : Env},
    n0 ≤ n → Temp n0 n ρ' ρ → Trap ((readsQ pc z e cs j n k).run (rw := rw) sk.contains C F n ρ' m) ∨
      ∃ ρ'', Temp n0 (n + cs.length) ρ'' ρ ∧ (∀ i, i < total cs → (m (evx e ρ + BitVec.ofNat 64 (j + i))).isSome = true) ∧
        (readsQ pc z e cs j n k).run (rw := rw) sk.contains C F n ρ' m = (k (n + cs.length)).run sk.contains C F (n + cs.length) ρ'' m
  | [], j, n, ρ', hn, ht => .inr ⟨ρ', ht, fun i hi => absurd hi (Nat.not_lt_zero i), rfl⟩
  | c :: t, j, n, ρ', hn, ht => by
    unfold readsQ
    rcases rdQ_run (rw := rw) (sk := sk) (F := F) (C := C) pc z c (offE e j) (readsQ pc z e t (j + c.bytes) (n + 1) k) n ρ' m with h | ⟨v, h1, h2⟩
    · exact .inl h
    · rw [offE_ev, ht.ev he] at h1
      rw [h2]
      rcases reads_run he t (j + c.bytes) (by omega) (ht.set hn (Val.mk c.toWidth v)) with h3 | ⟨ρ'', h3, h4, h5⟩
      · exact .inl h3
      · rw [show n + 1 + t.length = n + (c :: t).length by rw [List.length_cons]; omega] at h3 h5
        refine .inr ⟨ρ'', h3, fun i hi => ?_, h5⟩
        have hi : i < c.bytes + total t := hi
        rcases Nat.lt_or_ge i c.bytes with h6 | h6
        · have := ldM_got h1 i h6
          rwa [add_off] at this
        · have := h4 (i - c.bytes) (by omega)
          rwa [show j + c.bytes + (i - c.bytes) = j + i by omega] at this

def fillM (σ : Nat → BitVec 64) (o : BitVec 64) : List MemWidth → Nat → Nat → Mem → Mem
  | [], _, _, m => m
  | c :: t, j, n, m => fillM σ o t (j + c.bytes) (n + 1) (wr m (o + BitVec.ofNat 64 j) c.bytes (σ n))

theorem next_off {o : BitVec 64} {j b z : Nat} (h : (o + BitVec.ofNat 64 j).toNat + b ≤ z) (hz : z < 2 ^ 64) :
    (o + BitVec.ofNat 64 (j + b)).toNat = (o + BitVec.ofNat 64 j).toNat + b := by
  rw [← add_off, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem fills_run {pc z n0 : Nat} {e : E} {k : Nat → Q} {ρ : Env} (hz : z < 2 ^ 64) (he : ebelow n0 e = true) : ∀ (cs : List MemWidth) (j : Nat) {n : Nat} {ρ' : Env} {m : Mem},
    n0 ≤ n → Temp n0 n ρ' ρ → Trap ((fillsQ pc z e cs j n k).run (rw := rw) sk.contains (src σ) F n ρ' m) ∨
      ∃ ρ'', Temp n0 (n + cs.length) ρ'' ρ ∧ (cs ≠ [] → (evx e ρ + BitVec.ofNat 64 j).toNat + total cs ≤ z) ∧
        (fillsQ pc z e cs j n k).run (rw := rw) sk.contains (src σ) F n ρ' m =
          (k (n + cs.length)).run sk.contains (src σ) F (n + cs.length) ρ'' (fillM σ (evx e ρ) cs j n m)
  | [], j, n, ρ', m, hn, ht => .inr ⟨ρ', ht, fun h => absurd rfl h, rfl⟩
  | c :: t, j, n, ρ', m, hn, ht => by
    unfold fillsQ
    split
    · rename_i hf
      have h0 : (src σ).t c.toWidth n (argVals ρ' []) = of64 c.toWidth (σ n) := ite_eq_right (by omega)
      have ht1 := ht.set hn (Val.mk c.toWidth (of64 c.toWidth (σ n)))
      have step : (Q.callT c.toWidth n [] (wrQ pc z c (offE e j) (.var c.toWidth n) (fillsQ pc z e t (j + c.bytes) (n + 1) k))).run (rw := rw) sk.contains (src σ) F n ρ' m =
          (wrQ pc z c (offE e j) (.var c.toWidth n) (fillsQ pc z e t (j + c.bytes) (n + 1) k)).run sk.contains (src σ) F (n + 1)
            (ρ'.set n (Val.mk c.toWidth (of64 c.toWidth (σ n)))) m := by
        simp only [Q.run, h0]
      rw [step]
      rcases wrQ_run (rw := rw) (sk := sk) (C := src σ) pc z c (offE e j) (.var c.toWidth n) (fillsQ pc z e t (j + c.bytes) (n + 1) k) (n + 1)
        (ρ'.set n (Val.mk c.toWidth (of64 c.toWidth (σ n)))) m with h | ⟨h1, h2⟩
      · exact .inl (h F)
      · rw [offE_ev, ht1.ev he] at h1
        rw [offE_ev, ht1.ev he, var_set, wr_low] at h2
        rw [h2 F]
        rcases fills_run hz he t (j + c.bytes) (by omega) ht1 with h3 | ⟨ρ'', h3, h4, h5⟩
        · exact .inl h3
        · rw [show n + 1 + t.length = n + (c :: t).length by rw [List.length_cons]; omega] at h3 h5
          refine .inr ⟨ρ'', h3, fun _ => ?_, h5⟩
          show _ + (c.bytes + total t) ≤ z
          cases t with
          | nil => exact h1
          | cons d t =>
            have h6 := h4 (List.cons_ne_nil _ _)
            rw [next_off h1 hz] at h6
            omega
    · exact .inl (bad_run _ _ _ _)

theorem fill_patch (g : BitVec 64 → BitVec 8) (o : BitVec 64) : ∀ (cs : List MemWidth) (j n : Nat), total cs ≤ 2 ^ 64 →
    ∃ σ : Nat → BitVec 64, ∀ σ', (∀ i, n ≤ i → i < n + cs.length → σ' i = σ i) → ∀ m, fillM σ' o cs j n m = patch m (o + BitVec.ofNat 64 j) (total cs) g
  | [], j, n, _ => ⟨fun _ => 0#64, fun σ' _ m => rfl⟩
  | c :: t, j, n, hl => by
    have hl : c.bytes + total t ≤ 2 ^ 64 := hl
    obtain ⟨σ, h⟩ := fill_patch g o t (j + c.bytes) (n + 1) (by omega)
    refine ⟨fun i => if i = n then pack (fun i => g (o + BitVec.ofNat 64 j + BitVec.ofNat 64 i)) 8 else σ i, fun σ' hs m => ?_⟩
    have h1 := h σ' (fun i h1 h2 => (hs i (by omega) (by rw [List.length_cons]; omega)).trans (ite_eq_right (by omega)))
    have h2 : σ' n = pack (fun i => g (o + BitVec.ofNat 64 j + BitVec.ofNat 64 i)) 8 :=
      (hs n (Nat.le_refl _) (by rw [List.length_cons]; omega)).trans (ite_eq_left rfl)
    show fillM σ' o t (j + c.bytes) (n + 1) (wr m (o + BitVec.ofNat 64 j) c.bytes (σ' n)) = _
    rw [h1, h2]
    funext x
    show patch (wr m (o + BitVec.ofNat 64 j) c.bytes _) (o + BitVec.ofNat 64 (j + c.bytes)) (total t) g x = patch m (o + BitVec.ofNat 64 j) (c.bytes + total t) g x
    have hb := mwb_le c
    rw [← add_off]
    unfold patch wr
    have e1 : (x - (o + BitVec.ofNat 64 j + BitVec.ofNat 64 c.bytes)) = x - (o + BitVec.ofNat 64 j) - BitVec.ofNat 64 c.bytes := by bv_omega
    rw [e1]
    have hx := add_of_sub x (o + BitVec.ofNat 64 j)
    have e2 : (x - (o + BitVec.ofNat 64 j) - BitVec.ofNat 64 c.bytes).toNat = ((x - (o + BitVec.ofNat 64 j)).toNat + (2 ^ 64 - c.bytes)) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [e2]
    have hlt := (x - (o + BitVec.ofNat 64 j)).isLt
    generalize hd : (x - (o + BitVec.ofNat 64 j)).toNat = d at hx hlt ⊢
    by_cases h3 : d < c.bytes
    · rw [ite_eq_left (show d < c.bytes + total t by omega)]
      rw [ite_eq_right (by omega), ite_eq_left h3, pack_byte _ _ (by omega), ← hx]
    · by_cases h4 : d < c.bytes + total t
      · rw [ite_eq_left h4, ite_eq_left (by omega)]
      · rw [ite_eq_right h4, ite_eq_right (by omega), ite_eq_right h3]

def countR : List Piece → Nat
  | [] => 0
  | p :: t => (if p.rd then p.cs.length else 0) + countR t

def countW : List Piece → Nat
  | [] => 0
  | p :: t => (if p.wr then p.cs.length else 0) + countW t

def fillsM (σ : Nat → BitVec 64) (ρ : Env) : List Piece → Nat → Mem → Mem
  | [], _, m => m
  | p :: t, n, m => if p.wr then fillsM σ ρ t (n + p.cs.length) (fillM σ (evx p.e ρ) p.cs 0 n m) else fillsM σ ρ t n m

structure Piece.Fit (n : Nat) (p : Piece) : Prop where
  z : p.z < 2 ^ 64
  e : ebelow n p.e = true
  len : total p.cs = p.len
  pos : 0 < p.len
  le : p.len ≤ p.z

theorem at_zero (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := by simp

theorem loads_run {C : Calls} {pc n0 : Nat} {k : Nat → Q} {ρ : Env} {m : Mem} (hk : sk = []) : ∀ (ps : List Piece) {n : Nat} {ρ' : Env}, (∀ p ∈ ps, p.Fit n0) →
    n0 ≤ n → Temp n0 n ρ' ρ → Trap ((loadsP pc ps n k).run (rw := rw) sk.contains C F n ρ' m) ∨
      ∃ ρ'', Temp n0 (n + countR ps) ρ'' ρ ∧ (∀ p ∈ ps, p.rd = true → (evx p.e ρ).toNat + p.len ≤ p.z ∧ ∀ i, i < p.len → (m (evx p.e ρ + BitVec.ofNat 64 i)).isSome = true) ∧
        (loadsP pc ps n k).run (rw := rw) sk.contains C F n ρ' m = (k (n + countR ps)).run sk.contains C F (n + countR ps) ρ'' m
  | [], n, ρ', _, hn, ht => .inr ⟨ρ', ht, fun p hp => absurd hp List.not_mem_nil, rfl⟩
  | p :: t, n, ρ', hf, hn, ht => by
    have hp := hf p List.mem_cons_self
    have hf' : ∀ q ∈ t, q.Fit n0 := fun q hq => hf q (List.mem_cons_of_mem _ hq)
    unfold loadsP countR
    cases hr : p.rd with
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, Nat.zero_add]
      rcases loads_run hk t hf' hn ht with h | ⟨ρ'', h1, h2, h3⟩
      · exact .inl h
      · refine .inr ⟨ρ'', h1, fun q hq hw => ?_, h3⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [hr] at hw; cases hw
        · exact h2 q hq hw
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rcases reads_run (rw := rw) (sk := sk) (F := F) (C := C) (pc := pc) (z := p.z)
        (k := fun n' => .note pc (.args [(.x, p.e)] ⟨[(0, p.z - p.len)], []⟩) (loadsP pc t n' k)) (m := m) hp.e p.cs 0 hn ht with h | ⟨ρ1, h1, h2, h3⟩
      · exact .inl h
      · rw [h3]
        have hv := h1.ev hp.e
        cases hc : (Note.args [(.x, p.e)] ⟨[(0, p.z - p.len)], []⟩).ok ρ1 with
        | false =>
          left
          refine ⟨(Note.args [(.x, p.e)] ⟨[(0, p.z - p.len)], []⟩).why, pc, ?_⟩
          rw [hk]
          simp only [Q.run, hc, List.contains_nil, Bool.or_false]
          rfl
        | true =>
          have e1 : (Q.note pc (.args [(.x, p.e)] ⟨[(0, p.z - p.len)], []⟩) (loadsP pc t (n + p.cs.length) k)).run (rw := rw) sk.contains C F (n + p.cs.length) ρ1 m =
              (loadsP pc t (n + p.cs.length) k).run sk.contains C F (n + p.cs.length) ρ1 m := by
            simp only [Q.run, hc, Bool.true_or, ite_true]
          rw [e1]
          rcases loads_run hk t hf' (n := n + p.cs.length) (by omega) h1 with h | ⟨ρ'', h4, h5, h6⟩
          · exact .inl h
          · rw [Nat.add_assoc] at h4 h6
            refine .inr ⟨ρ'', h4, fun q hq hw => ?_, h6⟩
            rcases List.mem_cons.1 hq with rfl | hq
            · refine ⟨?_, fun i hi => ?_⟩
              · have h7 : (decide (0 ≤ (evx q.e ρ1).toNat) && decide ((evx q.e ρ1).toNat ≤ q.z - q.len) && true && true) = true := hc
                rw [Bool.and_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hv] at h7
                have := hp.le
                omega
              · have h7 := h2 i (by rw [hp.len]; exact hi)
                rwa [Nat.zero_add] at h7
            · exact h5 q hq hw

theorem stores_run {pc n0 : Nat} {k : Nat → Q} {ρ : Env} : ∀ (ps : List Piece) {n : Nat} {ρ' : Env} {m : Mem}, (∀ p ∈ ps, p.Fit n0) →
    n0 ≤ n → Temp n0 n ρ' ρ → Trap ((storesP pc ps n k).run (rw := rw) sk.contains (src σ) F n ρ' m) ∨
      ∃ ρ'', Temp n0 (n + countW ps) ρ'' ρ ∧ (∀ p ∈ ps, p.wr = true → (evx p.e ρ).toNat + p.len ≤ p.z) ∧
        (storesP pc ps n k).run (rw := rw) sk.contains (src σ) F n ρ' m = (k (n + countW ps)).run sk.contains (src σ) F (n + countW ps) ρ'' (fillsM σ ρ ps n m)
  | [], n, ρ', m, _, hn, ht => .inr ⟨ρ', ht, fun p hp => absurd hp List.not_mem_nil, rfl⟩
  | p :: t, n, ρ', m, hf, hn, ht => by
    have hp := hf p List.mem_cons_self
    have hf' : ∀ q ∈ t, q.Fit n0 := fun q hq => hf q (List.mem_cons_of_mem _ hq)
    unfold storesP countW fillsM
    cases hr : p.wr with
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, Nat.zero_add]
      rcases stores_run t (m := m) hf' hn ht with h | ⟨ρ'', h1, h2, h3⟩
      · exact .inl h
      · refine .inr ⟨ρ'', h1, fun q hq hw => ?_, h3⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [hr] at hw; cases hw
        · exact h2 q hq hw
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
      rcases fills_run (rw := rw) (sk := sk) (F := F) (σ := σ) (pc := pc) (z := p.z) (k := fun n' => storesP pc t n' k) (m := m) hp.z hp.e p.cs 0 hn ht with h | ⟨ρ1, h1, h2, h3⟩
      · exact .inl h
      · rw [h3]
        rcases stores_run t (m := fillM σ (evx p.e ρ) p.cs 0 n m) hf' (n := n + p.cs.length) (by omega) h1 with h | ⟨ρ'', h4, h5, h6⟩
        · exact .inl h
        · rw [Nat.add_assoc] at h4 h6
          refine .inr ⟨ρ'', h4, fun q hq hw => ?_, h6⟩
          rcases List.mem_cons.1 hq with rfl | hq
          · have h7 := h2 (fun e => by have := hp.len; have := hp.pos; rw [e] at *; simp only [total] at *; omega)
            rwa [at_zero, hp.len] at h7
          · exact h5 q hq hw

theorem fills_patch (g : BitVec 64 → BitVec 8) (ρ : Env) {n0 : Nat} : ∀ (ps : List Piece) (n : Nat), (∀ p ∈ ps, p.Fit n0) →
    ∃ σ : Nat → BitVec 64, ∀ σ', (∀ i, n ≤ i → i < n + countW ps → σ' i = σ i) → ∀ m, fillsM σ' ρ ps n m = patches ρ g ps m
  | [], n, _ => ⟨fun _ => 0#64, fun σ' _ m => rfl⟩
  | p :: t, n, hf => by
    have hp := hf p List.mem_cons_self
    have hf' : ∀ q ∈ t, q.Fit n0 := fun q hq => hf q (List.mem_cons_of_mem _ hq)
    cases hr : p.wr with
    | false =>
      obtain ⟨σ, h⟩ := fills_patch g ρ t n hf'
      refine ⟨σ, fun σ' hs m => ?_⟩
      unfold countW at hs
      rw [hr, ite_eq_right Bool.false_ne_true, Nat.zero_add] at hs
      unfold fillsM patches
      rw [hr, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      exact h σ' hs m
    | true =>
      obtain ⟨σ1, h1⟩ := fill_patch g (evx p.e ρ) p.cs 0 n (by have := hp.len; have := hp.le; have := hp.z; omega)
      obtain ⟨σ2, h2⟩ := fills_patch g ρ t (n + p.cs.length) hf'
      refine ⟨fun i => if i < n + p.cs.length then σ1 i else σ2 i, fun σ' hs m => ?_⟩
      unfold countW at hs
      rw [hr, ite_eq_left rfl] at hs
      unfold fillsM patches
      rw [hr, ite_eq_left rfl, ite_eq_left rfl]
      rw [h1 σ' (fun i a b => (hs i a (by omega)).trans (ite_eq_left b)) m, h2 σ' (fun i a b => (hs i (by omega) (by omega)).trans (ite_eq_right (by omega))) _, hp.len, at_zero]

def Sym.Good (ρ : Env) (m : Mem) (r : Sym) : Prop :=
  (evx r.e ρ).toNat + r.s * (evx r.c ρ).toNat ≤ r.z ∧ ∀ i, i < r.s * (evx r.c ρ).toNat → (m (evx r.e ρ + BitVec.ofNat 64 i)).isSome = true

structure Sym.Fit (n : Nat) (r : Sym) : Prop where
  pos : 0 < r.s
  z : r.z < 2 ^ 63
  e : ebelow n r.e = true
  c : ebelow n r.c = true

def ones64 : BitVec 64 := BitVec.ofNat 64 (2 ^ 64 - 1)

def Sym.note (r : Sym) : Note := .args [(.x, r.e), (.x, r.c)] ⟨[(0, r.z), (0, r.z / r.s)], [⟨.x, ⟨0, [(0, 1), (1, r.s)]⟩, 0, r.z⟩]⟩

theorem Sym.bound {n : Nat} {r : Sym} {ρ : Env} (hf : r.Fit n) (h : r.note.ok ρ = true) : (evx r.e ρ).toNat + r.s * (evx r.c ρ).toNat ≤ r.z := by
  have h1 : ((decide (0 ≤ (evx r.e ρ).toNat) && decide ((evx r.e ρ).toNat ≤ r.z)) && ((decide (0 ≤ (evx r.c ρ).toNat) && decide ((evx r.c ρ).toNat ≤ r.z / r.s)) && true) &&
      ((decide (0 ≤ (BitVec.ofNat 64 0 + (BitVec.ofNat 64 1 * evx r.e ρ + (BitVec.ofNat 64 r.s * evx r.c ρ + 0#64))).toNat) &&
        decide ((BitVec.ofNat 64 0 + (BitVec.ofNat 64 1 * evx r.e ρ + (BitVec.ofNat 64 r.s * evx r.c ρ + 0#64))).toNat ≤ r.z)) && true)) = true := h
  simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_le, true_and] at h1
  obtain ⟨⟨h2, h3⟩, h4⟩ := h1
  have hz := hf.z
  have h5 : r.s * (evx r.c ρ).toNat ≤ r.z := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hf.pos).1 h3
  have h6 : (BitVec.ofNat 64 r.s * evx r.c ρ).toNat = r.s * (evx r.c ρ).toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.add_zero, show BitVec.ofNat 64 0 + (BitVec.ofNat 64 1 * evx r.e ρ + BitVec.ofNat 64 r.s * evx r.c ρ) = evx r.e ρ + BitVec.ofNat 64 r.s * evx r.c ρ by
    rw [show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.one_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.zero_add], BitVec.toNat_add, h6, Nat.mod_eq_of_lt (by omega)] at h4
  exact h4

theorem Sym.note_same {n0 n : Nat} {r : Sym} {ρ ρ' : Env} (hf : r.Fit n0) (h : Temp n0 n ρ' ρ) : r.note.ok ρ' = r.note.ok ρ := by
  have e : argVals ρ' [(.x, r.e), (.x, r.c)] = argVals ρ [(.x, r.e), (.x, r.c)] := by
    show [Val.x (evx r.e ρ'), Val.x (evx r.c ρ')] = [Val.x (evx r.e ρ), Val.x (evx r.c ρ)]
    rw [h.ev hf.e, h.ev hf.c]
  show meets (argVals ρ' _) _ = meets (argVals ρ _) _
  rw [e]

theorem note_or {C : Calls} {p n : Nat} {c : Note} {k : Q} {ρ : Env} {m : Mem} (hs : sk = []) :
    (c.ok ρ = true ∧ (Q.note p c k).run (rw := rw) sk.contains C F n ρ m = k.run sk.contains C F n ρ m) ∨
      Trap ((Q.note p c k).run (rw := rw) sk.contains C F n ρ m) := by
  subst hs
  simp only [Q.run]
  cases hv : c.ok ρ with
  | false => exact .inr ⟨_, _, rfl⟩
  | true => exact .inl ⟨rfl, rfl⟩

def symK (pc : Nat) (r : Sym) (n : Nat) (k : Q) : Q :=
  if n < fbase then .callT .x n [] (.ite (.cmp .ult .x (.var .x n) (.bin .mul r.c (.lit r.s))) (.loadN pc false r.z (.bin .add r.e (.var .x n)) (.ret (.lit 0))) k) else bad pc

theorem symK_run {pc n0 n : Nat} {r : Sym} {k : Q} {ρ ρ' : Env} {m : Mem} (hf : r.Fit n0) (hn : n0 ≤ n) (ht : Temp n0 n ρ' ρ) :
    Trap ((symK pc r n k).run (rw := rw) sk.contains (src σ) F n ρ' m) ∨
      Temp n0 (n + 1) (ρ'.set n (.x (σ n))) ρ ∧ (symK pc r n k).run (rw := rw) sk.contains (src σ) F n ρ' m =
        if (σ n).toNat < (evx r.c ρ * BitVec.ofNat 64 r.s).toNat then (Q.loadN pc false r.z (.bin .add r.e (.var .x n)) (.ret (.lit 0))).run sk.contains (src σ) F (n + 1) (ρ'.set n (.x (σ n))) m
        else k.run sk.contains (src σ) F (n + 1) (ρ'.set n (.x (σ n))) m := by
  unfold symK
  split
  · rename_i hf'
    have ht1 : Temp n0 (n + 1) (ρ'.set n (.x (σ n))) ρ := ht.set hn _
    refine .inr ⟨ht1, ?_⟩
    have h0 : (src σ).t .x n (argVals ρ' []) = σ n := (ite_eq_right (by omega)).trans rfl
    have h1 : (Cnd.cmp .ult .x (.var .x n) (.bin .mul r.c (.lit r.s))).ev (ρ'.set n (.x (σ n))) = decide ((σ n).toNat < (evx r.c ρ * BitVec.ofNat 64 r.s).toNat) := by
      have e1 : (E.var .x n).ev (ρ'.set n (.x (σ n))) .x = σ n := var_set ρ' n .x (σ n)
      exact (congr (congrArg (@BitVec.ult 64) e1) (congrArg (fun y : BitVec 64 => y * BitVec.ofNat 64 r.s) (ht1.ev hf.c))).trans rfl
    simp only [Q.run, h0]
    show (if (Cnd.cmp .ult .x (.var .x n) (.bin .mul r.c (.lit r.s))).ev (ρ'.set n (.x (σ n))) = true then _ else _) = _
    rw [h1]
    simp only [decide_eq_true_eq]
    rfl
  · exact .inl (bad_run _ _ _ _)

theorem syms_run {pc n0 : Nat} {k : Nat → Q} {ρ : Env} {m : Mem} (hk : sk = []) : ∀ (rs : List Sym) {n : Nat} {ρ' : Env}, (∀ r ∈ rs, r.Fit n0) →
    n0 ≤ n → Temp n0 n ρ' ρ → (∀ i, n ≤ i → i < n + rs.length → σ i = ones64) → Trap ((symsQ pc rs n k).run (rw := rw) sk.contains (src σ) F n ρ' m) ∨
      ∃ ρ'', Temp n0 (n + rs.length) ρ'' ρ ∧ (symsQ pc rs n k).run (rw := rw) sk.contains (src σ) F n ρ' m = (k (n + rs.length)).run sk.contains (src σ) F (n + rs.length) ρ'' m
  | [], n, ρ', _, _, ht, _ => .inr ⟨ρ', ht, rfl⟩
  | r :: t, n, ρ', hf, hn, ht, hs => by
    rcases note_or (rw := rw) (F := F) (C := src σ) (p := pc) (n := n) (c := r.note) (k := symK pc r n (symsQ pc t (n + 1) k)) (ρ := ρ') (m := m) hk with ⟨_, h1⟩ | h1
    · have h1 : (symsQ pc (r :: t) n k).run (rw := rw) sk.contains (src σ) F n ρ' m = _ := h1
      rw [h1]
      rcases symK_run (rw := rw) (sk := sk) (F := F) (σ := σ) (pc := pc) (k := symsQ pc t (n + 1) k) (m := m) (hf r List.mem_cons_self) hn ht with h2 | ⟨h2, h3⟩
      · exact .inl h2
      · rw [h3, ite_eq_right]
        · rcases syms_run hk t (n := n + 1) (fun q hq => hf q (List.mem_cons_of_mem _ hq)) (by omega) h2 (fun i hi hi' => hs i (by omega) (by rw [List.length_cons]; omega)) with h4 | ⟨ρ'', h4, h5⟩
          · exact .inl h4
          · rw [show n + 1 + t.length = n + (r :: t).length by rw [List.length_cons]; omega] at h4 h5
            exact .inr ⟨ρ'', h4, h5⟩
        · rw [hs n (Nat.le_refl _) (by rw [List.length_cons]; omega)]
          have := (evx r.c ρ * BitVec.ofNat 64 r.s).isLt
          show ¬ (BitVec.ofNat 64 (2 ^ 64 - 1)).toNat < _
          rw [BitVec.toNat_ofNat]
          omega
    · exact .inl h1

open Classical in
theorem syms_stop {pc n0 : Nat} {k : Nat → Q} {ρ : Env} {m : Mem} (hk : sk = []) : ∀ (rs : List Sym) {n : Nat}, (∀ r ∈ rs, r.Fit n0) → n0 ≤ n → (∃ r ∈ rs, ¬ r.Good ρ m) →
    ∃ σ : Nat → BitVec 64, ∀ σ', (∀ i, n ≤ i → σ' i = σ i) → ∀ {ρ' : Env}, Temp n0 n ρ' ρ → ∀ F, Trap ((symsQ pc rs n k).run (rw := rw) sk.contains (src σ') F n ρ' m)
  | [], _, _, _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | r :: t, n, hf, hn, h => by
    have hr := hf r List.mem_cons_self
    have open_ {σ' : Nat → BitVec 64} {ρ' : Env} (ht : Temp n0 n ρ' ρ) (F : Nat → List Val → Mem → Out rw)
        (h : r.note.ok ρ = true → Trap ((symK pc r n (symsQ pc t (n + 1) k)).run (rw := rw) sk.contains (src σ') F n ρ' m)) :
        Trap ((symsQ pc (r :: t) n k).run (rw := rw) sk.contains (src σ') F n ρ' m) := by
      rcases note_or (rw := rw) (F := F) (C := src σ') (p := pc) (n := n) (c := r.note) (k := symK pc r n (symsQ pc t (n + 1) k)) (ρ := ρ') (m := m) hk with ⟨h1, h2⟩ | h1
      · have h2 : (symsQ pc (r :: t) n k).run (rw := rw) sk.contains (src σ') F n ρ' m = _ := h2
        rw [h2]
        exact h (by rw [← Sym.note_same hr ht]; exact h1)
      · exact h1
    by_cases hg : r.Good ρ m
    · obtain ⟨σ, h1⟩ := syms_stop (k := k) (pc := pc) hk t (n := n + 1) (fun q hq => hf q (List.mem_cons_of_mem _ hq)) (by omega) (by
        obtain ⟨q, hq, h1⟩ := h
        rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd hg h1
        · exact ⟨q, hq, h1⟩)
      refine ⟨fun i => if i = n then ones64 else σ i, fun σ' hs ρ' ht F => open_ ht F fun _ => ?_⟩
      rcases symK_run (rw := rw) (sk := sk) (F := F) (σ := σ') (pc := pc) (k := symsQ pc t (n + 1) k) (m := m) hr hn ht with h2 | ⟨h2, h3⟩
      · exact h2
      · rw [h3, ite_eq_right]
        · exact h1 σ' (fun i hi => (hs i (by omega)).trans (ite_eq_right (by omega))) h2 F
        · rw [(hs n (Nat.le_refl _)).trans (ite_eq_left rfl)]
          have := (evx r.c ρ * BitVec.ofNat 64 r.s).isLt
          show ¬ (BitVec.ofNat 64 (2 ^ 64 - 1)).toNat < _
          rw [BitVec.toNat_ofNat]
          omega
    · by_cases hn' : r.note.ok ρ = true
      · have hb := Sym.bound hr hn'
        have h1 : ∃ i, i < r.s * (evx r.c ρ).toNat ∧ m (evx r.e ρ + BitVec.ofNat 64 i) = none := by
          refine Classical.byContradiction fun hc => hg ⟨hb, fun i hi => ?_⟩
          cases hm : m (evx r.e ρ + BitVec.ofNat 64 i) with
          | none => exact absurd ⟨i, hi, hm⟩ hc
          | some b => rfl
        obtain ⟨i, hi, h1⟩ := h1
        have hz := hr.z
        refine ⟨fun _ => BitVec.ofNat 64 i, fun σ' hs ρ' ht F => open_ ht F fun _ => ?_⟩
        rcases symK_run (rw := rw) (sk := sk) (F := F) (σ := σ') (pc := pc) (k := symsQ pc t (n + 1) k) (m := m) hr hn ht with h2 | ⟨h2, h3⟩
        · exact h2
        · have e : σ' n = BitVec.ofNat 64 i := hs n (Nat.le_refl _)
          rw [e] at h2 h3
          rw [h3, ite_eq_left]
          · refine ⟨missedN r.z false ((E.bin .add r.e (.var .x n)).ev (ρ'.set n (.x (BitVec.ofNat 64 i))) .x), pc, ?_⟩
            have h4 : evx (.bin .add r.e (.var .x n)) (ρ'.set n (.x (BitVec.ofNat 64 i))) = evx r.e ρ + BitVec.ofNat 64 i :=
              congr (congrArg (fun a b : BitVec 64 => a + b) (h2.ev hr.e)) (var_set ρ' n .x (BitVec.ofNat 64 i))
            have h5 : ldN m ((E.bin .add r.e (.var .x n)).ev (ρ'.set n (.x (BitVec.ofNat 64 i))) .x) false = none := by
              cases h6 : ldN m ((E.bin .add r.e (.var .x n)).ev (ρ'.set n (.x (BitVec.ofNat 64 i))) .x) false with
              | none => rfl
              | some v =>
                have h7 : (m (evx (.bin .add r.e (.var .x n)) (ρ'.set n (.x (BitVec.ofNat 64 i))) + BitVec.ofNat 64 0)).isSome = true := ldM_got (mw := .b) (v := v) h6 0 (by decide)
                rw [at_zero, h4, h1] at h7
                cases h7
            simp only [Q.run, h5]
          · rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mul_comm, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            exact hi
      · exact ⟨fun _ => 0#64, fun σ' _ ρ' ht F => open_ ht F fun h => absurd h hn'⟩

theorem lendQ_run {pc n : Nat} {k : Q} {ρ : Env} {m : Mem} {rs : List Sym} {ps : List Piece} (hk : sk = []) (hr : ∀ r ∈ rs, r.Fit n) (hf : ∀ p ∈ ps, p.Fit n) (hb : Blank n ρ)
    (hs : ∀ i, n ≤ i → i < n + rs.length → σ i = ones64) :
    Trap ((lendQ pc rs ps n k).run (rw := rw) sk.contains (src σ) F n ρ m) ∨
      (∀ p ∈ ps, p.wr = true → (evx p.e ρ).toNat + p.len ≤ p.z) ∧
      (∀ p ∈ ps, p.rd = true → (evx p.e ρ).toNat + p.len ≤ p.z ∧ ∀ i, i < p.len → (m (evx p.e ρ + BitVec.ofNat 64 i)).isSome = true) ∧
      (lendQ pc rs ps n k).run (rw := rw) sk.contains (src σ) F n ρ m =
        k.run sk.contains (src fun i => σ (i + (rs.length + (countR ps + countW ps)))) F n ρ (fillsM σ ρ ps (n + rs.length + countR ps) m) := by
  unfold lendQ
  rcases syms_run (rw := rw) (sk := sk) (F := F) (σ := σ) (pc := pc) (k := fun n0 => loadsP pc ps n0 fun n1 => storesP pc ps n1 fun n2 => mvQ n (n2 - n) k) (m := m) hk rs hr
    (Nat.le_refl n) (fun i _ => rfl : Temp n n ρ ρ) hs with h | ⟨ρ0, h0, h1⟩
  · exact .inl h
  · rw [h1]
    rcases loads_run (rw := rw) (sk := sk) (F := F) (C := src σ) (pc := pc) (k := fun n1 => storesP pc ps n1 fun n2 => mvQ n (n2 - n) k) (m := m) hk ps hf
      (Nat.le_add_right n rs.length) h0 with h | ⟨ρ1, h1, h2, h3⟩
    · exact .inl h
    · rw [h3]
      rcases stores_run (rw := rw) (sk := sk) (F := F) (σ := σ) (pc := pc) (k := fun n2 => mvQ n (n2 - n) k) (m := m) ps hf (by omega) h1 with h | ⟨ρ2, h4, h5, h6⟩
      · exact .inl h
      · rw [h6]
        have e : n + rs.length + countR ps + countW ps = n + (rs.length + (countR ps + countW ps)) := by omega
        rw [e] at h4 ⊢
        rw [Nat.add_sub_cancel_left]
        rcases mvQ_run (rw := rw) (F := F) (σ := σ) (c := rs.length + (countR ps + countW ps)) hk k (m := fillsM σ ρ ps (n + rs.length + countR ps) m) (Nat.le_refl n) (h4.moved hb) with h7 | h7
        · exact .inr ⟨h5, h2, h7⟩
        · exact .inl h7

end

section

variable {as : List Given} {ρ : Env} {M z : Mem} {n : Nat}

theorem argAt_ev (i : Nat) : argAt (as.map (Given.ev ρ)) i = match as[i]? with | some g => g.ev ρ | none => .val (.w 0#32) := by
  unfold argAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases as[i]? <;> rfl

theorem litSize_ok (r : BitVec 64) (s : Size) : ∀ {k : Nat}, litSize as s = some k → s.ok M z (as.map (Given.ev ρ)) = true ∧ s.ev M z (as.map (Given.ev ρ)) r = k := by
  have two {f : Nat → Nat → Nat} {a b : Size} (iha : ∀ {k : Nat}, litSize as a = some k → a.ok M z (as.map (Given.ev ρ)) = true ∧ a.ev M z (as.map (Given.ev ρ)) r = k)
      (ihb : ∀ {k : Nat}, litSize as b = some k → b.ok M z (as.map (Given.ev ρ)) = true ∧ b.ev M z (as.map (Given.ev ρ)) r = k) {k : Nat}
      (h : ((litSize as a).bind fun x => (litSize as b).map fun y => f x y) = some k) :
      (a.ok M z (as.map (Given.ev ρ)) && b.ok M z (as.map (Given.ev ρ))) = true ∧ f (a.ev M z (as.map (Given.ev ρ)) r) (b.ev M z (as.map (Given.ev ρ)) r) = k := by
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨a1, a2⟩ := iha h1
    obtain ⟨b1, b2⟩ := ihb h3
    rw [a1, b1, a2, b2]
    exact ⟨rfl, rfl⟩
  induction s with
  | lit m => intro k h; cases h; exact ⟨rfl, rfl⟩
  | arg i =>
    intro k h
    have h : litOfG as[i]? = some k := h
    unfold litOfG at h
    split at h
    · rename_i w m hg
      cases h
      simp only [Size.ok, Size.ev, argAt_ev, hg]
      cases w with
      | w => exact ⟨rfl, BitVec.toNat_ofNat _ _⟩
      | x => exact ⟨rfl, BitVec.toNat_ofNat _ _⟩
    · cases h
  | add a b iha ihb => exact fun h => two (f := (· + ·)) iha ihb h
  | mul a b iha ihb => exact fun h => two (f := (· * ·)) iha ihb h
  | sub a b iha ihb => exact fun h => two (f := (· - ·)) iha ihb h
  | min a b iha ihb => exact fun h => two (f := Nat.min) iha ihb h
  | sarg i => intro k h; cases h
  | str i => intro k h; cases h
  | ret => intro k h; cases h

theorem pieceOf_own {p : Span} {l : List Piece} (h : pieceOf n as p = some l) :
    ((∀ sz o, argAt (as.map (Given.ev ρ)) p.at_ ≠ .own sz o) ∨ (symOf n as p).isSome = true) ∧ l = [] ∨
      ∃ q o, l = [q] ∧ q.Fit n ∧ argAt (as.map (Given.ev ρ)) p.at_ = .own q.z o ∧ evx q.e ρ = o + p.from_ M z (as.map (Given.ev ρ)) ∧
        q.len = p.len M z (as.map (Given.ev ρ)) ∧ p.asks M z (as.map (Given.ev ρ)) = true ∧ p.zero = false ∧ q.wr = p.wr ∧
        (q.rd = false → p.wr = true ∧ ∀ r, (match p.fill with | some f => f.ev M z (as.map (Given.ev ρ)) r | none => p.len M z (as.map (Given.ev ρ))) ≥ q.len) := by
  unfold pieceOf at h
  split at h
  · rename_i sz e hg
    by_cases hy : (symOf n as p).isSome = true
    · rw [ite_eq_left hy] at h
      cases h
      exact .inl ⟨.inr hy, rfl⟩
    rw [ite_eq_right hy] at h
    split at h
    · rename_i a L ha hL
      dsimp only at h
      split at h
      · rename_i hc
        obtain ⟨h1, h2, h3, _, h4, h5, h6, h7, hst⟩ := hc
        cases h
        have harg : argAt (as.map (Given.ev ρ)) p.at_ = .own sz (evx e ρ) := by rw [argAt_ev, hg]; rfl
        have hlen : p.len M z (as.map (Given.ev ρ)) = L := (len_plain (.inl hst)).trans (litSize_ok 0 _ hL).2
        refine .inr ⟨_, _, rfl, ⟨h5, h7, h6, h3, h4⟩, harg, ?_, hlen.symm, ?_, h2, rfl, fun hr => ?_⟩
        · show (offE e a).ev ρ .x = _
          rw [offE_ev]
          unfold Span.from_
          rw [ha]
          rfl
        · unfold Span.asks
          rw [h1, harg]
          show (true && !(p.null && false)) = true
          rw [Bool.and_false]
          rfl
        · have hr : (!p.wr || !sureOn as L p.fill) = false := hr
          rw [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.not_eq_false'] at hr
          refine ⟨hr.1, fun r => ?_⟩
          have h8 := hr.2
          show _ ≥ L
          unfold sureOn at h8
          split at h8
          · rename_i hf
            rw [hf]
            exact Nat.le_of_eq hlen.symm
          · rename_i f hf
            rw [hf]
            split at h8
            · rename_i k hk
              rw [decide_eq_true_eq] at h8
              show f.ev M z _ r ≥ L
              rw [(litSize_ok r f hk).2]
              exact h8
            · cases h8
      · cases h
    · cases h
  · rename_i hn
    cases h
    refine .inl ⟨.inl fun sz o e => ?_, rfl⟩
    rw [argAt_ev] at e
    split at e
    · rename_i g hg
      cases g with
      | val w x => cases e
      | own a b => exact hn a b hg
    · cases e

theorem pieces_mem {ls : List Span} : ∀ {ps : List Piece}, piecesOf n as ls = some ps →
    (∀ q ∈ ps, ∃ p ∈ ls, pieceOf n as p = some [q]) ∧ ∀ p ∈ ls, ∃ l, pieceOf n as p = some l ∧ ∀ q ∈ l, q ∈ ps := by
  induction ls with
  | nil => intro ps h; cases h; exact ⟨fun q hq => absurd hq List.not_mem_nil, fun p hp => absurd hp List.not_mem_nil⟩
  | cons p t ih =>
    intro ps h
    obtain ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ps', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨h4, h5⟩ := ih h3
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rcases List.mem_append.1 hq with hq | hq
      · refine ⟨p, List.mem_cons_self, ?_⟩
        rcases pieceOf_own (ρ := fun _ => .x 0#64) (M := noMem) (z := noMem) h1 with ⟨_, rfl⟩ | ⟨q', _, rfl, _⟩
        · cases hq
        · rw [List.mem_singleton] at hq
          rw [hq]
          exact h1
      · obtain ⟨r, hr, h6⟩ := h4 q hq
        exact ⟨r, List.mem_cons_of_mem _ hr, h6⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨l, h1, fun r hr => List.mem_append_left _ hr⟩
      · obtain ⟨l', h6, h7⟩ := h5 q hq
        exact ⟨l', h6, fun r hr => List.mem_append_right _ (h7 r hr)⟩

theorem sizeE_ok {s : Size} {k : Nat} {c : E} (h : sizeE as s = some (k, c)) (r : BitVec 64) : s.ev M z (as.map (Given.ev ρ)) r = k * (evx c ρ).toNat := by
  have one {i : Nat} {e : E} (h : cntE as[i]? = some e) : (argAt (as.map (Given.ev ρ)) i).num = (evx e ρ).toNat := by
    unfold cntE at h
    split at h
    · rename_i e' hg
      cases h
      rw [argAt_ev, hg]
      show (e'.ev ρ .w).toNat = ((e'.ev ρ .w).setWidth 64).toNat
      rw [BitVec.toNat_setWidth]
      exact (Nat.mod_eq_of_lt (Nat.lt_trans (e'.ev ρ .w).isLt (by decide))).symm
    · rename_i e' hg
      cases h
      rw [argAt_ev, hg]
      rfl
    · cases h
  unfold sizeE at h
  split at h
  · obtain ⟨e, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    rw [Nat.one_mul]
    exact one h1
  · obtain ⟨e, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    exact congrArg (_ * ·) (one h1)
  · cases h

theorem symOf_ok {p : Span} {r : Sym} (h : symOf n as p = some r) : r.Fit n ∧ p.wr = false ∧ (r.Good ρ z → p.ownOk M z (as.map (Given.ev ρ)) = true) := by
  unfold symOf at h
  split at h
  · rename_i sz e a s c hg ho hs
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3, _, h5, h6, h7, h8, hst⟩ := hc
      cases h
      refine ⟨⟨h5, h6, h7, h8⟩, h1, fun ⟨h9, h10⟩ => ?_⟩
      have harg : argAt (as.map (Given.ev ρ)) p.at_ = .own sz (evx e ρ) := by rw [argAt_ev, hg]; rfl
      have hfrom : p.from_ M z (as.map (Given.ev ρ)) = BitVec.ofNat 64 a := by unfold Span.from_; rw [ho]; rfl
      have hlen : p.len M z (as.map (Given.ev ρ)) = s * (evx c ρ).toNat := (len_plain (.inl hst)).trans (sizeE_ok hs 0)
      have he : evx (offE e a) ρ = evx e ρ + BitVec.ofNat 64 a := offE_ev e a ρ
      rw [he] at h9 h10
      unfold Span.ownOk
      rw [Bool.or_eq_true]
      right
      rw [harg]
      dsimp only
      rw [h1, h2, hfrom, hlen]
      simp only [Bool.not_false, Bool.true_or, Bool.true_and, Bool.false_or, Bool.and_eq_true]
      exact ⟨Nat.ble_eq_true_of_le h9, (allIn_iff _ _).2 h10⟩
    · cases h
  · cases h

theorem symOf_ask {p : Span} {r : Sym} (h : symOf n as p = some r) : p.asks M z (as.map (Given.ev ρ)) = true := by
  unfold symOf at h
  split at h
  · rename_i sz e a s c hg ho hs
    split at h
    · rename_i hc
      unfold Span.asks
      rw [hc.2.2.1, argAt_ev, hg]
      show (true && !(p.null && false)) = true
      rw [Bool.and_false]
      rfl
    · cases h
  · cases h

def symsOf (n : Nat) (as : List Given) (ls : List Span) : List Sym := ls.filterMap (symOf n as)

theorem syms_fit {ls : List Span} : ∀ r ∈ symsOf n as ls, r.Fit n := fun r hr => by
  obtain ⟨p, _, h⟩ := List.mem_filterMap.1 hr
  exact (symOf_ok (ρ := fun _ => .x 0#64) (M := noMem) (z := noMem) h).1

theorem spotOf_ok {p : Span} {a k : Nat} (h : spotOf as p = some (a, k)) :
    ∃ sz o, argAt (as.map (Given.ev ρ)) p.at_ = .own sz o ∧ o + p.from_ M z (as.map (Given.ev ρ)) = BitVec.ofNat 64 a ∧ p.len M z (as.map (Given.ev ρ)) = k := by
  unfold spotOf at h
  split at h
  · cases h
  rename_i hst
  split at h
  · rename_i sz e a' L hg ho hL
    cases h
    refine ⟨sz, BitVec.ofNat 64 e, by rw [argAt_ev, hg]; rfl, ?_, (len_plain (.inl (Bool.eq_false_iff.2 hst))).trans (litSize_ok 0 _ hL).2⟩
    unfold Span.from_
    rw [ho]
    exact (offE_ev (.lit e) a' ρ).symm
  · cases h

theorem ownAt_no {i : Nat} (h : ownAt as i = false) (sz : Nat) (o : BitVec 64) : argAt (as.map (Given.ev ρ)) i ≠ .own sz o := by
  intro e
  rw [argAt_ev] at e
  unfold ownAt at h
  split at e
  · rename_i g hg
    rw [hg] at h
    cases g with
    | val w x => cases e
    | own a b => cases h
  · cases e

theorem farOf_ok {p q : Span} (h : farOf as p q = true) : pairOk M z (as.map (Given.ev ρ)) true p q = true := by
  unfold pairOk
  rw [Bool.or_eq_true]
  right
  unfold farOf at h
  split
  · rfl
  · rename_i a b hp hq
    rw [Bool.not_true, Bool.false_or]
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Bool.not_eq_true', Bool.and_eq_false_iff] at h
      rcases h with h | h
      · exact absurd hp (ownAt_no h _ _)
      · exact absurd hq (ownAt_no h _ _)
    · split at h
      · rename_i x k y l h1 h2
        obtain ⟨_, _, e1, e2, e3⟩ := spotOf_ok (ρ := ρ) (M := M) (z := z) h1
        obtain ⟨_, _, e4, e5, e6⟩ := spotOf_ok (ρ := ρ) (M := M) (z := z) h2
        rw [hp] at e1
        rw [hq] at e4
        cases e1
        cases e4
        rw [e2, e3, e5, e6]
        exact h
      · cases h
  · rfl

variable {D : Deal} {ps : List Piece}

theorem lend_fit (h : lendOf n as D = some ps) : ∀ p ∈ ps, p.Fit n := by
  unfold lendOf at h
  split at h
  · intro q hq
    obtain ⟨p, _, h1⟩ := (pieces_mem h).1 q hq
    rcases pieceOf_own (ρ := fun _ => .x 0#64) (M := noMem) (z := noMem) h1 with ⟨_, h2⟩ | ⟨q', _, h2, h3, _⟩
    · cases h2
    · cases h2; exact h3
  · cases h

theorem lend_all (h : lendOf n as D = some ps) : D.all M z (as.map (Given.ev ρ)) = some (as.map (Given.ev ρ)) := by
  unfold lendOf at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    unfold Deal.all
    rw [List.isEmpty_iff.1 hc.1.1]
    show some (_ ++ []) = _
    rw [List.append_nil]
  · cases h

theorem lend_own (h : lendOf n as D = some ps) (h0 : ∀ r ∈ symsOf n as D.spans, r.Good ρ z) (h1 : ∀ p ∈ ps, p.wr = true → (evx p.e ρ).toNat + p.len ≤ p.z)
    (h2 : ∀ p ∈ ps, p.rd = true → (evx p.e ρ).toNat + p.len ≤ p.z ∧ ∀ i, i < p.len → (z (evx p.e ρ + BitVec.ofNat 64 i)).isSome = true) :
    D.ownOk M z (as.map (Given.ev ρ)) = true ∧ ∀ (up : Nat) (a : Answer), D.own M z (as.map (Given.ev ρ)) up a = patches ρ (fun x => a.z (x + BitVec.ofNat 64 up)) ps z := by
  unfold lendOf at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    obtain ⟨⟨_, hstr⟩, hap⟩ := hc
    obtain ⟨g1, g2⟩ := pieces_mem h
    refine ⟨?_, fun up a => ?_⟩
    · unfold Deal.ownOk
      simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨fun p hp => ?_, fun i hi => ?_⟩, fun x hx => ?_⟩
      · obtain ⟨l, h3, h4⟩ := g2 p hp
        unfold Span.ownOk
        rw [Bool.or_eq_true]
        right
        rcases pieceOf_own (ρ := ρ) (M := M) (z := z) h3 with ⟨h5 | h5, _⟩ | ⟨q, o, rfl, hf, h5, h6, h7, h8, h9, h10, h11⟩
        rotate_left
        · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h5
          have h12 := (symOf_ok (ρ := ρ) (M := M) (z := z) hr).2.2 (h0 r (List.mem_filterMap.2 ⟨p, hp, hr⟩))
          unfold Span.ownOk at h12
          rw [Bool.or_eq_true] at h12
          rcases h12 with h12 | h12
          · rw [symOf_ask hr] at h12
            cases h12
          · exact h12
        rotate_left
        · split
          · rename_i sz o ho
            exact absurd ho (h5 sz o)
          · rfl
        · have hq := h4 q List.mem_cons_self
          have hb : (evx q.e ρ).toNat + q.len ≤ q.z := by
            cases hr : q.rd with
            | true => exact (h2 q hq hr).1
            | false => exact h1 q hq (by rw [h10]; exact (h11 hr).1)
          rw [h5]
          dsimp only
          rw [h9, ← h6, ← h7]
          simp only [Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true]
          refine ⟨Nat.ble_eq_true_of_le hb, ?_⟩
          cases hr : q.rd with
          | true => exact .inr ((allIn_iff _ _).2 (h2 q hq hr).2)
          | false => exact .inl (h11 hr).1
      · have h3 := hstr i hi
        rw [Bool.not_eq_true'] at h3
        unfold ownStr
        split
        · rename_i ho
          exact absurd ho (ownAt_no h3 _ _)
        · rfl
      · have h3 := hap x hx
        obtain ⟨i, j⟩ := x
        dsimp only at h3 ⊢
        split
        · rename_i p q hp hq
          rw [hp, hq] at h3
          exact farOf_ok h3
        · rfl
    · funext x
      rw [patches_at]
      unfold Deal.own
      have wr_of {p : Span} (hp : p ∈ D.spans) {sz : Nat} {o : BitVec 64} {k f : Nat} (hw : p.write M z (as.map (Given.ev ρ)) (D.back.whole a.r) = some (.own sz o, k, f)) :
          ∃ q ∈ ps, q.wr = true ∧ evx q.e ρ = o ∧ q.len = k ∧ (q.rd = false → f ≥ q.len) := by
        unfold Span.write at hw
        split at hw
        · rename_i hc
          rw [Bool.and_eq_true] at hc
          obtain ⟨l, h3, h4⟩ := g2 p hp
          rcases pieceOf_own (ρ := ρ) (M := M) (z := z) h3 with ⟨h5 | h5, _⟩ | ⟨q, o', rfl, hf, h5, h6, h7, h8, h9, h10, h11⟩
          rotate_left
          · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h5
            rw [(symOf_ok (ρ := ρ) (M := M) (z := z) hr).2.1] at hc
            cases hc.1
          rotate_left
          · dsimp only at hw
            split at hw
            · cases hw
            · rename_i ho
              exact absurd ho (h5 _ _)
            · cases hw
          · dsimp only at hw
            rw [h5] at hw
            cases hw
            exact ⟨q, h4 q List.mem_cons_self, by rw [h10]; exact hc.1, h6, h7, fun hr => (h11 hr).2 _⟩
        · cases hw
      cases hf : (D.writes M z (as.map (Given.ev ρ)) a.r).find? (ownHit x) with
      | some t =>
        have h3 := List.mem_of_find?_eq_some hf
        have h4 := List.find?_some hf
        obtain ⟨p, hp, hw⟩ := List.mem_filterMap.1 h3
        obtain ⟨g, k, f⟩ := t
        cases g with
        | val v => cases h4
        | own sz o =>
          have h4 : Nat.blt (x - o).toNat k = true := h4
          have h4 : (x - o).toNat < k := Nat.le_of_ble_eq_true h4
          obtain ⟨q, hq, h5, h6, h7, h8⟩ := wr_of hp hw
          have h9 : (ps.any fun p => p.wr && decide ((x - evx p.e ρ).toNat < p.len)) = true := by
            refine List.any_eq_true.2 ⟨q, hq, ?_⟩
            rw [h5, h6, h7, decide_eq_true h4]
            rfl
          rw [ite_eq_left h9]
          dsimp only
          split
          · rfl
          · rename_i hn
            cases hr : q.rd with
            | false =>
              refine absurd (Nat.ble_eq_true_of_le ?_) hn
              have := h8 hr
              omega
            | true =>
              have h10 := (h2 q hq hr).2 (x - o).toNat (by omega)
              rw [h6, ← add_of_sub x o] at h10
              obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h10
              rw [hb]
              rfl
      | none =>
        rw [ite_eq_right]
        rw [List.any_eq_true]
        rintro ⟨q, hq, h3⟩
        rw [Bool.and_eq_true, decide_eq_true_eq] at h3
        obtain ⟨p, hp, h4⟩ := g1 q hq
        rcases pieceOf_own (ρ := ρ) (M := M) (z := z) h4 with ⟨_, h5⟩ | ⟨q', o, h5, hf', h6, h7, h8, h9, h10, h11, h12⟩
        · cases h5
        · cases h5
          have h13 : p.write M z (as.map (Given.ev ρ)) (D.back.whole a.r) = some (.own q.z (o + p.from_ M z (as.map (Given.ev ρ))), p.len M z (as.map (Given.ev ρ)),
              match p.fill with | some f => f.ev M z (as.map (Given.ev ρ)) (D.back.whole a.r) | none => p.len M z (as.map (Given.ev ρ))) := by
            unfold Span.write
            rw [← h11, h3.1, h9, h6]
            rfl
          have h14 := List.find?_eq_none.1 hf _ (List.mem_filterMap.2 ⟨p, hp, h13⟩)
          refine h14 ?_
          show Nat.blt (x - (o + p.from_ M z (as.map (Given.ev ρ)))).toNat (p.len M z (as.map (Given.ev ρ))) = true
          rw [← h7, ← h8]
          exact Nat.ble_eq_true_of_le h3.2
  · cases h

def dealQ (pc : Nat) (D : Deal) (as : List Given) (n : Nat) (k : Q) : Q :=
  if valsOnly as then k else match lendOf n as D with
    | some ps => lendQ pc (symsOf n as D.spans) ps n k
    | none => bad pc

theorem lent_stop {rw : Width} {sk : List Nat} (hk : sk = []) {pc g : Nat} {D : Deal} {up : Nat} {as : List Given} {q : Now} (hb : Blank q.n q.ρ)
    (hq : (Move.deal pc g D up as).run q = .error .inner) (k : Q) :
    ∃ σ : Nat → BitVec 64, ∀ σ', (∀ i, q.n ≤ i → σ' i = σ i) → ∀ F, Trap ((dealQ pc D as q.n k).run (rw := rw) sk.contains (src σ') F q.n q.ρ q.z) := by
  unfold dealQ
  split
  · rename_i hv
    rcases deal_run (pc := pc) (g := g) (D := D) (up := up) hv q with ⟨e, h1, h2⟩ | ⟨_, a, M1, u, hp, h1⟩
    · rw [h1] at hq
      cases hq
      rcases h2 with h2 | h2 | ⟨h2, _⟩ <;> cases h2
    · rw [h1] at hq; cases hq
  · split
    · rename_i ps hl
      by_cases hg : ∀ r ∈ symsOf q.n as D.spans, r.Good q.ρ q.z
      · refine ⟨fun _ => ones64, fun σ' hs F => ?_⟩
        rcases lendQ_run (rw := rw) (F := F) (σ := σ') (pc := pc) (k := k) (m := q.z) hk syms_fit (lend_fit hl) hb (fun i hi _ => hs i hi) with h | ⟨h1, h2, _⟩
        · exact h
        · have h3 := (lend_own (M := q.M) hl hg h1 h2).1
          unfold Move.run at hq
          dsimp only at hq
          rw [lend_all hl] at hq
          dsimp only at hq
          rw [ite_eq_left h3] at hq
          repeat' split at hq
          all_goals cases hq
      · obtain ⟨σ, h⟩ := syms_stop (rw := rw) (pc := pc) (n0 := q.n) (ρ := q.ρ) (m := q.z) (k := fun n0 => loadsP pc ps n0 fun n1 => storesP pc ps n1 fun n2 => mvQ q.n (n2 - q.n) k)
          hk (symsOf q.n as D.spans) (n := q.n) syms_fit (Nat.le_refl _) (by
            refine Classical.byContradiction fun hc => hg fun r hr => Classical.byContradiction fun hn => hc ⟨r, hr, hn⟩)
        exact ⟨σ, fun σ' hs F => h σ' hs (fun i _ => rfl) F⟩
    · exact ⟨fun _ => 0#64, fun _ _ F => bad_run _ _ _ _⟩

theorem own_goods (hr : (D.spans.all fun p => p.ownOk M z (as.map (Given.ev ρ))) = true) : ∀ r ∈ symsOf n as D.spans, r.Good ρ z := by
  intro r hr'
  obtain ⟨p, hp, h⟩ := List.mem_filterMap.1 hr'
  have h1 := List.all_eq_true.1 hr p hp
  have h2 := symOf_ask (M := M) (z := z) (ρ := ρ) h
  unfold Span.ownOk at h1
  rw [h2] at h1
  unfold symOf at h
  split at h
  · rename_i sz e a s c hg ho hs
    split at h
    · rename_i hc
      obtain ⟨h3, h4, _, _, _, _, _, _, hst⟩ := hc
      cases h
      have harg : argAt (as.map (Given.ev ρ)) p.at_ = .own sz (evx e ρ) := by rw [argAt_ev, hg]; rfl
      have hfrom : p.from_ M z (as.map (Given.ev ρ)) = BitVec.ofNat 64 a := by unfold Span.from_; rw [ho]; rfl
      have hlen : p.len M z (as.map (Given.ev ρ)) = s * (evx c ρ).toNat := (len_plain (.inl hst)).trans (sizeE_ok hs 0)
      have he : evx (offE e a) ρ = evx e ρ + BitVec.ofNat 64 a := offE_ev e a ρ
      rw [harg] at h1
      dsimp only at h1
      rw [h3, h4, hfrom, hlen] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true] at h1
      unfold Sym.Good
      dsimp only
      rw [he]
      exact ⟨Nat.le_of_ble_eq_true h1.1, (allIn_iff _ _).1 h1.2⟩
    · cases h
  · cases h

theorem lent_go {rw : Width} {sk : List Nat} (hk : sk = []) {pc g : Nat} {D : Deal} {up : Nat} {as : List Given} {q q' : Now} (hb : Blank q.n q.ρ)
    (hq : (Move.deal pc g D up as).run q = .ok q') : ∃ r d, q'.n = q.n + 2 ∧ q'.ρ = (q.ρ.set q.n (.x r)).set (q.n + 1) (.x d) ∧ ∀ (k : Q) (σk : Nat → BitVec 64),
      ∃ σ : Nat → BitVec 64, ∀ σ', (∀ i, q.n ≤ i → σ' i = σ i) → ∀ F, Trap ((dealQ pc D as q.n k).run (rw := rw) sk.contains (src σ') F q.n q.ρ q.z) ∨
        ∃ σ'', (∀ i, q.n ≤ i → σ'' i = σk i) ∧ (dealQ pc D as q.n k).run (rw := rw) sk.contains (src σ') F q.n q.ρ q.z = k.run sk.contains (src σ'') F q.n q.ρ q'.z := by
  by_cases hv : valsOnly as = true
  · rcases deal_run (pc := pc) (g := g) (D := D) (up := up) hv q with ⟨e, h6, _⟩ | ⟨_, a, M1, u, hp, h6⟩
    · rw [h6] at hq; cases hq
    · rw [h6] at hq
      cases hq
      refine ⟨a.r, a.d, rfl, rfl, fun k σk => ⟨σk, fun σ' hs F => .inr ⟨σ', hs, ?_⟩⟩⟩
      unfold dealQ
      rw [ite_eq_left hv]
  · cases hl : lendOf q.n as D with
    | none =>
      have h1 : q'.n = q.n + 2 ∧ ∃ r d, q'.ρ = (q.ρ.set q.n (.x r)).set (q.n + 1) (.x d) := by
        unfold Move.run at hq
        dsimp only at hq
        repeat' split at hq
        all_goals cases hq
        exact ⟨rfl, _, _, rfl⟩
      obtain ⟨h1, r, d, h2⟩ := h1
      refine ⟨r, d, h1, h2, fun k σk => ⟨σk, fun σ' hs F => .inl ?_⟩⟩
      unfold dealQ
      rw [ite_eq_right hv, hl]
      exact bad_run _ _ _ _
    | some ps =>
      unfold Move.run at hq
      dsimp only at hq
      rw [lend_all hl] at hq
      dsimp only at hq
      split at hq
      · rename_i hown
        have hg : ∀ r ∈ symsOf q.n as D.spans, r.Good q.ρ q.z := by
          unfold Deal.ownOk at hown
          rw [Bool.and_eq_true, Bool.and_eq_true] at hown
          exact own_goods hown.1.1
        repeat' split at hq
        all_goals try cases hq
        rename_i a u _ _
        refine ⟨a.r, a.d, rfl, rfl, fun k σk => ?_⟩
        obtain ⟨σp, hp⟩ := fills_patch (fun x => a.z (x + BitVec.ofNat 64 up)) q.ρ ps (q.n + (symsOf q.n as D.spans).length + countR ps) (lend_fit hl)
        generalize hc : (symsOf q.n as D.spans).length + (countR ps + countW ps) = c at *
        refine ⟨fun i => if i < q.n + (symsOf q.n as D.spans).length then ones64 else if i < q.n + c then σp i else σk (i - c), fun σ' hs F => ?_⟩
        unfold dealQ
        rw [ite_eq_right hv, hl]
        rcases lendQ_run (rw := rw) (F := F) (σ := σ') (pc := pc) (k := k) (m := q.z) hk syms_fit (lend_fit hl) hb (fun i hi hi' => (hs i hi).trans (ite_eq_left hi')) with h | ⟨h1, h2, h3⟩
        · exact .inl h
        · refine .inr ⟨fun i => σ' (i + c), fun i hi => ?_, ?_⟩
          · show σ' (i + c) = _
            rw [hs _ (by omega)]
            show (if _ then _ else if _ then _ else _) = _
            rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
          · dsimp only
            rw [h3, hc, hp σ' (fun i hi hi' => (hs i (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left (by omega)))), ← (lend_own (M := q.M) hl hg h1 h2).2 up a]
      · cases hq

end

end A64Safe.All
