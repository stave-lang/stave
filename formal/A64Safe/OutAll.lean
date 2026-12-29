import A64Safe.Final
import A64Safe.OutEnd
import A64Safe.SumOk
import A64Safe.OutLend

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.All

open A64 A64Run

def hav (p : Nat) (w : Width) (n : Nat) (k : Q) : Q := if n < fbase then .callT w n [] k else bad p

def fit (l : Pull) (w : Width) (n : Nat) (k : Q) : Q :=
  if l.sg = false ∧ topOf l < 2 ^ w.bits then .ite (.cmp .ult w (.var w n) (.lit (topOf l))) k (.ret (.lit 0)) else k

def qBeats : List Beat → Nat → (Nat → Q) → Q
  | [], n, k => k n
  | .note pc c :: t, n, k => .note pc c (qBeats t n k)
  | .move (.bind w r) :: t, n, k => .bind w r (qBeats t (n + 1) k)
  | .move (.load pc l _) :: t, n, k => hav pc l.wd n (fit l l.wd n (qBeats t (n + 1) k))
  | .move (.store ..) :: t, n, k => qBeats t n k
  | .move (.ask pc _) :: t, n, k => hav pc .x n (hav pc .x (n + 1) (qBeats t (n + 2) k))
  | .move (.deal pc _ D _ as) :: t, n, k => dealQ pc D as n (hav pc .x n (hav pc .x (n + 1) (qBeats t (n + 2) k)))
  | .move (.live ..) :: t, n, k => qBeats t n k
  | .move .free :: t, n, k => hav 0 .x n (qBeats t (n + 1) k)
  | .move (.fop w g as) :: t, n, k => if fbase ≤ g then .callT w g as (qBeats t (n + 1) k) else bad 0

def qFree : Q → Nat → Q
  | .ret e, _ => .ret e
  | .bind w r k, n => .bind w r (qFree k (n + 1))
  | .ite c t f, n => .ite c (qFree t n) (qFree f n)
  | .jump h as, _ => .jump h as
  | .callT w g as k, n => if fbase ≤ g then .callT w g as (qFree k (n + 1)) else bad 0
  | .callP pc w g _ k, n => if g < outBase then bad pc else hav pc w n (fit (pullOf w (g - outBase)) w n (qFree k (n + 1)))
  | .load pc w z o k, n => .load pc w z o (qFree k (n + 1))
  | .store pc w z o v k, n => .store pc w z o v (qFree k n)
  | .loadN pc h z o k, n => .loadN pc h z o (qFree k (n + 1))
  | .storeN pc h z o v k, n => .storeN pc h z o v (qFree k n)
  | .note pc c k, n => .note pc c (qFree k n)

def qBlk (b : SBlk) (n : Nat) : Q := qBeats b.moves n (qFree b.body)

def quests (bs : List SBlk) (c : Cfg) : List Q := (List.range c.ps.length).map fun h => qBlk (sblkAt bs h) (c.base h)

def fenceQ (a : Asm) : Q → Q
  | .ret e => .ret e
  | .bind w r k => .bind w r (fenceQ a k)
  | .ite c t f => .ite c (fenceQ a t) (fenceQ a f)
  | .jump h as => .jump h as
  | .callT w g as k => .callT w g as (fenceQ a k)
  | .callP pc w g as k => .callP pc w g as (fenceQ a k)
  | .load pc w z o k => fence a pc (widthBytes w) o (.load pc w z o (fenceQ a k))
  | .store pc w z o v k => fence a pc (widthBytes w) o (.store pc w z o v (fenceQ a k))
  | .loadN pc h z o k => fence a pc (nBytes h) o (.loadN pc h z o (fenceQ a k))
  | .storeN pc h z o v k => fence a pc (nBytes h) o (.storeN pc h z o v (fenceQ a k))
  | .note pc c k => .note pc c (fenceQ a k)

def fenced (a : Asm) (b : SBlk) : SBlk := ⟨b.moves, fenceQ a b.body⟩

theorem fence_strip (a : Asm) (pc n : Nat) (o : E) (k : Q) : (fence a pc n o k).strip = k.strip := by
  unfold fence
  split
  · rfl
  · dsimp only
    split <;> split <;> rfl

theorem fence_go {rw : Width} {C : Calls} (a : Asm) (pc p : Nat) (o : E) (k : Q) {n : Nat} {ρ : Env} {m : Mem} {x : Exit rw}
    (h : (fence a pc p o k).go C n ρ m = .ok x) : k.go C n ρ m = .ok x := by
  have one {pc : Nat} {c : Note} {k : Q} (h : (Q.note pc c k).go (rw := rw) C n ρ m = .ok x) : k.go C n ρ m = .ok x := by
    unfold Q.go at h
    split at h
    · exact h
    · cases h
  unfold fence at h
  split at h
  · exact h
  · dsimp only at h
    split at h
    · have h := one h
      split at h
      · exact one h
      · exact h
    · split at h
      · exact one h
      · exact h

theorem fenceQ_strip (a : Asm) (q : Q) : (fenceQ a q).strip = q.strip := by
  induction q with
  | ret e => rfl
  | jump h as => rfl
  | bind w r k ih => exact congrArg (Prog.bind w r) ih
  | ite c t f iht ihf =>
    show Prog.ite c (fenceQ a t).strip (fenceQ a f).strip = _
    rw [iht, ihf]
    rfl
  | callT w g as k ih => exact congrArg (Prog.callT w g as) ih
  | callP pc w g as k ih => exact congrArg (Prog.callP w g as) ih
  | load pc w z o k ih => exact (fence_strip _ _ _ _ _).trans (congrArg (Prog.load w o) ih)
  | store pc w z o v k ih => exact (fence_strip _ _ _ _ _).trans (congrArg (Prog.store w z o v) ih)
  | loadN pc hf z o k ih => exact (fence_strip _ _ _ _ _).trans (congrArg (Prog.loadN hf o) ih)
  | storeN pc hf z o v k ih => exact (fence_strip _ _ _ _ _).trans (congrArg (Prog.storeN hf z o v) ih)
  | note pc c k ih => exact ih

theorem fenceQ_go {rw : Width} {C : Calls} (a : Asm) (q : Q) : ∀ {n : Nat} {ρ : Env} {m : Mem} {x : Exit rw},
    (fenceQ a q).go C n ρ m = .ok x → q.go C n ρ m = .ok x := by
  induction q with
  | ret e => exact id
  | jump h as => exact id
  | bind w r k ih => exact ih
  | ite c t f iht ihf =>
    intro n ρ m x h
    unfold fenceQ Q.go at h
    unfold Q.go
    split at h
    · rename_i hc
      rw [ite_eq_left hc]
      exact iht h
    · rename_i hc
      rw [ite_eq_right hc]
      exact ihf h
  | callT w g as k ih => exact ih
  | callP pc w g as k ih =>
    intro n ρ m x h
    unfold fenceQ Q.go at h
    unfold Q.go
    split at h
    · exact ih h
    · cases h
  | load pc w z o k ih =>
    intro n ρ m x h
    have h := fence_go _ _ _ _ _ h
    unfold Q.go at h ⊢
    split at h
    · exact ih h
    · cases h
  | store pc w z o v k ih =>
    intro n ρ m x h
    have h := fence_go _ _ _ _ _ h
    unfold Q.go at h ⊢
    split at h
    · exact ih h
    · cases h
  | loadN pc hf z o k ih =>
    intro n ρ m x h
    have h := fence_go _ _ _ _ _ h
    unfold Q.go at h ⊢
    split at h
    · exact ih h
    · cases h
  | storeN pc hf z o v k ih =>
    intro n ρ m x h
    have h := fence_go _ _ _ _ _ h
    unfold Q.go at h ⊢
    split at h
    · exact ih h
    · cases h
  | note pc c k ih =>
    intro n ρ m x h
    unfold fenceQ Q.go at h
    unfold Q.go
    split at h
    · rename_i hc
      rw [ite_eq_left hc]
      exact ih h
    · cases h

theorem fenced_at (a : Asm) (bs : List SBlk) (h : Nat) : sblkAt (bs.map (fenced a)) h = fenced a (sblkAt bs h) := by
  unfold sblkAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bs[h]? <;> rfl

theorem fenced_strip (a : Asm) (bs : List SBlk) : (bs.map (fenced a)).map SBlk.strip = bs.map SBlk.strip := by
  rw [List.map_map]
  refine List.map_congr_left fun b _ => ?_
  show SBlk.strip ⟨b.moves, fenceQ a b.body⟩ = b.strip
  unfold SBlk.strip
  rw [fenceQ_strip]

theorem fenced_run {rw : Width} {C : Calls} (a : Asm) {bs : List SBlk} (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB} {x : BitVec rw.bits × Mem},
    outerS rw C (bs.map (fenced a)) k h as m M ans hp = .ok x → outerS rw C bs k h as m M ans hp = .ok x := by
  induction k with
  | zero => intro h as m M ans hp x e; cases e
  | succ k ih =>
    intro h as m M ans hp x e
    unfold outerS at e ⊢
    rw [fenced_at] at e
    have hm : (fenced a (sblkAt bs h)).moves = (sblkAt bs h).moves := rfl
    rw [hm] at e
    split at e
    · cases e
    · split at e
      · cases e
      · rename_i r hr
        rw [fenceQ_go a _ hr]
        exact e
      · rename_i h' as' m' hr
        rw [fenceQ_go a _ hr]
        exact ih e

theorem fenced_gone {rw : Width} {C : Calls} (a : Asm) {bs : List SBlk} (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB} {pc : Nat},
    outerS rw C (bs.map (fenced a)) k h as m M ans hp = .error (.gone pc) → outerS rw C bs k h as m M ans hp = .error (.gone pc) := by
  induction k with
  | zero => intro h as m M ans hp pc e; cases e
  | succ k ih =>
    intro h as m M ans hp pc e
    unfold outerS at e ⊢
    rw [fenced_at] at e
    have hm : (fenced a (sblkAt bs h)).moves = (sblkAt bs h).moves := rfl
    rw [hm] at e
    split at e
    · exact e
    · split at e
      · rename_i e' hr
        cases e
        exact absurd hr (go_back _)
      · cases e
      · rename_i h' as' m' hr
        rw [fenceQ_go a _ hr]
        exact ih e

def KeptOr (o : OFn) (bs : List SBlk) (a : Asm) (as : List Val) (M : Mem) (ans : List Answer) : Prop :=
  ∃ k, (∃ x, outerS o.u.sig.ret noCalls (bs.map (fenced a)) k 0 as noMem M ans = .ok x) ∨ ∃ pc, outerS o.u.sig.ret noCalls (bs.map (fenced a)) k 0 as noMem M ans = .error (.gone pc)

def Kept (o : OFn) (bs : List SBlk) (a : Asm) (as : List Val) (M : Mem) (ans : List Answer) : Prop :=
  ∃ k x, outerS o.u.sig.ret noCalls (bs.map (fenced a)) k 0 as noMem M ans = .ok x

section

variable {rw : Width} {sk : List Nat} {C : Calls} {F : Nat → List Val → Mem → Out rw}

theorem note_run {p n : Nat} {c : Note} {k : Q} {ρ : Env} {m : Mem} (hs : sk = []) :
    (c.ok ρ = true ∧ (Q.note p c k).run (rw := rw) sk.contains C F n ρ m = k.run sk.contains C F n ρ m) ∨
      Trap ((Q.note p c k).run (rw := rw) sk.contains C F n ρ m) := by
  subst hs
  simp only [Q.run]
  cases hv : c.ok ρ with
  | false => exact .inr ⟨_, _, rfl⟩
  | true => exact .inl ⟨rfl, rfl⟩

theorem hav_run {σ : Nat → BitVec 64} {p n : Nat} {w : Width} {k : Q} {ρ : Env} {m : Mem} {v : BitVec w.bits} (h : σ n = zx w v) :
    (hav p w n k).run (rw := rw) sk.contains (src σ) F n ρ m = k.run sk.contains (src σ) F (n + 1) (ρ.set n (Val.mk w v)) m ∨
      Trap ((hav p w n k).run (rw := rw) sk.contains (src σ) F n ρ m) := by
  unfold hav
  split
  · rename_i hn
    left
    have h1 : (src σ).t w n (argVals ρ []) = v := by
      show (if fbase ≤ n then _ else _) = _
      rw [ite_eq_right (by omega), h, of64_zx]
    simp only [Q.run, h1]
  · exact .inr (bad_run _ _ _ _)

theorem fit_run {l : Pull} {w : Width} {n : Nat} {k : Q} {ρ : Env} {m : Mem} {v : BitVec w.bits} (h : l.sg = false → v.toNat < topOf l) :
    (fit l w n k).run (rw := rw) sk.contains C F (n + 1) (ρ.set n (Val.mk w v)) m = k.run sk.contains C F (n + 1) (ρ.set n (Val.mk w v)) m := by
  unfold fit
  split
  · rename_i hc
    have h1 : (Cnd.cmp .ult w (.var w n) (.lit (topOf l))).ev (ρ.set n (Val.mk w v)) = true := by
      simp only [Cnd.ev, evCmp, var_set, E.ev, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt hc.2]
      exact h hc.1
    simp only [Q.run, h1, ite_true]
  · rfl

end

theorem raw_lt {l : Pull} {s : State} {a v : BitVec 64} (h : l.raw s a = some v) (hs : l.sg = false) : v.toNat < topOf l := by
  obtain ⟨mw, sg, wd⟩ := l
  dsimp only at hs
  subst hs
  simp only [Pull.raw, Bool.false_eq_true, ite_false] at h
  cases mw <;> simp only [readMem, Option.map_eq_some_iff] at h
  · obtain ⟨b, _, rfl⟩ := h
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt
  · obtain ⟨b, _, rfl⟩ := h
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt
  · obtain ⟨b, _, rfl⟩ := h
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt
  · exact v.isLt

theorem get_lt {l : Pull} {w : Width} {M : Mem} {a : BitVec 64} {v : BitVec w.bits}
    (h : (l.raw { State.empty with mem := M } a).map (of64 w) = some v) (hs : l.sg = false) : v.toNat < topOf l := by
  obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Nat.lt_of_le_of_lt (of64_le w x) (raw_lt h1 hs)

def put (σ : Nat → BitVec 64) (n : Nat) (v : BitVec 64) : Nat → BitVec 64 := fun i => if i = n then v else σ i

theorem run_blank {a : Move} {q q' : Now} (h : a.run q = .ok q') (hb : Blank q.n q.ρ) : Blank q'.n q'.ρ := by
  cases a <;> simp only [Move.run] at h <;> (repeat' split at h) <;> cases h <;> first
    | exact hb
    | exact hb.set _
    | exact (hb.set _).set _

theorem step_sim {rw : Width} {sk : List Nat} (hk : sk = []) (K : Nat → Q) (t : List Beat) {a : Move} {q q' : Now} (hb : Blank q.n q.ρ) (hq : a.run q = .ok q') (σr : Nat → BitVec 64) :
    ∃ σ : Nat → BitVec 64, ∀ σ', (∀ i, q.n ≤ i → σ' i = σ i) → ∀ F,
      (∃ σ'', (∀ i, q'.n ≤ i → σ'' i = σr i) ∧
        (qBeats (.move a :: t) q.n K).run (rw := rw) sk.contains (src σ') F q.n q.ρ q.z = (qBeats t q'.n K).run sk.contains (src σ'') F q'.n q'.ρ q'.z) ∨
        Trap ((qBeats (.move a :: t) q.n K).run (rw := rw) sk.contains (src σ') F q.n q.ρ q.z) := by
  have same {n' : Nat} {σ' σ : Nat → BitVec 64} (hs : ∀ i, q.n ≤ i → σ' i = σ i) (hn : q.n ≤ n') (h : ∀ i, n' ≤ i → σ i = σr i) : ∀ i, n' ≤ i → σ' i = σr i :=
    fun i hi => (hs i (Nat.le_trans hn hi)).trans (h i hi)
  have two (pc : Nat) (v d : BitVec 64) (z : Mem) {σ' : Nat → BitVec 64} (F : Nat → List Val → Mem → Out rw) (h0 : σ' q.n = v) (h1 : σ' (q.n + 1) = d) :
      (hav pc .x q.n (hav pc .x (q.n + 1) (qBeats t (q.n + 2) K))).run (rw := rw) sk.contains (src σ') F q.n q.ρ z =
          (qBeats t (q.n + 2) K).run sk.contains (src σ') F (q.n + 2) ((q.ρ.set q.n (.x v)).set (q.n + 1) (.x d)) z ∨
        Trap ((hav pc .x q.n (hav pc .x (q.n + 1) (qBeats t (q.n + 2) K))).run (rw := rw) sk.contains (src σ') F q.n q.ρ z) := by
    have hn : σ' q.n = zx .x v := h0
    have hn' : σ' (q.n + 1) = zx .x d := h1
    rcases hav_run (rw := rw) (sk := sk) (F := F) (p := pc) (k := hav pc .x (q.n + 1) (qBeats t (q.n + 2) K)) (ρ := q.ρ) (m := z) hn with h3 | h3
    · rcases hav_run (rw := rw) (sk := sk) (F := F) (p := pc) (k := qBeats t (q.n + 2) K) (ρ := q.ρ.set q.n (Val.mk .x v)) (m := z) hn' with h4 | ⟨y, p, h4⟩
      · exact .inl (h3.trans h4)
      · exact .inr ⟨y, p, h3.trans h4⟩
    · exact .inr h3
  have pair (v d : BitVec 64) : ∀ i, q.n + 2 ≤ i → put (put σr (q.n + 1) d) q.n v i = σr i :=
    fun i hi => (ite_eq_right (by omega)).trans (ite_eq_right (by omega))
  have one (v : BitVec 64) : ∀ i, q.n + 1 ≤ i → put σr q.n v i = σr i := fun i hi => ite_eq_right (by omega)
  cases a with
  | bind w r =>
    cases hq
    exact ⟨σr, fun σ' hs F => .inl ⟨σ', same hs (Nat.le_succ _) fun _ _ => rfl, rfl⟩⟩
  | load pc l a =>
    simp only [Move.run] at hq
    split at hq
    · rename_i v hv
      cases hq
      refine ⟨put σr q.n (zx l.wd v), fun σ' hs F => ?_⟩
      have hn : σ' q.n = zx l.wd v := by rw [hs q.n (Nat.le_refl _)]; exact ite_eq_left rfl
      rcases hav_run (rw := rw) (sk := sk) (F := F) (p := pc) (k := fit l l.wd q.n (qBeats t (q.n + 1) K)) (ρ := q.ρ) (m := q.z) hn with h3 | h3
      · exact .inl ⟨σ', same hs (Nat.le_succ _) (one _), h3.trans (fit_run (get_lt hv))⟩
      · exact .inr h3
    · cases hq
  | store pc mw a w v =>
    simp only [Move.run] at hq
    split at hq
    · cases hq
      exact ⟨σr, fun σ' hs F => .inl ⟨σ', hs, rfl⟩⟩
    · cases hq
  | ask pc g =>
    simp only [Move.run] at hq
    split at hq
    · cases hq
    · rename_i a u _
      cases hq
      refine ⟨put (put σr (q.n + 1) a.d) q.n a.r, fun σ' hs F => ?_⟩
      rcases two pc a.r a.d q.z F ((hs q.n (Nat.le_refl _)).trans (ite_eq_left rfl)) ((hs (q.n + 1) (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left rfl))) with h | h
      · exact .inl ⟨σ', same hs (Nat.le_add_right _ _) (pair _ _), h⟩
      · exact .inr h
  | deal pc g D up as =>
    obtain ⟨r, d, h1, h2, h3⟩ := lent_go (rw := rw) hk hb hq
    obtain ⟨σ, h4⟩ := h3 (hav pc .x q.n (hav pc .x (q.n + 1) (qBeats t (q.n + 2) K))) (put (put σr (q.n + 1) d) q.n r)
    refine ⟨σ, fun σ' hs F => ?_⟩
    have e : (qBeats (.move (.deal pc g D up as) :: t) q.n K).run (rw := rw) sk.contains (src σ') F q.n q.ρ q.z =
        (dealQ pc D as q.n (hav pc .x q.n (hav pc .x (q.n + 1) (qBeats t (q.n + 2) K)))).run sk.contains (src σ') F q.n q.ρ q.z := rfl
    rw [e]
    rcases h4 σ' hs F with h5 | ⟨σ'', h5, h6⟩
    · exact .inr h5
    · rw [h6, h1, h2]
      rcases two pc r d q'.z (σ' := σ'') F ((h5 q.n (Nat.le_refl _)).trans (ite_eq_left rfl)) ((h5 (q.n + 1) (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left rfl))) with h | h
      · exact .inl ⟨σ'', fun i hi => (h5 i (by exact Nat.le_trans (Nat.le_add_right _ 2) hi)).trans (pair _ _ i hi), h⟩
      · exact .inr h
  | live pc a =>
    simp only [Move.run] at hq
    split at hq
    · cases hq
    · cases hq
      exact ⟨σr, fun σ' hs F => .inl ⟨σ', hs, rfl⟩⟩
  | free =>
    simp only [Move.run] at hq
    split at hq
    · cases hq
    · rename_i a u _
      cases hq
      refine ⟨put σr q.n a.r, fun σ' hs F => ?_⟩
      have hn : σ' q.n = zx .x a.r := by rw [hs q.n (Nat.le_refl _)]; exact ite_eq_left rfl
      rcases hav_run (rw := rw) (sk := sk) (F := F) (p := 0) (k := qBeats t (q.n + 1) K) (ρ := q.ρ) (m := q.z) hn with h | h
      · exact .inl ⟨σ', same hs (Nat.le_succ _) (one _), h⟩
      · exact .inr h
  | fop w g as =>
    cases hq
    refine ⟨σr, fun σ' hs F => ?_⟩
    by_cases hg : fbase ≤ g
    · have h3 : (src σ').t w g (argVals q.ρ as) = fopT w g (argVals q.ρ as) := ite_eq_left hg
      refine .inl ⟨σ', same hs (Nat.le_succ _) fun _ _ => rfl, ?_⟩
      show (if fbase ≤ g then Q.callT w g as (qBeats t (q.n + 1) K) else bad 0).run _ _ _ _ _ _ = _
      rw [ite_eq_left hg]
      simp only [Q.run, h3]
    · right
      show Trap ((if fbase ≤ g then Q.callT w g as (qBeats t (q.n + 1) K) else bad 0).run _ _ _ _ _ _)
      rw [ite_eq_right hg]
      exact bad_run _ _ _ _

theorem moves_sim {rw : Width} {sk : List Nat} (hk : sk = []) (K : Nat → Q) (Pr : (Nat → List Val → Mem → Out rw) → Out rw → Prop) (σe : Nat → BitVec 64) :
    ∀ (l : List Beat) (q q1 : Now), Blank q.n q.ρ → runs (bare l) q = .ok q1 →
    (∀ σ', (∀ i, q1.n ≤ i → σ' i = σe i) → ∀ F, Pr F ((K q1.n).run (rw := rw) sk.contains (src σ') F q1.n q1.ρ q1.z) ∨ Trap ((K q1.n).run (rw := rw) sk.contains (src σ') F q1.n q1.ρ q1.z)) →
    ∃ σ : Nat → BitVec 64, ∀ σ', (∀ i, q.n ≤ i → σ' i = σ i) → ∀ F,
      (beats l q = .ok q1 ∧ Pr F ((qBeats l q.n K).run (rw := rw) sk.contains (src σ') F q.n q.ρ q.z)) ∨
        Trap ((qBeats l q.n K).run (rw := rw) sk.contains (src σ') F q.n q.ρ q.z)
  | [], q, q1, _, h, he => by
    cases h
    refine ⟨σe, fun σ' hs F => ?_⟩
    rcases he σ' hs F with h1 | h1
    · exact .inl ⟨rfl, h1⟩
    · exact .inr h1
  | .note pc c :: t, q, q1, hb, h, he => by
    obtain ⟨σ, h2⟩ := moves_sim hk K Pr σe t q q1 hb h he
    refine ⟨σ, fun σ' hs F => ?_⟩
    rcases note_run (rw := rw) (C := src σ') (F := F) (p := pc) (n := q.n) (c := c) (k := qBeats t q.n K) (ρ := q.ρ) (m := q.z) hk with ⟨h3, h4⟩ | h3
    · show (beats (.note pc c :: t) q = _ ∧ Pr F ((Q.note pc c (qBeats t q.n K)).run _ _ _ _ _ _)) ∨ Trap ((Q.note pc c (qBeats t q.n K)).run _ _ _ _ _ _)
      rw [h4]
      have h5 : beats (.note pc c :: t) q = beats t q := by
        simp only [beats, Beat.run, h3, ite_true]
      rw [h5]
      exact h2 σ' hs F
    · exact .inr h3
  | .move a :: t, q, q1, hb, h, he => by
    have h : runs (a :: bare t) q = .ok q1 := h
    unfold runs at h
    split at h
    · rename_i q' hq
      have h5 : beats (.move a :: t) q = beats t q' := by simp only [beats, Beat.run, hq]
      obtain ⟨σ0, h2⟩ := moves_sim hk K Pr σe t q' q1 (run_blank hq hb) h he
      obtain ⟨σ, h3⟩ := step_sim (rw := rw) hk K t hb hq σ0
      refine ⟨σ, fun σ' hs F => ?_⟩
      rcases h3 σ' hs F with ⟨σ'', h6, h4⟩ | h4
      · rw [h5, h4]
        exact h2 σ'' h6 F
      · exact .inr h4
    · cases h

theorem moves_stop {rw : Width} {sk : List Nat} (hk : sk = []) (K : Nat → Q) (e : Halt) : ∀ (l : List Beat) (q : Now), Blank q.n q.ρ → runs (bare l) q = .error e →
    ∃ σ : Nat → BitVec 64, ∀ σ', (∀ i, q.n ≤ i → σ' i = σ i) → ∀ F,
      (e ≠ .inner ∧ beats l q = .error (haltOf e)) ∨ Trap ((qBeats l q.n K).run (rw := rw) sk.contains (src σ') F q.n q.ρ q.z)
  | [], _, _, h => by cases h
  | .note p c :: t, q, hb, h => by
    obtain ⟨σ, h2⟩ := moves_stop (rw := rw) hk K e t q hb h
    refine ⟨σ, fun σ' hs F => ?_⟩
    rcases note_run (rw := rw) (C := src σ') (F := F) (p := p) (n := q.n) (c := c) (k := qBeats t q.n K) (ρ := q.ρ) (m := q.z) hk with ⟨h3, h4⟩ | h3
    · show (e ≠ .inner ∧ beats (.note p c :: t) q = _) ∨ Trap ((Q.note p c (qBeats t q.n K)).run _ _ _ _ _ _)
      rw [h4]
      have h5 : beats (.note p c :: t) q = beats t q := by
        simp only [beats, Beat.run, h3, ite_true]
      rw [h5]
      exact h2 σ' hs F
    · exact .inr h3
  | .move a :: t, q, hb, h => by
    have h : runs (a :: bare t) q = .error e := h
    unfold runs at h
    split at h
    · rename_i q' hq
      have h5 : beats (.move a :: t) q = beats t q' := by simp only [beats, Beat.run, hq]
      obtain ⟨σ0, h2⟩ := moves_stop (rw := rw) hk K e t q' (run_blank hq hb) h
      obtain ⟨σ, h3⟩ := step_sim (rw := rw) hk K t hb hq σ0
      refine ⟨σ, fun σ' hs F => ?_⟩
      rcases h3 σ' hs F with ⟨σ'', h6, h4⟩ | h4
      · rw [h5, h4]
        exact h2 σ'' h6 F
      · exact .inr h4
    · rename_i e' he
      cases h
      by_cases hi : e = .inner
      · subst hi
        cases a with
        | deal pc g D up as =>
          obtain ⟨σ, h1⟩ := lent_stop (rw := rw) hk hb he (hav pc .x q.n (hav pc .x (q.n + 1) (qBeats t (q.n + 2) K)))
          exact ⟨σ, fun σ' hs F => .inr (h1 σ' hs F)⟩
        | _ => rcases (whole_run (m := _) rfl q).1 _ he rfl with h1 | ⟨_, h1⟩ <;> cases h1
      · exact ⟨fun _ => 0#64, fun σ' _ F => .inl ⟨hi, by simp only [beats, Beat.run, he]⟩⟩

def Meant {rw : Width} (F : Nat → List Val → Mem → Out rw) (x : Except Break (Exit rw)) (y : Out rw) : Prop :=
  match x with
  | .ok (.ret r) => y = .ok r
  | .ok (.jump h as m) => y = F h as m
  | .error _ => False

theorem body_sim {rw : Width} {sk : List Nat} (hk : sk = []) (M : Mem) (p : Q) : ∀ (n : Nat) (ρ : Env) (m : Mem),
    (∀ pc, p.strip.go (rw := rw) (noCalls.on M) n ρ m ≠ .error (.outside pc)) →
    ∃ σ : Nat → BitVec 64, ∀ σ', (∀ i, n ≤ i → σ' i = σ i) → ∀ F,
      Meant F (p.go (rw := rw) (noCalls.on M) n ρ m) ((qFree p n).run (rw := rw) sk.contains (src σ') F n ρ m) ∨
        Trap ((qFree p n).run (rw := rw) sk.contains (src σ') F n ρ m) := by
  induction p with
  | ret e => exact fun n ρ m _ => ⟨fun _ => 0#64, fun σ' _ F => .inl rfl⟩
  | jump h as => exact fun n ρ m _ => ⟨fun _ => 0#64, fun σ' _ F => .inl rfl⟩
  | bind w r k ih =>
    intro n ρ m h
    obtain ⟨σ, h1⟩ := ih (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) m h
    exact ⟨σ, fun σ' hs F => h1 σ' (fun i hi => hs i (Nat.le_of_succ_le hi)) F⟩
  | ite c t f iht ihf =>
    intro n ρ m h
    unfold Q.strip Prog.go at h
    cases hc : c.ev ρ with
    | true =>
      simp only [hc, ite_true] at h
      obtain ⟨σ, h1⟩ := iht n ρ m h
      refine ⟨σ, fun σ' hs F => ?_⟩
      simp only [qFree, Q.run, Q.go, hc, ite_true]
      exact h1 σ' hs F
    | false =>
      simp only [hc, Bool.false_eq_true, ite_false] at h
      obtain ⟨σ, h1⟩ := ihf n ρ m h
      refine ⟨σ, fun σ' hs F => ?_⟩
      simp only [qFree, Q.run, Q.go, hc, Bool.false_eq_true, ite_false]
      exact h1 σ' hs F
  | callT w g as k ih =>
    intro n ρ m h
    obtain ⟨σ, h1⟩ := ih (n + 1) (ρ.set n (Val.mk w ((noCalls.on M).t w g (argVals ρ as)))) m h
    refine ⟨σ, fun σ' hs F => ?_⟩
    unfold qFree
    split
    · rename_i hg
      have h3 : (src σ').t w g (argVals ρ as) = (noCalls.on M).t w g (argVals ρ as) := ite_eq_left hg
      simp only [Q.run, Q.go, h3]
      exact h1 σ' (fun i hi => hs i (Nat.le_of_succ_le hi)) F
    · exact .inr (bad_run _ _ _ _)
  | callP pc w g as k ih =>
    intro n ρ m h
    by_cases hg : g < outBase
    · refine ⟨fun _ => 0#64, fun σ' hs F => .inr ?_⟩
      unfold qFree
      rw [ite_eq_left hg]
      exact bad_run _ _ _ _
    · unfold Q.strip Prog.go at h
      cases hv : (noCalls.on M).p w g (argVals ρ as) with
      | none =>
        rw [hv] at h
        dsimp only at h
        rw [ite_eq_right hg] at h
        exact absurd rfl (h _)
      | some v =>
        rw [hv] at h
        obtain ⟨σ, h1⟩ := ih (n + 1) (ρ.set n (Val.mk w v)) m h
        refine ⟨put σ n (zx w v), fun σ' hs F => ?_⟩
        have hn : σ' n = zx w v := by rw [hs n (Nat.le_refl _)]; exact ite_eq_left rfl
        have hr : (pullOf w (g - outBase)).sg = false → v.toNat < topOf (pullOf w (g - outBase)) := by
          have hv' : (if g < outBase then noCalls.p w g (argVals ρ as) else _) = some v := hv
          rw [ite_eq_right hg] at hv'
          split at hv'
          · exact get_lt hv'
          · cases hv'
        have hq : qFree (.callP pc w g as k) n = hav pc w n (fit (pullOf w (g - outBase)) w n (qFree k (n + 1))) := ite_eq_right hg
        rw [hq]
        unfold Q.go
        rw [hv]
        dsimp only
        rcases hav_run (rw := rw) (sk := sk) (F := F) (p := pc) (k := fit (pullOf w (g - outBase)) w n (qFree k (n + 1))) (ρ := ρ) (m := m) hn with h3 | h3
        · rw [h3, fit_run hr]
          refine h1 σ' (fun i hi => ?_) F
          rw [hs i (by omega)]
          exact ite_eq_right (by omega)
        · exact .inr h3
  | load pc w z o k ih =>
    intro n ρ m h
    unfold Q.strip Prog.go at h
    cases hv : ldW m (o.ev ρ .x) w with
    | none =>
      refine ⟨fun _ => 0#64, fun σ' hs F => .inr ?_⟩
      simp only [qFree, Q.run, hv]
      exact ⟨_, _, rfl⟩
    | some v =>
      rw [hv] at h
      obtain ⟨σ, h1⟩ := ih (n + 1) (ρ.set n (Val.mk w v)) m h
      refine ⟨σ, fun σ' hs F => ?_⟩
      simp only [qFree, Q.run, Q.go, hv]
      exact h1 σ' (fun i hi => hs i (Nat.le_of_succ_le hi)) F
  | store pc w z o v k ih =>
    intro n ρ m h
    unfold Q.strip Prog.go at h
    cases hv : stW z m (o.ev ρ .x) w (v.ev ρ w) with
    | none =>
      refine ⟨fun _ => 0#64, fun σ' hs F => .inr ?_⟩
      simp only [qFree, Q.run, hv]
      exact ⟨_, _, rfl⟩
    | some m' =>
      rw [hv] at h
      obtain ⟨σ, h1⟩ := ih n ρ m' h
      refine ⟨σ, fun σ' hs F => ?_⟩
      simp only [qFree, Q.run, Q.go, hv]
      exact h1 σ' hs F
  | loadN pc hf z o k ih =>
    intro n ρ m h
    unfold Q.strip Prog.go at h
    cases hv : ldN m (o.ev ρ .x) hf with
    | none =>
      refine ⟨fun _ => 0#64, fun σ' hs F => .inr ?_⟩
      simp only [qFree, Q.run, hv]
      exact ⟨_, _, rfl⟩
    | some v =>
      rw [hv] at h
      obtain ⟨σ, h1⟩ := ih (n + 1) (ρ.set n (Val.mk .w v)) m h
      refine ⟨σ, fun σ' hs F => ?_⟩
      simp only [qFree, Q.run, Q.go, hv]
      exact h1 σ' (fun i hi => hs i (Nat.le_of_succ_le hi)) F
  | storeN pc hf z o v k ih =>
    intro n ρ m h
    unfold Q.strip Prog.go at h
    cases hv : stN z m (o.ev ρ .x) hf (v.ev ρ .w) with
    | none =>
      refine ⟨fun _ => 0#64, fun σ' hs F => .inr ?_⟩
      simp only [qFree, Q.run, hv]
      exact ⟨_, _, rfl⟩
    | some m' =>
      rw [hv] at h
      obtain ⟨σ, h1⟩ := ih n ρ m' h
      refine ⟨σ, fun σ' hs F => ?_⟩
      simp only [qFree, Q.run, Q.go, hv]
      exact h1 σ' hs F
  | note pc c k ih =>
    intro n ρ m h
    obtain ⟨σ, h1⟩ := ih n ρ m h
    refine ⟨σ, fun σ' hs F => ?_⟩
    rcases note_run (rw := rw) (C := src σ') (F := F) (p := pc) (n := n) (c := c) (k := qFree k n) (ρ := ρ) (m := m) hk with ⟨h3, h4⟩ | h3
    · unfold qFree
      rw [h4]
      simp only [Q.go, h3, ite_true]
      exact h1 σ' hs F
    · exact .inr h3

theorem blk_sim {rw : Width} {sk : List Nat} (hk : sk = []) {b : SBlk} {as : List Val} {M m : Mem} {ans : List Answer} {hp : HeapB} {q : Now}
    (h1 : runs b.strip.moves ⟨as.length, envOf as, M, ans, m, hp⟩ = .ok q) (h2 : ∀ pc, b.strip.body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z ≠ .error (.outside pc)) :
    ∃ σ : Nat → BitVec 64, ∀ F, (beats b.moves ⟨as.length, envOf as, M, ans, m, hp⟩ = .ok q ∧
      Meant F (b.body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z) ((qBlk b as.length).run (rw := rw) sk.contains (src σ) F as.length (envOf as) m)) ∨
        Trap ((qBlk b as.length).run (rw := rw) sk.contains (src σ) F as.length (envOf as) m) := by
  obtain ⟨σe, h5⟩ := body_sim (rw := rw) hk q.M b.body q.n q.ρ q.z h2
  obtain ⟨σ, h4⟩ := moves_sim (rw := rw) hk (qFree b.body) (fun F y => Meant F (b.body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z) y) σe b.moves _ _ (blank_env as) h1 h5
  exact ⟨σ, h4 σ fun _ _ => rfl⟩

theorem Stowed.same {m : Mem} : ∀ {cs : List (Nat × Width)} {vs us : List Val}, Stowed m cs vs → Stowed m cs us → vs = us
  | [], [], [], _, _ => rfl
  | (x, w) :: cs, v :: vs, u :: us, h1, h2 => by
    have h3 := h1.1.symm.trans h2.1
    have h4 : v = u := by rw [← h1.2.1, ← h2.2.1, Option.some.inj h3]
    rw [h4, Stowed.same h1.2.2 h2.2.2]
  | [], _ :: _, _, h, _ => h.elim
  | [], [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem raised_blk {rw : Width} {L : Cfg} {C : Calls} {qs qs' : List Q} (e : raised L qs = some qs') {F F' : Nat → List Val → Mem → Out rw} {h : Nat} {as vs : List Val} {m : Mem}
    (hF : ∀ h as vs m, Stowed m (L.cellsAt h) vs → F h as m = F' h (as ++ vs) m)
    (hl : as.length = L.base h) (hv : Stowed m (L.cellsAt h) vs) {x : Out rw}
    (hr : (body qs' h).run L.sk.contains C F' (as ++ vs).length (envOf (as ++ vs)) m = x) (hx : Settled L.sk.contains x) :
    (body qs h).run L.sk.contains C F as.length (envOf as) m = x := by
  unfold raised at e
  split at e
  · rename_i hc
    cases e
    have none_ (h : Nat) : L.cellsAt h = [] := by unfold Cfg.cellsAt; rw [hc]; rfl
    have hv0 : vs = [] := by
      rw [none_] at hv
      cases vs with
      | nil => rfl
      | cons v vs => exact hv.elim
    subst hv0
    rw [List.append_nil] at hr
    have hf : F = F' := by
      funext h as m
      have := hF h as [] m (by rw [none_]; trivial)
      rwa [List.append_nil] at this
    rw [hf]
    exact hr
  · split at e
    · rcases raiseFrom_at e h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1]; rw [h2] at hr; exact hr
      · rw [Nat.zero_add] at h1 h2
        have h3 := hv.length
        rw [← hl, ← h3] at h2
        rw [List.length_append] at hr
        refine raise_run (fun h as vs m x _ hs h4 _ => (hF h as vs m hs).trans h4) _ _ _ _ _ _ m x h2 (Nat.le_refl _) (envOf_moved as vs) ?_ hr hx
        refine seats_on h1 hv (Nat.le_refl _) fun j v hj => ?_
        unfold envOf
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hj]
        rfl
    · cases e

def certAll (bs : List SBlk) (c : Cfg) (pre : Ask := {}) : Bool :=
  c.sk.isEmpty && c.term && c.cs.isEmpty && match raised c (quests bs c) with
    | some qs => passes c qs pre
    | none => false

theorem body_at {bs : List SBlk} {c : Cfg} {h : Nat} (hh : h < c.ps.length) :
    body (quests bs c) h = qBlk (sblkAt bs h) (c.base h) := by
  unfold body quests
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hh]
  rfl

def Spot (c : Cfg) (k h : Nat) (as : List Val) (m : Mem) : Prop :=
  ∃ vs ws I, Stowed m (c.cellsAt h) vs ∧ c.ps[h]? = some ws ∧ c.invs[h]? = some I ∧ InvOk ws I (as ++ vs) m ∧ enc (rk (envOf (as ++ vs)) I.rank) < k

theorem src_ok {c : Cfg} (h : c.cs.isEmpty = true) (σ : Nat → BitVec 64) : CallsOk c (src σ) := by
  refine ⟨fun w j as => ?_, fun g ws w hg => ?_⟩
  · have h1 : fbase ≤ j + fbase := Nat.le_add_left fbase j
    generalize j + fbase = g at h1 ⊢
    exact ite_eq_left h1
  · rw [List.isEmpty_iff.1 h] at hg
    cases hg

theorem ok_inj {rw : Width} {a b : BitVec rw.bits} (h : (Except.ok a : Out rw) = .ok b) : a = b := by cases h; rfl

theorem ones_apart (rw : Width) : (0#rw.bits) ≠ 1#rw.bits := by cases rw <;> decide

open Classical in
theorem spot_next {rw : Width} {bs : List SBlk} {c : Cfg} {qs' : List Q} (h1 : c.sk = []) (h2_ : c.term = true) (h3 : c.cs.isEmpty = true)
    (h4 : raised c (quests bs c) = some qs') {pre : Ask} (h5 : passes c qs' pre = true) {k h : Nat} {as : List Val} {m : Mem} (hs : Spot c (k + 1) h as m)
    {σ : Nat → BitVec 64} {X : Except Break (Exit rw)} {A : Prop}
    (sim : ∀ F, (A ∧ Meant F X ((qBlk (sblkAt bs h) as.length).run (rw := rw) c.sk.contains (src σ) F as.length (envOf as) m)) ∨
      Trap ((qBlk (sblkAt bs h) as.length).run (rw := rw) c.sk.contains (src σ) F as.length (envOf as) m)) :
    A ∧ ((∃ r, X = .ok (.ret r)) ∨ ∃ h' as' m', X = .ok (.jump h' as' m') ∧ Spot c k h' as' m') := by
  obtain ⟨vs, ws, I, hv, hp, hI, hin, hk⟩ := hs
  have hh : h < c.ps.length := by
    rcases Nat.lt_or_ge h c.ps.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hp; cases hp
  have hbase : as.length = c.base h := by
    have e1 : (as ++ vs).length = ws.length := by rw [← hin.1, List.length_map]
    have e2 := hv.length
    unfold Cfg.base
    rw [List.length_append] at e1
    rw [List.getD_eq_getElem?_getD, hp, Option.getD_some]
    omega
  have hq := body_at (bs := bs) hh
  rw [← hbase] at hq
  rw [← hq] at sim
  rcases head_ok (rw := rw) (src_ok h3 σ) h5 hp hI hin with ⟨x, hx, hr⟩ | ⟨h', a, m', ⟨ws', I', h6, h7, h8, h9⟩, hr⟩
  · rcases hx with ⟨r, rfl⟩ | ⟨y, pc, _, hy, hn⟩
    · have run1 := raised_blk (rw := rw) h4 (F := fun _ _ _ => .error .fuel) (F' := fun _ _ _ => .error .fuel) (fun _ _ _ _ _ => rfl) hbase hv (hr _) (.inr (.inl ⟨r, rfl⟩))
      rcases sim fun _ _ _ => .error .fuel with ⟨ha, hm⟩ | ⟨y, pc, ht⟩
      · refine ⟨ha, ?_⟩
        rw [run1] at hm
        cases X with
        | error e => exact hm.elim
        | ok e => cases e with
          | ret r' => exact .inl ⟨r', rfl⟩
          | jump h' as' m' => exact absurd hm (fun h => by cases h)
      · rw [run1] at ht; cases ht
    · rw [h1] at hy; cases hy
  · have eqF (u : BitVec rw.bits) : ∀ h as vs m, Stowed m (c.cellsAt h) vs →
        (if ∃ vs, Stowed m (c.cellsAt h) vs ∧ h = h' ∧ as ++ vs = a ∧ m = m' then .ok u else .error .fuel : Out rw) =
          if h = h' ∧ as ++ vs = a ∧ m = m' then .ok u else .error .fuel := by
      intro h as vs m hs
      by_cases hc : h = h' ∧ as ++ vs = a ∧ m = m'
      · rw [ite_eq_left hc, ite_eq_left ⟨vs, hs, hc⟩]
      · rw [ite_eq_right hc, ite_eq_right]
        rintro ⟨vs2, hs2, hc2⟩
        rw [← Stowed.same hs hs2] at hc2
        exact hc hc2
    have run1 (u : BitVec rw.bits) := raised_blk (rw := rw) h4 (F := fun h as m => if ∃ vs, Stowed m (c.cellsAt h) vs ∧ h = h' ∧ as ++ vs = a ∧ m = m' then .ok u else .error .fuel)
      (F' := fun h as m => if h = h' ∧ as = a ∧ m = m' then .ok u else .error .fuel) (eqF u) hbase hv (x := .ok u) ((hr _).trans (ite_eq_left ⟨rfl, rfl, rfl⟩)) (.inr (.inl ⟨u, rfl⟩))
    have meant (u : BitVec rw.bits) : A ∧ Meant (fun h as m => if ∃ vs, Stowed m (c.cellsAt h) vs ∧ h = h' ∧ as ++ vs = a ∧ m = m' then .ok u else .error .fuel) X (.ok u) := by
      rcases sim fun h as m => if ∃ vs, Stowed m (c.cellsAt h) vs ∧ h = h' ∧ as ++ vs = a ∧ m = m' then .ok u else .error .fuel with ⟨ha, hm⟩ | ⟨y, pc, ht⟩
      · rw [run1 u] at hm; exact ⟨ha, hm⟩
      · rw [run1 u] at ht; cases ht
    refine ⟨(meant 0#rw.bits).1, ?_⟩
    cases X with
    | error e => exact (meant 0#rw.bits).2.elim
    | ok e => cases e with
      | ret r' =>
        have e1 : (0#rw.bits) = r' := ok_inj (meant 0#rw.bits).2
        have e2 : (1#rw.bits) = r' := ok_inj (meant 1#rw.bits).2
        exact (ones_apart rw (e1.trans e2.symm)).elim
      | jump h2 as2 m2 =>
        refine .inr ⟨h2, as2, m2, rfl, ?_⟩
        have e1 : (Except.ok 0#rw.bits : Out rw) = if ∃ vs, Stowed m2 (c.cellsAt h2) vs ∧ h2 = h' ∧ as2 ++ vs = a ∧ m2 = m' then .ok 0#rw.bits else .error .fuel := (meant 0#rw.bits).2
        split at e1
        · rename_i hc
          obtain ⟨vs2, hs2, rfl, rfl, rfl⟩ := hc
          refine ⟨vs2, ws', I', hs2, h6, h7, h8, ?_⟩
          obtain ⟨h9, h10⟩ := h9 h2_
          have h11 := enc_mono (rk_lt _ _) (by rw [rk, List.length_map]; exact h10) h9
          omega
        · cases e1

theorem runs_err : ∀ (l : List Beat) {q : Now} {e : Halt}, runs (bare l) q = .error e → e ≠ .fuel
  | [], _, _, h => by cases h
  | .note _ _ :: t, _, _, h => runs_err t h
  | .move a :: t, q, e, h => by
    have h : runs (a :: bare t) q = .error e := h
    unfold runs at h
    split at h
    · exact runs_err t h
    · rename_i e' he
      cases h
      rintro rfl
      cases a <;> simp only [Move.run] at he <;> (repeat' split at he) <;> cases he

theorem spot_calm {rw : Width} {bs : List SBlk} {c : Cfg} {qs' : List Q} (h1 : c.sk = []) (h3 : c.cs.isEmpty = true)
    (h4 : raised c (quests bs c) = some qs') {pre : Ask} (h5 : passes c qs' pre = true) {k h : Nat} {as : List Val} {m : Mem} (hs : Spot c (k + 1) h as m)
    (σ : Nat → BitVec 64) : ∃ F, ¬ Trap ((qBlk (sblkAt bs h) as.length).run (rw := rw) c.sk.contains (src σ) F as.length (envOf as) m) := by
  obtain ⟨vs, ws, I, hv, hp, hI, hin, hk⟩ := hs
  have hh : h < c.ps.length := by
    rcases Nat.lt_or_ge h c.ps.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hp; cases hp
  have hbase : as.length = c.base h := by
    have e1 : (as ++ vs).length = ws.length := by rw [← hin.1, List.length_map]
    have e2 := hv.length
    unfold Cfg.base
    rw [List.length_append] at e1
    rw [List.getD_eq_getElem?_getD, hp, Option.getD_some]
    omega
  have hq := body_at (bs := bs) hh
  rw [← hbase] at hq
  rw [← hq]
  rcases head_ok (rw := rw) (src_ok h3 σ) h5 hp hI hin with ⟨x, hx, hr⟩ | ⟨h', a, m', _, hr⟩
  · rcases hx with ⟨r, rfl⟩ | ⟨y, pc, _, hy, hn⟩
    · have run1 := raised_blk (rw := rw) h4 (F := fun _ _ _ => .error .fuel) (F' := fun _ _ _ => .error .fuel) (fun _ _ _ _ _ => rfl) hbase hv (hr _) (.inr (.inl ⟨r, rfl⟩))
      refine ⟨fun _ _ _ => .error .fuel, ?_⟩
      rw [run1]
      rintro ⟨y, pc, ht⟩
      cases ht
    · rw [h1] at hy; cases hy
  · have run1 := raised_blk (rw := rw) h4 (F := fun _ _ _ => .ok 0#rw.bits) (F' := fun _ _ _ => .ok 0#rw.bits) (fun _ _ _ _ _ => rfl) hbase hv (x := .ok 0#rw.bits) (hr _) (.inr (.inl ⟨_, rfl⟩))
    refine ⟨fun _ _ _ => .ok 0#rw.bits, ?_⟩
    rw [run1]
    rintro ⟨y, pc, ht⟩
    cases ht

theorem runs_on {rw : Width} {bs : List SBlk} {c : Cfg} {pre : Ask} (hc : certAll bs c pre = true) (k : Nat) :
    ∀ (h : Nat) (as : List Val) (m M : Mem) (ans : List Answer) (hp : HeapB), Spot c k h as m →
      (∀ pc, outer rw noCalls (bs.map SBlk.strip) k h as m M ans hp ≠ .error (.outside pc)) → outer rw noCalls (bs.map SBlk.strip) k h as m M ans hp ≠ .error .asked →
      (∃ y, outerS rw noCalls bs k h as m M ans hp = .ok y) ∨ ∃ pc, outerS rw noCalls bs k h as m M ans hp = .error (.gone pc) := by
  simp only [certAll, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  have h1 : c.sk = [] := List.isEmpty_iff.1 h1
  split at h4
  · rename_i qs' hq
    induction k with
    | zero =>
      rintro h as m M ans hp ⟨_, _, _, _, _, _, _, hk⟩
      exact absurd hk (Nat.not_lt_zero _)
    | succ k ih =>
      intro h as m M ans hp hs ho ha
      unfold outer at ho ha
      unfold outerS
      rw [strip_at] at ho ha
      cases hr : runs (sblkAt bs h).strip.moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
      | error e =>
        rw [hr] at ho ha
        obtain ⟨σ, h5⟩ := moves_stop (rw := rw) h1 (qFree (sblkAt bs h).body) e _ _ (blank_env as) hr
        obtain ⟨F, h6⟩ := spot_calm (rw := rw) h1 h3 hq h4 hs σ
        rcases h5 σ (fun _ _ => rfl) F with ⟨hi, h7⟩ | h7
        · cases e with
          | fuel => exact absurd rfl (runs_err _ hr)
          | asked => exact absurd rfl ha
          | outside pc => exact absurd rfl (ho pc)
          | inner => exact absurd rfl hi
          | gone pc =>
            rw [h7]
            exact .inr ⟨pc, rfl⟩
        · exact absurd h7 h6
      | ok q =>
        rw [hr] at ho ha
        dsimp only at ho ha
        obtain ⟨σ, sim⟩ := blk_sim (rw := rw) h1 (m := m) hr fun pc he => by
          rw [he] at ho
          exact ho pc rfl
        obtain ⟨h5, h7⟩ := spot_next h1 h2 h3 hq h4 hs sim
        rw [h5]
        dsimp only
        rcases h7 with ⟨r, h8⟩ | ⟨h', as', m', h8, h9⟩
        · rw [h8]
          exact .inl ⟨_, rfl⟩
        · have h10 : (sblkAt bs h).strip.body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = .ok (.jump h' as' m') := go_strip _ h8
          rw [h10] at ho ha
          rw [h8]
          exact ih h' as' m' q.M q.ans q.hp h9 ho ha
  · cases h4

def Fines (o : OFn) (bs : List Blk) (s : State) (as : List Val) (M : Mem) (k : Nat) (ans : List Answer) : Prop :=
  (∀ pc, outer o.u.sig.ret noCalls bs k 0 as noMem M ans ≠ .error (.outside pc)) ∧
  outer o.u.sig.ret noCalls bs k 0 as noMem M ans ≠ .error .asked ∧
  (outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .error .fuel → (runN k s).isSome = true) ∧
  (∀ r M', outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .ok (r, M') →
    ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t) ∧
  ∀ pc, outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .error (.gone pc) → Leaves o.u s.pc s pc

def certOf (o : OFn) (bs : List SBlk) (a : Asm) (c : Cfg) (pre : Ask) : Bool :=
  marksOk o bs && (certAll (bs.map (fenced a)) c pre && decide (c.cellsAt 0 = []))

theorem settles_or {o : OFn} {bs : List SBlk} {bs' : List Blk} {a : Asm} {c : Cfg} {pre : Ask} {s : State} {as : List Val} {M : Mem} {P : List Answer → Prop}
    (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hf : ∀ k, ∃ ans, P ans ∧ Fines o bs' s as M k ans) : ∃ ans, P ans ∧ SafeOr o bs s as M ans ∧ KeptOr o bs a as M ans := by
  subst hb
  rw [certOf, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hm, hc, h0⟩ := hc
  have hp := hc
  simp only [certAll, Bool.and_eq_true] at hp
  obtain ⟨_, hp⟩ := hp
  split at hp
  · obtain ⟨ws, I, h1, h2, h3⟩ := first_ok hp (as := as) hw.symm hi
    obtain ⟨ans, ha, h4, h5, _, h7, h6⟩ := hf (enc (rk (envOf as) I.rank) + 1)
    have hs : Spot c (enc (rk (envOf as) I.rank) + 1) 0 as noMem :=
      ⟨[], ws, I, by rw [h0]; trivial, h1, h2, by rw [List.append_nil]; exact h3, by rw [List.append_nil]; exact Nat.lt_succ_self _⟩
    rw [← fenced_strip a] at h4 h5
    rcases runs_on hc _ _ _ _ _ _ _ hs h4 h5 with ⟨⟨r, M'⟩, h8⟩ | ⟨pc, h8⟩
    · have h9 := fenced_run a _ h8
      obtain ⟨j, t, h10, h11, h12⟩ := h7 r M' (outerS_strip _ h9)
      exact ⟨ans, ha, ⟨hm, _, .inl ⟨r, M', h9, j, t, h10, h11, h12⟩⟩, _, .inl ⟨_, h8⟩⟩
    · exact ⟨ans, ha, ⟨hm, _, .inr ⟨pc, fenced_gone a _ h8, h6 pc (outerS_strip_gone _ (fenced_gone a _ h8))⟩⟩, _, .inr ⟨pc, h8⟩⟩
  · cases hp

theorem fenced_backs (a : Asm) {bs : List SBlk} (h : backs bs = true) : backs (bs.map (fenced a)) = true := by
  unfold backs at h ⊢
  rw [List.all_map]
  exact h

theorem settles {o : OFn} {bs : List SBlk} {bs' : List Blk} {a : Asm} {c : Cfg} {pre : Ask} {s : State} {as : List Val} {M : Mem} {P : List Answer → Prop}
    (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hg : backs bs = true) (hf : ∀ k, ∃ ans, P ans ∧ Fines o bs' s as M k ans) : ∃ ans, P ans ∧ Safe o bs s as M ans ∧ Kept o bs a as M ans := by
  obtain ⟨ans, h1, h2, k, ⟨x, h3⟩ | ⟨pc, h3⟩⟩ := settles_or hc hb hw hi hf
  · exact ⟨ans, h1, h2.back hg, k, x, h3⟩
  · exact absurd h3 (outerS_back (fenced_backs a hg) k)

section

variable {o : OFn} {bs : List SBlk} {bs' : List Blk} {a : Asm} {c : Cfg} {pre : Ask} {s : State} {as : List Val} {gs : List (BitVec 64)} {M : Mem} {P : List Answer → Prop}

theorem whole_ask_or (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hf : ∀ k, ∃ ans, P ans ∧ Fine o bs' s as M k ans) : ∃ ans, P ans ∧ SafeOr o bs s as M ans ∧ KeptOr o bs a as M ans :=
  settles_or hc hb hw hi hf

theorem whole_plain_or (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hf : ∀ k, Fine o bs' s as M k []) : SafeOr o bs s as M [] ∧ KeptOr o bs a as M [] := by
  obtain ⟨_, rfl, h⟩ := settles_or (P := fun ans => ans = []) hc hb hw hi fun k => ⟨[], rfl, hf k⟩
  exact h

theorem whole_ask_or_g (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some ((as ++ gs.map Val.x).map Val.wd))
    (hi : meets (as ++ gs.map Val.x) pre = true) (hf : ∀ k, ∃ ans, P ans ∧ FineG o bs' s as gs M k ans) :
    ∃ ans, P ans ∧ SafeOr o bs s (as ++ gs.map Val.x) M ans ∧ KeptOr o bs a (as ++ gs.map Val.x) M ans :=
  settles_or hc hb hw hi hf

theorem whole_plain_or_g (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some ((as ++ gs.map Val.x).map Val.wd))
    (hi : meets (as ++ gs.map Val.x) pre = true) (hf : ∀ k, FineG o bs' s as gs M k []) : SafeOr o bs s (as ++ gs.map Val.x) M [] ∧ KeptOr o bs a (as ++ gs.map Val.x) M [] := by
  obtain ⟨_, rfl, h⟩ := settles_or (P := fun ans => ans = []) hc hb hw hi fun k => ⟨[], rfl, hf k⟩
  exact h

theorem whole_ask (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hf : ∀ k, ∃ ans, P ans ∧ Fine o bs' s as M k ans) (hg : backs bs = true := by kernel_rfl) : ∃ ans, P ans ∧ Safe o bs s as M ans ∧ Kept o bs a as M ans :=
  settles hc hb hw hi hg hf

theorem whole_plain (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hf : ∀ k, Fine o bs' s as M k []) (hg : backs bs = true := by kernel_rfl) : Safe o bs s as M [] ∧ Kept o bs a as M [] := by
  obtain ⟨_, rfl, h⟩ := settles (P := fun ans => ans = []) hc hb hw hi hg fun k => ⟨[], rfl, hf k⟩
  exact h

theorem whole_ask_g (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some ((as ++ gs.map Val.x).map Val.wd))
    (hi : meets (as ++ gs.map Val.x) pre = true) (hf : ∀ k, ∃ ans, P ans ∧ FineG o bs' s as gs M k ans) (hg : backs bs = true := by kernel_rfl) :
    ∃ ans, P ans ∧ Safe o bs s (as ++ gs.map Val.x) M ans ∧ Kept o bs a (as ++ gs.map Val.x) M ans :=
  settles hc hb hw hi hg hf

theorem whole_plain_g (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some ((as ++ gs.map Val.x).map Val.wd))
    (hi : meets (as ++ gs.map Val.x) pre = true) (hf : ∀ k, FineG o bs' s as gs M k []) (hg : backs bs = true := by kernel_rfl) : Safe o bs s (as ++ gs.map Val.x) M [] ∧ Kept o bs a (as ++ gs.map Val.x) M [] := by
  obtain ⟨_, rfl, h⟩ := settles (P := fun ans => ans = []) hc hb hw hi hg fun k => ⟨[], rfl, hf k⟩
  exact h

end

theorem in_x {a : BitVec 64} {vs : List Val} {lo hi : Nat} {rs : List (Nat × Nat)} (h : lo ≤ a.toNat ∧ a.toNat ≤ hi) (t : inside vs rs = true) :
    inside (.x a :: vs) ((lo, hi) :: rs) = true := by
  show (decide (lo ≤ a.toNat) && decide (a.toNat ≤ hi) && inside vs rs) = true
  rw [decide_eq_true h.1, decide_eq_true h.2, t]
  rfl

theorem in_w {a : BitVec 32} {vs : List Val} {lo hi : Nat} {rs : List (Nat × Nat)} (h : lo ≤ a.toNat ∧ a.toNat ≤ hi) (t : inside vs rs = true) :
    inside (.w a :: vs) ((lo, hi) :: rs) = true := by
  have e : (Val.w a).at64.toNat = a.toNat := by
    show (a.setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))
  show (decide (lo ≤ (Val.w a).at64.toNat) && decide ((Val.w a).at64.toNat ≤ hi) && inside vs rs) = true
  rw [e, decide_eq_true h.1, decide_eq_true h.2, t]
  rfl

theorem meets_of {as : List Val} {rs : List (Nat × Nat)} (h : inside as rs = true) : meets as ⟨rs, []⟩ = true := by
  show (inside as rs && true) = true
  rw [h]
  rfl

end A64Safe.All

#print axioms A64Safe.All.settles
#print axioms A64Safe.All.whole_plain
#print axioms A64Safe.All.whole_ask
#print axioms A64Safe.All.whole_plain_g
#print axioms A64Safe.All.whole_ask_or_g
#print axioms A64Safe.All.whole_ask_g
