import A64Safe.Lent
import A64Run.KnowCall

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Fill

open A64 A64Run A64Safe.All A64Safe.Lent

abbrev Area := BitVec 64 × Nat

def Area.has (b : Area) (x : BitVec 64) : Prop := (x - b.1).toNat < b.2

def Reads (b : Area) (W : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop := ∀ x, (x - a).toNat < n → Area.has b x → W x

def SpanReads (b : Area) (W : BitVec 64 → Prop) (M z : Mem) (vs : List Got) (p : Span) : Prop :=
  p.wr = false → p.asks M z vs = true → ∀ a, argAt vs p.at_ = .val (.x a) → Reads b W (a + p.from_ M z vs) (p.len M z vs)

def SpanFills (M z : Mem) (vs : List Got) (p : Span) (x : BitVec 64) : Prop :=
  p.wr = true ∧ p.fill = none ∧ p.asks M z vs = true ∧ ∃ a, argAt vs p.at_ = .val (.x a) ∧ (x - (a + p.from_ M z vs)).toNat < p.len M z vs

def ReadsM (b : Area) (W : BitVec 64 → Prop) (q : Now) : Move → Prop
  | .load _ l a => Reads b W (a.ev q.ρ .x) l.mw.bytes
  | .deal _ _ D _ as => D.cells = [] ∧ D.strs = [] ∧ ∀ p ∈ D.spans, SpanReads b W q.M q.z (as.map (Given.ev q.ρ)) p
  | .ask _ _ => False
  | _ => True

def FillsM (W : BitVec 64 → Prop) (q : Now) : Move → BitVec 64 → Prop
  | .store _ mw a _ _ => fun x => W x ∨ (x - evx a q.ρ).toNat < mw.bytes
  | .deal _ _ D _ as => fun x => W x ∨ ∃ p ∈ D.spans, SpanFills q.M q.z (as.map (Given.ev q.ρ)) p x
  | _ => W

def Moves (b : Area) (K : Now → (BitVec 64 → Prop) → Prop) : List Move → Now → (BitVec 64 → Prop) → Prop
  | [], q, W => K q W
  | a :: t, q, W => match a.run q with
    | .ok q' => ReadsM b W q a ∧ Moves b K t q' (FillsM W q a)
    | .error _ => True

def Body {rw : Width} (b : Area) (W : BitVec 64 → Prop) (M : Mem) (K : Exit rw → Prop) : Prog → Nat → Env → Mem → Prop
  | .ret e, _, ρ, _ => K (.ret (e.ev ρ rw))
  | .bind w r k, n, ρ, m => Body b W M K k (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) m
  | .ite c t f, n, ρ, m => if c.ev ρ then Body b W M K t n ρ m else Body b W M K f n ρ m
  | .jump h as, _, ρ, m => K (.jump h (argVals ρ as) m)
  | .callT w g as k, n, ρ, m => Body b W M K k (n + 1) (ρ.set n (Val.mk w ((noCalls.on M).t w g (argVals ρ as)))) m
  | .callP w g as k, n, ρ, m => match (noCalls.on M).p w g (argVals ρ as) with
    | some v => (∀ a t, argVals ρ as = .x a :: t → Reads b W a (pullOf w (g - outBase)).mw.bytes) ∧ Body b W M K k (n + 1) (ρ.set n (Val.mk w v)) m
    | none => True
  | .load w o k, n, ρ, m => match ldW m (o.ev ρ .x) w with
    | some v => Body b W M K k (n + 1) (ρ.set n (Val.mk w v)) m
    | none => True
  | .store w z o v k, n, ρ, m => match stW z m (o.ev ρ .x) w (v.ev ρ w) with
    | some m' => Body b W M K k n ρ m'
    | none => True
  | .loadN h o k, n, ρ, m => match ldN m (o.ev ρ .x) h with
    | some v => Body b W M K k (n + 1) (ρ.set n (Val.mk .w v)) m
    | none => True
  | .storeN h z o v k, n, ρ, m => match stN z m (o.ev ρ .x) h (v.ev ρ .w) with
    | some m' => Body b W M K k n ρ m'
    | none => True

def Runs (rw : Width) (bs : List Blk) (b : Area) : Nat → Nat → List Val → Mem → Mem → List Answer → HeapB → (BitVec 64 → Prop) → Prop
  | 0, _, _, _, _, _, _, _ => True
  | k + 1, h, as, m, M, ans, hp, W =>
    Moves b (fun q W' => Body (rw := rw) b W' q.M (fun e => match e with
      | .ret _ => ∀ x, Area.has b x → W' x
      | .jump h' as' m' => Runs rw bs b k h' as' m' q.M q.ans q.hp W') (blockAt bs h).body q.n q.ρ q.z)
      (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ W

def Fills (rw : Width) (ws : List Width) (bs : List Blk) (at_ : Nat) (size : Size) (ap : List (Nat × Size) := []) : Prop :=
  ∀ as : List Val, as.map Val.wd = ws → size.ev noMem noMem (as.map .val) 0 < 2 ^ 64 → ∀ a, as[at_]? = some (.x a) →
    (∀ q ∈ ap, ∀ b, as[q.1]? = some (.x b) → ∀ x, (x - b).toNat < q.2.ev noMem noMem (as.map .val) 0 → ¬ Area.has (a, size.ev noMem noMem (as.map .val) 0) x) →
    ∀ k M ans, Runs rw bs (a, size.ev noMem noMem (as.map .val) 0) k 0 as noMem M ans [] fun _ => False

structure Plan where
  ws : List Width
  at_ : Nat
  len : E
  to : List Nat
  ap : List (E × E) := []
  hint : List (Nat × Nat) := []
  near : List (Nat × E) := []
  deriving DecidableEq, Repr

def roomy : Nat := 2 ^ 63

def offQ (p : Plan) (a : E) : E := .bin .sub (up p.ws.length a) (.var .x p.at_)

def aside (p : Plan) (pc nb : Nat) (a : E) (k : Q) : Q :=
  match (p.hint.lookup pc).bind (p.ap[·]?) with
  | some (v, l) => .ite (.cmp .ule .x (.lit nb) l) (.ite (.cmp .ule .x (.bin .sub (up p.ws.length a) v) (.bin .sub l (.lit nb))) k (bad pc)) (bad pc)
  | none => .ite (.cmp .ule .x p.len (offQ p a)) (.ite (.cmp .ule .x (offQ p a) (.lit (2 ^ 64 - nb))) k (bad pc)) (bad pc)

def putsQ (pc : Nat) (e : E) : List MemWidth → Nat → Q → Q
  | [], _, k => k
  | c :: t, j, k => wrQ pc roomy c (offE e j) (.lit 0) (putsQ pc e t (j + c.bytes) k)

def spanQ (p : Plan) (pc : Nat) (as : List Given) (s : Span) (k : Q) : Q :=
  match as[s.at_]? with
  | some (.val .x a) => match s.off, litSize as s.size with
    | .lit o, some L =>
      if s.wr then
        if s.fill = none ∧ s.when_ = .tt ∧ s.null = false ∧ p.to.contains pc = true ∧ L ≤ 1024 ∧ total (cutL L) = L then putsQ pc (offE (offQ p a) o) (cutL L) 0 k else k
      else if s.stop then bad pc else if 0 < L ∧ L < 2 ^ 64 then aside p pc L (offE a o) k else if L = 0 then k else bad pc
    | _, _ => if s.wr then k else bad pc
  | _ => k

def spansQ (p : Plan) (pc : Nat) (as : List Given) : List Span → Q → Q
  | [], k => k
  | s :: t, k => spanQ p pc as s (spansQ p pc as t k)

def swapQ (p : Plan) (pc : Nat) (e : E) (k : E → Q) : Q := match p.near.lookup pc with
  | some e' => .ite (.cmp .eq .x e e') (k e') (bad pc)
  | none => k e

def movesQ (p : Plan) (K : Nat → Q) : List Move → Nat → Q
  | [], n => K n
  | .bind w r :: t, n => .bind w (upR p.ws.length r) (movesQ p K t (n + 1))
  | .load pc l a :: t, n => aside p pc l.mw.bytes a (hav pc l.wd (n + p.ws.length) (fit l l.wd (n + p.ws.length) (movesQ p K t (n + 1))))
  | .store pc mw a _ _ :: t, n => if p.to.contains pc then swapQ p pc (offQ p a) (fun e => wrQ pc roomy mw e (.lit 0) (movesQ p K t n)) else movesQ p K t n
  | .fop w _ _ :: t, n => hav 0 w (n + p.ws.length) (movesQ p K t (n + 1))
  | .live _ _ :: t, n => movesQ p K t n
  | .deal pc _ D _ as :: t, n =>
    if D.cells.isEmpty && D.strs.isEmpty then spansQ p pc as D.spans (hav pc .x (n + p.ws.length) (hav pc .x (n + 1 + p.ws.length) (movesQ p K t (n + 2)))) else bad pc
  | .ask pc _ :: _, _ => bad pc
  | .free :: t, n => hav 0 .x (n + p.ws.length) (movesQ p K t (n + 1))

def short : Nat := 2 ^ 19

def wordsQ (o : E) : Nat → Nat → Q
  | 0, _ => .ret (.lit 0)
  | k + 1, j => .load 0 .w roomy (offE o (4 * j)) (wordsQ o k (j + 1))

def bytesQ (len : E) (n : Nat) : Q := .ite (.cmp .ult .x (.var .x n) len) (.loadN 0 false short (.var .x n) (.ret (.lit 0))) (.ret (.lit 0))

def lastQ (n : Nat) : E → Q
  | .bin .mul a (.lit s) =>
    if s % 4 = 0 ∧ 0 < s then .ite (.cmp .ult .x (.var .x n) a) (wordsQ (.bin .mul (.var .x n) (.lit s)) (s / 4) 0) (.ret (.lit 0)) else bytesQ (.bin .mul a (.lit s)) n
  | len => bytesQ len n

def fours : E → Bool
  | .bin .mul _ (.lit s) => s % 4 == 0
  | _ => false

def headQ (len L : E) (n : Nat) : Q :=
  .ite (.cmp .ule .x len L)
    (hav 0 .x n (.ite (.cmp .ule .x (.var .x n) (.bin .sub L (.lit 4))) (.load 0 .w roomy (.var .x n) (.ret (.lit 0))) (.ret (.lit 0)))) (bad 0)

def ringy : E → Bool
  | .lit _ | .var _ _ => true
  | .bin .add a b | .bin .sub a b | .bin .mul a b => ringy a && ringy b
  | _ => false

def counter : E → Bool
  | .var .w _ => true
  | _ => false

inductive Tail where
  | room (L : E)
  | times (w : Width) (B C : E)
  deriving DecidableEq, Repr

def timesOk (w : Width) (s : Nat) (a B C : E) (n : Nat) : Bool :=
  decide (s % 4 = 0) && decide (0 < s) && ebelow n C && (decide (w = .x) || ringy B && ringy C && counter a)

def timesQ (w : Width) (s : Nat) (a B C : E) (n : Nat) : Q :=
  .ite (.cmp .eq .x a B) (.ite (.cmp .ule w B C)
    (hav 0 .x n (.ite (.cmp .ult .x (.var .x n) C) (wordsQ (.bin .mul (.var .x n) (.lit s)) (s / 4) 0) (.ret (.lit 0)))) (bad 0)) (bad 0)

def tailQ (len : E) (n : Nat) : Tail → Q
  | .room L => if fours len = true ∧ ebelow n L = true then headQ len L n else bad 0
  | .times w B C => match len with
    | .bin .mul a (.lit s) => if timesOk w s a B C n = true then timesQ w s a B C n else bad 0
    | _ => bad 0

def endQ (p : Plan) (to : Option Tail) (n : Nat) : Q := match to with
  | none => hav 0 .x n (lastQ n p.len)
  | some t => tailQ p.len n t

structure Aid where
  to : Option Tail := none
  via : List (E × E) := []
  deriving DecidableEq, Repr

def bridgeQ : List (E × E) → Q → Q
  | [], k => k
  | (a, b) :: t, k =>
    if ringy a = true ∧ ringy b = true then
      .ite (.cmp .ult .w a b) (.ite (.cmp .ult .x a (.lit (2 ^ 32))) (.ite (.cmp .ult .x a b) (bridgeQ t k) (.ret (.lit 0))) (bridgeQ t k)) (bridgeQ t k)
    else bridgeQ t k

def bodyQ (p : Plan) (to : Aid) : Prog → Nat → Q
  | .ret _, n => endQ p to.to (n + p.ws.length)
  | .bind w r k, n => .bind w (upR p.ws.length r) (bodyQ p to k (n + 1))
  | .ite c t f, n => .ite (upC p.ws.length c) (bridgeQ to.via (bodyQ p to t n)) (bridgeQ to.via (bodyQ p to f n))
  | .jump h as, _ => .jump h (ghosts p.ws ++ as.map fun q => (q.1, up p.ws.length q.2))
  | .callT w _ _ k, n => hav 0 w (n + p.ws.length) (bodyQ p to k (n + 1))
  | .callP w g ((.x, a) :: as) k, n =>
    aside p (askedPc ((.x, a) :: as)) (pullOf w (g - outBase)).mw.bytes a (hav 0 w (n + p.ws.length) (bodyQ p to k (n + 1)))
  | .callP _ _ _ _, _ => bad 0
  | .load w _ k, n => hav 0 w (n + p.ws.length) (bodyQ p to k (n + 1))
  | .store _ _ _ _ k, n => bodyQ p to k n
  | .loadN _ _ k, n => hav 0 .w (n + p.ws.length) (bodyQ p to k (n + 1))
  | .storeN _ _ _ _ k, n => bodyQ p to k n

def quest (p : Plan) (to : Aid) (b : Blk) (n : Nat) : Q := movesQ p (bodyQ p to b.body) b.moves n

def quests (p : Plan) (bs : List Blk) (c : Cfg) (tos : List Aid := []) : List Q :=
  (List.range c.ps.length).map fun h => quest p (tos.getD h {}) (blockAt bs h) ((c.ps.getD h []).length - p.ws.length)

def lenE (ws : List Width) : Size → Option E
  | .lit n => if n < 2 ^ 64 then some (.lit n) else none
  | .arg i => (ws[i]?).map fun w => .var w i
  | .mul (.lit s) (.arg i) => if s < 2 ^ 64 then (ws[i]?).map fun w => .bin .mul (.var w i) (.lit s) else none
  | _ => none

def countOf : Size → Option (Nat × Nat)
  | .mul (.lit s) (.arg i) => some (s, i)
  | _ => none

def wide (w : Width) : Rng := (0, 2 ^ w.bits - 1)

def roomOf (ws : List Width) (size : Size) : List Rng :=
  match countOf size with
  | some (s, i) => ws.zipIdx.map fun (w, j) => if j = i ∧ 0 < s then (0, min (2 ^ w.bits - 1) ((2 ^ 64 - 1) / s)) else wide w
  | none => ws.map wide

def pairs (ws : List Width) (rs : List Rng) : Ask :=
  ⟨rs ++ rs, Lent.twin ws ++ ws.zipIdx.map fun (_, i) => ⟨.x, ⟨0, [(i, minus1), (ws.length + i, 1)]⟩, 0, 0⟩⟩

def apE (ws : List Width) : List (Nat × Size) → Option (List (E × E))
  | [] => some []
  | (i, s) :: t => if ws[i]? = some .x then match lenE ws s, apE ws t with
      | some l, some r => some ((.var .x i, l) :: r)
      | _, _ => none
    else none

def ok (ws : List Width) (bs : List Blk) (at_ : Nat) (size : Size) (to : List Nat) (c : Cfg) (ap : List (Nat × Size) := []) (hint : List (Nat × Nat) := []) (tos : List Aid := []) (near : List (Nat × E) := []) : Bool :=
  match lenE ws size, apE ws ap with
  | some len, some aps =>
    let p : Plan := ⟨ws, at_, len, to, aps, hint, near⟩
    c.sk.isEmpty && c.cs.isEmpty && decide (ws[at_]? = some .x) && decide (c.ps[0]? = some (ws ++ ws)) && passes c (quests p bs c tos) (pairs ws (roomOf ws size))
  | _, _ => false

section

variable {rw : Width} {sk : List Nat} {I : Nat → List Val → Mem → Prop} {τ : Nat → BitVec 64}

def Sets (rw : Width) (sk : List Nat) (I : Nat → List Val → Mem → Prop) (q : Q) (σ : Nat → BitVec 64) (n : Nat) (ρ : Env) (m : Mem) : Prop :=
  (∃ r, ∀ F, q.run (rw := rw) sk.contains (src σ) F n ρ m = .ok r) ∨ ∃ h a m', I h a m' ∧ ∀ F, q.run (rw := rw) sk.contains (src σ) F n ρ m = F h a m'

def Ends (rw : Width) (sk : List Nat) (I : Nat → List Val → Mem → Prop) (τ : Nat → BitVec 64) (q : Q) (n : Nat) (ρ : Env) (m : Mem) : Prop :=
  ∀ σ, (∀ i, i < n → σ i = τ i) → Sets rw sk I q σ n ρ m

theorem Sets.calm {q : Q} {σ : Nat → BitVec 64} {n : Nat} {ρ : Env} {m : Mem} (h : Sets rw sk I q σ n ρ m)
    (ht : ∀ F, Trap (q.run (rw := rw) sk.contains (src σ) F n ρ m)) : False := by
  obtain ⟨y, pc, ht⟩ := ht fun _ _ _ => .error .fuel
  rcases h with ⟨r, h⟩ | ⟨h', a, m', _, h⟩
  · rw [h] at ht; cases ht
  · rw [h] at ht; cases ht

theorem Sets.same {q q' : Q} {σ : Nat → BitVec 64} {n n' : Nat} {ρ ρ' : Env} {m m' : Mem} (h : Sets rw sk I q σ n ρ m)
    (e : ∀ F, q.run (rw := rw) sk.contains (src σ) F n ρ m = q'.run sk.contains (src σ) F n' ρ' m') : Sets rw sk I q' σ n' ρ' m' := by
  rcases h with ⟨r, h⟩ | ⟨h', a, m', hi, h⟩
  · exact .inl ⟨r, fun F => (e F).symm.trans (h F)⟩
  · exact .inr ⟨h', a, m', hi, fun F => (e F).symm.trans (h F)⟩

variable {n : Nat} {ρ : Env} {m : Mem} {k : Q}

theorem Ends.bad {pc : Nat} (h : Ends rw sk I τ (bad pc) n ρ m) : False := (h τ fun _ _ => rfl).calm fun _ => bad_run _ _ _ _

theorem Ends.bind {w : Width} {r : Rhs} (h : Ends rw sk I τ (.bind w r k) n ρ m) : Ends rw sk I τ k (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) m :=
  fun σ hs => (h σ fun i hi => hs i (Nat.lt_succ_of_lt hi)).same fun _ => rfl

theorem Ends.ite {c : Cnd} {t f : Q} (h : Ends rw sk I τ (.ite c t f) n ρ m) :
    (c.ev ρ = true → Ends rw sk I τ t n ρ m) ∧ (c.ev ρ = false → Ends rw sk I τ f n ρ m) :=
  ⟨fun hc σ hs => (h σ hs).same fun _ => by simp only [Q.run, hc, ite_true],
    fun hc σ hs => (h σ hs).same fun _ => by simp only [Q.run, hc, Bool.false_eq_true, ite_false]⟩

theorem Ends.hav {pc : Nat} {w : Width} (h : Ends rw sk I τ (hav pc w n k) n ρ m) (v : BitVec w.bits) :
    Ends rw sk I (put τ n (zx w v)) k (n + 1) (ρ.set n (Val.mk w v)) m := by
  intro σ hs
  have h1 : σ n = zx w v := (hs n (Nat.lt_succ_self n)).trans (ite_eq_left rfl)
  have h2 := h σ fun i hi => (hs i (Nat.lt_succ_of_lt hi)).trans (ite_eq_right (Nat.ne_of_lt hi))
  unfold All.hav at h2
  split at h2
  · rename_i hn
    refine h2.same fun F => ?_
    have h3 : (src σ).t w n (argVals ρ []) = v := by
      show (if fbase ≤ n then _ else _) = _
      rw [ite_eq_right (by omega), h1, of64_zx]
    simp only [Q.run, h3]
  · exact (h2.calm fun _ => bad_run _ _ _ _).elim

theorem Ends.fit {l : Pull} {w : Width} {v : BitVec w.bits} (h : Ends rw sk I τ (fit l w n k) (n + 1) (ρ.set n (Val.mk w v)) m) (hv : l.sg = false → v.toNat < topOf l) :
    Ends rw sk I τ k (n + 1) (ρ.set n (Val.mk w v)) m := fun σ hs => (h σ hs).same fun _ => fit_run hv

theorem Ends.wr {pc z : Nat} {mw : MemWidth} {o v : E} (h : Ends rw sk I τ (wrQ pc z mw o v k) n ρ m) :
    Ends rw sk I τ k n ρ (wr m (o.ev ρ .x) mw.bytes (zx mw.toWidth (v.ev ρ mw.toWidth))) := by
  intro σ hs
  rcases wrQ_run (rw := rw) (sk := sk) (C := src σ) pc z mw o v k n ρ m with h1 | ⟨_, h1⟩
  · exact ((h σ hs).calm h1).elim
  · exact (h σ hs).same h1

theorem Ends.ld {pc z : Nat} {hf : Bool} {o : E} (h : Ends rw sk I τ (.loadN pc hf z o k) n ρ m) : ∃ v, ldN m (o.ev ρ .x) hf = some v := by
  cases hv : ldN m (o.ev ρ .x) hf with
  | some v => exact ⟨v, rfl⟩
  | none => exact ((h τ fun _ _ => rfl).calm fun F => ⟨missedN z hf (o.ev ρ .x), pc, by simp only [Q.run, hv]⟩).elim

theorem Ends.load {pc z : Nat} {w : Width} {o : E} (h : Ends rw sk I τ (.load pc w z o k) n ρ m) :
    ∃ v, ldW m (o.ev ρ .x) w = some v ∧ Ends rw sk I τ k (n + 1) (ρ.set n (Val.mk w v)) m := by
  cases hv : ldW m (o.ev ρ .x) w with
  | some v => exact ⟨v, rfl, fun σ hs => (h σ fun i hi => hs i (Nat.lt_succ_of_lt hi)).same fun _ => by simp only [Q.run, hv]⟩
  | none => exact ((h τ fun _ _ => rfl).calm fun F => ⟨missed z w (o.ev ρ .x), pc, by simp only [Q.run, hv]⟩).elim

theorem wider {n : Nat} (e : E) (h : ebelow n e = true) : ebelow (n + 1) e = true := by
  induction e with
  | lit => rfl
  | var k i => exact decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true h))
  | bin o a b iha ihb => exact Bool.and_eq_true_iff.2 ⟨iha (Bool.and_eq_true_iff.1 h).1, ihb (Bool.and_eq_true_iff.1 h).2⟩
  | mulh sg a b iha ihb => exact Bool.and_eq_true_iff.2 ⟨iha (Bool.and_eq_true_iff.1 h).1, ihb (Bool.and_eq_true_iff.1 h).2⟩
  | shi o a k ih => exact ih h
  | not a ih => exact ih h
  | low a ih => exact ih h
  | sx a ih => exact ih h
  | bit op a ih => exact ih h

theorem words_ok {o : E} : ∀ {k j n : Nat} {ρ : Env}, ebelow n o = true → Ends rw sk I τ (wordsQ o k j) n ρ m →
    ∀ i, j ≤ i → i < j + k → ∀ t, t < 4 → (m (evx o ρ + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 t)).isSome = true
  | 0, _, _, _, _, _ => fun i h1 h2 => absurd h2 (by omega)
  | k + 1, j, n, ρ, ho, h => by
    obtain ⟨v, h1, h2⟩ := Ends.load (h : Ends rw sk I τ (.load 0 .w roomy (offE o (4 * j)) (wordsQ o k (j + 1))) n ρ m)
    intro i h3 h4 t ht
    by_cases hi : i = j
    · subst hi
      have h5 := ldM_got (mw := .w) (v := v) h1 t ht
      have e : (offE o (4 * i)).ev ρ .x = evx o ρ + BitVec.ofNat 64 (4 * i) := offE_ev o (4 * i) ρ
      rwa [e] at h5
    · have h5 := words_ok (wider _ ho) h2 i (by omega) (by omega) t ht
      rwa [show evx o (ρ.set n (Val.mk .w v)) = evx o ρ from ev_agree (Agree.set (fun _ _ => rfl)).1 o ho .x] at h5

open Classical in
theorem Ends.jump {h : Nat} {as : List (Width × E)} (he : Ends rw sk I τ (.jump h as) n ρ m) : I h (argVals ρ as) m := by
  have h1 (F : Nat → List Val → Mem → Out rw) : (Q.jump h as).run (rw := rw) sk.contains (src τ) F n ρ m = F h (argVals ρ as) m := rfl
  rcases he τ fun _ _ => rfl with ⟨r, h2⟩ | ⟨h', a, m', hi, h2⟩
  · have h3 := h2 fun _ _ _ => .error .fuel
    rw [h1] at h3
    cases h3
  · have h3 := h2 fun x y z => if x = h' ∧ y = a ∧ z = m' then .ok 0#rw.bits else .error .fuel
    rw [h1] at h3
    rw [ite_eq_left (show h' = h' ∧ a = a ∧ m' = m' from ⟨rfl, rfl, rfl⟩)] at h3
    split at h3
    · rename_i hc
      rw [hc.1, hc.2.1, hc.2.2]
      exact hi
    · cases h3

end

section

variable {rw : Width} {sk : List Nat} {I : Nat → List Val → Mem → Prop} {p : Plan} {args : List Val} {b : Area}

structure Set_ (p : Plan) (args : List Val) (b : Area) : Prop where
  ws : p.ws = args.map Val.wd
  at_ : p.at_ < args.length
  base : (envOf args p.at_).at64 = b.1
  below : ebelow args.length p.len = true
  len : evx p.len (envOf args) = BitVec.ofNat 64 b.2
  size : b.2 < 2 ^ 64
  ap : ∀ q ∈ p.ap, ebelow args.length q.1 = true ∧ ebelow args.length q.2 = true ∧ ∀ x, (x - evx q.1 (envOf args)).toNat < (evx q.2 (envOf args)).toNat → ¬ Area.has b x

theorem Set_.g (hp : Set_ p args b) : p.ws.length = args.length := by rw [hp.ws, List.length_map]

variable {ρ ρ' : Env}

theorem off_ev (hp : Set_ p args b) (hl : Lift args ρ ρ') (a : E) : (offQ p a).ev ρ' .x = evx a ρ - b.1 := by
  have h1 : (E.var .x p.at_).ev ρ' .x = b.1 := by
    show of64 .x (ρ' p.at_).at64 = b.1
    rw [hl.1 _ hp.at_, hp.base]
    rfl
  show ((up p.ws.length a).ev ρ' .x) - ((E.var .x p.at_).ev ρ' .x) = _
  rw [hp.g, hl.up, h1]
  rfl

theorem len_ev (hp : Set_ p args b) (hl : Lift args ρ ρ') : p.len.ev ρ' .x = BitVec.ofNat 64 b.2 :=
  (ev_agree (fun i hi => hl.1 i hi) p.len hp.below .x).trans hp.len

def Rep (b : Area) (W : BitVec 64 → Prop) (m : Mem) : Prop := ∀ o, (m o).isSome = true → W (b.1 + o)

variable {τ : Nat → BitVec 64} {n : Nat} {m : Mem} {k : Q} {W : BitVec 64 → Prop}

theorem aside_ok (hp : Set_ p args b) (hl : Lift args ρ ρ') {pc nb : Nat} {a : E} (h0 : 0 < nb) (h1 : nb < 2 ^ 64) (h : Ends rw sk I τ (aside p pc nb a k) n ρ' m) :
    Reads b W (evx a ρ) nb ∧ Ends rw sk I τ k n ρ' m := by
  unfold aside at h
  split at h
  · rename_i v l hc
    obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.1 hc
    obtain ⟨e1, e2, e3⟩ := hp.ap _ (List.mem_of_getElem? hj)
    have f1 : evx v ρ' = evx v (envOf args) := ev_agree (fun i hi => hl.1 i hi) v e1 .x
    have f2 : evx l ρ' = evx l (envOf args) := ev_agree (fun i hi => hl.1 i hi) l e2 .x
    have h2 := h.ite
    cases hc : (Cnd.cmp .ule .x (.lit nb) l).ev ρ' with
    | false => exact (h2.2 hc).bad.elim
    | true =>
      have h3 := (h2.1 hc).ite
      cases hd : (Cnd.cmp .ule .x (.bin .sub (up p.ws.length a) v) (.bin .sub l (.lit nb))).ev ρ' with
      | false => exact (h3.2 hd).bad.elim
      | true =>
        refine ⟨fun x hx hb => ?_, h3.1 hd⟩
        refine (e3 x ?_ hb).elim
        have g1 : (BitVec.ofNat 64 nb).toNat ≤ (evx l ρ').toNat := of_decide_eq_true hc
        have g2 : (evx (up p.ws.length a) ρ' - evx v ρ').toNat ≤ (evx l ρ' - BitVec.ofNat 64 nb).toNat := of_decide_eq_true hd
        have g3 : evx (up p.ws.length a) ρ' = evx a ρ := by rw [hp.g]; exact hl.up a .x
        rw [g3, f1, f2] at g2
        rw [f2] at g1
        clear hc hd h2 h3 h e3 f1 f2 g3
        generalize evx a ρ = y at *
        generalize evx v (envOf args) = u at *
        generalize evx l (envOf args) = w at *
        have e4 : x - u = (x - y) + (y - u) := by bv_omega
        have hw := w.isLt
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at g1
        have g5 : (w - BitVec.ofNat 64 nb).toNat = w.toNat - nb := by
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
          omega
        rw [g5] at g2
        rw [e4, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        omega
  have h2 := h.ite
  cases hc : (Cnd.cmp .ule .x p.len (offQ p a)).ev ρ' with
  | false => exact (h2.2 hc).bad.elim
  | true =>
    have h3 := (h2.1 hc).ite
    cases hd : (Cnd.cmp .ule .x (offQ p a) (.lit (2 ^ 64 - nb))).ev ρ' with
    | false => exact (h3.2 hd).bad.elim
    | true =>
      refine ⟨fun x hx hb => ?_, h3.1 hd⟩
      exfalso
      have e1 : (p.len.ev ρ' .x).ule ((offQ p a).ev ρ' .x) = true := hc
      have e2 : ((offQ p a).ev ρ' .x).ule (BitVec.ofNat 64 (2 ^ 64 - nb)) = true := hd
      rw [len_ev hp hl, off_ev hp hl] at e1
      rw [off_ev hp hl] at e2
      have hs := hp.size
      have f1 : (BitVec.ofNat 64 b.2).toNat ≤ (evx a ρ - b.1).toNat := of_decide_eq_true e1
      have f2 : (evx a ρ - b.1).toNat ≤ (BitVec.ofNat 64 (2 ^ 64 - nb)).toNat := of_decide_eq_true e2
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs] at f1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at f2
      unfold Area.has at hb
      clear e1 e2 hc hd h2 h3
      generalize evx a ρ = y at *
      have e3 : x - b.1 = (x - y) + (y - b.1) := by bv_omega
      rw [e3, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at hb
      omega

theorem Rep.mono {W' : BitVec 64 → Prop} (h : Rep b W m) (hw : ∀ x, W x → W' x) : Rep b W' m := fun o ho => hw _ (h o ho)

theorem Rep.wr {W' : BitVec 64 → Prop} (h : Rep b W m) (hw : ∀ x, W x → W' x) {a v : BitVec 64} {nb : Nat} (hf : ∀ x, (x - (b.1 + a)).toNat < nb → W' x) : Rep b W' (wr m a nb v) := by
  intro o ho
  unfold A64Run.wr at ho
  split at ho
  · rename_i hc
    refine hf _ ?_
    rwa [show b.1 + o - (b.1 + a) = o - a by bv_omega]
  · exact hw _ (h o ho)

theorem puts_ok {pc : Nat} {e : E} {o : BitVec 64} : ∀ {cs : List MemWidth} {j : Nat} {m : Mem}, evx e ρ' = o → Rep b W m →
    (∀ i, j ≤ i → i < j + total cs → W (b.1 + (o + BitVec.ofNat 64 i))) → Ends rw sk I τ (putsQ pc e cs j k) n ρ' m → ∃ m', Rep b W m' ∧ Ends rw sk I τ k n ρ' m'
  | [], j, m, _, hr, _, h => ⟨m, hr, h⟩
  | c :: t, j, m, he, hr, hf, h => by
    have h1 := Ends.wr (h : Ends rw sk I τ (wrQ pc roomy c (offE e j) (.lit 0) (putsQ pc e t (j + c.bytes) k)) n ρ' m)
    rw [offE_ev, he] at h1
    refine puts_ok he (hr.wr (fun _ h => h) fun x hx => ?_) (fun i hi hi' => hf i (by omega) (by show i < j + (c.bytes + total t); omega)) h1
    have hb := mwb_le c
    have h2 := hf (j + (x - (b.1 + (o + BitVec.ofNat 64 j))).toNat) (Nat.le_add_right _ _) (by show _ < j + (c.bytes + total t); omega)
    rwa [← add_off, ← BitVec.add_assoc b.1, ← add_of_sub] at h2

theorem span_ok (hp : Set_ p args b) (hl : Lift args ρ ρ') {pc : Nat} {as : List Given} {M z : Mem} {s : Span} (hr : Rep b W m) (h : Ends rw sk I τ (spanQ p pc as s k) n ρ' m) :
    (∀ V, SpanReads b V M z (as.map (Given.ev ρ)) s) ∧ ∃ m', Rep b (fun x => W x ∨ SpanFills M z (as.map (Given.ev ρ)) s x) m' ∧ Ends rw sk I τ k n ρ' m' := by
  have stay (h : Ends rw sk I τ k n ρ' m) : ∃ m', Rep b (fun x => W x ∨ SpanFills M z (as.map (Given.ev ρ)) s x) m' ∧ Ends rw sk I τ k n ρ' m' := ⟨m, hr.mono fun _ h => .inl h, h⟩
  unfold spanQ at h
  split at h
  · rename_i a hg
    have harg : argAt (as.map (Given.ev ρ)) s.at_ = .val (.x (evx a ρ)) := by rw [argAt_ev, hg]; rfl
    split at h
    · rename_i o L ho hL
      have hlen (h : s.stop = false ∨ s.wr = true) : s.len M z (as.map (Given.ev ρ)) = L := (len_plain h).trans (litSize_ok 0 _ hL).2
      have hfrom : s.from_ M z (as.map (Given.ev ρ)) = BitVec.ofNat 64 o := by unfold Span.from_; rw [ho]; rfl
      split at h
      · rename_i hw
        refine ⟨fun _ h1 => absurd (hw.symm.trans h1) (by decide), ?_⟩
        split at h
        · rename_i hc
          obtain ⟨h1, h2, h3, _, h4, h5⟩ := hc
          have he : evx (offE (offQ p a) o) ρ' = evx a ρ - b.1 + BitVec.ofNat 64 o :=
            (offE_ev (offQ p a) o ρ').trans (congrArg (· + BitVec.ofNat 64 o) (off_ev hp hl a))
          refine puts_ok he (hr.mono fun _ h => .inl h) (fun i _ hi => .inr ⟨hw, h1, ?_, _, harg, ?_⟩) h
          · unfold Span.asks
            rw [h2, h3]
            rfl
          · rw [hfrom, hlen (.inr hw)]
            rw [Nat.zero_add, h5] at hi
            generalize evx a ρ = y at *
            rw [show b.1 + (y - b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) - (y + BitVec.ofNat 64 o) = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact hi
        · exact stay h
      · rename_i hw
        split at h
        · exact h.bad.elim
        rename_i hst
        have hlen := hlen (.inl (Bool.eq_false_iff.2 hst))
        split at h
        · rename_i hc
          have h1 (V : BitVec 64 → Prop) := (aside_ok (W := V) hp hl hc.1 hc.2 h).1
          refine ⟨fun V _ _ x hx => ?_, stay (aside_ok (W := W) hp hl hc.1 hc.2 h).2⟩
          have h1 := h1 V
          rw [harg] at hx
          cases hx
          rw [hfrom, hlen]
          have e : evx (offE a o) ρ = evx a ρ + BitVec.ofNat 64 o := offE_ev a o ρ
          rwa [e] at h1
        · split at h
          · rename_i h0
            refine ⟨fun _ _ _ x _ y hy => ?_, stay h⟩
            rw [hlen, h0] at hy
            exact absurd hy (Nat.not_lt_zero _)
          · exact h.bad.elim
    · split at h
      · rename_i hw
        exact ⟨fun _ h1 => absurd (hw.symm.trans h1) (by decide), stay h⟩
      · exact h.bad.elim
  · rename_i hn
    refine ⟨fun _ _ _ x hx => ?_, stay h⟩
    rw [argAt_ev] at hx
    split at hx
    · rename_i g hg
      cases g with
      | own sz e => cases hx
      | val w e => cases w with
        | w => cases hx
        | x => exact absurd hg (hn e)
    · cases hx

theorem spans_ok (hp : Set_ p args b) (hl : Lift args ρ ρ') {pc : Nat} {as : List Given} {M z : Mem} : ∀ {ls : List Span} {m : Mem} {W : BitVec 64 → Prop}, Rep b W m → Ends rw sk I τ (spansQ p pc as ls k) n ρ' m →
    (∀ s ∈ ls, ∀ V, SpanReads b V M z (as.map (Given.ev ρ)) s) ∧ ∃ m', Rep b (fun x => W x ∨ ∃ s ∈ ls, SpanFills M z (as.map (Given.ev ρ)) s x) m' ∧ Ends rw sk I τ k n ρ' m' := by
  intro ls
  induction ls with
  | nil => exact fun hr h => ⟨fun s hs => absurd hs List.not_mem_nil, _, hr.mono fun _ h => .inl h, h⟩
  | cons s t ih =>
    intro m W hr h
    obtain ⟨h1, m1, h2, h3⟩ := span_ok (M := M) (z := z) hp hl hr h
    obtain ⟨h4, m2, h5, h6⟩ := ih h2 h3
    refine ⟨fun q hq => ?_, m2, h5.mono fun x hx => ?_, h6⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact h1
      · exact h4 q hq
    · rcases hx with (hx | hx) | ⟨q, hq, hx⟩
      · exact .inl hx
      · exact .inr ⟨s, List.mem_cons_self, hx⟩
      · exact .inr ⟨q, List.mem_cons_of_mem _ hq, hx⟩

theorem deal_step {pc g up : Nat} {D : Deal} {as : List Given} {q q' : Now} (h : (Move.deal pc g D up as).run q = .ok q') :
    q'.n = q.n + 2 ∧ ∃ r d, q'.ρ = (q.ρ.set q.n (.x r)).set (q.n + 1) (.x d) := by
  unfold Move.run at h
  dsimp only at h
  repeat' split at h
  all_goals cases h
  exact ⟨rfl, _, _, rfl⟩

theorem swap_ok {pc : Nat} {e : E} {k : E → Q} {n : Nat} {ρ : Env} {τ : Nat → BitVec 64} (h : Ends rw sk I τ (swapQ p pc e k) n ρ m) :
    ∃ e', evx e' ρ = evx e ρ ∧ Ends rw sk I τ (k e') n ρ m := by
  unfold swapQ at h
  split at h
  · rename_i e' _
    have h1 := h.ite
    cases hc : (Cnd.cmp .eq .x e e').ev ρ with
    | false => exact (h1.2 hc).bad.elim
    | true =>
      have h2 : evCmp .eq (evx e ρ) (evx e' ρ) = true := hc
      have h3 : evx e ρ = evx e' ρ := by simpa [evCmp] using h2
      exact ⟨e', h3.symm, h1.1 hc⟩
  · exact ⟨e, rfl, h⟩

theorem moves_ok (hp : Set_ p args b) {K : Nat → Q} {Z : Now → (BitVec 64 → Prop) → Prop}
    (hK : ∀ (q : Now) (W : BitVec 64 → Prop) (m : Mem) (ρ' : Env) (τ : Nat → BitVec 64), Lift args q.ρ ρ' → Rep b W m → Ends rw sk I τ (K q.n) (q.n + args.length) ρ' m → Z q W) :
    ∀ (l : List Move) (q : Now) {W : BitVec 64 → Prop} {m : Mem} {ρ' : Env} {τ : Nat → BitVec 64}, Lift args q.ρ ρ' → Rep b W m →
      Ends rw sk I τ (movesQ p K l q.n) (q.n + args.length) ρ' m → Moves b Z l q W
  | [], q, W, m, ρ', τ, hl, hr, h => hK q W m ρ' τ hl hr h
  | a :: t, q, W, m, ρ', τ, hl, hr, h => by
    have hg := hp.g
    unfold Moves
    split
    · rename_i q' hq
      have hav1 {pc : Nat} {w : Width} {k : Q} {ρ1 ρ2 : Env} {j : Nat} {τ : Nat → BitVec 64} {m : Mem} (h : Ends rw sk I τ (hav pc w (j + args.length) k) (j + args.length) ρ1 m) (hl : Lift args ρ2 ρ1) (v : BitVec w.bits) :
          Lift args (ρ2.set j (Val.mk w v)) (ρ1.set (j + args.length) (Val.mk w v)) ∧
            Ends rw sk I (put τ (j + args.length) (zx w v)) k (j + 1 + args.length) (ρ1.set (j + args.length) (Val.mk w v)) m := by
        refine ⟨hl.set j _, ?_⟩
        have h1 := h.hav v
        rwa [Nat.add_right_comm] at h1
      cases a with
      | bind w r =>
        cases hq
        have h1 := Ends.bind (h : Ends rw sk I τ (.bind w (upR p.ws.length r) (movesQ p K t (q.n + 1))) (q.n + args.length) ρ' m)
        rw [hg, hl.upR, Nat.add_right_comm] at h1
        exact ⟨True.intro, moves_ok hp hK t _ (hl.set q.n _) hr h1⟩
      | load pc l a =>
        simp only [Move.run] at hq
        split at hq
        · rename_i v hv
          cases hq
          have h1 : Ends rw sk I τ (aside p pc l.mw.bytes a (hav pc l.wd (q.n + p.ws.length) (fit l l.wd (q.n + p.ws.length) (movesQ p K t (q.n + 1))))) (q.n + args.length) ρ' m := h
          have hb := mwb_le l.mw
          obtain ⟨h2, h3⟩ := aside_ok (W := W) hp hl (mwb_pos l.mw).1 (by omega) h1
          rw [hg] at h3
          obtain ⟨h4, h5⟩ := hav1 h3 hl v
          rw [Nat.add_right_comm] at h5
          have h6 := h5.fit (get_lt hv)
          rw [Nat.add_right_comm] at h6
          exact ⟨h2, moves_ok hp hK t _ h4 hr h6⟩
        · cases hq
      | store pc mw a w v =>
        simp only [Move.run] at hq
        split at hq
        · cases hq
          have h1 : Ends rw sk I τ (if p.to.contains pc then swapQ p pc (offQ p a) (fun e => wrQ pc roomy mw e (.lit 0) (movesQ p K t q.n)) else movesQ p K t q.n) (q.n + args.length) ρ' m := h
          refine ⟨True.intro, ?_⟩
          split at h1
          · obtain ⟨e', he, h1⟩ := swap_ok h1
            have he : e'.ev ρ' .x = evx a q.ρ - b.1 := he.trans (off_ev hp hl a)
            have h2 := h1.wr
            rw [he] at h2
            refine moves_ok hp hK t _ hl (hr.wr (fun _ h => .inl h) fun x hx => .inr ?_) h2
            generalize e : evx a q.ρ = y at hx
            rwa [show b.1 + (y - b.1) = y by bv_omega] at hx
          · exact moves_ok hp hK t _ hl (hr.mono fun _ h => .inl h) h1
        · cases hq
      | ask pc g => exact (Ends.bad (h : Ends rw sk I τ (bad pc) (q.n + args.length) ρ' m)).elim
      | free =>
        simp only [Move.run] at hq
        split at hq
        · cases hq
        · rename_i a _ _
          cases hq
          have h1 : Ends rw sk I τ (hav 0 .x (q.n + p.ws.length) (movesQ p K t (q.n + 1))) (q.n + args.length) ρ' m := h
          rw [hg] at h1
          obtain ⟨h4, h5⟩ := hav1 h1 hl a.r
          exact ⟨True.intro, moves_ok hp hK t _ h4 hr h5⟩
      | fop w g as =>
        cases hq
        have h1 : Ends rw sk I τ (hav 0 w (q.n + p.ws.length) (movesQ p K t (q.n + 1))) (q.n + args.length) ρ' m := h
        rw [hg] at h1
        obtain ⟨h4, h5⟩ := hav1 h1 hl (fopT w g (argVals q.ρ as))
        exact ⟨True.intro, moves_ok hp hK t _ h4 hr h5⟩
      | live pc a =>
        simp only [Move.run] at hq
        split at hq
        · cases hq
        · cases hq
          exact ⟨True.intro, moves_ok hp hK t _ hl hr h⟩
      | deal pc g D up as =>
        obtain ⟨e1, r, d, e2⟩ := deal_step hq
        have h1 : Ends rw sk I τ (if D.cells.isEmpty && D.strs.isEmpty then spansQ p pc as D.spans (hav pc .x (q.n + p.ws.length) (hav pc .x (q.n + 1 + p.ws.length) (movesQ p K t (q.n + 2)))) else bad pc) (q.n + args.length) ρ' m := h
        split at h1
        · rename_i hc
          rw [Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at hc
          obtain ⟨h2, m', h3, h4⟩ := spans_ok (M := q.M) (z := q.z) hp hl hr h1
          rw [hg] at h4
          obtain ⟨h5, h6⟩ := hav1 h4 hl r
          obtain ⟨h7, h8⟩ := hav1 h6 h5 d
          refine ⟨⟨hc.1, hc.2, fun s hs => h2 s hs W⟩, ?_⟩
          obtain ⟨n', ρn, M', ans', z', hp'⟩ := q'
          dsimp only at e1 e2
          subst e1
          subst e2
          exact moves_ok hp hK t _ h7 h3 h8
        · exact h1.bad.elim
    · trivial

theorem fours_ok {len : E} {ρ : Env} {n : Nat} (hf : fours len = true) (hn : n < 2 ^ 64) (h : evx len ρ = BitVec.ofNat 64 n) : n % 4 = 0 := by
  unfold fours at hf
  split at hf
  · rename_i a s
    have h1 : evx a ρ * BitVec.ofNat 64 s = BitVec.ofNat 64 n := h
    have h2 := congrArg BitVec.toNat h1
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_eq_of_lt hn] at h2
    have hs : 4 ∣ s := Nat.dvd_of_mod_eq_zero (beq_iff_eq.1 hf)
    have h3 : 4 ∣ (evx a ρ).toNat * s := Nat.dvd_trans hs (Nat.dvd_mul_left _ _)
    have h4 : 4 ∣ (evx a ρ).toNat * s % 2 ^ 64 := (Nat.dvd_mod_iff (by decide)).2 h3
    rw [h2] at h4
    exact Nat.mod_eq_zero_of_dvd h4
  · cases hf

theorem head_end (hp : Set_ p args b) (hW : Rep b W m) {n : Nat} {ρ ρ' : Env} {τ : Nat → BitVec 64} {L : E} (hl : Lift args ρ ρ') (hf : fours p.len = true)
    (hL : ebelow n L = true) (h : Ends rw sk I τ (headQ p.len L n) n ρ' m) : ∀ x, Area.has b x → W x := by
  intro x hx
  have hx : (x - b.1).toNat < b.2 := hx
  have hz := hp.size
  have h0 := len_ev hp hl
  have h4 := fours_ok (ρ := ρ') hf hz h0
  have h1 := h.ite
  cases hc : (Cnd.cmp .ule .x p.len L).ev ρ' with
  | false => exact (h1.2 hc).bad.elim
  | true =>
    have h2 : (evx p.len ρ').toNat ≤ (evx L ρ').toNat := of_decide_eq_true hc
    rw [show evx p.len ρ' = BitVec.ofNat 64 b.2 from h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz] at h2
    obtain ⟨j, ej⟩ : ∃ j, (x - b.1).toNat = j := ⟨_, rfl⟩
    rw [ej] at hx
    obtain ⟨v, ev⟩ : ∃ v, v = BitVec.ofNat 64 (4 * (j / 4)) := ⟨_, rfl⟩
    have hv : v.toNat = 4 * (j / 4) := by
      rw [ev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h3 := (h1.1 hc).hav v
    rw [show zx .x v = v from BitVec.setWidth_eq v] at h3
    have e1 := var_set ρ' n .x v
    have e2 : evx L (ρ'.set n (Val.mk .x v)) = evx L ρ' := ev_agree (Agree.set (fun _ _ => rfl)).1 L hL .x
    have hd : (Cnd.cmp .ule .x (.var .x n) (.bin .sub L (.lit 4))).ev (ρ'.set n (Val.mk .x v)) = true := by
      have key : v.toNat ≤ (evx L ρ' - BitVec.ofNat 64 4).toNat := by
        have h5 := (evx L ρ').isLt
        rw [hv, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      show decide (((E.var .x n).ev (ρ'.set n (Val.mk .x v)) .x).toNat ≤ (evx L (ρ'.set n (Val.mk .x v)) - BitVec.ofNat 64 4).toNat) = true
      rw [e1, e2]
      exact decide_eq_true key
    obtain ⟨u, h5, _⟩ := (h3.ite.1 hd).load
    rw [e1] at h5
    have h6 := ldM_got (mw := .w) (v := u) h5 (j % 4) (Nat.mod_lt _ (by decide))
    have e3 : v + BitVec.ofNat 64 (j % 4) = x - b.1 := by
      rw [ev, ← BitVec.ofNat_add, Nat.div_add_mod, ← ej, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [e3] at h6
    have h7 := hW _ h6
    rwa [show b.1 + (x - b.1) = x by bv_omega] at h7

theorem ringy_low {ρ : Env} : ∀ {e : E}, ringy e = true → of64 .w (evx e ρ) = e.ev ρ .w
  | .lit n, _ => by
    show (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  | .var .w i, _ => by
    show ((ρ i).at32.setWidth 64).setWidth 32 = (ρ i).at32
    apply BitVec.eq_of_toNat_eq
    have := (ρ i).at32.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  | .var .x _, _ => rfl
  | .bin .add a b, h =>
    have h := Bool.and_eq_true_iff.1 h
    (of64_add .w (evx a ρ) (evx b ρ)).trans (congr (congrArg (fun x y : BitVec 32 => x + y) (ringy_low h.1)) (ringy_low h.2))
  | .bin .sub a b, h =>
    have h := Bool.and_eq_true_iff.1 h
    (of64_sub .w (evx a ρ) (evx b ρ)).trans (congr (congrArg (fun x y : BitVec 32 => x - y) (ringy_low h.1)) (ringy_low h.2))
  | .bin .mul a b, h =>
    have h := Bool.and_eq_true_iff.1 h
    (of64_mul .w (evx a ρ) (evx b ρ)).trans (congr (congrArg (fun x y : BitVec 32 => x * y) (ringy_low h.1)) (ringy_low h.2))

theorem ringy_nat {e : E} {ρ : Env} (h : ringy e = true) : (evx e ρ).toNat % 2 ^ 32 = (e.ev ρ .w).toNat := by
  rw [← ringy_low h]
  exact (BitVec.toNat_setWidth ..).symm

theorem counter_low {a : E} {ρ : Env} (h : counter a = true) : (evx a ρ).toNat < 2 ^ 32 := by
  unfold counter at h
  split at h
  · rename_i i
    show ((ρ i).at32.setWidth 64).toNat < _
    have := (ρ i).at32.isLt
    rw [BitVec.toNat_setWidth]
    omega
  · cases h

theorem word_at {n s i : Nat} {ρ : Env} {τ : Nat → BitVec 64} (h1 : s % 4 = 0) (h2 : 0 < s) (e1 : (E.var .x n).ev ρ .x = BitVec.ofNat 64 (i / s))
    (h : Ends rw sk I τ (wordsQ (.bin .mul (.var .x n) (.lit s)) (s / 4) 0) (n + 1) ρ m) : (m (BitVec.ofNat 64 i)).isSome = true := by
  have hr : i % s < s := Nat.mod_lt _ h2
  have h6 := words_ok (by simp [ebelow]) h (i % s / 4) (Nat.zero_le _) (by rw [Nat.zero_add]; omega) (i % s % 4) (Nat.mod_lt _ (by decide))
  have e4 : evx (.bin .mul (.var .x n) (.lit s)) ρ = BitVec.ofNat 64 (i / s) * BitVec.ofNat 64 s := congrArg (fun y : BitVec 64 => y * BitVec.ofNat 64 s) e1
  rwa [e4, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add, show i / s * s + 4 * (i % s / 4) + i % s % 4 = i by
    have := Nat.div_add_mod' i s
    omega] at h6

theorem times_end (hp : Set_ p args b) (hW : Rep b W m) {n s : Nat} {w : Width} {a B C : E} {ρ ρ' : Env} {τ : Nat → BitVec 64} (hl : Lift args ρ ρ')
    (hq : p.len = .bin .mul a (.lit s)) (ho : timesOk w s a B C n = true) (h : Ends rw sk I τ (timesQ w s a B C n) n ρ' m) : ∀ x, Area.has b x → W x := by
  intro x hx
  have hx : (x - b.1).toNat < b.2 := hx
  have hz := hp.size
  have h0 : evx p.len ρ' = BitVec.ofNat 64 b.2 := len_ev hp hl
  rw [hq] at h0
  have h0 : evx a ρ' * BitVec.ofNat 64 s = BitVec.ofNat 64 b.2 := h0
  unfold timesOk at ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨⟨⟨hs, h2⟩, hC⟩, ho⟩ := ho
  have h1 := h.ite
  cases hc : (Cnd.cmp .eq .x a B).ev ρ' with
  | false => exact (h1.2 hc).bad.elim
  | true =>
    have e0 : evx a ρ' = evx B ρ' := by
      have h9 : evCmp .eq (evx a ρ') (evx B ρ') = true := hc
      simpa [evCmp] using h9
    have h3 := (h1.1 hc).ite
    cases hd : (Cnd.cmp .ule w B C).ev ρ' with
    | false => exact (h3.2 hd).bad.elim
    | true =>
      have h4 : (B.ev ρ' w).toNat ≤ (C.ev ρ' w).toNat := of_decide_eq_true hd
      have h5 : (evx a ρ').toNat ≤ (evx C ρ').toNat := by
        rw [e0]
        cases w with
        | x => exact h4
        | w =>
          rw [show decide (Width.w = Width.x) = false from rfl, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at ho
          have e1 := counter_low (ρ := ρ') ho.2
          rw [e0] at e1
          have e2 := ringy_nat (ρ := ρ') ho.1.1
          have e3 := ringy_nat (ρ := ρ') ho.1.2
          have := Nat.mod_le (evx C ρ').toNat (2 ^ 32)
          rw [Nat.mod_eq_of_lt e1] at e2
          omega
      obtain ⟨i, ei⟩ : ∃ i, (x - b.1).toNat = i := ⟨_, rfl⟩
      rw [ei] at hx
      have hi : i / s ≤ i := Nat.div_le_self _ _
      have h6 := (h3.1 hd).hav (BitVec.ofNat 64 (i / s))
      rw [show zx .x (BitVec.ofNat 64 (i / s)) = BitVec.ofNat 64 (i / s) from BitVec.setWidth_eq (BitVec.ofNat 64 (i / s))] at h6
      have e4 := var_set ρ' n .x (BitVec.ofNat 64 (i / s))
      have e5 : evx C (ρ'.set n (Val.mk .x (BitVec.ofNat 64 (i / s)))) = evx C ρ' := ev_agree (Agree.set (fun _ _ => rfl)).1 C hC .x
      have h7 : i / s < (evx a ρ').toNat := by
        generalize evx a ρ' = y at h0
        have h8 := congrArg BitVec.toNat h0
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_eq_of_lt hz] at h8
        refine (Nat.div_lt_iff_lt_mul h2).2 (Nat.lt_of_lt_of_le hx ?_)
        rw [← h8]
        exact Nat.mod_le _ _
      have hg : (Cnd.cmp .ult .x (.var .x n) C).ev (ρ'.set n (Val.mk .x (BitVec.ofNat 64 (i / s)))) = true := by
        have key : (BitVec.ofNat 64 (i / s)).toNat < (evx C ρ').toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        show decide (((E.var .x n).ev (ρ'.set n (Val.mk .x (BitVec.ofNat 64 (i / s)))) .x).toNat < (evx C (ρ'.set n (Val.mk .x (BitVec.ofNat 64 (i / s))))).toNat) = true
        rw [e4, e5]
        exact decide_eq_true key
      have h8 := hW _ (word_at hs h2 e4 (h6.ite.1 hg))
      rwa [← ei, BitVec.ofNat_toNat, BitVec.setWidth_eq, show b.1 + (x - b.1) = x by bv_omega] at h8

theorem end_ok (hp : Set_ p args b) (hW : Rep b W m) {to : Option Tail} {n : Nat} {ρ ρ' : Env} {τ : Nat → BitVec 64} (hl : Lift args ρ ρ')
    (h : Ends rw sk I τ (endQ p to (n + args.length)) (n + args.length) ρ' m) : ∀ x, Area.has b x → W x := by
  cases to with
  | some t =>
    cases t with
    | room L =>
      have h : Ends rw sk I τ (if fours p.len = true ∧ ebelow (n + args.length) L = true then headQ p.len L (n + args.length) else bad 0) (n + args.length) ρ' m := h
      split at h
      · rename_i hc
        exact head_end hp hW hl hc.1 hc.2 h
      · exact h.bad.elim
    | times w B C =>
      have h : Ends rw sk I τ (tailQ p.len (n + args.length) (.times w B C)) (n + args.length) ρ' m := h
      unfold tailQ at h
      dsimp only at h
      split at h
      · rename_i a s hq
        split at h
        · rename_i ho
          exact times_end hp hW hl hq ho h
        · exact h.bad.elim
      · exact h.bad.elim
  | none =>
  intro x hx
  have hx : (x - b.1).toNat < b.2 := hx
  have key (h : (m (x - b.1)).isSome = true) : W x := by
    have h8 := hW _ h
    rwa [show b.1 + (x - b.1) = x by bv_omega] at h8
  have bytes (h : ∀ v : BitVec 64, Ends rw sk I (put τ (n + args.length) v) (bytesQ p.len (n + args.length)) (n + args.length + 1) (ρ'.set (n + args.length) (Val.mk .x v)) m) : W x := by
    refine key ?_
    have h4 := h (x - b.1)
    have e1 := var_set ρ' (n + args.length) .x (x - b.1)
    have h3 := hl.set n (Val.mk .x (x - b.1))
    have hc : (Cnd.cmp .ult .x (.var .x (n + args.length)) p.len).ev (ρ'.set (n + args.length) (Val.mk .x (x - b.1))) = true := by
      show BitVec.ult ((E.var .x (n + args.length)).ev _ .x) (p.len.ev _ .x) = true
      rw [e1, len_ev hp h3]
      show decide ((x - b.1).toNat < (BitVec.ofNat 64 b.2).toNat) = true
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp.size]
      exact decide_eq_true hx
    obtain ⟨v, h5⟩ := (h4.ite.1 hc).ld
    rw [e1] at h5
    have h7 := ldM_got (mw := .b) (v := v) h5 0 (by decide)
    rwa [show x - b.1 + BitVec.ofNat 64 0 = x - b.1 by simp] at h7
  have h0 (v : BitVec 64) : Ends rw sk I (put τ (n + args.length) v) (lastQ (n + args.length) p.len) (n + args.length + 1) (ρ'.set (n + args.length) (Val.mk .x v)) m := by
    have h1 := Ends.hav (h : Ends rw sk I τ (hav 0 .x (n + args.length) (lastQ (n + args.length) p.len)) (n + args.length) ρ' m) v
    rwa [show zx .x v = v from BitVec.setWidth_eq v] at h1
  generalize hq : p.len = len at h0
  unfold lastQ at h0
  split at h0
  · rename_i a s
    split at h0
    · rename_i hs
      obtain ⟨h1, h2⟩ := hs
      let i := (x - b.1).toNat
      have hi : i < b.2 := hx
      have h4 := h0 (BitVec.ofNat 64 (i / s))
      have h3 := hl.set n (Val.mk .x (BitVec.ofNat 64 (i / s)))
      have e1 := var_set ρ' (n + args.length) .x (BitVec.ofNat 64 (i / s))
      have e2 : evx p.len (ρ'.set (n + args.length) (Val.mk .x (BitVec.ofNat 64 (i / s)))) = BitVec.ofNat 64 b.2 := len_ev hp h3
      rw [hq] at e2
      have e3 : evx a (ρ'.set (n + args.length) (Val.mk .x (BitVec.ofNat 64 (i / s)))) * BitVec.ofNat 64 s = BitVec.ofNat 64 b.2 := e2
      have hsz := hp.size
      have h5 : i / s ≤ i := Nat.div_le_self _ _
      have hc : (Cnd.cmp .ult .x (.var .x (n + args.length)) a).ev (ρ'.set (n + args.length) (Val.mk .x (BitVec.ofNat 64 (i / s)))) = true := by
        show BitVec.ult ((E.var .x (n + args.length)).ev _ .x) (evx a _) = true
        rw [e1]
        generalize evx a _ = y at e3
        show decide ((BitVec.ofNat 64 (i / s)).toNat < y.toNat) = true
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine decide_eq_true ((Nat.div_lt_iff_lt_mul h2).2 (Nat.lt_of_lt_of_le hi ?_))
        have h6 := congrArg BitVec.toNat e3
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_eq_of_lt hsz] at h6
        rw [← h6]
        exact Nat.mod_le _ _
      have h6 := word_at h1 h2 e1 (h4.ite.1 hc)
      rw [show i = (x - b.1).toNat from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h6
      exact key h6
    · rw [← hq] at h0
      exact bytes h0
  · rw [← hq] at h0
    exact bytes h0

theorem bridge_ok {k : Q} {n : Nat} {ρ : Env} {τ : Nat → BitVec 64} : ∀ {l : List (E × E)}, Ends rw sk I τ (bridgeQ l k) n ρ m → Ends rw sk I τ k n ρ m
  | [], h => h
  | (a, b) :: t, h => by
    unfold bridgeQ at h
    split at h
    · rename_i hr
      have h1 := h.ite
      cases hc : (Cnd.cmp .ult .w a b).ev ρ with
      | false => exact bridge_ok (h1.2 hc)
      | true =>
        have h2 := (h1.1 hc).ite
        cases hd : (Cnd.cmp .ult .x a (.lit (2 ^ 32))).ev ρ with
        | false => exact bridge_ok (h2.2 hd)
        | true =>
          have h3 := (h2.1 hd).ite
          refine bridge_ok (h3.1 ?_)
          have h4 : (a.ev ρ .w).toNat < (b.ev ρ .w).toNat := of_decide_eq_true hc
          have h5 : (evx a ρ).toNat < (BitVec.ofNat 64 (2 ^ 32)).toNat := of_decide_eq_true hd
          have e1 := ringy_nat (ρ := ρ) hr.1
          have e2 := ringy_nat (ρ := ρ) hr.2
          have h5 : (evx a ρ).toNat < 2 ^ 32 := h5
          rw [Nat.mod_eq_of_lt h5] at e1
          have h6 := Nat.mod_le (evx b ρ).toNat (2 ^ 32)
          exact decide_eq_true (show (evx a ρ).toNat < (evx b ρ).toNat by omega)
    · exact bridge_ok h

theorem body_ok (hp : Set_ p args b) {to : Aid} {M : Mem} {Z : Exit rw → Prop} (hW : Rep b W m)
    (h1 : (∀ x, Area.has b x → W x) → ∀ r, Z (.ret r)) (h2 : ∀ h as z, I h (args ++ as) m → Z (.jump h as z)) :
    ∀ (q : Prog) (n : Nat) {ρ ρ' : Env} {z : Mem} {τ : Nat → BitVec 64}, Lift args ρ ρ' → Ends rw sk I τ (bodyQ p to q n) (n + args.length) ρ' m → Body (rw := rw) b W M Z q n ρ z := by
  have hg := hp.g
  have hav1 {pc : Nat} {w : Width} {k : Q} {ρ1 ρ2 : Env} {j : Nat} {τ : Nat → BitVec 64} {m : Mem} (h : Ends rw sk I τ (hav pc w (j + args.length) k) (j + args.length) ρ1 m) (hl : Lift args ρ2 ρ1) (v : BitVec w.bits) :
      Lift args (ρ2.set j (Val.mk w v)) (ρ1.set (j + args.length) (Val.mk w v)) ∧
        Ends rw sk I (put τ (j + args.length) (zx w v)) k (j + 1 + args.length) (ρ1.set (j + args.length) (Val.mk w v)) m := by
    refine ⟨hl.set j _, ?_⟩
    have h1 := h.hav v
    rwa [Nat.add_right_comm] at h1
  intro q
  induction q with
  | ret e =>
    intro n ρ ρ' z τ hl h
    refine h1 (fun x hx => ?_) _
    have h : Ends rw sk I τ (endQ p to.to (n + p.ws.length)) (n + args.length) ρ' m := h
    rw [hg] at h
    exact end_ok hp hW hl h x hx
  | jump h as =>
    intro n ρ ρ' z τ hl he
    refine h2 h _ z ?_
    have h3 := Ends.jump (he : Ends rw sk I τ (.jump h (ghosts p.ws ++ as.map fun q => (q.1, up p.ws.length q.2))) (n + args.length) ρ' m)
    have h4 : argVals ρ' (ghosts p.ws ++ as.map fun q => (q.1, up p.ws.length q.2)) = args ++ argVals ρ as := by
      rw [hg, hp.ws]
      show List.map _ (_ ++ _) = _
      rw [List.map_append]
      exact congr (congrArg _ hl.ghosts) (hl.passed as)
    rwa [h4] at h3
  | bind w r k ih =>
    intro n ρ ρ' z τ hl h
    have h3 := Ends.bind (h : Ends rw sk I τ (.bind w (upR p.ws.length r) (bodyQ p to k (n + 1))) (n + args.length) ρ' m)
    rw [hg, hl.upR, Nat.add_right_comm] at h3
    exact ih (n + 1) (hl.set n _) h3
  | ite c t f iht ihf =>
    intro n ρ ρ' z τ hl h
    have h3 := Ends.ite (h : Ends rw sk I τ (.ite (upC p.ws.length c) (bridgeQ to.via (bodyQ p to t n)) (bridgeQ to.via (bodyQ p to f n))) (n + args.length) ρ' m)
    rw [hg, hl.upC] at h3
    unfold Body
    split
    · rename_i hc; exact iht n hl (bridge_ok (h3.1 hc))
    · rename_i hc; exact ihf n hl (bridge_ok (h3.2 (Bool.eq_false_iff.2 hc)))
  | callT w g as k ih =>
    intro n ρ ρ' z τ hl h
    have h : Ends rw sk I τ (hav 0 w (n + p.ws.length) (bodyQ p to k (n + 1))) (n + args.length) ρ' m := h
    rw [hg] at h
    obtain ⟨h3, h4⟩ := hav1 h hl ((noCalls.on M).t w g (argVals ρ as))
    exact ih (n + 1) h3 h4
  | callP w g as k ih =>
    intro n ρ ρ' z τ hl h
    unfold Body
    split
    · rename_i v hv
      match as, h with
      | [], h => exact (Ends.bad (h : Ends rw sk I τ (bad 0) (n + args.length) ρ' m)).elim
      | (.w, a) :: as, h => exact (Ends.bad (h : Ends rw sk I τ (bad 0) (n + args.length) ρ' m)).elim
      | (.x, a) :: as, h =>
        have h : Ends rw sk I τ (aside p (askedPc ((.x, a) :: as)) (pullOf w (g - outBase)).mw.bytes a (hav 0 w (n + p.ws.length) (bodyQ p to k (n + 1)))) (n + args.length) ρ' m := h
        have hb := mwb_le (pullOf w (g - outBase)).mw
        obtain ⟨h3, h4⟩ := aside_ok (W := W) hp hl (mwb_pos _).1 (by omega) h
        rw [hg] at h4
        obtain ⟨h5, h6⟩ := hav1 h4 hl v
        refine ⟨fun x t hx => ?_, ih (n + 1) h5 h6⟩
        cases hx
        exact h3
    · trivial
  | load w o k ih =>
    intro n ρ ρ' z τ hl h
    have h : Ends rw sk I τ (hav 0 w (n + p.ws.length) (bodyQ p to k (n + 1))) (n + args.length) ρ' m := h
    rw [hg] at h
    unfold Body
    split
    · rename_i v hv
      obtain ⟨h3, h4⟩ := hav1 h hl v
      exact ih (n + 1) h3 h4
    · trivial
  | store w y o v k ih =>
    intro n ρ ρ' z τ hl h
    unfold Body
    split
    · exact ih n hl h
    · trivial
  | loadN hf o k ih =>
    intro n ρ ρ' z τ hl h
    have h : Ends rw sk I τ (hav 0 .w (n + p.ws.length) (bodyQ p to k (n + 1))) (n + args.length) ρ' m := h
    rw [hg] at h
    unfold Body
    split
    · rename_i v hv
      obtain ⟨h3, h4⟩ := hav1 h hl v
      exact ih (n + 1) h3 h4
    · trivial
  | storeN hf y o v k ih =>
    intro n ρ ρ' z τ hl h
    unfold Body
    split
    · exact ih n hl h
    · trivial

end

def Stands (c : Cfg) (h : Nat) (as : List Val) (m : Mem) : Prop := ∃ ws I, c.ps[h]? = some ws ∧ c.invs[h]? = some I ∧ InvOk ws I as m

theorem runs_ok {rw : Width} {p : Plan} {args : List Val} {b : Area} {bs : List Blk} {c : Cfg} {tos : List Aid} {pre : Ask} (hp : Set_ p args b) (hs : c.sk = []) (hc : c.cs.isEmpty = true)
    (h1 : passes c (quests p bs c tos) pre = true) : ∀ (k h : Nat) (as : List Val) (z M : Mem) (ans : List Answer) (hb : HeapB) (W : BitVec 64 → Prop) (m : Mem),
      Stands c h (args ++ as) m → Rep b W m → Runs rw bs b k h as z M ans hb W
  | 0, _, _, _, _, _, _, _, _, _, _ => True.intro
  | k + 1, h, as, z, M, ans, hb, W, m, ⟨ws, I, e1, e2, e3⟩, hr => by
    have hh : h < c.ps.length := by
      rcases Nat.lt_or_ge h c.ps.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at e1; cases e1
    have hl : ws.length = as.length + args.length := by
      rw [← e3.1, List.length_map, List.length_append, Nat.add_comm]
    have hbody : A64Safe.body (quests p bs c tos) h = quest p (tos.getD h {}) (blockAt bs h) as.length := by
      unfold A64Safe.body quests
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hh]
      show quest p (tos.getD h {}) (blockAt bs h) ((c.ps.getD h []).length - p.ws.length) = _
      rw [show c.ps.getD h [] = ws by rw [List.getD_eq_getElem?_getD, e1]; rfl, hp.g, hl, Nat.add_sub_cancel]
    have he : Ends rw c.sk (Stands c) (fun _ => 0#64) (quest p (tos.getD h {}) (blockAt bs h) as.length) (as.length + args.length) (envOf (args ++ as)) m := by
      intro σ _
      have h2 := head_ok (rw := rw) (src_ok hc σ) h1 e1 e2 e3
      rw [hbody, List.length_append, Nat.add_comm args.length] at h2
      rcases h2 with ⟨x, hx, h3⟩ | ⟨h', a, m', ⟨ws', I', e4, e5, e6, _⟩, h3⟩
      · rcases hx with ⟨r, rfl⟩ | ⟨y, pc, _, hy, _⟩
        · exact .inl ⟨r, h3⟩
        · rw [hs] at hy; cases hy
      · exact .inr ⟨h', a, m', ⟨ws', I', e4, e5, e6⟩, h3⟩
    unfold Runs
    refine moves_ok (I := Stands c) hp (K := bodyQ p (tos.getD h {}) (blockAt bs h).body) (fun q W m ρ' τ hl hr h2 => ?_) _ ⟨as.length, envOf as, M, ans, z, hb⟩ (Lift.start args as) hr he
    refine body_ok (I := Stands c) hp hr (fun h3 _ => h3) (fun h' as' z' h3 => ?_) _ _ hl h2
    exact runs_ok hp hs hc h1 k h' as' z' q.M q.ans q.hp W m h3 hr

theorem inside_wide : ∀ (as : List Val) (i : Nat) (f : Width × Nat → Rng), (∀ j v, as[j]? = some v → (f (v.wd, i + j)).1 = 0 ∧ v.at64.toNat ≤ (f (v.wd, i + j)).2) → inside as (((as.map Val.wd).zipIdx i).map f) = true
  | [], _, _, _ => rfl
  | a :: t, i, f, h => by
    have h1 := h 0 a rfl
    show ((decide ((f (a.wd, i)).1 ≤ _) && decide (_ ≤ (f (a.wd, i)).2)) && inside t (((t.map Val.wd).zipIdx (i + 1)).map f)) = true
    rw [Nat.add_zero] at h1
    rw [decide_eq_true (by rw [h1.1]; exact Nat.zero_le _), decide_eq_true h1.2, inside_wide t (i + 1) f fun j v hv => by
      have h2 := h (j + 1) v hv
      rwa [show i + (j + 1) = i + 1 + j by omega] at h2]
    rfl

theorem at64_le (v : Val) : v.at64.toNat ≤ 2 ^ v.wd.bits - 1 := by
  cases v with
  | w v =>
    show (v.setWidth 64).toNat ≤ 2 ^ 32 - 1
    rw [BitVec.toNat_setWidth]
    have := v.isLt
    omega
  | x v =>
    show v.toNat ≤ 2 ^ 64 - 1
    have := v.isLt
    omega

theorem at64_num (v : Val) : v.at64.toNat = (Got.val v).num := by
  cases v with
  | w v =>
    show (v.setWidth 64).toNat = v.toNat
    rw [BitVec.toNat_setWidth]
    have := v.isLt
    omega
  | x v => rfl

theorem argAt_vals (as : List Val) (i : Nat) {v : Val} (h : as[i]? = some v) : argAt (as.map .val) i = .val v := by
  unfold argAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]
  rfl

theorem var_ev (as : List Val) (i : Nat) {v : Val} (h : as[i]? = some v) : evx (.var v.wd i) (envOf as) = v.at64 := by
  have e : envOf as i = v := by
    unfold envOf
    rw [List.getD_eq_getElem?_getD, h]
    rfl
  unfold evx
  cases v <;> simp only [E.ev, Val.wd, e, Val.at32, Val.at64, of32, of64] <;> rfl

theorem plain_in : ∀ as : List Val, inside as ((as.map Val.wd).map wide) = true
  | [] => rfl
  | a :: t => by
    show ((decide (0 ≤ a.at64.toNat) && decide (a.at64.toNat ≤ 2 ^ a.wd.bits - 1)) && inside t ((t.map Val.wd).map wide)) = true
    rw [decide_eq_true (Nat.zero_le _), decide_eq_true (at64_le a), plain_in t]
    rfl

theorem room_ok (as : List Val) (size : Size) (h : size.ev noMem noMem (as.map .val) 0 < 2 ^ 64) : inside as (roomOf (as.map Val.wd) size) = true := by
  unfold roomOf
  split
  · rename_i s i hc
    refine inside_wide as 0 _ fun j v hv => ?_
    dsimp only
    split
    · rename_i hj
      refine ⟨rfl, ?_⟩
      unfold countOf at hc
      split at hc
      · rename_i s' i'
        injection hc with hc
        injection hc with a1 a2
        subst a1
        subst a2
        have h1 : s' * (argAt (as.map .val) i').num < 2 ^ 64 := h
        rw [← hj.1, Nat.zero_add, argAt_vals as j hv, ← at64_num] at h1
        refine Nat.le_min.2 ⟨at64_le v, ?_⟩
        rw [Nat.le_div_iff_mul_le hj.2, Nat.mul_comm]
        omega
      · cases hc
    · exact ⟨rfl, at64_le v⟩
  · exact plain_in as

theorem len_ok {as : List Val} {size : Size} {len : E} (h : lenE (as.map Val.wd) size = some len) :
    ebelow as.length len = true ∧ evx len (envOf as) = BitVec.ofNat 64 (size.ev noMem noMem (as.map .val) 0) := by
  unfold lenE at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · rename_i i
    obtain ⟨w, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [List.getElem?_map] at h1
    obtain ⟨v, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
    have hi := (List.getElem?_eq_some_iff.1 h2).1
    refine ⟨decide_eq_true hi, ?_⟩
    show evx (.var v.wd i) (envOf as) = BitVec.ofNat 64 (argAt (as.map .val) i).num
    rw [var_ev as i h2, argAt_vals as i h2, ← at64_num, BitVec.ofNat_toNat]
    exact (BitVec.setWidth_eq _).symm
  · rename_i s i
    split at h
    · obtain ⟨w, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [List.getElem?_map] at h1
      obtain ⟨v, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
      have hi := (List.getElem?_eq_some_iff.1 h2).1
      refine ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true hi, rfl⟩, ?_⟩
      show evx (.var v.wd i) (envOf as) * BitVec.ofNat 64 s = BitVec.ofNat 64 (s * (argAt (as.map .val) i).num)
      rw [var_ev as i h2, argAt_vals as i h2, ← at64_num]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mul_comm]
    · cases h
  · cases h

theorem ap_ok {as : List Val} {b : Area} : ∀ {ap : List (Nat × Size)} {aps : List (E × E)}, apE (as.map Val.wd) ap = some aps →
    (∀ q ∈ ap, ∀ a, as[q.1]? = some (.x a) → ∀ x, (x - a).toNat < q.2.ev noMem noMem (as.map .val) 0 → ¬ Area.has b x) →
    ∀ q ∈ aps, ebelow as.length q.1 = true ∧ ebelow as.length q.2 = true ∧ ∀ x, (x - evx q.1 (envOf as)).toNat < (evx q.2 (envOf as)).toNat → ¬ Area.has b x
  | [], aps, h, _ => by
    cases h
    exact fun _ h => absurd h List.not_mem_nil
  | (i, s) :: t, aps, h, h0 => by
    unfold apE at h
    split at h
    · rename_i hw
      split at h
      · rename_i l r hl hr
        cases h
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [List.getElem?_map] at hw
          obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 hw
          cases v with
          | w v => cases h2
          | x v =>
            obtain ⟨h3, h4⟩ := len_ok hl
            refine ⟨decide_eq_true (List.getElem?_eq_some_iff.1 h1).1, h3, fun x hx => h0 _ List.mem_cons_self v h1 x ?_⟩
            have h5 : evx (.var .x i) (envOf as) = v := var_ev as i h1
            dsimp only at hx
            rw [h5, h4, BitVec.toNat_ofNat] at hx
            exact Nat.lt_of_lt_of_le hx (Nat.mod_le _ _)
        · exact ap_ok hr (fun q hq => h0 q (List.mem_cons_of_mem _ hq)) q hq
      · cases h
    · cases h

theorem roomOf_len (ws : List Width) (size : Size) : (roomOf ws size).length = ws.length := by
  unfold roomOf
  split
  · rw [List.length_map, List.length_zipIdx]
  · rw [List.length_map]

theorem twice {as : List Val} {rs : List Rng} (h : rs.length = as.length) (hi : inside as rs = true) : meets (as ++ as) (pairs (as.map Val.wd) rs) = true := by
  unfold meets pairs
  rw [Bool.and_eq_true]
  refine ⟨inside_append h.symm hi hi, ?_⟩
  unfold held
  rw [List.all_eq_true]
  have same {i : Nat} (hi : i < as.length) : envOf (as ++ as) (as.length + i) = envOf (as ++ as) i := by
    unfold envOf
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), List.getElem?_append_left hi, Nat.add_sub_cancel_left]
  have less {w : Width} {i : Nat} (hm : (w, i) ∈ (as.map Val.wd).zipIdx) : i < as.length := by
    have := List.mem_zipIdx hm
    rw [List.length_map] at this
    omega
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · unfold Lent.twin at hf
    rw [List.mem_map] at hf
    obtain ⟨⟨w, i⟩, hm, rfl⟩ := hf
    have e2 : nat .x ((⟨0, [(i, 1), ((as.map Val.wd).length + i, minus1)]⟩ : Lin).val fun i => (envOf (as ++ as) i).at64) = 0 := by
      rw [List.length_map]
      simp only [Lin.val, vals, same (less hm), minus1_mul]
      simp only [nat, of64, BitVec.one_mul, BitVec.add_zero, BitVec.zero_add]
      rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
      rfl
    simp only [e2, Nat.le_refl, decide_true, Bool.and_self]
  · rw [List.mem_map] at hf
    obtain ⟨⟨w, i⟩, hm, rfl⟩ := hf
    have e2 : nat .x ((⟨0, [(i, minus1), ((as.map Val.wd).length + i, 1)]⟩ : Lin).val fun i => (envOf (as ++ as) i).at64) = 0 := by
      rw [List.length_map]
      simp only [Lin.val, vals, same (less hm), minus1_mul]
      simp only [nat, of64, BitVec.one_mul, BitVec.add_zero, BitVec.zero_add]
      rw [BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.sub_self]
      rfl
    simp only [e2, Nat.le_refl, decide_true, Bool.and_self]

theorem fills {rw : Width} {ws : List Width} {bs : List Blk} {at_ : Nat} {size : Size} {to : List Nat} {c : Cfg} {ap : List (Nat × Size)} {hint : List (Nat × Nat)} {tos : List Aid} {near : List (Nat × E)}
    (h : ok ws bs at_ size to c ap hint tos near = true) : Fills rw ws bs at_ size ap := by
  intro as hw hs a ha hap k M ans
  unfold ok at h
  split at h
  · rename_i len aps hlen haps
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, h5⟩ := h
    subst hw
    obtain ⟨h6, h7⟩ := len_ok hlen
    have hi := (List.getElem?_eq_some_iff.1 ha).1
    have hp : Set_ ⟨as.map Val.wd, at_, len, to, aps, hint, near⟩ as (a, size.ev noMem noMem (as.map .val) 0) := by
      refine ⟨rfl, hi, ?_, h6, h7, hs, ap_ok haps hap⟩
      show (envOf as at_).at64 = a
      unfold envOf
      rw [List.getD_eq_getElem?_getD, ha]
      rfl
    refine runs_ok (rw := rw) hp (List.isEmpty_iff.1 h1) h2 h5 k 0 as noMem M ans [] _ noMem ?_ fun o ho => by cases ho
    refine first_ok h5 (by rw [h4, List.map_append]) (twice ?_ (room_ok as size hs))
    rw [roomOf_len, List.length_map]
  · cases h

end A64Safe.Fill

#print axioms A64Safe.Fill.fills
