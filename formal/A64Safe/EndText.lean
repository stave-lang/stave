import A64Safe.Lent
import A64Safe.EndPart
import A64Safe.KnowEnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Ends

open A64 A64Run A64Safe.Lent

structure Plan where
  p : Lent.Plan
  txt : List Nat := []
  far : Bool := false
  rel : List (Nat × Nat × E × E) := []
  same : List (Nat × E) := []
  deriving DecidableEq, Repr

def at_ (q : Plan) (pc : Nat) : Nat := (q.p.hint.lookup pc).getD 0

abbrev Less := Nat × E × E

def relOf (q : Plan) (h : Nat) : List Less := q.rel.filterMap fun r => if r.1 == h then some r.2 else none

def plug (as : List (Width × E)) : E → Option E
  | .lit n => some (.lit n)
  | .var .x i => match as[i]? with
    | some (.x, e) => some e
    | some (.w, e) => some (.low e)
    | none => none
  | .bin o a b => match plug as a, plug as b with
    | some a, some b => some (.bin o a b)
    | _, _ => none
  | _ => none

def jumpQ (as : List (Width × E)) : List Less → Q → Q
  | [], k => k
  | (pc, a, b) :: t, k => match plug as a, plug as b with
    | some a, some b => .ite (.cmp .ult .x a b) (jumpQ as t k) (lack pc)
    | _, _ => lack pc

def onQ (c : Cnd) (k : Q) : Q := .ite c k (.ret (.lit 0))

def nextQ (a b : E) (k : Q) : Q := onQ (.cmp .ule .x (.bin .add a (.lit 1)) b) (onQ (.cmp .ule .x a (.bin .sub b (.lit 1))) k)

def headQ : List Less → Q → Q
  | [], k => k
  | (_, a, b) :: t, k => onQ (.cmp .ult .x a b) (nextQ a b (headQ t k))

def Below (ρ : Env) (l : List Less) : Prop := ∀ r, r ∈ l → (r.2.1.ev ρ .x).toNat < (r.2.2.ev ρ .x).toNat

def lastQ (d e : E) (w : Width) (n : Nat) (k : Q) : Q :=
  .ite (.cmp .ult .x d (.bin .sub e (.lit 1)))
    (nextQ d (.bin .sub e (.lit 1)) (onQ (.cmp .ult .x (.bin .add d (.lit 1)) e) k)) (.ite (.cmp .eq w (.var w n) (.lit 0)) k (.ret (.lit 0)))

def zeroQ (q : Plan) (pc : Nat) (mw : MemWidth) (w : Width) (n : Nat) (a : E) (k : Q) : Q :=
  match q.txt.contains (at_ q pc), mw, q.p.B[at_ q pc]? with
  | true, .b, some b => match q.same.lookup pc with
    | some d => .ite (.cmp .eq .x (.bin .sub a b.1) d) (lastQ d b.2 w n k) (lack pc)
    | none => lastQ (.bin .sub a b.1) b.2 w n k
  | _, _, _ => k

def loadQ (q : Plan) (pc : Nat) (l : Pull) (w : Width) (a : E) (n : Nat) (k : Q) : Q :=
  within q.p.B q.p.hint pc l.mw.bytes a (.callT w 0 [] (All.fit l w n (zeroQ q pc l.mw w n a k)))

def gapQ (b : E × E) (pc nb : Nat) (a : E) (k : Q) : Q :=
  .ite (.cmp .ule .x (.lit nb) (.bin .sub (.bin .sub b.2 (.lit 1)) (.bin .sub a b.1))) k (lack pc)

def keepQ (q : Plan) (pc nb : Nat) (a : E) (k : Q) : Q :=
  match q.txt.contains (at_ q pc), q.p.B[at_ q pc]? with
  | true, some b => gapQ b pc nb a k
  | true, none => lack pc
  | false, _ => k

def storeQ (q : Plan) (pc nb : Nat) (a : E) (k : Q) : Q :=
  match q.far || q.txt.all (· == at_ q pc) with
  | true => within q.p.B q.p.hint pc nb a (keepQ q pc nb a k)
  | false => lack pc

def pull (q : Plan) (own : Bool) (l : Pull) (w : Width) (as : List (Width × E)) (n : Nat) (k : Q) : Q :=
  match own, as with
  | true, _ => .callT w 0 [] k
  | false, (.x, a) :: _ => loadQ q (askedPc as) l w (up q.p.ws.length a) n k
  | false, _ => lack 0

def body (q : Plan) : Prog → Nat → Nat → Q
  | .ret _, _, _ => .ret (.lit 0)
  | .bind w (.val e) k, n, f => .bind w (.val (up q.p.ws.length e)) (body q k (n + 1) f)
  | .bind w (.sel c a b) k, n, 0 => .bind w (.sel (upC q.p.ws.length c) (up q.p.ws.length a) (up q.p.ws.length b)) (body q k (n + 1) 0)
  | .bind w (.sel c a b) k, n, f + 1 =>
    .ite (upC q.p.ws.length c) (.bind w (.val (up q.p.ws.length a)) (body q k (n + 1) f)) (.bind w (.val (up q.p.ws.length b)) (body q k (n + 1) f))
  | .ite c t e, n, f => .ite (upC q.p.ws.length c) (body q t n f) (body q e n f)
  | .jump h as, _, _ => jumpQ (ghosts q.p.ws ++ as.map fun x => (x.1, up q.p.ws.length x.2)) (relOf q h) (.jump h (ghosts q.p.ws ++ as.map fun x => (x.1, up q.p.ws.length x.2)))
  | .callT w _ _ k, n, f => .callT w 0 [] (body q k (n + 1) f)
  | .callP w g as k, n, f => pull q (Nat.blt g outBase) (pullOf w (g - outBase)) w as n (body q k (n + 1) f)
  | .load w _ k, n, f => .callT w 0 [] (body q k (n + 1) f)
  | .store _ _ _ _ k, n, f => body q k n f
  | .loadN h _ k, n, f => .callT .w 0 [] (All.fit (bitsOf h) .w n (body q k (n + 1) f))
  | .storeN _ _ _ _ k, n, f => body q k n f

def askQ (q : Plan) (pc : Nat) (k : Q) : Q :=
  match q.txt with
  | [] => .callT .x 0 [] (.callT .x 0 [] k)
  | _ => lack pc

def moves (q : Plan) (K : Nat → Q) : List Move → Nat → Q
  | [], n => K n
  | .bind w r :: t, n => .bind w (upR q.p.ws.length r) (moves q K t (n + 1))
  | .load pc l a :: t, n => loadQ q pc l l.wd (up q.p.ws.length a) n (moves q K t (n + 1))
  | .store pc mw a _ _ :: t, n => storeQ q pc mw.bytes (up q.p.ws.length a) (moves q K t n)
  | .ask pc _ :: t, n => askQ q pc (moves q K t (n + 2))
  | .fop w _ _ :: t, n => .callT w 0 [] (moves q K t (n + 1))
  | .deal pc _ _ _ _ :: _, _ => lack pc
  | .live pc _ :: _, _ => lack pc
  | .free :: t, n => .callT .x 0 [] (moves q K t (n + 1))

def quest (q : Plan) (h : Nat) (b : Blk) (n : Nat) : Q := headQ (relOf q h) (moves q (fun n => body q b.body n q.p.cut) b.moves n)

def quests (q : Plan) (bs : List Blk) (c : Cfg) : List Q := (List.range c.ps.length).map fun h => quest q h (blockAt bs h) (c.ps.getD h []).length

def ok (q : Plan) (bs : List Blk) (c : Cfg) (rs : List Rng) : Bool :=
  c.sk.isEmpty && c.cut == 0 && (relOf q 0).isEmpty && decide (rs.length = q.p.ws.length) && q.p.B.all (fun b => ebelow q.p.ws.length b.1 && ebelow q.p.ws.length b.2) &&
    decide (c.ps[0]? = some (q.p.ws ++ q.p.ws)) && passes c (quests q bs c) (first q.p rs)

def texts (txt : List Nat) (X : Bufs) : Zeros := txt.map fun t => X.getD t (0#64, 0)

def FarFrom (b : BitVec 64 × Nat) : Bufs → Prop
  | [] => True
  | c :: t => (0 < b.2 → 0 < c.2 → b.2 ≤ (c.1 - b.1).toNat ∧ c.2 ≤ (b.1 - c.1).toNat) ∧ FarFrom b t

def Pairs : Bufs → Prop
  | [] => True
  | b :: t => FarFrom b t ∧ Pairs t

def Pos : Zeros → Prop
  | [] => True
  | z :: t => 0 < z.2 ∧ Pos t

theorem far_nil {b : BitVec 64 × Nat} : FarFrom b [] := True.intro

theorem far_cons {b c : BitVec 64 × Nat} {t : Bufs} (h : 0 < b.2 → 0 < c.2 → b.2 ≤ (c.1 - b.1).toNat ∧ c.2 ≤ (b.1 - c.1).toNat) (r : FarFrom b t) : FarFrom b (c :: t) := ⟨h, r⟩

theorem pairs_nil : Pairs [] := True.intro

theorem pairs_cons {b : BitVec 64 × Nat} {t : Bufs} (h : FarFrom b t) (r : Pairs t) : Pairs (b :: t) := ⟨h, r⟩

theorem pos_nil : Pos [] := True.intro

theorem pos_cons {a : BitVec 64} {n : Nat} {t : Zeros} (h : 0 < n) (r : Pos t) : Pos ((a, n) :: t) := ⟨h, r⟩

theorem far_at {b c : BitVec 64 × Nat} : ∀ {t : Bufs}, FarFrom b t → c ∈ t → 0 < b.2 → 0 < c.2 → b.2 ≤ (c.1 - b.1).toNat ∧ c.2 ≤ (b.1 - c.1).toNat
  | [], _, h => by cases h
  | d :: t, h, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact far_at h.2 hc

theorem pairs_at : ∀ {X : Bufs} {i j : Nat} {b c : BitVec 64 × Nat}, Pairs X → i ≠ j → X[i]? = some b → X[j]? = some c → 0 < b.2 → 0 < c.2 →
    b.2 ≤ (c.1 - b.1).toNat ∧ c.2 ≤ (b.1 - c.1).toNat
  | [], i, _, _, _, _, _, hi, _, _, _ => by simp at hi
  | d :: t, 0, 0, _, _, _, hn, _, _, _, _ => absurd rfl hn
  | d :: t, 0, j + 1, b, c, h, _, hi, hj, h1, h2 => by
    rw [List.getElem?_cons_zero] at hi
    rw [List.getElem?_cons_succ] at hj
    cases hi
    exact far_at h.1 (List.mem_of_getElem? hj) h1 h2
  | d :: t, i + 1, 0, b, c, h, _, hi, hj, h1, h2 => by
    rw [List.getElem?_cons_succ] at hi
    rw [List.getElem?_cons_zero] at hj
    cases hj
    exact (far_at h.1 (List.mem_of_getElem? hi) h2 h1).symm
  | d :: t, i + 1, j + 1, b, c, h, hn, hi, hj, h1, h2 => by
    rw [List.getElem?_cons_succ] at hi hj
    exact pairs_at h.2 (fun e => hn (by rw [e])) hi hj h1 h2

theorem pos_at : ∀ {Z : Zeros} {z : BitVec 64 × Nat}, Pos Z → z ∈ Z → 0 < z.2
  | [], _, _, h => by cases h
  | _ :: _, _, h, hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h.1
    · exact pos_at h.2 hz

theorem zeroEq_at {a : BitVec 64} {w : Nat} {v : BitVec w} : ∀ {Z : Zeros} {z : BitVec 64 × Nat}, ZeroEq a v Z → z ∈ Z → (a - z.1).toNat + 1 = z.2 → v = 0#w
  | [], _, _, h => by cases h
  | _ :: _, _, h, hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h.1
    · exact zeroEq_at h.2 hz

theorem offZero_all {n : Nat} {a : BitVec 64} : ∀ {Z : Zeros}, (∀ z, z ∈ Z → 0 < z.2 → n ≤ (z.1 + BitVec.ofNat 64 (z.2 - 1) - a).toNat) → OffZero n a Z
  | [], _ => True.intro
  | z :: _, h => ⟨h z List.mem_cons_self, offZero_all fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem texts_at {txt : List Nat} {X : Bufs} {t : Nat} {b : BitVec 64 × Nat} (ht : t ∈ txt) (hb : X[t]? = some b) : b ∈ texts txt X :=
  List.mem_map.2 ⟨t, ht, by rw [List.getD_eq_getElem?_getD, hb]; rfl⟩

theorem last_far {a p q : BitVec 64} {n m k : Nat} (h1 : (a - p).toNat + k ≤ n) (h2 : n ≤ (q - p).toNat) (h3 : m ≤ (p - q).toNat) (h0 : 0 < m) :
    k ≤ (q + BitVec.ofNat 64 (m - 1) - a).toNat := by
  have hm : m < 2 ^ 64 := Nat.lt_of_le_of_lt h3 (p - q).isLt
  have e : (BitVec.ofNat 64 (m - 1)).toNat = m - 1 := by rw [BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 64 (m - 1) = z at e ⊢
  bv_omega

abbrev room (p : BitVec 64) (n : Nat) (a : BitVec 64) : Nat := (p + BitVec.ofNat 64 (n - 1) - a).toNat

theorem last_near {a p l : BitVec 64} {k : Nat} (h1 : (a - p).toNat + k ≤ l.toNat) (hk : 0 < k) (h2 : k ≤ (l - 1#64 - (a - p)).toNat) :
    k ≤ (p + BitVec.ofNat 64 (l.toNat - 1) - a).toNat := by
  have e : BitVec.ofNat 64 (l.toNat - 1) = l - 1#64 := by
    apply BitVec.eq_of_toNat_eq
    have := l.isLt
    rw [BitVec.toNat_ofNat]
    bv_omega
  rw [e]
  bv_omega

variable {args : List Val} {ρ ρ' : Env} {c : Cfg} {src : Rank} {A : Abs} {n : Nat} {m : Mem}

theorem within_at {p : Lent.Plan} {pc nb : Nat} {a : E} {k : Q} (hs : c.sk = []) (hb : p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true)
    (hl : Lift args ρ ρ') (hn : nb ≤ 8) (h : go c src A n (within p.B p.hint pc nb (up args.length a) k) = true) (hg : Good n A ρ' m) :
    ∃ b, p.B[(p.hint.lookup pc).getD 0]? = some b ∧ (a.ev ρ .x - b.1.ev (envOf args) .x).toNat + nb ≤ (b.2.ev (envOf args) .x).toNat ∧
      ebelow n (up args.length a) = true ∧ ebelow n b.1 = true ∧ ebelow n b.2 = true ∧ ∃ A', go c src A' n k = true ∧ Good n A' ρ' m := by
  unfold within at h
  split at h
  · rename_i b hB
    have hm := List.mem_of_getElem? hB
    have hbb := List.all_eq_true.1 hb b hm
    rw [Bool.and_eq_true] at hbb
    have ag : Agree args.length ρ' (envOf args) := hl.1
    have e1 := ev_agree ag b.1 hbb.1 .x
    have e2 := ev_agree ag b.2 hbb.2 .x
    simp only [go, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases hc : (Cnd.cmp .ule .x (.lit nb) b.2).ev ρ' with
    | false =>
      obtain ⟨A', h4, _⟩ := hg.grasp (M := c.M) h1 hc
      rw [h4] at h3
      exact absurd h3 (lack_yes hs pc)
    | true =>
      obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) h1 hc
      rw [h4] at h2
      simp only [Bool.and_eq_true] at h2
      obtain ⟨h5, h6, h7⟩ := h2
      cases hd : (Cnd.cmp .ule .x (.bin .sub (up args.length a) b.1) (.bin .sub b.2 (.lit nb))).ev ρ' with
      | false =>
        obtain ⟨A2, h8, _⟩ := hg'.grasp (M := c.M) h5 hd
        rw [h8] at h7
        exact absurd h7 (lack_yes hs pc)
      | true =>
        obtain ⟨A2, h8, hg2⟩ := hg'.grasp (M := c.M) h5 hd
        rw [h8] at h6
        have hbl := h5
        simp only [cbelow, ebelow, Bool.and_eq_true] at hbl
        refine ⟨b, hB, ?_, hbl.1.1, hbl.1.2, hbl.2.1, A2, h6, hg2⟩
        have hc := (cnd_iff _ _).2 hc
        have hd := (cnd_iff _ _).2 hd
        simp only [CndP, E.ev, evBin, hl.up, e1, e2] at hc hd
        have hn' : (BitVec.ofNat Width.x.bits nb).toNat = nb := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn (by decide))
        rw [hn'] at hc
        have hs2 : (b.2.ev (envOf args) .x - BitVec.ofNat Width.x.bits nb).toNat = (b.2.ev (envOf args) .x).toNat - nb := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [hn']; exact hc)), hn']
        rw [hs2] at hd
        have hd : (a.ev ρ .x - b.1.ev (envOf args) .x).toNat ≤ (b.2.ev (envOf args) .x).toNat - nb := hd
        have hc : nb ≤ (b.2.ev (envOf args) .x).toNat := hc
        omega
  · rw [lack_no hs] at h; cases h

theorem plug_ok (as : List (Width × E)) : ∀ {e e' : E}, plug as e = some e' → e'.ev ρ .x = e.ev (envOf (argVals ρ as)) .x := by
  have key : ∀ {i : Nat} {p : Width × E}, as[i]? = some p → envOf (argVals ρ as) i = Val.mk p.1 (p.2.ev ρ p.1) := by
    intro i p h
    unfold envOf argVals
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rfl
  intro e
  induction e with
  | lit n =>
    intro e' h
    unfold plug at h
    cases h
    rfl
  | var w i =>
    intro e' h
    unfold plug at h
    split at h
    · rename_i h1; cases h1
    · rename_i h1
      cases h1
      split at h
      · rename_i e h2
        cases h
        show _ = of64 .x (envOf (argVals ρ as) i).at64
        rw [key h2]; rfl
      · rename_i e h2
        cases h
        show _ = of64 .x (envOf (argVals ρ as) i).at64
        rw [key h2]; rfl
      · cases h
    · rename_i h1; cases h1
    · cases h
  | bin o a b iha ihb =>
    intro e' h
    unfold plug at h
    split at h
    · cases h
      show evBin o _ _ = evBin o _ _
      rename_i ha hb
      rw [iha ha, ihb hb]
    · cases h
  | _ => intro e' h; cases h

theorem jumpQ_ok {as : List (Width × E)} {k : Q} (hs : c.sk = []) (l : List Less) : ∀ {A : Abs}, go c src A n (jumpQ as l k) = true → Good n A ρ m →
    ∃ A', go c src A' n k = true ∧ Good n A' ρ m ∧ Below (envOf (argVals ρ as)) l := by
  induction l with
  | nil => exact fun h hg => ⟨_, h, hg, fun _ h => by cases h⟩
  | cons r t ih =>
    obtain ⟨pc, a, b⟩ := r
    intro A h hg
    unfold jumpQ at h
    split at h
    · rename_i a' b' h1 h2
      rw [go, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨g1, g2, g3⟩ := h
      cases hc : (Cnd.cmp .ult .x a' b').ev ρ with
      | false =>
        obtain ⟨A', h4, _⟩ := hg.grasp (M := c.M) g1 hc
        rw [h4] at g3
        exact absurd g3 (lack_yes hs pc)
      | true =>
        obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) g1 hc
        rw [h4] at g2
        obtain ⟨A2, h5, h6, h7⟩ := ih g2 hg'
        refine ⟨A2, h5, h6, fun r hr => ?_⟩
        rcases List.mem_cons.1 hr with rfl | hr
        · have hc := (cnd_iff _ _).2 hc
          simp only [CndP] at hc
          rw [plug_ok as h1, plug_ok as h2] at hc
          exact hc
        · exact h7 r hr
    · exact absurd h (lack_yes hs pc)

theorem onQ_ok {g : Cnd} {k : Q} (h : go c src A n (onQ g k) = true) (hg : Good n A ρ m) (hc : g.ev ρ = true) : ∃ A', go c src A' n k = true ∧ Good n A' ρ m := by
  unfold onQ at h
  rw [go, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨g1, g2, _⟩ := h
  obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) g1 hc
  rw [h4] at g2
  exact ⟨A', g2, hg'⟩

theorem next_le {u v : BitVec 64} (h : u.toNat < v.toNat) : (u + 1#64).toNat ≤ v.toNat := by bv_omega

theorem next_pre {u v : BitVec 64} (h : u.toNat < v.toNat) : u.toNat ≤ (v - 1#64).toNat := by bv_omega

theorem next_lt {u l : BitVec 64} (h : u.toNat < (l - 1#64).toNat) (h2 : u.toNat + 1 ≤ l.toNat) : (u + 1#64).toNat < l.toNat := by bv_omega

theorem nextQ_ok {a b : E} {k : Q} (h : go c src A n (nextQ a b k) = true) (hg : Good n A ρ m) (hc : (a.ev ρ .x).toNat < (b.ev ρ .x).toNat) :
    ∃ A', go c src A' n k = true ∧ Good n A' ρ m := by
  unfold nextQ at h
  obtain ⟨A1, h1, hg1⟩ := onQ_ok h hg ((cnd_iff _ _).1 (next_le hc))
  exact onQ_ok h1 hg1 ((cnd_iff _ _).1 (next_pre hc))

theorem headQ_ok {k : Q} (l : List Less) : ∀ {A : Abs}, go c src A n (headQ l k) = true → Good n A ρ m → Below ρ l → ∃ A', go c src A' n k = true ∧ Good n A' ρ m := by
  induction l with
  | nil => exact fun h hg _ => ⟨_, h, hg⟩
  | cons r t ih =>
    obtain ⟨pc, a, b⟩ := r
    intro A h hg hl
    unfold headQ at h
    have hc := hl _ List.mem_cons_self
    obtain ⟨A1, h1, hg1⟩ := onQ_ok h hg ((cnd_iff _ _).1 hc)
    obtain ⟨A2, h2, hg2⟩ := nextQ_ok h1 hg1 hc
    exact ih h2 hg2 fun r hr => hl r (List.mem_cons_of_mem _ hr)

theorem bufs_get {B : Lens} {j : Nat} {b : E × E} (h : B[j]? = some b) : (bufs B args)[j]? = some (b.1.ev (envOf args) .x, (b.2.ev (envOf args) .x).toNat) := by
  unfold bufs
  rw [List.getElem?_map, h]
  rfl

theorem last_ok {d e : E} {w : Width} {k : Q} {v : BitVec w.bits} {x p l : BitVec 64}
    (h : go c src A (n + 1) (lastQ d e w n k) = true) (hg : Good (n + 1) A (ρ'.set n (Val.mk w v)) m)
    (h1 : d.ev (ρ'.set n (Val.mk w v)) .x = x - p) (h2 : e.ev (ρ'.set n (Val.mk w v)) .x = l)
    (hi : (x - p).toNat + 1 ≤ l.toNat) (hz : (x - p).toNat + 1 = l.toNat → v = 0#w.bits) :
    ∃ A', go c src A' (n + 1) k = true ∧ Good (n + 1) A' (ρ'.set n (Val.mk w v)) m := by
  unfold lastQ at h
  rw [go, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨g1, g2, g3⟩ := h
  cases hc : (Cnd.cmp .ult .x d (.bin .sub e (.lit 1))).ev (ρ'.set n (Val.mk w v)) with
  | true =>
    obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) g1 hc
    rw [h4] at g2
    have hc := (cnd_iff _ _).2 hc
    obtain ⟨A2, h5, hg2⟩ := nextQ_ok g2 hg' hc
    refine onQ_ok h5 hg2 ((cnd_iff _ _).1 ?_)
    simp only [CndP, E.ev, evBin, h1, h2] at hc ⊢
    exact next_lt hc hi
  | false =>
    obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) g1 hc
    rw [h4] at g3
    dsimp only at g3
    rw [go, Bool.and_eq_true, Bool.and_eq_true] at g3
    obtain ⟨k1, k2, _⟩ := g3
    have hc := cnd_not _ _ hc
    simp only [CndP, E.ev, evBin, h1, h2] at hc
    have hv : v = 0#w.bits := hz (by
      have hc : ¬ (x - p).toNat < (l - BitVec.ofNat 64 1).toNat := hc
      bv_omega)
    have e : (Cnd.cmp .eq w (.var w n) (.lit 0)).ev (ρ'.set n (Val.mk w v)) = true := (cnd_iff _ _).1 (by
      show (E.var w n).ev _ w = (E.lit 0).ev _ w
      rw [All.var_set, hv]
      rfl)
    obtain ⟨A2, h5, hg2⟩ := hg'.grasp (M := c.M) k1 e
    rw [h5] at k2
    exact ⟨A2, k2, hg2⟩

theorem zeroP_of {Z : Zeros} {l : Pull} {a : BitVec 64} {w : Nat} {v : BitVec w} {K : Prop} (h : (l.mw = .b → ZeroEq a v Z) → K) : LoadZeroP Z l a v K := by
  unfold LoadZeroP
  split
  · exact h fun _ => True.intro
  · exact fun hz => h fun _ => hz
  · rename_i h1
    exact h fun h2 => (h1 h2).elim

theorem storeP_of {Z : Zeros} {k : Nat} {a : BitVec 64} {K : Prop} (h : OffZero k a Z) (hK : K) : StoreZeroP Z k a K := by
  unfold StoreZeroP
  split
  · exact hK
  · exact ⟨h, hK⟩

theorem load_ok {q : Plan} {pc : Nat} {l : Pull} {w : Width} {a : E} {k : Q} {K : BitVec w.bits → Prop} (hs : c.sk = [])
    (hb : q.p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true) (hl : Lift args ρ ρ')
    (h : go c src A n (loadQ q pc l w (up args.length a) n k) = true) (hg : Good n A ρ' m)
    (hk : ∀ v A', go c src A' (n + 1) k = true → Good (n + 1) A' (ρ'.set n (Val.mk w v)) m → K v) :
    InBufs l.mw.bytes (a.ev ρ .x) (bufs q.p.B args) ∧ ∀ v : BitVec w.bits, LoadFieldP [] l (a.ev ρ .x) v
      (FitsP l v.toNat (LoadZeroP (texts q.txt (bufs q.p.B args)) l (a.ev ρ .x) v (K v))) := by
  obtain ⟨b, hB, h1, e1, e2, e3, A1, h2, h3⟩ := within_at hs hb hl (bytes_le _) h hg
  have hm := List.mem_of_getElem? hB
  refine ⟨in_bufs (List.mem_map_of_mem hm) h1, fun v => ?_⟩
  show FitsP _ _ _
  refine fits fun hv => zeroP_of fun hz => ?_
  obtain ⟨A2, h4, h5⟩ := free_ok h2 h3 v
  obtain ⟨A3, h6, h7⟩ := fit_ok h4 h5 hv
  unfold zeroQ at h6
  split at h6
  · rename_i b' ht hmw hB'
    have e : b' = b := Option.some.inj (hB'.symm.trans hB)
    subst e
    have ag : Agree n (ρ'.set n (Val.mk w v)) ρ' := Agree.put _ _ _
    have hbb := List.all_eq_true.1 hb b' hm
    rw [Bool.and_eq_true] at hbb
    rw [hmw] at h1
    have hd : (E.bin .sub (up args.length a) b'.1).ev (ρ'.set n (Val.mk w v)) .x = a.ev ρ .x - b'.1.ev (envOf args) .x := by
      simp only [E.ev, evBin]
      rw [(ev_agree ag _ e1 .x).trans (hl.up a .x), (ev_agree ag _ e2 .x).trans (ev_agree hl.1 _ hbb.1 .x)]
    have fin {d : E} {A3 : Abs} (h6 : go c src A3 (n + 1) (lastQ d b'.2 w n k) = true) (h7 : Good (n + 1) A3 (ρ'.set n (Val.mk w v)) m)
        (hd : d.ev (ρ'.set n (Val.mk w v)) .x = a.ev ρ .x - b'.1.ev (envOf args) .x) : K v := by
      obtain ⟨A4, h8, h9⟩ := last_ok h6 h7 hd ((ev_agree ag _ e3 .x).trans (ev_agree hl.1 _ hbb.2 .x)) h1
        fun he => zeroEq_at (hz hmw) (texts_at (List.contains_iff_mem.1 ht) (bufs_get hB)) he
      exact hk v A4 h8 h9
    split at h6
    · rename_i d _
      rw [go, Bool.and_eq_true, Bool.and_eq_true] at h6
      obtain ⟨g1, g2, g3⟩ := h6
      cases hc : (Cnd.cmp .eq .x (.bin .sub (up args.length a) b'.1) d).ev (ρ'.set n (Val.mk w v)) with
      | false =>
        obtain ⟨A4, h8, _⟩ := h7.grasp (M := c.M) g1 hc
        rw [h8] at g3
        exact absurd g3 (lack_yes hs pc)
      | true =>
        obtain ⟨A4, h8, h9⟩ := h7.grasp (M := c.M) g1 hc
        rw [h8] at g2
        have hc : (E.bin .sub (up args.length a) b'.1).ev _ .x = d.ev _ .x := (cnd_iff _ _).2 hc
        exact fin g2 h9 (hc.symm.trans hd)
    · exact fin h6 h7 hd
  · exact hk v A3 h6 h7

theorem store_ok {q : Plan} {pc : Nat} {mw : MemWidth} {a : E} {k : Q} {K : Prop} (hs : c.sk = [])
    (hb : q.p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true) (hl : Lift args ρ ρ')
    (hF : q.far = true → Pairs (bufs q.p.B args)) (h : go c src A n (storeQ q pc mw.bytes (up args.length a) k) = true) (hg : Good n A ρ' m)
    (hk : ∀ A', go c src A' n k = true → Good n A' ρ' m → K) :
    InBufs mw.bytes (a.ev ρ .x) (bufs q.p.B args) ∧ StoreFieldP [] mw (a.ev ρ .x) (StoreZeroP (texts q.txt (bufs q.p.B args)) mw.bytes (a.ev ρ .x) K) := by
  unfold storeQ at h
  split at h
  · rename_i hfar
    obtain ⟨b, hB, h1, e1, e2, e3, A1, h2, h3⟩ := within_at hs hb hl (bytes_le _) h hg
    have hm := List.mem_of_getElem? hB
    have hpos : 0 < mw.bytes := by cases mw <;> decide
    refine ⟨in_bufs (List.mem_map_of_mem hm) h1, ?_⟩
    have others : ∀ t, t ∈ q.txt → t ≠ at_ q pc → 0 < ((bufs q.p.B args).getD t (0#64, 0)).2 →
        mw.bytes ≤ room ((bufs q.p.B args).getD t (0#64, 0)).1 ((bufs q.p.B args).getD t (0#64, 0)).2 (a.ev ρ .x) := by
      intro t ht hn h0
      rcases Bool.or_eq_true_iff.1 hfar with hf | hf
      · rw [List.getD_eq_getElem?_getD] at h0 ⊢
        cases hB2 : (bufs q.p.B args)[t]? with
        | none => rw [hB2] at h0; exact absurd h0 (Nat.lt_irrefl _)
        | some d =>
          rw [hB2] at h0
          have h4 := pairs_at (hF hf) (fun e => hn e.symm) (bufs_get hB) hB2 (by show 0 < (b.2.ev (envOf args) .x).toNat; omega) h0
          exact last_far h1 h4.1 h4.2 h0
      · exact absurd (beq_iff_eq.1 (List.all_eq_true.1 hf t ht)) hn
    have key : (∀ t, t ∈ q.txt → t = at_ q pc → mw.bytes ≤ room (b.1.ev (envOf args) .x) (b.2.ev (envOf args) .x).toNat (a.ev ρ .x)) → K →
        StoreFieldP [] mw (a.ev ρ .x) (StoreZeroP (texts q.txt (bufs q.p.B args)) mw.bytes (a.ev ρ .x) K) := by
      intro hx hK
      refine storeP_of (offZero_all fun z hz h0 => ?_) hK
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
      by_cases he : t = at_ q pc
      · have h5 := hx t ht he
        have h6 : (bufs q.p.B args).getD t (0#64, 0) = (b.1.ev (envOf args) .x, (b.2.ev (envOf args) .x).toNat) := by
          rw [List.getD_eq_getElem?_getD, he, show at_ q pc = (q.p.hint.lookup pc).getD 0 from rfl, bufs_get hB]
          rfl
        rw [h6]
        exact h5
      · exact others t ht he h0
    unfold keepQ at h2
    split at h2
    · rename_i b' ht hB'
      have e : b' = b := Option.some.inj (hB'.symm.trans hB)
      subst e
      have hbb := List.all_eq_true.1 hb b' hm
      rw [Bool.and_eq_true] at hbb
      unfold gapQ at h2
      rw [go, Bool.and_eq_true, Bool.and_eq_true] at h2
      obtain ⟨g1, g2, g3⟩ := h2
      cases hc : (Cnd.cmp .ule .x (.lit mw.bytes) (.bin .sub (.bin .sub b'.2 (.lit 1)) (.bin .sub (up args.length a) b'.1))).ev ρ' with
      | false =>
        obtain ⟨A2, h4, _⟩ := h3.grasp (M := c.M) g1 hc
        rw [h4] at g3
        exact absurd g3 (lack_yes hs pc)
      | true =>
        obtain ⟨A2, h4, hg2⟩ := h3.grasp (M := c.M) g1 hc
        rw [h4] at g2
        refine key (fun t _ _ => last_near h1 hpos ?_) (hk A2 g2 hg2)
        have hc := (cnd_iff _ _).2 hc
        simp only [CndP, E.ev, evBin, hl.up, ev_agree hl.1 _ hbb.1 .x, ev_agree hl.1 _ hbb.2 .x] at hc
        have hn' : (BitVec.ofNat Width.x.bits mw.bytes).toNat = mw.bytes := by cases mw <;> rfl
        rw [hn'] at hc
        exact hc
    · exact absurd h2 (lack_yes hs pc)
    · rename_i ht
      refine key (fun t ht1 he => ?_) (hk A1 h2 h3)
      rw [he, ← List.contains_iff_mem, ht] at ht1
      exact absurd ht1 Bool.false_ne_true
  · exact absurd h (lack_yes hs pc)

def Seat (args : List Val) (n0 : Nat) (src : Rank) (R : List Nat) (n : Nat) (ρ ρ' : Env) : Prop := Lift args ρ ρ' ∧ n0 ≤ n + args.length ∧ rk ρ' src = R

theorem Seat.set {n0 : Nat} {R : List Nat} (hr : rankBelow n0 src = true) (h : Seat args n0 src R n ρ ρ') (v : Val) :
    Seat args n0 src R (n + 1) (ρ.set n v) (ρ'.set (n + args.length) v) := by
  refine ⟨h.1.set n v, by have := h.2.1; omega, ?_⟩
  rw [← h.2.2]
  exact rk_agree ((Agree.put (n + args.length) ρ' v).le h.2.1) src hr

def PullZ (B : Bufs) (Z : Zeros) (own : Bool) (l : Pull) (w : Width) (as : List (Width × E)) (ρ : Env) (K : BitVec w.bits → Prop) : Prop :=
  match own, as with
  | true, _ => ∀ v : BitVec w.bits, K v
  | false, (.x, a) :: _ => InBufs l.mw.bytes (a.ev ρ .x) B ∧ ∀ v : BitVec w.bits, LoadFieldP [] l (a.ev ρ .x) v (FitsP l v.toNat (LoadZeroP Z l (a.ev ρ .x) v (K v)))
  | false, _ => False

theorem pull_ok {q : Plan} {own : Bool} {l : Pull} {w : Width} {as : List (Width × E)} {n : Nat} {k : Q} {K : BitVec w.bits → Prop} (hs : c.sk = [])
    (hb : q.p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true) (hlen : q.p.ws.length = args.length) (hl : Lift args ρ ρ')
    (h : go c src A n (pull q own l w as n k) = true) (hg : Good n A ρ' m)
    (hk : ∀ v A', go c src A' (n + 1) k = true → Good (n + 1) A' (ρ'.set n (Val.mk w v)) m → K v) :
    PullZ (bufs q.p.B args) (texts q.txt (bufs q.p.B args)) own l w as ρ K := by
  cases own with
  | true =>
    intro v
    obtain ⟨A', h1, h2⟩ := free_ok h hg v
    exact hk v A' h1 h2
  | false =>
    cases as with
    | nil => exact absurd h (lack_yes hs 0)
    | cons x t =>
      obtain ⟨w', a⟩ := x
      cases w' with
      | w => exact absurd h (lack_yes hs 0)
      | x =>
        have h : go c src A n (loadQ q (askedPc ((.x, a) :: t)) l w (up q.p.ws.length a) n k) = true := h
        rw [hlen] at h
        exact load_ok hs hb hl h hg hk

section

variable {q : Plan} {K : Nat → List Val → Prop} {R : List Nat} {n0 : Nat}

theorem body_ok (hs : c.sk = []) (hw : q.p.ws = args.map Val.wd) (hb : q.p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true)
    (hr : rankBelow n0 src = true) (hK : ∀ h xs, Next c R h (args ++ xs) noMem → Below (envOf (args ++ xs)) (relOf q h) → K h xs) (p : Prog) :
    ∀ (n f : Nat) (A : Abs) (ρ ρ' : Env), Seat args n0 src R n ρ ρ' → go c src A (n + args.length) (body q p (n + args.length) f) = true → Good (n + args.length) A ρ' m → m = noMem →
      BodyP (bufs q.p.B args) K p n ρ [] (texts q.txt (bufs q.p.B args)) := by
  have hlen : q.p.ws.length = args.length := by rw [hw, List.length_map]
  induction p with
  | ret e => intros; trivial
  | bind w r k ih =>
    intro n f A ρ ρ' hl h hg hm
    have go1 {A : Abs} {f : Nat} {r' : Rhs} (h : go c src A (n + args.length) (.bind w r' (body q k (n + args.length + 1) f)) = true) (hg : Good (n + args.length) A ρ' m)
        {v : BitVec w.bits} (e : r'.ev ρ' w = v) : BodyP (bufs q.p.B args) K k (n + 1) (ρ.set n (Val.mk w v)) [] (texts q.txt (bufs q.p.B args)) := by
      simp only [go, Bool.and_eq_true] at h
      have hg2 := hg.bind (M := c.M) h.1 w
      rw [e] at hg2
      have hl2 := hl.set hr (Val.mk w v)
      have e3 : n + args.length + 1 = n + 1 + args.length := by omega
      rw [e3] at h hg2
      exact ih _ _ _ _ _ hl2 h.2 hg2 hm
    unfold BodyP
    intro v
    cases r with
    | val e =>
      intro hv
      unfold body at h
      rw [hlen] at h
      exact go1 h hg (by rw [hv]; exact hl.1.up e w)
    | sel c1 a b =>
      intro h1 h2
      cases f with
      | zero =>
        unfold body at h
        rw [hlen] at h
        refine go1 h hg ?_
        rw [show Rhs.sel (upC args.length c1) (up args.length a) (up args.length b) = upR args.length (.sel c1 a b) from rfl, hl.1.upR]
        show (if c1.ev ρ then a.ev ρ w else b.ev ρ w) = v
        split
        · rename_i hc; exact (h1 ((cnd_iff ρ c1).2 hc)).symm
        · rename_i hc; exact (h2 fun h => hc ((cnd_iff ρ c1).1 h)).symm
      | succ f =>
        unfold body at h
        rw [hlen] at h
        rw [go, Bool.and_eq_true, Bool.and_eq_true] at h
        obtain ⟨g1, g2, g3⟩ := h
        cases hc : c1.ev ρ with
        | true =>
          obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) g1 ((hl.1.upC c1).trans hc)
          rw [h4] at g2
          exact go1 g2 hg' ((hl.1.up a w).trans (h1 ((cnd_iff ρ c1).2 hc)).symm)
        | false =>
          obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) g1 ((hl.1.upC c1).trans hc)
          rw [h4] at g3
          exact go1 g3 hg' ((hl.1.up b w).trans (h2 (cnd_not ρ c1 hc)).symm)
  | ite c1 t e iht ihe =>
    intro n f A ρ ρ' hl h hg hm
    unfold body at h
    rw [hlen] at h
    rw [go, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨g1, g2, g3⟩ := h
    unfold BodyP
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) g1 ((hl.1.upC c1).trans ((cnd_iff ρ c1).1 hc))
      rw [h4] at g2
      exact iht _ _ _ _ _ hl g2 hg' hm
    · have hc : c1.ev ρ = false := by
        cases h : c1.ev ρ with
        | false => rfl
        | true => exact absurd ((cnd_iff ρ c1).2 h) hc
      obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) g1 ((hl.1.upC c1).trans hc)
      rw [h4] at g3
      exact ihe _ _ _ _ _ hl g3 hg' hm
  | jump h as =>
    intro n f A ρ ρ' hl e hg hm
    unfold body at e
    rw [hlen, hw] at e
    obtain ⟨A', e, hg, hr2⟩ := jumpQ_ok hs _ e hg
    have hj := jump_next (R := R) hg hl.2.2 e
    subst hm
    unfold BodyP
    have e2 : argVals ρ' (ghosts (args.map Val.wd) ++ as.map fun q => (q.1, up args.length q.2)) = args ++ argVals ρ as := by
      have e3 := hl.1.ghosts
      have e4 := hl.1.passed as
      unfold argVals at e3 e4 ⊢
      rw [List.map_append, e3, e4]
    rw [e2] at hj hr2
    exact hK _ _ hj hr2
  | callT w g as k ih =>
    intro n f A ρ ρ' hl h hg hm
    unfold body at h
    unfold BodyP
    intro v
    obtain ⟨A', h1, h2⟩ := free_ok h hg v
    rw [show n + args.length + 1 = n + 1 + args.length from by omega] at h1 h2
    exact ih _ _ _ _ _ (hl.set hr _) h1 h2 hm
  | callP w g as k ih =>
    intro n f A ρ ρ' hl h hg hm
    unfold body at h
    unfold BodyP
    have key : PullZ (bufs q.p.B args) (texts q.txt (bufs q.p.B args)) (Nat.blt g outBase) (pullOf w (g - outBase)) w as ρ fun v =>
        BodyP (bufs q.p.B args) K k (n + 1) (ρ.set n (Val.mk w v)) [] (texts q.txt (bufs q.p.B args)) := ?_
    · unfold PullZ at key
      generalize Nat.blt g outBase = own at key ⊢
      cases own with
      | true => exact key
      | false =>
        cases as with
        | nil => exact key
        | cons q t =>
          obtain ⟨w', a⟩ := q
          cases w' <;> exact key
    refine pull_ok hs hb hlen hl.1 h hg fun v A' h1 h2 => ?_
    rw [show n + args.length + 1 = n + 1 + args.length from by omega] at h1 h2
    exact ih _ _ _ _ _ (hl.set hr _) h1 h2 hm
  | load w o k ih =>
    intro n f A ρ ρ' hl h hg hm
    unfold body at h
    unfold BodyP
    intro v
    obtain ⟨A', h1, h2⟩ := free_ok h hg v
    rw [show n + args.length + 1 = n + 1 + args.length from by omega] at h1 h2
    exact ih _ _ _ _ _ (hl.set hr _) h1 h2 hm
  | store w z o v k ih =>
    intro n f A ρ ρ' hl h hg hm
    unfold body at h
    unfold BodyP
    exact ih _ _ _ _ _ hl h hg hm
  | loadN b o k ih =>
    intro n f A ρ ρ' hl h hg hm
    unfold body at h
    unfold BodyP
    intro v hv
    obtain ⟨A1, h1, h2⟩ := free_ok h hg v
    obtain ⟨A2, h3, h4⟩ := fit_ok h1 h2 (l := bitsOf b) (w := .w) (v := v) fun _ => by cases b <;> exact hv
    rw [show n + args.length + 1 = n + 1 + args.length from by omega] at h3 h4
    exact ih _ _ _ _ _ (hl.set hr _) h3 h4 hm
  | storeN b z o v k ih =>
    intro n f A ρ ρ' hl h hg hm
    unfold body at h
    unfold BodyP
    exact ih _ _ _ _ _ hl h hg hm

theorem moves_ok (hs : c.sk = []) (hw : q.p.ws = args.map Val.wd) (hb : q.p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true)
    (hF : q.far = true → Pairs (bufs q.p.B args)) (hr : rankBelow n0 src = true) (hK : ∀ h xs, Next c R h (args ++ xs) noMem → Below (envOf (args ++ xs)) (relOf q h) → K h xs) (p : Prog) (f : Nat) (l : List Move) :
    ∀ (n : Nat) (A : Abs) (ρ ρ' : Env), Seat args n0 src R n ρ ρ' → go c src A (n + args.length) (moves q (fun n => body q p n f) l (n + args.length)) = true → Good (n + args.length) A ρ' noMem →
      MovesP (bufs q.p.B args) (fun n ρ => BodyP (bufs q.p.B args) K p n ρ [] (texts q.txt (bufs q.p.B args))) l n ρ [] (texts q.txt (bufs q.p.B args)) := by
  have hlen : q.p.ws.length = args.length := by rw [hw, List.length_map]
  induction l with
  | nil =>
    intro n A ρ ρ' hl h hg
    unfold MovesP
    exact body_ok hs hw hb hr hK p n f A ρ ρ' hl h hg rfl
  | cons a t ih =>
    intro n A ρ ρ' hl h hg
    have e1 : n + args.length + 1 = n + 1 + args.length := by omega
    have e2 : n + args.length + 2 = n + 2 + args.length := by omega
    cases a with
    | bind w r =>
      unfold moves at h
      rw [hlen] at h
      unfold MovesP
      intro v
      simp only [go, Bool.and_eq_true] at h
      have key : v = r.ev ρ w → MovesP (bufs q.p.B args) (fun n ρ => BodyP (bufs q.p.B args) K p n ρ [] (texts q.txt (bufs q.p.B args))) t (n + 1) (ρ.set n (Val.mk w v)) []
          (texts q.txt (bufs q.p.B args)) := by
        intro hv
        have hg2 := hg.bind (M := c.M) h.1 w
        rw [hl.1.upR, ← hv] at hg2
        rw [e1] at h hg2
        exact ih _ _ _ _ (hl.set hr _) h.2 hg2
      cases r with
      | val e => exact fun hv => key hv
      | sel c1 a b =>
        intro h1 h2
        refine key ?_
        show v = if c1.ev ρ then a.ev ρ w else b.ev ρ w
        split
        · rename_i hc; exact h1 ((cnd_iff ρ c1).2 hc)
        · rename_i hc; exact h2 fun h => hc ((cnd_iff ρ c1).1 h)
    | load pc l a =>
      unfold moves at h
      rw [hlen] at h
      unfold MovesP
      refine load_ok (K := fun v => MovesP (bufs q.p.B args) (fun n ρ => BodyP (bufs q.p.B args) K p n ρ [] (texts q.txt (bufs q.p.B args))) t (n + 1) (ρ.set n (Val.mk l.wd v)) []
        (texts q.txt (bufs q.p.B args))) hs hb hl.1 h hg fun v A' h1 h2 => ?_
      rw [e1] at h1 h2
      exact ih _ _ _ _ (hl.set hr _) h1 h2
    | store pc mw a w v =>
      unfold moves at h
      rw [hlen] at h
      unfold MovesP
      exact store_ok hs hb hl.1 hF h hg fun A' h1 h2 => ih _ _ _ _ hl h1 h2
    | ask pc g =>
      unfold moves askQ at h
      unfold MovesP
      split at h
      · rename_i ht
        rw [ht] at ih ⊢
        intro v d
        obtain ⟨A1, h1, h2⟩ := free_ok h hg v
        obtain ⟨A2, h3, h4⟩ := free_ok h1 h2 d
        rw [e2] at h3
        have hl2 := (hl.set hr (.x v)).set hr (.x d)
        rw [← e1] at hl2
        rw [show n + args.length + 1 + 1 = n + 2 + args.length from by omega] at h4
        exact ih _ _ _ _ hl2 h3 h4
      · exact absurd h (lack_yes hs pc)
    | fop w g as =>
      unfold moves at h
      unfold MovesP
      intro v
      obtain ⟨A1, h1, h2⟩ := free_ok h hg v
      rw [e1] at h1 h2
      exact ih _ _ _ _ (hl.set hr _) h1 h2
    | deal pc g D up as => exact absurd h (lack_yes hs pc)
    | live pc a => exact absurd h (lack_yes hs pc)
    | free =>
      unfold moves at h
      unfold MovesP
      intro v
      obtain ⟨A1, h1, h2⟩ := free_ok h hg v
      rw [e1] at h1 h2
      exact ih _ _ _ _ (hl.set hr _) h1 h2

end

def Keeps (q : Plan) (c : Cfg) (args : List Val) (h : Nat) (xs : List Val) : Prop := Lent.Holds c args h xs ∧ Below (envOf (args ++ xs)) (relOf q h)

def Falls (q : Plan) (c : Cfg) (args : List Val) (N h : Nat) (xs : List Val) : Prop :=
  Below (envOf (args ++ xs)) (relOf q h) ∧ ∃ ws I, c.ps[h]? = some ws ∧ c.invs[h]? = some I ∧ InvOk ws I (args ++ xs) noMem ∧ enc (rk (envOf (args ++ xs)) I.rank) < N

theorem blk_ok {q : Plan} {bs : List Blk} {rs : List Rng} {K : Nat → List Val → Prop} (hc : ok q bs c rs = true) (hw : q.p.ws = args.map Val.wd)
    (hF : q.far = true → Pairs (bufs q.p.B args)) {h : Nat} {xs : List Val} {ws : List Width} {I : Inv} (e1 : c.ps[h]? = some ws) (e2 : c.invs[h]? = some I)
    (e3 : InvOk ws I (args ++ xs) noMem) (e4 : Below (envOf (args ++ xs)) (relOf q h))
    (hK : ∀ h' xs', Next c (rk (envOf (args ++ xs)) I.rank) h' (args ++ xs') noMem → Below (envOf (args ++ xs')) (relOf q h') → K h' xs') :
    BlkP (bufs q.p.B args) K (blockAt bs h) xs [] (texts q.txt (bufs q.p.B args)) := by
  have hlen : q.p.ws.length = args.length := by rw [hw, List.length_map]
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, h4⟩, _⟩, h6⟩ := hc
  have hs : c.sk = [] := List.isEmpty_iff.1 h1
  rw [hlen] at h4
  have hh : h < c.ps.length := by
    rcases Nat.lt_or_ge h c.ps.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at e1; cases e1
  simp only [passes, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h6
  have h7 := h6.1.2 h hh
  unfold headOk at h7
  rw [e1, e2] at h7
  simp only [Bool.and_eq_true] at h7
  have hbody : A64Safe.body (quests q bs c) h = quest q h (blockAt bs h) ws.length := by
    unfold A64Safe.body quests
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hh]
    show quest q h (blockAt bs h) (c.ps.getD h []).length = _
    rw [List.getD_eq_getElem?_getD, e1]; rfl
  have hcut : split c (A64Safe.body (quests q bs c) h) = A64Safe.body (quests q bs c) h := by
    unfold split
    rw [beq_iff_eq] at h2
    simp [h2]
  rw [hcut, hbody] at h7
  have hl : ws.length = xs.length + args.length := by
    rw [← e3.1, List.length_map, List.length_append, Nat.add_comm]
  rw [hl] at h7
  have hg := e3.2
  rw [List.length_append, Nat.add_comm] at hg
  obtain ⟨A', h8, hg⟩ := headQ_ok _ h7.2 hg e4
  exact moves_ok hs hw h4 hF h7.1 hK _ _ _ _ _ _ _ ⟨Lift.start args xs, Nat.le_refl _, rfl⟩ h8 hg

theorem stays {q : Plan} {bs : List Blk} {rs : List Rng} (hc : ok q bs c rs = true) (hw : q.p.ws = args.map Val.wd) (hF : q.far = true → Pairs (bufs q.p.B args)) :
    ∀ h xs, Keeps q c args h xs → BlkP (bufs q.p.B args) (Keeps q c args) (blockAt bs h) xs [] (texts q.txt (bufs q.p.B args)) := by
  rintro h xs ⟨⟨ws, I, e1, e2, e3⟩, e4⟩
  exact blk_ok hc hw hF e1 e2 e3 e4 fun h' xs' ⟨ws', I', a1, a2, a3, _⟩ a5 => ⟨⟨ws', I', a1, a2, a3⟩, a5⟩

theorem falls {q : Plan} {bs : List Blk} {rs : List Rng} (hc : ok q bs c rs = true) (ht : c.term = true) (hw : q.p.ws = args.map Val.wd) (hF : q.far = true → Pairs (bufs q.p.B args)) :
    ∀ N h xs, Falls q c args (N + 1) h xs → BlkP (bufs q.p.B args) (Falls q c args N) (blockAt bs h) xs [] (texts q.txt (bufs q.p.B args)) := by
  rintro N h xs ⟨e5, ws, I, e1, e2, e3, e4⟩
  refine blk_ok hc hw hF e1 e2 e3 e5 fun h' xs' ⟨ws', I', a1, a2, a3, a4⟩ a5 => ⟨a5, ws', I', a1, a2, a3, ?_⟩
  obtain ⟨h9, h10⟩ := a4 ht
  have h11 := enc_mono (rk_lt _ _) (by rw [rk, List.length_map]; exact h10) h9
  omega

theorem first_holds {p : Lent.Plan} {qs : List Q} {rs : List Rng} (h6 : passes c qs (first p rs) = true) (h5 : c.ps[0]? = some (p.ws ++ p.ws)) (h3 : rs.length = p.ws.length)
    (hlen : p.ws.length = args.length) (hw : p.ws = args.map Val.wd) (hi : inside args rs = true) : Lent.Holds c args 0 args := by
  refine first_ok h6 (by rw [h5, List.map_append, hw]) ?_
  unfold meets first
  rw [Bool.and_eq_true]
  refine ⟨inside_append (by rw [h3, hlen]) hi hi, ?_⟩
  unfold held
  rw [List.all_eq_true]
  intro f hf
  have hf : f ∈ Lent.twin p.ws := hf
  unfold Lent.twin at hf
  rw [List.mem_map] at hf
  obtain ⟨⟨w, i⟩, hm, rfl⟩ := hf
  have hi : i < args.length := by
    have := List.mem_zipIdx hm
    rw [← hlen]; omega
  have e : envOf (args ++ args) (args.length + i) = envOf (args ++ args) i := by
    unfold envOf
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), List.getElem?_append_left hi, Nat.add_sub_cancel_left]
  have e2 : nat .x ((⟨0, [(i, 1), (p.ws.length + i, minus1)]⟩ : Lin).val fun i => (envOf (args ++ args) i).at64) = 0 := by
    rw [hlen]
    simp only [Lin.val, vals, e, minus1_mul]
    simp only [nat, of64, BitVec.ofNat_eq_ofNat, BitVec.one_mul, BitVec.add_zero, BitVec.zero_add]
    rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
    rfl
  simp only [e2, Nat.le_refl, decide_true, Bool.and_self]

theorem starts {q : Plan} {bs : List Blk} {rs : List Rng} (hc : ok q bs c rs = true) (hw : q.p.ws = args.map Val.wd) (hi : inside args rs = true) :
    Keeps q c args 0 args := by
  have hlen : q.p.ws.length = args.length := by rw [hw, List.length_map]
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨_, h7⟩, h3⟩, _⟩, h5⟩, h6⟩ := hc
  exact ⟨first_holds h6 h5 h3 hlen hw hi, fun r hr => by rw [List.isEmpty_iff.1 h7] at hr; cases hr⟩

theorem stays_in {rw : Width} {B : Bufs} {F : Fields} {Z : Zeros} {I : Nat → Nat → List Val → Prop} {C : Calls} {bs : List Blk}
    (hb : ∀ N h as, I (N + 1) h as → BlkP B (I N) (blockAt bs h) as F Z) (h0 : ∀ h as, ¬ I 0 h as) (k : Nat) :
    ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB},
    I k h as → Covers B M → FieldsHold F M → ZerosHold Z M → outer rw C bs k h as m M ans hp ≠ .error .fuel := by
  induction k with
  | zero => exact fun hi => absurd hi (h0 _ _)
  | succ k ih =>
    intro h as m M ans hp hi hc hF hZ he
    unfold outer at he
    rcases moves_ok_all (B := B) (F := F) (Z := Z) (ans := ans) (z := m) (hp := hp) _ hc hF hZ (hb k h as hi) with ⟨q, h1, h2, h3, h4, h7⟩ | ⟨e, h1, h8⟩
    · rw [h1] at he
      dsimp only at he
      rcases body_ok_all (rw := rw) (C := C) (m := q.z) h3 h4 h7 _ h2 with ⟨r, h5⟩ | ⟨h', as', m', h5, h6⟩ | h5
      · rw [h5] at he; cases he
      · rw [h5] at he
        exact ih h6 h3 h4 h7 he
      · rw [h5] at he; cases he
    · rw [h1] at he
      cases he
      cases h8

theorem falls_none {q : Plan} {c : Cfg} {args : List Val} (h : Nat) (xs : List Val) : ¬ Falls q c args 0 h xs := fun ⟨_, _, _, _, _, _, h⟩ => Nat.not_lt_zero _ h

theorem far_no {q : Plan} {X : Bufs} (h : q.far = false) : q.far = true → Pairs X := fun e => absurd (h.symm.trans e) Bool.false_ne_true

theorem stays_of {q : Plan} {bs : List Blk} {rs : List Rng} {X : Bufs} {Z : Zeros} (hc : ok q bs c rs = true) (hw : q.p.ws = args.map Val.wd) (hb : bufs q.p.B args = X)
    (hz : texts q.txt X = Z) (hF : q.far = true → Pairs X) : ∀ h xs, Keeps q c args h xs → BlkP X (Keeps q c args) (blockAt bs h) xs [] Z := by
  subst hb
  subst hz
  exact stays hc hw hF

theorem ended_of {o : OFn} {q : Plan} {bs : List Blk} {rs : List Rng} {X : Bufs} {Z : Zeros} {M : Mem} (hc : ok q bs c rs = true) (ht : c.term = true)
    (hw : q.p.ws = args.map Val.wd) (hb : bufs q.p.B args = X) (hz : texts q.txt X = Z) (hF : q.far = true → Pairs X) (hi : inside args rs = true)
    (hB : Covers X M) (hZ : ZerosHold Z M) : Ended o bs args M := by
  subst hb
  subst hz
  obtain ⟨⟨ws, I, h1, h2, h3⟩, h4⟩ := starts hc hw hi
  exact ⟨_, fun ans => stays_in (falls hc ht hw hF) falls_none _ ⟨h4, ws, I, h1, h2, h3, Nat.lt_succ_self _⟩ hB no_fields hZ⟩

end A64Safe.Ends

#print axioms A64Safe.Ends.stays_of
#print axioms A64Safe.Ends.ended_of
