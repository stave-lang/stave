import A64Safe.OutAll

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Lent

open A64 A64Run

def up (g : Nat) : E → E
  | .lit n => .lit n
  | .var k i => .var k (i + g)
  | .bin o a b => .bin o (up g a) (up g b)
  | .shi o a k => .shi o (up g a) k
  | .not a => .not (up g a)
  | .low a => .low (up g a)
  | .sx a => .sx (up g a)
  | .mulh s a b => .mulh s (up g a) (up g b)
  | .bit o a => .bit o (up g a)

def upC (g : Nat) : Cnd → Cnd
  | .tt => .tt
  | .ff => .ff
  | .cmp o w a b => .cmp o w (up g a) (up g b)
  | .bit w a k => .bit w (up g a) k
  | .carry w a b => .carry w (up g a) (up g b)
  | .addOv w a b => .addOv w (up g a) (up g b)
  | .subOv w a b => .subOv w (up g a) (up g b)
  | .not c => .not (upC g c)
  | .and a b => .and (upC g a) (upC g b)
  | .or a b => .or (upC g a) (upC g b)

def upR (g : Nat) : Rhs → Rhs
  | .val e => .val (up g e)
  | .sel c a b => .sel (upC g c) (up g a) (up g b)

abbrev Lens := List (E × E)

def ghosts (ws : List Width) : List (Width × E) := ws.zipIdx.map fun (w, i) => (w, .var w i)

def lack (p : Nat) : Q := All.bad p

def within (B : Lens) (hint : List (Nat × Nat)) (pc nb : Nat) (a : E) (k : Q) : Q :=
  match B[(hint.lookup pc).getD 0]? with
  | some b => .ite (.cmp .ule .x (.lit nb) b.2) (.ite (.cmp .ule .x (.bin .sub a b.1) (.bin .sub b.2 (.lit nb))) k (lack pc)) (lack pc)
  | none => lack pc

structure Plan where
  ws : List Width
  B : Lens
  hint : List (Nat × Nat) := []
  cut : Nat := 0
  deriving DecidableEq, Repr

def bindQ (g w : Nat) (_ : Nat) : Nat := g + w

def pull (p : Plan) (own : Bool) (l : Pull) (w : Width) (as : List (Width × E)) (n : Nat) (k : Q) : Q :=
  match own, as with
  | true, _ => .callT w 0 [] k
  | false, (.x, a) :: _ => within p.B p.hint (askedPc as) l.mw.bytes (up p.ws.length a) (.callT w 0 [] (All.fit l w n k))
  | false, _ => lack 0

def bitsOf (h : Bool) : Pull := ⟨if h then .h else .b, false, .w⟩

def body (p : Plan) : Prog → Nat → Nat → Q
  | .ret _, _, _ => .ret (.lit 0)
  | .bind w (.val e) k, n, f => .bind w (.val (up p.ws.length e)) (body p k (n + 1) f)
  | .bind w (.sel c a b) k, n, 0 => .bind w (.sel (upC p.ws.length c) (up p.ws.length a) (up p.ws.length b)) (body p k (n + 1) 0)
  | .bind w (.sel c a b) k, n, f + 1 =>
    .ite (upC p.ws.length c) (.bind w (.val (up p.ws.length a)) (body p k (n + 1) f)) (.bind w (.val (up p.ws.length b)) (body p k (n + 1) f))
  | .ite c t e, n, f => .ite (upC p.ws.length c) (body p t n f) (body p e n f)
  | .jump h as, _, _ => .jump h (ghosts p.ws ++ as.map fun q => (q.1, up p.ws.length q.2))
  | .callT w _ _ k, n, f => .callT w 0 [] (body p k (n + 1) f)
  | .callP w g as k, n, f =>
    pull p (Nat.blt g outBase) (pullOf w (g - outBase)) w as n (body p k (n + 1) f)
  | .load w _ k, n, f => .callT w 0 [] (body p k (n + 1) f)
  | .store _ _ _ _ k, n, f => body p k n f
  | .loadN h _ k, n, f => .callT .w 0 [] (All.fit (bitsOf h) .w n (body p k (n + 1) f))
  | .storeN _ _ _ _ k, n, f => body p k n f

def moves (p : Plan) (K : Nat → Q) : List Move → Nat → Q
  | [], n => K n
  | .bind w r :: t, n => .bind w (upR p.ws.length r) (moves p K t (n + 1))
  | .load pc l a :: t, n => within p.B p.hint pc l.mw.bytes (up p.ws.length a) (.callT l.wd 0 [] (All.fit l l.wd n (moves p K t (n + 1))))
  | .store pc mw a _ _ :: t, n => within p.B p.hint pc mw.bytes (up p.ws.length a) (moves p K t n)
  | .ask _ _ :: t, n => .callT .x 0 [] (.callT .x 0 [] (moves p K t (n + 2)))
  | .fop w _ _ :: t, n => .callT w 0 [] (moves p K t (n + 1))
  | .deal pc _ _ _ _ :: _, _ => lack pc
  | .live pc _ :: _, _ => lack pc
  | .free :: t, n => .callT .x 0 [] (moves p K t (n + 1))

def quest (p : Plan) (b : Blk) (n : Nat) : Q := moves p (fun n => body p b.body n p.cut) b.moves n

def twin (ws : List Width) : List Fact := ws.zipIdx.map fun (_, i) => ⟨.x, ⟨0, [(i, 1), (ws.length + i, minus1)]⟩, 0, 0⟩

def first (p : Plan) (rs : List Rng) : Ask := ⟨rs ++ rs, twin p.ws⟩

def quests (p : Plan) (bs : List Blk) (c : Cfg) : List Q := (List.range c.ps.length).map fun h => quest p (blockAt bs h) (c.ps.getD h []).length

def ok (p : Plan) (bs : List Blk) (c : Cfg) (rs : List Rng) : Bool :=
  c.sk.isEmpty && c.cut == 0 && decide (rs.length = p.ws.length) && p.B.all (fun b => ebelow p.ws.length b.1 && ebelow p.ws.length b.2) &&
    decide (c.ps[0]? = some (p.ws ++ p.ws)) && passes c (quests p bs c) (first p rs)

def bufs (B : Lens) (as : List Val) : Bufs := B.map fun b => (b.1.ev (envOf as) .x, (b.2.ev (envOf as) .x).toNat)

def Holds (c : Cfg) (args : List Val) (h : Nat) (xs : List Val) : Prop :=
  ∃ ws I, c.ps[h]? = some ws ∧ c.invs[h]? = some I ∧ InvOk ws I (args ++ xs) noMem

def Lift (args : List Val) (ρ ρ' : Env) : Prop := (∀ i, i < args.length → ρ' i = envOf args i) ∧ ∀ i, ρ' (i + args.length) = ρ i

variable {args : List Val} {ρ ρ' : Env}

theorem Lift.up (h : Lift args ρ ρ') (e : E) : ∀ w, (up args.length e).ev ρ' w = e.ev ρ w := by
  induction e with
  | lit n => exact fun _ => rfl
  | var k i => intro w; cases k <;> simp only [Lent.up, E.ev, h.2]
  | bin o a b iha ihb => intro w; simp only [Lent.up, E.ev, iha, ihb]
  | shi o a k ih => intro w; simp only [Lent.up, E.ev, ih]
  | not a ih => intro w; simp only [Lent.up, E.ev, ih]
  | low a ih => intro w; simp only [Lent.up, E.ev, ih]
  | sx a ih => intro w; simp only [Lent.up, E.ev, ih]
  | mulh s a b iha ihb => intro w; cases s <;> simp only [Lent.up, E.ev, iha, ihb]
  | bit o a ih => intro w; simp only [Lent.up, E.ev, ih]

theorem Lift.upC (h : Lift args ρ ρ') (c : Cnd) : (upC args.length c).ev ρ' = c.ev ρ := by
  induction c with
  | not c ih => simp only [Lent.upC, Cnd.ev, ih]
  | and a b iha ihb => simp only [Lent.upC, Cnd.ev, iha, ihb]
  | or a b iha ihb => simp only [Lent.upC, Cnd.ev, iha, ihb]
  | _ => simp only [Lent.upC, Cnd.ev, h.up]

theorem Lift.upR (h : Lift args ρ ρ') (r : Rhs) (w : Width) : (upR args.length r).ev ρ' w = r.ev ρ w := by
  cases r <;> simp only [Lent.upR, Rhs.ev, h.up, h.upC]

theorem Lift.set (h : Lift args ρ ρ') (n : Nat) (v : Val) : Lift args (ρ.set n v) (ρ'.set (n + args.length) v) := by
  refine ⟨fun i hi => ?_, fun i => ?_⟩
  · unfold Env.set
    rw [show Nat.beq i (n + args.length) = false from by rw [← Bool.not_eq_true, Nat.beq_eq]; omega]
    exact h.1 i hi
  · unfold Env.set
    have e : Nat.beq (i + args.length) (n + args.length) = Nat.beq i n := by
      rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]; omega
    rw [e, h.2]

theorem Lift.start (args xs : List Val) : Lift args (envOf xs) (envOf (args ++ xs)) := by
  refine ⟨fun i hi => ?_, fun i => ?_⟩
  · unfold envOf
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  · unfold envOf
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem Lift.passed (h : Lift args ρ ρ') (as : List (Width × E)) :
    argVals ρ' (as.map fun q => (q.1, Lent.up args.length q.2)) = argVals ρ as := by
  unfold argVals
  rw [List.map_map]
  refine List.map_congr_left fun q _ => ?_
  show Val.mk q.1 ((Lent.up args.length q.2).ev ρ' q.1) = _
  rw [h.up]

theorem mk_var (v : Val) (i : Nat) (ρ : Env) (h : ρ i = v) : Val.mk v.wd ((E.var v.wd i).ev ρ v.wd) = v := by
  cases v <;> simp only [Val.wd, E.ev, h, Val.mk, Val.at32, Val.at64, of32, of64]

theorem Lift.ghosts (h : Lift args ρ ρ') : argVals ρ' (Lent.ghosts (args.map Val.wd)) = args := by
  apply List.ext_getElem?
  intro i
  unfold argVals Lent.ghosts
  rw [List.map_map, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_map]
  cases hv : args[i]? with
  | none => rfl
  | some v =>
    have hi : i < args.length := by
      rcases Nat.lt_or_ge i args.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hv; cases hv
    have hr : ρ' i = v := by
      rw [h.1 i hi]; unfold envOf
      rw [List.getD_eq_getElem?_getD, hv]; rfl
    show some (Val.mk v.wd ((E.var v.wd (0 + i)).ev ρ' v.wd)) = some v
    rw [Nat.zero_add, mk_var v i ρ' hr]

theorem in_bufs {k : Nat} {a : BitVec 64} : ∀ {B : Bufs} {b : BitVec 64 × Nat}, b ∈ B → (a - b.1).toNat + k ≤ b.2 → InBufs k a B
  | [], _, h, _ => by cases h
  | c :: t, b, h, e => by
    unfold InBufs
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl e
    · exact .inr (in_bufs h e)

variable {c : Cfg} {src : Rank} {A : Abs} {n : Nat} {m : Mem}

theorem lack_no (hs : c.sk = []) (p : Nat) : go c src A n (lack p) = false := by
  have h : has c .wild p = false := by unfold has; rw [hs]; rfl
  unfold lack All.bad go
  rw [h, Bool.or_false, show decide ((landing c.M A (.lit 0) .x 0).2 + widthBytes .x ≤ 0) = false from
    decide_eq_false (by show ¬ _ + 8 ≤ 0; omega)]
  rfl

theorem lack_yes (hs : c.sk = []) (p : Nat) : ¬ go c src A n (lack p) = true := by
  rw [lack_no hs p]; exact Bool.false_ne_true

theorem bytes_le (mw : MemWidth) : mw.bytes ≤ 8 := by cases mw <;> decide

theorem within_ok {p : Plan} {pc nb : Nat} {a : E} {k : Q} (hs : c.sk = []) (hb : p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true)
    (hl : Lift args ρ ρ') (hn : nb ≤ 8) (h : go c src A n (within p.B p.hint pc nb (up args.length a) k) = true) (hg : Good n A ρ' m) :
    InBufs nb (a.ev ρ .x) (bufs p.B args) ∧ ∃ A', go c src A' n k = true ∧ Good n A' ρ' m := by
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
      simp only [go, Bool.and_eq_true] at h2
      obtain ⟨h5, h6, h7⟩ := h2
      cases hd : (Cnd.cmp .ule .x (.bin .sub (up args.length a) b.1) (.bin .sub b.2 (.lit nb))).ev ρ' with
      | false =>
        obtain ⟨A2, h8, _⟩ := hg'.grasp (M := c.M) h5 hd
        rw [h8] at h7
        exact absurd h7 (lack_yes hs pc)
      | true =>
        obtain ⟨A2, h8, hg2⟩ := hg'.grasp (M := c.M) h5 hd
        rw [h8] at h6
        refine ⟨in_bufs (List.mem_map_of_mem hm) ?_, A2, h6, hg2⟩
        have hc := (cnd_iff _ _).2 hc
        have hd := (cnd_iff _ _).2 hd
        simp only [CndP, E.ev, evBin, hl.up, e1, e2] at hc hd
        have hn' : (BitVec.ofNat Width.x.bits nb).toNat = nb := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn (by decide))
        rw [hn'] at hc
        have hs2 : (b.2.ev (envOf args) .x - BitVec.ofNat Width.x.bits nb).toNat = (b.2.ev (envOf args) .x).toNat - nb := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [hn']; exact hc)), hn']
        rw [hs2] at hd
        show (a.ev ρ .x - b.1.ev (envOf args) .x).toNat + nb ≤ (b.2.ev (envOf args) .x).toNat
        have hd : (a.ev ρ .x - b.1.ev (envOf args) .x).toNat ≤ (b.2.ev (envOf args) .x).toNat - nb := hd
        have hc : nb ≤ (b.2.ev (envOf args) .x).toNat := hc
        omega
  · rw [lack_no hs] at h; cases h

theorem free_ok {k : Q} {w : Width} (h : go c src A n (.callT w 0 [] k) = true) (hg : Good n A ρ' m) (v : BitVec w.bits) :
    ∃ A', go c src A' (n + 1) k = true ∧ Good (n + 1) A' (ρ'.set n (Val.mk w v)) m :=
  ⟨_, h, hg.any w v⟩

theorem fit_ok {k : Q} {l : Pull} {w : Width} {v : BitVec w.bits} (h : go c src A (n + 1) (All.fit l w n k) = true)
    (hg : Good (n + 1) A (ρ'.set n (Val.mk w v)) m) (hv : l.sg = false → v.toNat < topOf l) :
    ∃ A', go c src A' (n + 1) k = true ∧ Good (n + 1) A' (ρ'.set n (Val.mk w v)) m := by
  unfold All.fit at h
  split at h
  · rename_i hc
    simp only [go, Bool.and_eq_true] at h
    obtain ⟨h1, h2, _⟩ := h
    have e : (Cnd.cmp .ult w (.var w n) (.lit (topOf l))).ev (ρ'.set n (Val.mk w v)) = true := by
      simp only [Cnd.ev, evCmp, All.var_set, E.ev, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt hc.2]
      exact hv hc.1
    obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) h1 e
    rw [h4] at h2
    exact ⟨A', h2, hg'⟩
  · exact ⟨A, h, hg⟩

theorem fits {l : Pull} {v : Nat} {K : Prop} (h : (l.sg = false → v < topOf l) → K) : FitsP l v K := by
  unfold FitsP
  split
  · rename_i e; exact h fun h => by rw [e] at h; cases h
  · exact fun hv => h fun _ => hv

def PullP (B : Bufs) (own : Bool) (l : Pull) (w : Width) (as : List (Width × E)) (ρ : Env) (K : BitVec w.bits → Prop) : Prop :=
  match own, as with
  | true, _ => ∀ v : BitVec w.bits, K v
  | false, (.x, a) :: _ => InBufs l.mw.bytes (a.ev ρ .x) B ∧ ∀ v : BitVec w.bits, LoadFieldP [] l (a.ev ρ .x) v (FitsP l v.toNat (K v))
  | false, _ => False

theorem pull_ok {p : Plan} {own : Bool} {l : Pull} {w : Width} {as : List (Width × E)} {n : Nat} {k : Q} {K : BitVec w.bits → Prop} (hs : c.sk = [])
    (hb : p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true) (hlen : p.ws.length = args.length) (hl : Lift args ρ ρ') (hn : l.mw.bytes ≤ 8)
    (h : go c src A (n + args.length) (pull p own l w as (n + args.length) k) = true) (hg : Good (n + args.length) A ρ' m)
    (hk : ∀ v A', go c src A' (n + args.length + 1) k = true → Good (n + args.length + 1) A' (ρ'.set (n + args.length) (Val.mk w v)) m → K v) :
    PullP (bufs p.B args) own l w as ρ K := by
  cases own with
  | true =>
    intro v
    obtain ⟨A', h1, h2⟩ := free_ok h hg v
    exact hk v A' h1 h2
  | false =>
    cases as with
    | nil => exact absurd h (lack_yes hs 0)
    | cons q t =>
      obtain ⟨w', a⟩ := q
      cases w' with
      | w => exact absurd h (lack_yes hs 0)
      | x =>
        have h : go c src A (n + args.length) (within p.B p.hint (askedPc ((.x, a) :: t)) l.mw.bytes (up p.ws.length a) (.callT w 0 [] (All.fit l w (n + args.length) k))) = true := h
        rw [hlen] at h
        obtain ⟨h1, A1, h2, h3⟩ := within_ok hs hb hl hn h hg
        refine ⟨h1, fun v => ?_⟩
        show FitsP l v.toNat (K v)
        refine fits fun hv => ?_
        obtain ⟨A2, h4, h5⟩ := free_ok h2 h3 v
        obtain ⟨A3, h6, h7⟩ := fit_ok h4 h5 hv
        exact hk v A3 h6 h7

theorem body_ok {p : Plan} (hs : c.sk = []) (hw : p.ws = args.map Val.wd) (hb : p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true) (q : Prog) :
    ∀ (n f : Nat) (A : Abs) (ρ ρ' : Env), Lift args ρ ρ' → go c src A (n + args.length) (body p q (n + args.length) f) = true → Good (n + args.length) A ρ' m → m = noMem →
      BodyP (bufs p.B args) (Holds c args) q n ρ := by
  have hlen : p.ws.length = args.length := by rw [hw, List.length_map]
  induction q with
  | ret e => intros; trivial
  | bind w r k ih =>
    intro n f A ρ ρ' hl h hg hm
    have go1 {A : Abs} {f : Nat} {r' : Rhs} (h : go c src A (n + args.length) (.bind w r' (body p k (n + args.length + 1) f)) = true) (hg : Good (n + args.length) A ρ' m)
        {v : BitVec w.bits} (e : r'.ev ρ' w = v) : BodyP (bufs p.B args) (Holds c args) k (n + 1) (ρ.set n (Val.mk w v)) := by
      simp only [go, Bool.and_eq_true] at h
      have hg2 := hg.bind (M := c.M) h.1 w
      rw [e] at hg2
      have hl2 := hl.set n (Val.mk w v)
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
      exact go1 h hg (by rw [hv]; exact hl.up e w)
    | sel c1 a b =>
      intro h1 h2
      cases f with
      | zero =>
        unfold body at h
        rw [hlen] at h
        refine go1 h hg ?_
        rw [show Rhs.sel (upC args.length c1) (up args.length a) (up args.length b) = upR args.length (.sel c1 a b) from rfl, hl.upR]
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
          obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) g1 ((hl.upC c1).trans hc)
          rw [h4] at g2
          exact go1 g2 hg' ((hl.up a w).trans (h1 ((cnd_iff ρ c1).2 hc)).symm)
        | false =>
          obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) g1 ((hl.upC c1).trans hc)
          rw [h4] at g3
          exact go1 g3 hg' ((hl.up b w).trans (h2 (cnd_not ρ c1 hc)).symm)
  | ite c1 t e iht ihe =>
    intro n f A ρ ρ' hl h hg hm
    unfold body at h
    rw [hlen] at h
    rw [go, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨g1, g2, g3⟩ := h
    unfold BodyP
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) g1 ((hl.upC c1).trans ((cnd_iff ρ c1).1 hc))
      rw [h4] at g2
      exact iht _ _ _ _ _ hl g2 hg' hm
    · have hc : c1.ev ρ = false := by
        cases h : c1.ev ρ with
        | false => rfl
        | true => exact absurd ((cnd_iff ρ c1).2 h) hc
      obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) g1 ((hl.upC c1).trans hc)
      rw [h4] at g3
      exact ihe _ _ _ _ _ hl g3 hg' hm
  | jump h as =>
    intro n f A ρ ρ' hl e hg hm
    unfold body at e
    rw [hlen, hw] at e
    obtain ⟨ws, I, h1, h2, h3, _⟩ := jump_next (R := rk ρ' src) hg rfl e
    subst hm
    unfold BodyP
    refine ⟨ws, I, h1, h2, ?_⟩
    have e2 : argVals ρ' (ghosts (args.map Val.wd) ++ as.map fun q => (q.1, up args.length q.2)) = args ++ argVals ρ as := by
      have e3 := hl.ghosts
      have e4 := hl.passed as
      unfold argVals at e3 e4 ⊢
      rw [List.map_append, e3, e4]
    rw [← e2]
    exact h3
  | callT w g as k ih =>
    intro n f A ρ ρ' hl h hg hm
    unfold body at h
    unfold BodyP
    intro v
    obtain ⟨A', h1, h2⟩ := free_ok h hg v
    rw [show n + args.length + 1 = n + 1 + args.length from by omega] at h1 h2
    exact ih _ _ _ _ _ (hl.set n _) h1 h2 hm
  | callP w g as k ih =>
    intro n f A ρ ρ' hl h hg hm
    unfold body at h
    unfold BodyP
    have key : PullP (bufs p.B args) (Nat.blt g outBase) (pullOf w (g - outBase)) w as ρ fun v => BodyP (bufs p.B args) (Holds c args) k (n + 1) (ρ.set n (Val.mk w v)) := ?_
    · unfold PullP at key
      generalize Nat.blt g outBase = own at key ⊢
      cases own with
      | true => exact key
      | false =>
        cases as with
        | nil => exact key
        | cons q t =>
          obtain ⟨w', a⟩ := q
          cases w' <;> exact key
    refine pull_ok (n := n) hs hb hlen hl (bytes_le _) h hg fun v A' h1 h2 => ?_
    rw [show n + args.length + 1 = n + 1 + args.length from by omega] at h1 h2
    exact ih _ _ _ _ _ (hl.set n _) h1 h2 hm
  | load w o k ih =>
    intro n f A ρ ρ' hl h hg hm
    unfold body at h
    unfold BodyP
    intro v
    obtain ⟨A', h1, h2⟩ := free_ok h hg v
    rw [show n + args.length + 1 = n + 1 + args.length from by omega] at h1 h2
    exact ih _ _ _ _ _ (hl.set n _) h1 h2 hm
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
    exact ih _ _ _ _ _ (hl.set n _) h3 h4 hm
  | storeN b z o v k ih =>
    intro n f A ρ ρ' hl h hg hm
    unfold body at h
    unfold BodyP
    exact ih _ _ _ _ _ hl h hg hm

theorem moves_ok {p : Plan} (hs : c.sk = []) (hw : p.ws = args.map Val.wd) (hb : p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true) (q : Prog) (f : Nat) (l : List Move) :
    ∀ (n : Nat) (A : Abs) (ρ ρ' : Env), Lift args ρ ρ' → go c src A (n + args.length) (moves p (fun n => body p q n f) l (n + args.length)) = true → Good (n + args.length) A ρ' noMem →
      MovesP (bufs p.B args) (fun n ρ => BodyP (bufs p.B args) (Holds c args) q n ρ) l n ρ := by
  have hlen : p.ws.length = args.length := by rw [hw, List.length_map]
  induction l with
  | nil =>
    intro n A ρ ρ' hl h hg
    unfold MovesP
    exact body_ok hs hw hb q n f A ρ ρ' hl h hg rfl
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
      have key : v = r.ev ρ w → MovesP (bufs p.B args) (fun n ρ => BodyP (bufs p.B args) (Holds c args) q n ρ) t (n + 1) (ρ.set n (Val.mk w v)) := by
        intro hv
        have hg2 := hg.bind (M := c.M) h.1 w
        rw [hl.upR, ← hv] at hg2
        rw [e1] at h hg2
        exact ih _ _ _ _ (hl.set n _) h.2 hg2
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
      obtain ⟨h1, A1, h2, h3⟩ := within_ok hs hb hl (bytes_le _) h hg
      refine ⟨h1, fun v => ?_⟩
      show FitsP _ _ _
      refine fits fun hv => ?_
      obtain ⟨A2, h4, h5⟩ := free_ok h2 h3 v
      obtain ⟨A3, h6, h7⟩ := fit_ok h4 h5 hv
      rw [e1] at h6 h7
      exact ih _ _ _ _ (hl.set n _) h6 h7
    | store pc mw a w v =>
      unfold moves at h
      rw [hlen] at h
      unfold MovesP
      obtain ⟨h1, A1, h2, h3⟩ := within_ok hs hb hl (bytes_le _) h hg
      exact ⟨h1, ih _ _ _ _ hl h2 h3⟩
    | ask pc g =>
      unfold moves at h
      unfold MovesP
      intro v d
      obtain ⟨A1, h1, h2⟩ := free_ok h hg v
      obtain ⟨A2, h3, h4⟩ := free_ok h1 h2 d
      rw [e2] at h3
      have hl2 := (hl.set n (.x v)).set (n + 1) (.x d)
      rw [← e1] at hl2
      rw [show n + args.length + 1 + 1 = n + 2 + args.length from by omega] at h4
      exact ih _ _ _ _ hl2 h3 h4
    | fop w g as =>
      unfold moves at h
      unfold MovesP
      intro v
      obtain ⟨A1, h1, h2⟩ := free_ok h hg v
      rw [e1] at h1 h2
      exact ih _ _ _ _ (hl.set n _) h1 h2
    | deal pc g D up as => exact absurd h (lack_yes hs pc)
    | live pc a => exact absurd h (lack_yes hs pc)
    | free =>
      unfold moves at h
      unfold MovesP
      intro v
      obtain ⟨A1, h1, h2⟩ := free_ok h hg v
      rw [e1] at h1 h2
      exact ih _ _ _ _ (hl.set n _) h1 h2

theorem stays {p : Plan} {bs : List Blk} {rs : List Rng} (hc : ok p bs c rs = true) (hw : p.ws = args.map Val.wd) :
    ∀ h xs, Holds c args h xs → BlkP (bufs p.B args) (Holds c args) (blockAt bs h) xs := by
  have hlen : p.ws.length = args.length := by rw [hw, List.length_map]
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, _⟩, h6⟩ := hc
  have hs : c.sk = [] := List.isEmpty_iff.1 h1
  rw [hlen] at h4
  rintro h xs ⟨ws, I, e1, e2, e3⟩
  have hh : h < c.ps.length := by
    rcases Nat.lt_or_ge h c.ps.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at e1; cases e1
  simp only [passes, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h6
  have h7 := h6.1.2 h hh
  unfold headOk at h7
  rw [e1, e2] at h7
  simp only [Bool.and_eq_true] at h7
  have hbody : A64Safe.body (quests p bs c) h = quest p (blockAt bs h) ws.length := by
    unfold A64Safe.body quests
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hh]
    show quest p (blockAt bs h) (c.ps.getD h []).length = _
    rw [List.getD_eq_getElem?_getD, e1]; rfl
  have hcut : split c (A64Safe.body (quests p bs c) h) = A64Safe.body (quests p bs c) h := by
    unfold split
    rw [beq_iff_eq] at h2
    simp [h2]
  rw [hcut, hbody] at h7
  have hl : ws.length = xs.length + args.length := by
    rw [← e3.1, List.length_map, List.length_append, Nat.add_comm]
  rw [hl] at h7
  have hg := e3.2
  rw [List.length_append, Nat.add_comm] at hg
  exact moves_ok hs hw h4 _ _ _ _ _ _ _ (Lift.start args xs) h7.2 hg

theorem inside_append : ∀ {as : List Val} {rs : List Rng} {bs : List Val} {ss : List Rng}, as.length = rs.length → inside as rs = true → inside bs ss = true →
    inside (as ++ bs) (rs ++ ss) = true
  | [], [], _, _, _, _, h => h
  | [], _ :: _, _, _, h, _, _ => by cases h
  | _ :: _, [], _, _, h, _, _ => by cases h
  | a :: t, r :: u, bs, ss, h, h1, h2 => by
    unfold inside at h1
    rw [Bool.and_eq_true] at h1
    show ((_ && _) && inside (t ++ bs) (u ++ ss)) = true
    rw [h1.1, inside_append (Nat.succ.inj h) h1.2 h2]
    rfl

theorem starts {p : Plan} {bs : List Blk} {rs : List Rng} (hc : ok p bs c rs = true) (hw : p.ws = args.map Val.wd) (hi : inside args rs = true) :
    Holds c args 0 args := by
  have hlen : p.ws.length = args.length := by rw [hw, List.length_map]
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨_, h3⟩, _⟩, h5⟩, h6⟩ := hc
  refine first_ok h6 (by rw [h5, List.map_append, hw]) ?_
  unfold meets first
  rw [Bool.and_eq_true]
  refine ⟨inside_append (by rw [h3, hlen]) hi hi, ?_⟩
  unfold held
  rw [List.all_eq_true]
  intro f hf
  unfold twin at hf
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

theorem len_w {a : BitVec 32} {k : Nat} (h : k * a.toNat < 2 ^ 64) : (a.setWidth 64 * BitVec.ofNat 64 k).toNat = k * a.toNat := by
  have e : (a.setWidth 64).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, e, Nat.mul_mod_mod, Nat.mul_comm, Nat.mod_eq_of_lt h]

theorem len_x {a : BitVec 64} {k : Nat} (h : k * a.toNat < 2 ^ 64) : (a * BitVec.ofNat 64 k).toNat = k * a.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mul_comm, Nat.mod_eq_of_lt h]

theorem len_w1 {a : BitVec 32} : (a.setWidth 64 * BitVec.ofNat 64 1).toNat = a.toNat :=
  (len_w (by have := a.isLt; omega)).trans (Nat.one_mul _)

theorem len_x1 {a : BitVec 64} : (a * BitVec.ofNat 64 1).toNat = a.toNat := (len_x (by have := a.isLt; omega)).trans (Nat.one_mul _)

theorem len_lit {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem bufs_cons {b : E × E} {B : Lens} {x : BitVec 64} {n : Nat} {X : Bufs} (h1 : b.1.ev (envOf args) .x = x) (h2 : (b.2.ev (envOf args) .x).toNat = n)
    (t : bufs B args = X) : bufs (b :: B) args = (x, n) :: X := by
  show (_, _) :: bufs B args = _
  rw [h1, h2, t]

theorem stays_of {p : Plan} {bs : List Blk} {rs : List Rng} {X : Bufs} (hc : ok p bs c rs = true) (hw : p.ws = args.map Val.wd) (hb : bufs p.B args = X) :
    ∀ h xs, Holds c args h xs → BlkP X (Holds c args) (blockAt bs h) xs := by
  subst hb
  exact stays hc hw

end A64Safe.Lent
