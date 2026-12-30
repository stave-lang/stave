import A64Safe.Lent

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Lent.Stride

open A64 A64Run

def near (a : E) (b : E × E) (pc : Nat) (k : Q) : Q := .ite (.cmp .ult .x (.bin .sub a b.1) b.2) k (lack pc)

def level (a : E) (b : E × E) (pc e : Nat) (k : Q) : Q := .ite (.cmp .eq .x (.shi .lsl (.bin .sub a b.1) (64 - e)) (.lit 0)) k (lack pc)

def known (a : E) (b : E × E) (q : Nat) (k : Q) : Q :=
  .ite (.cmp .ule .x (.lit q) b.2) (.ite (.cmp .ule .x (.bin .sub a b.1) (.bin .sub b.2 (.lit q))) k (.ret (.lit 0))) (.ret (.lit 0))

def within (B : Lens) (z : List Nat) (hint : List (Nat × Nat)) (pc nb : Nat) (a : E) (k : Q) : Q :=
  let j := (hint.lookup pc).getD 0
  let e := z.getD j 0
  if e = 0 ∨ 64 < e ∨ 2 ^ (e - 1) < nb then Lent.within B hint pc nb a k else
  match B[j]? with
  | some b => if e = 1 then near a b pc k else level a b pc (e - 1) (near a b pc (known a b (2 ^ (e - 1)) k))
  | none => lack pc

def Even (z : List Nat) (B : Lens) (args : List Val) : Prop := ∀ j b, B[j]? = some b → (b.2.ev (envOf args) .x).toNat % 2 ^ (z.getD j 0 - 1) = 0

theorem even_nil {B : Lens} {args : List Val} : Even [] B args := fun _ _ _ => Nat.mod_one _

theorem even_cons {k : Nat} {z : List Nat} {b : E × E} {B : Lens} {args : List Val} (h : (b.2.ev (envOf args) .x).toNat % 2 ^ (k - 1) = 0) (t : Even z B args) : Even (k :: z) (b :: B) args
  | 0, c, e => by cases e; exact h
  | j + 1, c, e => t j c e

theorem even_skip {z : List Nat} {b : E × E} {B : Lens} {args : List Val} (t : Even z B args) : Even (0 :: z) (b :: B) args := even_cons (Nat.mod_one _) t

theorem even_byte {z : List Nat} {b : E × E} {B : Lens} {args : List Val} (t : Even z B args) : Even (1 :: z) (b :: B) args := even_cons (Nat.mod_one _) t

def pull (p : Plan) (z : List Nat) (own : Bool) (l : Pull) (w : Width) (as : List (Width × E)) (n : Nat) (k : Q) : Q :=
  match own, as with
  | true, _ => .callT w 0 [] k
  | false, (.x, a) :: _ => within p.B z p.hint (askedPc as) l.mw.bytes (up p.ws.length a) (.callT w 0 [] (All.fit l w n k))
  | false, _ => lack 0

def body (p : Plan) (z : List Nat) : Prog → Nat → Nat → Q
  | .ret _, _, _ => .ret (.lit 0)
  | .bind w (.val e) k, n, f => .bind w (.val (up p.ws.length e)) (body p z k (n + 1) f)
  | .bind w (.sel c a b) k, n, 0 => .bind w (.sel (upC p.ws.length c) (up p.ws.length a) (up p.ws.length b)) (body p z k (n + 1) 0)
  | .bind w (.sel c a b) k, n, f + 1 =>
    .ite (upC p.ws.length c) (.bind w (.val (up p.ws.length a)) (body p z k (n + 1) f)) (.bind w (.val (up p.ws.length b)) (body p z k (n + 1) f))
  | .ite c t e, n, f => .ite (upC p.ws.length c) (body p z t n f) (body p z e n f)
  | .jump h as, _, _ => .jump h (ghosts p.ws ++ as.map fun q => (q.1, up p.ws.length q.2))
  | .callT w _ _ k, n, f => .callT w 0 [] (body p z k (n + 1) f)
  | .callP w g as k, n, f =>
    pull p z (Nat.blt g outBase) (pullOf w (g - outBase)) w as n (body p z k (n + 1) f)
  | .load w _ k, n, f => .callT w 0 [] (body p z k (n + 1) f)
  | .store _ _ _ _ k, n, f => body p z k n f
  | .loadN h _ k, n, f => .callT .w 0 [] (All.fit (bitsOf h) .w n (body p z k (n + 1) f))
  | .storeN _ _ _ _ k, n, f => body p z k n f

def moves (p : Plan) (z : List Nat) (K : Nat → Q) : List Move → Nat → Q
  | [], n => K n
  | .bind w r :: t, n => .bind w (upR p.ws.length r) (moves p z K t (n + 1))
  | .load pc l a :: t, n => within p.B z p.hint pc l.mw.bytes (up p.ws.length a) (.callT l.wd 0 [] (All.fit l l.wd n (moves p z K t (n + 1))))
  | .store pc mw a _ _ :: t, n => within p.B z p.hint pc mw.bytes (up p.ws.length a) (moves p z K t n)
  | .ask _ _ :: t, n => .callT .x 0 [] (.callT .x 0 [] (moves p z K t (n + 2)))
  | .fop w _ _ :: t, n => .callT w 0 [] (moves p z K t (n + 1))
  | .deal pc _ _ _ _ :: _, _ => lack pc
  | .live pc _ :: _, _ => lack pc
  | .free :: t, n => .callT .x 0 [] (moves p z K t (n + 1))

def quest (p : Plan) (z : List Nat) (b : Blk) (n : Nat) : Q := moves p z (fun n => body p z b.body n p.cut) b.moves n

def dead (I : Inv) : Bool := I.fs.any fun f => decide (f.hi < f.lo)

def quests (p : Plan) (z : List Nat) (bs : List Blk) (c : Cfg) : List Q :=
  (List.range c.ps.length).map fun h => if ((c.invs[h]?).map dead).getD false then .ret (.lit 0) else quest p z (blockAt bs h) (c.ps.getD h []).length

theorem step_in {e nb : Nat} {d n : BitVec 64} (he : e ≤ 64) (hb : nb ≤ 2 ^ e) (h1 : d <<< (64 - e) = 0#64) (h2 : d.toNat < n.toNat) (h3 : n.toNat % 2 ^ e = 0) : d.toNat + nb ≤ n.toNat := by
  have hp : 2 ^ e * 2 ^ (64 - e) = 2 ^ 64 := by rw [← Nat.pow_add, Nat.add_sub_cancel' he]
  have h4 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hp, Nat.mul_mod_mul_right] at h4
  have h5 : d.toNat % 2 ^ e = 0 := by
    rcases Nat.mul_eq_zero.1 h4 with h | h
    · exact h
    · exact absurd h (Nat.ne_of_gt (Nat.two_pow_pos _))
  obtain ⟨x, hx⟩ := Nat.dvd_of_mod_eq_zero h5
  obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero h3
  rw [hx, hy] at h2 ⊢
  have h6 : x + 1 ≤ y := Nat.lt_of_mul_lt_mul_left h2
  have h7 := Nat.mul_le_mul_left (2 ^ e) h6
  rw [Nat.mul_add, Nat.mul_one] at h7
  omega

variable {args : List Val} {ρ ρ' : Env} {c : Cfg} {src : Rank} {A : Abs} {n : Nat} {m : Mem}

theorem near_ok {pc : Nat} {a : E} {b : E × E} {k : Q} (hs : c.sk = []) (hbb : (ebelow args.length b.1 && ebelow args.length b.2) = true) (hl : Lift args ρ ρ')
    (h : go c src A n (near (up args.length a) b pc k) = true) (hg : Good n A ρ' m) :
    (a.ev ρ .x - b.1.ev (envOf args) .x).toNat < (b.2.ev (envOf args) .x).toNat ∧ ∃ A', go c src A' n k = true ∧ Good n A' ρ' m := by
  rw [Bool.and_eq_true] at hbb
  have ag : Agree args.length ρ' (envOf args) := hl.1
  have e1 := ev_agree ag b.1 hbb.1 .x
  have e2 := ev_agree ag b.2 hbb.2 .x
  unfold near at h
  simp only [go, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases hc : (Cnd.cmp .ult .x (.bin .sub (up args.length a) b.1) b.2).ev ρ' with
  | false =>
    obtain ⟨A', h4, _⟩ := hg.grasp (M := c.M) h1 hc
    rw [h4] at h3
    exact absurd h3 (lack_yes hs pc)
  | true =>
    obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) h1 hc
    rw [h4] at h2
    have hc := (cnd_iff _ _).2 hc
    simp only [CndP, E.ev, evBin, hl.up, e1, e2] at hc
    exact ⟨hc, A', h2, hg'⟩

theorem even_ok {pc e : Nat} {a : E} {b : E × E} {k : Q} (hs : c.sk = []) (hbb : (ebelow args.length b.1 && ebelow args.length b.2) = true) (hl : Lift args ρ ρ')
    (h : go c src A n (level (up args.length a) b pc e k) = true) (hg : Good n A ρ' m) :
    (a.ev ρ .x - b.1.ev (envOf args) .x) <<< (64 - e) = 0#64 ∧ ∃ A', go c src A' n k = true ∧ Good n A' ρ' m := by
  rw [Bool.and_eq_true] at hbb
  have ag : Agree args.length ρ' (envOf args) := hl.1
  have e1 := ev_agree ag b.1 hbb.1 .x
  unfold level at h
  simp only [go, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases hc : (Cnd.cmp .eq .x (.shi .lsl (.bin .sub (up args.length a) b.1) (64 - e)) (.lit 0)).ev ρ' with
  | false =>
    obtain ⟨A', h4, _⟩ := hg.grasp (M := c.M) h1 hc
    rw [h4] at h3
    exact absurd h3 (lack_yes hs pc)
  | true =>
    obtain ⟨A', h4, hg'⟩ := hg.grasp (M := c.M) h1 hc
    rw [h4] at h2
    have hc := (cnd_iff _ _).2 hc
    simp only [CndP, E.ev, evBin, evShi, hl.up, e1] at hc
    exact ⟨hc, A', h2, hg'⟩

theorem known_ok {q : Nat} {a : E} {b : E × E} {k : Q} (hbb : (ebelow args.length b.1 && ebelow args.length b.2) = true) (hl : Lift args ρ ρ')
    (hq : (a.ev ρ .x - b.1.ev (envOf args) .x).toNat + q ≤ (b.2.ev (envOf args) .x).toNat)
    (h : go c src A n (known (up args.length a) b q k) = true) (hg : Good n A ρ' m) : ∃ A', go c src A' n k = true ∧ Good n A' ρ' m := by
  rw [Bool.and_eq_true] at hbb
  have ag : Agree args.length ρ' (envOf args) := hl.1
  have e1 := ev_agree ag b.1 hbb.1 .x
  have e2 := ev_agree ag b.2 hbb.2 .x
  have hb : (b.2.ev (envOf args) .x).toNat < 2 ^ 64 := (b.2.ev (envOf args) .x).isLt
  have hn : (BitVec.ofNat Width.x.bits q).toNat = q := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) hb)
  have hs : (b.2.ev (envOf args) .x - BitVec.ofNat Width.x.bits q).toNat = (b.2.ev (envOf args) .x).toNat - q := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [hn]; omega)), hn]
  have t1 : (Cnd.cmp .ule .x (.lit q) b.2).ev ρ' = true := by
    refine (cnd_iff _ _).1 ?_
    simp only [CndP, E.ev, e2, hn]
    omega
  have t2 : (Cnd.cmp .ule .x (.bin .sub (up args.length a) b.1) (.bin .sub b.2 (.lit q))).ev ρ' = true := by
    refine (cnd_iff _ _).1 ?_
    simp only [CndP, E.ev, evBin, hl.up, e1, e2, hs]
    exact Nat.le_sub_of_add_le hq
  unfold known at h
  simp only [go, Bool.and_eq_true] at h
  obtain ⟨h1, h2, _⟩ := h
  obtain ⟨A1, h4, g1⟩ := hg.grasp (M := c.M) h1 t1
  rw [h4] at h2
  simp only [go, Bool.and_eq_true] at h2
  obtain ⟨h5, h6, _⟩ := h2
  obtain ⟨A2, h7, g2⟩ := g1.grasp (M := c.M) h5 t2
  rw [h7] at h6
  exact ⟨A2, h6, g2⟩

theorem within_ok {p : Plan} {z : List Nat} {pc nb : Nat} {a : E} {k : Q} (hs : c.sk = []) (hz : Even z p.B args) (hb : p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true)
    (hl : Lift args ρ ρ') (hn : nb ≤ 8) (h : go c src A n (within p.B z p.hint pc nb (up args.length a) k) = true) (hg : Good n A ρ' m) :
    InBufs nb (a.ev ρ .x) (bufs p.B args) ∧ ∃ A', go c src A' n k = true ∧ Good n A' ρ' m := by
  unfold within at h
  dsimp only at h
  split at h
  · exact Lent.within_ok hs hb hl hn h hg
  · rename_i he
    split at h
    · rename_i b hB
      have h9 := hz _ b hB
      have hm := List.mem_of_getElem? hB
      have hbb := List.all_eq_true.1 hb b hm
      generalize z.getD ((p.hint.lookup pc).getD 0) 0 = e at h he h9
      split at h
      · rename_i h1
        subst h1
        obtain ⟨h2, h3⟩ := near_ok hs hbb hl h hg
        refine ⟨in_bufs (List.mem_map_of_mem hm) ?_, h3⟩
        have : nb ≤ 1 := by
          rcases Nat.lt_or_ge 1 nb with h | h
          · exact absurd (.inr (.inr h)) he
          · exact h
        show (a.ev ρ .x - b.1.ev (envOf args) .x).toNat + nb ≤ (b.2.ev (envOf args) .x).toNat
        omega
      · obtain ⟨h1, A1, h2, h3⟩ := even_ok hs hbb hl h hg
        obtain ⟨h4, A2, h5, h6⟩ := near_ok hs hbb hl h2 h3
        have g1 : e - 1 ≤ 64 := by
          rcases Nat.lt_or_ge 64 e with h | h
          · exact absurd (.inr (.inl h)) he
          · omega
        have g2 : nb ≤ 2 ^ (e - 1) := by
          rcases Nat.lt_or_ge (2 ^ (e - 1)) nb with h | h
          · exact absurd (.inr (.inr h)) he
          · exact h
        exact ⟨in_bufs (List.mem_map_of_mem hm) (step_in g1 g2 h1 h4 h9), known_ok hbb hl (step_in g1 (Nat.le_refl _) h1 h4 h9) h5 h6⟩
    · rw [lack_no hs] at h; cases h

theorem pull_ok {p : Plan} {z : List Nat} {own : Bool} {l : Pull} {w : Width} {as : List (Width × E)} {n : Nat} {k : Q} {K : BitVec w.bits → Prop} (hs : c.sk = []) (hz : Even z p.B args)
    (hb : p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true) (hlen : p.ws.length = args.length) (hl : Lift args ρ ρ') (hn : l.mw.bytes ≤ 8)
    (h : go c src A (n + args.length) (pull p z own l w as (n + args.length) k) = true) (hg : Good (n + args.length) A ρ' m)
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
        have h : go c src A (n + args.length) (within p.B z p.hint (askedPc ((.x, a) :: t)) l.mw.bytes (up p.ws.length a) (.callT w 0 [] (All.fit l w (n + args.length) k))) = true := h
        rw [hlen] at h
        obtain ⟨h1, A1, h2, h3⟩ := within_ok hs hz hb hl hn h hg
        refine ⟨h1, fun v => ?_⟩
        show FitsP l v.toNat (K v)
        refine fits fun hv => ?_
        obtain ⟨A2, h4, h5⟩ := free_ok h2 h3 v
        obtain ⟨A3, h6, h7⟩ := fit_ok h4 h5 hv
        exact hk v A3 h6 h7

theorem body_ok {p : Plan} {z : List Nat} (hs : c.sk = []) (hz : Even z p.B args) (hw : p.ws = args.map Val.wd) (hb : p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true) (q : Prog) :
    ∀ (n f : Nat) (A : Abs) (ρ ρ' : Env), Lift args ρ ρ' → go c src A (n + args.length) (body p z q (n + args.length) f) = true → Good (n + args.length) A ρ' m → m = noMem →
      BodyP (bufs p.B args) (Holds c args) q n ρ := by
  have hlen : p.ws.length = args.length := by rw [hw, List.length_map]
  induction q with
  | ret e => intros; trivial
  | bind w r k ih =>
    intro n f A ρ ρ' hl h hg hm
    have go1 {A : Abs} {f : Nat} {r' : Rhs} (h : go c src A (n + args.length) (.bind w r' (body p z k (n + args.length + 1) f)) = true) (hg : Good (n + args.length) A ρ' m)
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
    refine pull_ok (n := n) hs hz hb hlen hl (bytes_le _) h hg fun v A' h1 h2 => ?_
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

theorem moves_ok {p : Plan} {z : List Nat} (hs : c.sk = []) (hz : Even z p.B args) (hw : p.ws = args.map Val.wd) (hb : p.B.all (fun b => ebelow args.length b.1 && ebelow args.length b.2) = true) (q : Prog) (f : Nat) (l : List Move) :
    ∀ (n : Nat) (A : Abs) (ρ ρ' : Env), Lift args ρ ρ' → go c src A (n + args.length) (moves p z (fun n => body p z q n f) l (n + args.length)) = true → Good (n + args.length) A ρ' noMem →
      MovesP (bufs p.B args) (fun n ρ => BodyP (bufs p.B args) (Holds c args) q n ρ) l n ρ := by
  have hlen : p.ws.length = args.length := by rw [hw, List.length_map]
  induction l with
  | nil =>
    intro n A ρ ρ' hl h hg
    unfold MovesP
    exact body_ok hs hz hw hb q n f A ρ ρ' hl h hg rfl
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
      obtain ⟨h1, A1, h2, h3⟩ := within_ok hs hz hb hl (bytes_le _) h hg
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
      obtain ⟨h1, A1, h2, h3⟩ := within_ok hs hz hb hl (bytes_le _) h hg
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

end A64Safe.Lent.Stride
