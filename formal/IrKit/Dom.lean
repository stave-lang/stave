import Ir.Typed
set_option autoImplicit false

namespace Ir

def Term.succs : Term → List Bid
  | .br t => [t.blk]
  | .cbr _ t f => [t.blk, f.blk]
  | .switch _ cs d => cs.map (·.2.blk) ++ [d.blk]
  | _ => []

def Edge (bs : Array Block) (a b : Bid) : Prop := ∃ k, bs[a]? = some k ∧ b ∈ k.term.succs

inductive Path (bs : Array Block) : Bid → List Bid → Prop
  | here : Path bs 0 [0]
  | more {a b : Bid} {l : List Bid} : Path bs a l → Edge bs a b → Path bs b (b :: l)

structure Dom where
  up : Array Nat
  deep : Array Nat
  jump : Array Nat
deriving Repr, DecidableEq

namespace Dom

def par (D : Dom) (b : Nat) : Nat := D.up.getD b 0
def depth (D : Dom) (b : Nat) : Nat := D.deep.getD b 0
def leap (D : Dom) (b : Nat) : Nat := D.jump.getD b 0
def reached (D : Dom) (b : Nat) : Bool := D.depth b != 0

def climb (D : Dom) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    a == b || (D.depth a != 0 && decide (D.depth a < D.depth b) &&
      D.climb n a (if D.depth a ≤ D.depth (D.leap b) then D.leap b else D.par b))

def le (D : Dom) (a b : Nat) : Bool := D.reached b && D.climb (D.deep.size + 1) a b
def lt (D : Dom) (a b : Nat) : Bool := a != b && D.le a b

def node (D : Dom) (b : Nat) : Bool :=
  D.depth b == 0 || b == 0 ||
    (D.depth (D.par b) != 0 && D.depth (D.par b) + 1 == D.depth b &&
      (D.leap b == D.par b || D.leap b == D.leap (D.leap (D.par b))))

def edges (D : Dom) (b : Nat) (k : Block) : Bool :=
  D.depth b == 0 || k.term.succs.all fun s => s == 0 || (D.depth s != 0 && D.le (D.par s) b)

def check (bs : Array Block) (D : Dom) : Bool :=
  D.deep.size == bs.size && D.depth 0 == 1 && D.leap 0 == 0 && (List.range bs.size).all D.node &&
    (List.range bs.size).all fun b => match bs[b]? with | some k => D.edges b k | none => false

structure Ok (bs : Array Block) (D : Dom) : Prop where
  root : D.depth 0 = 1
  leap0 : D.leap 0 = 0
  up : ∀ b, D.depth b ≠ 0 → b ≠ 0 → D.depth (D.par b) ≠ 0 ∧ D.depth (D.par b) + 1 = D.depth b
  far : ∀ b, D.depth b ≠ 0 → b ≠ 0 → D.leap b = D.par b ∨ D.leap b = D.leap (D.leap (D.par b))
  edge : ∀ {a b}, Edge bs a b → D.depth a ≠ 0 → b ≠ 0 → D.depth b ≠ 0 ∧ D.le (D.par b) a = true

theorem ok_of_check {bs : Array Block} {D : Dom} (h : D.check bs = true) : D.Ok bs := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hs, h0⟩, hl⟩, hn⟩, he⟩ := h
  have hb : ∀ b, D.depth b ≠ 0 → b < bs.size := by
    intro b hb
    refine Nat.lt_of_not_le fun hle => hb ?_
    simp only [depth, Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_eq_none (by omega)]
    rfl
  have node : ∀ b, D.depth b ≠ 0 → b ≠ 0 → (D.depth (D.par b) ≠ 0 ∧ D.depth (D.par b) + 1 = D.depth b) ∧
      (D.leap b = D.par b ∨ D.leap b = D.leap (D.leap (D.par b))) := by
    intro b h1 h2
    have := hn b (hb b h1)
    simpa [Dom.node, h1, h2] using this
  refine ⟨h0, hl, fun b h1 h2 => (node b h1 h2).1, fun b h1 h2 => (node b h1 h2).2, ?_⟩
  rintro a b ⟨k, hk, hs⟩ ha hb0
  have hlt : a < bs.size := by
    rcases Nat.lt_or_ge a bs.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hk; cases hk
  have := he a hlt
  rw [hk] at this
  simp only [edges, Bool.or_eq_true, beq_iff_eq, ha, false_or, List.all_eq_true] at this
  simpa [hb0] using this b hs

inductive Anc (D : Dom) : Nat → Nat → Prop
  | refl (a : Nat) : Anc D a a
  | up {a b : Nat} : b ≠ 0 → Anc D a (D.par b) → Anc D a b

theorem Anc.trans {D : Dom} {a b c : Nat} (h : D.Anc a b) (k : D.Anc b c) : D.Anc a c := by
  induction k with
  | refl => exact h
  | up hb _ ih => exact .up hb ih

variable {bs : Array Block} {D : Dom}

theorem Anc.deep (h : D.Ok bs) {a b : Nat} (k : D.Anc a b) (hb : D.depth b ≠ 0) :
    D.depth a ≠ 0 ∧ D.depth a ≤ D.depth b ∧ (D.depth a = D.depth b → a = b) := by
  induction k with
  | refl => exact ⟨hb, Nat.le_refl _, fun _ => rfl⟩
  | up h0 _ ih =>
    obtain ⟨h1, h2⟩ := h.up _ hb h0
    obtain ⟨h3, h4, _⟩ := ih h1
    exact ⟨h3, by omega, fun e => by omega⟩

theorem Anc.anti (h : D.Ok bs) {a b : Nat} (k : D.Anc a b) (l : D.Anc b a) (hb : D.depth b ≠ 0) : a = b := by
  obtain ⟨h1, h2, h3⟩ := k.deep h hb
  exact h3 (Nat.le_antisymm h2 (l.deep h h1).2.1)

theorem leap_anc (h : D.Ok bs) : ∀ (n b : Nat), D.depth b ≤ n → D.depth b ≠ 0 → D.Anc (D.leap b) b := by
  intro n
  induction n with
  | zero => intro b h1 h2; omega
  | succ n ih =>
    intro b hn hb
    by_cases h0 : b = 0
    · subst h0; rw [h.leap0]; exact .refl _
    · obtain ⟨h1, h2⟩ := h.up b hb h0
      have hp : D.Anc (D.par b) b := .up h0 (.refl _)
      rcases h.far b hb h0 with e | e
      · rw [e]; exact hp
      · have j1 := ih (D.par b) (by omega) h1
        obtain ⟨j2, j3, _⟩ := j1.deep h h1
        have j4 := ih (D.leap (D.par b)) (by omega) j2
        rw [e]; exact j4.trans (j1.trans hp)

theorem climb_anc (h : D.Ok bs) : ∀ (n a b : Nat), D.depth b ≠ 0 → D.climb n a b = true → D.Anc a b := by
  intro n
  induction n with
  | zero => intro a b _ k; cases k
  | succ n ih =>
    intro a b hb k
    simp only [climb, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at k
    rcases k with rfl | ⟨⟨h1, h2⟩, k⟩
    · exact .refl _
    · have h0 : b ≠ 0 := fun e => by subst e; have := h.root; omega
      split at k
      · rename_i hd
        exact (ih a _ (by omega) k).trans (leap_anc h _ b (Nat.le_refl _) hb)
      · exact .up h0 (ih a _ (h.up b hb h0).1 k)

theorem le_anc (h : D.Ok bs) {a b : Nat} (k : D.le a b = true) : D.depth b ≠ 0 ∧ D.Anc a b := by
  simp only [le, reached, Bool.and_eq_true, bne_iff_ne] at k
  exact ⟨k.1, climb_anc h _ a b k.1 k.2⟩

theorem Ok.step (h : D.Ok bs) {a b x : Nat} (e : Edge bs a b) (ha : D.depth a ≠ 0) :
    D.depth b ≠ 0 ∧ (D.Anc x b → x = b ∨ D.Anc x a) := by
  by_cases h0 : b = 0
  · subst h0
    refine ⟨by have := h.root; omega, fun k => .inl ?_⟩
    cases k with
    | refl => rfl
    | up h0 _ => exact absurd rfl h0
  · obtain ⟨h1, h2⟩ := h.edge e ha h0
    refine ⟨h1, fun k => ?_⟩
    cases k with
    | refl => exact .inl rfl
    | up _ k => exact .inr (k.trans (le_anc h h2).2)

theorem Ok.path (h : D.Ok bs) {b : Nat} {l : List Nat} (p : Path bs b l) :
    D.depth b ≠ 0 ∧ ∀ a, D.Anc a b → a ∈ l := by
  induction p with
  | here =>
    refine ⟨by have := h.root; omega, fun a k => ?_⟩
    cases k with
    | refl => simp
    | up h0 _ => exact absurd rfl h0
  | more _ e ih =>
    obtain ⟨h1, h2⟩ := h.step e ih.1 (x := 0)
    refine ⟨h1, fun a k => ?_⟩
    rcases (h.step e ih.1).2 k with rfl | k
    · simp
    · simp [ih.2 a k]

theorem sound (h : D.check bs = true) {a b : Nat} {l : List Nat} (p : Path bs b l) (k : D.le a b = true) : a ∈ l :=
  ((ok_of_check h).path p).2 a (le_anc (ok_of_check h) k).2

theorem reached_of (h : D.check bs = true) {b : Nat} {l : List Nat} (p : Path bs b l) : D.reached b = true := by
  simpa [reached] using ((ok_of_check h).path p).1

def grow (bs : Array Block) : Nat → List (Nat × List Nat) → Array Bool → List Nat → List Nat
  | 0, _, _, post => post
  | _, [], _, post => post
  | n + 1, (b, []) :: st, seen, post => grow bs n st seen (b :: post)
  | n + 1, (b, s :: ss) :: st, seen, post =>
    if s < seen.size && !(seen.getD s true) then
      grow bs n ((s, (bs[s]?.map (·.term.succs)).getD []) :: (b, ss) :: st) (seen.set! s true) post
    else grow bs n ((b, ss) :: st) seen post

def order (bs : Array Block) : List Nat :=
  let work := bs.foldl (fun n k => n + 2 + k.term.succs.length) 2
  grow bs work [(0, (bs[0]?.map (·.term.succs)).getD [])] ((Array.replicate bs.size false).set! 0 true) []

def meet (num up : Array Nat) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | n + 1, a, b =>
    if a == b then a
    else if num.getD a 0 < num.getD b 0 then meet num up n a (up.getD b 0)
    else meet num up n (up.getD a 0) b

def preds (bs : Array Block) (ord : List Nat) : Array (List Nat) :=
  ord.foldl (fun (ps : Array (List Nat)) b => match bs[b]? with
    | some k => k.term.succs.foldl (fun ps s => ps.modify s (b :: ·)) ps
    | none => ps) (Array.replicate bs.size [])

def round (num : Array Nat) (ps : Array (List Nat)) (ord : List Nat) (up : Array Nat) : Array Nat × Bool :=
  ord.foldl (fun (st : Array Nat × Bool) b =>
    if b == 0 then st
    else
      let none := st.1.size
      let p := (ps.getD b []).foldl (fun a p =>
        if st.1.getD p none == none then a else if a == none then p else meet num st.1 (2 * none) a p) none
      if p == st.1.getD b none then st else (st.1.set! b p, true)) (up, false)

def settle (num : Array Nat) (ps : Array (List Nat)) (ord : List Nat) : Nat → Array Nat → Array Nat
  | 0, up => up
  | n + 1, up => match round num ps ord up with
    | (up, true) => settle num ps ord n up
    | (up, false) => up

def ofParents (ord : List Nat) (up : Array Nat) : Dom :=
  let zero := Array.replicate up.size 0
  let r := ord.foldl (fun (s : Array Nat × Array Nat) b =>
    if b == 0 then (s.1.set! 0 1, s.2)
    else
      let p := up.getD b 0
      let j := s.2.getD p 0
      let jj := s.2.getD j 0
      let d := fun x => s.1.getD x 0
      (s.1.set! b (d p + 1), s.2.set! b (if d p - d j == d j - d jj then jj else p))) (zero, zero)
  ⟨up, r.1, r.2⟩

def find (bs : Array Block) (limit : Nat := 64) : Dom :=
  let ord := order bs
  let num := (ord.foldl (fun (s : Array Nat × Nat) b => (s.1.set! b s.2, s.2 + 1)) (Array.replicate bs.size 0, 0)).1
  let up := settle num (preds bs ord) ord limit ((Array.replicate bs.size bs.size).set! 0 0)
  ofParents ord up

end Dom
end Ir
