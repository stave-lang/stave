import Invariants.Outside

open Model
open Checked (upd)

namespace Invariants.Flow

inductive Op where
  | load (d p : Nat) (same : Option Nat)
  | store (p : Nat) (xs : List (Option Nat))
  | fill (p : Nat)
  | shift (d p k : Nat)
  | share (d p n : Nat) (cell : Bool)
  | lend (d p n : Nat)
  | fresh (d n : Nat)
  | fetch (d : Nat)
  | stash (p : Nat)
  | number (d p : Nat)
  | free (p : Nat)
  | call (args : List Nat) (lent : List (Nat × Nat)) (keeps : Option (Nat × Nat))
deriving DecidableEq, Repr

structure Block where
  ops : List Op
  next : List Nat
deriving DecidableEq, Repr

abbrev Prog := List Block

structure Conf where
  rest : List Op
  next : List Nat
  mem : Mem
  ptrs : Nat → Option Ptr
  vals : Nat → Option Nat
  known : Tag → Prop
  fence : Tag → Prop

def given (ptrs : Nat → Option Ptr) (args : List Nat) (a : Nat) : Option Ptr := if a ∈ args then ptrs a else none

def Passed (src : Nat → Option Ptr) (τ : Tag) : Prop := ∃ a q, src a = some q ∧ τ = q.tag

def Openly (K : Tag → Prop) (src : Nat → Option Ptr) (lent : List (Nat × Nat)) (τ : Tag) : Prop :=
  K τ ∨ ∃ a q, src a = some q ∧ (∀ n, (a, n) ∉ lent) ∧ τ = q.tag

def Stays (O : Tag → Prop) (src : Nat → Option Ptr) (lent : List (Nat × Nat)) (m m₁ : Mem) (e : Event) : Prop :=
  ∀ p, Writes p e → Born m m₁ O p.tag ∨ ∃ a n q, (a, n) ∈ lent ∧ src a = some q ∧ Minted m m₁ q.tag p.tag ∧
    p.block = q.block ∧ q.off ≤ p.off ∧ p.off < q.off + n

def Allowed (F O : Tag → Prop) (src : Nat → Option Ptr) (lent : List (Nat × Nat)) (m m₁ : Mem) (e : Event) : Prop :=
  Fenced F m₁ e ∧ Stays O src lent m m₁ e

def Promised (keeps : Option (Nat × Nat)) (ptrs : Nat → Option Ptr) (m m' : Mem) : Prop :=
  ∀ a k, keeps = some (a, k) → ∃ q v, ptrs a = some q ∧
    m.valAt q.block (q.off + k) = some v ∧ m'.valAt q.block (q.off + k) = some v

def Named (vals : Nat → Option Nat) (xs : List (Option Nat)) (vs : List Nat) : Prop :=
  xs.length = vs.length ∧ ∀ i x : Nat, xs[i]? = some (some x) → ∃ v, vs[i]? = some v ∧ vals x = some v

def shareKind (cell : Bool) : Perm := if cell then .cell else .frozen

inductive Step (P : Prog) : Conf → Conf → Prop
  | load {d p same rest next m m' ptrs vals K F q v} : ptrs p = some q → m.read q = some (v, m') →
      Step P ⟨.load d p same :: rest, next, m, ptrs, vals, K, F⟩ ⟨rest, next, m', ptrs, upd vals d (some v), K, F⟩
  | store {p xs vs rest next m m' ptrs vals K F q} : ptrs p = some q → Named vals xs vs → Pours F m q vs m' →
      Step P ⟨.store p xs :: rest, next, m, ptrs, vals, K, F⟩ ⟨rest, next, m', ptrs, vals, K, F⟩
  | fill {p vs rest next m m' ptrs vals K F q} : ptrs p = some q → Pours F m q vs m' →
      Step P ⟨.fill p :: rest, next, m, ptrs, vals, K, F⟩ ⟨rest, next, m', ptrs, vals, K, F⟩
  | shift {d p k rest next m ptrs vals K F q} : ptrs p = some q →
      Step P ⟨.shift d p k :: rest, next, m, ptrs, vals, K, F⟩ ⟨rest, next, m, upd ptrs d (some (q.add k)), vals, K, F⟩
  | share {d p n cell rest next m m' ptrs vals K F q r} : ptrs p = some q →
      m.borrow q n (shareKind cell) = some (r, m') →
      Step P ⟨.share d p n cell :: rest, next, m, ptrs, vals, K, F⟩
        ⟨rest, next, m', upd ptrs d (some r), vals, K, fun u => F u ∨ u = r.tag⟩
  | lend {d p n rest next m m' ptrs vals K F q r} : ptrs p = some q → m.borrow q n .reserved = some (r, m') →
      Step P ⟨.lend d p n :: rest, next, m, ptrs, vals, K, F⟩ ⟨rest, next, m', upd ptrs d (some r), vals, K, F⟩
  | fresh {d n rest next m ptrs vals K F} :
      Step P ⟨.fresh d n :: rest, next, m, ptrs, vals, K, F⟩
        ⟨rest, next, (m.alloc n).2, upd ptrs d (some (m.alloc n).1), vals, K, F⟩
  | fetch {d rest next m ptrs vals K F q} : Rooted K q.tag →
      Step P ⟨.fetch d :: rest, next, m, ptrs, vals, K, F⟩ ⟨rest, next, m, upd ptrs d (some q), vals, K, F⟩
  | stash {p rest next m ptrs vals K F q} : ptrs p = some q →
      Step P ⟨.stash p :: rest, next, m, ptrs, vals, K, F⟩ ⟨rest, next, m, ptrs, vals, fun τ => K τ ∨ τ = q.tag, F⟩
  | number {d p v rest next m ptrs vals K F q} : ptrs p = some q →
      Step P ⟨.number d p :: rest, next, m, ptrs, vals, K, F⟩
        ⟨rest, next, m, ptrs, upd vals d (some v), fun τ => K τ ∨ τ = q.tag, F⟩
  | free {p rest next m m' ptrs vals K F q} : ptrs p = some q → m.free q = some m' →
      Step P ⟨.free p :: rest, next, m, ptrs, vals, K, F⟩ ⟨rest, next, m', ptrs, vals, K, F⟩
  | call {args lent keeps rest next m m' ptrs vals K F K' K''} :
      Roams (Allowed F (Rooted (Openly K (given ptrs args) lent)) (given ptrs args) lent m)
        (Rooted (fun τ => K τ ∨ Passed (given ptrs args) τ)) m K' m' →
      Promised keeps ptrs m m' → (∀ τ, K'' τ → K' τ) →
      (∀ τ, K'' τ → Born m m' (Rooted (Openly K (given ptrs args) lent)) τ) →
      Step P ⟨.call args lent keeps :: rest, next, m, ptrs, vals, K, F⟩ ⟨rest, next, m', ptrs, vals, K'', F⟩
  | jump {next m ptrs vals K F j B} : j ∈ next → P[j]? = some B →
      Step P ⟨[], next, m, ptrs, vals, K, F⟩ ⟨B.ops, B.next, m, ptrs, vals, K, F⟩

inductive Steps (P : Prog) : Conf → Conf → Prop
  | refl {c : Conf} : Steps P c c
  | tail {c c₁ c₂ : Conf} : Steps P c c₁ → Step P c₁ c₂ → Steps P c c₂

structure Cls where
  at? : Option Nat := none
  view : Bool := false
  safe : Bool := false
deriving DecidableEq, Repr

structure Fact where
  same : Option Nat := none
  loose : Bool := false
deriving DecidableEq, Repr

structure Cert where
  regs : List Cls
  entry : List Fact
deriving DecidableEq, Repr

def cls (C : List Cls) (r : Nat) : Cls := (C[r]?).getD {}

def moves (C : List Cls) (d p k : Nat) : Bool :=
  match (cls C d).at? with
  | none => true
  | some j => k ≤ j ∧ (cls C p).at? = some (j - k)

def misses (C : List Cls) (o p n : Nat) : Bool :=
  match (cls C p).at? with
  | none => false
  | some i => ¬ (i ≤ o ∧ o < i + n)

def still (C : List Cls) (p : Nat) : Bool := (cls C p).safe || (cls C p).view

def lends (lent : List (Nat × Nat)) (a : Nat) : Bool := lent.any (fun s => s.1 = a)

def quietArg (C : List Cls) (lent : List (Nat × Nat)) (o a : Nat) : Bool :=
  (cls C a).safe || (lends lent a && ((cls C a).view || lent.all (fun s => s.1 ≠ a ∨ misses C o a s.2)))

def kept (C : List Cls) (o : Nat) : Option (Nat × Nat) → Bool
  | none => false
  | some (a, k) => (cls C a).at? = some (o - k) ∧ k ≤ o

def stored (C : List Cls) (o : Nat) (f : Fact) (p : Nat) (xs : List (Option Nat)) : Option Nat :=
  match (cls C p).at? with
  | some i => if i ≤ o ∧ o < i + xs.length then (xs[o - i]?).join else f.same
  | none => if still C p then f.same else none

def glances (C : List Cls) (o p n : Nat) (cell : Bool) : Bool :=
  still C p || misses C o p n || (!cell && (cls C p).at?.isSome)

def op (C : List Cls) (own : Bool) (o : Nat) (f : Fact) : Op → Option Fact
  | .load d p same =>
    let hit := (cls C p).at? = some o
    if same = none ∨ (hit ∧ f.same = same) then
      some { f with same :=
        if hit then (if f.same = none ∨ f.same = some d then some d else f.same)
        else (if f.same = some d then none else f.same) }
    else none
  | .store p xs => some { f with same := stored C o f p xs }
  | .fill p => some { f with same := if still C p then f.same else none }
  | .shift d p k =>
    if moves C d p k ∧ ((cls C d).view → still C p) ∧ ((cls C d).safe → (cls C p).safe) then some f else none
  | .share d p n cell =>
    if moves C d p 0 ∧ ((cls C d).view → glances C o p n cell) ∧
      ((cls C d).safe → (cls C p).safe ∨ (own = false ∧ glances C o p n cell)) then some f else none
  | .lend d p _ =>
    if moves C d p 0 ∧ ((cls C d).view → still C p) ∧ ((cls C d).safe → (cls C p).safe) then some f else none
  | .fresh d _ => if (cls C d).at? = none then some f else none
  | .fetch d =>
    if (cls C d).at? = none ∧ ((cls C d).view → f.loose = false) ∧ ((cls C d).safe → f.loose = false) then some f else none
  | .stash p => some { f with loose := f.loose || !(cls C p).safe }
  | .number d p => some { same := if f.same = some d then none else f.same, loose := f.loose || !(cls C p).safe }
  | .free _ => some f
  | .call args lent keeps =>
    some {
      same := if (f.loose || args.any (fun a => !quietArg C lent o a)) && !(kept C o keeps) then none else f.same
      loose := f.loose || args.any (fun a => !(cls C a).safe && !lends lent a) }

def ops (C : List Cls) (own : Bool) (o : Nat) (f : Fact) : List Op → Option Fact
  | [] => some f
  | x :: xs => (op C own o f x).bind (fun f' => ops C own o f' xs)

def fits (want have_ : Fact) : Bool :=
  (want.same = none ∨ want.same = have_.same) ∧ (have_.loose → want.loose)

def edges (E : List Fact) (f : Fact) (next : List Nat) : Bool :=
  next.all (fun j => match E[j]? with | some g => fits g f | none => false)

def block (c : Cert) (own : Bool) (o : Nat) (f : Fact) (B : Block) : Bool :=
  match ops c.regs own o f B.ops with
  | some f' => edges c.entry f' B.next
  | none => false

def check (P : Prog) (c : Cert) (own : Bool) (o : Nat) : Bool :=
  P.length = c.entry.length ∧ (P.zip c.entry).all (fun e => block c own o e.2 e.1)

structure Place where
  base : Ptr
  off : Nat

def Place.tag (l : Place) : Tag := l.base.tag

def Hushed (F : Tag → Prop) (m : Mem) (l : Place) (τ : Tag) : Prop :=
  Quiet F m l.base.block (l.base.off + l.off) l.base.tag τ

def Held (m : Mem) (l : Place) (v : Nat) : Prop := Keeps m l.base.block (l.base.off + l.off) l.base.tag v

structure Fits (F : Tag → Prop) (m : Mem) (l : Place) (c : Cls) (q : Ptr) : Prop where
  at_ : ∀ i, c.at? = some i →
    q.block = l.base.block ∧ q.off = l.base.off + i ∧ Above l.base.tag q.tag ∧ Old m q.tag
  view : c.view = true → Hushed F m l q.tag
  safe : c.safe = true → Hushed F m l q.tag ∧ Hushed F m l (rootOf q.tag)

structure Good (C : List Cls) (own : Bool) (l : Place) (f : Fact) (c : Conf) : Prop where
  marked : Marked c.mem l.base.block (l.base.off + l.off) l.base.tag
  old : Old c.mem l.base.tag
  root : l.base.tag ≠ []
  deep : own = false → 2 ≤ l.base.tag.length
  fresh : FreshAt c.mem l.base.block (l.base.off + l.off)
  regs : ∀ r q, c.ptrs r = some q → Fits c.fence c.mem l (cls C r) q
  known : f.loose = false → ∀ τ, c.known τ → Hushed c.fence c.mem l τ ∧ Hushed c.fence c.mem l (rootOf τ)
  same : ∀ r, f.same = some r → ∃ v, c.vals r = some v ∧ Held c.mem l v

theorem Fits.later {F : Tag → Prop} {m m' : Mem} {l : Place} {c : Cls} {q : Ptr}
    (h : Later m m') (hf : Fits F m l c q) : Fits F m' l c q :=
  ⟨fun i hi => have ⟨h1, h2, h3, h4⟩ := hf.at_ i hi; ⟨h1, h2, h3, h.old h4⟩, fun g => h.quiet (hf.view g),
    fun g => (hf.safe g).imp h.quiet h.quiet⟩

theorem Fits.wider {F G : Tag → Prop} {m : Mem} {l : Place} {c : Cls} {q : Ptr} (hf : Fits F m l c q)
    (hG : ∀ u, F u → G u) : Fits G m l c q :=
  ⟨hf.at_, fun g => (hf.view g).wider hG, fun g => (hf.safe g).imp (·.wider hG) (·.wider hG)⟩

theorem Fits.still {C : List Cls} {F : Tag → Prop} {m : Mem} {l : Place} {p : Nat} {q : Ptr}
    (hf : Fits F m l (cls C p) q) (h : still C p = true) : Hushed F m l q.tag := by
  simp only [Flow.still, Bool.or_eq_true] at h
  exact h.elim (fun g => (hf.safe g).1) hf.view

theorem moved {C : List Cls} {F : Tag → Prop} {d p k : Nat} {l : Place} {m : Mem} {q : Ptr}
    (h : moves C d p k = true) (hf : Fits F m l (cls C p) q) :
    ∀ i, (cls C d).at? = some i →
      q.block = l.base.block ∧ q.off + k = l.base.off + i ∧ Above l.base.tag q.tag ∧ Old m q.tag := by
  intro i hi
  simp only [moves, hi, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := hf.at_ _ h.2
  exact ⟨h1, by omega, h3, h4⟩

theorem missed {C : List Cls} {F : Tag → Prop} {o p n : Nat} {l : Place} {m : Mem} {q : Ptr}
    (h : misses C o p n = true) (hf : Fits F m l (cls C p) q) :
    q.block = l.base.block ∧ Old m q.tag ∧ ¬ (q.off ≤ l.base.off + o ∧ l.base.off + o < q.off + n) := by
  unfold misses at h
  split at h
  · cases h
  · rename_i i hi
    obtain ⟨h1, h2, _, h4⟩ := hf.at_ i hi
    simp only [decide_eq_true_eq] at h
    exact ⟨h1, h4, by omega⟩

theorem regs_put {C : List Cls} {F : Tag → Prop} {l : Place} {m : Mem} {ptrs : Nat → Option Ptr} {d : Nat} {r : Ptr}
    (h : ∀ i q, ptrs i = some q → Fits F m l (cls C i) q) (hr : Fits F m l (cls C d) r) :
    ∀ i q, upd ptrs d (some r) i = some q → Fits F m l (cls C i) q := by
  intro i q hq
  rcases Decidable.em (i = d) with rfl | hne
  · simp only [upd, ite_true, Option.some.injEq] at hq; subst hq; exact hr
  · simp only [upd, hne, ite_false] at hq; exact h i q hq

theorem vals_put {vals : Nat → Option Nat} {d r v w : Nat} (h : vals r = some v) (hne : r ≠ d) :
    upd vals d (some w) r = some v := by simp [upd, hne, h]

theorem Good.later {C : List Cls} {own : Bool} {l : Place} {f f' : Fact} {rest rest' : List Op} {next next' : List Nat}
    {m m' : Mem} {ptrs : Nat → Option Ptr} {vals vals' : Nat → Option Nat} {K F : Tag → Prop}
    (g : Good C own l f ⟨rest, next, m, ptrs, vals, K, F⟩) (h : Later m m') (hl : f'.loose = f.loose)
    (hs : ∀ r, f'.same = some r → ∃ v, vals' r = some v ∧ Held m' l v) :
    Good C own l f' ⟨rest', next', m', ptrs, vals', K, F⟩ :=
  ⟨h.marked g.marked, h.old g.old, g.root, g.deep, h.freshAt g.marked.1 g.fresh,
    fun r q hq => (g.regs r q hq).later h, fun hf τ hτ => (g.known (hl ▸ hf) τ hτ).imp h.quiet h.quiet, hs⟩

theorem Good.put {C : List Cls} {own : Bool} {l : Place} {f : Fact} {rest rest' : List Op} {next next' : List Nat}
    {m : Mem} {ptrs : Nat → Option Ptr} {vals : Nat → Option Nat} {K F : Tag → Prop} {d : Nat} {r : Ptr}
    (g : Good C own l f ⟨rest, next, m, ptrs, vals, K, F⟩) (hr : Fits F m l (cls C d) r) :
    Good C own l f ⟨rest', next', m, upd ptrs d (some r), vals, K, F⟩ :=
  ⟨g.marked, g.old, g.root, g.deep, g.fresh, regs_put g.regs hr, g.known, g.same⟩

theorem Good.wider {C : List Cls} {own : Bool} {l : Place} {f : Fact} {rest : List Op} {next : List Nat}
    {m : Mem} {ptrs : Nat → Option Ptr} {vals : Nat → Option Nat} {K F G : Tag → Prop}
    (g : Good C own l f ⟨rest, next, m, ptrs, vals, K, F⟩) (hG : ∀ u, F u → G u) :
    Good C own l f ⟨rest, next, m, ptrs, vals, K, G⟩ :=
  ⟨g.marked, g.old, g.root, g.deep, g.fresh, fun r q hq => (g.regs r q hq).wider hG,
    fun hf τ hτ => (g.known hf τ hτ).imp (·.wider hG) (·.wider hG), g.same⟩

theorem held_quiet {m m' : Mem} {l : Place} {v : Nat} {e : Event} (h : event m e = some m')
    (hw : ∀ p, ¬ Writes p e) (hv : Held m l v) : Held m' l v :=
  keeps_event h (fun p g _ _ => absurd g (hw p)) hv

theorem quiet_read {p q : Ptr} : ¬ Writes p (.deed (.access (.read q))) := by
  rintro ⟨v, h | h⟩ <;> cases h

theorem quiet_borrow {p q : Ptr} {n : Nat} {k : Perm} : ¬ Writes p (.deed (.borrow q n k)) := by
  rintro ⟨v, h | h⟩ <;> cases h

theorem quiet_alloc {p : Ptr} {n : Nat} : ¬ Writes p (.deed (.alloc n)) := by
  rintro ⟨v, h | h⟩ <;> cases h

theorem quiet_free {p q : Ptr} : ¬ Writes p (.deed (.free q)) := by
  rintro ⟨v, h | h⟩ <;> cases h

theorem read_event {m m' : Mem} {q : Ptr} {v : Nat} (h : m.read q = some (v, m')) :
    event m (.deed (.access (.read q))) = some m' := by simp [Invariants.event, deed, Mem.access, h]

theorem read_held {m m' : Mem} {l : Place} {q : Ptr} {v : Nat} (h : m.read q = some (v, m'))
    (hm : Marked m l.base.block (l.base.off + l.off) l.base.tag)
    (hb : q.block = l.base.block) (ho : q.off = l.base.off + l.off) : Held m' l v := by
  obtain ⟨s, ps, hs, _, hj, rfl⟩ := read_inv h
  rw [hb, ho] at hs ⊢
  obtain ⟨k, h1, h2⟩ := hm.2 s hs
  refine ⟨by rw [putSlot_length]; exact hm.1, fun s' hs' => ?_⟩
  rw [Mem.slotAt_putSlot_same hs] at hs'
  cases hs'
  obtain ⟨k', h3, h4, _⟩ := judge_read_keeps hj h1 h2
  exact ⟨k', h3, h4, .inr (.inl rfl)⟩

theorem Fits.child {C : List Cls} {F G : Tag → Prop} {d p n : Nat} {l : Place} {m m' : Mem} {q r : Ptr} {k : Perm}
    (h : m.borrow q n k = some (r, m')) (hm : moves C d p 0 = true) (hf : Fits F m l (cls C p) q)
    (hv : (cls C d).view = true → Hushed G m' l r.tag)
    (hs : (cls C d).safe = true → Hushed G m' l r.tag ∧ Hushed G m' l (rootOf r.tag)) : Fits G m' l (cls C d) r := by
  refine ⟨fun i hi => ?_, hv, hs⟩
  obtain ⟨h1, h2, h3, h4⟩ := moved hm hf i hi
  rw [borrow_ptr h]
  refine ⟨h1, h2, h3.trans (List.suffix_cons _ _), fun k hk => ?_⟩
  rw [borrow_next h]
  rcases List.mem_cons.mp hk with rfl | hk
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (h4 k hk)

theorem deep_root {F : Tag → Prop} {m : Mem} {l : Place} (h : 2 ≤ l.base.tag.length) (τ : Tag) :
    Hushed F m l (rootOf τ) :=
  .inl (.inl (fun g => by have := g.length_le; have := rootOf_length τ; omega))

theorem root_child {F G : Tag → Prop} {m m' : Mem} {l : Place} {q r : Ptr} {n : Nat} {k : Perm}
    (h : m.borrow q n k = some (r, m')) (hF : ∀ u, F u → G u) (hr : Hushed G m' l r.tag)
    (hq : Hushed F m l (rootOf q.tag)) : Hushed G m' l (rootOf r.tag) := by
  rw [borrow_ptr h] at hr ⊢
  cases ht : q.tag with
  | nil => simp only [ht] at hr ⊢; exact hr
  | cons n τ => rw [ht] at hq; exact (quiet_event (borrow_event h) hq).wider hF

theorem share_quiet {C : List Cls} {F : Tag → Prop} {p n : Nat} {cell : Bool} {l : Place} {m m' : Mem} {q r : Ptr}
    (h : m.borrow q n (shareKind cell) = some (r, m')) (ho : Old m l.base.tag)
    (hr : FreshAt m l.base.block (l.base.off + l.off)) (hb : l.base.block < m.blocks.length)
    (hf : Fits F m l (cls C p) q) (hp : glances C l.off p n cell = true) :
    Hushed (fun u => F u ∨ u = r.tag) m' l r.tag := by
  have away : Old m q.tag → ¬ (q.off ≤ l.base.off + l.off ∧ l.base.off + l.off < q.off + n) →
      Hushed (fun u => F u ∨ u = r.tag) m' l r.tag := fun h4 g =>
    have ha := absent_new h hr hb h4 (fun _ g1 g2 => absurd ⟨g1, g2⟩ g)
    .inr ⟨ha, r.tag, .inr rfl, Above.refl _, ha⟩
  simp only [glances, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hp
  rcases hp with (hp | hp) | ⟨rfl, hp⟩
  · exact (quiet_child h ho hr (hf.still hp)).wider (fun _ => .inl)
  · obtain ⟨_, h2, h3⟩ := missed hp hf
    exact away h2 h3
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hp
    obtain ⟨h1, h2, h3, h4⟩ := hf.at_ i hi
    rcases Decidable.em (q.off ≤ l.base.off + l.off ∧ l.base.off + l.off < q.off + n) with g | g
    · rw [borrow_ptr h]
      refine .inl (.inr ⟨m.next :: q.tag, Above.refl _, by rw [borrow_length h]; exact hb, fun s' hs' => ?_⟩)
      cases hs : m.slotAt l.base.block (l.base.off + l.off) with
      | none => rw [event_none (borrow_event h) hb hs] at hs'; cases hs'
      | some s =>
        rw [borrow_covers h hs h1 g.1 g.2] at hs'
        cases hs'
        exact ⟨.frozen, List.mem_cons_self, .inl rfl⟩
    · exact away h4 g

theorem promise_holds {C : List Cls} {F : Tag → Prop} {l : Place} {m m' : Mem} {ptrs : Nat → Option Ptr}
    {keeps : Option (Nat × Nat)} {v : Nat} (hk : kept C l.off keeps = true) (hp : Promised keeps ptrs m m')
    (hr : ∀ a q, ptrs a = some q → Fits F m l (cls C a) q)
    (hm : Marked m' l.base.block (l.base.off + l.off) l.base.tag)
    (hl : Lost m l.base.block (l.base.off + l.off) l.base.tag → Lost m' l.base.block (l.base.off + l.off) l.base.tag)
    (hv : Held m l v) : Held m' l v := by
  match keeps, hk with
  | some (a, k), hk =>
    simp only [kept, decide_eq_true_eq] at hk
    obtain ⟨q, w, hq, h3, h4⟩ := hp a k rfl
    obtain ⟨h1, h2, _⟩ := (hr a q hq).at_ _ hk.1
    have he : q.off + k = l.base.off + l.off := by omega
    rw [h1, he] at h3 h4
    obtain ⟨s, hs, hsv⟩ := Option.bind_eq_some_iff.mp h3
    obtain ⟨s', hs', hsv'⟩ := Option.bind_eq_some_iff.mp h4
    obtain ⟨j, h5, h6, h7⟩ := hv.2 s hs
    refine ⟨hm.1, fun s₂ hs₂ => ?_⟩
    rw [hs'] at hs₂
    cases hs₂
    rcases h7 with rfl | h7 | h7
    · exact ⟨.dead, (hl ⟨hv.1, fun s₂ hs₂ => by rw [hs] at hs₂; cases hs₂; exact h5⟩).2 s' hs', by simp, .inl rfl⟩
    · rw [hsv] at h7
      cases h7
      obtain ⟨j', h8, h9⟩ := hm.2 s' hs'
      exact ⟨j', h8, h9, .inr (.inl hsv')⟩
    · rw [hsv] at h7; cases h7

theorem given_some {ptrs : Nat → Option Ptr} {args : List Nat} {a : Nat} {q : Ptr}
    (h : given ptrs args a = some q) : a ∈ args ∧ ptrs a = some q := by
  unfold given at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

theorem lends_iff {lent : List (Nat × Nat)} {a : Nat} : lends lent a = true ↔ ∃ n, (a, n) ∈ lent := by
  simp [lends]

theorem call_good {C : List Cls} {own : Bool} {l : Place} {f f' : Fact} {args : List Nat} {lent : List (Nat × Nat)}
    {keeps : Option (Nat × Nat)} {rest : List Op} {next : List Nat} {m m' : Mem} {ptrs : Nat → Option Ptr}
    {vals : Nat → Option Nat} {K F K' K'' : Tag → Prop} (hop : op C own l.off f (.call args lent keeps) = some f')
    (hr : Roams (Allowed F (Rooted (Openly K (given ptrs args) lent)) (given ptrs args) lent m)
      (Rooted (fun τ => K τ ∨ Passed (given ptrs args) τ)) m K' m')
    (hp : Promised keeps ptrs m m') (hK : ∀ τ, K'' τ → Born m m' (Rooted (Openly K (given ptrs args) lent)) τ)
    (g : Good C own l f ⟨.call args lent keeps :: rest, next, m, ptrs, vals, K, F⟩) :
    Good C own l f' ⟨rest, next, m', ptrs, vals, K'', F⟩ := by
  simp only [op, Option.some.injEq] at hop
  subst hop
  have open_quiet : f.loose = false → (∀ a ∈ args, (cls C a).safe = true ∨ lends lent a = true) →
      ∀ κ, Rooted (Openly K (given ptrs args) lent) κ → Hushed F m l κ := by
    intro hf ha κ hκ
    obtain ⟨σ, hσ, hκ⟩ := hκ
    have both : Hushed F m l σ ∧ Hushed F m l (rootOf σ) := by
      rcases hσ with hσ | ⟨a, q, hq, hn, rfl⟩
      · exact g.known hf σ hσ
      · obtain ⟨h1, h2⟩ := given_some hq
        rcases ha a h1 with h | h
        · exact (g.regs a q h2).safe h
        · obtain ⟨n, hn'⟩ := lends_iff.mp h
          exact absurd hn' (hn n)
    rcases hκ with rfl | rfl
    · exact both.1
    · exact both.2
  refine ⟨hr.later.marked g.marked, hr.later.old g.old, g.root, g.deep, hr.later.freshAt g.marked.1 g.fresh,
    fun i q hq => (g.regs i q hq).later hr.later, ?_, ?_⟩
  · intro hf τ hτ
    simp only [Bool.or_eq_false_iff] at hf
    have hq := open_quiet hf.1 (fun a ha => by
      have := List.any_eq_false.mp hf.2 a ha
      simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false] at this
      cases hs : (cls C a).safe with
      | true => exact .inl rfl
      | false => exact .inr (this hs))
    exact ⟨quiet_born hr.later g.old g.root g.fresh hq (hK τ hτ),
      quiet_born hr.later g.old g.root g.fresh hq (hK τ hτ).root_of⟩
  · intro i hi
    simp only at hi
    split at hi
    · cases hi
    · rename_i hc
      obtain ⟨v, hv, hheld⟩ := g.same i hi
      refine ⟨v, hv, ?_⟩
      cases hk : kept C l.off keeps with
      | true => exact promise_holds hk hp g.regs (hr.later.marked g.marked) hr.later.lost hheld
      | false =>
        simp only [hk, Bool.not_false, Bool.and_true, Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        obtain ⟨hf, hq⟩ := hc
        have quiet : ∀ a ∈ args, (cls C a).safe = true ∨
            (lends lent a = true ∧ ((cls C a).view = true ∨ ∀ s ∈ lent, s.1 = a → misses C l.off a s.2 = true)) := by
          intro a ha
          have := List.any_eq_false.mp hq a ha
          simp only [quietArg, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true,
            List.all_eq_true, decide_eq_true_eq] at this
          exact this.imp (fun h => h)
            (fun h => ⟨h.1, h.2.imp (fun h => h) (fun h s hs e => (h s hs).resolve_left (fun g => g e))⟩)
        refine hr.carries (O := Rooted (fun τ => K τ ∨ Passed (given ptrs args) τ)) (Q := fun m => Held m l v) (.refl _)
          (fun τ hτ => .known hτ) (fun hl he hE _ hh => keeps_event he (fun p hw hb ho => ?_) hh) hheld
        rcases hE.2 p hw with h | ⟨a, n, q, hn, hq', hm, hb', h1, h2⟩
        · exact quiet_write he hw hE.1 hb ho
            (quiet_born hl g.old g.root g.fresh (open_quiet hf (fun a ha => (quiet a ha).imp_right And.left)) h)
        · obtain ⟨ha, hqa⟩ := given_some hq'
          have through : Hushed F m l q.tag → Harmless _ l.base.block (l.base.off + l.off) l.base.tag p.tag :=
            fun h => quiet_write he hw hE.1 hb ho (quiet_minted hl g.old g.fresh h hm)
          rcases quiet a ha with h | ⟨_, h | h⟩
          · exact through ((g.regs a q hqa).safe h).1
          · exact through ((g.regs a q hqa).view h)
          · have := (missed (h _ hn rfl) (g.regs a q hqa)).2.2
            exact absurd ⟨by omega, by omega⟩ this

theorem stored_good {C : List Cls} {l : Place} {f : Fact} {p : Nat} {xs : List (Option Nat)} {vs : List Nat}
    {m m' : Mem} {q : Ptr} {vals : Nat → Option Nat} {F : Tag → Prop} {r : Nat}
    (hq : Fits F m l (cls C p) q) (hx : Named vals xs vs) (hw : Pours F m q vs m')
    (hm : Marked m l.base.block (l.base.off + l.off) l.base.tag)
    (hs : ∀ r, f.same = some r → ∃ v, vals r = some v ∧ Held m l v) (h : stored C l.off f p xs = some r) :
    ∃ v, vals r = some v ∧ Held m' l v := by
  unfold stored at h
  split at h
  · rename_i i hi
    obtain ⟨h1, h2, _⟩ := hq.at_ i hi
    split at h
    · rename_i hc
      obtain ⟨hl, hx⟩ := hx
      obtain ⟨v, h3, h4⟩ := hx (l.off - i) r (Option.join_eq_some_iff.mp h)
      refine ⟨v, h4, hw.hits hm h1 (by omega) ?_⟩
      rw [show l.base.off + l.off - q.off = l.off - i by omega]
      exact h3
    · rename_i hc
      obtain ⟨v, h3, h4⟩ := hs r h
      refine ⟨v, h3, hw.misses (fun j hj _ ho => absurd ?_ hc) h4⟩
      have := hx.1
      omega
  · split at h
    · rename_i hc
      obtain ⟨v, h3, h4⟩ := hs r h
      exact ⟨v, h3, hw.misses (fun _ _ _ _ => hq.still hc) h4⟩
    · cases h

theorem op_good {C : List Cls} {own : Bool} {l : Place} {P : Prog} {f f' : Fact} {x : Op} {rest : List Op} {next : List Nat}
    {m : Mem} {ptrs : Nat → Option Ptr} {vals : Nat → Option Nat} {K F : Tag → Prop} {c' : Conf}
    (hop : op C own l.off f x = some f') (hs : Step P ⟨x :: rest, next, m, ptrs, vals, K, F⟩ c')
    (g : Good C own l f ⟨x :: rest, next, m, ptrs, vals, K, F⟩) :
    c'.rest = rest ∧ c'.next = next ∧ Good C own l f' c' := by
  cases hs with
  | @load d p same _ _ _ m' _ _ _ _ q v hq hr =>
    refine ⟨rfl, rfl, ?_⟩
    have he := read_event hr
    simp only [op] at hop
    split at hop
    · simp only [Option.some.injEq] at hop
      subst hop
      refine g.later (.one he) rfl (fun r h => ?_)
      simp only at h
      split at h
      · rename_i hit
        obtain ⟨h1, h2, _⟩ := (g.regs p q hq).at_ _ hit
        have hv := read_held hr g.marked h1 h2
        split at h
        · cases h
          exact ⟨v, by simp [upd], hv⟩
        · rename_i hne
          obtain ⟨w, h3, h4⟩ := g.same r h
          have hrd : r ≠ d := fun e => hne (.inr (e ▸ h))
          exact ⟨w, vals_put h3 hrd, held_quiet he (fun _ => quiet_read) h4⟩
      · split at h
        · cases h
        · rename_i hne
          obtain ⟨w, h3, h4⟩ := g.same r h
          exact ⟨w, vals_put h3 (fun e => hne (e ▸ h)), held_quiet he (fun _ => quiet_read) h4⟩
    · cases hop
  | @store p xs vs _ _ _ m' _ _ _ _ q hq hx hw =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [op, Option.some.injEq] at hop
    subst hop
    exact g.later hw.later rfl (fun r h => stored_good (g.regs p q hq) hx hw g.marked g.same h)
  | @fill p vs _ _ _ m' _ _ _ _ q hq hw =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [op, Option.some.injEq] at hop
    subst hop
    refine g.later hw.later rfl (fun r h => ?_)
    simp only at h
    split at h
    · rename_i hc
      obtain ⟨v, h3, h4⟩ := g.same r h
      exact ⟨v, h3, hw.misses (fun _ _ _ _ => (g.regs p q hq).still hc) h4⟩
    · cases h
  | @shift d p k _ _ _ _ _ _ _ q hq =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [op] at hop
    split at hop
    · rename_i hc
      cases hop
      have hf := g.regs p q hq
      exact g.put ⟨moved hc.1 hf, fun h => hf.still (hc.2.1 h), fun h => hf.safe (hc.2.2 h)⟩
    · cases hop
  | @share d p n cell _ _ _ m' _ _ _ _ q r hq hb =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [op] at hop
    split at hop
    · rename_i hc
      cases hop
      have hf := g.regs p q hq
      have he := borrow_event hb
      have g' : Good C own l f ⟨rest, next, m', ptrs, vals, K, F⟩ := g.later (.one he) rfl
        (fun r h => (g.same r h).imp (fun w h' => ⟨h'.1, held_quiet he (fun _ => quiet_borrow) h'.2⟩))
      exact (g'.wider (fun _ => .inl)).put
        (Fits.child hb hc.1 hf (fun h => share_quiet hb g.old g.fresh g.marked.1 hf (hc.2.1 h)) (fun h => by
          rcases hc.2.2 h with h | ⟨h1, h2⟩
          · have h3 := (quiet_child hb g.old g.fresh (hf.safe h).1).wider (G := fun u => F u ∨ u = r.tag) (fun _ => .inl)
            exact ⟨h3, root_child hb (fun _ => .inl) h3 (hf.safe h).2⟩
          · exact ⟨share_quiet hb g.old g.fresh g.marked.1 hf h2, deep_root (g.deep h1) _⟩))
    · cases hop
  | @lend d p n _ _ _ m' _ _ _ _ q r hq hb =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [op] at hop
    split at hop
    · rename_i hc
      cases hop
      have hf := g.regs p q hq
      have he := borrow_event hb
      have g' : Good C own l f ⟨rest, next, m', ptrs, vals, K, F⟩ := g.later (.one he) rfl
        (fun r h => (g.same r h).imp (fun w h' => ⟨h'.1, held_quiet he (fun _ => quiet_borrow) h'.2⟩))
      exact g'.put (Fits.child hb hc.1 hf (fun h => quiet_child hb g.old g.fresh (hf.still (hc.2.1 h))) (fun h =>
        have h3 := quiet_child hb g.old g.fresh (hf.safe (hc.2.2 h)).1
        ⟨h3, root_child hb (fun _ h => h) h3 (hf.safe (hc.2.2 h)).2⟩))
    · cases hop
  | @fresh d n =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [op] at hop
    split at hop
    · rename_i hc
      cases hop
      have he : event m (.deed (.alloc n)) = some (m.alloc n).2 := rfl
      have g' : Good C own l f ⟨rest, next, (m.alloc n).2, ptrs, vals, K, F⟩ := g.later (.one he) rfl
        (fun r h => (g.same r h).imp (fun w h' => ⟨h'.1, held_quiet he (fun _ => quiet_alloc) h'.2⟩))
      have hr : Hushed F (m.alloc n).2 l [m.next] := .inl (harmless_event he (harmless_root g.old g.root))
      exact g'.put ⟨fun i hi => (by rw [hc] at hi; cases hi), fun _ => hr, fun _ => ⟨hr, hr⟩⟩
    · cases hop
  | @fetch d _ _ _ _ _ _ _ q hq =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [op] at hop
    split at hop
    · rename_i hc
      cases hop
      have hk : f.loose = false → Hushed F m l q.tag ∧ Hushed F m l (rootOf q.tag) := by
        intro hf
        obtain ⟨κ, h1, h2 | h2⟩ := hq
        · rw [h2]; exact g.known hf κ h1
        · rw [h2, rootOf_twice]; exact ⟨(g.known hf κ h1).2, (g.known hf κ h1).2⟩
      exact g.put ⟨fun i hi => (by rw [hc.1] at hi; cases hi), fun h => (hk (hc.2.1 h)).1, fun h => hk (hc.2.2 h)⟩
    · cases hop
  | @stash p _ _ _ _ _ _ _ q hq =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [op, Option.some.injEq] at hop
    subst hop
    refine ⟨g.marked, g.old, g.root, g.deep, g.fresh, g.regs, fun h τ hτ => ?_, g.same⟩
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    rcases hτ with hτ | rfl
    · exact g.known h.1 τ hτ
    · exact (g.regs p q hq).safe h.2
  | @number d p v _ _ _ _ _ _ _ q hq =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [op, Option.some.injEq] at hop
    subst hop
    refine ⟨g.marked, g.old, g.root, g.deep, g.fresh, g.regs, fun h τ hτ => ?_, fun r h => ?_⟩
    · simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
      rcases hτ with hτ | rfl
      · exact g.known h.1 τ hτ
      · exact (g.regs p q hq).safe h.2
    · simp only at h
      split at h
      · cases h
      · rename_i hne
        obtain ⟨w, h3, h4⟩ := g.same r h
        exact ⟨w, vals_put h3 (fun e => hne (e ▸ h)), h4⟩
  | @free p _ _ _ m' _ _ _ _ q hq hf =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [op, Option.some.injEq] at hop
    subst hop
    have he : event m (.deed (.free q)) = some m' := hf
    exact g.later (.one he) rfl
      (fun r h => (g.same r h).imp (fun w h' => ⟨h'.1, held_quiet he (fun _ => quiet_free) h'.2⟩))
  | call hr hp _ hK => exact ⟨rfl, rfl, call_good hop hr hp hK g⟩

def Sound (c : Cert) (own : Bool) (l : Place) (x : Conf) : Prop :=
  ∃ f f', Good c.regs own l f x ∧ ops c.regs own l.off f x.rest = some f' ∧ edges c.entry f' x.next = true

theorem Good.weaker {C : List Cls} {own : Bool} {l : Place} {f f' : Fact} {c : Conf}
    (g : Good C own l f c) (h : fits f' f = true) :
    Good C own l f' c := by
  simp only [fits, decide_eq_true_eq] at h
  refine ⟨g.marked, g.old, g.root, g.deep, g.fresh, g.regs, fun hl => g.known ?_, fun r hr => ?_⟩
  · cases hf : f.loose with
    | false => rfl
    | true => rw [h.2 hf] at hl; cases hl
  · rcases h.1 with h | h
    · rw [h] at hr; cases hr
    · exact g.same r (h ▸ hr)

theorem checked_block {P : Prog} {c : Cert} {own : Bool} {o j : Nat} {B : Block} {f : Fact} (h : check P c own o = true)
    (hB : P[j]? = some B) (hf : c.entry[j]? = some f) : block c own o f B = true := by
  simp only [check, decide_eq_true_eq] at h
  have h2 := List.all_eq_true.mp h.2 (B, f) (by
    refine List.mem_of_getElem? (i := j) ?_
    rw [List.getElem?_zip_eq_some]
    exact ⟨hB, hf⟩)
  exact h2

theorem step_sound {P : Prog} {c : Cert} {own : Bool} {l : Place} {x y : Conf} (h : check P c own l.off = true)
    (hs : Step P x y) (g : Sound c own l x) : Sound c own l y := by
  obtain ⟨f, f', hg, ho, he⟩ := g
  obtain ⟨rest, next, m, ptrs, vals, K, F⟩ := x
  cases rest with
  | cons o rest =>
    obtain ⟨f₁, h1, h2⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨hr, hn, hg'⟩ := op_good h1 hs hg
    exact ⟨f₁, f', hg', by rw [hr]; exact h2, by rw [hn]; exact he⟩
  | nil =>
    cases hs with
    | @jump _ _ _ _ _ _ j B hj hB =>
      simp only [ops, Option.some.injEq] at ho
      subst ho
      have h1 := List.all_eq_true.mp he j hj
      split at h1
      · rename_i e hE
        have h2 := checked_block h hB hE
        unfold block at h2
        split at h2
        · rename_i f₂ hf₂
          have g' := hg.weaker h1
          exact ⟨e, f₂, ⟨g'.marked, g'.old, g'.root, g'.deep, g'.fresh, g'.regs, g'.known, g'.same⟩, hf₂, h2⟩
        · cases h2
      · cases h1

theorem steps_sound {P : Prog} {c : Cert} {own : Bool} {l : Place} {x y : Conf} (h : check P c own l.off = true)
    (hs : Steps P x y) (g : Sound c own l x) : Sound c own l y := by
  induction hs with
  | refl => exact g
  | tail _ h2 ih => exact step_sound h h2 ih

theorem claim_right {c : Cert} {own : Bool} {l : Place} {d p r : Nat} {rest : List Op} {next : List Nat} {m m' : Mem}
    {ptrs : Nat → Option Ptr} {vals : Nat → Option Nat} {K F : Tag → Prop} {q : Ptr} {w : Nat}
    (g : Sound c own l ⟨.load d p (some r) :: rest, next, m, ptrs, vals, K, F⟩) (hq : ptrs p = some q)
    (hr : m.read q = some (w, m')) : vals r = some w := by
  obtain ⟨f, f', hg, ho, _⟩ := g
  obtain ⟨f₁, h1, _⟩ := Option.bind_eq_some_iff.mp ho
  simp only [op] at h1
  split at h1
  · rename_i hc
    rcases hc with hc | ⟨hit, hc⟩
    · cases hc
    · obtain ⟨h2, h3, h4, _⟩ := (hg.regs p q hq).at_ _ hit
      obtain ⟨v, h5, h6⟩ := hg.same r hc
      unfold Held at h6
      rw [← h2, ← h3] at h6
      rw [keeps_read h6 hr h4]; exact h5
  · cases h1

end Invariants.Flow
