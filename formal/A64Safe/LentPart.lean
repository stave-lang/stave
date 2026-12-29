import A64Safe.Lent

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Lent

open A64 A64Run

def okBase (p : Plan) (c : Cfg) (rs : List Rng) : Bool :=
  c.sk.isEmpty && c.cut == 0 && decide (rs.length = p.ws.length) && p.B.all (fun b => ebelow p.ws.length b.1 && ebelow p.ws.length b.2) &&
    decide (c.ps[0]? = some (p.ws ++ p.ws)) && (decide (0 < c.ps.length) &&
  match c.ps[0]?, c.invs[0]? with
  | some ws, some I => free ws I.bs (first p rs).rs && I.fs.all (fun f => (first p rs).fs.contains f && rankBelow ws.length [(f.w, f.l)]) && decide (I.z = 0 ∧ I.up = [])
  | _, _ => false)

def okAt (p : Plan) (bs : List Blk) (c : Cfg) (h : Nat) : Bool := headOk c h (split c (A64Safe.body (quests p bs c) h))

theorem ok_of {p : Plan} {bs : List Blk} {c : Cfg} {rs : List Rng} {n : Nat} (hn : c.ps.length = n) (h0 : okBase p c rs = true)
    (h1 : ∀ h, h < n → okAt p bs c h = true) : ok p bs c rs = true := by
  subst hn
  simp only [okBase, Bool.and_eq_true] at h0
  simp only [ok, passes, Bool.and_eq_true]
  exact ⟨h0.1, ⟨h0.2.1, List.all_eq_true.2 fun h hh => h1 h (List.mem_range.1 hh)⟩, h0.2.2⟩

theorem upto {P : Nat → Prop} {n : Nat} (h : P n) (t : ∀ k, k < n → P k) : ∀ k, k < n + 1 → P k := fun k hk =>
  (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (t k) fun e => e ▸ h

theorem upto_none {P : Nat → Prop} : ∀ k, k < 0 → P k := fun _ hk => absurd hk (Nat.not_lt_zero _)

def onlyAt (c : Cfg) (h : Nat) (fs : List Fact) : Cfg := { c with invs := c.invs.modify h fun I => { I with fs := fs } }

def withFacts (c : Cfg) (l : List (Nat × Fact)) : Cfg :=
  { c with invs := c.invs.zipIdx.map fun (I, h) => { I with fs := l.filterMap fun q => if q.1 == h then some q.2 else none } }

def sweep {α : Type} (good : List α → Bool) (n : Nat) : Nat → List α → List α → Nat → List α × Nat
  | 0, kept, rest, fuel => (kept ++ rest, fuel)
  | s + 1, kept, rest, fuel =>
    if rest.isEmpty || fuel == 0 then (kept ++ rest, fuel) else
    let late := rest.drop n
    if good (kept ++ late) then sweep good n s kept late (fuel - 1) else sweep good n s (kept ++ rest.take n) late (fuel - 1)

def thinner {α : Type} (good : List α → Bool) : Nat → Nat → List α → Nat → List α
  | 0, _, l, _ => l
  | s + 1, n, l, fuel =>
    if n == 0 || fuel == 0 then l else
    let (l, fuel) := sweep good n (l.length + 1) [] l fuel
    thinner good s (n / 2) l fuel

def lean1 (p : Plan) (bs : List Blk) (c : Cfg) (h : Nat) : Cfg :=
  if h == 0 then c else match c.invs[h]? with
  | none => c
  | some I =>
    let fs := I.fs.eraseDups
    let wide (f : Fact) : Nat := if f.lo == 0 && f.hi == 0 then 1 else 0
    let fs := (fs.filter (wide · == 0)) ++ (fs.filter (wide · == 1))
    let good (l : List Fact) : Bool := okAt p bs (onlyAt c h l) h
    if !good fs then c else onlyAt c h (thinner good 12 ((fs.length + 1) / 2) fs 60)

def leanAll (p : Plan) (bs : List Blk) (n : Nat) (c : Cfg) : Cfg :=
  (List.range n).foldl (fun c _ => (List.range bs.length).reverse.foldl (lean1 p bs) c) c

def point (f : Fact) : Bool := f.lo == 0 && f.hi == 0 || f.lo == f.hi

def turned (f : Fact) : List (Nat × Nat) := ((f.l.scale minus1).norm f.w).l

def says (g f : Fact) : Bool :=
  g.w == f.w && (f.l.l == g.l.l && point f && point g || turned g == f.l.l && (point f && point g || 1 ≤ g.lo && 1 ≤ f.lo && f.l.c == 0 && g.l.c == 0 && f.lo + g.hi == 2 ^ f.w.bits))

def edgeOf (f : Fact) : Option (Nat × Nat) :=
  match f.l.l with
  | [(i, a), (j, b)] => if point f && (a + b) % 2 ^ f.w.bits == 0 && (a == 1 || b == 1) then some (min i j, max i j) else none
  | _ => none

def star (fs : List Fact) : List Fact :=
  let es := fs.filterMap fun f => (edgeOf f).map fun e => (e, f)
  let es := es.mergeSort fun a b => a.1.1 < b.1.1 || a.1.1 == b.1.1 && a.1.2 ≤ b.1.2
  let r := es.foldl (fun (t : List (List Nat) × List Fact) (e, f) =>
    let at_ (i : Nat) := (t.1.find? (·.contains i)).getD [i]
    let a := at_ e.1
    let b := at_ e.2
    if a == b then t else ((a ++ b) :: t.1.filter (fun c => c != a && c != b), t.2 ++ [f])) ([], [])
  r.2

def lighter (fs : List Fact) : List Fact :=
  let fs := (fs.eraseDups.filter fun f => f.hi - f.lo < 2 ^ 62 || 1 ≤ f.lo).mergeSort fun a b => a.hi - a.lo ≤ b.hi - b.lo
  let fs := fs.foldl (fun kept f => if kept.any (says · f) then kept else kept ++ [f]) []
  star (fs.filter (·.w == .x)) ++ star (fs.filter (·.w == .w)) ++ fs.filter fun f => (edgeOf f).isNone

def lighten (p : Plan) (bs : List Blk) (c : Cfg) : Cfg :=
  let hs := List.range bs.length
  let slim := hs.foldl (fun c h => if h == 0 then c else match c.invs[h]? with | some I => onlyAt c h (lighter I.fs) | none => c) c
  hs.foldl (fun s h => if h == 0 || okAt p bs s h then s else match c.invs[h]? with | some I => onlyAt s h I.fs | none => s) slim

def partSrc (f rs : String) (n : Nat) : String :=
  let one (h : Nat) : String := s!"theorem {f}.lends_{h} : A64Safe.Lent.okAt {f}.lent {f}.blocks {f}.keeps {h} = true := by kernel_rfl\n\n"
  let all := (List.range n).foldl (fun t h => s!"(A64Safe.Lent.upto {f}.lends_{h} {t})") "A64Safe.Lent.upto_none"
  s!"theorem {f}.lends_base : A64Safe.Lent.okBase {f}.lent {f}.keeps {rs} = true := by kernel_rfl\n\n" ++
    String.join ((List.range n).map one) ++
    s!"theorem {f}.lends : A64Safe.Lent.ok {f}.lent {f}.blocks {f}.keeps {rs} = true :=\n  A64Safe.Lent.ok_of (n := {n}) rfl {f}.lends_base {all}\n\n"

end A64Safe.Lent
