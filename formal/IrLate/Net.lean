import IrLate.Web
set_option autoImplicit false

namespace Ir.Late

open Elide

abbrev Point := Nat × Int

def Point.read (p : Point) (e : Env) : Int := readAt e p.1 + p.2

def point (T : Types) : Opnd → Option Point
  | .val v => some (spot v, 0)
  | .int z none => some (0, z)
  | .int z (some t) => match T.key t with
    | .int _ _ => some (0, z)
    | _ => none
  | _ => none

def under (p q : Point) (k : Int) : Link := .le p.1 q.1 (p.2 - q.2 + k)
def even (p q : Point) : List Link := [under p q 0, under q p 0]
def other (p q : Point) : Link := .ne p.1 q.1 (p.2 - q.2)
def total (r : Vid) (p q : Point) : Link := .gap p.1 (spot r) q.1 (-p.2 - q.2)
def rest (r : Vid) (p q : Point) : Link := .gap (spot r) p.1 q.1 (p.2 - q.2)

def away (r : Vid) (p : Nat) : Bool := p % 3 == 0 || p / 3 != r
def Link.free (r : Vid) (l : Link) : Bool := l.spots.all (away r)
def known (n : Std.TreeMap Vid Unit) (l : Link) : Bool := l.spots.all fun p => p == 0 || n.contains (p / 3)

def poleSpot (p : Pole) : Nat := if p.1 then lenSpot p.2 else spot p.2
def Tie.link (t : Tie) : Link := .le (poleSpot t.lo) (poleSpot t.hi) t.k

structure Clue where
  on : Vid
  yes : List Link
  no : List Link
deriving DecidableEq, Repr

def Clue.free (r : Vid) (c : Clue) : Bool := c.on != r && c.yes.all (Link.free r) && c.no.all (Link.free r)

structure Net where
  links : List Link := []
  clues : List Clue := []
deriving Repr

def fresh (T : Types) (r : Vid) (o : Opnd) : Option Point := (point T o).filter fun p => away r p.1

def times (r : Vid) (p q : Point) : List Link :=
  if q.1 == 0 && p.2 == 0 && decide (0 ≤ q.2) then [.mul (spot r) p.1 q.2]
  else if p.1 == 0 && q.2 == 0 && decide (0 ≤ p.2) then [.mul (spot r) q.1 p.2]
  else if p.2 == 0 && q.2 == 0 then [.area (spot r) p.1 q.1] else []

def round (r : Vid) (c m : Int) (p q : Point) : List Link := if q.1 == 0 then [.turn (spot r) p.1 (p.2 + c * q.2 + (if c < 0 then m else 0)) m] else []

def short (S : Opnd → Option Box) (t : IT) (a b : Opnd) : Bool := !t.signed && match S a, S b with
  | some a, some b => decide (0 ≤ a.1) && decide (a.2 < 2 ^ t.bits) && decide (0 ≤ b.1) && decide (b.2 < 2 ^ t.bits)
  | _, _ => false

def pair (T : Types) (r : Vid) (f : Point → Point → List Link) : Opnd → Opnd → List Link := fun a b =>
  match fresh T r a, fresh T r b with
  | some p, some q => f p q
  | _, _ => []

def gains (T : Elide.Tab) (S : Opnd → Option Box) (i : Inst) (r : Vid) : List Link :=
  (ties T S i r).map Tie.link ++ if !ties.num T i then [] else
  match i.op, i.args with
  | .arith .add, [a, b] => pair T.B.types r (fun p q => [total r p q]) a b
  | .arith .sub, [a, b] => pair T.B.types r (fun p q => [rest r p q]) a b
  | .arith .mul, [a, b] => pair T.B.types r (times r) a b
  | .total .addWrap, [a, b] => if tieWrap S (ties.it T i) .addWrap a b then pair T.B.types r (fun p q => [total r p q]) a b
    else if short S (ties.it T i) a b then pair T.B.types r (round r 1 (2 ^ (ties.it T i).bits)) a b else []
  | .total .subWrap, [a, b] => if tieWrap S (ties.it T i) .subWrap a b then pair T.B.types r (fun p q => [rest r p q]) a b
    else if short S (ties.it T i) a b then pair T.B.types r (round r (-1) (2 ^ (ties.it T i).bits)) a b else []
  | .cast .exact, [a] | .cast .wrap, [a] => if ((S a).bind (inside (ties.it T i))).isSome then pair T.B.types r (fun p _ => even (spot r, 0) p) a a else []
  | _, _ => []

def certain (T : Types) (K : Kinds) : Opnd → Bool
  | .int z t => (point T (.int z t)).isSome
  | .val v => match K[v]? with
    | some t => match T.key t with
      | .int _ _ | .bool => true
      | _ => false
    | none => false
  | _ => false

def cluesOf (r : Vid) (o : Total) (p q : Point) (sure : Bool) : List Clue :=
  match o with
  | .lt => [⟨r, [under p q 1], [under q p 0]⟩]
  | .le => [⟨r, [under p q 0], [under q p 1]⟩]
  | .gt => [⟨r, [under q p 1], [under p q 0]⟩]
  | .ge => [⟨r, [under q p 0], [under p q 1]⟩]
  | .eq => [⟨r, even p q, if sure then [other p q] else []⟩]
  | .ne => [⟨r, if sure then [other p q] else [], even p q⟩]
  | _ => []

def clueOf (T : Elide.Tab) (K : Kinds) (i : Inst) (r : Vid) : List Clue :=
  match i.op, T.B.types.key (i.ty.getD 0), i.args with
  | .total o, .bool, [a, b] => if T.calm i.tys then match fresh T.B.types r a, fresh T.B.types r b with
      | some p, some q => cluesOf r o p q (certain T.B.types K a || certain T.B.types K b)
      | _, _ => []
    else []
  | _, _, _ => []

def wall (r : Vid) : Option Box → List Link
  | some b => [.le 0 (spot r) b.1, .le (spot r) 0 (-b.2)]
  | none => []

def Net.after (T : Elide.Tab) (K : Kinds) (n : Std.TreeMap Vid Unit) (c d : Scene) (N : Net) (i : Inst) : Net :=
  match i.res with
  | none => match i.op, i.args with
    | .checkBounds, [a, b] => match point T.B.types a, point T.B.types b with
      | some p, some q => if known n (under p q 1) then { N with links := under p q 1 :: N.links } else N
      | _, _ => N
    | _, _ => N
  | some r =>
    { links := (if n.contains r && clear i.op then (gains T (side T.B.types c.now K) i r).filter (known n) ++ wall r d.now[r]? else []) ++ N.links.filter (Link.free r)
      clues := (clueOf T K i r).filter (fun c => c.yes.any (known n) || c.no.any (known n)) ++ N.clues.filter (Clue.free r) }

def Net.turn (N : Net) (v : Vid) (b : Bool) : List Link :=
  (N.clues.flatMap fun c => if c.on = v then (if b then c.yes else c.no) else []) ++ N.links

def pinned (T : Types) (o : Opnd) (z : Int) : List Link := match point T o with
  | some p => even p (0, z)
  | none => []

def Net.ways (T : Types) (N : Net) : Term → List (Target × List Link)
  | .br t => [(t, N.links)]
  | .cbr (.val v) t f => [(t, N.turn v true), (f, N.turn v false)]
  | .cbr _ t f => [(t, N.links), (f, N.links)]
  | .switch o cs d => cs.map (fun p => (p.2, pinned T o p.1 ++ N.links)) ++ [(d, N.links)]
  | _ => []

abbrev Pair := Scene × Net

def Pair.after (T : Elide.Tab) (H : Hulls) (K : Kinds) (n : Std.TreeMap Vid Unit) (p : Pair) (i : Inst) : Pair :=
  let d := p.1.after T H K i
  (d, p.2.after T K n p.1 d i)

structure Web where
  keys : Std.TreeMap Vid Unit := ∅
  heads : Std.TreeMap Bid Net := ∅
  spots : List (Bid × Nat) := []

def Web.head (w : Web) (b : Bid) : Net := w.heads.getD b {}

def pairAt (T : Elide.Tab) (H : Hulls) (K : Kinds) (F : Flows) (w : Web) (bs : Array Block) (b k : Nat) : Pair :=
  (((bs[b]?).map (·.insts.toList.take k)).getD []).foldl (Pair.after T H K w.keys) (opening H (F.getD b []), w.head b)

def moved1 (T : Types) (u : Target) (d : Block) (p : Nat) : Option Point :=
  if p = 0 then some (0, 0) else match ways u d (p / 3) with
  | some [o] => if p % 3 = 1 then point T o else if p % 3 = 2 then (match o with | .val v => some (lenSpot v, 0) | _ => none) else none
  | _ => none

def Link.move (T : Types) (u : Target) (d : Block) : Link → Option Link
  | .le a b k => (moved1 T u d a).bind fun p => (moved1 T u d b).map fun q => under p q k
  | .gap r x y c => (moved1 T u d r).bind fun s => (moved1 T u d x).bind fun p => (moved1 T u d y).map fun q => .gap s.1 p.1 q.1 (c + p.2 - q.2 - s.2)
  | .ne a b k => (moved1 T u d a).bind fun p => (moved1 T u d b).map fun q => .ne p.1 q.1 (p.2 + k - q.2)
  | .mul r x c => (moved1 T u d r).bind fun s => (moved1 T u d x).bind fun p => if s.2 = 0 ∧ p.2 = 0 then some (.mul s.1 p.1 c) else none
  | .turn r x c m => (moved1 T u d r).bind fun s => (moved1 T u d x).map fun p => .turn s.1 p.1 (c + p.2 - s.2) m
  | .area r x y => (moved1 T u d r).bind fun s => (moved1 T u d x).bind fun p => (moved1 T u d y).bind fun q => if s.2 = 0 ∧ p.2 = 0 ∧ q.2 = 0 then some (.area s.1 p.1 q.1) else none

def Look.proves (L : Look) : Link → Bool
  | .le a b k => L.gives a b k
  | .gap r x y c => (y == 0 && L.gives x r c && L.gives r x (-c)) || (r == 0 && L.gives x y c && L.gives y x (-c))
  | .ne a b k => L.gives a b (k + 1) || L.gives b a (1 - k)
  | .mul _ _ _ | .turn _ _ _ _ | .area _ _ _ => false

def seats (os : List Opnd) : List Nat := os.flatMap fun o => o.uses.map spot

def apartFrom (d : Block) (c : Clue) : Bool := d.params.all fun p => c.free p.1

def hops (T : Types) (S : Vid → Option Box) (u : Target) (d : Block) (links : List Link) (clues : List Clue) (h : Net) : Bool :=
  let left := (h.links.filterMap (Link.move T u d)).filter fun g => !links.contains g
  (h.links.all (fun l => (l.move T u d).isSome) && (left.isEmpty || let L := look S links (seats u.args) (0 :: left.flatMap Link.spots).eraseDups
    left.all L.proves) && h.clues.all fun c => clues.contains c && apartFrom d c) || (look S links (seats u.args) (steep links)).broken

def Web.holds (T : Elide.Tab) (H : Hulls) (K : Kinds) (F : Flows) (bs : Array Block) (w : Web) : Bool :=
  (w.head 0).links.isEmpty && (w.head 0).clues.isEmpty && (List.range bs.size).all fun b => match bs[b]? with
    | some k => ((exits k.term).all fun u => (w.heads[u.blk]?).isNone) ||
      let p := k.insts.toList.foldl (Pair.after T H K w.keys) (opening H (F.getD b []), w.head b)
      (p.2.ways T.B.types k.term).all fun u => match bs[u.1.blk]? with
        | some d => hops T.B.types (fun v => side T.B.types p.1.now K (.val v)) u.1 d u.2 p.2.clues (w.head u.1.blk)
        | none => true
    | none => true

def swells (L : Look) (t : IT) (o : Arith) (p q : Point) : Bool :=
  match L.box p.1, L.box q.1 with
  | some a, some b =>
    let a : Box := (a.1 + p.2, a.2 + p.2)
    let b : Box := (b.1 + q.2, b.2 + q.2)
    t.fits a.1 && t.fits a.2 && t.fits b.1 && t.fits b.2 && match o with
      | .add => t.fits (a.1 + b.1) && t.fits (a.2 + b.2)
      | .sub => (t.fits (a.1 - b.2) || L.gives q.1 p.1 (q.2 - p.2 + t.lo)) && (t.fits (a.2 - b.1) || L.gives p.1 q.1 (p.2 - q.2 - t.hi))
      | .mul => t.fits (a.1 * b.1) && t.fits (a.1 * b.2) && t.fits (a.2 * b.1) && t.fits (a.2 * b.2)
      | _ => false
  | _, _ => false

def shifts (L : Look) (t : IT) (q : Point) : Bool := match L.box q.1 with
  | some b => decide (0 ≤ b.1 + q.2) && decide (b.2 + q.2 < t.bits)
  | none => false

def Web.serves (T : Elide.Tab) (H : Hulls) (K : Kinds) (F : Flows) (bs : Array Block) (w : Web) (b k : Nat) (i : Inst) : Bool :=
  w.spots.contains (b, k) && match i.args with
    | [x, y] => match point T.B.types x, point T.B.types y with
      | some p, some q =>
        let P := pairAt T H K F w bs b k
        let L := look (fun v => side T.B.types P.1.now K (.val v)) P.2.links (seats i.args) ([p.1, q.1] ++ steep P.2.links)
        match i.op with
        | .checkBounds => L.gives p.1 q.1 (p.2 - q.2 + 1)
        | .arith o => match T.B.types.key (i.ty.getD 0) with
          | .int g v => T.calm i.tys && (L.broken || if o == .shl then shifts L ⟨g, v.bits⟩ q else swells L ⟨g, v.bits⟩ o p q)
          | _ => false
        | _ => false
      | _, _ => false
    | _ => false

section
variable {F : Fixed} {T : Tables} {e : Env}

theorem read_zero : readAt e 0 = 0 := rfl
theorem third (n : Nat) : (3 * n + 1) % 3 = 1 ∧ (3 * n + 1) / 3 = n ∧ (3 * n + 2) % 3 = 2 ∧ (3 * n + 2) / 3 = n := by omega

theorem read_spot (v : Vid) : readAt e (spot v) = (e.val v).toInt := by
  obtain ⟨h1, h2, _, _⟩ := third v
  unfold readAt spot
  rw [ite_eq_left h1, h2]
theorem read_len (v : Vid) : readAt e (lenSpot v) = reading true (e.val v) := by
  obtain ⟨_, _, h1, h2⟩ := third v
  unfold readAt lenSpot
  rw [ite_eq_right (by rw [h1]; decide), ite_eq_left h1, h2]

theorem read_pole (p : Pole) : readAt e (poleSpot p) = p.read e := by
  obtain ⟨l, v⟩ := p
  cases l
  · exact read_spot v
  · exact read_len v

theorem point_ok {o : Opnd} {p : Point} (h : point T.types o = some p) : (opnd F T e o).toInt = p.read e := by
  unfold point at h
  split at h
  · cases h
    show _ = readAt e (spot _) + 0
    rw [read_spot, Int.add_zero]; rfl
  · cases h
    show _ = readAt e 0 + _
    rw [read_zero, Int.zero_add]; rfl
  · split at h
    · rename_i hk
      cases h
      show _ = readAt e 0 + _
      rw [read_zero, Int.zero_add]
      simp only [opnd, hk, Key.val, Val.toInt]
    · cases h
  · cases h

theorem under_ok {p q : Point} {k : Int} (h : p.read e + k ≤ q.read e) : (under p q k).Says e := by
  show readAt e p.1 + (p.2 - q.2 + k) ≤ readAt e q.1
  unfold Point.read at h
  omega

theorem even_ok {p q : Point} (h : p.read e = q.read e) : ∀ l ∈ even p q, l.Says e := by
  intro l hl
  simp only [even, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> exact under_ok (by omega)

theorem other_ok {p q : Point} (h : p.read e ≠ q.read e) : (other p q).Says e := by
  show readAt e p.1 + (p.2 - q.2) ≠ readAt e q.1
  unfold Point.read at h
  omega

theorem read_away {r : Vid} {x : Val} {p : Nat} (h : away r p = true) : readAt (e.insert r x) p = readAt e p := by
  simp only [away, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  unfold readAt
  rcases h with h | h
  · rw [h]; rfl
  · rw [val_insert, ite_eq_right (Ne.symm h)]

theorem link_other {r : Vid} {x : Val} {l : Link} (h : l.Says e) (k : l.free r = true) : l.Says (e.insert r x) := by
  cases l <;> simp only [Link.free, Link.spots, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at k <;> simp only [Link.Says] at h ⊢
  · rw [read_away k.1, read_away k.2]; exact h
  · rw [read_away k.1, read_away k.2.1, read_away k.2.2]; exact h
  · rw [read_away k.1, read_away k.2]; exact h
  · rw [read_away k.1, read_away k.2]; exact h
  · rw [read_away k.1, read_away k.2]; exact h
  · rw [read_away k.1, read_away k.2.1, read_away k.2.2]; exact h

theorem fresh_ok {r : Vid} {x : Val} {o : Opnd} {p : Point} (h : fresh T.types r o = some p) : (opnd F T e o).toInt = p.read (e.insert r x) ∧ away r p.1 = true := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
  refine ⟨(point_ok (F := F) h1).trans ?_, h2⟩
  unfold Point.read
  rw [read_away h2]

theorem tie_link {t : Tie} (h : t.Says e) : t.link.Says e := by
  show readAt e (poleSpot t.lo) + t.k ≤ readAt e (poleSpot t.hi)
  rw [read_pole, read_pole]; exact h

theorem pair_ok {r : Vid} {x : Val} {f : Point → Point → List Link} {a b : Opnd}
    (h : ∀ p q : Point, (opnd F T e a).toInt = p.read (e.insert r x) → (opnd F T e b).toInt = q.read (e.insert r x) → ∀ l ∈ f p q, l.Says (e.insert r x)) :
    ∀ l ∈ pair T.types r f a b, l.Says (e.insert r x) := by
  intro l hl
  unfold pair at hl
  split at hl
  · rename_i p q hp hq
    exact h p q (fresh_ok (F := F) hp).1 (fresh_ok (F := F) hq).1 l hl
  · cases hl

theorem read_self {r : Vid} {x : Val} : readAt (e.insert r x) (spot r) = x.toInt := by
  rw [read_spot, val_insert, ite_eq_left rfl]

theorem total_ok {r : Vid} {x : Val} {p q : Point} (h : x.toInt = p.read (e.insert r x) + q.read (e.insert r x)) : ∀ l ∈ [total r p q], l.Says (e.insert r x) := by
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  show readAt _ p.1 = readAt _ (spot r) - readAt _ q.1 + (-p.2 - q.2)
  rw [read_self]
  unfold Point.read at h
  omega

theorem rest_ok {r : Vid} {x : Val} {p q : Point} (h : x.toInt = p.read (e.insert r x) - q.read (e.insert r x)) : ∀ l ∈ [rest r p q], l.Says (e.insert r x) := by
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  show readAt _ (spot r) = readAt _ p.1 - readAt _ q.1 + (p.2 - q.2)
  rw [read_self]
  unfold Point.read at h
  omega

theorem times_ok {r : Vid} {x : Val} {p q : Point} (h : x.toInt = p.read (e.insert r x) * q.read (e.insert r x)) : ∀ l ∈ times r p q, l.Says (e.insert r x) := by
  intro l hl
  unfold times at hl
  split at hl
  · rename_i c
    obtain rfl := List.mem_singleton.mp hl
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
    refine ⟨c.2, ?_⟩
    rw [read_self, h]
    unfold Point.read
    rw [c.1.1, c.1.2, read_zero, Int.zero_add, Int.add_zero]
  · split at hl
    · rename_i c
      obtain rfl := List.mem_singleton.mp hl
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
      refine ⟨c.2, ?_⟩
      rw [read_self, h]
      unfold Point.read
      rw [c.1.1, c.1.2, read_zero, Int.zero_add, Int.add_zero, Int.mul_comm]
    · split at hl
      · rename_i c
        obtain rfl := List.mem_singleton.mp hl
        simp only [Bool.and_eq_true, beq_iff_eq] at c
        show readAt _ (spot r) = _ * _
        rw [read_self, h]
        unfold Point.read
        rw [c.1, c.2, Int.add_zero, Int.add_zero]
      · cases hl

theorem wrap_round {w : IntW} {z : Int} (h0 : 0 ≤ z) (h1 : z < 2 * 2 ^ w.bits) :
    (IT.mk false w.bits).wrap z = z ∨ (IT.mk false w.bits).wrap z = z - 2 ^ w.bits := by
  have e : (IT.mk false w.bits).wrap z = z % 2 ^ w.bits := by
    unfold IT.wrap IT.rep
    rw [ite_eq_right (by simp)]
    have pos : (0 : Int) < 2 ^ w.bits := pow_pos _
    have := Int.emod_nonneg z (Int.ne_of_gt pos)
    have cast_ : ((2 ^ w.bits : Nat) : Int) = 2 ^ w.bits := by norm_cast
    show (((z % ((2 ^ w.bits : Nat) : Int)).toNat : Nat) : Int) = _
    rw [cast_]; omega
  rw [e]
  have pos : (0 : Int) < 2 ^ w.bits := pow_pos _
  generalize (2 : Int) ^ w.bits = m at *
  by_cases c : z < m
  · exact .inl (Int.emod_eq_of_lt h0 c)
  · right
    have : z % m = (z - m) % m := by rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]

end

section
variable {F : Fixed} {A : Module} {e : Env} {r : Vid} {x : Val}

theorem gains_clear {T : Elide.Tab} {S : Opnd → Option Box} {i : Inst} (h : clear i.op = false) : gains T S i r = [] := by
  unfold gains
  rw [ties_clear h]
  split
  · rfl
  · split <;> first | rfl | (rename_i e0 _; rw [e0] at h; cases h)

theorem num_ok {sg : Sight} {i : Inst} (h : ties.num (tabOf A sg) i = true) :
    ∃ g w, A.tab.types.key (i.ty.getD 0) = .int g w ∧ (keysOf A.tab.types i.tys).any Key.opaque = false ∧ ties.it (tabOf A sg) i = ⟨g, w.bits⟩ := by
  simp only [ties.num, Bool.and_eq_true] at h
  have calm := calm_keys (B := tabOf A sg) h.1
  have k := h.2
  split at k
  · rename_i g w hk
    refine ⟨g, w, hk, calm, ?_⟩
    unfold ties.it
    rw [hk]; rfl
  · cases k

theorem round_ok {c m : Int} {p q : Point} (h : q.1 = 0 → x.toInt = p.read (e.insert r x) + c * q.2 + (if c < 0 then m else 0) ∨
    x.toInt = p.read (e.insert r x) + c * q.2 + (if c < 0 then m else 0) - m) : ∀ l ∈ round r c m p q, l.Says (e.insert r x) := by
  intro l hl
  unfold round at hl
  split at hl
  · rename_i z
    obtain rfl := List.mem_singleton.mp hl
    have h := h (beq_iff_eq.mp z)
    simp only [Link.Says]
    rw [read_self]
    unfold Point.read at h
    omega
  · cases hl

theorem wrap_up {w : IntW} {z : Int} : (IT.mk false w.bits).wrap (z + 2 ^ w.bits) = (IT.mk false w.bits).wrap z := by
  unfold IT.wrap IT.rep
  rw [ite_eq_right (by simp), ite_eq_right (by simp)]
  have cast_ : ((2 ^ w.bits : Nat) : Int) = 2 ^ w.bits := by norm_cast
  show (((z + 2 ^ w.bits) % ((2 ^ w.bits : Nat) : Int)).toNat : Int) = ((z % ((2 ^ w.bits : Nat) : Int)).toNat : Int)
  rw [cast_, Int.add_emod_right]

theorem gains_ok {sg : Sight} {S : Opnd → Option Box} {i : Inst} {m m' : Mem} {fill : Raw}
    (sides : ∀ o ∈ i.args, ∀ b, S o = some b → b.Holds (opnd F A.tab e o).toInt)
    (ha : act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab e)) = .val (some x) m') : ∀ l ∈ gains (tabOf A sg) S i r, l.Says (e.insert r x) := by
  intro l hl
  unfold gains at hl
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    exact tie_link (ties_ok sides ha t ht)
  split at hl
  · cases hl
  rename_i num
  obtain ⟨g, w, hk, calm, it⟩ := num_ok (by simpa using num)
  rw [it] at hl
  have arith : ∀ {o : Arith} {p q : Opnd}, i.op = .arith o → i.args = [p, q] →
      ∃ z, x = .int z ∧ o.run ⟨g, w.bits⟩ (opnd F A.tab e p).toInt (opnd F A.tab e q).toInt = .ok z := by
    intro o p q ho hargs
    have e0 := act_arith (B := tabOf A sg) (F := F) (m := m) (fill := fill) (o := o) (as := i.args.map (opnd F A.tab e)) (param_calm (B := tabOf A sg) (op := .arith o) (t := i.ty.getD 0) rfl (by simp) (by simp)
      (by show (A.tab.types.key _).opaque = false; rw [hk]; rfl) calm)
    rw [← ho] at e0
    have e0 := ha.symm.trans e0
    rw [hargs, show (tabOf A sg).B = A.tab from rfl, hk] at e0
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at e0
    split at e0
    · rename_i z hz; cases e0; exact ⟨z, rfl, hz⟩
    · cases e0
  have wrapped : ∀ {o : Total} {p q : Opnd}, i.op = .total o → i.args = [p, q] → (o = .addWrap ∨ o = .subWrap) →
        x.toInt = o.int ⟨g, w.bits⟩ (opnd F A.tab e p).toInt (opnd F A.tab e q).toInt := by
    intro o p q ho hargs hc
    have e0 := act_total (B := tabOf A sg) (F := F) (m := m) (fill := fill) (o := o) (as := i.args.map (opnd F A.tab e)) (param_calm (B := tabOf A sg) (op := .total o) (t := i.ty.getD 0) rfl (by simp) (by simp)
      (by show (A.tab.types.key _).opaque = false; rw [hk]; rfl) calm)
    rw [← ho] at e0
    have e0 := ha.symm.trans e0
    rw [hargs, show (tabOf A sg).B = A.tab from rfl] at e0
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at e0
    cases e0
    rcases hc with rfl | rfl <;> simp only [Total.run, hk, Key.val, Key.it, Val.toInt]
  have turned : ∀ {c : Cast} {p : Opnd}, i.op = .cast c → i.args = [p] → (c = .exact ∨ c = .wrap) → x.toInt = (IT.mk g w.bits).wrap (opnd F A.tab e p).toInt := by
    intro c p ho hargs hc
    have e0 := act_cast (B := tabOf A sg) (F := F) (m := m) (fill := fill) (c := c) (as := i.args.map (opnd F A.tab e)) (param_calm (B := tabOf A sg) (op := .cast c) (t := i.ty.getD 0) rfl (by simp) (by rcases hc with rfl | rfl <;> simp)
      (by show (A.tab.types.key _).opaque = false; rw [hk]; rfl) calm)
    rw [← ho] at e0
    have e0 := ha.symm.trans e0
    rw [hargs, show (tabOf A sg).B = A.tab from rfl] at e0
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero] at e0
    cases e0
    rcases hc with rfl | rfl <;> simp only [Cast.run, hk, Key.isInt, Key.it, ite_true, Key.val, Val.toInt]
  have shorts : ∀ {a b : Opnd}, a ∈ i.args → b ∈ i.args → short S ⟨g, w.bits⟩ a b = true → g = false ∧
      (0 ≤ (opnd F A.tab e a).toInt ∧ (opnd F A.tab e a).toInt < 2 ^ w.bits) ∧ (0 ≤ (opnd F A.tab e b).toInt ∧ (opnd F A.tab e b).toInt < 2 ^ w.bits) := by
    intro a b ma mb h
    unfold short at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    split at h
    · rename_i s t hs ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have := sides a ma s hs
      have := sides b mb t ht
      unfold Box.Holds at *
      exact ⟨by simpa using h0, by omega, by omega⟩
    · cases h
  have cast_ : ∀ {c : Cast} {p : Opnd}, i.op = .cast c → i.args = [p] → (c = .exact ∨ c = .wrap) → ((S p).bind (inside ⟨g, w.bits⟩)).isSome = true →
      ∀ l ∈ pair A.tab.types r (fun p _ => even (spot r, 0) p) p p, l.Says (e.insert r x) := by
    intro c p ho hargs hc fit
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp fit
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨_, k2⟩ := inside_ok hs (sides p (by simp [hargs]) b hb)
    have e0 := turned ho hargs hc
    rw [wrap_fit k2] at e0
    refine pair_ok (F := F) fun p1 _ h1 _ => even_ok ?_
    show readAt _ (spot r) + 0 = _
    rw [read_self, ← h1, e0, Int.add_zero]
  split at hl
  · rename_i a b ho hargs
    obtain ⟨z, rfl, hz⟩ := arith ho hargs
    obtain ⟨rfl, _⟩ := keep_ok hz
    exact pair_ok (F := F) (fun p q h1 h2 => total_ok (by rw [← h1, ← h2]; rfl)) l hl
  · rename_i a b ho hargs
    obtain ⟨z, rfl, hz⟩ := arith ho hargs
    obtain ⟨rfl, _⟩ := keep_ok hz
    exact pair_ok (F := F) (fun p q h1 h2 => rest_ok (by rw [← h1, ← h2]; rfl)) l hl
  · rename_i a b ho hargs
    obtain ⟨z, rfl, hz⟩ := arith ho hargs
    obtain ⟨rfl, _⟩ := keep_ok hz
    exact pair_ok (F := F) (fun p q h1 h2 => times_ok (by rw [← h1, ← h2]; rfl)) l hl
  · rename_i a b ho hargs
    split at hl
    · rename_i c
      have e0 := wrapped ho hargs (.inl rfl)
      unfold tieWrap at c
      split at c
      · rename_i s t hs ht
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp c
        have ia := sides a (by simp [hargs]) s hs
        have ib := sides b (by simp [hargs]) t ht
        obtain ⟨_, k2⟩ := inside_ok (z := (opnd F A.tab e a).toInt + (opnd F A.tab e b).toInt) hu ⟨Int.add_le_add ia.1 ib.1, Int.add_le_add ia.2 ib.2⟩
        simp only [Total.int] at e0
        rw [wrap_fit k2] at e0
        exact pair_ok (F := F) (fun p q h1 h2 => total_ok (by rw [← h1, ← h2]; exact e0)) l hl
      · cases c
    · split at hl
      · rename_i c
        obtain ⟨rfl, za, zb⟩ := shorts (by simp [hargs]) (by simp [hargs]) c
        have e0 := wrapped ho hargs (.inl rfl)
        simp only [Total.int] at e0
        refine pair_ok (F := F) (T := A.tab) (fun p q h1 h2 => ?_) l hl
        rw [h1] at e0 za
        rw [h2] at e0 zb
        refine round_ok fun z => ?_
        have qz : q.read (e.insert r x) = q.2 := by unfold Point.read; rw [z, read_zero, Int.zero_add]
        rw [e0]
        have := wrap_round (w := w) (z := p.read (e.insert r x) + q.read (e.insert r x)) (by omega) (by omega)
        simp only [show ¬ (1 : Int) < 0 by decide, ite_false]
        omega
      · cases hl
  · rename_i a b ho hargs
    split at hl
    · rename_i c
      have e0 := wrapped ho hargs (.inr rfl)
      unfold tieWrap at c
      split at c
      · rename_i s t hs ht
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp c
        have ia := sides a (by simp [hargs]) s hs
        have ib := sides b (by simp [hargs]) t ht
        obtain ⟨_, k2⟩ := inside_ok (z := (opnd F A.tab e a).toInt - (opnd F A.tab e b).toInt) hu ⟨Int.sub_le_sub ia.1 ib.2, Int.sub_le_sub ia.2 ib.1⟩
        simp only [Total.int] at e0
        rw [wrap_fit k2] at e0
        exact pair_ok (F := F) (fun p q h1 h2 => rest_ok (by rw [← h1, ← h2]; exact e0)) l hl
      · cases c
    · split at hl
      · rename_i c
        obtain ⟨rfl, za, zb⟩ := shorts (by simp [hargs]) (by simp [hargs]) c
        have e0 := wrapped ho hargs (.inr rfl)
        simp only [Total.int] at e0
        refine pair_ok (F := F) (T := A.tab) (fun p q h1 h2 => ?_) l hl
        rw [h1] at e0 za
        rw [h2] at e0 zb
        refine round_ok fun z => ?_
        have qz : q.read (e.insert r x) = q.2 := by unfold Point.read; rw [z, read_zero, Int.zero_add]
        rw [e0, ← wrap_up]
        have := wrap_round (w := w) (z := p.read (e.insert r x) - q.read (e.insert r x) + 2 ^ w.bits) (by omega) (by omega)
        simp only [show (-1 : Int) < 0 by decide, ite_true]
        omega
      · cases hl
  · rename_i a ho hargs
    split at hl
    · rename_i c; exact cast_ ho hargs (.inl rfl) c l hl
    · cases hl
  · rename_i a ho hargs
    split at hl
    · rename_i c; exact cast_ ho hargs (.inr rfl) c l hl
    · cases hl
  · cases hl

end

end Ir.Late
