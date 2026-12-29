import A64Safe.Trim

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Border

open A64 A64Run A64Safe Find

def baseMark (u : Fn) : Marks := fun st w =>
  if w &&& 0x0a000000#32 != 0x08000000#32 then []
  else match ptrSp st ((w >>> 5).setWidth 5) with
    | some p => if u.lo ≤ p.1 then [(7, [(.x, .lit (p.1 - u.lo))])] else []
    | none => []

def basesOf : Nat → Prog → List (Nat × Nat)
  | _, .ret _ | _, .jump _ _ => []
  | p, .bind _ _ k | p, .callT _ _ _ k | p, .load _ _ k | p, .store _ _ _ _ k | p, .loadN _ _ k | p, .storeN _ _ _ _ k => basesOf p k
  | p, .ite _ t f => basesOf p t ++ basesOf p f
  | p, .callP _ g as k =>
    if g == mark then match as with
      | [(_, .lit q)] => basesOf q k
      | _ => basesOf p k
    else if g == mark + 7 then match as with
      | [(_, .lit b)] => (p, b) :: basesOf p k
      | _ => basesOf p k
    else basesOf p k

structure Site where
  pc : Nat
  lo : Nat
  hi : Nat
  at_ : Nat
  base : Nat
  fixed : Bool
  tail : Nat := 0
  deriving Repr, Inhabited

def constOf : E → Nat
  | .lit b => b
  | .bin .add (.lit b) _ => b
  | _ => 0

def isLit : E → Bool
  | .lit _ => true
  | _ => false

def spans (c : Cfg) (bs : List (Nat × Nat)) : Abs → Nat → Q → List Site
  | _, _, .ret _ => []
  | A, n, .bind w r k => spans c bs (A.bind c.M n w r) (n + 1) k
  | A, n, .ite g t f =>
    (match grasp c.M A g true with | some A => spans c bs A n t | none => []) ++
      (match grasp c.M A g false with | some A => spans c bs A n f | none => [])
  | _, _, .jump _ _ => []
  | A, n, .callT w g as k => spans c bs (A.push n w (callE c.M A w g as)) (n + 1) k
  | A, n, .callP _ w _ _ k => spans c bs (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .load pc w _ o k => one A pc (widthBytes w) o :: spans c bs (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .store pc w size o _ k => { one A pc (widthBytes w) o with tail := widthBytes w } :: spans c bs (A.write c.M w size o) n k
  | A, n, .loadN pc h _ o k => one A pc (nBytes h) o :: spans c bs (A.push n .w (smallE h)) (n + 1) k
  | A, n, .storeN pc h size o _ k => { one A pc (nBytes h) o with tail := nBytes h } :: spans c bs (A.writeB c.M (nBytes h) size o) n k
  | A, n, .note _ _ k => spans c bs A n k
where
  one (A : Abs) (pc : Nat) (b : Nat) (o : E) : Site :=
    let r := ar c.M A o .x fun _ => false
    ⟨pc, r.1, r.2 + b, constOf o, (bs.lookup pc).getD (constOf o), isLit o, 0⟩

def dead (I : Inv) : Bool := I.fs.any fun f => f.hi < f.lo

def each {α : Type} (c : Cfg) (qs : List Q) (g : Abs → Nat → Q → List α) : List α :=
  (((raised c qs).getD []).zip (c.ps.zip c.invs)).flatMap fun (q, ws, I) => if dead I then [] else g (open_ ws I) ws.length (split c q)

def join (a b : Site) : Site := ⟨a.pc, min a.lo b.lo, max a.hi b.hi, if signed b < signed a then b.at_ else a.at_, min a.base b.base, a.fixed && b.fixed, max a.tail b.tail⟩
where signed (s : Site) : Int := (BitVec.ofNat 64 s.at_).toInt

def gather (l : List Site) : List Site := l.foldl (fun out s =>
  if out.any (·.pc == s.pc) then out.map fun t => if t.pc == s.pc then join t s else t else out ++ [s]) []

structure Cut where
  pc : Nat
  at_ : Nat
  low : Nat
  high : Nat
  below : List Nat
  from_ : List Nat
  deriving Repr

structure Lines where
  cross : List (Nat × Rng) := []
  near : List (Nat × Rng) := []
  reach : List (Nat × Rng) := []
  cuts : List Cut := []
  marks : List (Nat × List Nat) := []
  deriving Repr

def moved (s : Site) : Bool := s.base ≤ s.at_ && s.at_ < 2 ^ 63 && s.at_ != s.base

def told (s : Site) : Bool := s.base < s.lo && !moved s

def inner (p : Site) (m : Nat) : Bool := p.lo < m && m < p.hi

def tight (l : List Site) (p : Site) (m : Nat) : Option Cut :=
  let below := l.filter fun r => r.pc != p.pc && r.hi == m && r.lo < m
  let from_ := l.filter fun q => q.pc != p.pc && ((q.lo == m && !told q) || (q.base == m && m ≤ q.lo))
  let own := p.base == m
  if below.isEmpty || (from_.isEmpty && !own) then none
  else some (side p m (below.map (·.pc)) (from_.map (·.pc)))
where
  side (p : Site) (m : Nat) (below from_ : List Nat) : Cut :=
    if m ≤ p.base || (m - p.lo < p.hi - m && m - p.lo ≤ 8) then ⟨p.pc, m, m, p.hi, below, from_⟩ else ⟨p.pc, m, p.lo, m, below, from_⟩

def late (l : List Site) (p : Site) : Option Cut :=
  let qs := l.filter fun q => q.pc != p.pc && inner p q.lo && p.hi ≤ q.hi && !told q && p.hi - q.lo ≤ q.lo - p.lo
  match (qs.map (·.lo)).min? with
  | some m => some ⟨p.pc, m, p.lo, m, [], (qs.filter (·.lo == m)).map (·.pc)⟩
  | none => none

def starts (l : List Site) : List Nat := (l.flatMap fun q => [q.lo, q.base]).eraseDups.mergeSort

def weak (l : List Site) (p : Site) : List Nat :=
  (l.flatMap fun q =>
    if q.pc == p.pc then []
    else if told q then (if inner p q.base && p.lo < q.base && p.hi - q.base ≤ q.base - p.lo then [q.base] else [])
    else if !inner p q.lo then []
    else if q.base < q.lo && q.lo - p.lo < min p.hi q.hi - q.lo then []
    else [q.lo]).eraseDups

def unread (all : List Site) (p : Site) : List Nat :=
  let reads := all.filter fun q => q.tail == 0 && q.lo < p.hi && p.lo < q.hi
  let m := (reads.map (·.hi)).foldl max 0
  if inner p m && p.hi - m ≤ p.tail then [m] else []

def islands (l : List Site) : List Rng := l.foldl (fun out s =>
  let (hit, rest) := out.partition fun r => s.lo < r.2 && r.1 < s.hi
  rest ++ [hit.foldl (fun a b => (min a.1 b.1, max a.2 b.2)) (s.lo, s.hi)]) []

def lines (size : Nat) (all : List Site) : Lines :=
  let vars := all.filter fun s => !s.fixed && s.hi ≤ size
  let places := ((all.filter (·.fixed)).map (·.lo)).eraseDups
  let firm := vars.filterMap fun p => (starts vars).findSome? fun m => if inner p m then tight vars p m else none
  let rest := vars.filter fun p => !firm.any (·.pc == p.pc)
  let soft := rest.filterMap (late rest)
  let cuts := firm ++ soft
  let calm := rest.filter fun p => !soft.any (·.pc == p.pc)
  let areas := islands calm
  let whole := calm.map fun p => (p, (areas.find? fun r => decide (r.1 ≤ p.lo ∧ p.hi ≤ r.2)).getD (p.lo, p.hi))
  let marks := whole.filterMap fun (p, _) => match (weak calm p ++ unread all p ++ places.filter (inner p)).eraseDups.mergeSort with
    | [] => none
    | l => some (p.pc, l)
  let near := whole.filterMap fun (p, r) => if (marks.lookup p.pc).isSome then some (p.pc, r) else none
  let many := 1 < areas.length || !cuts.isEmpty
  { cross := cuts.map (fun c => (c.pc, (c.low, c.high))) ++ (if many then whole.filterMap fun (p, r) => if (marks.lookup p.pc).isSome then none else some (p.pc, r) else [])
    near := near
    reach := near.map fun (pc, r) => (pc, (r.1, ((marks.lookup pc).bind List.head?).getD r.2))
    cuts := cuts
    marks := marks }

def use (u : Fn) (ps : List Prog) (f : Found) (cross near : List (Nat × Rng)) : Found :=
  let asm := { f.asm with cross := cross, near := near }
  let sk := if cross.isEmpty && near.isEmpty then f.cfg.sk else (each f.cfg (quests u ps asm) (gaps f.cfg)).eraseDups
  { cfg := { f.cfg with sk := sk }, left := sk, asm := asm }

def sitesOf (u : Fn) (ps : List Prog) (c : Cfg) : List Site :=
  let bs := (List.range u.heads.length).flatMap fun h => match Fn.told u h (baseMark u) with
    | .ok p => basesOf 0 p
    | .error _ => []
  gather (each c (quests u ps) (spans c bs))

def found (u : Fn) (ps : List Prog) (f : Found) : Found × Lines :=
  let l := lines u.size (sitesOf u ps f.cfg)
  (use u ps f l.cross l.near, l)

end A64Safe.Border
