import A64Safe.LentFind
import A64Safe.EndText

set_option autoImplicit false

namespace A64Safe.Ends

open A64 A64Run A64Run.OutPlan A64Run.Emit A64Safe.Find A64Safe.OutRow A64Safe.Lent

def lensOf (args : List OutRow.Arg) (globs : List Nat) : Option Lens :=
  let one : Option (List Lens) := args.zipIdx.mapM fun ((a, j) : OutRow.Arg × Nat) =>
    if a.size == 0 then some [] else match a.cnt with
    | .none => none
    | .lit n => some [((E.var .x j, E.lit (a.size * n)) : E × E)]
    | .arg k =>
      let w := if k < args.length then ((args[k]?).map (·.wd)).getD .x else .x
      some [(E.var .x j, if a.size == 1 && w == .x then .var .x k else .bin .mul (.var w k) (.lit a.size))]
  one.map fun l => l.flatten ++ (globs.zipIdx.filter fun p => p.1 > 0).map fun (n, m) => (E.var .x (args.length + m), E.lit n)

def textsOf (args : List OutRow.Arg) : List Nat :=
  (args.filter fun a => a.size > 0).zipIdx.filterMap fun (a, j) => if a.text then some j else none

def rangesOf (args : List OutRow.Arg) (globs : List Nat) : List Rng :=
  let least := args.filterMap fun a => match a.text, a.cnt with
    | true, .arg k => some k
    | _, _ => none
  (All.roomOf args globs).zipIdx.map fun (r, j) => if least.contains j then (max 1 r.1, r.2) else r

def search (q : Plan) (ps : List (List Width)) (rs : List Rng) (qs : List Q) (ends : Bool := true) : Cfg :=
  let flat := qs.map All.flatQ
  let f := All.findIn 0 qs flat ps ((flat.flatMap Find.lits).filter (· < 2 ^ 32)).eraseDups (first q.p rs) {} ends q.p.ws.length
  { f.cfg with sk := [], cut := 0, cells := [], room := [] }

def thin (good : Cfg → Bool) (n : Nat) (c : Cfg) : Cfg :=
  let all : List (Nat × Fact) := c.invs.zipIdx.flatMap fun (I, h) => if h == 0 then [] else I.fs.eraseDups.map fun f => (h, f)
  let head : List (Nat × Fact) := ((c.invs.headD ⟨[], [], 0, [], []⟩).fs.eraseDups).map fun f => (0, f)
  let fine (l : List (Nat × Fact)) : Bool := good (withFacts c (head ++ l))
  if !fine all then c else
  let slim := all.filter fun q => q.2.hi - q.2.lo < 2 ^ 62
  let all := if fine slim then slim else all
  let fuel := max 24 (min 160 (6000 / (all.length * n + 1)))
  let c := withFacts c (head ++ thinner fine 12 ((all.length + 1) / 2) all fuel)
  { c with M := thinner (fun M => good { c with M := M }) 8 ((c.M.length + 1) / 2) c.M (fuel / 4) }

def layOf (ps : List (List Width)) : Cfg := { M := [], sk := [], term := false, ps := ps, invs := [], cs := [] }

def lessBase : Nat := 2 ^ 40

def planSrc (q : Plan) : String := s!"⟨{Lent.planSrc q.p}, {ls toString q.txt}, {q.far},\n  {ls (fun (r : Nat × Less) => s!"({r.1}, {r.2.1}, {eS r.2.2.1}, {eS r.2.2.2})") q.rel}, {ls (fun (r : Nat × E) => s!"({r.1}, {eS r.2})") q.same}⟩"

def sizeQ : Q → Nat
  | .ite _ t f => sizeQ t + sizeQ f + 1
  | .bind _ _ k | .callT _ _ _ k => sizeQ k + 1
  | _ => 1

structure Guess where
  h : Nat
  l : List (E × E)

def tied (I : Inv) (i j : Nat) : List (Option Nat) := I.fs.filterMap fun f => match f.l.l with
  | [(a, x), (b, y)] =>
    let v := if f.lo == f.hi then some (f.lo + 2 ^ 64 - f.l.c % 2 ^ 64) else none
    if (a == i && b == j && x == 1 && y == minus1) || (a == j && b == i && x == minus1 && y == 1) then some (v.map (· % 2 ^ 64))
    else if (a == i && b == j && x == minus1 && y == 1) || (a == j && b == i && x == 1 && y == minus1) then some (v.map fun v => (2 ^ 65 - v) % 2 ^ 64)
    else none
  | _ => none

def gapOf (I : Inv) (i j : Nat) : Option Nat := (tied I i j).findSome? id

def linE (L : Lin) : E :=
  let one (p : Nat × Nat) : E := if p.2 == 1 then .var .x p.1 else .bin .mul (.var .x p.1) (.lit p.2)
  let (minus, plus) := L.l.partition fun p => p.2 == minus1
  let start : E := match plus with
    | [] => .lit L.c
    | p :: t => let e := t.foldl (fun e p => .bin .add e (one p)) (one p); if L.c == 0 then e else .bin .add e (.lit L.c)
  minus.foldl (fun e p => .bin .sub e (.var .x p.1)) start

structure Seen where
  h : Nat
  pc : Nat
  nb : Nat
  a : Lin

def places (M : List Nat) (h n0 : Nat) : Abs → Nat → Q → List Seen
  | A, n, .ite (.cmp _ _ (.lit nb) _) (.ite (.cmp _ _ (.bin _ a _) _) k (.store pc .x 0 _ _ _)) (.store _ .x 0 _ _ _) =>
    (match (ae M A a .x).l with
      | some L => if pc < lessBase && L.l.all (·.1 < n0) then [⟨h, pc, nb, L.norm .x⟩] else []
      | none => []) ++ places M h n0 A n k
  | A, n, .ite g t f =>
    (match grasp M A g true with | some A => places M h n0 A n t | none => []) ++
      (match grasp M A g false with | some A => places M h n0 A n f | none => [])
  | A, n, .bind w r k => places M h n0 (A.bind M n w r) (n + 1) k
  | A, n, .callT w g as k => places M h n0 (A.push n w (callE M A w g as)) (n + 1) k
  | _, _, _ => []

def guesses (all : Bool) (q : Plan) (c : Cfg) (qs : List Q) : List (Guess × Option (Nat × E)) :=
  ((List.range qs.length).drop 1).flatMap fun h => match c.ps[h]?, c.invs[h]? with
    | some ws, some I =>
      let l := places c.M h ws.length (open_ ws I) ws.length (A64Safe.body qs h)
      let l := l.foldl (fun (l : List Seen) x => if l.any fun y => y.pc == x.pc && y.a == x.a && y.nb == x.nb then l else l ++ [x]) []
      l.flatMap fun x =>
        let from_ (ok : Nat → Nat → Bool) := q.p.B.zipIdx.filter fun ((b, _), _) => match b with
          | .var .x j => x.a.l.any fun p => p.2 == 1 && ok p.1 j
          | _ => false
        let near := from_ fun i j => i == j || i ≥ q.p.ws.length && (gapOf I i j).isSome
        let near := if near.isEmpty then from_ fun i j => i ≥ q.p.ws.length && !(tied I i j).isEmpty else near
        ((if near.isEmpty then q.p.B.zipIdx else near).filter fun (_, t) => all || q.txt.contains t).flatMap fun ((b, n), t) =>
          let last := if x.nb == 1 then n else E.bin .sub n (.lit (x.nb - 1))
          let both (a : E) : Guess := ⟨h, if q.txt.contains t && x.nb == 1 then [(a, E.bin .sub n (.lit 1)), (a, last)] else [(a, last)]⟩
          let gap (i : Nat) : Option Nat := match b with
            | .var .x j => if i == j then some 0 else if i ≥ q.p.ws.length then gapOf I i j else none
            | _ => none
          match x.a.l.findSome? fun p => if p.2 == 1 then (gap p.1).map fun v => (p.1, v) else none with
          | some (i, v) =>
            let e := linE ⟨(x.a.c + v) % 2 ^ 64, x.a.l.filter (·.1 != i)⟩
            if x.a.l.length == 1 then [] else [(both e, some (x.pc, e))]
          | none => [(both (E.bin .sub (linE x.a) b), none)]
    | _, _ => []

def relsOf (gs : List Guess) : List (Nat × Less) := gs.zipIdx.filterMap fun (x, k) => (x.l.head?).map fun p => (x.h, lessBase + k, p)

structure Lost where
  h : Nat
  pc : Nat
  a : Option Lin
  b : Option Lin

def drops (M : List Nat) (h : Nat) : Abs → Nat → Q → List Lost
  | A, n, .ite g t f =>
    (match grasp M A g true with | some A => drops M h A n t | none => []) ++
      (match grasp M A g false with
        | some A' => match g, f with
          | .cmp .ult .x a b, .store pc .x 0 _ _ _ => [⟨h, pc, (ae M A a .x).l, (ae M A b .x).l⟩]
          | _, _ => drops M h A' n f
        | none => [])
  | A, n, .bind w r k => drops M h (A.bind M n w r) (n + 1) k
  | A, n, .callT w g as k => drops M h (A.push n w (callE M A w g as)) (n + 1) k
  | _, _, .store pc .x 0 _ _ _ => [⟨h, pc, none, none⟩]
  | _, _, _ => []

def dropped (c : Cfg) (qs : List Q) : List Lost :=
  (List.range qs.length).flatMap fun h => match c.ps[h]?, c.invs[h]? with
    | some ws, some I => (drops c.M h (open_ ws I) ws.length (A64Safe.body qs h)).map fun x =>
      let keep (L : Option Lin) := L.filter fun L => L.l.all (·.1 < ws.length)
      { x with a := keep x.a, b := keep x.b }
    | _, _ => []

def sift (q : Plan) (bs : List Blk) (ps : List (List Width)) (c : Cfg) : Nat → List Guess → List Guess × Bool
  | 0, gs => (gs.map fun x => { x with l := [] }, false)
  | n + 1, gs =>
    let q := { q with rel := relsOf gs }
    let bad := (dropped c (quests q bs (layOf ps))).filter fun x => lessBase ≤ x.pc
    if bad.isEmpty then (gs, true) else
    let want := bad.filterMap fun x => match x.a, x.b with
      | some a, some b => if x.h == 0 || ((gs[x.pc - lessBase]?).map (·.h)).getD x.h == x.h then none else
        let p := (linE (a.norm .x), linE (b.norm .x))
        if gs.any fun g => g.h == x.h && g.l.contains p then none else some (x.pc, (⟨x.h, [p]⟩ : Guess))
      | _, _ => none
    let want := if gs.length + want.length > 8 then [] else want
    let gone := (bad.map (·.pc)).filter fun pc => !want.any (·.1 == pc)
    ((sift q bs ps c n ((gs.zipIdx.map fun (x, k) => if gone.contains (lessBase + k) then ⟨x.h, x.l.drop 1⟩ else x) ++ want.map (·.2))).1, false)

def settle (q : Plan) (bs : List Blk) (ps : List (List Width)) (rs : List Rng) : Nat → List Guess → Plan × Cfg
  | 0, _ => ({ q with rel := [] }, layOf ps)
  | n + 1, gs =>
    let q := { q with rel := relsOf gs }
    let qs := quests q bs (layOf ps)
    let c := search q ps rs (qs.map Lent.plain) false
    let (left, same) := sift q bs ps c 8 gs
    if same then ({ q with p := { q.p with hint := (hints (walk q.p bs c qs)).filter (·.1 < lessBase) } }, c) else settle q bs ps rs n left

def seated (all : Bool) (q : Plan) (bs : List Blk) (ps : List (List Width)) (rs : List Rng) : Plan :=
  let qs := quests q bs (layOf ps)
  let c := search q ps rs (qs.map Lent.plain) false
  let gs := guesses all q c qs
  let same := gs.filterMap (·.2)
  let same := same.filter fun x => same.all fun y => y.1 != x.1 || y.2 == x.2
  let only := gs.foldl (fun (l : List Guess) x => if l.any fun y => y.h == x.1.h && y.l == x.1.l then l else l ++ [x.1]) []
  (settle { q with same := same.eraseDups } bs ps rs 6 only).1

def rounds (q : Plan) (bs : List Blk) (ps : List (List Width)) (rs : List Rng) : Nat → Option (Plan × Cfg)
  | 0 => none
  | n + 1 =>
    let qs := quests q bs (layOf ps)
    let c := search q ps rs qs
    if c.term && ok q bs c rs then some (q, thin (fun c => ok q bs c rs) bs.length c) else
    let hint := (hints (walk q.p bs c qs)).filter (·.1 < lessBase)
    if hint == q.p.hint then none else rounds { q with p := { q.p with hint := hint } } bs ps rs n

abbrev Cert := Plan × Cfg × List Rng

def lend (l : OLifted) (args : List OutRow.Arg) (globs : List Nat) : Option Cert :=
  let odd (a : OutRow.Arg) : Bool := !a.fields.isEmpty || a.live || a.ghost || a.block || a.held || a.fix || a.aim.isSome || a.tab || !a.data.isEmpty || (a.text && a.size != 1)
  let called (m : Move) : Bool := match m with
    | .deal .. | .live .. | .ask .. => true
    | _ => false
  let writes := l.blocks.any fun b => b.moves.any fun m => match m with
    | .store .. => true
    | _ => false
  if !args.any (·.text) || args.any odd || !(OutRow.sitesOf l).isEmpty || l.blocks.any (fun b => b.moves.any called) then none else
  match lensOf args globs with
  | none => none
  | some B =>
    let ws := l.o.u.sig.args ++ globs.map fun _ => Width.x
    let ps := (ws :: (l.o.u.heads.drop 1).map A64Run.Head.params).map (ws ++ ·)
    let rs := rangesOf args globs
    let bs := l.blocks
    let q : Plan := { p := { ws := ws, B := B }, txt := textsOf args, far := writes }
    if ((quests q bs (layOf ps)).map sizeQ).foldl (· + ·) 0 > 256 then none else
    let one (cut : Nat) : Option (Plan × Cfg) :=
      rounds (seated false { q with p := { q.p with cut := cut } } bs ps rs) bs ps rs 3
    let got := match one 0 with
      | some x => some x
      | none =>
        let n := min 4 (((quests q bs (layOf ps)).map sels).foldl max 0)
        if n == 0 then none else one n
    got.map fun (q, c) => (q, c, rs)

def apartS (n : Nat) : String :=
  let row (i : Nat) := (List.range (n - i - 1)).foldr (fun j t => s!"(A64Safe.Ends.far_cons hap{i}_{i + 1 + j} {t})") "A64Safe.Ends.far_nil"
  (List.range n).foldr (fun i t => s!"(A64Safe.Ends.pairs_cons {row i} {t})") "A64Safe.Ends.pairs_nil"

def rewrite (f : String) (args : List OutRow.Arg) (globs : List Nat) (src : String) (q : Plan) (c : Cfg) (rs : List Rng) : Option String := do
  let (_, binds, _) ← between src s!"theorem {f}.stays" " : ∀ h as,"
  let (_, alone, _) ← between src s!"def {f}.inv" " : Nat → List Val → Prop"
  let (head, _, tail) ← between src s!"def {f}.inv" s!"theorem {f}.outside "
  let (proof, _, rest) ← between tail " (show " ") hB"
  let given ← match proof.splitOn " (k : Nat) :\n" with
    | [a, _] => some a
    | _ => none
  if (src.splitOn s!"def {f}.zeros").length != 2 then none else
  let name (j : Nat) : String := if j < args.length then s!"a{j}" else s!"g{j - args.length}"
  let vs := "[" ++ ", ".intercalate (args.zipIdx.map fun (a, j) => s!"{wS a.wd} a{j}") ++ "]"
  let vs := if globs.isEmpty then vs else s!"({vs} ++ {ls (fun m => s!"g{m}") (List.range globs.length)}.map Val.x)"
  let into := q.p.ws.zipIdx.foldr (fun (w, j) t => s!"(A64Safe.All.{if w == .w then "in_w" else "in_x"} (by have := {name j}.isLt; omega) {t})") "rfl"
  let len : E × E → String
    | (_, .bin _ (.var w _) _) => s!"(A64Safe.Lent.len_{if w == .w then "w" else "x"} (by omega))"
    | (_, .var _ _) => "rfl"
    | _ => "(A64Safe.Lent.len_lit (by omega))"
  let eqs := q.p.B.foldr (fun b t => s!"(A64Safe.Lent.bufs_cons rfl {len b} {t})") "rfl"
  let apps := All.namesOf alone
  let far := if q.far then s!"(fun _ => {apartS q.p.B.length})" else "(A64Safe.Ends.far_no rfl)"
  let zeros := s!"({f}.zeros{apps})"
  let args_ := s!"rfl ({f}.lengths{All.namesOf binds}) rfl {far}"
  return head ++ s!"def {f}.lent : A64Safe.Ends.Plan := {planSrc q}\n\n" ++
    s!"def {f}.keeps : A64Safe.Cfg :=\n  {All.cfgSrc c}\n\n" ++
    s!"theorem {f}.lends : A64Safe.Ends.ok {f}.lent {f}.blocks {f}.keeps {ls All.rngSrc rs} = true := by kernel_rfl\n\n" ++
    s!"def {f}.inv{alone} : Nat → List Val → Prop := A64Safe.Ends.Keeps {f}.lent {f}.keeps {vs}\n\n" ++
    s!"theorem {f}.lengths{binds} : A64Safe.Lent.bufs {f}.lent.p.B {vs} = {f}.bufs{apps} := {eqs}\n\n" ++
    s!"theorem {f}.stays{binds} : ∀ h as, {f}.inv{apps} h as → A64Safe.BlkP ({f}.bufs{apps}) ({f}.inv{apps}) (blockAt {f}.blocks h) as [] {zeros} :=\n  A64Safe.Ends.stays_of {f}.lends {args_}\n\n" ++
    s!"theorem {f}.starts{binds} : {f}.inv{apps} 0 {vs} :=\n  A64Safe.Ends.starts {f}.lends rfl {into}\n\n" ++
    s!"theorem {f}.ended {given} : A64Safe.Ends.Ended {f}.fn {f}.blocks {vs} M :=\n  A64Safe.Ends.ended_of {f}.lends rfl {args_} {into} hB hz\n\n" ++
    s!"theorem {f}.outside {proof} ({f}.starts{All.namesOf binds}) hB{rest}"

end A64Safe.Ends
