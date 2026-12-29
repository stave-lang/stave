import A64Safe.OutAllFind
import A64Safe.Lent
import A64Safe.LentPart

set_option autoImplicit false

namespace A64Safe.Lent

open A64 A64Run A64Run.OutPlan A64Run.Emit A64Safe.Find A64Safe.OutRow

def plain : Q → Q
  | .ite _ (.ite _ k (.store _ .x 0 _ _ _)) (.store _ .x 0 _ _ _) => plain k
  | .ite c t f => .ite c (plain t) (plain f)
  | .bind w r k => .bind w r (plain k)
  | .callT w g as k => .callT w g as (plain k)
  | .callP pc w g as k => .callP pc w g as (plain k)
  | .load pc w z o k => .load pc w z o (plain k)
  | .store pc w z o v k => .store pc w z o v (plain k)
  | .loadN pc h z o k => .loadN pc h z o (plain k)
  | .storeN pc h z o v k => .storeN pc h z o v (plain k)
  | .note pc c k => .note pc c (plain k)
  | q => q

structure Pick where
  pc : Nat
  good : List Nat
  far : List Nat
  deriving Repr

def fitsIn (M : List Nat) (A : Abs) (nb : Nat) (a : E) (b : E × E) : Bool :=
  let c := Cnd.cmp .ule .x (.lit nb) b.2
  let d := Cnd.cmp .ule .x (.bin .sub a b.1) (.bin .sub b.2 (.lit nb))
  (grasp M A c false).isNone && match grasp M A c true with
    | some A => (grasp M A d false).isNone
    | none => true

def reachOf (M : List Nat) (A : Abs) (a : E) (b : E × E) : Nat :=
  let v := ae M A (.bin .sub a b.1) .x
  match v.l with
  | some L => min v.r.2 (bnd M A .x (L.norm .x)).2
  | none => v.r.2

def picks (M : List Nat) (B : Lens) : Abs → Nat → Q → List Pick
  | A, n, .ite (.cmp _ _ (.lit nb) _) (.ite (.cmp _ _ (.bin _ a _) _) k (.store pc .x 0 _ _ _)) (.store _ .x 0 _ _ _) =>
    let good := B.zipIdx.filterMap fun (b, j) => if fitsIn M A nb a b then some j else none
    ⟨pc, good, B.map (reachOf M A a)⟩ :: picks M B A n k
  | A, n, .ite g t f =>
    (match grasp M A g true with | some A => picks M B A n t | none => []) ++
      (match grasp M A g false with | some A => picks M B A n f | none => [])
  | A, n, .bind w r k => picks M B (A.bind M n w r) (n + 1) k
  | A, n, .callT w g as k => picks M B (A.push n w (callE M A w g as)) (n + 1) k
  | A, n, .callP _ w _ _ k => picks M B (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .load _ w _ _ k => picks M B (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .store _ _ _ _ _ k => picks M B A n k
  | A, n, .loadN _ h _ _ k => picks M B (A.push n .w ⟨none, (0, 2 ^ (8 * nBytes h) - 1)⟩) (n + 1) k
  | A, n, .storeN _ _ _ _ _ k => picks M B A n k
  | A, n, .note _ _ k => picks M B A n k
  | _, _, _ => []

def nearestOf (l : List Nat) : Nat := l.idxOf (l.foldl min (2 ^ 64))

def hints (ps : List Pick) : List (Nat × Nat) :=
  let pcs := (ps.map (·.pc)).eraseDups
  pcs.map fun pc =>
    let mine := ps.filter (·.pc == pc)
    let all := match mine with
      | [] => []
      | p :: t => p.good.filter fun j => t.all fun q => q.good.contains j
    (pc, match all with
      | j :: _ => j
      | [] => match mine.find? (!·.good.isEmpty) with
        | some p => p.good.headD 0
        | none => ((mine.map fun p => nearestOf p.far).head?).getD 0)

def lensOf (args : List OutRow.Arg) (globs : List Nat) : Option Lens :=
  let one : Option (List Lens) := args.zipIdx.mapM fun ((a, j) : OutRow.Arg × Nat) =>
    if a.size == 0 then some [] else match a.cnt with
    | .none => none
    | .lit n => some [((E.var .x j, E.lit (a.size * n)) : E × E)]
    | .arg k => (args[k]?).map fun (b : OutRow.Arg) => [(E.var .x j, E.bin .mul (.var b.wd k) (.lit a.size))]
  one.map fun l => l.flatten ++ globs.zipIdx.map fun (n, m) => (E.var .x (args.length + m), E.lit n)

def walk (p : Plan) (bs : List Blk) (c : Cfg) (qs : List Q) : List Pick :=
  (List.range bs.length).flatMap fun h => match c.ps[h]?, c.invs[h]? with
    | some ws, some I => picks c.M p.B (open_ ws I) ws.length (A64Safe.body qs h)
    | _, _ => []

def search (p : Plan) (bs : List Blk) (ps : List (List Width)) (rs : List Rng) (qs : List Q) : Cfg :=
  let flat := qs.map All.flatQ
  let f := All.findIn 0 qs flat ps ((flat.flatMap Find.lits).filter (· < 2 ^ 32)).eraseDups (first p rs) {} false p.ws.length
  { f.cfg with sk := [], cut := 0, term := false, cells := [], room := [] }

def thin (p : Plan) (bs : List Blk) (c : Cfg) (rs : List Rng) : Cfg :=
  let c := leanAll p bs 2 c
  let first : List Fact := ((c.invs.headD ⟨[], [], 0, [], []⟩).fs).eraseDups
  let c := onlyAt c 0 first
  { c with M := thinner (fun M => ok p bs { c with M := M } rs) 8 ((c.M.length + 1) / 2) c.M 40 }

def rounds (p : Plan) (bs : List Blk) (ps : List (List Width)) (rs : List Rng) : Nat → Option (Plan × Cfg)
  | 0 => none
  | n + 1 =>
    let lay : Cfg := { M := [], sk := [], term := false, ps := ps, invs := [], cs := [] }
    let qs := quests p bs lay
    let c := search p bs ps rs qs
    let c := lighten p bs c
    if ok p bs c rs then some (p, let t := thin p bs c rs; if ok p bs t rs then t else c) else
    let p' := { p with hint := hints (walk p bs c qs) }
    if p'.hint == p.hint then none else rounds p' bs ps rs n

def lend (l : OLifted) (args : List OutRow.Arg) (globs : List Nat) : Option (Plan × Cfg) :=
  let odd (a : OutRow.Arg) : Bool := !a.fields.isEmpty || a.text || a.live || a.ghost || a.block || a.tab || !a.data.isEmpty
  let called (m : Move) : Bool := match m with
    | .deal .. | .live .. => true
    | _ => false
  if args.any odd || !(OutRow.sitesOf l).isEmpty || l.blocks.any (fun b => b.moves.any called) then none else
  match lensOf args globs with
  | none => none
  | some B =>
    let ws := l.o.u.sig.args ++ globs.map fun _ => Width.x
    let ps := (ws :: (l.o.u.heads.drop 1).map A64Run.Head.params).map (ws ++ ·)
    let rs := All.roomOf args globs
    let bs := l.blocks
    let p : Plan := { ws := ws, B := B }
    let lay : Cfg := { M := [], sk := [], term := false, ps := ps, invs := [], cs := [] }
    let one (cut : Nat) : Option (Plan × Cfg) :=
      let p := { p with cut := cut }
      let qs := quests p bs lay
      let c := search p bs ps rs (qs.map plain)
      let ws := walk p bs c qs
      if ws.any fun k => k.good.isEmpty && k.far.all (2 ^ 63 ≤ ·) then none else rounds { p with hint := hints ws } bs ps rs 3
    match one 0 with
    | some x => some x
    | none =>
      let n := min 4 ((((quests p bs lay)).map sels).foldl max 0)
      if n == 0 then none else one n

def planSrc (p : Plan) : String :=
  s!"⟨{ls wS p.ws}, {ls (fun (b : E × E) => s!"({eS b.1}, {eS b.2})") p.B}, {ls (fun (h : Nat × Nat) => s!"({h.1}, {h.2})") p.hint}, {p.cut}⟩"

def between (s a b : String) : Option (String × String × String) :=
  match s.splitOn a with
  | x :: y :: r => match (a.intercalate (y :: r)).splitOn b with
    | m :: u :: r => some (x, m, b.intercalate (u :: r))
    | _ => none
  | _ => none

def rewrite (f : String) (args : List OutRow.Arg) (globs : List Nat) (src : String) (p : Plan) (c : Cfg) : Option String := do
  let (_, binds, _) ← between src s!"theorem {f}.stays" " : ∀ h as,"
  let (_, alone, _) ← between src s!"def {f}.inv" " : Nat → List Val → Prop"
  let (head, _, tail) ← between src s!"def {f}.inv" s!"theorem {f}.outside "
  let (proof, _, rest) ← between tail " (show " ") hB"
  let name (j : Nat) : String := if j < args.length then s!"a{j}" else s!"g{j - args.length}"
  let vs := "[" ++ ", ".intercalate (args.zipIdx.map fun (a, j) => s!"{wS a.wd} a{j}") ++ "]"
  let vs := if globs.isEmpty then vs else s!"({vs} ++ {ls (fun m => s!"g{m}") (List.range globs.length)}.map Val.x)"
  let rs := All.roomOf args globs
  let into := p.ws.zipIdx.foldr (fun (w, j) t => s!"(A64Safe.All.{if w == .w then "in_w" else "in_x"} (by have := {name j}.isLt; omega) {t})") "rfl"
  let len : E × E → String
    | (_, .bin _ (.var w _) (.lit 1)) => s!"A64Safe.Lent.len_{if w == .w then "w" else "x"}1"
    | (_, .bin _ (.var w _) _) => s!"(A64Safe.Lent.len_{if w == .w then "w" else "x"} (by omega))"
    | _ => "(A64Safe.Lent.len_lit (by omega))"
  let eqs := p.B.foldr (fun b t => s!"(A64Safe.Lent.bufs_cons rfl {len b} {t})") "rfl"
  let apps := All.namesOf alone
  return head ++ s!"def {f}.lent : A64Safe.Lent.Plan := {planSrc p}\n\n" ++
    s!"def {f}.keeps : A64Safe.Cfg :=\n  {All.cfgSrc c}\n\n" ++
    partSrc f (ls All.rngSrc rs) c.ps.length ++
    s!"def {f}.inv{alone} : Nat → List Val → Prop := A64Safe.Lent.Holds {f}.keeps {vs}\n\n" ++
    s!"theorem {f}.lengths{binds} : A64Safe.Lent.bufs {f}.lent.B {vs} = {f}.bufs{apps} := {eqs}\n\n" ++
    s!"theorem {f}.stays{binds} : ∀ h as, {f}.inv{apps} h as → A64Safe.BlkP ({f}.bufs{apps}) ({f}.inv{apps}) (blockAt {f}.blocks h) as :=\n  A64Safe.Lent.stays_of {f}.lends rfl ({f}.lengths{All.namesOf binds})\n\n" ++
    s!"theorem {f}.starts{binds} : {f}.inv{apps} 0 {vs} :=\n  A64Safe.Lent.starts {f}.lends rfl {into}\n\n" ++
    s!"theorem {f}.outside {proof} ({f}.starts{All.namesOf binds}) hB{rest}"

end A64Safe.Lent
