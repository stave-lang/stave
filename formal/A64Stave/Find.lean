import A64Stave.FloatMark

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (Prog E Cnd Rhs)
open Ir (Module Block Bid Vid FnId Inst Term)

inductive Place where
  | cell (k : Nat)
  | par (h j : Nat)
  | pc
  deriving DecidableEq, Repr

def succsOf (b : Block) : List Bid :=
  match b.term with
  | .br t => [t.blk]
  | .cbr _ t u => [t.blk, u.blk]
  | .switch _ cs d => d.blk :: cs.map (·.2.blk)
  | _ => []

def reachStep (ss : Array (List Bid)) : Nat → List Bid → Array Bool → Array Bool
  | 0, _, seen => seen
  | _, [], seen => seen
  | k + 1, b :: todo, seen =>
    if seen.getD b true then reachStep ss k todo seen
    else reachStep ss k ((ss.getD b []) ++ todo) (seen.set! b true)

def reachOf (ss : Array (List Bid)) (b : Bid) : Array Bool :=
  let edges := ss.foldl (fun n l => n + l.length) 1
  reachStep ss (2 * edges + ss.size) (ss.getD b []) (Array.replicate ss.size false)

def declared (params : List (List Width)) (withPc : Bool) : List Place :=
  ((params.zipIdx.drop 1).flatMap fun (ws, h) => (List.range ws.length).map fun j => .par h j) ++ if withPc then [.pc] else []

def written (withPc : Bool) (ps : List Prog) : Place → Bool
  | .par h _ => ps.any fun p => (A64Run.jumps p).any (·.1 == h)
  | .pc => withPc && ps.any fun p => !(A64Run.jumps p).isEmpty
  | .cell _ => false

def cellsOf (n : Nat) (w : Width) : E → Nat → Bool
  | .lit o, k => decide (k < n) && (k == o / 4 || (w == .x && k == o / 4 + 1))
  | _, k => decide (k < n)

def stores (n : Nat) : Prog → Nat → Bool
  | .bind _ _ p, k => stores n p k
  | .ite _ a b, k => stores n a k || stores n b k
  | .callT _ _ _ p, k => stores n p k
  | .callP _ _ _ p, k => stores n p k
  | .load _ _ p, k => stores n p k
  | .store w _ o _ p, k => cellsOf n w o k || stores n p k
  | _, _ => false

def liveIn (n : Nat) (at' : Nat → Nat → Bool) : Prog → Nat → Bool
  | .bind _ _ p, k => liveIn n at' p k
  | .ite _ a b, k => liveIn n at' a k || liveIn n at' b k
  | .callT _ _ _ p, k => liveIn n at' p k
  | .callP _ _ _ p, k => liveIn n at' p k
  | .load w o p, k => cellsOf n w o k || liveIn n at' p k
  | .store w _ o _ p, k => if isLitE o then !cellsOf n w o k && liveIn n at' p k else decide (k < n)
  | .jump h _, k => at' h k
  | _, _ => false

def liveAll (n : Nat) (ps : List Prog) : Nat → Array (Array Bool)
  | 0 => (ps.map fun _ => Array.replicate n false).toArray
  | i + 1 =>
    let a := liveAll n ps i
    let b := (ps.map fun p => ((List.range n).map fun k => liveIn n (fun h k => ((a[h]?.getD #[])[k]?).getD false) p k).toArray).toArray
    if a == b then a else b

def bitsE : E → Nat
  | .lit _ => 0
  | .var _ i => 1 <<< i
  | .bin _ a b => bitsE a ||| bitsE b
  | .shi _ a _ => bitsE a
  | .not a => bitsE a
  | .low a => bitsE a
  | .sx a => bitsE a
  | .mulh _ a b => bitsE a ||| bitsE b
  | .bit _ a => bitsE a

def bitsC : Cnd → Nat
  | .tt => 0
  | .ff => 0
  | .cmp _ _ a b => bitsE a ||| bitsE b
  | .bit _ a _ => bitsE a
  | .carry _ a b => bitsE a ||| bitsE b
  | .addOv _ a b => bitsE a ||| bitsE b
  | .subOv _ a b => bitsE a ||| bitsE b
  | .not c => bitsC c
  | .and a b => bitsC a ||| bitsC b
  | .or a b => bitsC a ||| bitsC b

def bitsR : Rhs → Nat
  | .val e => bitsE e
  | .sel c a b => bitsC c ||| bitsE a ||| bitsE b

def bitsL (as : List (Width × E)) : Nat := as.foldl (fun m a => m ||| bitsE a.2) 0

def reads (n : Nat) (cell : Nat → Nat → Bool) (at' : Nat → Nat) : Prog → Nat → Nat
  | .ret e, _ => bitsE e
  | .bind _ r k, i => let l := reads n cell at' k (i + 1); if l.testBit i then l ||| bitsR r else l
  | .ite c a b, i => bitsC c ||| reads n cell at' a i ||| reads n cell at' b i
  | .jump h as, _ => as.zipIdx.foldl (fun m (a, j) => if (at' h).testBit j then m ||| bitsE a.2 else m) 0
  | .callT _ g as k, i =>
    let l := reads n cell at' k (i + 1)
    if A64Run.fbase ≤ g && !l.testBit i then l else l ||| bitsL as
  | .callP _ _ as k, i => reads n cell at' k (i + 1) ||| bitsL as
  | .load _ o k, i => let l := reads n cell at' k (i + 1); if l.testBit i then l ||| bitsE o else l
  | .store w _ o v k, i =>
    let l := reads n cell at' k i
    if (List.range n).any fun c => cellsOf n w o c && liveIn n cell k c then l ||| bitsE o ||| bitsE v else l
  | .loadN _ o k, i => reads n cell at' k (i + 1) ||| bitsE o
  | .storeN _ _ o v k, i => reads n cell at' k i ||| bitsE o ||| bitsE v

def readAll (n : Nat) (cell : Nat → Nat → Bool) (ps : List (Prog × Nat)) : Nat → Array Nat
  | 0 => (ps.map fun _ => 0).toArray
  | i + 1 =>
    let a := readAll n cell ps i
    let b := (ps.map fun (p, k) => reads n cell (fun h => a.getD h 0) p k % 2 ^ k).toArray
    if a == b then a else b

structure Way where
  h : Nat
  st : St
  as : List (Width × T)

def trace (c : Ctx) (spot : Bid) : Nat → Prog → St → List Way
  | 0, _, _ => []
  | fuel + 1, p, st =>
    let step (st : St) (i : Inst) (is : List Inst) : List Way :=
      match valT c.fl c.M.tab st.D st.I i with
      | .ok v => trace c spot fuel p (st.next is i.res v)
      | .error _ => []
    let into (t : Ir.Target) (p : Prog) : List Way :=
      match st.enter c t with
      | .ok st' => trace c spot fuel p st'
      | .error _ => []
    match need c p st with
    | .bad _ => []
    | .step k st' => trace c spot fuel k st'
    | .want q w t z k =>
      match st.is with
      | i :: is =>
        match i.op with
        | .call _ => trace c spot fuel k (st.skip q w t z)
        | _ =>
          match valT c.fl c.M.tab st.D st.I i with
          | .ok v => if T.beq t v then trace c spot fuel k (st.hit q w t z is i.res) else trace c spot fuel p (st.next is i.res v)
          | .error _ => []
      | [] =>
        match st.t with
        | .br t => into t p
        | _ => trace c spot fuel k (st.skip q w t z)
    | .rest =>
      match st.is with
      | i :: is =>
        match i.op, p with
        | .call _, .callT w g _ k => trace c spot fuel k (st.ans (ansC c g) w is i.res)
        | .call _, .callP w g _ k => trace c spot fuel k (st.ans (ansC c g) w is i.res)
        | _, _ => step st i is
      | [] =>
        match st.t with
        | .br t =>
          match p with
          | .jump h as =>
            if t.blk == spot then
              match st.enter c t with
              | .ok st' => [⟨h, st', (xArgs st'.S st'.D as).getD []⟩]
              | .error _ => []
            else into t p
          | _ => into t p
        | .cbr v a b =>
          match (opndT c.M.tab st.D st.I v).bind litB with
          | some z => into (if z then a else b) p
          | none =>
            match p with
            | .ite _ x y => into a x ++ into b y
            | _ => []
        | _ => []

def Tr.all {α : Type} : Tr α → List α
  | .nil => []
  | .leaf l => l
  | .node l r => l.all ++ r.all

def opndIds (os : List Ir.Opnd) : List Vid := os.filterMap fun o => match o with
  | .val v => some v
  | _ => none

def usedBy (b : Block) : List Vid :=
  (b.insts.toList.flatMap fun i => opndIds i.args) ++ match b.term with
    | .br t => opndIds t.args
    | .cbr c t u => opndIds (c :: (t.args ++ u.args))
    | .ret (some o) => opndIds [o]
    | _ => []

def cellIs (st : St) (k : Nat) (c : Cl) : Bool :=
  let z := Cells.at st.Z k
  match c with
  | .at v => match z, IEnv.get st.I v with
    | some t, some u => eqF st.D t u
    | _, _ => false
  | .lo v => isHalf st.D st.I v z (Cells.at st.Z (k + 1))
  | .hi v => isHalf st.D st.I v (Cells.at st.Z (k - 1)) z
  | .lit n => match z with
    | some t => eqF st.D t (A64Stave.lit .u32 (Int.ofNat n))
    | none => false
  | .off => true

def whereCell (first : List Vid) (ents : List St) (used : List Vid) (k : Nat) : Cl :=
  match ents with
  | [] => .off
  | st :: _ =>
    let ok (c : Cl) : Bool := ents.all fun s => cellIs s k c
    let zero := match (Cells.at st.Z k).bind cst with
      | some n => if ok (.lit n) then some n else none
      | none => none
    match zero with
    | some n => .lit n
    | none =>
      let l := first.filter (fun v => !used.contains v) ++ first
      match l.find? fun v => ok (.at v) with
      | some v => .at v
      | none => match (if k % 2 == 0 then l.find? fun v => ok (.lo v) else none) with
        | some v => .lo v
        | none => .off

def clV : Cl → List Vid
  | .at v => [v]
  | .lo v => [v]
  | .hi v => [v]
  | _ => []

def whereAll (first : List Vid) (ents : List St) (fixed : Nat → Option Cl) (put : Nat → Bool) : Nat → Nat → List Vid → List Cl
  | 0, _, _ => []
  | n + 1, k, used =>
    match fixed k with
    | some c => c :: whereAll first ents fixed put n (k + 1) used
    | none =>
      if put k then .off :: whereAll first ents fixed put n (k + 1) used
      else match whereCell first ents used k, n with
        | .lo v, n + 1 => .lo v :: .hi v :: whereAll first ents fixed put n (k + 2) (v :: used)
        | .lo _, 0 => [.off]
        | c, n => c :: whereAll first ents fixed put n (k + 1) (clV c ++ used)

inductive Spotted where
  | par (h j : Nat) (v : Vid)
  | cell (k : Nat) (c : Cl)
  | pc (v : Vid)

def pairUp (dbl : Vid → Bool) : Nat → List Place → List Vid → Option (List Spotted)
  | 0, _, _ => none
  | _, [], [] => some []
  | n + 1, .cell k :: ps, v :: xs =>
    if dbl v then (pairUp dbl n (if ps.head? == some (.cell (k + 1)) then ps.drop 1 else ps) xs).map fun l => .cell k (.lo v) :: .cell (k + 1) (.hi v) :: l
    else (pairUp dbl n ps xs).map (.cell k (.at v) :: ·)
  | n + 1, .par h j :: ps, v :: xs => (pairUp dbl n ps xs).map (.par h j v :: ·)
  | n + 1, .pc :: ps, v :: xs => (pairUp dbl n ps xs).map (.pc v :: ·)
  | _, _, _ => none

structure Try where
  wide : Bool := false
  dead : Bool := false
  extra : Bool := false
  spot : Nat := 0

def Cert.make (t : Try) (fl : Bool) (M : Module) (f : FnId) (u : A64Run.Fn) (ps : List Prog) (callees : List FnId) : Except Why Cert := do
  if u.size % 4 != 0 || u.size > 256 then throw (.size u.size)
  let fuel := 100000
  let params := u.heads.map (·.params)
  if params.length ≤ 1 then return ⟨callees, [], fuel, t.wide⟩
  let some bs := M.body? f | throw .types
  let ss := bs.map succsOf
  let rs := (List.range bs.size).toArray.map (reachOf ss)
  let reaches (a b : Bid) : Bool := (rs.getD a #[]).getD b false
  let ids := List.range bs.size
  let cyc (b : Bid) : Bool := reaches b b
  let live (b : Bid) : Bool := b == 0 || reaches 0 b
  let head := ids.find? fun b => cyc b && ids.any fun a => live a && !cyc a && (ss.getD a []).contains b
  let joins := ids.filter fun b => b != 0 && live b && !cyc b && ids.all fun a => !(cyc a && reaches a b)
  let withPc := params.length > 2
  let n := u.size / 4
  let used := liveAll n ps (n * ps.length)
  let isLive (h k : Nat) : Bool := ((used[h]?.getD #[])[k]?).getD false
  let seen := if t.dead then readAll n isLive (ps.zip (params.map List.length)) ((params.map List.length).sum + 1) else #[]
  let wanted (p : Place) : Bool := match p with
    | .par h j => !t.dead || (seen.getD h 0).testBit j
    | _ => true
  let decl := (declared params withPc).filter wanted
  let ent := decl.filter (written withPc (ps.take 1))
  let kind (p : Place) (k : Ir.Key) : Bool := match p with
    | .par h j => match (params[h]?.getD [])[j]? with
      | some w => keyIs .bits w k || (fl && keyIs .dbl w k)
      | none => false
    | _ => keyIs .bits .w k
  let fits (b : Bid) : Bool := match bs[b]? with
    | some x =>
      let xs := if ent.isEmpty then x.params else x.params.drop (x.params.length - ent.length)
      xs.length == ent.length && (xs.zip ent).all fun (x, p) => kind p (M.tab.types.key x.2)
    | none => false
  let joins := joins.filter fits
  let best := joins.find? fun b => joins.all fun a => a == b || reaches a b
  let order := match head with
    | some h => [h]
    | none => best.toList ++ joins.filter fun b => some b != best
  let some spot := order[t.spot]? | throw .shape
  let put (k : Nat) : Bool := (ps.drop 1).any fun p => stores n p k
  let kept (k : Nat) : Bool := ((used.toList.drop 1).any fun l => (l[k]?).getD false) && put k
  let cells := if head.isSome then (List.range n).filter kept else []
  let inn := cells.map Place.cell ++ decl.filter (written withPc (ps.drop 1))
  let dbls := bs.toList.flatMap fun x => x.params.filterMap fun p => if isF64 (M.tab.types.key p.2) then some p.1 else none
  let zip (extra : Bool) (b : Option Bid) (vs : List Place) : Except Why (List Spotted) :=
    match b.bind (bs[·]?) with
    | some x =>
      let xs := x.params.map (·.1)
      let xs := if extra then xs.drop (xs.length - vs.length) else xs
      match pairUp dbls.contains (vs.length + 1) vs xs with
      | some l => .ok l
      | none => .error (.block (b.getD 0))
    | none => .ok []
  let join := if head.isSome then best else some spot
  let at' := (← zip false (if inn.isEmpty then none else head) inn) ++ (← zip (n != 0) (if inn.length - cells.length == decl.length then none else join) ent)
  let par (h j : Nat) : Option Vid := at'.findSome? fun p => match p with
    | .par h' j' v => if h == h' && j == j' then some v else none
    | _ => none
  let pcV : Option Vid := at'.findSome? fun p => match p with
    | .pc v => some v
    | _ => none
  let cellC (k : Nat) : Option Cl := at'.findSome? fun p => match p with
    | .cell k' c => if k == k' then some c else none
    | _ => none
  let zeros := if n == 0 then [] else zeroBits u ps
  let c := ctxOf fl M f u ⟨callees, params.drop 1 |>.map fun _ => ⟨spot, [], [], []⟩, fuel, t.wide⟩
  let some b0 := bs[0]? | throw .types
  let ws := params.headD []
  let args := bindT b0.params (ws.zipIdx.map fun (w, j) => mvC ((argK fl u.sig).getD j .bits) w j) .nil
  let ways := if n == 0 && !t.extra then [] else trace c spot fuel (ps.headD (.ret (.lit 0)))
      ⟨ws.length, parsAt (fun j => (argK fl u.sig).getD j .bits) (fun _ => 0) 0 ws, .nil, args, List.replicate n (some (zero .u32)), b0.insts.toList, b0.term, []⟩
  let region := if n == 0 && !t.extra then [] else (ids.filter fun b => b == spot || reaches spot b).flatMap fun b => match bs[b]? with
    | some x => usedBy x
    | none => []
  let first := (match ways with
    | [] => []
    | w :: _ => let l := (w.st.I.all.map (·.1)).mergeSort; l.filter region.contains ++ l.filter fun v => !region.contains v)
  let zs := whereAll first (ways.map (·.st)) cellC (fun k => put k && head.isSome) n 0 []
  let mine := (bs[spot]?.map fun x => x.params.map (·.1)).getD []
  let bound := zs.flatMap clV
  let same := if !t.extra then [] else (region.eraseDups.filter fun v => !bound.contains v && !mine.contains v).filterMap fun v =>
    let ns := ways.map fun w => (IEnv.get w.st.I v).bind cst
    match ns with
    | some n :: _ => if ns.all (· == some n) then some (v, Loc.lit .u64 (Int.ofNat n)) else none
    | _ => (bound.find? fun b => !mine.contains b && !ways.isEmpty && ways.all fun w => match IEnv.get w.st.I v, IEnv.get w.st.I b with
      | some a, some b => eqF w.st.D a b
      | _, _ => false).map fun b => (v, Loc.same b)
  let sites ← (params.zipIdx.drop 1).mapM fun (ws, h) => do
    let locs ← (List.range ws.length).filterMapM fun j => match par h j with
      | some v => .ok (some (v, if dbls.contains v then Loc.dbl j else Loc.par j))
      | none => if wanted (.par h j) then .error (Why.jump h) else .ok none
    let pc := if withPc then pcV.toList.map fun v => (v, Loc.lit .u32 (Int.ofNat h)) else []
    return ⟨spot, locs ++ pc ++ same, zs, zeros.getD h []⟩
  return ⟨callees, sites, fuel, t.wide⟩

def tries (fl : Bool) (u : A64Run.Fn) (ps : List Prog) : List Try :=
  let ns := u.heads.map (·.params.length)
  let wide := fl && u.size != 0 && u.size % 8 == 0 && allFar ps (zeroBits u ps) ns
  let base : List Try := [{ wide := false }, { dead := true }] ++ (if u.size == 0 then [] else [{ extra := true }, { dead := true, extra := true }])
  let more : List Try := (List.range 8).flatMap fun k => [{ spot := k + 1 }, { dead := true, extra := true, spot := k + 1 }]
  let all : List Try := base ++ (if u.heads.length ≤ 1 then [] else more)
  (if wide then all.map (fun t => { t with wide := true }) else []) ++ all

def Cert.find (fl : Bool) (M : Module) (f : FnId) (u : A64Run.Fn) (ps : List Prog) (callees : List FnId) : Except Why Cert :=
  let rec go : List Try → Option Why → Except Why Cert
    | [], e => .error (e.getD .shape)
    | t :: ts, e => match Cert.make t fl M f u ps callees with
      | .error w => go ts (e.getD w)
      | .ok c => match runK fl M f u ps c with
        | .ok _ => .ok c
        | .error w => go ts (e.getD w)
  go (tries fl u ps) none

end A64Stave
