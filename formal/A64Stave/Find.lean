import A64Stave.Check

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (Prog E)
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

def isLit : E → Bool
  | .lit _ => true
  | _ => false

def liveIn (n : Nat) (at' : Nat → Nat → Bool) : Prog → Nat → Bool
  | .bind _ _ p, k => liveIn n at' p k
  | .ite _ a b, k => liveIn n at' a k || liveIn n at' b k
  | .callT _ _ _ p, k => liveIn n at' p k
  | .callP _ _ _ p, k => liveIn n at' p k
  | .load w o p, k => cellsOf n w o k || liveIn n at' p k
  | .store w _ o _ p, k => if isLit o then !cellsOf n w o k && liveIn n at' p k else decide (k < n)
  | .jump h _, k => at' h k
  | _, _ => false

def liveAll (n : Nat) (ps : List Prog) : Nat → Array (Array Bool)
  | 0 => (ps.map fun _ => Array.replicate n false).toArray
  | i + 1 =>
    let a := liveAll n ps i
    let b := (ps.map fun p => ((List.range n).map fun k => liveIn n (fun h k => ((a[h]?.getD #[])[k]?).getD false) p k).toArray).toArray
    if a == b then a else b

def trace (c : Ctx) (spot : Bid) : Nat → Prog → St → List St
  | 0, _, _ => []
  | fuel + 1, p, st =>
    let step (st : St) (i : Inst) (is : List Inst) : List St :=
      match valT c.fl c.M.tab st.D st.I i with
      | .ok v => trace c spot fuel p (st.next is i.res v)
      | .error _ => []
    let into (t : Ir.Target) (p : Prog) : List St :=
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
          | .jump _ _ => if t.blk == spot then (match st.enter c t with | .ok st' => [st'] | .error _ => []) else into t p
          | _ => into t p
        | .cbr v a b =>
          match (opndT c.M.tab st.I v).bind litB with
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

def sameT : Option T → Option T → Bool
  | some a, some b => T.beq a b
  | _, _ => false

def opndIds (os : List Ir.Opnd) : List Vid := os.filterMap fun o => match o with
  | .val v => some v
  | _ => none

def usedBy (b : Block) : List Vid :=
  (b.insts.toList.flatMap fun i => opndIds i.args) ++ match b.term with
    | .br t => opndIds t.args
    | .cbr c t u => opndIds (c :: (t.args ++ u.args))
    | .ret (some o) => opndIds [o]
    | _ => []

def whereCell (seen : Vid → Bool) (ents : List St) (k : Nat) : Cl :=
  match ents with
  | [] => .off
  | st :: rest =>
    match Cells.at st.Z k with
    | none => .off
    | some t =>
      let fixed := match t with
        | .lit _ (.ofNat n) => if rest.all fun s => sameT (Cells.at s.Z k) (some t) then some n else none
        | _ => none
      match fixed with
      | some n => .lit n
      | none =>
        let l := st.I.all
        match (l.filter (fun p => seen p.1) ++ l).find? fun (v, u) => sameT u (some t) && rest.all fun s => sameT (IEnv.get s.I v) (Cells.at s.Z k) with
        | some (v, _) => .at v
        | none => .off

def Cert.find (fl : Bool) (M : Module) (f : FnId) (u : A64Run.Fn) (ps : List Prog) (callees : List FnId) : Except Why Cert := do
  if u.size % 4 != 0 || u.size > 256 then throw (.size u.size)
  let fuel := 100000
  let params := u.heads.map (·.params)
  if params.length ≤ 1 then return ⟨callees, [], fuel⟩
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
  let decl := declared params withPc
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
  let join := joins.find? fun b => joins.all fun a => a == b || reaches a b
  let some spot := head <|> join | throw .shape
  let n := u.size / 4
  let used := liveAll n ps (n * ps.length)
  let put (k : Nat) : Bool := (ps.drop 1).any fun p => stores n p k
  let kept (k : Nat) : Bool := ((used.toList.drop 1).any fun l => (l[k]?).getD false) && put k
  let cells := if head.isSome then (List.range n).filter kept else []
  let inn := cells.map Place.cell ++ decl.filter (written withPc (ps.drop 1))
  let zip (extra : Bool) (b : Option Bid) (vs : List Place) : Except Why (List (Place × Vid)) :=
    match b.bind (bs[·]?) with
    | some x =>
      let xs := x.params.map (·.1)
      let xs := if extra then xs.drop (xs.length - vs.length) else xs
      if vs.length == xs.length then .ok (vs.zip xs) else .error (.block (b.getD 0))
    | none => .ok []
  let at' := (← zip false (if inn.isEmpty then none else head) inn) ++ (← zip (n != 0) (if inn.length - cells.length == decl.length then none else join) ent)
  let get (p : Place) : Option Vid := (at'.find? (·.1 == p)).map (·.2)
  let zs ← if n == 0 then pure [] else do
    let c := ctxOf fl M f u ⟨callees, params.drop 1 |>.map fun _ => ⟨spot, [], []⟩, fuel⟩
    let some b := bs[0]? | throw .types
    let ws := params.headD []
    let I := bindT b.params (ws.zipIdx.map fun (w, j) => mvC ((argK fl u.sig).getD j .bits) w j) .nil
    let ents := trace c spot fuel (ps.headD (.ret (.lit 0)))
      ⟨ws.length, parsAt (fun j => (argK fl u.sig).getD j .bits) 0 ws, .nil, I, List.replicate n (some (zero .u32)), b.insts.toList, b.term, []⟩
    let region := (ids.filter fun b => b == spot || reaches spot b).flatMap fun b => match bs[b]? with
      | some x => usedBy x
      | none => []
    pure <| (List.range n).map fun k => match get (.cell k) with
      | some v => Cl.at v
      | none => if put k && head.isSome then .off else whereCell (fun v => region.contains v) ents k
  let dbls := bs.toList.flatMap fun x => x.params.filterMap fun p => if isF64 (M.tab.types.key p.2) then some p.1 else none
  let sites ← (params.zipIdx.drop 1).mapM fun (ws, h) => do
    let locs ← (List.range ws.length).mapM fun j => match get (.par h j) with
      | some v => .ok (v, if dbls.contains v then Loc.dbl j else Loc.par j)
      | none => .error (Why.jump h)
    let pc := if withPc then (get .pc).toList.map fun v => (v, Loc.lit .u32 (Int.ofNat h)) else []
    return ⟨spot, locs ++ pc, zs⟩
  return ⟨callees, sites, fuel⟩

end A64Stave
