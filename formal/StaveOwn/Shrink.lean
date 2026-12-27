import StaveOwn.Print

namespace StaveOwn.Shrink

open StaveCore (IntTy nth?)

abbrev Ctx := List (VarId × Ty)

def lookup : Ctx → VarId → Option Ty
  | [], _ => none
  | (y, t) :: r, x => if x = y then some t else lookup r x

def partTy (P : Prog) (k i : Nat) : Ty → Option Ty
  | .adt d => (nth? P.types d).bind fun td => (nth? td.ctors k).bind fun τs => nth? τs i
  | .opt t => if k = 1 ∧ i = 0 then some t else none
  | _ => none

mutual

def exprTy (P : Prog) : Nat → Ctx → Expr → Option Ty
  | 0, _, _ => none
  | n + 1, G, e => match e with
    | .int t _ => some (.int t)
    | .opaque t _ => some (.int t)
    | .bool _ => some .bool
    | .copy p => placeTy P n G p
    | .move x => lookup G x
    | .ref m p => (placeTy P n G p).map (.ref m)
    | .sub m p _ _ => match placeTy P n G p with
      | some (.arr t _) => some (.slice m t)
      | _ => none
    | .len _ => some (.int .usize)
    | .un _ e => exprTy P n G e
    | .bin _ e _ => exprTy P n G e
    | .cmp _ _ _ => some .bool
    | .land _ _ => some .bool
    | .lor _ _ => some .bool
    | .cast _ _ t => some (.int t)
    | .ifte _ e _ => exprTy P n G e
    | .con (.user d) _ _ => some (.adt d)
    | .con (.opt t) _ _ => some (.opt t)
    | .arr [] => none
    | .arr (e :: es) => (exprTy P n G e).map fun t => .arr t (es.length + 1)
    | .call f _ => (nth? P.fns f).map Fn.ret
    | .replace _ e => exprTy P n G e
    | .swap _ _ => some .unit
    | .drop _ => some .unit
termination_by structural n => n

def placeTy (P : Prog) : Nat → Ctx → Place → Option Ty
  | 0, _, _ => none
  | n + 1, G, p => match p with
    | .var x => lookup G x
    | .tmp e => exprTy P n G e
    | .field p i => (placeTy P n G p).bind (partTy P 0 i)
    | .index p _ => match placeTy P n G p with
      | some (.arr t _) => some t
      | _ => none
    | .deref p => match placeTy P n G p with
      | some (.ref _ t) => some t
      | some (.slice _ t) => some (.arr t 0)
      | _ => none
termination_by structural n => n

end

mutual

def patCtx (P : Prog) : Pat → Ty → Ctx
  | .bind _ x, t => [(x, t)]
  | .con _ k ps, t => patsCtx P ps t k 0
  | _, _ => []
termination_by structural q => q

def patsCtx (P : Prog) : List Pat → Ty → Nat → Nat → Ctx
  | [], _, _, _ => []
  | q :: qs, t, k, i => ((partTy P k i t).elim [] (patCtx P q)) ++ patsCtx P qs t k (i + 1)
termination_by structural qs => qs

end

def bindCtx (P : Prog) (q : Pat) : Option Ty → Ctx
  | some (.ref m t) =>
    if q.isTest then (patCtx P q t).map fun b => (b.1, .ref m b.2) else patCtx P q (.ref m t)
  | some t => patCtx P q t
  | none => []

def deep : Nat := 1000

def after (P : Prog) (G : Ctx) : Stmt → Ctx
  | .at _ st => after P G st
  | .decl x _ t _ => (x, t) :: G
  | .letP q p => bindCtx P q (placeTy P deep G p) ++ G
  | _ => G

def itemTy : Option Ty → Option Ty
  | some (.arr t _) => some t
  | _ => none

def zero (P : Prog) : Nat → Ty → Option Expr
  | 0, _ => none
  | n + 1, t => match t with
    | .int t => some (.int t 0)
    | .bool => some (.bool false)
    | .opt t => some (.con (.opt t) 0 [])
    | .arr t k => (zero P n t).map fun e => .arr (List.replicate k e)
    | .adt d => (nth? P.types d).bind fun td =>
      (List.range td.ctors.length).findSome? fun k =>
        (nth? td.ctors k).bind fun τs => (τs.mapM (zero P n)).map (.con (.user d) k)
    | _ => none
termination_by structural n => n

def plain : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .int _ _ => true
    | .bool _ => true
    | .con _ _ es => es.all (plain n)
    | .arr es => es.all (plain n)
    | _ => false
termination_by structural n => n

def sameCtor : Expr → Expr → Bool
  | .con _ j _, .con _ k _ => j == k
  | _, _ => true

def placeParts : Nat → Place → List Expr
  | 0, _ => []
  | n + 1, p => match p with
    | .var _ => []
    | .tmp e => [e]
    | .field p _ => placeParts n p
    | .index p e => e :: placeParts n p
    | .deref p => placeParts n p
termination_by structural n => n

def parts : Expr → List Expr
  | .copy p => placeParts deep p
  | .ref _ p => placeParts deep p
  | .sub _ p a b => a :: b :: placeParts deep p
  | .len p => placeParts deep p
  | .un _ e => [e]
  | .bin _ a b => [a, b]
  | .cmp _ a b => [a, b]
  | .land a b => [a, b]
  | .lor a b => [a, b]
  | .cast _ e _ => [e]
  | .ifte c a b => [a, b, c]
  | .con _ _ es => es
  | .arr es => es
  | .call _ es => es
  | .replace r e => [e, r]
  | .swap a b => [a, b]
  | .drop e => [e]
  | _ => []

def ints (z : Int) : List Int :=
  (if z = 0 then [] else [0]) ++ (if z = 0 ∨ z = 1 then [] else [1])
    ++ (if z.natAbs > 3 then [z / 2] else [])

def each {α : Type} (f : α → List α) : List α → List (List α)
  | [] => []
  | x :: xs => (f x).map (· :: xs) ++ (each f xs).map (x :: ·)

def erase {α : Type} (xs : List α) (i : Nat) : List α := xs.take i ++ xs.drop (i + 1)

def singles {α : Type} (xs : List α) : List (List α) := (List.range xs.length).map (erase xs)

mutual

def exprEdits (P : Prog) : Nat → Ctx → Expr → List Expr
  | 0, _, _ => []
  | n + 1, G, e =>
    let t := exprTy P n G e
    let whole := (t.bind (zero P n)).toList.filter fun z => !plain n e || !sameCtor z e
    let up := if t.isSome then (parts e).filter fun x => exprTy P n G x == t else []
    let one := fun (f : Expr → Expr) (a : Expr) => (exprEdits P n G a).map f
    let at' := fun (f : Place → Expr) (p : Place) => (placeEdits P n G p).map f
    let many := fun (f : List Expr → Expr) (es : List Expr) => (each (exprEdits P n G) es).map f
    whole ++ up ++ match e with
      | .int t z => (ints z).map (.int t)
      | .opaque t z => .int t z :: (ints z).map (.opaque t)
      | .bool b => if b then [.bool false] else []
      | .copy p => at' .copy p
      | .move _ => []
      | .ref m p => at' (.ref m) p
      | .sub m p a b => at' (.sub m · a b) p ++ one (.sub m p · b) a ++ one (.sub m p a) b
      | .len p => at' .len p
      | .un op a => one (.un op) a
      | .bin op a b => one (.bin op · b) a ++ one (.bin op a) b
      | .cmp op a b => one (.cmp op · b) a ++ one (.cmp op a) b
      | .land a b => one (.land · b) a ++ one (.land a) b
      | .lor a b => one (.lor · b) a ++ one (.lor a) b
      | .cast k a t => one (.cast k · t) a
      | .ifte c a b => one (.ifte · a b) c ++ one (.ifte c · b) a ++ one (.ifte c a) b
      | .con h k es => many (.con h k) es
      | .arr es => many .arr es
      | .call f es => many (.call f) es
      | .replace r a => one (.replace r) a ++ one (.replace · a) r
      | .swap a b => one (.swap · b) a ++ one (.swap a) b
      | .drop a => one .drop a
termination_by structural n => n

def placeEdits (P : Prog) : Nat → Ctx → Place → List Place
  | 0, _, _ => []
  | n + 1, G, p => match p with
    | .var _ => []
    | .tmp e => (exprEdits P n G e).map .tmp
    | .field p i => (placeEdits P n G p).map (.field · i)
    | .index p e => (placeEdits P n G p).map (.index · e) ++ (exprEdits P n G e).map (.index p)
    | .deref p => (placeEdits P n G p).map .deref
termination_by structural n => n

end

mutual

def patEdits : Pat → List Pat
  | .bind _ _ => [.wild]
  | .con h k ps => .wild :: (patsEdits ps).map (.con h k)
  | .int _ => [.wild]
  | .bool _ => [.wild]
  | .wild => []
termination_by structural q => q

def patsEdits : List Pat → List (List Pat)
  | [] => []
  | q :: qs => (patEdits q).map (· :: qs) ++ (patsEdits qs).map (q :: ·)
termination_by structural qs => qs

end

mutual

def unloop : Stmt → List Stmt
  | .brk => []
  | .cont => []
  | .at _ st => unloop st
  | .ifte c a b => [.ifte c (unloops a) (unloops b)]
  | .matchS p arms => [.matchS p (unloopArms arms)]
  | .block ss => [.block (unloops ss)]
  | st => [st]
termination_by structural st => st

def unloops : List Stmt → List Stmt
  | [] => []
  | st :: ss => unloop st ++ unloops ss
termination_by structural ss => ss

def unloopArms : List (Pat × List Stmt) → List (Pat × List Stmt)
  | [] => []
  | (q, ss) :: r => (q, unloops ss) :: unloopArms r
termination_by structural arms => arms

end

def halves : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, k => if k = 0 then [] else k :: halves n (k / 2)

def cuts {α : Type} (xs : List α) : List (List α) :=
  (halves 40 xs.length).flatMap fun k =>
    (List.range ((xs.length + k - 1) / k)).reverse.map fun i => xs.take (i * k) ++ xs.drop (i * k + k)

mutual

def stmtEdits (P : Prog) : Nat → Ctx → Stmt → List (List Stmt)
  | 0, _, _ => []
  | n + 1, G, st =>
    let ex := fun (f : Expr → Stmt) (e : Expr) => (exprEdits P deep G e).map fun e => [f e]
    let pl := fun (f : Place → Stmt) (p : Place) => (placeEdits P deep G p).map fun p => [f p]
    let body := fun (f : List Stmt → Stmt) (G : Ctx) (ss : List Stmt) =>
      (listEdits P n G ss).map fun ss => [f ss]
    match st with
    | .at _ st => stmtEdits P n G st
    | .decl x m t (some e) => ex (fun e => .decl x m t (some e)) e
    | .decl _ _ _ none => []
    | .letP q p => (patEdits q).map (fun q => [.letP q p]) ++ pl (.letP q) p
    | .assign p e => ex (.assign p) e ++ pl (.assign · e) p
    | .opAssign op p e => [.assign p e] :: (ex (.opAssign op p) e ++ pl (.opAssign op · e) p)
    | .expr e => ex .expr e
    | .print tag ps => (singles ps).map fun ps => [.print tag ps]
    | .ifte c a b =>
      a :: b :: (ex (.ifte · a b) c ++ body (.ifte c · b) G a ++ body (.ifte c a) G b)
    | .matchS p arms =>
      let t := placeTy P deep G p
      arms.flatMap (fun arm => [arm.2, .letP arm.1 p :: arm.2]) ++ pl (.matchS · arms) p
        ++ (if arms.length ≤ 1 then [] else arms.map fun arm => [.matchS p [(.wild, arm.2)]])
        ++ (armEdits P n G t arms).map fun arms => [.matchS p arms]
    | .whileS c ss => unloops ss :: (ex (.whileS · ss) c ++ body (.whileS c) G ss)
    | .loopS ss => unloops ss :: body .loopS G ss
    | .forRange x t lo hi incl ss =>
      (.decl x false (.int t) (some lo) :: unloops ss)
        :: ((if incl then [[.forRange x t lo hi false ss]] else [])
          ++ ex (.forRange x t · hi incl ss) lo ++ ex (.forRange x t lo · incl ss) hi
          ++ body (.forRange x t lo hi incl) ((x, .int t) :: G) ss)
    | .forArr q e ss =>
      (match e with
        | .arr (a :: es) =>
          (.letP q (.tmp a) :: unloops ss)
            :: if es.isEmpty then [] else (singles (a :: es)).map fun es => [.forArr q (.arr es) ss]
        | _ => [])
        ++ (patEdits q).map (fun q => [.forArr q e ss]) ++ ex (.forArr q · ss) e
        ++ body (.forArr q e) (bindCtx P q (itemTy (exprTy P deep G e)) ++ G) ss
    | .brk => []
    | .cont => []
    | .ret none => []
    | .ret (some e) => ex (fun e => .ret (some e)) e
    | .block ss => ss :: body .block G ss
termination_by structural n => n

def armEdits (P : Prog) : Nat → Ctx → Option Ty → List (Pat × List Stmt) →
    List (List (Pat × List Stmt))
  | 0, _, _, _ => []
  | _ + 1, _, _, [] => []
  | n + 1, G, t, (q, ss) :: arms =>
    (patEdits q).map (fun q => (q, ss) :: arms)
      ++ (listEdits P n (bindCtx P q t ++ G) ss).map (fun ss => (q, ss) :: arms)
      ++ (armEdits P n G t arms).map ((q, ss) :: ·)
termination_by structural n => n

def listEdits (P : Prog) : Nat → Ctx → List Stmt → List (List Stmt)
  | 0, _, _ => []
  | n + 1, G, ss => cuts ss ++ itemEdits P n G ss
termination_by structural n => n

def itemEdits (P : Prog) : Nat → Ctx → List Stmt → List (List Stmt)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, G, st :: ss =>
    (stmtEdits P n G st).map (· ++ ss) ++ (itemEdits P n (after P G st) ss).map (st :: ·)
termination_by structural n => n

end

structure Change where
  call : FnId → List Expr → Option Expr := fun f es => some (.call f es)
  con : Head → Nat → List Expr → Option Expr := fun h k es => some (.con h k es)
  pat : Head → Nat → List Pat → Option Pat := fun h k ps => some (.con h k ps)
  field : Ty → Nat → Option Nat := fun _ i => some i
  type : TypeId → Option TypeId := some

def Change.ty (c : Change) : Ty → Option Ty
  | .adt d => (c.type d).map .adt
  | .opt t => (c.ty t).map .opt
  | .arr t n => (c.ty t).map (.arr · n)
  | .ref m t => (c.ty t).map (.ref m)
  | .slice m t => (c.ty t).map (.slice m)
  | t => some t

mutual

def Change.pats (c : Change) : Pat → Option Pat
  | .con h k ps => (c.patList ps).bind (c.pat h k)
  | q => some q
termination_by structural q => q

def Change.patList (c : Change) : List Pat → Option (List Pat)
  | [] => some []
  | q :: qs => (c.pats q).bind fun q => (c.patList qs).map (q :: ·)
termination_by structural qs => qs

end

mutual

def Change.expr (P : Prog) (c : Change) : Nat → Ctx → Expr → Option Expr
  | 0, _, _ => none
  | n + 1, G, e =>
    let ex := Change.expr P c n G
    let pl := Change.place P c n G
    match e with
    | .copy p => (pl p).map .copy
    | .move x => (lookup G x).map fun _ => .move x
    | .ref m p => (pl p).map (.ref m)
    | .sub m p a b => do return .sub m (← pl p) (← ex a) (← ex b)
    | .len p => (pl p).map .len
    | .un op a => (ex a).map (.un op)
    | .bin op a b => do return .bin op (← ex a) (← ex b)
    | .cmp op a b => do return .cmp op (← ex a) (← ex b)
    | .land a b => do return .land (← ex a) (← ex b)
    | .lor a b => do return .lor (← ex a) (← ex b)
    | .cast k a t => (ex a).map (.cast k · t)
    | .ifte a b d => do return .ifte (← ex a) (← ex b) (← ex d)
    | .con h k es => do c.con h k (← es.mapM ex)
    | .arr es => (es.mapM ex).map .arr
    | .call f es => do c.call f (← es.mapM ex)
    | .replace a b => do return .replace (← ex a) (← ex b)
    | .swap a b => do return .swap (← ex a) (← ex b)
    | .drop a => (ex a).map .drop
    | e => some e
termination_by structural n => n

def Change.place (P : Prog) (c : Change) : Nat → Ctx → Place → Option Place
  | 0, _, _ => none
  | n + 1, G, p =>
    let pl := Change.place P c n G
    match p with
    | .var x => (lookup G x).map fun _ => .var x
    | .tmp (.copy p) => pl p
    | .tmp (.move x) => (lookup G x).map fun _ => .var x
    | .tmp e => (Change.expr P c n G e).map .tmp
    | .field p i => do return .field (← pl p) (← c.field (← placeTy P n G p) i)
    | .index p e => do return .index (← pl p) (← Change.expr P c n G e)
    | .deref p => (pl p).map .deref
termination_by structural n => n

end

mutual

def Change.stmt (P : Prog) (c : Change) : Nat → Ctx → Stmt → Option Stmt
  | 0, _, _ => none
  | n + 1, G, st =>
    let ex := Change.expr P c deep G
    let pl := Change.place P c deep G
    let ss := Change.stmts P c n
    match st with
    | .at _ st => Change.stmt P c n G st
    | .decl x m t none => do return .decl x m (← c.ty t) none
    | .decl x m t (some e) => do return .decl x m (← c.ty t) (some (← ex e))
    | .letP q p => do return .letP (← c.pats q) (← pl p)
    | .assign p e => do return .assign (← pl p) (← ex e)
    | .opAssign op p e => do return .opAssign op (← pl p) (← ex e)
    | .expr e => (ex e).map .expr
    | .print tag ps => (ps.mapM pl).map (.print tag)
    | .ifte e a b => do return .ifte (← ex e) (← ss G a) (← ss G b)
    | .matchS p arms => do return .matchS (← pl p) (← Change.arms P c n G (placeTy P deep G p) arms)
    | .whileS e a => do return .whileS (← ex e) (← ss G a)
    | .loopS a => (ss G a).map .loopS
    | .forRange x t lo hi i a => do
      return .forRange x t (← ex lo) (← ex hi) i (← ss ((x, .int t) :: G) a)
    | .forArr q e a => do
      return .forArr (← c.pats q) (← ex e)
        (← ss (bindCtx P q (itemTy (exprTy P deep G e)) ++ G) a)
    | .ret (some e) => (ex e).map fun e => .ret (some e)
    | .block a => (ss G a).map .block
    | st => some st
termination_by structural n => n

def Change.arms (P : Prog) (c : Change) : Nat → Ctx → Option Ty → List (Pat × List Stmt) →
    Option (List (Pat × List Stmt))
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => some []
  | n + 1, G, t, (q, a) :: r => do
    return (← c.pats q, ← Change.stmts P c n (bindCtx P q t ++ G) a) :: (← Change.arms P c n G t r)
termination_by structural n => n

def Change.stmts (P : Prog) (c : Change) : Nat → Ctx → List Stmt → Option (List Stmt)
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | n + 1, G, st :: r => do
    return (← Change.stmt P c n G st) :: (← Change.stmts P c n (after P G st) r)
termination_by structural n => n

end

def wide : Nat := 100000

def Change.fn (P : Prog) (c : Change) (f : Fn) : Option Fn := do
  let params ← f.params.mapM fun p => (c.ty p.2).map (p.1, ·)
  return ⟨params, ← c.ty f.ret, ← Change.stmts P c wide f.params f.body⟩

def Change.prog (c : Change) (P : Prog) : Option Prog := do
  let types ← P.types.mapM fun d =>
    (d.ctors.mapM (List.mapM c.ty)).map fun cs => { d with ctors := cs }
  return ⟨types, ← P.fns.mapM (Change.fn P c), P.main⟩

def shift (gone i : Nat) : Option Nat :=
  if i = gone then none else some (if i > gone then i - 1 else i)

def setFn (P : Prog) (i : Nat) (f : Fn) : Prog :=
  { P with fns := P.fns.take i ++ f :: P.fns.drop (i + 1) }

def withoutFn (P : Prog) (f : Nat) : Option Prog := do
  let main ← shift f P.main
  let c : Change := { call := fun g es => (shift f g).map (.call · es) }
  let Q ← c.prog { P with fns := erase P.fns f, main := main }
  return { Q with main := main }

def withoutType (P : Prog) (d : Nat) : Option Prog := do
  let head : Head → Option Head := fun
    | .user e => (shift d e).map .user
    | .opt t => some (.opt t)
  let c : Change := {
    type := shift d
    con := fun h k es => (head h).map (.con · k es)
    pat := fun h k ps => (head h).map (.con · k ps) }
  let types ← (erase P.types d).mapM fun t =>
    (t.ctors.mapM (List.mapM c.ty)).map fun cs => { t with ctors := cs }
  return { P with types := types, fns := ← P.fns.mapM (Change.fn P c) }

def withoutParam (P : Prog) (f i : Nat) : Option Prog := do
  let c : Change := { call := fun g es => some (.call g (if g = f then erase es i else es)) }
  let fd ← nth? P.fns f
  let Q ← c.prog (setFn P f { fd with params := erase fd.params i })
  return Q

def withoutField (P : Prog) (d k i : Nat) : Option Prog := do
  let td ← nth? P.types d
  let hit : Head → Nat → Bool := fun h j => decide (h = .user d) && j == k
  let c : Change := {
    con := fun h j es => some (.con h j (if hit h j then erase es i else es))
    pat := fun h j ps => some (.con h j (if hit h j then erase ps i else ps))
    field := fun t j => if t = .adt d then shift i j else some j }
  let Q ← c.prog P
  let ctors := td.ctors.take k ++ ((nth? td.ctors k).map (erase · i)).toList ++ td.ctors.drop (k + 1)
  return { Q with types := P.types.take d ++ { td with ctors := ctors } :: P.types.drop (d + 1) }

def withoutDrop (P : Prog) (d : Nat) : Option Prog := do
  let td ← nth? P.types d
  if td.hasDrop then
    return { P with types := P.types.take d ++ { td with hasDrop := false } :: P.types.drop (d + 1) }
  else none

def emptied (P : Prog) (f : Nat) : Option Prog := do
  let fd ← nth? P.fns f
  if fd.body.length ≤ 1 then none
  else if fd.ret = .unit then return setFn P f { fd with body := [] }
  else return setFn P f { fd with body := [.ret (some (← zero P deep fd.ret))] }

def candidates (P : Prog) : List Prog :=
  let fns := List.range P.fns.length
  let types := List.range P.types.length
  fns.filterMap (withoutFn P) ++ fns.filterMap (emptied P) ++ types.reverse.filterMap (withoutType P)
    ++ (fns.flatMap fun f => match nth? P.fns f with
      | some fd => (List.range fd.params.length).filterMap (withoutParam P f)
          ++ (listEdits P wide fd.params fd.body).map fun ss => setFn P f { fd with body := ss }
      | none => [])
    ++ types.filterMap (withoutDrop P)
    ++ types.flatMap fun d => match nth? P.types d with
      | some td => (List.range td.ctors.length).flatMap fun k =>
          (List.range ((nth? td.ctors k).elim 0 List.length)).filterMap (withoutField P d k)
      | none => []

def closed (P : Prog) : Option Prog := ({} : Change).prog P

def follow (P : Prog) : List Nat → Option Prog
  | [] => some P
  | i :: r => (((candidates P)[i]?).bind closed).bind (follow · r)

def ends (fuel : Nat) (P : Prog) : Bool :=
  match (run fuel P).fin with
  | .stuck _ => false
  | .timeout => false
  | _ => true

def offers (ok : Prog → Bool) : List Prog → Nat → Nat → Nat × List (Nat × Prog)
  | [], at', _ => (at', [])
  | _ :: _, at', 0 => (at', [])
  | P :: r, at', n + 1 =>
    match (closed P).filter ok with
    | some P =>
      let (next, rest) := offers ok r (at' + 1) n
      (next, (at', P) :: rest)
    | none => offers ok r (at' + 1) (n + 1)

structure Args where
  seed : Nat := 1
  index : Nat := 0
  path : List Nat := []
  start : Nat := 0
  count : Nat := 0
  out : String := "out"
  other : List String := []

def number (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"{s} is no number"

def parse : List String → Args → Except String Args
  | [], a => .ok a
  | "--seed" :: v :: r, a => do parse r { a with seed := ← number v }
  | "--index" :: v :: r, a => do parse r { a with index := ← number v }
  | "--path" :: "-" :: r, a => parse r { a with path := [] }
  | "--path" :: v :: r, a => do parse r { a with path := ← (v.splitOn ",").mapM number }
  | "--from" :: v :: r, a => do parse r { a with start := ← number v }
  | "--count" :: v :: r, a => do parse r { a with count := ← number v }
  | "--out" :: v :: r, a => parse r { a with out := v }
  | x :: r, a => parse r { a with other := a.other ++ [x] }

def write (fuel : Nat) (out : String) (i : Nat) (P : Prog) : IO Unit := do
  let (Q, text) := P.emit
  IO.FS.writeFile s!"{out}/c{i}.stv" text
  IO.FS.writeFile s!"{out}/c{i}.expect" (run fuel Q).text

def start (first : List String → Except String (Nat → Nat → Prog)) (args : List String) :
    Except String (Args × Prog) := do
  let a ← parse args {}
  return (a, (← first a.other) a.seed a.index)

def command (fuel : Nat) (first : List String → Except String (Nat → Nat → Prog))
    (args : List String) : IO UInt32 := do
  match start first args with
  | .error e => IO.eprintln e; return 2
  | .ok (a, P) =>
    let some P := closed P | IO.eprintln "a name of the program is not bound"; return 1
    let some P := follow P a.path | IO.eprintln "the path leads nowhere"; return 1
    IO.FS.createDirAll a.out
    if a.count = 0 then write fuel a.out 0 P
    let all := candidates P
    let (next, some') := offers (ends fuel) (all.drop a.start) a.start a.count
    for (i, Q) in some' do write fuel a.out i Q
    IO.println s!"candidates {all.length} next {next}"
    return 0

end StaveOwn.Shrink
