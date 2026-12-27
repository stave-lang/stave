import StaveCore.Semantics
import StaveOwn.Syntax

namespace StaveOwn

open StaveCore (IntTy BinOp CmpOp UnOp CastK Trap toZ ofZ bits nth? setNth)

structure Own where
  uid : Nat
  ty : TypeId
  deriving DecidableEq, Repr, Inhabited

structure Addr where
  slot : Nat
  path : List Nat
  win : Option (Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Val where
  | sc (v : StaveCore.Val)
  | con (k : Nat) (own : Option Own) (fs : List Val)
  | arr (vs : List Val)
  | ref (a : Addr)

def Val.unit : Val := .sc .unit

inductive Word where
  | int (z : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr, Inhabited

inductive Line where
  | drop (uid : Nat) (ty : TypeId) (k : Nat) (id : Option Int)
  | print (tag : Nat) (ws : List Word)
  deriving DecidableEq, Repr, Inhabited

def idOf : List Val → Option Int
  | .sc (.int t v) :: _ => some (toZ t v)
  | _ => none

mutual

def Val.drops : Val → List Line
  | .sc _ => []
  | .ref _ => []
  | .arr vs => dropsL vs
  | .con _ none fs => dropsL fs
  | .con k (some o) fs => .drop o.uid o.ty k (idOf fs) :: dropsL fs
termination_by structural v => v

def dropsL : List Val → List Line
  | [] => []
  | v :: vs => v.drops ++ dropsL vs
termination_by structural vs => vs

end

def Val.at : Val → List Nat → Option Val
  | v, [] => some v
  | .con _ _ fs, i :: p => match nth? fs i with
    | some w => w.at p
    | none => none
  | .arr vs, i :: p => match nth? vs i with
    | some w => w.at p
    | none => none
  | .sc _, _ :: _ => none
  | .ref _, _ :: _ => none
termination_by structural _ p => p

def Val.put : Val → List Nat → Val → Option (Val × Val)
  | v, [], w => some (v, w)
  | .con k o fs, i :: p, w => match nth? fs i with
    | some u => match u.put p w with
      | some (old, new) => some (old, .con k o (setNth fs i new))
      | none => none
    | none => none
  | .arr vs, i :: p, w => match nth? vs i with
    | some u => match u.put p w with
      | some (old, new) => some (old, .arr (setNth vs i new))
      | none => none
    | none => none
  | .sc _, _ :: _, _ => none
  | .ref _, _ :: _, _ => none
termination_by structural _ p _ => p

abbrev Store := List (Nat × Option Val)

def slotGet : Store → Nat → Option (Option Val)
  | [], _ => none
  | (j, v) :: r, i => if i = j then some v else slotGet r i

def slotSet : Store → Nat → Option Val → Store
  | [], _, _ => []
  | (j, u) :: r, i, v => if i = j then (j, v) :: r else (j, u) :: slotSet r i v

def slotDel : Store → Nat → Store
  | [], _ => []
  | (j, u) :: r, i => if i = j then r else (j, u) :: slotDel r i

structure St where
  store : Store := []
  next : Nat := 0
  made : Nat := 0
  temps : List Nat := []
  out : List Line := []

def St.new (s : St) (v : Option Val) : St :=
  { s with store := (s.next, v) :: s.store, next := s.next + 1 }

def St.drop (s : St) (v : Val) : St :=
  { s with out := v.drops.reverse ++ s.out }

def St.dropAll : St → List Val → St
  | s, [] => s
  | s, v :: vs => (s.drop v).dropAll vs

def St.free (s : St) (i : Nat) : St :=
  match slotGet s.store i with
  | some (some v) => { s.drop v with store := slotDel s.store i }
  | _ => { s with store := slotDel s.store i }

def St.freeAll : St → List Nat → St
  | s, [] => s
  | s, i :: is => (s.free i).freeAll is

def St.get (s : St) (a : Addr) : Option Val :=
  match a.win, slotGet s.store a.slot with
  | none, some (some v) => v.at a.path
  | _, _ => none

def St.put (s : St) (a : Addr) (v : Val) : Option (Option Val × St) :=
  match a.win, slotGet s.store a.slot, a.path with
  | none, some none, [] => some (none, { s with store := slotSet s.store a.slot (some v) })
  | none, some (some w), p => match w.put p v with
    | some (old, new) => some (some old, { s with store := slotSet s.store a.slot (some new) })
    | none => none
  | _, _, _ => none

def St.take (s : St) (i : Nat) : Option (Val × St) :=
  match slotGet s.store i with
  | some (some v) => some (v, { s with store := slotSet s.store i none })
  | _ => none

def St.window (s : St) (a : Addr) : Option (Nat × Nat) :=
  match a.win with
  | some w => some w
  | none => match s.get a with
    | some (.arr vs) => some (0, vs.length)
    | _ => none

inductive Res (α : Type) where
  | ok (a : α) (s : St)
  | trap (k : Trap) (line : Nat) (s : St)
  | stuck (line : Nat)
  | timeout

def Res.bind {α β : Type} : Res α → (α → St → Res β) → Res β
  | .ok a s, f => f a s
  | .trap k l s, _ => .trap k l s
  | .stuck l, _ => .stuck l
  | .timeout, _ => .timeout

def need {α β : Type} (l : Nat) : Option α → (α → Res β) → Res β
  | some a, f => f a
  | none, _ => .stuck l

def core (l : Nat) (s : St) : StaveCore.Res StaveCore.Val → Res Val
  | .ok v => .ok (.sc v) s
  | .trap k => .trap k l s
  | .stuck => .stuck l
  | .timeout => .timeout

def Val.scalar : Val → Option StaveCore.Val
  | .sc v => some v
  | _ => none

def Val.truth : Val → Option Bool
  | .sc (.bool b) => some b
  | _ => none

def Val.idx : Val → Option Nat
  | .sc v => v.asIdx
  | _ => none

def Val.addr : Val → Option Addr
  | .ref a => some a
  | _ => none

def Val.word : Val → Option Word
  | .sc (.int t v) => some (.int (toZ t v))
  | .sc (.bool b) => some (.bool b)
  | _ => none

abbrev Env := List (VarId × Nat)

def envGet : Env → VarId → Option Nat
  | [], _ => none
  | (y, i) :: E, x => if x = y then some i else envGet E x

def declare (E : Env) (s : St) (x : VarId) (v : Option Val) : Env × St :=
  ((x, s.next) :: E, s.new v)

def declareAll : Env → St → List (VarId × Val) → Env × St
  | E, s, [] => (E, s)
  | E, s, (x, v) :: r => declareAll ((x, s.next) :: E) (s.new (some v)) r

def newer (E E' : Env) : List Nat :=
  (E'.take (E'.length - E.length)).map Prod.snd

mutual

def Pat.moves : Pat → Bool
  | .bind m _ => m
  | .con _ _ ps => movesL ps
  | _ => false
termination_by structural q => q

def movesL : List Pat → Bool
  | [] => false
  | q :: qs => q.moves || movesL qs
termination_by structural qs => qs

end

mutual

def Pat.names : Pat → List Nat → List (VarId × List Nat)
  | .bind _ x, p => [(x, p)]
  | .con _ _ ps, p => namesL ps p 0
  | _, _ => []
termination_by structural q => q

def namesL : List Pat → List Nat → Nat → List (VarId × List Nat)
  | [], _, _ => []
  | q :: qs, p, i => q.names (p ++ [i]) ++ namesL qs p (i + 1)
termination_by structural qs => qs

end

mutual

def Pat.fits : Pat → Val → Bool
  | .wild, _ => true
  | .bind _ _, _ => true
  | .int z, .sc (.int t v) => decide (toZ t v = z)
  | .bool b, .sc (.bool c) => b == c
  | .con _ k ps, .con j _ fs => k == j && fitsL ps fs
  | _, _ => false
termination_by structural q => q

def fitsL : List Pat → List Val → Bool
  | [], [] => true
  | q :: qs, v :: vs => q.fits v && fitsL qs vs
  | _, _ => false
termination_by structural qs => qs

end

structure Parts where
  binds : List (VarId × Val)
  rest : List Val

def copies (v : Val) : List (VarId × List Nat) → Option (List (VarId × Val))
  | [] => some []
  | (x, p) :: r => match v.at p, copies v r with
    | some w, some ws => if w.drops.isEmpty then some ((x, w) :: ws) else none
    | _, _ => none

mutual

def Pat.split : Pat → Val → Option Parts
  | .bind _ x, v => some ⟨[(x, v)], []⟩
  | .con h k ps, v =>
    if !movesL ps then (copies v (Pat.names (.con h k ps) [])).map fun bs => ⟨bs, [v]⟩
    else match v with
      | .con _ none fs => splitL ps fs
      | _ => none
  | _, v => some ⟨[], [v]⟩
termination_by structural q => q

def splitL : List Pat → List Val → Option Parts
  | [], [] => some ⟨[], []⟩
  | q :: qs, v :: vs => match q.split v, splitL qs vs with
    | some a, some b => some ⟨a.binds ++ b.binds, a.rest ++ b.rest⟩
    | _, _ => none
  | _, _ => none
termination_by structural qs => qs

end

def Pat.isTest : Pat → Bool
  | .wild => false
  | .bind _ _ => false
  | _ => true

def behind (s : St) (q : Pat) (a : Addr) : Option (Bool × Addr × Val) :=
  match s.get a with
  | some (.ref b) =>
    if q.isTest then (s.get b).map fun v => (true, b, v) else some (false, a, .ref b)
  | some v => some (false, a, v)
  | none => none

def fitsAt (s : St) (a : Addr) (q : Pat) : Bool :=
  match behind s q a with
  | some (_, _, v) => q.fits v
  | none => false

def bindPat (E : Env) (s : St) (q : Pat) (a : Addr) : Option (Env × St) :=
  match behind s q a with
  | none => none
  | some (byRef, b, v) =>
    if !q.fits v then none
    else if byRef then
      some (declareAll E s ((q.names []).map fun n => (n.1, .ref { b with path := b.path ++ n.2 })))
    else if q.moves then
      match b.path, s.take b.slot with
      | [], some (w, s1) => (q.split w).map fun ps => declareAll E (s1.dropAll ps.rest) ps.binds
      | _, _ => none
    else (copies v (q.names [])).map (declareAll E s)

def pick (s : St) (a : Addr) : List (Pat × List Stmt) → Option (Pat × List Stmt)
  | [] => none
  | (q, ss) :: r => if fitsAt s a q then some (q, ss) else pick s a r

def build (P : Prog) (s : St) (h : Head) (k : Nat) (vs : List Val) : Option (Val × St) :=
  match h with
  | .opt _ =>
    if (k = 0 ∧ vs.length = 0) ∨ (k = 1 ∧ vs.length = 1) then some (.con k none vs, s) else none
  | .user d => match nth? P.types d with
    | none => none
    | some td => match nth? td.ctors k with
      | none => none
      | some τs =>
        if τs.length = vs.length then
          if td.hasDrop then some (.con k (some ⟨s.made, d⟩) vs, { s with made := s.made + 1 })
          else some (.con k none vs, s)
        else none

def exchange (s : St) (a b : Addr) : Option St :=
  match s.put a Val.unit with
  | some (some v, s1) => match s1.put b v with
    | some (some w, s2) => match s2.put a w with
      | some (some (.sc .unit), s3) => some s3
      | _ => none
    | _ => none
  | _ => none

inductive Sig where
  | normal
  | brk
  | cont
  | ret (v : Val)

def stmtScope {α : Type} (s : St) (f : St → Res α) : Res α :=
  (f { s with temps := [] }).bind fun a s' =>
    .ok a { s'.freeAll s'.temps with temps := s.temps }

def inScope (E : Env) (r : Res (Sig × Env)) : Res (Sig × Env) :=
  r.bind fun p s => .ok (p.1, E) (s.freeAll (newer E p.2))

def finish (l : Nat) (τ : Ty) (s : St) : Sig → Res Val
  | .ret v => .ok v s
  | .normal => if τ = .unit then .ok Val.unit s else .stuck l
  | .brk => .stuck l
  | .cont => .stuck l

def bindParams (E : Env) (s : St) : List (VarId × Ty) → List Val → Option (Env × St)
  | [], [] => some (E, s)
  | (x, _) :: ps, v :: vs => bindParams ((x, s.next) :: E) (s.new (some v)) ps vs
  | _, _ => none

mutual

def eval (P : Prog) : Nat → Env → Nat → Expr → St → Res Val
  | 0, _, _, _, _ => .timeout
  | _ + 1, _, _, .int t z, s => .ok (.sc (.int t (ofZ t z))) s
  | _ + 1, _, _, .opaque t z, s => .ok (.sc (.int t (ofZ t z))) s
  | _ + 1, _, _, .bool b, s => .ok (.sc (.bool b)) s
  | n + 1, E, l, .copy p, s =>
    (evalPlace P n E l p s).bind fun a s => need l (s.get a) fun v =>
      if v.drops.isEmpty then .ok v s else .stuck l
  | _ + 1, E, l, .move x, s =>
    need l (envGet E x) fun i => need l (s.take i) fun r => .ok r.1 r.2
  | n + 1, E, l, .ref _ p, s =>
    (evalPlace P n E l p s).bind fun a s =>
      if a.win.isSome || (s.get a).isSome then .ok (.ref a) s else .stuck l
  | n + 1, E, l, .sub _ p e1 e2, s =>
    (evalPlace P n E l p s).bind fun a s =>
      (eval P n E l e1 s).bind fun v1 s => (eval P n E l e2 s).bind fun v2 s =>
        need l (s.window a) fun w => need l v1.idx fun lo => need l v2.idx fun hi =>
          if lo ≤ hi ∧ hi ≤ w.2 then .ok (.ref { a with win := some (w.1 + lo, hi - lo) }) s
          else .trap .bounds l s
  | n + 1, E, l, .len p, s =>
    (evalPlace P n E l p s).bind fun a s => need l (s.window a) fun w =>
      .ok (.sc (.int .usize (BitVec.ofNat (bits .usize) w.2))) s
  | n + 1, E, l, .un op e, s =>
    (eval P n E l e s).bind fun v s => need l v.scalar fun a => core l s (StaveCore.evalUn op a)
  | n + 1, E, l, .bin op e1 e2, s =>
    (eval P n E l e1 s).bind fun v1 s => (eval P n E l e2 s).bind fun v2 s =>
      need l v1.scalar fun a => need l v2.scalar fun b => core l s (StaveCore.evalBin op a b)
  | n + 1, E, l, .cmp op e1 e2, s =>
    (eval P n E l e1 s).bind fun v1 s => (eval P n E l e2 s).bind fun v2 s =>
      need l v1.scalar fun a => need l v2.scalar fun b => core l s (StaveCore.evalCmp op a b)
  | n + 1, E, l, .land e1 e2, s =>
    (eval P n E l e1 s).bind fun v s => need l v.truth fun b =>
      if b then eval P n E l e2 s else .ok v s
  | n + 1, E, l, .lor e1 e2, s =>
    (eval P n E l e1 s).bind fun v s => need l v.truth fun b =>
      if b then .ok v s else eval P n E l e2 s
  | n + 1, E, l, .cast k e t, s =>
    (eval P n E l e s).bind fun v s => need l v.scalar fun a => core l s (StaveCore.evalCast k t a)
  | n + 1, E, l, .ifte c e1 e2, s =>
    (stmtScope s fun s => eval P n E l c s).bind fun v s => need l v.truth fun b =>
      if b then stmtScope s fun s => eval P n E l e1 s
      else stmtScope s fun s => eval P n E l e2 s
  | n + 1, E, l, .con h k es, s =>
    (evalArgs P n E l es s).bind fun vs s => need l (build P s h k vs) fun r => .ok r.1 r.2
  | n + 1, E, l, .arr es, s => (evalArgs P n E l es s).bind fun vs s => .ok (.arr vs) s
  | n + 1, E, l, .call f es, s => (evalArgs P n E l es s).bind fun vs s => callFn P n l f vs s
  | n + 1, E, l, .replace r e, s =>
    (eval P n E l r s).bind fun vr s => (eval P n E l e s).bind fun v s =>
      need l vr.addr fun a => need l (s.put a v) fun p => need l p.1 fun old => .ok old p.2
  | n + 1, E, l, .swap r1 r2, s =>
    (eval P n E l r1 s).bind fun v1 s => (eval P n E l r2 s).bind fun v2 s =>
      need l v1.addr fun a => need l v2.addr fun b => need l (exchange s a b) fun s =>
        .ok Val.unit s
  | n + 1, E, l, .drop e, s => (eval P n E l e s).bind fun v s => .ok Val.unit (s.drop v)
termination_by structural n => n

def evalArgs (P : Prog) : Nat → Env → Nat → List Expr → St → Res (List Val)
  | 0, _, _, _, _ => .timeout
  | _ + 1, _, _, [], s => .ok [] s
  | n + 1, E, l, e :: es, s =>
    (eval P n E l e s).bind fun v s => (evalArgs P n E l es s).bind fun vs s => .ok (v :: vs) s
termination_by structural n => n

def evalPlace (P : Prog) : Nat → Env → Nat → Place → St → Res Addr
  | 0, _, _, _, _ => .timeout
  | _ + 1, E, l, .var x, s => need l (envGet E x) fun i => .ok ⟨i, [], none⟩ s
  | n + 1, E, l, .tmp e, s =>
    (eval P n E l e s).bind fun v s =>
      .ok ⟨s.next, [], none⟩ { s.new (some v) with temps := s.next :: s.temps }
  | n + 1, E, l, .field p i, s =>
    (evalPlace P n E l p s).bind fun a s =>
      let b : Addr := { a with path := a.path ++ [i] }
      need l (s.get b) fun _ => .ok b s
  | n + 1, E, l, .index p e, s =>
    (evalPlace P n E l p s).bind fun a s => (eval P n E l e s).bind fun v s =>
      need l (s.window a) fun w => need l v.idx fun i =>
        if i < w.2 then .ok ⟨a.slot, a.path ++ [w.1 + i], none⟩ s else .trap .bounds l s
  | n + 1, E, l, .deref p, s =>
    (evalPlace P n E l p s).bind fun a s => need l (s.get a) fun v => need l v.addr fun b => .ok b s
termination_by structural n => n

def evalWords (P : Prog) : Nat → Env → Nat → List Place → St → Res (List Word)
  | 0, _, _, _, _ => .timeout
  | _ + 1, _, _, [], s => .ok [] s
  | n + 1, E, l, p :: ps, s =>
    (evalPlace P n E l p s).bind fun a s => need l (s.get a) fun v =>
      need l (match v with | .ref b => s.get b | _ => some v) fun v => need l v.word fun w =>
        (evalWords P n E l ps s).bind fun ws s => .ok (w :: ws) s
termination_by structural n => n

def callFn (P : Prog) : Nat → Nat → FnId → List Val → St → Res Val
  | 0, _, _, _, _ => .timeout
  | n + 1, l, f, vs, s =>
    need l (nth? P.fns f) fun fd => need l (bindParams [] s fd.params vs) fun r =>
      (inScope [] (exec P n r.1 l fd.body r.2)).bind fun p s => finish l fd.ret s p.1
termination_by structural n => n

def execS (P : Prog) : Nat → Env → Nat → Stmt → St → Res (Sig × Env)
  | 0, _, _, _, _ => .timeout
  | n + 1, E, _, .at l st, s => execS P n E l st s
  | _ + 1, E, _, .decl x _ _ none, s => .ok (.normal, (declare E s x none).1) (declare E s x none).2
  | n + 1, E, l, .decl x _ _ (some e), s =>
    (eval P n E l e s).bind fun v s =>
      .ok (.normal, (declare E s x (some v)).1) (declare E s x (some v)).2
  | n + 1, E, l, .letP q p, s =>
    (evalPlace P n E l p s).bind fun a s => need l (bindPat E s q a) fun r => .ok (.normal, r.1) r.2
  | n + 1, E, l, .assign p e, s =>
    (evalPlace P n E l p s).bind fun a s => (eval P n E l e s).bind fun v s =>
      need l (s.put a v) fun r => match r.1 with
        | some old => .ok (.normal, E) (r.2.drop old)
        | none => .ok (.normal, E) r.2
  | n + 1, E, l, .opAssign op p e, s =>
    (evalPlace P n E l p s).bind fun a s => need l (s.get a) fun v1 =>
      (eval P n E l e s).bind fun v2 s =>
        need l v1.scalar fun x => need l v2.scalar fun y =>
          (core l s (StaveCore.evalBin op x y)).bind fun v s =>
            need l (s.put a v) fun r => match r.1 with
              | some (.sc _) => .ok (.normal, E) r.2
              | _ => .stuck l
  | n + 1, E, l, .expr e, s =>
    (eval P n E l e s).bind fun v s => match v with
      | .sc .unit => .ok (.normal, E) s
      | _ => .stuck l
  | n + 1, E, l, .print tag ps, s =>
    (evalWords P n E l ps s).bind fun ws s => .ok (.normal, E) { s with out := .print tag ws :: s.out }
  | n + 1, E, l, .ifte c a b, s =>
    (stmtScope s fun s => eval P n E l c s).bind fun v s => need l v.truth fun t =>
      if t then inScope E (exec P n E l a s) else inScope E (exec P n E l b s)
  | n + 1, E, l, .matchS p arms, s =>
    (evalPlace P n E l p s).bind fun a s => need l (pick s a arms) fun arm =>
      need l (bindPat E s arm.1 a) fun r => inScope E (exec P n r.1 l arm.2 r.2)
  | n + 1, E, l, .whileS c body, s =>
    (stmtScope s fun s => eval P n E l c s).bind fun v s => need l v.truth fun t =>
      if t then (inScope E (exec P n E l body s)).bind fun p s => match p.1 with
        | .normal => execS P n E l (.whileS c body) s
        | .cont => execS P n E l (.whileS c body) s
        | .brk => .ok (.normal, E) s
        | .ret v => .ok (.ret v, E) s
      else .ok (.normal, E) s
  | n + 1, E, l, .loopS body, s =>
    (inScope E (exec P n E l body s)).bind fun p s => match p.1 with
      | .normal => execS P n E l (.loopS body) s
      | .cont => execS P n E l (.loopS body) s
      | .brk => .ok (.normal, E) s
      | .ret v => .ok (.ret v, E) s
  | n + 1, E, l, .forRange x t lo hi incl body, s =>
    (eval P n E l lo s).bind fun v1 s => (eval P n E l hi s).bind fun v2 s =>
      match v1, v2 with
      | .sc a, .sc b => need l (a.asInt t) fun a => need l (b.asInt t) fun b =>
        execRange P n E l x t body (toZ t a) (if incl then toZ t b + 1 else toZ t b) s
      | _, _ => .stuck l
  | n + 1, E, l, .forArr q e body, s =>
    (eval P n E l e s).bind fun v s => match v with
      | .arr vs => execItems P n E l q body vs s
      | _ => .stuck l
  | _ + 1, E, _, .brk, s => .ok (.brk, E) s
  | _ + 1, E, _, .cont, s => .ok (.cont, E) s
  | _ + 1, E, _, .ret none, s => .ok (.ret Val.unit, E) s
  | n + 1, E, l, .ret (some e), s => (eval P n E l e s).bind fun v s => .ok (.ret v, E) s
  | n + 1, E, l, .block ss, s => inScope E (exec P n E l ss s)
termination_by structural n => n

def execRange (P : Prog) : Nat → Env → Nat → VarId → IntTy → List Stmt → Int → Int → St →
    Res (Sig × Env)
  | 0, _, _, _, _, _, _, _, _ => .timeout
  | n + 1, E, l, x, t, body, z, stop, s =>
    if z < stop then
      (inScope E (exec P n ((x, s.next) :: E) l body (s.new (some (.sc (.int t (ofZ t z))))))).bind
        fun p s => match p.1 with
          | .normal => execRange P n E l x t body (z + 1) stop s
          | .cont => execRange P n E l x t body (z + 1) stop s
          | .brk => .ok (.normal, E) s
          | .ret v => .ok (.ret v, E) s
    else .ok (.normal, E) s
termination_by structural n => n

def execItems (P : Prog) : Nat → Env → Nat → Pat → List Stmt → List Val → St → Res (Sig × Env)
  | 0, _, _, _, _, _, _ => .timeout
  | _ + 1, E, _, _, _, [], s => .ok (.normal, E) s
  | n + 1, E, l, q, body, v :: vs, s =>
    need l (bindPat E (s.new (some v)) q ⟨s.next, [], none⟩) fun r =>
      (inScope E (exec P n r.1 l body r.2)).bind fun p s' =>
        let s' := s'.free s.next
        match p.1 with
        | .normal => execItems P n E l q body vs s'
        | .cont => execItems P n E l q body vs s'
        | .brk => .ok (.normal, E) (s'.dropAll vs)
        | .ret v => .ok (.ret v, E) (s'.dropAll vs)
termination_by structural n => n

def exec (P : Prog) : Nat → Env → Nat → List Stmt → St → Res (Sig × Env)
  | 0, _, _, _, _ => .timeout
  | _ + 1, E, _, [], s => .ok (.normal, E) s
  | n + 1, E, l, st :: ss, s =>
    (stmtScope s fun s => execS P n E l st s).bind fun p s => match p.1 with
      | .normal => exec P n p.2 l ss s
      | _ => .ok p s
termination_by structural n => n

end

inductive End where
  | exit (code : Nat)
  | panic (k : Trap) (line : Nat)
  | stuck (line : Nat)
  | timeout
  deriving DecidableEq, Repr

structure Outcome where
  made : Nat
  lines : List Line
  fin : End
  deriving DecidableEq, Repr

def observe : Res Val → Outcome
  | .ok (.sc (.int .i32 v)) s => ⟨s.made, s.out.reverse, .exit (v.toNat % 256)⟩
  | .ok (.sc .unit) s => ⟨s.made, s.out.reverse, .exit 0⟩
  | .ok _ _ => ⟨0, [], .stuck 0⟩
  | .trap k l s => ⟨s.made, s.out.reverse, .panic k l⟩
  | .stuck l => ⟨0, [], .stuck l⟩
  | .timeout => ⟨0, [], .timeout⟩

def run (fuel : Nat) (P : Prog) : Outcome :=
  observe (callFn P fuel 0 P.main [] {})

def Line.dropped : Line → Option Nat
  | .drop u _ _ _ => some u
  | .print _ _ => none

def Outcome.dropped (o : Outcome) : List Nat := o.lines.filterMap Line.dropped

def Outcome.once (o : Outcome) : Bool :=
  (List.range o.made).all (fun u => o.dropped.count u == 1) && o.dropped.length == o.made

def Word.text : Word → String
  | .int z => toString z
  | .bool b => toString b

def Line.text : Line → String
  | .drop _ d k none => s!"drop T{d}.{k}"
  | .drop _ d k (some z) => s!"drop T{d}.{k} {z}"
  | .print tag ws => ws.foldl (fun t w => t ++ " " ++ w.text) s!"p{tag}"

def trapText : Trap → String
  | .overflow => "Overflow"
  | .divByZero => "DivByZero"
  | .bounds => "Bounds"
  | .contract => "Contract"

def End.text : End → String
  | .exit c => s!"exit {c}"
  | .panic k l => s!"panic {trapText k} {l}"
  | .stuck l => s!"stuck {l}"
  | .timeout => "timeout"

end StaveOwn
