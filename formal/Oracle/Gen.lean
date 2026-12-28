import StaveCore.Semantics
import Oracle.Check
import Oracle.Rng
import Oracle.Trace

/-!
# Random core programs

Type-directed generation: every expression is built at a requested type from the variables in
scope and the signatures of the fns it may call, so the output is meant to pass `checkProg`
(which the driver still checks). Operands are biased to the edges of their type: `MIN`, `-1`,
`0`, `MAX`, shift amounts `0`, `bits - 1`, `bits` and beyond, out-of-range indices.

What the compiler rejects although the core accepts it is avoided here:
- a literal `<<`/`>>` amount outside `0..bits` (E0205): such an amount is written `(z | 0)`;
- a call cycle without `rec` marks (E1402): the marks are set from the call graph;
- a `requires` false for every argument (E0215): the comparisons of a parameter with literals
  must leave it some value, a clause must read a parameter, and no clause of a recursive fn
  reads its depth;
- a call whose arguments are known to break a `requires` (E0218): a literal or variable argument
  of a fn with clauses is written `(a +% 0)`, `(a ^ 0)` or `(a | 0)`.

The program is helpers, a body fn with one `u64` input, and a `main` that calls the body with
`0`. The compiled program gets a run-time `0` there, and the body routes literals through the
input (`opqInt`, `opqBool`), so a release build cannot fold the program away.

Loops are counted: a fresh counter, never assigned elsewhere, is incremented first thing in the
body and bounds the iterations. Recursion goes through a depth parameter that decreases.
-/

namespace Oracle

open StaveCore

instance : Inhabited Expr := ⟨.blit true⟩
instance : Inhabited CmpOp := ⟨.eq⟩
instance : Inhabited BinOp := ⟨.band⟩
instance : Inhabited CastK := ⟨.wrap⟩
instance : Inhabited ArOp := ⟨.add⟩
instance : Inhabited Mode := ⟨.chk⟩
instance : Inhabited Fn where
  default := { name := 0, isRec := false, params := [], ret := .unit, req := [], body := [] }

structure VInfo where
  x : VarId
  τ : Ty
  m : Bool
  /-- Loop counters and the result hash: never the target of a generated assignment. -/
  fixed : Bool
  deriving Inhabited

structure FnSig where
  f : FnId
  ps : List Ty
  ret : Ty
  req : Bool
  deriving Inhabited

structure GS where
  rng : Rng
  fresh : Nat := 0
  env : List VInfo := []
  sigs : List FnSig := []
  ret : Ty := .unit
  loops : Nat := 0
  inMain : Bool := false
  hash : Option VarId := none
  /-- The body fn's input: `0` when the program runs, a value the compiler cannot know. -/
  input : Option VarId := none
  /-- Leave out the compiler divergences listed at `GenCfg.avoidKnown`. -/
  avoidKnown : Bool := true

abbrev G := StateM GS

def rnd (n : Nat) : G Nat := do
  let s ← get
  let (v, r) := s.rng.next
  set { s with rng := r }
  return if n = 0 then 0 else v.toNat % n

def chance (pct : Nat) : G Bool := do
  return (← rnd 100) < pct

def pick {α : Type} [Inhabited α] (xs : List α) : G α := do
  return xs.getD (← rnd xs.length) default

def freshVar : G VarId := do
  let s ← get
  set { s with fresh := s.fresh + 1 }
  return s.fresh

def push (x : VarId) (τ : Ty) (m : Bool) (fixed : Bool := false) : G Unit :=
  modify fun s => { s with env := { x, τ, m, fixed } :: s.env }

/-- A block's bindings end with it. -/
def inBlock {α : Type} (k : G α) : G α := do
  let saved := (← get).env
  let a ← k
  modify fun s => { s with env := saved }
  return a

def visibleGo : List VInfo → List VarId → List VInfo
  | [], _ => []
  | v :: vs, seen =>
    if seen.contains v.x then visibleGo vs seen else v :: visibleGo vs (v.x :: seen)

/-- The bindings a name resolves to: the newest one per name. -/
def visible (env : List VInfo) : List VInfo := visibleGo env []

def varsOf (τ : Ty) : G (List VInfo) := do
  return (visible (← get).env).filter fun v => v.τ == τ

def allInts : List IntTy := [.i8, .i16, .i32, .i64, .isize, .u8, .u16, .u32, .u64, .usize]
def cmpOps : List CmpOp := [.eq, .ne, .lt, .le, .gt, .ge]
def castKs : List CastK := [.exact, .wrap, .sat]

def pow2 (k : Nat) : Int := ((2 ^ k : Nat) : Int)

def edgeVals (t : IntTy) : List Int :=
  let b : Int := bits t
  let h := bits t / 2
  [minZ t, minZ t + 1, -1, 0, 1, 2, maxZ t - 1, maxZ t, b - 1, b, b + 1, 2 * b, pow2 h,
    pow2 h - 1, -pow2 h].filter fun z => inRange t z

def genLitZ (t : IntTy) : G Int := do
  let k ← rnd 100
  if k < 60 then pick (edgeVals t)
  else if k < 85 then
    let z : Int := ((← rnd 25 : Nat) : Int) - 8
    return if inRange t z then z else 0
  else
    let v ← rnd (2 ^ bits t)
    return toZ t (BitVec.ofNat (bits t) v)

/-- `((x as% t) +% z)`, which is `z` since the input `x` is `0` at run time, through a value
the compiler cannot know: without it a release build folds the whole program. -/
def opqInt (x : VarId) (t : IntTy) (z : Int) : Expr :=
  .bin (.arith .add .wrap) (.cast .wrap (.var x) t) (.lit t z)

/-- `(b != (x != 0))`, which is `b` since the input `x` is `0`. -/
def opqBool (x : VarId) (b : Bool) : Expr :=
  .cmp .ne (.blit b) (.cmp .ne (.var x) (.lit .u64 0))

/-- The literal `z`, or with chance `pct`, inside the body fn, its value through the input. -/
def litOr (pct : Nat) (t : IntTy) (z : Int) : G Expr := do
  match (← get).input with
  | some x => if (← chance pct) then return opqInt x t z else return .lit t z
  | none => return .lit t z

/-- Every literal of a closed value through the input. -/
def opqAll (x : VarId) : Expr → Expr
  | .lit t z => opqInt x t z
  | .blit b => opqBool x b
  | .arrRep e n => .arrRep (opqAll x e) n
  | e => e

def genIntTy : G IntTy := pick allInts

def genLen : G Nat := do
  let k ← rnd 100
  if k < 6 then return 0
  else if k < 94 then return 1 + (← rnd 4)
  else return 5 + (← rnd 3)

def genDataTy : Nat → G Ty
  | 0 => do
    if (← chance 88) then return .int (← genIntTy) else return .bool
  | d + 1 => do
    let k ← rnd 100
    if k < 72 then return .int (← genIntTy)
    else if k < 82 then return .bool
    else return .arr (← genDataTy d) (← genLen)

def genArrTy : Nat → G Ty
  | 0 => do return .arr (.int (← genIntTy)) (← genLen)
  | d + 1 => do
    if (← chance 45) then return .arr (← genArrTy d) (← genLen)
    else return .arr (← genDataTy 0) (← genLen)

/-- The lengths along `T` down to `τ`, outermost first, when `T` is `τ` nested in arrays. -/
def peelTo (τ : Ty) : Ty → Option (List Nat)
  | .arr σ n => if Ty.arr σ n = τ then some [] else (peelTo τ σ).map (n :: ·)
  | T => if T = τ then some [] else none

/-- The type reached by indexing `T` `k` times. -/
def atDepth : Ty → Nat → Ty
  | T, 0 => T
  | .arr σ _, k + 1 => atDepth σ k
  | T, _ + 1 => T

def arrDepth : Ty → Nat
  | .arr σ _ => arrDepth σ + 1
  | _ => 0

def lengths : Ty → List Nat
  | .arr σ n => n :: lengths σ
  | _ => []

def indexable (τ : Ty) : List Nat := (lengths τ).takeWhile (· != 0)

def genLeaf : Ty → G Expr
  | .int t => do
    let vs ← varsOf (.int t)
    if !vs.isEmpty && (← chance 45) then return .var (← pick vs).x
    litOr 30 t (← genLitZ t)
  | .bool => do
    let vs ← varsOf .bool
    if !vs.isEmpty && (← chance 50) then return .var (← pick vs).x
    let b := (← rnd 2) == 0
    match (← get).input with
    | some x => if (← chance 15) then return opqBool x b else return .blit b
    | none => return .blit b
  | .arr σ n => do
    let vs ← varsOf (.arr σ n)
    if !vs.isEmpty && (← chance 60) then return .var (← pick vs).x
    if n > 0 && n ≤ 4 && (← chance 50) then
      let es ← (List.range n).mapM fun _ => genLeaf σ
      return .arrLit es
    return .arrRep (← genLeaf σ) n
  | .unit => return .blit true

def fixIdx (n : Nat) (e : Expr) : Expr :=
  let inside := match e with
    | .lit _ z => decide (z < (n : Int))
    | .bin .rem _ (.lit _ m) => decide (0 < m) && decide (m ≤ (n : Int))
    | _ => false
  if inside then e else .bin .bor e (.lit .usize 0)

/-- An index into an array of length `n`: mostly in range, sometimes just past the end or
far beyond, sometimes computed. -/
def genIdx (rec : Ty → G Expr) (n : Nat) : G Expr := do
  let k ← rnd 100
  if n > 0 && k < 64 then litOr 35 .usize ((← rnd n : Nat) : Int)
  else if k < 78 then
    let z : Nat ← pick [n, n + 1, n + 7, 2 ^ 64 - 1, 2 ^ 63]
    return fixIdx n (← litOr 35 .usize (z : Int))
  else if n > 0 && k < 90 then return .bin .rem (← rec (.int .usize)) (.lit .usize n)
  else return fixIdx n (← rec (.int .usize))

def wrapArg (p : Ty) (a : Expr) : G Expr := do
  let wrap (t : IntTy) : G Expr := do
    match ← rnd 3 with
    | 0 => return .bin (.arith .add .wrap) a (.lit t 0)
    | 1 => return .bin .bxor a (.lit t 0)
    | _ => return .bin .bor a (.lit t 0)
  match p, a with
  | .int t, .lit _ _ => wrap t
  | .int t, .var _ => wrap t
  | _, _ => return a

def genCall (rec : Ty → G Expr) (τ : Ty) : G (Option Expr) := do
  let cands := (← get).sigs.filter fun s => s.ret == τ
  if cands.isEmpty then return none
  let sg ← pick cands
  let args ← sg.ps.mapM fun p => do
    let a ← rec p
    if sg.req then wrapArg p a else pure a
  return some (.call sg.f args)

/-- An index chain reading a `τ`: from a variable that holds `τ` nested in arrays, or from a
computed array. -/
def genIndexExpr (rec : Ty → G Expr) (τ : Ty) : G Expr := do
  let cands := (visible (← get).env).filterMap fun v =>
    match peelTo τ v.τ with
    | some (l :: ls) => if (l :: ls).contains 0 then none else some (v.x, l :: ls)
    | _ => none
  if !cands.isEmpty && (← chance 70) then
    let (x, ls) ← pick cands
    let idx ← ls.mapM (genIdx rec)
    return idx.foldl Expr.index (.var x)
  let n := max 1 (← genLen)
  let base ← rec (.arr τ n)
  return .index base (← genIdx rec n)

/-- `.len()` of an array operand. -/
def genLenOf (rec : Ty → G Expr) : G Expr := do
  let arrs := (visible (← get).env).filter fun v => arrDepth v.τ > 0
  if !arrs.isEmpty && (← chance 50) then return .len (.var (← pick arrs).x)
  let τ ← genArrTy 1
  return .len (← rec τ)

def inShiftRange (t : IntTy) (z : Int) : Bool := decide (0 ≤ z) && decide (z < (bits t : Int))

/-- A `<<`/`>>` amount that is a literal must lie in `0..bits` (else E0205); out-of-range
amounts come from variables and from `(z | 0)`. -/
def fixAmt (t : IntTy) : Expr → Expr
  | .lit s z => if inShiftRange t z then .lit s z else .bin .bor (.lit s z) (.lit s 0)
  | .un .neg e => .bin .bor (.un .neg e) (.lit t 0)
  | e => e

def genAmt (rec : Ty → G Expr) (op : BinOp) (t : IntTy) : G Expr := do
  let b := bits t
  let bz : Int := b
  let raw : List Int := [bz, bz + 1, 2 * bz, maxZ t, -1, minZ t, bz - 1]
  let k ← rnd 100
  let e : Expr ←
    if k < 35 then do
      let r : Int := ((← rnd b : Nat) : Int)
      pure (.lit t (← pick [0, 1, bz - 1, ((b / 2 : Nat) : Int), r]))
    else if k < 62 then do
      let vs ← varsOf (.int t)
      if vs.isEmpty then pure (.lit t (← pick ((raw.filter (inRange t)) ++ [0])))
      else pure (.var (← pick vs).x)
    else if k < 82 then pure (.lit t (← pick ((raw.filter (inRange t)) ++ [0])))
    else rec (.int t)
  match op with
  | .shlw => return e
  | _ => return fixAmt t e

def genBinOp : G BinOp := do
  let k ← rnd 100
  if k < 40 then return .arith (← pick [.add, .sub, .mul]) (← pick [.chk, .chk, .wrap, .sat])
  else if k < 54 then return (← pick [.div, .rem])
  else if k < 66 then return (← pick [.band, .bor, .bxor])
  else return (← pick [.shl, .shr, .shlw])

def genCast (rec : Ty → G Expr) (t : IntTy) : G Expr := do
  let k ← pick castKs
  if (← chance 12) then
    return .cast (if k == .sat then .exact else k) (← rec .bool) t
  let s ← genIntTy
  if k == .exact && !castOk .exact s t then
    let ok := allInts.filter fun s' => castOk .exact s' t
    let s' ← pick ok
    return .cast .exact (← rec (.int s')) t
  return .cast k (← rec (.int s)) t

def genInt (rec : Ty → G Expr) (t : IntTy) : G Expr := do
  let k ← rnd 100
  if k < 18 then genLeaf (.int t)
  else if k < 50 then
    let op ← genBinOp
    match op with
    | .shl | .shr | .shlw => return .bin op (← rec (.int t)) (← genAmt rec op t)
    | .div | .rem =>
      if (← chance 50) then return .bin op (← genLeaf (.int t)) (← genLeaf (.int t))
      else return .bin op (← rec (.int t)) (← rec (.int t))
    | _ => return .bin op (← rec (.int t)) (← rec (.int t))
  else if k < 58 then
    if signed t && (← chance 60) then return .un .neg (← rec (.int t))
    else return .un .bnot (← rec (.int t))
  else if k < 72 then genCast rec t
  else if k < 79 then return .ifte (← rec .bool) (← rec (.int t)) (← rec (.int t))
  else if k < 88 then
    match ← genCall rec (.int t) with
    | some e => return e
    | none => genLeaf (.int t)
  else if k < 94 then genIndexExpr rec (.int t)
  else if t == .usize then genLenOf rec
  else if k < 97 then genIndexExpr rec (.int t)
  else genLeaf (.int t)

def genBool (rec : Ty → G Expr) : G Expr := do
  let k ← rnd 100
  if k < 12 then genLeaf .bool
  else if k < 45 then
    let t ← genIntTy
    return .cmp (← pick cmpOps) (← rec (.int t)) (← rec (.int t))
  else if k < 52 then return .cmp (← pick [.eq, .ne]) (← rec .bool) (← rec .bool)
  else if k < 60 then return .land (← rec .bool) (← rec .bool)
  else if k < 68 then return .lor (← rec .bool) (← rec .bool)
  else if k < 74 then return .un .lnot (← rec .bool)
  else if k < 82 then return .ifte (← rec .bool) (← rec .bool) (← rec .bool)
  else if k < 90 then
    match ← genCall rec .bool with
    | some e => return e
    | none => genLeaf .bool
  else genIndexExpr rec .bool

def genArr (rec : Ty → G Expr) (σ : Ty) (n : Nat) : G Expr := do
  let τ := Ty.arr σ n
  let vs ← varsOf τ
  let k ← rnd 100
  if k < 28 && !vs.isEmpty then return .var (← pick vs).x
  else if k < 52 && n > 0 then
    let es ← (List.range n).mapM fun _ => rec σ
    return .arrLit es
  else if k < 72 then return .arrRep (← rec σ) n
  else if k < 82 then
    match ← genCall rec τ with
    | some e => return e
    | none => return .arrRep (← rec σ) n
  else if k < 90 then return .ifte (← rec .bool) (← rec τ) (← rec τ)
  else genIndexExpr rec τ

def genE : Nat → Ty → G Expr
  | 0, τ => genLeaf τ
  | d + 1, τ =>
    match τ with
    | .int t => genInt (genE d) t
    | .bool => genBool (genE d)
    | .arr σ n => genArr (genE d) σ n
    | .unit => return .blit true

/-! ## Statements -/

def mix (h : VarId) (e : Expr) : Stmt :=
  .assign h [] (.bin .bxor (.bin (.arith .mul .wrap) (.var h) (.lit .u64 1099511628211))
    (.cast .wrap e .u64))

/-- Index paths to every scalar of a `τ`. -/
def leafPaths : Ty → List (List Nat)
  | .arr σ n => (List.range n).flatMap fun i => (leafPaths σ).map (i :: ·)
  | _ => [[]]

def maxFold : Nat := 64

/-- Folds the scalars of `x : τ` into the result hash: all of them, or an evenly spaced
`maxFold` of them with a random offset when there are more. -/
def foldVar (x : VarId) (τ : Ty) : G (List Stmt) := do
  match (← get).hash with
  | none => return []
  | some h =>
    let ps := leafPaths τ
    let ps ← if ps.length ≤ maxFold then pure ps else do
      let stride := (ps.length + maxFold - 1) / maxFold
      let off ← rnd stride
      pure ((ps.zipIdx.filter fun (_, i) => i % stride == off).map (·.1))
    return ps.map fun p =>
      mix h ((p.map fun (i : Nat) => Expr.lit .usize (Int.ofNat i)).foldl Expr.index (.var x))

def genLet (ed : Nat) : G (List Stmt) := do
  let τ ← genDataTy 2
  let e ← genE ed τ
  let m ← chance 50
  let shadow := (visible (← get).env).filter fun v => !v.fixed
  let x ← if !shadow.isEmpty && (← chance 6) then pure (← pick shadow).x else freshVar
  push x τ m
  return [.letS x m τ e]

def genAssign (ed : Nat) : G (List Stmt) := do
  let targets := (visible (← get).env).filter fun v => v.m && !v.fixed
  if targets.isEmpty then return ← genLet ed
  let v ← pick targets
  let dmax := (indexable v.τ).length
  let depth ← if dmax = 0 then pure 0 else
    if (← chance 70) then pure dmax else rnd (dmax + 1)
  let idx ← ((indexable v.τ).take depth).mapM (genIdx (genE 1))
  let e ← genE ed (atDepth v.τ depth)
  return [.assign v.x idx e]

def genSimple (ed : Nat) : G (List Stmt) := do
  let k ← rnd 100
  if k < 40 then genLet ed
  else if k < 72 then genAssign ed
  else if k < 84 then
    let τ ← genDataTy 2
    return [.discard (← genE ed τ)]
  else
    match ← genCall (genE ed) .unit with
    | some e => return [.expr e]
    | none => genLet ed

def counterTy : G IntTy := pick [.u8, .i32, .usize, .u64, .i16, .u32, .i8]

def inLoop {α : Type} (k : G α) : G α := do
  modify fun s => { s with loops := s.loops + 1 }
  let a ← k
  modify fun s => { s with loops := s.loops - 1 }
  return a

/-- Adds a conditional `break` or `continue` to a loop body, at its start or its end, on a
counter value or a generated condition. Bindings made in the body may shadow what the condition
reads; the checker drops such a program. -/
def loopExit (c : VarId) (ct : IntTy) (n : Nat) (ed : Nat) (body : List Stmt) :
    G (List Stmt) := do
  if !(← chance 55) then return body
  let j ← if (← chance 50) then pure Stmt.brk else pure Stmt.cont
  let cond ← if (← chance 50) then
      pure (Expr.cmp .eq (.var c) (.lit ct ((← rnd (n + 1) : Nat) : Int)))
    else genE ed .bool
  let st := Stmt.ifte cond [j] []
  if (← chance 50) then return st :: body else return body ++ [st]

def genWhile (sub : G (List Stmt)) (ed : Nat) : G (List Stmt) := do
  let ct ← counterTy
  let c ← freshVar
  let n : Nat ← pick [0, 1, 2, 3, 4, 5, 6]
  push c (.int ct) true (fixed := true)
  let cond0 := Expr.cmp .lt (.var c) (.lit ct n)
  let cond ← if (← chance 25) then pure (Expr.land cond0 (← genE ed .bool)) else pure cond0
  let body ← inLoop (inBlock sub)
  let body ← loopExit c ct n ed body
  let inc := Stmt.assign c [] (.bin (.arith .add .chk) (.var c) (.lit ct 1))
  return [.letS c true (.int ct) (.lit ct 0), .whileS cond (inc :: body)]

def genLoop (sub : G (List Stmt)) : G (List Stmt) := do
  let ct ← counterTy
  let c ← freshVar
  let n : Nat ← pick [0, 1, 2, 3, 4, 5, 6]
  push c (.int ct) true (fixed := true)
  let body ← inLoop (inBlock sub)
  let body ← loopExit c ct n 2 body
  let inc := Stmt.assign c [] (.bin (.arith .add .chk) (.var c) (.lit ct 1))
  let exit := Stmt.ifte (.cmp .gt (.var c) (.lit ct n)) [.brk] []
  return [.letS c true (.int ct) (.lit ct 0), .loopS (inc :: exit :: body)]

def genCompound (sub : G (List Stmt)) (ed : Nat) : G (List Stmt) := do
  let s ← get
  let k ← rnd 100
  if k < 30 then
    let c ← genE ed .bool
    let a ← inBlock sub
    let b ← if (← chance 55) then inBlock sub else pure []
    return [.ifte c a b]
  else if k < 50 then genWhile sub ed
  else if k < 66 then genLoop sub
  else if k < 74 then return [.block (← inBlock sub)]
  else if k < 88 && s.loops > 0 then
    let j ← if (← chance 50) then pure Stmt.brk else pure Stmt.cont
    if (← chance 80) then return [.ifte (← genE ed .bool) [j] []] else return [j]
  else if !s.inMain then
    let r ← match s.ret with
      | .unit => pure (Stmt.ret none)
      | ρ => do pure (Stmt.ret (some (← genE ed ρ)))
    return [.ifte (← genE ed .bool) [r] []]
  else
    let c ← genE ed .bool
    return [.ifte c (← inBlock sub) (← inBlock sub)]

def genStmts : Nat → G (List Stmt)
  | 0 => do
    let n ← rnd 3
    let mut out : List Stmt := []
    for _ in [0:n] do
      out := out ++ (← genSimple 1)
    return out
  | d + 1 => do
    let n := 1 + (← rnd 4)
    let mut out : List Stmt := []
    for _ in [0:n] do
      if (← chance 35) then out := out ++ (← genCompound (genStmts d) 2)
      else out := out ++ (← genSimple (1 + (← rnd 3)))
    return out

/-! ## Fns -/

def satisfiable (op : CmpOp) (t : IntTy) (z : Int) : Bool :=
  match op with
  | .lt => decide (minZ t < z)
  | .gt => decide (z < maxZ t)
  | _ => true

mutual
def mentionsVar : Expr → Bool
  | .var _ => true
  | .lit _ _ | .blit _ => false
  | .un _ e | .cast _ e _ | .arrRep e _ | .len e => mentionsVar e
  | .bin _ a b | .cmp _ a b | .land a b | .lor a b | .index a b => mentionsVar a || mentionsVar b
  | .ifte c a b => mentionsVar c || mentionsVar a || mentionsVar b
  | .call _ es | .arrLit es => mentionsVarL es
def mentionsVarL : List Expr → Bool
  | [] => false
  | e :: es => mentionsVar e || mentionsVarL es
end

def conjuncts : Expr → List Expr
  | .land a b => conjuncts a ++ conjuncts b
  | e => [e]

def flipOp : CmpOp → CmpOp
  | .lt => .gt | .gt => .lt | .le => .ge | .ge => .le | o => o

def negOp : CmpOp → CmpOp
  | .lt => .ge | .ge => .lt | .le => .gt | .gt => .le | .eq => .ne | .ne => .eq

/-- A conjunct `x op z` with `x` a variable and `z` a literal, in that orientation. -/
def bound : Expr → Option (VarId × CmpOp × Int)
  | .cmp op (.var x) (.lit _ z) => some (x, op, z)
  | .cmp op (.lit _ z) (.var x) => some (x, flipOp op, z)
  | .un .lnot (.cmp op (.var x) (.lit _ z)) => some (x, negOp op, z)
  | .un .lnot (.cmp op (.lit _ z) (.var x)) => some (x, negOp (flipOp op), z)
  | _ => none

def stripNot : Expr → Nat × Expr
  | .un .lnot e => let (k, b) := stripNot e; (k + 1, b)
  | e => (0, e)

def isAtom : Expr → Bool
  | .var _ | .lit _ _ | .blit _ => true
  | _ => false

/-- A clause conjunct `!(a == b)`, negated any number of times, over variables and literals:
it crashes the compiler's lowering ("bounds witness"). -/
def notEqConj (e : Expr) : Bool :=
  match stripNot e with
  | (_ + 1, .cmp .eq a b) => isAtom a && isAtom b
  | _ => false

/-- Whether some value of `t` meets every bound on it. -/
def boundsMet (t : IntTy) (bs : List (CmpOp × Int)) : Bool :=
  let step (st : Int × Int × List Int) (b : CmpOp × Int) : Int × Int × List Int :=
    let (lo, hi, ex) := st
    match b.1 with
    | .lt => (lo, min hi (b.2 - 1), ex)
    | .le => (lo, min hi b.2, ex)
    | .gt => (max lo (b.2 + 1), hi, ex)
    | .ge => (max lo b.2, hi, ex)
    | .eq => (max lo b.2, min hi b.2, ex)
    | .ne => (lo, hi, b.2 :: ex)
  let (lo, hi, ex) := bs.foldl step (minZ t, maxZ t, [])
  let inside := (dedupInt ex).filter fun z => lo ≤ z && z ≤ hi
  decide (lo ≤ hi) && decide ((inside.length : Int) < hi - lo + 1)
where
  dedupInt (xs : List Int) : List Int :=
    xs.foldl (fun acc z => if acc.contains z then acc else z :: acc) []

/-- No parameter is constrained to an empty range by the top-level comparisons with literals,
which the compiler would report as a clause that is always false (E0215). -/
def reqsSatisfiable (ps : List (VarId × Ty)) (cs : List Expr) : Bool :=
  let bs := (cs.flatMap conjuncts).filterMap bound
  ps.all fun p => match p.2 with
    | .int t => boundsMet t ((bs.filter fun b => b.1 == p.1).map fun b => b.2)
    | _ => true

/-- `requires` clauses over the parameters `ps`, which are the only bindings in scope; `avoid`
lists parameters no clause may read. -/
def genReqs (ps : List (VarId × Ty)) (avoid : List VarId) : G (List Expr) := do
  let saved := (← get).env
  modify fun s => { s with env := s.env.filter fun v => !avoid.contains v.x }
  let ps := ps.filter fun p => !avoid.contains p.1
  let ints := ps.filterMap fun p => match p.2 with
    | .int t => some (p.1, t)
    | _ => none
  let n := 1 + (← rnd 2)
  let mut used : List VarId := []
  let mut out : List Expr := []
  for _ in [0:n] do
    let avail := ints.filter fun p => !used.contains p.1
    let k ← rnd 100
    if !ints.isEmpty && k < 25 then
      -- A clause that traps for some arguments: checked arithmetic on a parameter, or a
      -- division by one. A nonzero literal keeps the clause true for some argument.
      let (x, t) ← pick ints
      let z ← pick ((edgeVals t).filter (· != 0))
      let w ← genLitZ t
      let lhs ← if (← chance 25) then pure (Expr.bin .div (.lit t z) (.var x))
        else pure (Expr.bin (.arith (← pick [.add, .sub, .mul]) .chk) (.var x) (.lit t z))
      out := out ++ [.cmp .ne lhs (.lit t w)]
    else if !avail.isEmpty && k < 70 then
      let (x, t) ← pick avail
      let others := avail.filter fun p => p.1 != x && p.2 == t
      if !others.isEmpty && (← chance 25) then
        let (y, _) ← pick others
        used := x :: y :: used
        out := out ++ [.cmp (← pick cmpOps) (.var x) (.var y)]
      else
        let op ← pick cmpOps
        let z ← genLitZ t
        if satisfiable op t z then
          used := x :: used
          out := out ++ [.cmp op (.var x) (.lit t z)]
    else
      let c ← genE 2 .bool
      if mentionsVar c then out := out ++ [c]
  modify fun s => { s with env := saved }
  let kept := if (← get).avoidKnown then
      out.filter fun c => !(conjuncts c).any notEqConj
    else out
  return if reqsSatisfiable ps kept then kept else []

inductive Kind where
  | plain
  /-- Calls itself with its first parameter, a `u8` depth, decreased. -/
  | selfRec
  /-- The pair `(f, f + 1)` call each other, each with the depth decreased. -/
  | pairRec (partner : FnId)
  deriving BEq, Inhabited

def genSig (f : FnId) (rec : Bool) : G FnSig := do
  let np ← rnd 4
  let mut ps : List Ty := if rec then [.int .u8] else []
  for _ in [0:np] do
    ps := ps ++ [← genDataTy 2]
  let k ← rnd 100
  let ret ← if k < 18 then pure Ty.unit else genDataTy 2
  return { f, ps, ret, req := false }

def startFn (sigs : List FnSig) (sg : FnSig) : G (List (VarId × Ty)) := do
  let ps := sg.ps.zipIdx.map fun (τ, i) => (i, τ)
  modify fun s => { s with fresh := ps.length, env := [], sigs, ret := sg.ret, loops := 0,
                           inMain := false, hash := none }
  for p in ps do
    push p.1 p.2 false
  return ps

def finishBody (body : List Stmt) (ρ : Ty) : G (List Stmt) := do
  match ρ with
  | .unit => if (← chance 50) then return body ++ [.ret none] else return body
  | _ => return body ++ [.ret (some (← genE 3 ρ))]

/-- The body of a recursive fn: stop at depth `0`, else recurse with the depth minus one. -/
def recBody (callee : FnSig) (ρ : Ty) (wrap : Bool) : G (List Stmt) := do
  let atZero := Expr.cmp .eq (.var 0) (.lit .u8 0)
  let stop ← match ρ with
    | .unit => pure (Stmt.ifte atZero [.ret none] [])
    | _ => do pure (Stmt.ifte atZero [.ret (some (← genE 2 ρ))] [])
  let args ← (callee.ps.drop 1).mapM fun p => do
    let a ← genE 2 p
    if wrap then wrapArg p a else pure a
  let call := Expr.call callee.f (.bin (.arith .sub .chk) (.var 0) (.lit .u8 1) :: args)
  let mid ← match callee.ret with
    | .unit => pure [Stmt.expr call]
    | τ => do
      let x ← freshVar
      push x τ false
      pure [Stmt.letS x false τ call]
  let rest ← genStmts 1
  finishBody (stop :: mid ++ rest) ρ

def genFn (sigs : List FnSig) (sg : FnSig) (kind : Kind) (partner : Option FnSig) : G Fn := do
  let ps ← startFn sigs sg
  let pct := match kind with
    | .plain => 55
    | .selfRec => 20
    | .pairRec _ => 0
  -- The depth parameter of a recursive fn is left out: a clause on it is easily false at the
  -- recursive call, which the compiler rejects (E0218).
  let avoid := match kind with
    | .plain => []
    | _ => [0]
  let req ← if ps.any (fun p => match p.2 with | .int _ => !avoid.contains p.1 | _ => false) &&
      (← chance pct) then genReqs ps avoid else pure []
  let body ← match kind, partner with
    | .plain, _ => do finishBody (← genStmts 2) sg.ret
    | .selfRec, _ => recBody sg sg.ret !req.isEmpty
    | .pairRec _, some q => recBody q sg.ret false
    | .pairRec _, none => do finishBody (← genStmts 2) sg.ret
  return { name := sg.f, isRec := false, params := ps, ret := sg.ret, req, body }

/-! ## Call graph -/

mutual
def callsE : Expr → List FnId
  | .lit _ _ | .blit _ | .var _ => []
  | .un _ e | .cast _ e _ | .arrRep e _ | .len e => callsE e
  | .bin _ a b | .cmp _ a b | .land a b | .lor a b | .index a b => callsE a ++ callsE b
  | .ifte c a b => callsE c ++ callsE a ++ callsE b
  | .call f es => f :: callsEs es
  | .arrLit es => callsEs es
def callsEs : List Expr → List FnId
  | [] => []
  | e :: es => callsE e ++ callsEs es
end

mutual
def callsS : Stmt → List FnId
  | .letS _ _ _ e | .expr e | .discard e | .ret (some e) => callsE e
  | .assign _ idx e => callsEs idx ++ callsE e
  | .ifte c a b => callsE c ++ callsSs a ++ callsSs b
  | .whileS c b => callsE c ++ callsSs b
  | .loopS b | .block b => callsSs b
  | .brk | .cont | .ret none => []
def callsSs : List Stmt → List FnId
  | [] => []
  | s :: ss => callsS s ++ callsSs ss
end

mutual
def assignedS : Stmt → List VarId
  | .assign x _ _ => [x]
  | .ifte _ a b => assignedSs a ++ assignedSs b
  | .whileS _ b | .loopS b | .block b => assignedSs b
  | _ => []
def assignedSs : List Stmt → List VarId
  | [] => []
  | s :: ss => assignedS s ++ assignedSs ss
end

def callees (fd : Fn) : List FnId := callsEs fd.req ++ callsSs fd.body

/-- Fns reachable from `f` in at most `k` calls, `f` itself only through a call. -/
def reach (P : Prog) : Nat → List FnId → List FnId
  | 0, acc => acc
  | k + 1, acc =>
    let next := acc.flatMap fun g => match P.find? g with
      | some fd => callees fd
      | none => []
    let acc' := acc ++ next.filter fun g => !acc.contains g
    if acc'.length = acc.length then acc else reach P k acc'

def onCycle (P : Prog) (fd : Fn) : Bool :=
  let start := callees fd
  (reach P (P.fns.length + 1) start).contains fd.name

/-- `rec` exactly on the fns of a call cycle, as the compiler demands. -/
def markRec (P : Prog) : Prog :=
  { P with fns := P.fns.map fun fd => { fd with isRec := onCycle P fd } }

/-! ## Literal shift amounts -/

def litAmtOk : BinOp → Expr → Bool
  | .shl, .lit t z | .shr, .lit t z => inShiftRange t z
  | .shl, .un .neg (.lit _ _) | .shr, .un .neg (.lit _ _) => false
  | _, _ => true

mutual
def shiftOkE : Expr → Bool
  | .lit _ _ | .blit _ | .var _ => true
  | .un _ e | .cast _ e _ | .arrRep e _ | .len e => shiftOkE e
  | .bin op a b => litAmtOk op b && shiftOkE a && shiftOkE b
  | .cmp _ a b | .land a b | .lor a b | .index a b => shiftOkE a && shiftOkE b
  | .ifte c a b => shiftOkE c && shiftOkE a && shiftOkE b
  | .call _ es | .arrLit es => shiftOkEs es
def shiftOkEs : List Expr → Bool
  | [] => true
  | e :: es => shiftOkE e && shiftOkEs es
end

mutual
def shiftOkS : Stmt → Bool
  | .letS _ _ _ e | .expr e | .discard e | .ret (some e) => shiftOkE e
  | .assign _ idx e => shiftOkEs idx && shiftOkE e
  | .ifte c a b => shiftOkE c && shiftOkSs a && shiftOkSs b
  | .whileS c b => shiftOkE c && shiftOkSs b
  | .loopS b | .block b => shiftOkSs b
  | .brk | .cont | .ret none => true
def shiftOkSs : List Stmt → Bool
  | [] => true
  | s :: ss => shiftOkS s && shiftOkSs ss
end

/-- No `<<`/`>>` by a literal outside `0..bits`, which the compiler rejects (E0205). -/
def shiftLitsOk (P : Prog) : Bool :=
  P.fns.all fun fd => shiftOkEs fd.req && shiftOkSs fd.body

def okInt : Res Val → Option Val
  | .ok (.int t v) => some (.int t v)
  | _ => none

def constE : Expr → Option Val
  | .lit t z => some (.int t (ofZ t z))
  | .un op e => (constE e).bind fun v => okInt (evalUn op v)
  | .bin op a b => (constE a).bind fun x => (constE b).bind fun y => okInt (evalBin op x y)
  | .cast k e t => (constE e).bind fun v => okInt (evalCast k t v)
  | _ => none

def isTrap : Option (Res Val) → Bool
  | some (.trap _) => true
  | _ => false

def isZero : Option Val → Bool
  | some (.int _ v) => v.toNat == 0
  | _ => false

def veil (e : Expr) : Expr :=
  match constE e with
  | some (.int t _) => .ifte (.blit true) e (.lit t 0)
  | _ => e

def hideBin (op : BinOp) (a b : Expr) : Expr :=
  let (x, y) := (constE a, constE b)
  if (op == .div || op == .rem) && isZero y then .bin op a (veil b)
  else if isTrap (x.bind fun v => y.map (evalBin op v)) then .bin op (veil a) b
  else .bin op a b

mutual
def hideE : Expr → Expr
  | .lit t z => .lit t z
  | .blit b => .blit b
  | .var x => .var x
  | .un op e =>
    let e := hideE e
    .un op (if isTrap ((constE e).map (evalUn op)) then veil e else e)
  | .bin op a b => hideBin op (hideE a) (hideE b)
  | .cmp op a b => .cmp op (hideE a) (hideE b)
  | .land a b => .land (hideE a) (hideE b)
  | .lor a b => .lor (hideE a) (hideE b)
  | .cast k e t => .cast k (hideE e) t
  | .ifte c a b => .ifte (hideE c) (hideE a) (hideE b)
  | .call f es => .call f (hideEs es)
  | .arrLit es => .arrLit (hideEs es)
  | .arrRep e n => .arrRep (hideE e) n
  | .index a i => .index (hideE a) (hideE i)
  | .len a => .len (hideE a)
def hideEs : List Expr → List Expr
  | [] => []
  | e :: es => hideE e :: hideEs es
end

mutual
def hideS : Stmt → Stmt
  | .letS x m τ e => .letS x m τ (hideE e)
  | .assign x idx e => .assign x (hideEs idx) (hideE e)
  | .expr e => .expr (hideE e)
  | .discard e => .discard (hideE e)
  | .ifte c a b => .ifte (hideE c) (hideSs a) (hideSs b)
  | .whileS c b => .whileS (hideE c) (hideSs b)
  | .loopS b => .loopS (hideSs b)
  | .brk => .brk
  | .cont => .cont
  | .ret (some e) => .ret (some (hideE e))
  | .ret none => .ret none
  | .block b => .block (hideSs b)
def hideSs : List Stmt → List Stmt
  | [] => []
  | s :: ss => hideS s :: hideSs ss
end

def hideProg (P : Prog) : Prog :=
  { P with fns := P.fns.map fun fd => { fd with req := hideEs fd.req, body := hideSs fd.body } }

/-! ## Programs -/

def hashSeed : Int := 14695981039346656037

def finale (h : VarId) : List Stmt :=
  [ .assign h [] (.bin .bxor (.var h) (.bin .shr (.var h) (.lit .u64 32))),
    .assign h [] (.bin .bxor (.var h) (.bin .shr (.var h) (.lit .u64 16))),
    .assign h [] (.bin .bxor (.var h) (.bin .shr (.var h) (.lit .u64 8))),
    .ret (some (.cast .wrap (.var h) .i32)) ]

/-- The helpers, the body fn `b` with its `u64` input, and `main`, last, which calls `b` with
`0`. The compiled program passes a run-time `0` instead (`Oracle.progText`), so the body's
values are not known to the compiler. -/
def mkProg (helpers : List Fn) (bodyFirst unitMain : Bool) (b : FnId) (input : VarId)
    (body : List Stmt) : Prog :=
  let ρ : Ty := if unitMain then .unit else .int .i32
  let bf : Fn := { name := b, isRec := false, params := [(input, .int .u64)], ret := ρ,
                   req := [], body }
  let call := Expr.call b [.lit .u64 0]
  let m : Fn := { name := 0, isRec := false, params := [], ret := ρ, req := [],
                  body := if unitMain then [.expr call] else [.ret (some call)] }
  { fns := (if bodyFirst then bf :: helpers else helpers ++ [bf]) ++ [m], main := 0 }

/-! ## Targeted probes -/

/-- An operand of type `t` with value `z`: a literal (where one is allowed), a variable bound
to it, `(z - 1) +% 1`, or an element of `[z; 2]`, so the value reaches the operation along
different paths through the compiler. -/
def operand (t : IntTy) (z : Int) (litOk : Bool) : G (List Stmt × Expr) := do
  let k ← rnd 100
  if k < 25 && litOk then return ([], .lit t z)
  else if k < 50 then
    let x ← freshVar
    let e ← litOr 30 t z
    push x (.int t) false
    return ([.letS x false (.int t) e], .var x)
  else if k < 65 then
    return ([], .bin (.arith .add .wrap) (.lit t (toZ t (ofZ t (z - 1)))) (.lit t 1))
  else if k < 80 then
    return ([], .index (.arrRep (.lit t z) 2) (.lit .usize 1))
  else
    match (← get).input with
    | some x => return ([], opqInt x t z)
    | none => return ([], .index (.arrRep (.lit t z) 2) (.lit .usize 1))

def signedTys : List IntTy := [.i8, .i16, .i32, .i64, .isize]

def bindFold (τ : Ty) (pre : List Stmt) (e : Expr) : G (List Stmt) := do
  let x ← freshVar
  push x τ false
  return pre ++ [.letS x false τ e] ++ (← foldVar x τ)

def edgeOf (t : IntTy) : G Int := do
  if (← chance 80) then pick (edgeVals t) else genLitZ t

/-- `/` and `%` at `MIN / -1`, by zero and near them. -/
def probeDiv : G (List Stmt) := do
  let t ← if (← chance 75) then pick signedTys else genIntTy
  let op ← pick [BinOp.div, .rem]
  let (a, b) ← if signed t && (← chance 45) then pure (minZ t, -1)
    else
      pure (← pick [minZ t, minZ t + 1, -1, 0, 1, maxZ t], ← pick [-1, 0, 1, 2, minZ t, maxZ t])
  let b := if inRange t b then b else 0
  let (s1, ea) ← operand t a true
  let (s2, eb) ← operand t b true
  bindFold (.int t) (s1 ++ s2) (.bin op ea eb)

def probeNeg : G (List Stmt) := do
  let t ← pick signedTys
  let a ← if (← chance 50) then pure (minZ t) else pick [minZ t + 1, maxZ t, 0, -1]
  let (s1, ea) ← operand t a true
  bindFold (.int t) s1 (.un .neg ea)

/-- Shifts by `0`, `bits - 1`, `bits`, beyond, and by negative amounts. -/
def probeShift : G (List Stmt) := do
  let t ← genIntTy
  let op ← pick [BinOp.shl, .shr, .shlw]
  let bz : Int := bits t
  let amts := ([0, bz - 1, bz, bz + 1, 2 * bz, maxZ t, -1, minZ t, bz / 2].filter (inRange t))
  -- The amounts that trap `<<`/`>>` just past the range are drawn more often.
  let edge := [bz, bz, bz + 1, -1].filter (inRange t)
  let b ← if (← chance 40) then pick edge else pick amts
  let (s1, ea) ← operand t (← edgeOf t) true
  let (s2, eb) ← operand t b (op == .shlw || inShiftRange t b)
  bindFold (.int t) (s1 ++ s2) (.bin op ea eb)

def probeArith : G (List Stmt) := do
  let t ← genIntTy
  let op := BinOp.arith (← pick [.add, .sub, .mul]) (← pick [.chk, .wrap, .sat])
  let (s1, ea) ← operand t (← edgeOf t) true
  let (s2, eb) ← operand t (← edgeOf t) true
  bindFold (.int t) (s1 ++ s2) (.bin op ea eb)

def probeCast : G (List Stmt) := do
  let t ← genIntTy
  let k ← pick castKs
  if (← chance 10) then
    let x ← freshVar
    let bv ← chance 50
    push x .bool false
    bindFold (.int t) [.letS x false .bool (.blit bv)]
      (.cast (if k == .sat then .wrap else k) (.var x) t)
  else
    let s ← if k == .exact then pick (allInts.filter fun s => castOk .exact s t) else genIntTy
    let (s1, ea) ← operand s (← edgeOf s) true
    bindFold (.int t) s1 (.cast k ea t)

/-- An index whose own evaluation traps, to observe place evaluation order. -/
def trappingIdx : G Expr := do
  match ← rnd 3 with
  | 0 => return .cast .wrap (.bin (.arith .add .chk) (.lit .u8 255) (.lit .u8 1)) .usize
  | 1 => return .bin .div (.lit .usize 1) (.lit .usize 0)
  | _ => return .cast .wrap (.un .neg (.lit .i8 (-128))) .usize

def placeIdx (n : Nat) : G Expr := do
  let k ← rnd 100
  if k < 55 && n > 0 then litOr 40 .usize ((← rnd n : Nat) : Int)
  else if k < 80 then
    let z : Nat ← pick [n, n + 1, 2 ^ 64 - 1]
    return fixIdx n (← litOr 40 .usize (z : Int))
  else if k < 90 then trappingIdx
  else
    let (_, e) ← operand .usize ((← pick [0, n, n + 1] : Nat) : Int) true
    return fixIdx n e

def trappingVal (τ : Ty) : G Expr := do
  match τ with
  | .int t =>
    if (← chance 50) then return .bin .div (.lit t 1) (.lit t 0)
    else return .bin (.arith .add .chk) (.lit t (maxZ t)) (.lit t 1)
  | _ => genE 1 τ

/-- Reads and writes through nested places with out-of-range and trapping indices and
right-hand sides. -/
def probePlace : G (List Stmt) := do
  let depth := if (← chance 60) then 3 else 2
  let mut τ : Ty := .int (← genIntTy)
  for _ in [0:depth] do
    τ := .arr τ (1 + (← rnd 3))
  let x ← freshVar
  let init ← genE 1 τ
  push x τ true
  let lens := lengths τ
  let k ← if (← chance 50) then pure lens.length else rnd (lens.length + 1)
  let idx ← (lens.take (max k 1)).mapM placeIdx
  let target := atDepth τ idx.length
  if (← chance 50) then
    let rhs ← if (← chance 35) then trappingVal target else genE 1 target
    return [.letS x true τ init, .assign x idx rhs] ++ (← foldVar x τ)
  else
    let y ← freshVar
    push y target false
    return [.letS x true τ init, .letS y false target (idx.foldl Expr.index (.var x))] ++
      (← foldVar y target)

/-- A closed argument value: a literal, or an array of them. -/
def closedVal : Ty → G Expr
  | .int t => do return .lit t (← edgeOf t)
  | .bool => do return .blit (← chance 50)
  | .arr σ n => do return .arrRep (← closedVal σ) n
  | .unit => return .blit true

/-- A call of a fn with `requires`, with arguments chosen by running its clauses in the model
so that they fail or hold as wanted. -/
def probeReq (fuel : Nat) (fns : List Fn) : G (List Stmt) := do
  let cands := fns.filter fun fd => !fd.req.isEmpty
  if cands.isEmpty then return []
  let fd ← pick cands
  let P : Prog := { fns, main := fd.name }
  -- 0: a clause is false; 1: all hold; 2: a clause traps.
  let k ← rnd 100
  let want : Nat := if k < 35 then 0 else if k < 70 then 1 else 2
  let mut chosen : List Expr := []
  for _ in [0:16] do
    let args ← fd.params.mapM fun p => closedVal p.2
    chosen := args
    let got : Option Nat := match evalArgs P fuel [] args with
      | .ok vs => match bindParams fd.params vs with
        | some E => match checkReqs P fuel E fd.req with
          | .ok () => some 1
          | .trap .contract => some 0
          | .trap _ => some 2
          | _ => none
        | none => none
      | _ => none
    if got == some want then break
  let useOpq ← chance 70
  let args ← match (← get).input, useOpq with
    | some x, true => pure (chosen.map (opqAll x))
    | _, _ => (fd.params.zip chosen).mapM fun (p, a) => wrapArg p.2 a
  let call := Expr.call fd.name args
  match fd.ret with
  | .unit => return [.expr call]
  | τ => bindFold τ [] call

/-- Whether `fd` returns normally on one of a few closed argument tuples. -/
def viable (fuel : Nat) (fns : List Fn) (fd : Fn) : G Bool := do
  let P : Prog := { fns := fns ++ [fd], main := fd.name }
  let mut ok := false
  for _ in [0:4] do
    let args ← fd.params.mapM fun p => closedVal p.2
    let r := match evalArgs P fuel [] args with
      | .ok vs => match callFn P fuel fd.name vs with
        | .ok _ => true
        | _ => false
      | _ => false
    ok := ok || r
  return ok

def genTargeted (fuel : Nat) (fns : List Fn) : G (List Stmt) := do
  if fns.any (fun fd => !fd.req.isEmpty) && (← chance 30) then return ← probeReq fuel fns
  let k ← rnd 100
  if k < 16 then probeDiv
  else if k < 25 then probeNeg
  else if k < 45 then probeShift
  else if k < 63 then probeArith
  else if k < 81 then probeCast
  else probePlace

/-- One step of `main`: bindings at edge values, an expression folded into the hash, writes
through nested places, or generated statements whose variables are folded afterwards. -/
def genProbe : G (List Stmt) := do
  let k ← rnd 100
  if k < 20 then
    let t ← genIntTy
    let x ← freshVar
    let m ← chance 40
    push x (.int t) m
    return [.letS x m (.int t) (.lit t (← pick (edgeVals t)))]
  else if k < 58 then
    let τ ← genDataTy 2
    let e ← genE (1 + (← rnd 4)) τ
    let x ← freshVar
    let m ← chance 30
    push x τ m
    return [.letS x m τ e] ++ (← foldVar x τ)
  else if k < 72 then
    let τ ← genArrTy (← rnd 3)
    let init ← genE 2 τ
    let x ← freshVar
    push x τ true
    let mut ws : List Stmt := []
    for _ in [0:1 + (← rnd 3)] do
      let dmax := (indexable τ).length
      let depth ← if (← chance 75) then pure dmax else rnd (dmax + 1)
      let idx ← ((indexable τ).take depth).mapM (genIdx (genE 2))
      ws := ws ++ [.assign x idx (← genE 2 (atDepth τ depth))]
    return [.letS x true τ init] ++ ws ++ (← foldVar x τ)
  else
    -- Every variable the statements bind at their top level or assign is folded afterwards.
    let n0 := (← get).env.length
    let ss ← genStmts 2
    let env := (← get).env
    let fresh := (env.take (env.length - n0)).map (·.x)
    let written := assignedSs ss
    let vs := (visible env).filter fun v =>
      !v.fixed && (fresh.contains v.x || written.contains v.x)
    let mut folds : List Stmt := []
    for v in vs.reverse do
      folds := folds ++ (← foldVar v.x v.τ)
    return ss ++ folds

structure GenCfg where
  fuel : Nat := 20000
  /-- Percent chance that a probe which traps is kept, ending `main` there, scaled per trap
  kind so that the rarer kinds are not drowned out. -/
  keepTrap : Nat := 15
  /-- Percent of probes aimed at one edge case (`genTargeted`). -/
  targeted : Nat := 22
  keepTargetTrap : Nat := 45
  /-- Leave out what the compiler gets wrong: a `requires` conjunct `!(a == b)` over variables
  and literals crashes its lowering. -/
  avoidKnown : Bool := true

def keepPct (cfg : GenCfg) : Trap → Nat
  | .overflow => cfg.keepTrap
  | .bounds => cfg.keepTrap
  | .divByZero => min 100 (2 * cfg.keepTrap)
  | .contract => min 100 (4 * cfg.keepTrap)

def resultOk (cfg : GenCfg) (roll : Nat) : Obs → Bool
  | .exit _ => true
  | .panic k => roll < keepPct cfg k
  | _ => false

def genProg (cfg : GenCfg) : G Prog := do
  modify fun s => { s with avoidKnown := cfg.avoidKnown }
  let nh ← rnd 100
  let nh := if nh < 10 then 0 else if nh < 30 then 1 else if nh < 60 then 2 else if nh < 85 then 3
    else 4
  -- Kinds and signatures first: a recursive pair needs both signatures for both bodies.
  let mut kinds : List Kind := []
  let mut i := 1
  while i ≤ nh do
    let k ← rnd 100
    if k < 12 && i + 1 ≤ nh then
      kinds := kinds ++ [.pairRec (i + 1), .pairRec i]
      i := i + 2
    else if k < 27 then
      kinds := kinds ++ [.selfRec]
      i := i + 1
    else
      kinds := kinds ++ [.plain]
      i := i + 1
  let mut sigs : List FnSig := []
  for (kd, j) in kinds.zipIdx do
    let rec_ := match kd with | .plain => false | _ => true
    sigs := sigs ++ [← genSig (j + 1) rec_]
  let mut fns : List Fn := []
  let mut done : List FnSig := []
  for (kd, j) in kinds.zipIdx do
    let sg := sigs.getD j default
    let partner := match kd with
      | .pairRec p => sigs.find? fun s => s.f == p
      | _ => none
    let mut fd ← genFn done sg kd partner
    -- A fn that traps on every argument tried is generated again, so that calls of it reach
    -- past its first statements. A recursive pair is kept as it is: its partner does not exist
    -- yet.
    if !(match kd with | .pairRec _ => true | _ => false) then
      for _ in [0:3] do
        if (← viable cfg.fuel fns fd) then break
        fd ← genFn done sg kd partner
    let sg := { sg with req := !fd.req.isEmpty }
    done := done ++ [sg]
    fns := fns ++ [fd]
  let unitMain ← chance 5
  let bodyFirst ← chance 20
  let b := nh + 1
  let input : VarId := 0
  modify fun s => { s with fresh := 1, env := [], sigs := done, ret := if unitMain then .unit
                           else .int .i32, loops := 0, inMain := true, hash := none,
                           input := some input }
  push input (.int .u64) false (fixed := true)
  let mut acc : List Stmt := []
  let mut fin : List Stmt := []
  if !unitMain then
    let h ← freshVar
    push h (.int .u64) true (fixed := true)
    modify fun s => { s with hash := some h }
    acc := [.letS h true (.int .u64) (.lit .u64 hashSeed)]
    fin := finale h
  let want := 3 + (← rnd 8)
  let mut kept := 0
  let mut tries := 0
  while kept < want && tries < 4 * want do
    tries := tries + 1
    let saved ← get
    let targeted ← chance cfg.targeted
    let pr ← if targeted then genTargeted cfg.fuel fns else genProbe
    let P := markRec (mkProg fns bodyFirst unitMain b input (acc ++ pr ++ fin))
    let roll ← rnd 100
    let r := run cfg.fuel P
    let cfg' := if targeted then { cfg with keepTrap := cfg.keepTargetTrap } else cfg
    if checkProg P && shiftLitsOk P && resultOk cfg' roll r then
      acc := acc ++ pr
      kept := kept + 1
      match r with
      | .panic _ => break
      | _ => pure ()
    else
      let s ← get
      set { saved with rng := s.rng }
  return markRec (mkProg fns bodyFirst unitMain b input (acc ++ fin))

/-- Whether `P` may be written: well typed, no literal shift amount the compiler rejects, and a
result the compiled program can show. -/
def acceptable (_cfg : GenCfg) (P : Prog) (r : Obs) : Bool :=
  checkProg P && shiftLitsOk P &&
    match r with
    | .exit _ | .panic _ => true
    | _ => false

/-- Program `idx` of run `seed` with its result at `fuel`, if one of 50 attempts is
`acceptable`, and how many attempts it took. -/
def genAt (cfg : GenCfg) (seed idx : Nat) : Option (Prog × Obs) × Nat := Id.run do
  let mut a := 0
  while a < 50 do
    let P := hideProg (Id.run ((genProg cfg).run' { rng := Rng.stream seed idx a }))
    let r := run cfg.fuel P
    if acceptable cfg P r then return (some (P, r), a + 1)
    a := a + 1
  return (none, a)

end Oracle
