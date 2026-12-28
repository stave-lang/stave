import Oracle.Rng
import StaveOwn.Tune

namespace StaveOwn.Gen

open StaveCore (IntTy BinOp CmpOp UnOp CastK ArOp Mode nth?)
open Oracle (Rng)

inductive Life where
  | init | blank | gone | maybe
  deriving DecidableEq, Repr, Inhabited

def Life.join (a b : Life) : Life :=
  if a = b then a
  else if (a = .blank ∧ b = .gone) ∨ (a = .gone ∧ b = .blank) then .gone
  else .maybe

structure Var where
  id : VarId
  ty : Ty
  isMut : Bool
  life : Life
  depth : Nat
  fixed : Bool := false
  below : Nat := 0
  inside? : Option VarId := none
  loans : List (VarId × Bool) := []
  dead : Bool := false
  deriving Inhabited

structure Sig where
  params : List Ty
  ret : Ty
  cost : Nat := 0
  used : Bool := false
  deriving Inhabited

structure Cfg where
  condTemps : Bool := false
  lostProofs : Bool := false
  risky : Nat := 20

structure GS where
  rng : Rng
  cfg : Cfg := {}
  types : List TypeDecl := []
  glues : List Bool := []
  sizes : List Nat := []
  pool : List Ty := []
  sigs : Array Sig := #[]
  self : Nat := 0
  vars : Array Var := #[]
  fresh : Nat := 0
  tag : Nat := 0
  ident : Nat := 1
  loop : Nat := 0
  pin : Nat := 0
  brkPin : Nat := 0
  okBrk : Bool := false
  okCont : Bool := false
  brks : List (Array Var) := []
  conts : List (Array Var) := []
  mult : Nat := 1
  cost : Nat := 0
  limit : Nat := 200
  locks : List (VarId × Bool) := []
  noTemps : Bool := false
  temps : Nat := 0
  risky : Bool := false
  freed : Option VarId := none
  dirty : List VarId := []
  mainCalls : List Nat := []
  spot : String := "a statement"
  notes : Array String := #[]

abbrev G := StateM GS

def rand (n : Nat) : G Nat := do
  let s ← get
  let (a, r) := s.rng.next
  set { s with rng := r }
  return a.toNat % (max n 1)

def chance (pct : Nat) : G Bool := do return (← rand 100) < pct

def pick {α : Type} [Inhabited α] (xs : List α) : G α := do
  return xs.getD (← rand xs.length) default

def total {α : Type} (xs : List (Nat × α)) : Nat := xs.foldl (fun a x => a + x.1) 0

def choose {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (w, a) :: r, k => if k < w then some a else choose r (k - w)

def freq {α : Type} (dflt : G α) (xs : List (Nat × G α)) : G α := do
  match choose xs (← rand (total xs)) with
  | some g => g
  | none => dflt

def note (s : String) : G Unit := modify fun g => { g with notes := g.notes.push s }

def within {α : Type} (name : String) (act : G α) : G α := do
  let old := (← get).spot
  modify fun s => { s with spot := name }
  let a ← act
  modify fun s => { s with spot := old }
  return a

def spend (k : Nat) : G Unit := modify fun s => { s with cost := s.cost + k * s.mult }

def copyTy (T : List TypeDecl) : Ty → Bool
  | .int _ => true
  | .bool => true
  | .unit => true
  | .adt d => match nth? T d with
    | some td => td.isCopy
    | none => false
  | .opt t => copyTy T t
  | .arr t _ => copyTy T t
  | .ref m _ => !m
  | .slice m _ => !m

def glueTy (B : List Bool) : Ty → Bool
  | .adt d => B.getD d false
  | .opt t => glueTy B t
  | .arr t _ => glueTy B t
  | _ => false

def sizeTy (S : List Nat) : Ty → Nat
  | .adt d => S.getD d 1
  | .opt t => sizeTy S t
  | .arr t n => n * sizeTy S t
  | _ => 1

def hasGlue (t : Ty) : G Bool := do return glueTy (← get).glues t

def noteTmp (t : Ty) : G Unit := do
  if ← hasGlue t then
    modify fun s => { s with temps := s.temps + 1 }
    note s!"dropped temporary in {(← get).spot}"

def addType (td : TypeDecl) : G Unit := modify fun s =>
  let fs := td.ctors.flatten
  { s with
    types := s.types ++ [td]
    glues := s.glues ++ [td.hasDrop || fs.any (glueTy s.glues)]
    sizes := s.sizes ++ [max 1 ((td.ctors.map fun τs => (τs.map (sizeTy s.sizes)).sum).foldl max 0)] }

def scalarTy : G Ty := do
  freq (pure (.int .u32)) [(5, pure (.int .u32)), (2, pure (.int .i64)), (2, pure .bool)]

def adts (s : GS) (ok : TypeDecl → Bool → Bool) : List TypeId :=
  (s.types.zip s.glues).zipIdx.filterMap fun ((td, g), d) => if ok td g then some d else none

def ownedAdt : G Ty := do
  let s ← get
  let ds := adts s fun _ g => g
  if ← chance 25 then return .adt 0
  return .adt (← pick ds)

def ownedTy : G Ty := do
  let pool := (← get).pool
  if !pool.isEmpty && (← chance 55) then return ← pick pool
  let t ← ownedAdt
  let k := sizeTy (← get).sizes t
  freq (pure t) [
    (12, pure t),
    (3, pure (.opt t)),
    (1, pure (.opt (.opt t))),
    (if k ≤ 4 then 3 else 0, do return .arr t (2 + (← rand 2))),
    (if k ≤ 4 then 1 else 0, do return .arr (.opt t) (2 + (← rand 2))),
    (if k ≤ 2 then 1 else 0, do return .arr (.arr t 2) (2 + (← rand 2))),
    (if k ≤ 3 then 1 else 0, do return .opt (.arr t (1 + (← rand 2))))]

def fieldTy (room : Nat) : G Ty := do
  let s ← get
  let cs := adts s fun td _ => td.isCopy
  let t ← freq scalarTy [
    (8, ownedTy),
    (4, scalarTy),
    (if cs.isEmpty then 0 else 1, do return .adt (← pick cs)),
    (1, do return .arr (.int .u32) (2 + (← rand 2)))]
  if sizeTy s.sizes t ≤ room then return t else return .adt 0

def fieldTys : Nat → Nat → G (List Ty)
  | 0, _ => pure []
  | n + 1, room => do
    if room = 0 then return []
    let t ← fieldTy room
    let k := sizeTy (← get).sizes t
    return t :: (← fieldTys n (room - k))

def structTy (drop : Bool) : G Unit := do
  let lead ← chance (if drop then 75 else 40)
  let fs ← fieldTys (1 + (← rand 3)) 6
  let ld : List Ty ← if lead then (do return [← freq (pure (.int .u32)) [(3, pure (.int .u32)),
    (1, pure (.int .i64))]]) else pure []
  addType ⟨false, false, drop, [ld ++ fs]⟩

def ctorTys : Nat → G (List (List Ty))
  | 0 => pure []
  | n + 1 => do
    let fs ← fieldTys (← freq (pure 1) [(2, pure 0), (4, pure 1), (4, pure 2)]) 5
    return fs :: (← ctorTys n)

def enumTy (drop : Bool) : G Unit := do
  let cs ← ctorTys (1 + (← rand 2))
  let own ← ownedAdt
  let first ← freq (pure [own]) [
    (3, pure [own]), (4, do return [own, ← ownedAdt]), (3, do return [.int .u32, own])]
  let all ← if ← chance 50 then pure (first :: cs) else pure (cs ++ [first])
  addType ⟨true, false, drop, all⟩

def genTypes : G Unit := do
  addType ⟨false, false, true, [[.int .u32] ++ (if ← chance 25 then [.bool] else [])]⟩
  addType ⟨false, false, false, [[.adt 0, .adt 0]]⟩
  if ← chance 60 then
    if ← chance 60 then addType ⟨false, true, false, [[.int .u32, ← scalarTy]]⟩
    else addType ⟨true, true, false, [[.int .u32], [], [← scalarTy, .bool]]⟩
  enumTy (← chance 25)
  if ← chance 20 then addType ⟨false, false, false, [[.int .u32, .int .i64]]⟩
  structTy (← chance 50)
  if ← chance 25 then
    note "type without a field, with impl Drop"
    addType ⟨false, false, true, [[]]⟩
  if ← chance 60 then enumTy (← chance 45)
  if ← chance 60 then structTy (← chance 35)

def lit : Nat → Ty → G Expr
  | 0, _ => pure (.bool false)
  | _ + 1, .int t => do
    let z ← freq (rand 5) [(6, rand 5), (3, rand 12), (1, rand 60)]
    if t != .i64 then return .int t z
    let far : Int := 4294967296 * (1 + (← rand 3))
    return .int t (← freq (pure (z : Int)) [
      (6, pure (z : Int)), (4, pure (-1 - (z : Int))), (1, pure (far + z)), (1, pure (-far - z))])
  | _ + 1, .bool => do return .bool (← chance 50)
  | n + 1, .adt d => do
    let s ← get
    match nth? s.types d with
    | none => return .bool false
    | some td =>
      let k ← rand td.ctors.length
      let es ← (td.ctors.getD k []).mapM (lit n)
      let es ← match td.hasDrop, td.ctors.getD k [], es with
        | true, .int t :: _, _ :: r => do
          let i := (← get).ident
          modify fun s => { s with ident := s.ident + 1 }
          pure (.int t i :: r)
        | _, _, es => pure es
      return .con (.user d) k es
  | n + 1, .opt t => do
    if ← chance 25 then return .con (.opt t) 0 []
    return .con (.opt t) 1 [← lit n t]
  | n + 1, .arr t k => do return .arr (← (List.replicate k t).mapM (lit n))
  | _ + 1, .unit => pure (.bool false)
  | _ + 1, .ref _ _ => pure (.bool false)
  | _ + 1, .slice _ _ => pure (.bool false)

def deep : Nat := 60

def litArg : Ty → G Expr
  | .ref m t => do
    noteTmp t
    return .ref m (.tmp (← lit deep t))
  | .slice m t => do
    noteTmp t
    return .sub m (.tmp (← lit deep (.arr t 2))) (.int .usize 0) (.int .usize 2)
  | t => lit deep t

def lockFree (s : GS) (x : VarId) (w : Bool) : Bool :=
  s.locks.all fun (y, m) => y != x || !(w || m)

def Var.hits (r : Var) (x : VarId) (w : Bool) : Bool :=
  !r.dead && r.loans.any fun (y, m) => y == x && (w || m)

def canUse (s : GS) (v : Var) (w : Bool) : Bool :=
  lockFree s v.id w && s.vars.all fun r => !r.hits v.id w || r.depth ≥ s.pin

def use (x : VarId) (w : Bool) : G Unit := modify fun s =>
  { s with vars := s.vars.map fun r => if r.hits x w then { r with dead := true } else r }

def setLife (x : VarId) (l : Life) : G Unit := modify fun s =>
  { s with vars := s.vars.map fun r => if r.id = x then { r with life := l } else r }

def isRefTy : Ty → Bool
  | .ref _ _ => true
  | .slice _ _ => true
  | _ => false

def refGlue (B : List Bool) : Ty → Bool
  | .ref _ t => glueTy B t
  | .slice _ t => glueTy B t
  | _ => false

def isMutRef : Ty → Bool
  | .ref m _ => m
  | .slice m _ => m
  | _ => false

def readable (s : GS) (v : Var) : Bool :=
  v.life = .init && !v.dead && canUse s v false

def writable (s : GS) (v : Var) : Bool :=
  v.life = .init && !v.dead && !v.fixed && (isMutRef v.ty || (v.isMut && !isRefTy v.ty)) &&
    canUse s v true

def movable (s : GS) (v : Var) : Bool :=
  v.life = .init && !v.fixed && !isRefTy v.ty && !copyTy s.types v.ty && canUse s v true &&
    (v.depth ≥ s.pin || s.freed == some v.id)

def withLocks {α : Type} (ls : List (VarId × Bool)) (act : G α) : G α := do
  let old := (← get).locks
  modify fun s => { s with locks := ls ++ s.locks }
  let a ← act
  modify fun s => { s with locks := old }
  return a

def rootLocks (v : Var) (m : Bool) : List (VarId × Bool) := (v.id, m) :: v.loans

def addLocks (ls : List (VarId × Bool)) : G Unit := modify fun s => { s with locks := ls ++ s.locks }

inductive Step where
  | fld (i : Nat)
  | idx (n : Option Nat)
  | star
  deriving Inhabited

def paths (T : List TypeDecl) (ok : Ty → Bool) : Nat → Ty → List (List Step × Ty)
  | 0, _ => []
  | n + 1, t =>
    let here := if ok t then [([], t)] else []
    let more : List (List Step × Ty) := match t with
      | .adt d => match nth? T d with
        | some ⟨false, _, _, [fs]⟩ =>
          fs.zipIdx.flatMap fun (u, i) => (paths T ok n u).map fun (p, v) => (.fld i :: p, v)
        | _ => []
      | .arr u k => (paths T ok n u).map fun (p, v) => (.idx (some k) :: p, v)
      | .ref _ u => (paths T ok n u).map fun (p, v) => (.star :: p, v)
      | .slice _ u => (paths T ok n u).map fun (p, v) => (.star :: .idx none :: p, v)
      | _ => []
    here ++ more

structure Spot where
  root : Var
  steps : List Step
  ty : Ty
  deriving Inhabited

def spots (s : GS) (src : Var → Bool) (ok : Ty → Bool) : List (List Spot) :=
  s.vars.toList.filterMap fun v =>
    if src v then
      match paths s.types ok 6 v.ty with
      | [] => none
      | ps => some (ps.map fun (p, t) => ⟨v, p, t⟩)
    else none

def pickSpot (xs : List (List Spot)) : G Spot := do pick (← pick xs)

def freshVar : G VarId := modifyGet fun s => (s.fresh, { s with fresh := s.fresh + 1 })

def addVar (v : Var) : G Unit := modify fun s =>
  { s with vars := s.vars.push { v with depth := s.loop }, dirty := v.id :: s.dirty }

def touch (v : Var) : G Unit := modify fun s =>
  { s with dirty := v.id :: v.loans.map Prod.fst ++ s.dirty }

def lends (s : GS) (m : Bool) (ok : Ty → Bool) : Bool :=
  s.vars.any fun v => (if m then writable s v else readable s v) && !(paths s.types ok 6 v.ty).isEmpty

def canCall (s : GS) (j : Nat) (sg : Sig) : Bool :=
  j > s.self && s.cost + s.mult * (sg.cost + 1) ≤ s.limit &&
    (!s.noTemps || sg.params.all fun t => match t with
      | .ref m u => !glueTy s.glues u || lends s m (· = u)
      | .slice m u => !glueTy s.glues u || lends s m fun v => match v with
        | .arr w _ => w = u
        | .slice _ w => w = u
        | _ => false
      | _ => true)

def callees (s : GS) (ok : Ty → Bool) : List Nat :=
  let js := s.sigs.toList.zipIdx.filterMap fun (sg, j) =>
    if ok sg.ret && canCall s j sg then some (j, sg.used) else none
  js.flatMap fun (j, u) => if u then [j] else [j, j, j]

def small (t : IntTy) (z : Nat) : Expr := .int t z

def half : IntTy → Int
  | .u32 => 2147483648
  | .i64 => -4611686018427387904
  | _ => 9223372036854775808

def band (t : IntTy) (e : Expr) (k : Nat) : Expr := .bin .band e (small t k)

def leafIdx (n : Option Nat) (p : Place) : G Expr := do
  match n with
  | none =>
    let s ← get
    let vs := s.vars.toList.filter fun v => readable s v && match p, v.inside? with
      | .deref (.var x), some y => x == y
      | _, _ => false
    let known := match p with
      | .deref (.var x) => ((s.vars.find? fun v => v.id = x).map Var.below).getD 1
      | _ => 1
    if vs.isEmpty || (← chance 25) then return small .usize (← rand known)
    return .copy (.var (← pick vs).id)
  | some k =>
    let s ← get
    let vs := s.vars.toList.filter fun v => v.ty = .int .usize && v.below > 0 && v.below ≤ k &&
      readable s v
    if !vs.isEmpty && (← chance 60) then return .copy (.var (← pick vs).id)
    return small .usize (← rand k)

def walk (idx : Option Nat → Place → G Expr) : List Step → Place → G Place
  | [], p => pure p
  | .fld i :: r, p => walk idx r (.field p i)
  | .star :: r, p => walk idx r (.deref p)
  | .idx k :: r, p => do walk idx r (.index p (← idx k p))

def place (idx : Option Nat → Place → G Expr) (sp : Spot) : G Place := do
  let p ← withLocks (rootLocks sp.root false) (walk idx sp.steps (.var sp.root.id))
  use sp.root.id false
  return p

def leaf (t : Ty) : G Expr := do
  let s ← get
  let xs := spots s (readable s) (· = t)
  if xs.isEmpty || (← chance 12) then lit deep t
  else
    let sp ← pickSpot xs
    let p ← place leafIdx sp
    use sp.root.id false
    return .copy p

def tuned (i : IntTy) : G Expr := do return .int i (Tune.free + (← rand 6))

def leafBool : G Expr := do
  let s ← get
  let xs := spots s (readable s) (· = .bool)
  if !xs.isEmpty && (← chance 85) then return ← leaf .bool
  if ← chance 10 then return ← lit deep .bool
  let i := if (spots s (readable s) (· = .int .i64)).isEmpty then IntTy.u32 else .i64
  let op := ([CmpOp.eq, .lt, .le, .gt, .ge]).getD (← rand 5) .lt
  return .cmp op (← leaf (.int i)) (← tuned i)

def fork {α : Type} (act : G α) : G (α × Array Var) := do
  let v0 := (← get).vars
  let a ← act
  let v1 := (← get).vars
  modify fun s => { s with vars := v0 }
  return (a, v1)

def joinVar (a b : Var) : Var := { a with life := a.life.join b.life, dead := a.dead || b.dead }

def joinTwo (a b : Array Var) : Array Var :=
  a.mapIdx fun i v => match b[i]? with
    | some w => joinVar v w
    | none => v

def setJoin (xs : List (Array Var)) : G Unit := modify fun s =>
  match xs with
  | [] => s
  | a :: r => { s with vars := (r.foldl joinTwo a).extract 0 s.vars.size }

def quiet {α : Type} (act : G α) : G α := do
  let old := (← get).noTemps
  let open_ := (← get).cfg.condTemps
  modify fun s => { s with noTemps := old || !open_ }
  let a ← act
  modify fun s => { s with noTemps := old }
  return a

def rvalue (t : Ty) (e : Expr) : G Expr :=
  match e with
  | .copy _ => lit deep t
  | .move x => do
    setLife x .init
    lit deep t
  | e => pure e

def fieldSites (s : GS) (t : Ty) : List (TypeId × Nat) :=
  (adts s fun td g => !td.isEnum && !(s.noTemps && g)).flatMap fun d =>
    match nth? s.types d with
    | some ⟨_, _, _, [fs]⟩ => fs.zipIdx.filterMap fun (u, i) => if u = t then some (d, i) else none
    | _ => []

def madeTemp (s : GS) : G Bool := do
  let g ← get
  if !s.noTemps || g.temps = s.temps then return false
  set { s with rng := g.rng, ident := g.ident }
  return true

def top : IntTy → Int
  | .u32 => 4294967295
  | .i64 => 9223372036854775807
  | _ => 18446744073709551615

def otherInt (t : IntTy) : G IntTy := do
  pick ([.u32, .i64, .usize].filter (· != t))

def anyInt : G IntTy := freq (pure .u32) [(5, pure .u32), (3, pure .i64), (1, pure .usize)]

mutual

def genWide : Nat → IntTy → G Expr
  | 0, i => do return .bin .bxor (← leaf (.int i)) (.int i (half i))
  | n + 1, i => do
    let a ← genInt n i
    let k ← rand 5
    freq (pure (.bin .bxor a (.int i (half i)))) [
      (4, pure (.bin .bxor a (.int i (half i)))),
      (2, pure (.un .bnot a)),
      (2, pure (.bin (.arith .sub .wrap) a (small i (k + 1)))),
      (1, pure (.bin .bor a (.int i (half i)))),
      (1, pure (.bin .shlw a (small i ((if i = .u32 then 27 else 59) + k)))),
      (2, return .opaque i (half i + k))]
termination_by structural n => n

def genE : Nat → Ty → G Expr
  | 0, t => lit deep t
  | n + 1, .int i => genInt n i
  | n + 1, .bool => genBool n
  | n + 1, t => genOwned n t
termination_by structural n => n

def genInt : Nat → IntTy → G Expr
  | 0, i => leaf (.int i)
  | n + 1, i => do
    let s ← get
    let t : Ty := .int i
    let two (f : Expr → Expr → Expr) : G Expr := do
      let a ← genInt n i
      let b ← genInt n i
      return f a b
    let one (f : Expr → Expr) : G Expr := do return f (← genInt n i)
    let fs := callees s (· = t)
    let sites := fieldSites s t
    let vs := spots s (writable s) (· = t)
    let arrs := spots s (readable s) fun u => match u with
      | .arr _ _ => true
      | _ => false
    let sls := s.vars.toList.filter fun v => readable s v && v.ty matches .slice _ _
    let k ← rand 4
    freq (leaf t) [
      (34, leaf t),
      (9, two fun a b => .bin (.arith .add .chk) a b),
      (3, one fun a => .bin (.arith .mul .chk) a (small i (k + 1))),
      (3, two fun a b => band i (.bin (.arith .sub .wrap) a b) 63),
      (2, one fun a => band i (.bin (.arith .add .wrap) a (.int i (top i - 3))) 31),
      (1, two fun a b => band i (.bin (.arith .mul .wrap) a (.bin .bxor b (.int i (top i / 5)))) 63),
      (2, two fun a b => .bin (.arith .sub .sat) a b),
      (1, two fun a b => .bin (.arith .add .sat) a b),
      (1, two fun a b => band i (.bin (.arith .mul .sat) a b) 127),
      (2, two fun a b => .bin .band a b),
      (2, two fun a b => .bin .bor a b),
      (2, two fun a b => .bin .bxor a b),
      (2, one fun a => .bin .shl (band i a 15) (small i k)),
      (2, one fun a => .bin .shr a (small i (k + 1))),
      (1, one fun a => band i (.bin .shlw a (small i (k + 1))) 255),
      (1, two fun a b => .bin .shr a (band i b 7)),
      (2, one fun a => .bin .div a (small i (k + 2))),
      (2, one fun a => .bin .rem a (small i (k + 2))),
      (1, two fun a b => .bin .div a (.bin (.arith .add .chk) (band i b 3) (small i 1))),
      (2, one fun a => band i (.un .bnot a) 31),
      (if i = .i64 then 2 else 0, one fun a => .un .neg a),
      (3, do
        let j ← otherInt i
        let far ← chance 50
        let a ← if far then genWide n j else genInt n j
        if far then note "cast of a number of the upper half"
        if j = .u32 then return .cast .exact a i
        return band i (.cast (if ← chance 50 then .wrap else .sat) a i) (← pick [63, 255, 1023])),
      (3, do
        let a ← genWide n i
        let k ← rand 6
        note "`>>`, `/` or `%` on a number of the upper half"
        pick [.bin .shr a (small i ((if i = .u32 then 26 else if i = .i64 then 24 else 58) + k)),
          .bin .div a (.int i ((if i = .u32 then 16777216 else 1099511627776) + k)),
          .bin .rem a (small i (k + 2))]),
      (1, do return .cast .exact (← genBool n) i),
      (4, genIf n t),
      (if fs.isEmpty then 0 else 14, do genCall n (← pick fs)),
      (if sites.isEmpty then 0 else 4, do
        let (d, f) ← pick sites
        note "field of a temporary"
        noteTmp (.adt d)
        return .copy (.field (.tmp (← rvalue (.adt d) (← genOwned n (.adt d)))) f)),
      (if arrs.isEmpty then 0 else 2, do
        let sp ← pickSpot arrs
        let p ← place leafIdx sp
        use sp.root.id false
        note "len of an array"
        return .cast .wrap (.len p) i),
      (if sls.isEmpty then 0 else 5, do
        let v ← pick sls
        use v.id false
        note "len of a slice"
        return .cast .wrap (.len (.deref (.var v.id))) i),
      (1, do
        note "opaque"
        return .opaque i (← rand 9)),
      (if vs.isEmpty then 0 else 2, genReplace n t),
      (if s.risky then 5 else 0, do
        note "risky operation"
        let a ← genInt n i
        let b ← genInt n i
        let past : Expr := .bin (if ← chance 50 then .shl else .shr) (band i a 15)
          (.bin (.arith .add .chk) (band i b 3) (small i (StaveCore.bits i - 2)))
        pick [.bin (.arith .sub .chk) a b, .bin .div a (band i b 1), .bin .rem a (band i b 3),
          .bin (.arith .add .chk) a (.int i (if i = .u32 then 4294967290 else 9223372036854775800)),
          .bin (.arith .mul .chk) a (.int i (if i = .u32 then 1000000000 else 3000000000000000000)),
          past, past])]
termination_by structural n => n

def genBool : Nat → G Expr
  | 0 => leafBool
  | n + 1 => do
    let s ← get
    let fs := callees s (· = .bool)
    let gs := (callees s (· matches .int _)).filter fun j =>
      (s.sigs.getD j default).params.any isRefTy
    let op := ([CmpOp.eq, .ne, .lt, .le, .gt, .ge, .lt, .le]).getD (← rand 8) .lt
    freq leafBool [
      (10, do
        let i ← anyInt
        return .cmp op (← genInt n i) (← tuned i)),
      (9, do
        let i ← anyInt
        let a ← genInt n i
        let b ← genInt n i
        return .cmp op (band i a 3) (band i b 3)),
      (8, do
        let i ← anyInt
        note "comparison with a number of the upper half"
        if ← chance 30 then return .cmp op (← genInt n i) (← genWide n i)
        let a ← genWide n i
        if ← chance 50 then return .cmp op a (← tuned i)
        return .cmp op a (← if ← chance 50 then genInt n i else genWide n i)),
      (6, do
        let i ← anyInt
        let a ← leaf (.int i)
        return .cmp op a (← leaf (.int i))),
      (if gs.isEmpty then 0 else if s.spot.startsWith "the" || s.noTemps then 16 else 5, do
        let j ← pick gs
        let e ← genCall n j
        match (s.sigs.getD j default).ret with
        | .int i => return .cmp op e (← tuned i)
        | _ => leafBool),
      (7, leafBool),
      (4, do
        let a ← genBool n
        let v0 := (← get).vars
        let b ← within "the right side of && or ||" (genBool n)
        setJoin [(← get).vars, v0]
        if ← chance 50 then return .land a b else return .lor a b),
      (2, do return .un .lnot (← genBool n)),
      (1, do
        let a ← genBool n
        return .cmp (if op = .lt then .eq else .ne) a (← genBool n)),
      (1, genIf n .bool),
      (if fs.isEmpty then 0 else 5, do genCall n (← pick fs))]
termination_by structural n => n

def genIf : Nat → Ty → G Expr
  | 0, t => lit deep t
  | n + 1, t => do
    let c ← quiet (genBool n)
    let (a, va) ← fork (within "a branch of a value if" (genE n t))
    let (b, vb) ← fork (within "a branch of a value if" (genE n t))
    setJoin [va, vb]
    note "value if"
    return .ifte c a b
termination_by structural n => n

def genOwned : Nat → Ty → G Expr
  | 0, t => lit deep t
  | n + 1, t => do
    let s ← get
    let c := copyTy s.types t
    let mv := if c then [] else s.vars.toList.filter fun v => v.ty = t && movable s v
    let cp := if c then spots s (readable s) (· = t) else []
    let fs := callees s (· = t)
    let ws := spots s (writable s) (· = t)
    freq (lit deep t) [
      (if mv.isEmpty then 0 else 10, do
        let v ← pick mv
        use v.id true
        setLife v.id .gone
        note "move of a local"
        return .move v.id),
      (if cp.isEmpty then 0 else 8, do
        let sp ← pickSpot cp
        let p ← place leafIdx sp
        use sp.root.id false
        return .copy p),
      (8, genCon n t),
      (if fs.isEmpty then 0 else 9, do genCall n (← pick fs)),
      (2, genIf n t),
      (if ws.isEmpty then 0 else 2, genReplace n t)]
termination_by structural n => n

def genCon : Nat → Ty → G Expr
  | 0, t => lit deep t
  | n + 1, t => do
    let s ← get
    match t with
    | .opt u =>
      if ← chance 20 then return .con (.opt u) 0 []
      return .con (.opt u) 1 [← genE n u]
    | .arr u k => return .arr (← (List.replicate k u).mapM (genE n))
    | .adt d => match nth? s.types d with
      | none => lit deep t
      | some td =>
        let k ← rand td.ctors.length
        let τs := td.ctors.getD k []
        match td.hasDrop, τs with
        | true, .int i :: r => do
          let id := (← get).ident
          modify fun s => { s with ident := s.ident + 1 }
          let a ← freq (pure (.int i id)) [
            (12, pure (.int i id)),
            (4, do
              let e ← leaf (.int i)
              return .bin (.arith .add .chk) (small i (10 * id)) e),
            (2, genInt n i)]
          return .con (.user d) k (a :: (← r.mapM (genE n)))
        | _, _ => return .con (.user d) k (← τs.mapM (genE n))
    | _ => lit deep t
termination_by structural n => n

def genReplace : Nat → Ty → G Expr
  | 0, t => lit deep t
  | n + 1, t => do
    let old := (← get).locks
    let r ← genRef n true t
    let e ← genE n t
    modify fun s => { s with locks := old }
    note "mem.replace"
    return .replace r e
termination_by structural n => n

def genRef : Nat → Bool → Ty → G Expr
  | 0, m, t => litArg (.ref m t)
  | n + 1, m, t => do
    let s ← get
    let sp := spots s (if m then writable s else readable s) (· = t)
    let vs := s.vars.toList.filter fun v => v.ty = .ref m t && v.life = .init && !v.dead &&
      canUse s v m
    let tmpOk := !(s.noTemps && glueTy s.glues t)
    let sites := fieldSites s t
    freq (litArg (.ref m t)) [
      (if sites.isEmpty then 0 else 2, do
        let (d, f) ← pick sites
        noteTmp (.adt d)
        note (if m then "&mut field of a temporary" else "& field of a temporary")
        return .ref m (.field (.tmp (← rvalue (.adt d) (← genE n (.adt d)))) f)),
      (if tmpOk then 1 else 0, do
        let e ← rvalue (.arr t 2) (← genE n (.arr t 2))
        noteTmp t
        note (if m then "&mut element of a temporary" else "& element of a temporary")
        return .ref m (.index (.tmp e) (← leafIdx (some 2) (.tmp e)))),
      (if sp.isEmpty then 0 else 9, do
        let q ← pickSpot sp
        let p ← place (genIdx n) q
        use q.root.id m
        addLocks (rootLocks q.root m)
        note (if m then "&mut place" else "& place")
        return .ref m p),
      (if vs.isEmpty then 0 else 14, do
        let v ← pick vs
        use v.id m
        addLocks (rootLocks v m)
        note "reference passed on"
        return .copy (.var v.id)),
      (if tmpOk then 3 else 0, do
        note (if m then "&mut temporary" else "& temporary")
        noteTmp t
        return .ref m (.tmp (← rvalue t (← genE n t))))]
termination_by structural n => n

def genSlice : Nat → Bool → Ty → G Expr
  | 0, m, t => litArg (.slice m t)
  | n + 1, m, t => do
    let s ← get
    let root := if m then writable s else readable s
    let sp := spots s root fun u => match u with
      | .arr v _ => v = t
      | _ => false
    let vs := s.vars.toList.filter fun v => v.ty = .slice m t && v.life = .init && !v.dead &&
      canUse s v m
    let tmpOk := !(s.noTemps && glueTy s.glues t)
    let range (k : Nat) : G (Expr × Expr) := do
      let lo ← rand k
      let hi := lo + 1 + (← rand (k - lo))
      if s.risky && (← chance 50) then
        note "sub-slice with open bounds"
        let e ← genInt n .usize
        let e := if s.cfg.lostProofs then e else .bin .bxor e (.opaque .usize 0)
        return (band .usize e 3, small .usize k)
      if ← chance 25 then
        return (.bin .rem (← genInt n .usize) (small .usize k), small .usize k)
      return (small .usize lo, small .usize hi)
    freq (litArg (.slice m t)) [
      (if sp.isEmpty then 0 else 9, do
        let q ← pickSpot sp
        let k := match q.ty with
          | .arr _ k => k
          | _ => 1
        let (p, lo, hi) ← withLocks (rootLocks q.root false) do
          let p ← walk (genIdx n) q.steps (.var q.root.id)
          use q.root.id false
          let (lo, hi) ← range k
          return (p, lo, hi)
        use q.root.id m
        addLocks (rootLocks q.root m)
        note "sub-slice of an array"
        return .sub m p lo hi),
      (if vs.isEmpty then 0 else 6, do
        let v ← pick vs
        use v.id m
        addLocks (rootLocks v m)
        if ← chance 50 then return .copy (.var v.id)
        note "sub-slice of a slice"
        let p : Place := .deref (.var v.id)
        let lo ← rand v.below
        if ← chance 50 then return .sub m p (small .usize lo) (.len p)
        return .sub m p (small .usize lo) (small .usize (max (lo + 1) v.below))),
      (if tmpOk then 2 else 0, do
        note "sub-slice of a temporary"
        noteTmp t
        let k := 2 + (← rand 2)
        let e ← rvalue (.arr t k) (← genE n (.arr t k))
        let (lo, hi) ← range k
        return .sub m (.tmp e) lo hi)]
termination_by structural n => n

def genIdx : Nat → Option Nat → Place → G Expr
  | 0, k, p => leafIdx k p
  | n + 1, k, p => do
    let s ← get
    let gs := (callees s (· = .int .u32)).filter fun j =>
      (s.sigs.getD j default).params.any isRefTy
    let e ← freq (leafIdx k p) [
      (6, leafIdx k p),
      (if gs.isEmpty || s.noTemps then 0 else 5, do
        let e ← within "an index" (genCall n (← pick gs))
        return .bin .rem (.cast .exact e .usize) (match k with
          | some k => small .usize k
          | none => .len p)),
      (4, do
        let e ← within "an index" (genInt n .usize)
        return .bin .rem e (match k with
          | some k => small .usize k
          | none => .len p)),
      (if s.risky then 9 else 0, do
        note "index with open bounds"
        return band .usize (← genInt n .usize) 3)]
    return e
termination_by structural n => n

def genArg : Nat → Ty → G Expr
  | 0, t => litArg t
  | n + 1, .ref m t => genRef n m t
  | n + 1, .slice m t => genSlice n m t
  | n + 1, t => genE n t
termination_by structural n => n

def genCall : Nat → Nat → G Expr
  | 0, j => do
    let s ← get
    let sg := s.sigs.getD j default
    spend (sg.cost + 1)
    let es ← sg.params.mapM litArg
    if ← madeTemp s then return ← lit deep sg.ret
    return .call j es
  | n + 1, j => do
    let s ← get
    let sg := s.sigs.getD j default
    spend (sg.cost + 1)
    let es ← sg.params.mapM (genArg n)
    if ← madeTemp s then return ← lit deep sg.ret
    if s.noTemps && sg.params.any (refGlue s.glues) then
      note "call with & of a value with a drop in the condition of a value if"
    modify fun g => { g with
      locks := s.locks, sigs := g.sigs.modify j ({ · with used := true }),
      mainCalls := if s.self = 0 && s.mult = 1 then j :: g.mainCalls else g.mainCalls }
    return .call j es
termination_by structural n => n

end

def ef : Nat := 7

def structOf (T : List TypeDecl) : Ty → Option (TypeId × Bool × List Ty)
  | .adt d => match nth? T d with
    | some ⟨false, _, h, [f :: fs]⟩ => some (d, h, f :: fs)
    | _ => none
  | _ => none

abbrev Binds := List (VarId × Ty)

def bindOne (t : Ty) (via : Option Bool) : G (Pat × Binds) := do
  let x ← freshVar
  match via with
  | some m => return (.bind (!copyTy (← get).types t) x, [(x, .ref m t)])
  | none => return (.bind (!copyTy (← get).types t) x, [(x, t)])

def gather (h : Head) (k : Nat) (xs : List (Pat × Binds)) : Pat × Binds :=
  (.con h k (xs.map Prod.fst), xs.flatMap Prod.snd)

def irref : Nat → Bool → Ty → Bool → Option Bool → G (Pat × Binds)
  | 0, _, _, _, _ => pure (.wild, [])
  | n + 1, force, t, mv, via => do
    let s ← get
    let ok := via.isSome || mv || copyTy s.types t
    match structOf s.types t with
    | some (d, h, fs) =>
      let con : G (Pat × Binds) := do
        let xs ← fs.mapM fun u => irref n false u (mv && !h) via
        if mv && h && !force then note "pattern into a part with impl Drop"
        return gather (.user d) 0 xs
      if force then con
      else freq (pure (.wild, [])) [(if ok then 6 else 0, bindOne t via), (3, pure (.wild, [])), (3, con)]
    | none => freq (pure (.wild, [])) [(if ok then 7 else 0, bindOne t via), (3, pure (.wild, []))]

def enumOf (T : List TypeDecl) : Ty → Option (TypeId × Bool × List (List Ty))
  | .adt d => match nth? T d with
    | some ⟨true, _, h, cs⟩ => some (d, h, cs)
    | _ => none
  | _ => none

def subs (h : Head) (k : Nat) (τs : List Ty) (mv : Bool) (via : Option Bool) : G (Pat × Binds) := do
  return gather h k (← τs.mapM fun u => irref 3 false u mv via)

def refut (t : Ty) (mv : Bool) (via : Option Bool) : G (Option (Pat × Binds)) := do
  let s ← get
  match t with
  | .bool => return some (.bool (← chance 50), [])
  | .int _ => return some (.int (← rand 4), [])
  | .opt u =>
    if ← chance 60 then return some (← subs (.opt u) 1 [u] mv via)
    return some (.con (.opt u) 0 [], [])
  | _ => match enumOf s.types t with
    | some (d, h, cs) =>
      let k ← rand cs.length
      return some (← subs (.user d) k (cs.getD k []) (mv && !h) via)
    | none => return none

def nested (h : Head) (k : Nat) (τs : List Ty) (mv : Bool) (via : Option Bool) :
    G (List (Pat × Binds)) := do
  let i ← rand τs.length
  let xs ← τs.zipIdx.mapM fun (u, j) => do
    if i = j then
      match ← refut u mv via with
      | some p => return (p, true)
      | none => return (← irref 3 false u mv via, false)
    else return (← irref 3 false u mv via, false)
  if xs.any Prod.snd then
    note "nested pattern that can fail"
    return [gather h k (xs.map Prod.fst)]
  return []

def lastArm (t : Ty) (mv : Bool) (via : Option Bool) : G (Pat × Binds) := do
  let s ← get
  if via.isNone && (mv || copyTy s.types t) && (← chance 50) then
    note "arm that takes the whole"
    bindOne t none
  else return (.wild, [])

def armsOf (t : Ty) (mv : Bool) (via : Option Bool) : G (List (Pat × Binds)) := do
  let s ← get
  let ctors (h : Nat → Head) (css : List (List Ty)) (mv : Bool) : G (List (Pat × Binds)) := do
    let r ← rand css.length
    let few ← chance 25
    let skip := if few then some r else none
    let xs ← css.zipIdx.mapM fun (τs, k) => do
      if skip = some k && css.length > 1 then return []
      let first ← if ← chance 25 then nested (h k) k τs mv via else pure []
      return first ++ [← subs (h k) k τs mv via]
    return xs.flatten
  match t with
  | .bool =>
    if ← chance 60 then return [(.bool true, []), (.bool false, [])]
    return [(.bool (← chance 50), []), (.wild, [])]
  | .int _ =>
    let a ← rand 4
    return [(.int a, []), (.int (a + 1), []), ← lastArm t mv via]
  | .opt u =>
    let xs ← ctors (fun _ => .opt u) [[], [u]] mv
    let xs := xs
    if xs.any (fun p => p.1 matches .con _ 0 _) && xs.any (fun p => p.1 matches .con _ 1 _) then return xs
    return xs ++ [← lastArm t mv via]
  | _ => match enumOf s.types t with
    | some (d, h, cs) =>
      let xs ← ctors (fun _ => .user d) cs (mv && !h)
      let full := (List.range cs.length).all fun k => xs.any fun p => match p.1 with
        | .con _ j _ => j == k
        | _ => false
      if full then return xs
      return xs ++ [← lastArm t mv via]
    | none => match structOf s.types t with
      | some (d, h, fs) =>
        let first ← nested (.user d) 0 fs (mv && !h) via
        return first ++ [← irref 3 true t mv via]
      | none => return [← lastArm t mv via]

def bindAll (bs : Binds) (loans : List (VarId × Bool)) : G Unit := do
  for (x, t) in bs do
    addVar { id := x, ty := t, isMut := false, life := .init, depth := 0,
             loans := if isRefTy t then loans else [] }

def inside {α : Type} (act : G α) : G α := do
  let k := (← get).vars.size
  let a ← act
  modify fun s => { s with vars := s.vars.extract 0 k }
  return a

def newLocal (t : Ty) (m : Bool) (l : Life) (loans : List (VarId × Bool) := [])
    (below : Nat := 0) : G VarId := do
  let x ← freshVar
  addVar { id := x, ty := t, isMut := m, life := l, depth := 0, loans := loans, below := below }
  return x

def poolTys : G Unit := do
  let a ← ownedTy
  let b ← ownedTy
  let e ← ownedAdt
  let more ← rand 2
  let k := if sizeTy (← get).sizes e > 3 then 2 else 2 + more
  modify fun s => { s with pool := [.adt 0, a, b, .arr e k, .arr (.adt 0) 3] }

def printS : G Stmt := do
  let found (s : GS) : List (List Spot) := (spots s (readable s) fun t => match t with
    | .int _ => true
    | .bool => true
    | _ => false).filterMap fun ps =>
      match ps.filter fun p => !p.steps.any (· matches .idx _) with
      | [] => none
      | qs => some qs
  let old := (← get).locks
  let xs := found (← get)
  let k ← if xs.isEmpty then pure 0 else freq (pure 1) [(1, pure 0), (3, pure 1), (5, pure 2), (6, pure 3)]
  let ps ← (List.replicate k ()).mapM fun _ => do
    let s ← get
    let all := found s
    let new := all.filter fun ps => ps.any fun p => s.dirty.contains p.root.id
    let sp ← pickSpot (if new.isEmpty then all else new)
    modify fun s => { s with dirty := s.dirty.filter (· != sp.root.id) }
    use sp.root.id false
    addLocks (rootLocks sp.root false)
    let steps := match sp.root.ty, sp.steps with
      | .ref _ _, [.star] => []
      | _, st => st
    walk leafIdx steps (.var sp.root.id)
  let tag := (← get).tag
  modify fun g => { g with tag := g.tag + 1, locks := old }
  return .print tag ps

def localTy : G Ty := do
  let s ← get
  let cs := adts s fun td _ => td.isCopy
  let ps := adts s fun td g => !td.isCopy && !g
  freq ownedTy [
    (14, ownedTy), (4, scalarTy), (1, pure (.int .usize)),
    (if cs.isEmpty then 0 else 2, do return .adt (← pick cs)),
    (if ps.isEmpty then 0 else 1, do return .adt (← pick ps)),
    (1, do return .arr (.int .u32) (2 + (← rand 3)))]

def declS (t : Ty) : G (List Stmt) := do
  let e ← genE ef t
  let m ← chance 60
  let x ← newLocal t m .init
  note (if ← hasGlue t then "let with drop glue" else "let without drop glue")
  return [.decl x m t (some e)]

def firstS (x : VarId) : G (List Stmt) := do
  let s ← get
  let elem := match (s.vars.find? fun v => v.id = x).map Var.ty with
    | some (.slice _ t) => t
    | _ => .unit
  let ps := (paths s.types (fun t => t matches .int _ || t matches .bool) 5 elem).filter fun p =>
    p.1.all (· matches .fld _)
  if ps.isEmpty then return []
  let (st, t) ← pick ps
  use x false
  let p ← walk leafIdx st (.index (.deref (.var x)) (small .usize 0))
  let y ← freshVar
  let tag := (← get).tag
  modify fun g => { g with tag := g.tag + 1 }
  note "first element of a slice"
  let ss : List Stmt := [.decl y false t (some (.copy p)), .print tag [.var y]]
  if s.risky then return [.ifte (.cmp .gt (.len (.deref (.var x))) (small .usize 0)) ss []]
  return ss

def wideS : G (List Stmt) := do
  let i ← anyInt
  let j ← otherInt i
  let k ← rand 6
  let (i, e) ← freq (do return (i, ← genWide 4 i)) [
    (2, do return (i, ← genWide 4 i)),
    (2, do
      let i ← pick [.i64, .usize]
      return (i, .cast .exact (← genWide 4 .u32) i)),
    (3, do return (i, .cast (if ← chance 60 then .sat else .wrap) (← genWide 4 j) i)),
    (3, do return (i, .bin .shr (← genWide 4 i) (small i (k + 1)))),
    (2, do return (i, ← genInt 5 i))]
  let y ← freshVar
  let tag := (← get).tag
  modify fun g => { g with tag := g.tag + 1 }
  return [.decl y false (.int i) (some e), .print tag [.var y]]

def lenS (x : VarId) : G (List Stmt) := do
  let first ← if ← chance 80 then firstS x else pure []
  if ← chance 40 then return first
  use x false
  let y ← newLocal (.int .usize) false .init
  let tag := (← get).tag
  modify fun g => { g with tag := g.tag + 1 }
  note "len of a slice"
  return first ++ [.decl y false (.int .usize) (some (.len (.deref (.var x)))), .print tag [.var y]]

def declRefS : G (List Stmt) := do
  let s ← get
  let m ← chance 45
  let isArr (u : Ty) : Bool := u matches .arr _ _
  let arrs := spots s (if m then writable s else readable s) isArr
  let all := spots s (if m then writable s else readable s) fun u => !isRefTy u
  let xs := if !arrs.isEmpty && (← chance 50) then arrs else all
  let ws := s.vars.toList.filter fun v => v.below > 1 && canUse s v m && v.life = .init && !v.dead &&
    match v.ty with
    | .slice k _ => k || !m
    | _ => false
  if !ws.isEmpty && (← chance 40) then
    let v ← pick ws
    let lo ← rand v.below
    let hi := lo + 1 + (← rand (v.below - lo))
    let t := match v.ty with
      | .slice _ t => t
      | t => t
    use v.id m
    let x ← newLocal (.slice m t) false .init (rootLocks v m) (hi - lo)
    note "sub-slice of a slice"
    return .decl x false (.slice m t)
      (some (.sub m (.deref (.var v.id)) (small .usize lo) (small .usize hi))) :: (← lenS x)
  if xs.isEmpty then declS (← localTy)
  else
    let sp ← pickSpot xs
    let p ← place leafIdx sp
    use sp.root.id m
    match sp.ty with
    | .arr t k =>
      if ← chance 60 then
        let lo ← rand k
        let hi := lo + 1 + (← rand (k - lo))
        let x ← newLocal (.slice m t) false .init (rootLocks sp.root m) (hi - lo)
        note "local slice"
        return .decl x false (.slice m t) (some (.sub m p (small .usize lo) (small .usize hi))) ::
          (← lenS x)
    | _ => pure ()
    let x ← newLocal (.ref m sp.ty) false .init (rootLocks sp.root m)
    note (if m then "local &mut" else "local &")
    return [.decl x false (.ref m sp.ty) (some (.ref m p))]

def partOfTmp (ok : Ty → Bool) : G (Option (Place × Ty)) := do
  let s ← get
  let xs := (adts s fun td _ => !td.isEnum).flatMap fun d => match nth? s.types d with
    | some ⟨_, _, _, [fs]⟩ => fs.zipIdx.filterMap fun (u, i) => if ok u then some (d, i, u) else none
    | _ => []
  if xs.isEmpty then return none
  let (d, i, u) := xs.getD (← rand xs.length) (0, 0, .unit)
  let e ← rvalue (.adt d) (← genE 5 (.adt d))
  noteTmp (.adt d)
  return some (.field (.tmp e) i, u)

def letPatS : G (List Stmt) := do
  let s ← get
  let isStruct (t : Ty) : Bool := (structOf s.types t).isSome
  let mv := s.vars.toList.filter fun v => isStruct v.ty && movable s v
  let rd := spots s (readable s) isStruct
  let ds := ((adts s fun td _ => !td.isEnum).map Ty.adt).filter isStruct
  let noteFor (q : Pat) (mv : Bool) : G Unit := do
    if q.moves then
      let ignores := match q with
        | .con _ _ ps => ps.any fun p => !p.moves
        | _ => false
      note (if ignores then "let pattern that moves and ignores" else "let pattern that moves")
    else note (if mv then "let pattern that only reads a value" else "let pattern that reads")
  freq (declS (← localTy)) [
    (if mv.isEmpty then 0 else 8, do
      let v ← pick mv
      let (q, bs) ← irref 4 true v.ty true none
      use v.id q.moves
      if q.moves then setLife v.id .gone
      bindAll bs []
      noteFor q true
      return [.letP q (.var v.id)]),
    (4, do
      let t ← pick ds
      let e ← genE ef t
      let (q, bs) ← irref 4 true t true none
      bindAll bs []
      noteFor q true
      match e with
      | .copy p => return [.letP q p]
      | .move x =>
        if !q.moves then setLife x .init
        return [.letP q (.var x)]
      | _ => return [.letP q (.tmp e)]),
    (if rd.isEmpty then 0 else 4, do
      let sp ← pickSpot rd
      let isR := isRefTy sp.root.ty
      if ← chance 60 then
        let s ← get
        let m := writable s sp.root && (← chance 50)
        let p ← place leafIdx sp
        use sp.root.id m
        let (q, bs) ← irref 4 true sp.ty false (some m)
        bindAll bs (rootLocks sp.root m)
        note (if m then "let pattern through &mut" else "let pattern through &")
        if isR && sp.steps.length = 1 && isMutRef sp.root.ty = m then
          return [.letP q (.var sp.root.id)]
        return [.letP q (.tmp (.ref m p))]
      else
        let p ← place (genIdx 5) sp
        use sp.root.id false
        let (q, bs) ← irref 4 true sp.ty false none
        bindAll bs []
        noteFor q false
        return [.letP q p]),
    (2, do
      match ← partOfTmp isStruct with
      | none => declS (← localTy)
      | some (p, u) =>
        let (q, bs) ← irref 4 true u false none
        bindAll bs []
        note "pattern that reads a part of a temporary"
        return [.letP q p])]

def letWildS : G (List Stmt) := do
  let s ← get
  let rd := spots s (readable s) fun t => !isRefTy t
  if rd.isEmpty || (← chance 65) then
    let t ← localTy
    let e ← genE ef t
    match e with
    | .copy p => return [.letP .wild p]
    | .move x => do
      setLife x .init
      note "let _ = place"
      return [.letP .wild (.var x)]
    | _ =>
      note "let _ = value"
      return [.letP .wild (.tmp e)]
  else
    let sp ← pickSpot rd
    let p ← place (genIdx 5) sp
    use sp.root.id false
    note "let _ = place"
    return [.letP .wild p]

def assignable (s : GS) (v : Var) : Bool :=
  !v.fixed && !isRefTy v.ty && canUse s v true &&
    (v.isMut || (v.life = .blank && v.depth ≥ s.pin))

def lifeNote : Life → String
  | .init => "x = v over a value"
  | .blank => "x = v, first value"
  | .gone => "x = v after a move"
  | .maybe => "x = v over a value on some paths"

def assignVarS (v : Var) : G (List Stmt) := do
  modify fun s => { s with freed := some v.id }
  let e ← genE ef v.ty
  modify fun s => { s with freed := none }
  let s ← get
  let now := (s.vars.find? fun w => w.id = v.id).getD v
  use v.id true
  setLife v.id .init
  touch v
  note (lifeNote now.life)
  if v.life = .init && now.life != .init then note "x = f(x)"
  return [.assign (.var v.id) e]

def assignS (want : Ty → Bool) : G (Option (List Stmt)) := do
  let s ← get
  let vs := s.vars.toList.filter fun v => want v.ty && assignable s v
  let odd := vs.filter fun v => v.life != .init
  let parts := (spots s (writable s) want).filterMap fun ps =>
    match ps.filter fun p => !p.steps.isEmpty with
    | [] => none
    | qs => some qs
  let stars := parts.filterMap fun ps => match ps.filter fun p => p.steps matches .star :: _ with
    | [] => none
    | qs => some qs
  let part (xs : List (List Spot)) : G (Option (List Stmt)) := do
    let sp ← pickSpot xs
    let p ← place (genIdx 5) sp
    let e ← withLocks (rootLocks sp.root false) (genE ef sp.ty)
    use sp.root.id true
    touch sp.root
    note (match sp.steps with
      | [.star] => "*h = v"
      | .star :: _ => "h.a = v"
      | [.idx _] => "x[i] = v"
      | _ => "x.a = v")
    return some [.assign p e]
  freq (pure none) [
    (if vs.isEmpty then 0 else 5, do return some (← assignVarS (← pick vs))),
    (if odd.isEmpty then 0 else 5, do return some (← assignVarS (← pick odd))),
    (if parts.isEmpty then 0 else 5, part parts),
    (if stars.isEmpty then 0 else 5, part stars)]

def opAssignS : G (Option (List Stmt)) := do
  let s ← get
  let xs := spots s (writable s) fun t => t matches .int _
  if xs.isEmpty then return none
  let sp ← pickSpot xs
  let i := match sp.ty with
    | .int i => i
    | _ => .u32
  let bare := sp.steps.isEmpty
  let p ← place (genIdx 5) sp
  use sp.root.id true
  let rhs := if bare then genInt 4 i else withLocks (rootLocks sp.root false) (genInt 4 i)
  let (op, e) ← freq (do return (BinOp.arith .add .chk, ← rhs)) [
    (6, do return (.arith .add .chk, ← rhs)),
    (3, do return (.bxor, ← rhs)),
    (2, do return (.bor, ← rhs)),
    (2, do return (.band, ← rhs)),
    (2, do return (.arith .sub .sat, ← rhs)),
    (1, do return (.arith .add .sat, ← rhs)),
    (1, do return (.arith .add .wrap, band i (← rhs) 255)),
    (1, do return (.shr, small i (1 + (← rand 3)))),
    (1, do return (.rem, small i (3 + (← rand 60)))),
    (1, do return (.div, small i (2 + (← rand 3)))),
    (if s.risky then 2 else 0, do return (.arith .sub .chk, ← rhs))]
  use sp.root.id true
  touch sp.root
  note "x op= v"
  return some [.opAssign op p e]

def dropS : G (List Stmt) := do
  let s ← get
  let mv := s.vars.toList.filter fun v => movable s v && glueTy s.glues v.ty
  note "mem.drop"
  if !mv.isEmpty && (← chance 70) then
    let v ← pick mv
    use v.id true
    setLife v.id .gone
    return [.expr (.drop (.move v.id))]
  return [.expr (.drop (← genE ef (← ownedTy)))]

def swapS : G (Option (List Stmt)) := do
  let s ← get
  let ws := spots s (writable s) fun t => !isRefTy t
  if ws.isEmpty then return none
  let twins := ws.filterMap fun ps =>
    match ps.filter fun p => match p.steps.reverse with
      | .fld i :: r => ps.any fun q => match q.steps.reverse with
        | .fld j :: r' => j != i && r'.length == r.length && q.ty == p.ty && glueTy s.glues p.ty
        | _ => false
      | _ => false with
    | [] => none
    | qs => some qs
  let sp ← if !twins.isEmpty && (← chance 40) then pickSpot twins else pickSpot ws
  let sibs := match sp.steps.reverse with
    | .fld i :: r =>
      let up : Spot → Bool := fun q => match q.steps.reverse with
        | .fld j :: r' => j != i && r'.length == r.length && q.ty == sp.ty && q.root.id == sp.root.id
        | _ => false
      (ws.flatten.filter up)
    | _ => []
  let simplePath := !sp.steps.any (· matches .idx _)
  if simplePath && !sibs.isEmpty && (← chance 60) then
    let q ← pick sibs
    let same := (sp.steps.dropLast.zip q.steps.dropLast).all fun (a, b) => match a, b with
      | .fld i, .fld j => i == j
      | .star, .star => true
      | _, _ => false
    if same then
      let a ← place leafIdx sp
      let b ← place leafIdx q
      use sp.root.id true
      note "mem.swap of two fields"
      return some [.expr (.swap (.ref true a) (.ref true b))]
  let p ← place leafIdx sp
  use sp.root.id true
  touch sp.root
  let b ← withLocks (rootLocks sp.root true) (genRef 5 true sp.ty)
  note "mem.swap"
  return some [.expr (.swap (.ref true p) b)]

def callS : G (Option (List Stmt)) := do
  let s ← get
  let fs := callees s (· = .unit)
  if fs.isEmpty then return none
  note "call of a unit function"
  return some [.expr (← genCall ef (← pick fs))]

def orElse (g : G (Option (List Stmt))) (h : G (List Stmt)) : G (List Stmt) := do
  match ← g with
  | some ss => return ss
  | none => h

def finishRet : G Stmt := do
  let s ← get
  let sg := s.sigs.getD s.self default
  if sg.ret = .unit then return .ret none
  return .ret (some (← within "a return" (genE ef sg.ret)))

def genArrValue (n : Nat) (t : Ty) (k : Nat) : G Expr := do
  let e ← genE n (.arr t k)
  match e with
  | .move x =>
    setLife x .init
    let vs := (← get).vars.toList.filter fun v => v.id = x && v.isMut
    if vs.isEmpty then lit deep (.arr t k)
    else return .replace (.ref true (.var x)) (← lit deep (.arr t k))
  | .copy _ => lit deep (.arr t k)
  | e => return e

structure Frame where
  loop : Nat
  pin : Nat
  brkPin : Nat
  okBrk : Bool
  okCont : Bool
  brks : List (Array Var)
  conts : List (Array Var)
  mult : Nat

def openLoop (iters : Nat) : G Frame := do
  let s ← get
  set { s with
    loop := s.loop + 1, pin := s.loop + 1, brkPin := s.pin, okBrk := true, okCont := true,
    brks := [], conts := [], mult := s.mult * iters }
  return ⟨s.loop, s.pin, s.brkPin, s.okBrk, s.okCont, s.brks, s.conts, s.mult⟩

def closeLoop (f : Frame) : G (List (Array Var) × List (Array Var)) := do
  let s ← get
  set { s with
    loop := f.loop, pin := f.pin, brkPin := f.brkPin, okBrk := f.okBrk, okCont := f.okCont,
    brks := f.brks, conts := f.conts, mult := f.mult }
  return (s.brks, s.conts)

def roomFor (s : GS) (iters : Nat) : Bool := s.mult * iters ≤ 16 && s.loop < 3

mutual

def stmts : Nat → Nat → Nat → G (List Stmt)
  | 0, _, _ => pure []
  | _ + 1, _, 0 => do
    modify fun s => { s with locks := [] }
    if (← get).dirty.isEmpty || (← chance 25) then return []
    return [← printS]
  | n + 1, d, k + 1 => do
    modify fun s => { s with locks := [] }
    spend 1
    let a ← genS n d
    let b ← if ← chance 45 then (do return [← printS]) else pure []
    return a ++ b ++ (← stmts n d k)
termination_by structural n => n

def leaving : Nat → Nat → G (List Stmt)
  | 0, _ => pure []
  | n + 1, d => do
    let s ← get
    let kind ← freq (pure 2) [
      (if s.okBrk then 5 else 0, pure 0), (if s.okCont then 4 else 0, pure 1),
      (if s.self = 0 && s.loop = 0 then 0 else 3, pure 2)]
    let old := s.pin
    match kind with
    | 0 => modify fun s => { s with pin := s.brkPin, okCont := false }
    | 1 => pure ()
    | _ => modify fun s => { s with pin := 0, okCont := false, okBrk := false }
    let ss ← stmts n d (← rand 3)
    let last ← match kind with
      | 0 => do
        modify fun s => { s with brks := s.vars :: s.brks }
        note "break"
        pure Stmt.brk
      | 1 => do
        modify fun s => { s with conts := s.vars :: s.conts }
        note "continue"
        pure Stmt.cont
      | _ => do
        note "return before the end"
        modify fun s => { s with locks := [] }
        finishRet
    modify fun g => { g with pin := old, okBrk := s.okBrk, okCont := s.okCont }
    return ss ++ [last]
termination_by structural n => n

def branches : Nat → Nat → List (G Unit) → Nat → G (List (List Stmt) × List (Array Var))
  | 0, _, _, _ => pure ([], [])
  | _ + 1, _, [], _ => pure ([], [])
  | n + 1, d, pre :: r, leave => do
    let out ← chance leave
    let (ss, v) ← fork (inside do
      pre
      if out then leaving n d else stmts n d (1 + (← rand 3)))
    let (sss, vs) ← branches n d r (if out then 0 else leave)
    return (ss :: sss, if out then vs else v :: vs)
termination_by structural n => n

def genS : Nat → Nat → G (List Stmt)
  | 0, _ => pure []
  | n + 1, d => do
    let s ← get
    let owned (t : Ty) : Bool := glueTy s.glues t
    let deepen := if d = 0 then 0 else 1
    let mvs := s.vars.toList.filter fun v => movable s v && glueTy s.glues v.ty
    let slices := s.vars.toList.filter fun v => readable s v && v.ty matches .slice _ _
    let loopy := if d ≠ 0 && roomFor s 3 then 1 else 0
    let limit := 2 + (← rand 2)
    let count (op : CmpOp) (x : VarId) (i : IntTy) : Expr :=
      match op with
      | .le => .cmp .le (.copy (.var x)) (small i (limit - 1))
      | .ne => .cmp .ne (.copy (.var x)) (small i limit)
      | _ => .cmp .lt (.copy (.var x)) (small i limit)
    let counter : G (VarId × IntTy × Stmt) := do
      let i ← pick [IntTy.u32, .i64, .usize]
      let x ← freshVar
      addVar { id := x, ty := .int i, isMut := true, life := .init, depth := 0, fixed := true }
      return (x, i, .decl x true (.int i) (some (small i 0)))
    let bump (x : VarId) (i : IntTy) : Stmt := .opAssign (.arith .add .chk) (.var x) (small i 1)
    freq (declS (← localTy)) [
      (9, do declS (← localTy)),
      (2, do declS (← scalarTy)),
      (4, wideS),
      (6, declRefS),
      (8, letPatS),
      (3, letWildS),
      (9, orElse (assignS owned) (do declS (← ownedTy))),
      (4, orElse (assignS fun t => !isRefTy t) (declS (.int .u32))),
      (4, orElse opAssignS (declS (.int .u32))),
      (4, dropS),
      (4, orElse swapS (do declS (← ownedTy))),
      (7, orElse callS (do declS (← localTy))),
      (4, do
        let t ← localTy
        let m ← chance 50
        let x ← newLocal t m .blank
        note "let without a value"
        return [.decl x m t none]),
      (3 * deepen, do
        let t ← ownedTy
        let m ← chance 50
        let x ← newLocal t m .blank
        let c ← within "the condition of an if" (genBool 4)
        let both ← chance 55
        let one : G (List Stmt) := do
          modify fun s => { s with locks := [] }
          let v := ((← get).vars.find? fun w => w.id = x).getD default
          assignVarS v
        let (a, va) ← fork (inside do
          let ss ← stmts n 0 (← rand 2)
          let blank := ((← get).vars.find? fun w => w.id = x).any (·.life = .blank)
          if m || blank then return ss ++ (← one) else return ss)
        let (b, vb) ← fork (inside do if both then one else pure [])
        setJoin [va, vb]
        note (if both then "first value on both branches" else "first value on one branch")
        return [.decl x m t none, .ifte c a b]),
      (if mvs.isEmpty then 0 else 5 * deepen, do
        let c ← within "the condition of an if" (genBool 4)
        let s ← get
        let mvs := s.vars.toList.filter fun v => movable s v && glueTy s.glues v.ty
        if mvs.isEmpty then return [.ifte c [← printS] []]
        let v ← pick mvs
        let v0 := s.vars
        use v.id true
        setLife v.id .gone
        setJoin [(← get).vars, v0]
        note "move on one branch only"
        return [.ifte c [.expr (.drop (.move v.id))] []]),
      (8 * deepen, do
        let c ← within "the condition of an if" (genBool 5)
        let two ← chance 60
        let v0 := (← get).vars
        let out := if s.loop > 0 then 35 else 15
        let (sss, vs) ← branches n (d - 1) (if two then [pure (), pure ()] else [pure ()]) out
        setJoin (if two then vs else v0 :: vs)
        note (if two then "if with else" else "if without else")
        return [.ifte c (sss.getD 0 []) (sss.getD 1 [])]),
      (10 * deepen, matchForm n (d - 1)),
      (3 * loopy, do
        let (x, i, dcl) ← counter
        let f ← openLoop limit
        let v0 := (← get).vars
        let base := count (([CmpOp.lt, .le, .ne]).getD (← rand 3) .lt) x i
        let c ← freq (pure base) [
          (4, pure base),
          (3, do
            let e ← within "the condition of a loop" (genBool 4)
            setJoin [(← get).vars, v0]
            note "loop condition with more"
            return .land base e)]
        let v1 := (← get).vars
        let body ← inside (stmts n (d - 1) (1 + (← rand 3)))
        let v2 := (← get).vars
        let (bs, cs) ← closeLoop f
        setJoin (v0 :: v1 :: v2 :: (bs ++ cs))
        note "while"
        return [dcl, .whileS c (bump x i :: body)]),
      (3 * loopy, do
        let (x, i, dcl) ← counter
        let f ← openLoop limit
        let (pre, _) ← fork (inside do
          modify fun s => { s with pin := s.brkPin, okCont := false }
          let ss ← stmts n 0 (← rand 2)
          modify fun s => { s with brks := s.vars :: s.brks, pin := s.loop, okCont := true }
          return ss ++ [.brk])
        let guard : Expr := .cmp (([CmpOp.ge, .eq]).getD (← rand 2) .ge) (.copy (.var x)) (small i limit)
        let body ← inside (stmts n (d - 1) (1 + (← rand 3)))
        let (bs, _) ← closeLoop f
        setJoin bs
        note "loop"
        return [dcl, .loopS ([bump x i, .ifte guard pre []] ++ body)]),
      (3 * loopy, do
        let i ← pick [IntTy.u32, .i64, .usize]
        let lo ← rand 2
        let incl ← chance 40
        let hi ← freq (pure (small i (lo + limit))) [
          (3, pure (small i (lo + limit - (if incl then 1 else 0)))),
          (3, do return band i (← within "the header of a for" (genInt 4 i)) 3)]
        let fixedHi := match hi with
          | .int _ _ => true
          | _ => false
        let f ← openLoop limit
        let v0 := (← get).vars
        let (x, body) ← inside do
          let x ← freshVar
          addVar { id := x, ty := .int i, isMut := false, life := .init, depth := 0, fixed := true,
                   below := if fixedHi then lo + limit else 4 }
          return (x, ← stmts n (d - 1) (1 + (← rand 3)))
        let v2 := (← get).vars
        let (bs, cs) ← closeLoop f
        setJoin (v0 :: v2 :: (bs ++ cs))
        note "for over a range"
        return [.forRange x i (small i lo) hi incl body]),
      (5 * loopy, do
        let t ← freq ownedTy [(8, ownedTy), (1, scalarTy)]
        let k := if sizeTy s.sizes t > 5 then 2 else limit
        let e ← within "the header of a for" (genArrValue 5 t k)
        let f ← openLoop k
        let v0 := (← get).vars
        let (q, body) ← inside do
          let (q, bs) ← irref 4 false t true none
          bindAll bs []
          return (q, ← stmts n (d - 1) (1 + (← rand 3)))
        let v2 := (← get).vars
        let (bs, cs) ← closeLoop f
        setJoin (v0 :: v2 :: (bs ++ cs))
        note (if q.moves then "for over an array, pattern moves" else "for over an array, pattern reads")
        return [.forArr q e body]),
      (if slices.isEmpty then 0 else 6 * loopy, do
        let w ← pick slices
        let f ← openLoop limit
        let v0 := (← get).vars
        use w.id false
        let (x, body) ← inside do
          let x ← freshVar
          addVar { id := x, ty := .int .usize, isMut := false, life := .init, depth := 0,
                   fixed := true, inside? := some w.id }
          return (x, ← stmts n (d - 1) (1 + (← rand 2)))
        let v2 := (← get).vars
        let (bs, cs) ← closeLoop f
        setJoin (v0 :: v2 :: (bs ++ cs))
        note "for over the indices of a slice"
        return [.forRange x .usize (small .usize 0) (.len (.deref (.var w.id))) false body]),
      (2 * deepen, do
        note "block"
        return [.block (← inside (stmts n (d - 1) (1 + (← rand 3))))])]
termination_by structural n => n

def matchForm : Nat → Nat → G (List Stmt)
  | 0, _ => pure []
  | n + 1, d => do
    let s ← get
    let ok (t : Ty) : Bool := match t with
      | .opt _ => true
      | .adt _ => (enumOf s.types t).isSome || (structOf s.types t).isSome
      | _ => false
    let picky (t : Ty) : Bool := (enumOf s.types t).isSome || t matches .opt _
    let mv := s.vars.toList.filter fun v => ok v.ty && movable s v
    let mv := mv ++ mv.filter fun v => picky v.ty
    let rd := spots s (readable s) picky
    let wr := spots s (writable s) picky
    let body (scrut : Place) (mvVar : Option VarId) (t : Ty) (can : Bool) (via : Option Bool)
        (loans : List (VarId × Bool)) : G (List Stmt) := do
      let arms ← armsOf t can via
      let pres := arms.map fun (q, bs) => do
        if q.moves && via.isNone then
          match mvVar with
          | some x =>
            use x true
            setLife x .gone
          | none => pure ()
        bindAll bs loans
      let (sss, vs) ← branches n d pres (if s.loop > 0 then 25 else 10)
      setJoin vs
      for (q, _) in arms do
        if via.isNone && q.moves then
          let ign := match q with
            | .con _ _ ps => ps.any fun p => !p.moves
            | _ => false
          note (if ign then "arm that moves and ignores" else "arm that moves")
        else if via.isNone then note "arm that reads"
        else note "arm through a reference"
      return [.matchS scrut ((arms.map Prod.fst).zip sss)]
    let tmpTy : G Ty := do
      let es := (adts s fun td _ => td.isEnum).map Ty.adt
      freq (pick es) [(6, pick es), (3, do return .opt (← ownedAdt))]
    freq (do
      let t ← tmpTy
      body (.tmp (← lit deep t)) none t true none []) [
      (if mv.isEmpty then 0 else 9, do
        let v ← pick mv
        use v.id false
        note "match on a local"
        body (.var v.id) (some v.id) v.ty true none []),
      (5, do
        let t ← tmpTy
        let e ← within "the header of a match" (genE ef t)
        note "match on a value"
        match e with
        | .move x =>
          setLife x .init
          body (.var x) (some x) t true none []
        | .copy p => body p none t true none []
        | _ => body (.tmp e) none t true none []),
      (if rd.isEmpty then 0 else 4, do
        let sp ← pickSpot rd
        let p ← place leafIdx sp
        use sp.root.id false
        note "match through &"
        if isRefTy sp.root.ty && sp.steps.length = 1 && !isMutRef sp.root.ty then
          body (.var sp.root.id) none sp.ty false (some false) (rootLocks sp.root false)
        else body (.tmp (.ref false p)) none sp.ty false (some false) (rootLocks sp.root false)),
      (if wr.isEmpty then 0 else 5, do
        let sp ← pickSpot wr
        let p ← place leafIdx sp
        use sp.root.id true
        note "match through &mut"
        body (.tmp (.ref true p)) none sp.ty false (some true) (rootLocks sp.root true)),
      (if rd.isEmpty then 0 else 2, do
        let sp ← pickSpot rd
        let p ← place (genIdx 5) sp
        use sp.root.id false
        note "match that reads a place"
        body p none sp.ty false none []),
      (2, do
        match ← within "the header of a match" (partOfTmp picky) with
        | none =>
          let t ← tmpTy
          body (.tmp (← lit deep t)) none t true none []
        | some (p, u) =>
          note "pattern that reads a part of a temporary"
          body p none u false none []),
      (2, do
        let i ← anyInt
        let e ← within "the header of a match" (genInt 4 i)
        note "match on a number"
        body (.tmp e) none (.int i) true none []),
      (1, do
        let e ← within "the header of a match" (genBool 4)
        note "match on a bool"
        body (.tmp e) none .bool true none [])]
termination_by structural n => n

end

def callAll : Nat → G (List Stmt)
  | 0 => pure []
  | j + 1 => do
    let s ← get
    let f := s.sigs.size - 1 - j
    let sg := s.sigs.getD f default
    modify fun s => { s with locks := [] }
    let one : List Stmt ←
      if f = 0 || s.mainCalls.contains f || !canCall s f sg then pure []
      else if sg.ret = .unit then (do return [.expr (← genCall ef f)])
      else (do
        let e ← genCall ef f
        let x ← newLocal sg.ret true .init
        return [.decl x true sg.ret (some e), ← printS])
    return one ++ (← callAll j)

def genFn (i : Nat) (size depth limit : Nat) : G Fn := do
  let sg := (← get).sigs.getD i default
  modify fun s => { s with
    self := i, vars := #[], fresh := 0, loop := 0, pin := 0, brkPin := 0, okBrk := false,
    okCont := false, brks := [], conts := [], mult := 1, cost := 0, limit := limit, locks := [],
    noTemps := false, freed := none, dirty := [] }
  let ps ← sg.params.mapM fun t => do
    let x ← freshVar
    addVar { id := x, ty := t, isMut := false, life := .init, depth := 0,
             below := if t matches .slice _ _ then 1 else 0 }
    return (x, t)
  let pre ← if i = 0 then (do
      let a ← newLocal (.int .u32) true .init
      let z ← rand 4
      let u ← declS (← ownedTy)
      let v ← declS (← pick (← get).pool)
      return [.decl a true (.int .u32) (some (.opaque .u32 z))] ++ u ++ v)
    else pure []
  let lens ← ps.mapM fun (x, t) => do if t matches .slice _ _ then lenS x else pure []
  let ss ← stmts 200 depth size
  modify fun s => { s with limit := s.limit + 300 }
  let ss ← if i = 0 then (do return ss ++ (← callAll (← get).sigs.size)) else pure ss
  modify fun s => { s with locks := [] }
  let last ← if sg.ret = .unit then (do return [← printS]) else (do return [← printS, ← finishRet])
  modify fun s => { s with sigs := s.sigs.modify i ({ · with cost := s.cost + 1 }) }
  return ⟨ps, sg.ret, pre ++ lens.flatten ++ ss ++ last⟩

def genSig (kind : Nat) : G Sig := do
  let t ← ownedTy
  let n ← scalarTy
  let el ← ownedAdt
  let out ← freq (pure (Ty.int .u32)) [(4, pure (.int .u32)), (1, pure (.int .i64)), (2, pure .bool)]
  let extra ← freq (pure []) [(3, pure []), (3, pure [n]), (2, do return [← ownedAdt])]
  match kind with
  | 0 => return ⟨.ref false t :: (if ← chance 40 then [n] else []), out, 0, false⟩
  | 1 => return ⟨t :: extra, ← freq (pure .unit) [(2, pure .unit), (2, pure out), (4, pure t)], 0, false⟩
  | 2 => return ⟨.ref true t :: extra, ← freq (pure .unit) [(5, pure .unit), (2, pure out), (2, ownedTy)], 0, false⟩
  | 3 => return ⟨.int .u32 :: extra, t, 0, false⟩
  | 4 =>
    let arrs := (← get).pool.filterMap fun t => match t with
      | .arr e _ => some e
      | _ => none
    let e ← freq (pure el) [(4, pick arrs), (2, pure (.int .u32))]
    return ⟨[.slice (← chance 40) e, .int .usize], ← pick [out, .unit], 0, false⟩
  | 5 => return ⟨[.ref true t, .ref (← chance 50) t], ← pick [.unit, out], 0, false⟩
  | 6 => return ⟨extra ++ [t, ← ownedTy] ++ extra, ← pick [t, .unit, el], 0, false⟩
  | _ => return ⟨[.int .u32, .bool, .int .i64], out, 0, false⟩

def genProg : G Prog := do
  genTypes
  poolTys
  modify fun s => { s with sigs := #[⟨[], .unit, 0, false⟩] }
  for k in [0, 1, 2, 3, 4, 4] do
    let sg ← genSig k
    modify fun s => { s with sigs := s.sigs.push sg }
  for _ in List.range (← rand 4) do
    let sg ← genSig (← rand 8)
    modify fun s => { s with sigs := s.sigs.push sg }
  let n := (← get).sigs.size
  let fns ← (List.range (n - 1)).mapM fun j => do genFn (n - 1 - j) (1 + (← rand 5)) 2 60
  let m ← genFn 0 (5 + (← rand 12)) 3 700
  return ⟨(← get).types, m :: fns.reverse, 0⟩

def attempt (cfg : Cfg) (seed idx k : Nat) : Prog × Array String :=
  let act : G Prog := do
    let r ← chance cfg.risky
    modify fun s => { s with risky := r }
    genProg
  let (P, s) := act.run { rng := Rng.stream seed idx k, cfg := cfg }
  let P := Tune.rounds 4 s.rng P
  (Tune.hideTraps (if cfg.lostProofs then P else Tune.keepProofs P), s.notes)

def short (P : Prog) : Bool :=
  let o := run Tune.depth P
  match o.fin with
  | .panic _ _ => o.lines.length < 15
  | _ => false

def search (cfg : Cfg) (seed idx : Nat) : Nat → Nat → Prog × Array String
  | 0, k => attempt cfg seed idx k
  | n + 1, k =>
    let r := attempt cfg seed idx k
    if short r.1 then search cfg seed idx n (k + 1) else r

def program (cfg : Cfg) (seed idx : Nat) : Prog × Array String := search cfg seed idx 4 0

end StaveOwn.Gen
