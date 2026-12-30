import Lean
import A64Run.Loop
import A64Run.Emit

set_option autoImplicit false

namespace A64Run

open Lean Meta Elab Command A64

deriving instance ToExpr for Width
deriving instance ToExpr for ShiftKind
deriving instance ToExpr for BitOp
deriving instance ToExpr for Bin
deriving instance ToExpr for E
deriving instance ToExpr for Cmp
deriving instance ToExpr for Cnd
deriving instance ToExpr for Rhs
deriving instance ToExpr for Prog

namespace Check

def rawNats (e : Expr) : Expr :=
  e.replace fun x =>
    if x.isAppOfArity ``OfNat.ofNat 3 && (x.getArg! 0).isConstOf ``Nat then some (x.getArg! 1) else none

unsafe def evalFnImpl (n : Name) : MetaM Fn := evalConst Fn n

@[implemented_by evalFnImpl] opaque evalFn (n : Name) : MetaM Fn

def hexName (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

structure Ctx where
  f : Name
  u : Fn
  progs : Array Prog
  total : Bool
  zone : Bool
  groups : List (List Nat)
  C : Expr

namespace Ctx

def fn (c : Ctx) (h : Nat) : Name :=
  if h == 0 then (if c.zone then c.f ++ `start else c.f)
  else .str c.f ("L" ++ hexName (4 * (c.u.heads[h]!).pc))

def sub (c : Ctx) (s : String) : Name := .str c.f s
def unitE (c : Ctx) : Expr := mkConst (c.sub "unit")
def progsE (c : Ctx) : Expr := mkConst (c.sub "progs")
def params (c : Ctx) (h : Nat) : List Width := (c.u.heads[h]!).params
def rwE (c : Ctx) : Expr := toExpr c.u.sig.ret

def recursive (c : Ctx) (h : Nat) : Bool :=
  c.groups.any fun g => g.contains h && (g.length > 1 || ((Plan.jumps c.progs[h]!).map (·.1)).contains h)

end Ctx

def bitsE (w : Expr) : Expr := mkApp (mkConst ``Width.bits) w
def bvE (w : Expr) : Expr := mkApp (mkConst ``BitVec) (bitsE w)
def optE (t : Expr) : Expr := mkApp (mkConst ``Option [.zero]) t
def memE : Expr := mkConst ``Mem

def valsE (ws : List Width) (xs : Array Expr) : Expr :=
  let val := mkConst ``Val
  (ws.zip xs.toList).foldr (fun (w, x) acc =>
    mkApp3 (mkConst ``List.cons [.zero]) val (mkApp (mkConst (if w == .w then ``Val.w else ``Val.x)) x) acc)
    (mkApp (mkConst ``List.nil [.zero]) val)

structure Side where
  total : Bool
  rw : Expr
  C : Expr
  F : Expr
  fixed : Nat → List (Expr × Expr) := fun _ => []

def eqE (α a b : Expr) : Expr := mkApp3 (mkConst ``Eq [.succ .zero]) α a b

def allEq : List (Expr × Expr × Expr) → Expr
  | [] => mkConst ``True
  | (α, a, b) :: l => mkApp2 (mkConst ``And) (eqE α a b) (allEq l)

def allRefl : List (Expr × Expr) → Expr
  | [] => mkConst ``True.intro
  | (α, a) :: l => mkApp4 (mkConst ``And.intro) (eqE α a a) (allEq (l.map fun (α, a) => (α, a, a)))
      (mkApp2 (mkConst ``Eq.refl [.succ .zero]) α a) (allRefl l)

def Side.pre (s : Side) (n ρ m : Expr) : Array Expr :=
  if s.total then #[s.rw, s.C, s.F, n, ρ] else #[s.rw, s.C, s.F, n, ρ, m]

def Side.pick (s : Side) (a b : Name) : Expr := mkConst (if s.total then a else b)

def setE (ρ : Expr) (n : Nat) (w v : Expr) : Expr :=
  mkApp3 (mkConst ``Env.set) ρ (mkRawNatLit n) (mkApp2 (mkConst ``Val.mk) w v)

def evE (ρ e w : Expr) : Expr := mkApp3 (mkConst ``E.ev) ρ e w

def argsE (ρ as : Expr) : Expr := mkApp2 (mkConst ``argVals) ρ as

def reflE (α x : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) α x

def onTopE (α x : Expr) : Expr := mkApp2 (mkConst ``onTop [.succ .zero]) α x

partial def build (s : Side) (t p : Expr) (n : Nat) (ρ m : Expr) : MetaM Expr := do
  let fn := p.getAppFn.constName!
  let a := p.getAppArgs
  let pre := s.pre (mkRawNatLit n) ρ m
  let resT := if s.total then bvE s.rw else optE (bvE s.rw)
  let under (w b : Expr) (k : Expr) : MetaM (Expr × Expr) := do
    match b with
    | .lam nm _ body _ =>
      withLocalDeclD nm (bvE w) fun v => do
        let q ← build s (body.instantiate1 v) k (n + 1) (setE ρ n w v) m
        return (b, ← mkLambdaFVars #[v] q)
    | _ => throwError "lift_check: a function was expected in {b}"
  if fn == ``Prog.ret then
    if s.total then return mkAppN (mkConst ``pt_ret) (pre ++ #[a[0]!, t, reflE (bvE s.rw) t])
    unless t.isAppOfArity ``Option.some 2 do throwError "lift_check: a result was expected in {t}"
    let x := t.appArg!
    return mkAppN (mkConst ``pf_ret) (pre ++ #[a[0]!, x, reflE (bvE s.rw) x])
  else if fn == ``Prog.jump then
    let .lit (.natVal h) := a[0]! | throwError "lift_check: no block number in {p}"
    let q := match s.fixed h with
      | [] => reflE resT t
      | l => mkApp4 (mkConst ``only_self) (bvE s.rw) (allEq (l.map fun (α, a) => (α, a, a))) t (allRefl l)
    return mkAppN (s.pick ``pt_jump ``pf_jump) (pre ++ #[a[0]!, a[1]!, t, q])
  else if fn == ``Prog.ite then
    let c := t.getAppArgs
    unless t.isAppOfArity ``ite 5 && c[1]!.isAppOfArity ``Eq 3 do throwError "lift_check: a condition was expected in {t}"
    let b := c[1]!.appFn!.appArg!
    let x ← build s c[3]! a[1]! n ρ m
    let y ← build s c[4]! a[2]! n ρ m
    return mkAppN (s.pick ``pt_ite ``pf_ite) (pre ++ #[a[0]!, a[1]!, a[2]!, b, c[3]!, c[4]!, reflE (mkConst ``Bool) b, x, y])
  else if fn == ``Prog.bind then
    let w := a[0]!
    match t with
    | .letE nm ty e b _ =>
      if nm.eraseMacroScopes == Name.mkSimple s!"v{n}" then
        let (lam, q) ← under w (.lam nm ty b .default) a[2]!
        return mkAppN (s.pick ``pt_let ``pf_let) (pre ++ #[w, a[1]!, a[2]!, lam, e, reflE (bvE w) e, q])
    | _ => pure ()
    let q ← build s t a[2]! (n + 1) (setE ρ n w (mkApp3 (mkConst ``Rhs.ev) ρ a[1]! w)) m
    return mkAppN (s.pick ``pt_in ``pf_in) (pre ++ #[w, a[1]!, a[2]!, t, q])
  else if fn == ``Prog.callT then
    let w := a[0]!
    match t with
    | .letE nm ty e b _ =>
      if nm.eraseMacroScopes == Name.mkSimple s!"v{n}" then
        let (lam, q) ← under w (.lam nm ty b .default) a[3]!
        return mkAppN (s.pick ``pt_callT ``pf_callT) (pre ++ #[w, a[1]!, a[2]!, a[3]!, lam, e, reflE (bvE w) e, q])
    | _ => pure ()
    let (_, q) ← under w (.lam `v (bvE w) t .default) a[3]!
    return mkAppN (s.pick ``pt_callT_in ``pf_callT_in) (pre ++ #[w, a[1]!, a[2]!, a[3]!, t, q])
  else
    unless t.isAppOfArity ``Bind.bind 6 do throwError "lift_check: a bind was expected in {t}"
    let x := t.getArg! 4
    let b := t.getArg! 5
    if fn == ``Prog.callP then
      let w := a[0]!
      let (lam, q) ← under w b a[3]!
      return mkAppN (mkConst ``pf_callP) (pre ++ #[w, a[1]!, a[2]!, a[3]!, x, lam, reflE (optE (bvE w)) x, q])
    else if fn == ``Prog.load then
      let w := a[0]!
      let (lam, q) ← under w b a[2]!
      return mkAppN (mkConst ``pf_load) (pre ++ #[w, a[1]!, a[2]!, x, lam, reflE (optE (bvE w)) x, q])
    else if fn == ``Prog.store then
      let .lam nm _ body _ := b | throwError "lift_check: a function was expected in {b}"
      let q ← withLocalDeclD nm memE fun m' => do
        let q ← build s (body.instantiate1 m') a[4]! n ρ m'
        mkLambdaFVars #[m'] q
      return mkAppN (mkConst ``pf_store) (pre ++ #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, x, b, reflE (optE memE) x, q])
    else if fn == ``Prog.loadN then
      let w := mkConst ``Width.w
      let (lam, q) ← under w b a[2]!
      return mkAppN (mkConst ``pf_loadN) (pre ++ #[a[0]!, a[1]!, a[2]!, x, lam, reflE (optE (bvE w)) x, q])
    else if fn == ``Prog.storeN then
      let .lam nm _ body _ := b | throwError "lift_check: a function was expected in {b}"
      let q ← withLocalDeclD nm memE fun m' => do
        let q ← build s (body.instantiate1 m') a[4]! n ρ m'
        mkLambdaFVars #[m'] q
      return mkAppN (mkConst ``pf_storeN) (pre ++ #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, x, b, reflE (optE memE) x, q])
    else throwError "lift_check: unknown program {fn}"

def addThm (n : Name) (type value : Expr) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  if type.hasMVar || value.hasMVar then throwError "lift_check: open term in {n}"
  addDecl (.thmDecl { name := n, levelParams := [], type, value })

def boolE (b e : Expr) : Expr := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) b e

def yesE : Expr := reflE (mkConst ``Bool) (mkConst ``Bool.true)

def addDef (n : Name) (type value : Expr) : MetaM Unit := do
  addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })

def withParams {α : Type} (ws : List Width) (k : Array Expr → MetaM α) : MetaM α := do
  let rec go : List Width → Nat → Array Expr → MetaM α
    | [], _, acc => k acc
    | w :: t, i, acc => withLocalDeclD (Name.mkSimple s!"a{i}") (mkApp (mkConst ``BitVec) (mkRawNatLit (if w == .w then 32 else 64)))
        fun x => go t (i + 1) (acc.push x)
  go ws 0 #[]

variable (c : Ctx)

def runE (F : Expr) (h : Nat) (vals m : Expr) (n : Nat) : Expr :=
  mkAppN (mkConst ``Prog.run) #[c.rwE, c.C, F, mkConst (c.sub s!"prog{h}"), mkRawNatLit n, mkApp (mkConst ``envOf) vals, m]

def eqProof (F blocks t : Expr) (h : Nat) (vals m : Expr) (fixed : Nat → List (Expr × Expr) := fun _ => []) : MetaM Expr := do
  let n := (c.params h).length
  let p := rawNats (toExpr c.progs[h]!)
  let ρ := mkApp (mkConst ``envOf) vals
  if c.total then
    let q ← build ⟨true, c.rwE, c.C, blocks, fun _ => []⟩ t p n ρ m
    let ht := reflE (mkConst ``Bool) (mkConst ``Bool.true)
    return mkAppN (mkConst ``pt_total) #[c.rwE, c.C, blocks, p, ht, mkRawNatLit n, ρ, m, t, q]
  else
    build ⟨false, c.rwE, c.C, F, fixed⟩ t p n ρ m

def totalF (blocks : Expr) : Expr :=
  .lam `h (mkConst ``Nat) (.lam `as (mkApp (mkConst ``List [.zero]) (mkConst ``Val)) (.lam `m memE
    (mkApp2 (mkConst ``Option.some [.zero]) (bvE c.rwE) (mkApp2 blocks (.bvar 2) (.bvar 1))) .default) .default) .default

def realize (n : Name) : MetaM Unit := do
  unless (← getEnv).contains n do executeReservedNameAction n

def bodyText (h : Nat) (args : Array Expr) : MetaM Expr := do
  let n := c.fn h
  if c.recursive h then
    realize (n ++ `eq_def)
    let t ← instantiateForall (← getConstInfo (n ++ `eq_def)).type args
    let some (_, _, r) := t.eq? | throwError "lift_check: no equation for {n}"
    return r
  else
    let some v := (← getConstInfo n).value? | throwError "lift_check: no value for {n}"
    return v.beta args

def fArgs (xs : Array Expr) (m : Expr) : Array Expr := if c.zone then xs.push m else xs

def eqThm (F blocks : Expr) (h : Nat) : MetaM Unit :=
  withParams (c.params h) fun xs => withLocalDeclD `m memE fun m => do
    let args := fArgs c xs m
    let vals := valsE (c.params h) xs
    let t ← bodyText c h args
    let rhs := runE c F h vals m (c.params h).length
    let resT := optE (bvE c.rwE)
    let fE := mkAppN (mkConst (c.fn h)) args
    let q ← eqProof c F blocks t h vals m
    if c.recursive h then
      let e := mkAppN (mkConst (c.fn h ++ `eq_def)) args
      let type := mkApp3 (mkConst ``Eq [.succ .zero]) resT fE rhs
      let val := mkAppN (mkConst ``Eq.trans [.succ .zero]) #[resT, fE, t, rhs, e, q]
      addThm (c.sub s!"eq{h}") (← mkForallFVars (xs.push m) type) (← mkLambdaFVars (xs.push m) val)
    else
      let lhs := if c.total then mkApp2 (mkConst ``Option.some [.zero]) (bvE c.rwE) fE else fE
      let type := mkApp3 (mkConst ``Eq [.succ .zero]) resT lhs rhs
      addThm (c.sub s!"eq{h}") (← mkForallFVars (xs.push m) type) (← mkLambdaFVars (xs.push m) q)

def endsE (h vals m r : Expr) : Expr :=
  mkAppN (mkConst ``Ends) #[c.unitE, c.progsE, c.C, h, vals, m, r]

def targets (h : Nat) : List Nat := ((Plan.jumps c.progs[h]!).map (·.1)).eraseDups

def allIn (F : Expr) (hs : List (Nat × Expr)) : Expr :=
  let P := mkAppN (mkConst ``EndsAt) #[c.unitE, c.progsE, c.C, F]
  let nat := mkConst ``Nat
  let lst := hs.foldr (fun (h, _) acc => mkApp3 (mkConst ``List.cons [.zero]) nat (mkRawNatLit h) acc) (mkApp (mkConst ``List.nil [.zero]) nat)
  let rec go : List (Nat × Expr) → Expr → Expr
    | [], _ => mkConst ``True.intro
    | (h, q) :: t, l =>
      let l' := l.appArg!
      mkApp4 (mkConst ``And.intro) (mkApp P (mkRawNatLit h)) (mkApp2 (mkConst ``AllIn) P l') q (go t l')
  go hs lst

def natList (hs : List Nat) : Expr :=
  let nat := mkConst ``Nat
  hs.foldr (fun h acc => mkApp3 (mkConst ``List.cons [.zero]) nat (mkRawNatLit h) acc) (mkApp (mkConst ``List.nil [.zero]) nat)

def conj (P : Expr) (nm : Nat → Name) : List Nat → Expr
  | [] => mkConst ``True.intro
  | h :: t => mkApp4 (mkConst ``And.intro) (mkApp P (mkRawNatLit h)) (mkApp2 (mkConst ``AllIn) P (natList t)) (mkConst (nm h)) (conj P nm t)

def stepE (F : Expr) (h : Nat) (vals m r x : Expr) (js : List (Nat × Expr)) (hx hr : Expr) : Expr :=
  mkAppN (mkConst ``ends_step) #[c.unitE, c.progsE, c.C, F, mkRawNatLit h, vals, m, r, x, mkConst (c.sub "checked"),
    natList (js.map (·.1)), reflE (mkConst ``Bool) (mkConst ``Bool.true), allIn c F js, hx, hr]

def endsType (F : Expr) (h : Nat) (k : Array Expr → Expr → Expr → Expr → MetaM Expr) : MetaM (Expr × Expr) :=
  withParams (c.params h) fun xs => withLocalDeclD `m memE fun m => withLocalDeclD `r (bvE c.rwE) fun r => do
    let vals := valsE (c.params h) xs
    let some' := mkApp2 (mkConst ``Option.some [.zero]) (bvE c.rwE) r
    let hyp := mkApp3 (mkConst ``Eq [.succ .zero]) (optE (bvE c.rwE)) (mkApp3 F (mkRawNatLit h) vals m) some'
    withLocalDeclD `e hyp fun e => do
      let all := xs ++ #[m, r, e]
      let v ← k xs m r e
      return (← mkForallFVars all (endsE c (mkRawNatLit h) vals m r), ← mkLambdaFVars all v)

def endsPlain (F : Expr) (h : Nat) : MetaM Unit := do
  let (t, v) ← endsType c F h fun xs m r e => do
    let vals := valsE (c.params h) xs
    let x := (mkApp3 F (mkRawNatLit h) vals m).headBeta
    let js := (targets c h).map fun j => (j, mkConst (c.sub s!"ends{j}"))
    return stepE c F h vals m r x js (mkAppN (mkConst (c.sub s!"eq{h}")) (xs.push m)) e
  addThm (c.sub s!"ends{h}") t v

def merge (perm : Array (Option Nat)) (fx ys : Array Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut k := 0
  for p in perm do
    match p with
    | some i => out := out.push fx[i]!
    | none =>
      out := out.push ys[k]!
      k := k + 1
  return out

def varying (perm : Array (Option Nat)) (xs : Array Expr) : Array Expr :=
  ((perm.zip xs).filter (·.1.isNone)).map (·.2)

def pinned (perm : Array (Option Nat)) (fx xs : Array Expr) : List (Expr × Expr) :=
  ((perm.zip xs).filterMap fun (p, x) => p.map fun i => (x, fx[i]!)).toList

def withFixed {α : Type} (n : Nat) (t : Expr) (k : Array Expr → Expr → MetaM α) (acc : Array Expr := #[]) : MetaM α :=
  match n with
  | 0 => k acc t
  | n + 1 => do
    let .forallE nm ty b _ := t | throwError "lift_check: unexpected fixed parameters"
    withLocalDeclD nm ty fun x => withFixed n (b.instantiate1 x) k (acc.push x)

def unpin (goal : Array Expr → Expr) (xs ys : Array Expr) (α : Array Expr) (eqs prf : Expr) : MetaM Expr := do
  let mut cur := xs
  let mut e := eqs
  let mut steps : List (Expr × Expr × Expr × Expr × Expr) := []
  for i in [0:xs.size] do
    if xs[i]! != ys[i]! then
      let ty := α[i]!
      let motive ← withLocalDeclD `z ty fun z => mkLambdaFVars #[z] (goal (cur.set! i z))
      let et ← inferType e
      let a := et.getAppArgs
      steps := (ty, motive, ys[i]!, xs[i]!, mkApp3 (mkConst ``And.left) a[0]! a[1]! e) :: steps
      e := mkApp3 (mkConst ``And.right) a[0]! a[1]! e
      cur := cur.set! i ys[i]!
  let mut q := prf
  for (ty, motive, y, x, eq) in steps do
    q := mkApp6 (mkConst ``Eq.subst [.succ .zero]) ty motive y x (mkApp4 (mkConst ``Eq.symm [.succ .zero]) ty x y eq) q
  return q

def endsRec (F : Expr) (g : List Nat) : MetaM Unit := do
  let some info := Lean.Elab.PartialFixpoint.eqnInfoExt.find? (← getEnv) (c.fn g.head!) | throwError "lift_check: {c.fn g.head!} has no equations"
  let names := info.declNames.toList
  let hs ← names.mapM fun n => do
    let some h := (List.range c.progs.size).find? (fun h => c.fn h == n) | throwError "lift_check: unknown block {n}"
    return h
  let nf := info.fixedParamPerms.numFixed
  let perm (h : Nat) : Array (Option Nat) := info.fixedParamPerms.perms[(hs.findIdx? (· == h)).getD 0]!
  let thmN := names.head! ++ (if names.length > 1 then `mutual_partial_correctness else `partial_correctness)
  realize thmN
  let some fv := (← getConstInfo (c.sub "blocks")).value? | throwError "lift_check: no blocks"
  let split (h : Nat) (args : Array Expr) : Array Expr × Expr → Array Expr × Expr := fun (_, m) =>
    let n := (c.params h).length
    (args.extract 0 n, if c.zone then args[n]! else m)
  let (whole, wty, fnBinders) ← withFixed nf (← getConstInfo thmN).type fun fx _ => do
    let motives ← hs.toArray.mapM fun h =>
      withParams (c.params h) fun xs => withLocalDeclD `m memE fun m => withLocalDeclD `r (bvE c.rwE) fun r => do
        let args := fArgs c xs m
        let ys := varying (perm h) args
        let full := merge (perm h) fx ys
        let (xs', m') := split h full (xs, m)
        let e := endsE c (mkRawNatLit h) (valsE (c.params h) xs') m' r
        if c.zone then mkLambdaFVars (ys.push r) e
        else mkLambdaFVars (ys.push r) (← mkForallFVars #[m] e)
    let start := mkAppN (mkAppN (mkConst thmN) fx) motives
    let mut cur := start
    let mut ty ← inferType start
    for _ in hs do
      let .forallE _ hyp rest _ := ty | throwError "lift_check: unexpected form of {thmN}"
      let q ← forallTelescope hyp fun all tgt => do
        let ys := if c.zone then all else all.pop
        let tgt := tgt.headBeta
        let some e := tgt.find? (·.isAppOfArity ``Ends 7) | throwError "lift_check: no goal in {tgt}"
        let .lit (.natVal h) := e.getArg! 3 | throwError "lift_check: no block number in {tgt}"
        let mut fns : List (Name × Expr) := []
        let mut ihs : List (Name × Expr) := []
        for y in ys.pop do
          let yt ← inferType y
          if ← isProp yt then
            let some (n, _) := fns.find? fun (_, f) => yt.containsFVar f.fvarId! | throwError "lift_check: hypothesis {yt}"
            ihs := (n, y) :: ihs
          else
            let un := (← y.fvarId!.getUserName).eraseMacroScopes
            if let some n := names.find? fun n => n == un || n.getString! == un.toString then
              if fns.all (·.1 != n) && (yt.isForall || yt.isAppOf ``Option) && yt != memE then fns := (n, y) :: fns
        let F' := fv.replace fun x =>
          if x.isApp || x.isConst then
            match x.getAppFn with
            | .const n _ =>
              match fns.find? (·.1 == n) with
              | some (_, f) =>
                let args := x.getAppArgs
                match hs.find? (fun h => c.fn h == n) with
                | some j =>
                  if args.size == (perm j).size then
                    let y := mkAppN f (varying (perm j) args)
                    let ps := pinned (perm j) fx args
                    let ts := (c.params j).toArray.map (fun w => bvE (toExpr w)) ++ (if c.zone then #[memE] else #[])
                    let tsf := ((perm j).zip ts).filterMap fun (p, t) => p.map fun _ => t
                    if ps.isEmpty then some y
                    else some (mkApp3 (mkConst ``only) (bvE c.rwE) (allEq ((tsf.toList.zip ps).map fun (t, a, b) => (t, a, b))) y)
                  else none
                | none => none
              | none => none
            | _ => none
          else none
        let heq := ys.back!
        let r := ys[ys.size - 2]!
        let nv := ((perm h).filter (·.isNone)).size
        let vs := ys.extract (ys.size - 2 - nv) (ys.size - 2)
        let (xs, m) := split h (merge (perm h) fx vs) (#[], all.back!)
        let some (_, text, _) := (← inferType heq).eq? | throwError "lift_check: no equation"
        let vals := valsE (c.params h) xs
        let js ← (targets c h).mapM fun j => do
          match ihs.find? (·.1 == c.fn j) with
          | some (_, ih) =>
            let (_, v) ← endsType c F' j fun xs m r e => do
              let args := fArgs c xs m
              let use (e : Expr) : Expr :=
                if c.zone then mkAppN ih ((varying (perm j) args) ++ #[r, e]) else mkAppN ih ((varying (perm j) args) ++ #[r, e, m])
              if (perm j).all (·.isNone) then return use e
              let et := ((mkApp3 F' (mkRawNatLit j) (valsE (c.params j) xs) m)).headBeta
              let ts := (c.params j).toArray.map (fun w => bvE (toExpr w)) ++ (if c.zone then #[memE] else #[])
              let tsf := (((perm j).zip ts).filterMap fun (p, t) => p.map fun _ => t).toList
              let some (_, f) := fns.find? (·.1 == c.fn j) | throwError "lift_check: no function for {c.fn j} in {et}"
              let y := mkAppN f (varying (perm j) args)
              let p := allEq ((tsf.zip (pinned (perm j) fx args)).map fun (t, a, b) => (t, a, b))
              let some' := mkApp2 (mkConst ``Option.some [.zero]) (bvE c.rwE) r
              let q := mkAppN (mkConst ``only_some) #[bvE c.rwE, p, y, r, e]
              let hy := eqE (optE (bvE c.rwE)) y some'
              let l := mkApp3 (mkConst ``And.left) p hy q
              let hr := mkApp3 (mkConst ``And.right) p hy q
              let goal (a : Array Expr) : Expr :=
                let (xs, m) := split j a (xs, m)
                endsE c (mkRawNatLit j) (valsE (c.params j) xs) m r
              unpin goal args (merge (perm j) fx (varying (perm j) args)) ts l (use hr)
            return (j, v)
          | none => return (j, mkConst (c.sub s!"ends{j}"))
        let fixed (j : Nat) : List (Expr × Expr) :=
          if (fns.any (·.1 == c.fn j)) then
            let ts := (c.params j).toArray.map (fun w => bvE (toExpr w)) ++ (if c.zone then #[memE] else #[])
            (((perm j).zip ts).filterMap fun (p, t) => p.map fun i => (t, fx[i]!)).toList
          else []
        let hx ← eqProof c F' F' text h vals m fixed
        mkLambdaFVars all (stepE c F' h vals m r text js hx heq)
      cur := mkApp cur q
      ty := rest
    return (← mkLambdaFVars fx cur, ← mkLambdaFVars fx ty, fx.size)
  let mut i := 0
  for h in hs do
    let (t, v) ← endsType c F h fun xs m r hr => do
      let args := fArgs c xs m
      let mut fa : Array Expr := Array.replicate fnBinders (mkRawNatLit 0)
      for (p, x) in (perm h).zip args do
        if let some k := p then fa := fa.set! k x
      let mut e := whole.beta fa
      let mut t := wty.beta fa
      for _ in [0:i] do
        let a := t.getAppArgs
        e := mkApp3 (mkConst ``And.right) a[0]! a[1]! e
        t := a[1]!
      if i + 1 < hs.length then
        let a := t.getAppArgs
        e := mkApp3 (mkConst ``And.left) a[0]! a[1]! e
      let ys := varying (perm h) args
      if c.zone then return mkAppN e (ys ++ #[r, hr]) else return mkAppN e (ys ++ #[r, hr, m])
    addThm (c.sub s!"ends{h}") t v
    i := i + 1

def allOf (P : Expr) (nm : String) : Expr := conj P (fun h => c.sub s!"{nm}{h}") (List.range c.u.heads.length)

def natCases (R : Expr) (g : Expr) (arms : List Expr) (last : Expr) : Expr :=
  let nat := mkConst ``Nat
  match arms with
  | [] => last
  | a :: rest =>
    mkApp4 (mkConst ``Nat.rec [.succ .zero]) (.lam `_x nat R .default) a
      (.lam `k nat (.lam `_ih R (natCases R (.bvar 1) rest last) .default) .default) g

def argCases (R dflt : Expr) : List Width → Expr → (Array Expr → Expr) → Array Expr → MetaM Expr
  | [], _, k, xs => pure (k xs)
  | w :: ws, as, k, xs => do
    let val := mkConst ``Val
    let listVal := mkApp (mkConst ``List [.zero]) val
    withLocalDeclD `head val fun hd => withLocalDeclD `tail listVal fun tl => withLocalDeclD `ih R fun ih =>
      withLocalDeclD `v (bvE (toExpr w)) fun v => do
        let rest ← argCases R dflt ws tl k (xs.push v)
        let good ← mkLambdaFVars #[v] rest
        let badW := .lam `v (bvE (toExpr (if w == .w then Width.x else .w))) dflt .default
        let inner := mkApp4 (mkConst ``Val.rec [.succ .zero]) (.lam `_x val R .default)
          (if w == .w then good else badW) (if w == .w then badW else good) hd
        let step ← mkLambdaFVars #[hd, tl, ih] inner
        return mkApp5 (mkConst ``List.rec [.succ .zero, .zero]) val (.lam `_x listVal R .default) dflt step as

def addBlocks (f : Name) (u : Fn) (fn : Nat → Name) (total zone : Bool) : MetaM Unit := do
  let rw := toExpr u.sig.ret
  let R := if total then bvE rw else optE (bvE rw)
  let dflt := if total then mkApp2 (mkConst ``BitVec.ofNat) (bitsE rw) (mkRawNatLit 0) else mkApp (mkConst ``Option.none [.zero]) (bvE rw)
  let listVal := mkApp (mkConst ``List [.zero]) (mkConst ``Val)
  withLocalDeclD `h (mkConst ``Nat) fun h => withLocalDeclD `as listVal fun as => withLocalDeclD `m memE fun m => do
    let arms ← (List.range u.heads.length).mapM fun i =>
      argCases R dflt (u.heads[i]!).params as (fun xs => mkAppN (mkConst (fn i)) (if zone then xs.push m else xs)) #[]
    let v := natCases R h arms dflt
    let xs := if total then #[h, as] else #[h, as, m]
    let ty := if total then .forallE `h (mkConst ``Nat) (.forallE `as listVal (bvE rw) .default) .default else mkApp (mkConst ``Blocks) rw
    addDef (.str f "blocks") ty (← mkLambdaFVars xs v)

def addCalls (f : Name) (u : Fn) (gs : List Name) : MetaM Unit := do
  let width := mkConst ``Width
  let listVal := mkApp (mkConst ``List [.zero]) (mkConst ``Val)
  let side (total : Bool) : MetaM Expr :=
    withLocalDeclD `w width fun w => withLocalDeclD `g (mkConst ``Nat) fun g => withLocalDeclD `as listVal fun as => do
      let res (e : Expr) : Expr := if total then bvE e else optE (bvE e)
      let motive ← mkLambdaFVars #[w] (res w)
      let one (x : Width) : MetaM Expr := do
        let R := res (toExpr x)
        let none_ := if total then mkApp2 (mkConst ``BitVec.ofNat) (bitsE (toExpr x)) (mkRawNatLit 0) else mkApp (mkConst ``Option.none [.zero]) (bvE (toExpr x))
        let dflt := if total then mkApp3 (mkConst ``fopT) (toExpr x) g as else none_
        let arms ← (u.callees.zip gs).mapM fun (c, n) =>
          if c.total == total && c.sig.ret == x then argCases R none_ c.sig.args as (fun xs => mkAppN (mkConst n) xs) #[] else pure none_
        return natCases R g arms dflt
      mkLambdaFVars #[w, g, as] (mkApp4 (mkConst ``Width.rec [.succ .zero]) motive (← one .w) (← one .x) w)
  addDef (.str f "calls") (mkConst ``Calls) (mkApp2 (mkConst ``Calls.mk) (← side true) (← side false))

def mkCtx (f : Name) (gs : List Name) : MetaM Ctx := do
  let u ← evalFn (.str f "unit")
  let progs := ((List.range u.heads.length).map fun h => match u.block h with
    | .ok p => p
    | .error _ => .ret (.lit 0)).toArray
  let zone := u.size != 0
  let total := !((← getConstInfo f).type.getForallBody.isAppOf ``Option)
  let c : Ctx := { f, u, progs, total, zone, groups := Emit.groups progs.toList
                   C := if gs.isEmpty then mkConst ``noCalls else mkConst (.str f "calls") }
  addBlocks f u c.fn total zone
  unless gs.isEmpty do addCalls f u gs
  return c

def run (f : Name) (gs : List Name) : MetaM Unit := do
  let c ← mkCtx f gs
  let progT := mkConst ``Prog
  for h in [0:c.progs.size] do
    addDef (c.sub s!"prog{h}") progT (rawNats (toExpr c.progs[h]!))
  let lst := (List.range c.progs.size).foldr (fun h acc => mkApp3 (mkConst ``List.cons [.zero]) progT (mkConst (c.sub s!"prog{h}")) acc)
    (mkApp (mkConst ``List.nil [.zero]) progT)
  addDef (c.sub "progs") (mkApp (mkConst ``List [.zero]) progT) lst
  let bool := mkConst ``Bool
  let tt := mkConst ``Bool.true
  let H := mkApp2 (mkConst ``HeadAt) c.unitE c.progsE
  for h in [0:c.progs.size] do
    addThm (c.sub s!"head{h}") (mkApp H (mkRawNatLit h)) (reflE bool tt)
  addThm (c.sub "checked") (mkApp3 (mkConst ``Eq [.succ .zero]) bool (mkApp2 (mkConst ``Fn.check) c.unitE c.progsE) tt)
    (mkApp4 (mkConst ``check_of) c.unitE c.progsE (reflE bool tt) (allOf c H "head"))
  let blocks := mkConst (c.sub "blocks")
  let F := if c.total then totalF c blocks else blocks
  for h in [0:c.progs.size] do
    eqThm c F blocks h
  for g in c.groups do
    if g.any c.recursive then endsRec c F g else for h in g do endsPlain c F h
  let base := #[c.unitE, c.progsE, c.C, F]
  let P := mkAppN (mkConst ``EqAt) base
  addThm (c.sub "eqs") (mkAppN (mkConst ``Eqs) base) (mkAppN (mkConst ``eqs_of) (base.push (allOf c P "eq")))
  let P := mkAppN (mkConst ``EndsAt) base
  addThm (c.sub "least") (mkAppN (mkConst ``Least) base) (mkAppN (mkConst ``least_of) (base.push (allOf c P "ends")))

end Check

syntax "lift_check " ident ident* : command

elab_rules : command
  | `(lift_check $f:ident $gs:ident*) => do
    let n := f.getId
    liftTermElabM <| Check.run n (gs.toList.map (·.getId))
    let sub (s : String) : Ident := mkIdent (.str n s)
    let u ← liftTermElabM <| Check.evalFn (.str n "unit")
    let total := !((← getConstInfo (.str n "blocks")).type.isAppOf ``Blocks)
    let den ← if total then `(fun as => some ($(sub "blocks") 0 as)) else `(fun as => $(sub "blocks") 0 as noMem)
    let mut cs : Array Ident := #[]
    let mut hs : Array Ident := #[]
    for i in [0:gs.size] do
      cs := cs.push (mkIdent (Name.mkSimple s!"c{i}"))
      hs := hs.push (mkIdent (Name.mkSimple s!"h{i}"))
    let flt ← `(floatOk_of (by kernel_exact fop_refl .w) (by kernel_exact fop_refl .x))
    let ds := (Array.range u.data.length).map fun i => mkIdent (Name.mkSimple s!"d{i}")
    let prf ← if gs.size == 0 then
        if ds.isEmpty then
          `(fun h => meets_ok $(sub "checked") $(sub "eqs") $(sub "least") ⟨_, h, holds_nil⟩ (callees_of trivial) $flt)
        else
          `(fun ⟨$ds,*, h, hd⟩ => meets_ok $(sub "checked") $(sub "eqs") $(sub "least") ⟨_, h, hd⟩ (callees_of trivial) $flt)
      else do
        let mut parts ← `(trivial)
        for i in [0:gs.size] do
          let j := gs.size - 1 - i
          let g := mkIdent (.str (gs[j]!).getId "meets")
          let some c := u.callees[j]? | throwError "lift_check: missing callee"
          let xs := (Array.range c.sig.args.length).map fun k => mkIdent (Name.mkSimple s!"x{k}")
          let ts ← c.sig.args.toArray.mapM fun w => if w == .w then `(BitVec 32) else `(BitVec 64)
          let r ← if c.sig.ret == .w then `(BitVec 32) else `(BitVec 64)
          let call ← `($(gs[j]!) $xs*)
          let res ← if c.total then `(some $call) else pure call
          let refl ← `(@Eq.refl (Option $r) $res)
          let all ← (xs.zip ts).foldrM (fun (x, t) acc => `(fun ($x : $t) => $acc)) refl
          parts ← `(And.intro (Meets.congr ($g $(hs[j]!)) (by kernel_exact $all)) $parts)
        if ds.isEmpty then
          `(fun ⟨$cs,*, h, $hs,*⟩ => meets_ok $(sub "checked") $(sub "eqs") $(sub "least") ⟨_, h, holds_nil⟩ (callees_of $parts) $flt)
        else
          `(fun ⟨$cs,*, $ds,*, h, hd, $hs,*⟩ => meets_ok $(sub "checked") $(sub "eqs") $(sub "least") ⟨_, h, hd⟩ (callees_of $parts) $flt)
    elabCommand (← `(theorem $(sub "meets") {img : Mem} {base : BitVec 64} :
      $(sub "Loaded") img base → Meets img base ($(sub "unit")).sig $den := $prf))

end A64Run
